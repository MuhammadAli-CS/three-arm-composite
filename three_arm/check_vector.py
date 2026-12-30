"""Numerical checks for note/vector/vector_theory.tex. Runs in under a minute."""
import numpy as np
from scipy.stats import norm
from scipy.integrate import quad
rng = np.random.default_rng(0)
phi, Phi = norm.pdf, norm.cdf
SE = lambda a, b, l=1.0: np.exp(-(np.subtract.outer(np.atleast_1d(a), np.atleast_1d(b)))**2/(2*l*l))

def kriging(X, x, l=1.0):
    K = SE(X, X, l); k = SE(X, x, l)[:, 0]
    w = np.linalg.solve(K, k); return K, w, 1 - k@w

def grad(X, l=1.0):            # d/dx at x = X[0]: weights and variance of h'(x1) | H
    K = SE(X, X, l); dk = (X - X[0])/l**2*SE(X, X[0], l)[:, 0]
    d = np.linalg.solve(K, dk); return d, 1/l**2 - dk@d

print("== A. smooth rule g=z^2, exact sign average, 4e5 samples of H ==")
def smooth(X, mu, eps, N=400000):
    n = len(X); K, w, v = kriging(X, X[0]+eps); d, _ = grad(X)
    H = mu + rng.standard_normal((N, n))@np.linalg.cholesky(K).T
    S = np.array(np.meshgrid(*[[1, -1]]*n)).reshape(n, -1).T
    Z = np.abs(H)[:, None, :]*S[None]                      # all H with the same F
    Ki = np.linalg.inv(K); q = -.5*np.einsum('abi,ij,abj->ab', Z-mu, Ki, Z-mu)
    p = np.exp(q-q.max(1, keepdims=True)); p /= p.sum(1, keepdims=True)
    var = lambda A: np.mean((p*A**2).sum(1)-(p*A).sum(1)**2)
    M = (mu + (Z-mu)@w)**2 + v
    L1 = 2*Z[..., 0]*((Z-mu)@d)
    L2 = 2*.5*(1/1.0)*1.0*1 + 2*Z[..., 0]*(mu-Z[..., 0])*.5  # kappa=1/2 : kappa*(g''+ (mu-z)g')
    return var(M), var(L1), var(L2)
for X, mu, pw in [(np.array([0.]), .7, 4), (np.array([0., 1.]), 0., 2), (np.array([0., 1.]), .7, 2), (np.array([0., .8, -1.3]), .3, 2)]:
    for e in (.1, .03, .01):
        D, l1, l2 = smooth(X, mu, e)
        print(f"n={len(X)} mu={mu} eps={e}: gain/eps^{pw} = {D/e**pw:.4f}   predicted {l2 if pw==4 else l1:.4f}")

print("== B. gates, any n: gain/eps vs flip formula ==")
def nodes(a, scale):           # cluster quadrature near the threshold
    t, wt = np.polynomial.legendre.leggauss(40); xs, ws = [], []
    br = np.concatenate([[0], scale*np.array([1, 3, 6, 12]), [max(.3, scale*20), 1.5, 9]])
    for s in (1, -1):
        for lo, hi in zip(br[:-1], br[1:]):
            xs.append(a+s*(lo+(hi-lo)*(t+1)/2)); ws.append((hi-lo)/2*wt)
    return np.concatenate(xs), np.concatenate(ws)
def gate2(a, X, eps):          # one check, n=2
    K, w, v = kriging(X, X[0]+eps); s = np.sqrt(v)
    x1, w1 = nodes(a, eps); x2, w2 = nodes(a, .3)
    A, B = np.meshgrid(x1, x2, indexing='ij'); W = np.outer(w1, w2)
    r = K[0, 1]; dens = np.exp(-(A*A-2*r*A*B+B*B)/(2*(1-r*r)))/(2*np.pi*np.sqrt(1-r*r))*W
    P = Phi((a-w[0]*A-w[1]*B)/s); EvH = (dens*P*(1-P)).sum(); EvF = 0
    for c1 in (A <= a, A > a):
        for c2 in (B <= a, B > a):
            m = dens*(c1 & c2); q = m.sum(); e = (m*P).sum()/q; EvF += q*e*(1-e)
    return EvF-EvH
a = .5
for X in (np.array([0., 1.]), np.array([0., .3])):
    d, S = grad(X); s = np.sqrt(S)
    pred = phi(a)*(np.sqrt(2/np.pi)*1.0 - s/np.sqrt(np.pi))
    for e in (.1, .03, .01, .003):
        print(f"n=2 second point at {X[1]}, eps={e}: {gate2(a, X, e)/e:.4f}  predicted {pred:.4f}  (n=1 value {phi(a)*(np.sqrt(2)-1)/np.sqrt(np.pi):.4f})")
print("two correlated checks, n=1, Monte Carlo")
def gate_corr(eps, a=(.5, .2), c=.6, N=8000000):
    # h2 = c h1 + sqrt(1-c^2) u, h1 lengthscale 1, u lengthscale .6
    out = []
    r = np.array([np.exp(-eps**2/2), np.exp(-eps**2/(2*.36))]); L = np.array([[1, 0], [c, np.sqrt(1-c*c)]])
    z = rng.standard_normal((N, 2)); n1 = rng.standard_normal((N, 2)); n2 = rng.standard_normal((N, 2))
    sd = np.sqrt(1-r*r); A = np.array(a)
    F = ((z@L.T) <= A).all(1); f1 = ((((r*z+sd*n1))@L.T) <= A).all(1); f2 = ((((r*z+sd*n2))@L.T) <= A).all(1)
    EvH = .5*np.mean(f1 != f2); EvF = 0
    for b in (0, 1):
        m = F == b; q = m.mean(); e = f1[m].mean(); EvF += q*e*(1-e)
    s1, s2 = 1., np.sqrt(c*c+(1-c*c)/.36)
    face = phi(a[0])*Phi((a[1]-c*a[0])/np.sqrt(1-c*c))*s1 + phi(a[1])*Phi((a[0]-c*a[1])/np.sqrt(1-c*c))*s2
    return (EvF-EvH)/eps, face*(np.sqrt(2)-1)/np.sqrt(np.pi)
for e in (.1, .03, .01): print(f"eps={e}: %.4f predicted %.4f" % gate_corr(e))

print("== C. noise on the measurement, prediction AT the measured point ==")
def noisy_gate(a, sig):
    T = np.sqrt(1+sig**2); s = sig/T; x, w = nodes(a, sig); d = phi(x/T)/T*w
    P = Phi((a-x/T**2)/s); EvH = (d*P*(1-P)).sum(); EvF = 0
    for m in (x <= a, x > a):
        q = d[m].sum(); e = (d*P)[m].sum()/q; EvF += q*e*(1-e)
    return EvF-EvH
for s in (.1, .03, .01): print(f"gate sigma={s}: gain/sigma {noisy_gate(.5, s)/s:.4f} predicted {phi(.5)*(np.sqrt(2)-1)/np.sqrt(np.pi):.4f}")
def noisy_sq(mu, sig):
    T2 = 1+sig**2
    def f(r, lim):
        dp, dm = phi((r-mu)/np.sqrt(T2)), phi((-r-mu)/np.sqrt(T2)); p = dp/(dp+dm)
        M = (lambda y: 1+2*y*(mu-y)) if lim else (lambda y: (mu+(y-mu)/T2)**2)
        return (dp+dm)/np.sqrt(T2)*p*(1-p)*(M(r)-M(-r))**2
    return quad(f, 0, 12, args=(False,))[0]/sig**4, quad(f, 0, 12, args=(True,))[0]
for s in (.1, .03, .01): print(f"z^2 sigma={s}: gain/sigma^4 %.4f predicted %.4f" % noisy_sq(.7, s))

print("== D. Composite vs the best GP on f, rule exp(h), zero information gain ==")
for t in (.9, .5):
    comp = np.exp(t*t)-1; lin = (np.exp(t)-1)**2/(np.e-1)
    q = np.arange(1, 60); from math import lgamma
    c2 = np.exp(-np.array([lgamma(k+1) for k in q])); pi = c2/c2.sum(); tot = np.e-1
    vr = tot*((pi*t**(2*q)).sum()-(pi*t**q).sum()**2)
    print(f"n=1 theta={t}: direct {(comp-lin)*np.e:.6f}  formula Var f Var(theta^Q) {vr*np.e:.6f}  as share of Var f {vr/tot:.4f}")
X = np.array([0., 1.]); 
for x in (.4, 1.6):
    K, w, v = kriging(X, x); k = SE(X, x)[:, 0]; C = np.exp(K)-1; c = np.exp(k)-1
    print(f"n=2 x={x}: share of Var f explained: Composite {(np.exp(w@K@w)-1)/(np.e-1):.4f}, best affine in F {(c@np.linalg.solve(C, c))/(np.e-1):.4f}")

print("== E. greedy EI with more information can do worse ==")
N = 4000000; kap, mB, sB = .99, .39, .02
A = rng.standard_normal(N); B = mB+sB*rng.standard_normal(N); C = -kap*A
def ei(m, s, inc): z = (m-inc)/s; return (m-inc)*Phi(z)+s*phi(z)
print("first step EI without h: A %.4f C %.4f B %.4f" % (ei(0, 1, 0), ei(0, kap, 0), ei(mB, sB, 0)))
inc = np.maximum(A, 0); pickC = np.maximum(C-inc, 0) > ei(mB, sB, inc)
bb = np.maximum(inc, np.where(pickC, C, B))
pickB = B > phi(0); co = np.where(pickB, np.maximum(np.maximum(A, B), 0), np.maximum(inc, np.maximum(B, C)))
print(f"expected best after two more evaluations: sees f only {bb.mean():.4f}, sees h {co.mean():.4f}, se of diff {(bb-co).std()/N**.5:.5f}; P(sees-h picks B first)={pickB.mean():.3f}")

def ei_exact(k=kap, m=mB, s=sB):   # the same two numbers by one-dimensional integrals
    c0 = phi(0); t = ei(m, s, 0)/k
    a = quad(lambda z: (z+ei(m, s, z))*phi(z), 0, 10, points=[.3, .39, .5], limit=400)[0]
    a += quad(lambda z: k*z*phi(z), t, 10, limit=400)[0]+ei(m, s, 0)*(Phi(t)-.5)
    def final(b):
        if b > c0: return b*Phi(b)+phi(b)
        return phi(b)+b*(Phi(b)-.5)+k*phi(b/k)+b*(Phi(b/k)-.5)
    h = sum(quad(lambda b: final(b)*norm.pdf(b, m, s), lo, hi)[0] for lo, hi in ((m-8*s, c0), (c0, m+8*s)))
    return a, h
print("exact: sees f only %.4f, sees h %.4f" % ei_exact())
