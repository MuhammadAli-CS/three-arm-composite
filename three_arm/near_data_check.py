"""Checks note/near_data.tex: computed value / limit, for eps = 0.4, 0.2, 0.1, 0.05, 0.01.
Columns: eps, gain and variance for z^2, gain and variance for z^4, gain for one gate."""
import numpy as np
from numpy.polynomial.hermite_e import hermegauss
from scipy.stats import norm, multivariate_normal as mvn
X,W=hermegauss(80);W=W/W.sum()
mu,s,lam=.7,1.,1.
g={'h2':(lambda z:z**2,lambda z:2*z,lambda z:2+0*z,2),'h4':(lambda z:z**4,lambda z:4*z**3,lambda z:12*z**2,4)}
def M(f,z,t):
    r=1-t; return (f(z[:,None]+t*(mu-z[:,None])+s*np.sqrt(1-r*r)*X)*W).sum(1)
r0=1.2; p=1/(1+np.exp(-2*mu*r0/s**2))
c=norm.ppf(.2)
# q(r)=P(U<=c<V) by 1-D integral over D
d,wd=np.polynomial.legendre.leggauss(4000); d=(d+1)*5; wd=wd*5
def q(r):
    sd=np.sqrt((1+r)/2);h=np.sqrt((1-r)/2)*d
    return (wd*norm.pdf(d)*(norm.cdf((c+h)/sd)-norm.cdf((c-h)/sd))).sum()
print('check q',q(.6),.2-mvn.cdf([c,c],cov=[[1,.6],[.6,1]]))
for e in (.4,.2,.1,.05,.01):
    t=1-np.exp(-e*e/2/lam**2); row=[e]
    for k,(f,g1,g2,m) in g.items():
        a,b=M(f,np.array([r0,-r0]),t); v=p*(1-p)*(a-b)**2
        row.append(v/(t*t*m*m*mu**2*r0**(2*m-2)/np.cosh(mu*r0)**2))
        z=mu+s*X; V=(W*(M(lambda y:f(y)**2,z,t)-M(f,z,t)**2)).sum(); row.append(V/(t*2*s*s*(W*g1(z)**2).sum()))
    r=1-t;G=2*q(r)-q(r*r)-q(r)**2/(.2*.8); row.append(G/((np.sqrt(2)-1)*norm.pdf(c)*e/np.sqrt(np.pi)/lam))
    print(' '.join(f'{v:.4f}' for v in row))
