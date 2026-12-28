# Three theory experiments

Numerical checks of three results for one response `h`, with `f(x) = g(h(x))`. Composite sees
`h` at the measured points, BlackBox-Induced sees only `f`, and both use the same prior. There is
no MCMC and no BO loop: every posterior is computed exactly or by fine quadrature.

```bash
pip install numpy scipy matplotlib
python theory_experiments/exp1_equivalence.py     # about 20 s
python theory_experiments/exp2_variance_gap.py    # a few seconds
python theory_experiments/exp3_local.py           # a few seconds
python theory_experiments/check.py                # independent checks, about 10 s
```

Figures go to `figs/` (PDF for LaTeX, 6.75 in wide, and PNG), numbers to `results/*.json`.
The settings are the capitalised constants at the top of each script. Rules `g` live in `common.py`.
Everywhere: squared-exponential kernel, lengthscale 1, prior variance 1, no noise.

## 1. Posterior equivalence (`exp1_equivalence`)

| setting | value |
|---|---|
| rules | `2z+1` (affine), `z^3` (injective, not affine), `z^2` (not injective) |
| measured points | 0.6, 1.7, 3.1; prior mean 0; `h` drawn with seed 9 |
| top row | median and 5 to 95% band of f(x) |
| bottom row | posterior CDF of f(2.4) |

BlackBox-Induced is computed by scanning `h` values and keeping those with `g(h)` within a
tolerance `TAU` of the observed `f`. It never inverts `g`, so the agreement is not built in.

Largest gap between the two CDFs, averaged over 200 random data sets (standard error):

| rule | n=1 | n=2 | n=3 |
|---|---|---|---|
| `2z+1` | 0 | 0 | 0 |
| `z^3` | 0 | 0 | 0 |
| `z^2` | 0 | 0.067 (0.009) | 0.132 (0.010) |

Zero means below 3e-6. `z^2` agrees at n=1 only because the prior mean sits at its center, so use
n >= 2. Seed 9 was chosen because its `z^2` gap at x = 2.4 (0.12) is close to that average.

**Trap:** `TAU` must be far smaller than the observed values. With `TAU = 1e-4`, `z^3` shows a false
gap (0.03 for the draw of seed 0) when some `h` is near 0, because `h^3` is then smaller than the
tolerance. `results/exp1.json` lists the distance at five tolerances.

## 2. Variance gap (`exp2_variance_gap`)

`D(H) = Var(f(x) | F) - Var(f(x) | H)`, for one data set. With M and V the mean and variance under
Composite, and `a_M <= M <= b_M`, `a_V <= V <= b_V` given F:

    -(b_V - a_V)  <=  D(H)  <=  (b_M - a_M)^2 / 4 + (b_V - a_V)

| panel | rule | setting | the four bounds |
|---|---|---|---|
| A | `cos z` | points 0.6, 1.7, 3.1, prior mean 0.5, 2000 data sets (60 drawn) | closed form, below |
| B | `exp(-z^2/2)` | one point, distance 0.8, prior mean 0.7, every observed value | exact range over the 2 histories |
| C | `exp(-z^2/2)` | points 0.6, 1.7, 3.1, x = 2.4, prior mean 0.7, 2000 data sets (80 drawn) | exact range over up to 8 histories |

For `cos z`, with `v = Var(h(x) | H)` and `q = exp(-v)`:

    M = sqrt(q) cos(mu),                      a_M, b_M = -sqrt(q), sqrt(q)
    V = (1-q)/2 * (1 - q cos(2 mu)),          a_V, b_V = (1-q)^2/2, (1-q^2)/2
    so  -q(1-q) <= D(H) <= q(2-q)

These hold for any data set and any number of observations.

| | inside bounds | D < 0 | average D (s.e.) | largest D / upper bound | largest -D / -lower bound |
|---|---|---|---|---|---|
| A, at x = 2.4 | all | 13.2% | 0.0291 (0.0007) | 0.16 | 0.39 |
| B | all | depends on y | | 0.78 | 0.97 |
| C | all | 9.1% | 0.0124 (0.0002) | 0.81 | 0.65 |

The closed-form bounds in A are loose, above all near a measured point: there the upper bound
tends to 1 while D tends to 0. The bounds in B and C, which use the observed F, are much tighter,
though in C the median D (when positive) is still only 18% of its upper bound.

## 3. Local behavior (`exp3_local`)

`Delta_eps(y) = Var(Y | F=y) - E[Var(Y | H) | F=y]` against `eta^2 Var(A(H) | F=y)`, with
`eta = 1 - exp(-eps^2/2)` and `A(z) = g''(z) - (z-m) g'(z)`.

| rule | prior mean | y in panels A, B | Var(A given F=y) |
|---|---|---|---|
| `exp(-z^2/2)` | 0.7 | 0.6 | 0.1134 |
| `z exp(-z^2/2)` | 0 | 0.4 | 0.9776 |

Both are bounded with bounded derivatives of every order, and have two preimages with nonzero
slope for almost every y. (`sin z` is bounded and smooth but has infinitely many preimages.) The
first has preimages `+-u` with equal slopes, so its prior mean must not be 0: by symmetry the gain
would vanish. The second has preimages with different slopes.

Exact value divided by theory:

| eps | 0.05 | 0.1 | 0.2 | 0.5 | 1 |
|---|---|---|---|---|---|
| `exp(-z^2/2)` | 0.995 | 0.981 | 0.925 | 0.616 | 0.179 |
| `z exp(-z^2/2)` | 0.992 | 0.967 | 0.874 | 0.454 | 0.074 |

The log-log slope in eps below 0.05 is 4.00 for both, as `eta^2 ~ eps^4/4` predicts. The formula is
good to about 13% up to 0.2 lengthscales and overstates the gain beyond that.
