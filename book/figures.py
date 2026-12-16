"""Compute the paths for the TikZ figures. Use python3 figures.py from book/."""
from pathlib import Path
import numpy as np

HERE = Path(__file__).parent / "figures"


def lines(t, U, v):
    """Gap and half-imbalance weight in the covalent, even and odd ionic basis."""
    H = np.array([[0, -2*t, 0], [-2*t, U, v], [0, v, U]], dtype=float)
    D = np.array([[0, 0, 0], [0, 0, 1], [0, 1, 0]])
    E, V = np.linalg.eigh(H)
    return E[2] - E[0], (V[:, 2] @ D @ V[:, 0])**2


def curve(name, x, y):
    assert len(x) == len(y)
    coords = [f"({a:.6f},{b:.6f})" for a, b in zip(x, y)]
    lines = [" ".join(coords[i:i+4]) for i in range(0, len(coords), 4)]
    return "\\def\\" + name + "{%\n" + "\n".join(lines) + "}\n"


u = np.linspace(0, 6, 121)
r = np.sqrt(16 + u*u)
v = np.linspace(-1, 1, 161)
gap, line = np.array([lines(1, 3, z) for z in v]).T
p = np.linspace(0, 2, 241)
prob = 1/5 + 32/125*(1-np.cos(2*np.pi*p))
assert np.allclose(lines(1, 3, 0), (5, 0))
assert np.allclose(lines(1/np.sqrt(2), 5/4, -3/4), (7/2, 2/147))
assert abs(lines(1, 3, 1.e-4)[1]/1.e-8 - .09) < 1.e-7
assert np.isclose(prob.max(), 89/125)
assert np.allclose(gap, gap[::-1]) and np.allclose(line, line[::-1])
assert np.isclose(r[60], 5) and np.isclose((r[60] + u[60])/2, 4)
# Sample both endpoints densely, where the boundaries have vertical tangents.
d = (2 + np.sin(np.linspace(0, np.pi/2, 201))**2)/3
left = np.sqrt((1-d)*(d+2/3))
right = np.sqrt((1-d)*(d-2/3))
assert np.allclose([left[0], right[0], left[100]-right[100]], [2/3, 0, 1/3])
data = [
    curve("capacity", 3*d-2, left+right), curve("floorpath", 3*d-2, left-right),
    curve("upperpath", u, r), curve("oddpath", u, (u+r)/2),
    curve("biasedgap", v, gap-5), curve("biasedweight", v, 100*line),
    curve("weakbias", v[32:129], 9*v[32:129]**2), curve("kickpath", p, prob)
]
# Inversion of the two-electron Hubbard dimer. Plot -v/U for x >= 0.
def dimer_inverse(x, hopping, repulsion):
    lo, hi = np.zeros_like(x), np.ones_like(x)
    for _ in range(60):
        ratio = (lo + hi) / 2
        g = np.sqrt(repulsion**2 + 16*hopping**2/(1-ratio**2))
        charge = ratio*(g-repulsion)/(g-repulsion*ratio**2)
        lo, hi = np.where(charge < x, ratio, lo), np.where(charge < x, hi, ratio)
    assert np.allclose(charge, x)
    return -ratio*(repulsion+g)/2


d = 15/217
assert np.isclose(dimer_inverse(d, 1, 12), -7.5)
x = np.linspace(-.11, .11, 181)
data += [curve("truebias", x, -np.sign(x)*abs(dimer_inverse(abs(x), 1, 12))),
         curve("freebias", x, -2*x/np.sqrt(1-x*x))]
x = .68*np.linspace(0, 1, 261)**3
y = np.linspace(0, 32, 181)
for name, t in [("near", 1/8), ("far", 1/32)]:
    data += [curve(name+"dots", x, -dimer_inverse(x, t, 1)),
             curve(name+"detail", y, -dimer_inverse(y*t*t, t, 1))]
r = np.linspace(0, .757, 181)
data += [curve("dotslimit", 8*r/(1-r*r)**2, r)]
# Two-electron singlet in the covalent, even ionic and odd ionic basis.
def pair_search(x, u):
    v = dimer_inverse(x, 1, u)
    H = np.zeros(v.shape+(3, 3))
    H[..., 0, 1] = H[..., 1, 0] = -2
    H[..., 1, 1] = H[..., 2, 2] = u
    H[..., 1, 2] = H[..., 2, 1] = v
    energy, states = np.linalg.eigh(H)
    assert np.allclose(2*states[..., 1, 0]*states[..., 2, 0], x)
    return v, 1-states[..., 0, 0]**2, energy[..., 0]-v*x


u = np.linspace(0, 12, 193)
v, pair, total = pair_search(.4, u)
assert np.all(np.diff(pair) < 0) and np.isclose(pair[0], .58)
data += [curve("pathfield", u, v), curve("pathpairs", u, pair)]
x = np.linspace(0, 1, 121)**2*.20
energy = pair_search(x, 3)[2]
model = -np.sqrt(1-x*x)+3*x-np.sqrt(2*x*(1-x))
assert np.isclose(energy[0], -1) and model[1] < -1 < energy[1]
data += [curve("exactsmall", x, energy+1), curve("bondsmall", x, model+1)]
x = np.linspace(.28, .52, 121)
z = np.maximum(.4, x)
trial = 1.5*(z+x*x/z)-2*np.sqrt(2*z-z*z-x*x)
energy = pair_search(x, 3)[2]
assert np.all(energy <= trial) and 2*trial[60] > trial[10]+trial[110]
data += [curve("exacttrial", x, energy+1), curve("frozentest", x, trial+1)]
# Chapter 11. Diagonalize at fixed physical bias before inverting the density.
bias = np.linspace(0, 4, 201)
for t, suffix in [(0.25, "Wide"), (0.06, "Narrow")]:
    singlet = np.zeros((len(bias), 3, 3))
    singlet[:, 0, 1] = singlet[:, 1, 0] = -2*t
    singlet[:, 1, 1] = singlet[:, 2, 2] = 2
    singlet[:, 1, 2] = singlet[:, 2, 1] = -bias
    _, states = np.linalg.eigh(singlet)
    x = 2*states[:, 1, 0]*states[:, 2, 0]
    data.append(curve("charge" + suffix, bias, x))
    data.append(curve("split" + suffix, bias, 2*t/np.sqrt(1-x*x)))

# Chapter 13. Keep the two parity subsequences separate in the plots.
def hartree_run(count, cooling=False):
    x = np.empty(count)
    h = np.empty(count)
    x[0] = 0.1
    for n in range(count):
        coupling = 5/(1 + 5/(n+1)) if cooling else 5
        h[n] = coupling*x[n]
        r = np.hypot(3, h[n])
        population = np.tanh((n+1)*r/50) if cooling else 1
        if n+1 < count:
            x[n+1] = -population*h[n]/r
    return np.arange(count), x, h


n, x, _ = hartree_run(17)
data.append(curve("scfEven", n[::2], x[::2]))
data.append(curve("scfOdd", n[1::2], x[1::2]))
data.append(curve("scfEnergy", n, -6*np.sqrt(1-x*x) + 5*(1+x*x)))
y = np.linspace(-1, 1, 101)
data.append(curve("scfRaw", y, -5*y/np.hypot(3, 5*y)))
a = 0.75 + 0.25*np.linspace(0, 1, 101)**2
data.append(curve("scfRadius", a, np.sqrt(np.maximum(0, (a/(2-a))**2 - 0.36))))
n, x, h = hartree_run(101, cooling=True)
data.append(curve("coldAbs", n, np.log10(np.abs(x))))
data.append(curve("coldEven", n[::2], h[::2]))
data.append(curve("coldOdd", n[1::2], h[1::2]))

# Pair the even input with the following odd one. Reverse the initial
# sign to obtain the reflected trajectory in the opposite quadrant.
for coupling, initial, suffix in [(3, 1, "Critical"), (5, 0.1, "Swing")]:
    x = initial
    pairs = []
    for k in range(10):
        y = -coupling*x/np.hypot(3, coupling*x)
        pairs.append((x, y))
        x = -coupling*y/np.hypot(3, coupling*y)
    data.append(curve("scfPairs" + suffix, *zip(*pairs)))

# Chapter 14. Diagonalize the sector with zero spin projection.
h = np.linspace(-8, 8, 161)
blocks = np.tile([[8., 0, -3, -3], [0, 8, -3, -3],
                  [-3, -3, 0, 0], [-3, -3, 0, 0]], (len(h), 1, 1))
blocks[:, 2, 2], blocks[:, 3, 3] = -h, h
energy, states = np.linalg.eigh(blocks)
m = states[:, 2, 0]**2 - states[:, 3, 0]**2
assert np.allclose([energy[h == 2, 0][0], m[h == 2][0]], [-4, 2/3])
data.append(curve("magResponse", h, m))
M = (1 - np.cos(np.linspace(0, np.pi, 101)))/2
data.append(curve("spinRadius", M, np.sqrt(M*(1-M)/3)))

# Chapter 16. Invert the reservoir occupations at n = 17/20 and x = -13/25.
d = np.linspace(.52, .845, 181)
p, q = (.85+d)/2, (.85-d)/2
gap = np.log(p*(1-q)/(q*(1-p)))*10/(3*np.log(3))
projection = gap*np.sqrt(1-(.52/d)**2)
assert np.isclose(projection[72], 6)
data.append(curve("thermalProjection", d, projection))

# Responses at unit charge in units of R, for t/R = 3/5 and v/R = 4/5.
z = np.linspace(0, 9, 181)
charge = 2*z*np.exp(-z)/(1+np.exp(-z))**2
data.append(curve("thermalCharge", z, charge))
data.append(curve("thermalBias", z, .36*np.tanh(z/2)+.64*charge))


def contrast(beta, s, r):
    """Square contrast, scaled by the lowest energy in block A."""
    R, Q = np.hypot(1, s), np.hypot(1, r)
    return (s/R * (-np.expm1(-4*beta*R)) /
            ((1+np.exp(-2*beta*R))**2 + np.exp(-2*beta*(R-Q)) +
             np.exp(-2*beta*(R+Q))))


# Restore the measured density by refitting the first potential.
beta = np.linspace(1, 20, 191)
lo, hi = np.full_like(beta, .75), np.full_like(beta, 3.)
for _ in range(56):
    trial = (lo+hi)/2
    low = contrast(beta, trial, 0) < .6
    lo, hi = np.where(low, trial, lo), np.where(low, hi, trial)
assert np.allclose(contrast(beta, hi, 0), .6)
scaled = (hi-.75)*np.exp(beta/2)
assert abs(scaled[-1]-75/64) < .003
data.append(curve("squareFit", beta, hi))
data.append(curve("squareRescale", beta, scaled))

# Vary the second potential at fixed s. Resolve the narrow crossing.
r = np.linspace(0, 1, 301)
for b, suffix in [(4, "Warm"), (12, "Cool"), (40, "Cold")]:
    data.append(curve("squareHidden"+suffix, r, contrast(b, r, .75)))
c = np.linspace(-4, 4, 161)
data.append(curve("squareOdds", c, 1/(1+np.exp(-1.2*c))))

# Chapter 17. Compare the energy with the two measurements at each cutoff.
def photon_trial(K, t, g, v, j):
    """Project the full oscillator onto number states 0 through K."""
    Q = np.diag(np.sqrt(np.arange(1, K+1)), 1)
    Q = Q + Q.T
    identity = np.eye(K+1)
    H = np.diag(np.arange(K+1)+g**2) + j*Q
    bias = v*identity + g*Q
    e, U = np.linalg.eigh(np.block([[H+bias, -t*identity],
                                    [-t*identity, H-bias]]))
    u, w = U[:, 0].reshape(2, K+1)
    z = u@u - w@w
    q = u@Q@u + w@Q@w
    return e[0], z, q, j+g*z+q/2


cutoffs = np.arange(13)
energy, z, q, residual = np.array([photon_trial(k, .5, 1, 1, .5)
                                    for k in cutoffs]).T
assert np.all(np.diff(energy) <= 0)
assert abs(residual[2]) < .005 and q[2] > .68 and q[-1] < -.999
assert np.allclose(photon_trial(32, .5, 1, 1, .5), [-.3979457, 0, -1, 0], atol=1e-7)
data.append(curve("photonEnergy", cutoffs, energy))
data.append(curve("photonPath", z, q))

# The two parity blocks at the first oscillator cutoff.
d, g = np.linspace(.1, 2.2, 211), .2
P, M = np.hypot(d+1, 2*g), np.hypot(d-1, 2*g)
lo, hi = (P-M)/2, (P+M)/2
share = (1 + 4*g*g/(d+1)-lo**2)/(hi**2-lo**2)
assert np.allclose(lo*hi, d) and np.isclose(share[90], .5)
assert np.all((share > 0) & (share < 1))
assert np.all(share[:90] > .5) and np.all(share[91:] < .5)
for name, y in (("polarLow", lo), ("polarHigh", hi),
                ("polarElectron", share), ("polarMode", 1-share)):
    data.append(curve(name, d, y))

# Resonance at d = 1, g = 3/4. The finite interval excludes both poles.
s = np.linspace(.45, 3.8, 201)
data.append(curve("polarDiagonal", s, .8/(s-.25)+.8/(s-4)))
data.append(curve("polarCross", s, -.8/(s-.25)+.8/(s-4)))
assert np.allclose([.8/(s[100]-.25)+.8/(s[100]-4), s[100]], [0, 17/8])

# Collective sector. Work in the field eigenbasis for the flat case,
# then in the number basis for the two noncommuting penalties. beta = 1.
def collective(L, h):
    k = np.arange(L+1)
    weights = np.exp(-2*h[:, None]*k)
    weights /= weights.sum(axis=1, keepdims=True)
    mid = weights @ k
    variance = (weights*(k-mid[:, None])**2).sum(axis=1)
    return .5-mid/L, 2*variance/L


def pinned(L, h, gap):
    k = np.arange(1, L+1)
    t = np.sqrt(k*(L+1-k))
    X = np.diag(t, 1) + np.diag(t, -1)
    cost = np.full(L+1, float(gap))
    cost[L//2] = 0
    e, u = np.linalg.eigh(np.diag(cost)-h*X)
    w = np.exp(e[0]-e)
    return (w @ np.sum(u*(X@u), axis=0))/(2*L*w.sum())


fields = np.linspace(0, .4, 101)
for L, name in [(4, "Small"), (16, "Mid"), (64, "Large")]:
    amp, slope = collective(L, fields)
    assert np.isclose(amp[0], 0) and np.isclose(slope[0], (L+2)/6)
    assert np.all(np.diff(amp)>0)
    assert np.allclose([pinned(L, h, 0) for h in fields[::20]], amp[::20])
    data.append(curve("flat"+name, fields, amp))

c = np.linspace(0, 8, 201)
cross = np.zeros_like(c)
cross[1:] = .5/np.tanh(c[1:])-.5/c[1:]
assert np.max(np.abs(collective(10000, c/10001)[0]-cross)) < .00005
data.append(curve("fieldWindow", c, cross))

for L, name in [(16, "Mid"), (256, "Large")]:
    for tag, gap in [("soft", np.sqrt(L)), ("hard", L)]:
        amp = np.array([pinned(L, h, gap) for h in fields])
        assert np.isclose(amp[0], 0) and np.all(np.diff(amp)>0)
        if tag == "hard":
            assert np.all(2*fields*amp <= 4*fields**2+np.log(L+1)/L)
        else:
            assert np.all(L*fields*(.5-amp) <= 1+gap)
        data.append(curve(tag+name, fields, amp))

# Repulsive mode at mu = 2. Parameterize by x on the positive branch.
x = np.linspace(1, 1.25, 121)
data.append(curve("boseRoot", 2*x*(x*x-1), x))

# Paired two-site block, normalized determinant and its leading coefficient.
def sc_block(lam):
    block = np.array([[0, -1, -1, 0], [-1, -5/2, 0, -1],
                      [-1, 0, -10/3, -1], [0, -1, -1, -35/6+25*lam/12]])
    e, v = np.linalg.eigh(block)
    a, b, c, d = v[:, 0]
    assert np.isclose((2*e[0]+35/6)*(a*d-b*c), 25*lam*a*d/12)
    return (a*d-b*c)**2, (25*a*d/(12*(2*e[0]+35/6)))**2


lam = np.linspace(0, 1, 121)
det = np.array([sc_block(z)[0] for z in lam])
assert np.isclose(det[-1], 1/225)
data.append(curve("scDeficit", lam, 225*det))
data.append(curve("scLeading", lam, 225*sc_block(0)[1]*lam**2))


def pair_response(b, x):
    return .25*(np.tanh(.5*b*(x+1))+np.tanh(.5*b*(x-1)))


lam = np.linspace(0, 2, 201)
temp = np.linspace(0, .5, 151)
for beta, name in [(2, "Warm"), (5, "Mid"), (20, "Cold")]:
    data.append(curve("step"+name, lam, pair_response(beta, lam)))
for r, name in [(.1, "Low"), (.25, "Middle"), (.4, "High")]:
    k = np.zeros_like(temp)
    k[1:] = np.exp(-2/temp[1:])
    x = (r*(1+k)+np.sqrt((r*(1+k))**2+(1-4*r*r)*k))/(1-2*r)
    field = 1+temp*np.log(x)
    assert np.allclose(pair_response(1/temp[1:], field[1:]), r)
    data.append(curve("fit"+name, temp, field))

lam = np.linspace(0, 3.2, 321)
free = lambda x: np.logaddexp(0, 10*x)/10
landscape = 2*lam**2/5+2*lam-2*(free(lam+1)+free(lam-1)-free(1)-free(-1))
assert landscape[250] < 0 and landscape[1] > 0
data.append(curve("pairStatic", lam, pair_response(10, lam)))
data.append(curve("pairLandscape", lam, landscape))
# Bose occupation laws and the convex primitive at beta = 1.
x = np.linspace(.22, 3.2, 170)
data.append(curve("bosePrimitive", x, x-np.log(1-np.exp(-x))))
x = np.linspace(.05, 2.75, 181)
data.append(curve("boseExtend", x, 1.5+np.log(5/3)-x))
x = np.linspace(.35, 3.2, 211)
data.append(curve("boseThermal", x, 1/np.expm1(x)))
x = np.linspace(1.015, 3.2, 211)
data.append(curve("boseSqueezed", x, .5*(x/np.sqrt(x*x-1)-1)))
d = np.linspace(.12, 2.5, 151)
data.append(curve("boseIdealFit", d, np.log1p(1/d)))
data.append(curve("boseSqueezeFit", d, (1+2*d)/(2*np.sqrt(d*(1+d)))))

# D(e) for the cubic gas. Subtract the pole 1/(e+omega). Integrate
# that term analytically over the third direction. A triangular
# change of variables on the remaining square removes the corner pole.
def bulk_cloud(e, n):
    x, w = np.polynomial.legendre.leggauss(n)
    x, w = (x+1)/2, w/2
    band = lambda t: 4*np.sin(np.pi*t/2)**2
    a = e+band(x[:, None])+band(np.outer(x, x))
    pole = np.sum(np.outer(2*x*w, w)/np.sqrt(a*(a+4)))
    b = band(x)
    s = e+b[:, None, None]+b[None, :, None]+b[None, None, :]
    rest = ((1/np.expm1(s)-1/s) @ w @ w) @ w
    return pole+rest


def cube_cloud(e, n):
    b = 4*np.sin(np.pi*np.arange(n)/n)**2
    s = e+b[:, None, None]+b[None, :, None]+b[None, None, :]
    return np.mean(1/np.expm1(s))


gaps = .65*np.linspace(0, 1, 151)**2
bulk = np.array([bulk_cloud(e, 32) for e in gaps])
assert np.isclose(bulk[0], bulk_cloud(0, 48), atol=1e-8)
assert np.all(np.diff(bulk)<0)
data.append(curve("cubeBulk", gaps, bulk))
data.append(curve("cubeReverse", bulk, gaps))
for n, name in [(6, "Six"), (12, "Twelve")]:
    x = gaps[1:]
    y = np.array([cube_cloud(e, n) for e in x])
    assert np.all(y>bulk[1:]-1e-11)
    data.append(curve("cube"+name, x[y < .17], y[y < .17]))
    data.append(curve("cubeInv"+name, y[y < .17], x[y < .17]))

# Chapter 22. The square is numbered from one, in order 12,13,14,23,24,34.
# Use the common prepared eigenvalue 3/2 as energy zero.
spec_state = np.array([0., 2, 1, 4, 2, 0])/5
spec_n = np.diag([1., 1, 1, 0, 0, 0])
spec_bond = np.zeros((6, 6))
spec_bond[0, 3] = spec_bond[3, 0] = -1
spec_bond[2, 5] = spec_bond[5, 2] = 1


def spec_h(field):
    return np.array([[0, -1, 0, 0, 1, 0], [-1, 0, -1, -1, 0, 1],
                     [0, -1, 0, 0, -1, 0], [0, -1, 0, 0, -1, 0],
                     [1, 0, -1, -1, 0, -1], [0, 1, 0, 0, -1, 0]]) + np.diag(
        [2.5+2*field, 2.5, 4, 1, 2.5, 2.5-2*field])


def spec_signal(field, times, probe=spec_n):
    h = spec_h(field)
    assert np.allclose(h @ spec_state, 0)
    energies, vecs = np.linalg.eigh(h)
    weights = (vecs.T @ probe @ spec_state)**2
    if probe is spec_n:
        assert np.allclose([weights @ energies**k for k in (1, 3, 5)],
                           [.4, 4.9, 653/8+16*field**2])
    else:
        assert np.isclose(weights @ energies, 1.7+1.2*field)
    return -2*weights @ np.sin(np.outer(energies, times))


def spec_step(field, strength, times):
    energies, vecs = np.linalg.eigh(spec_h(field) + strength*spec_n)
    coeff = vecs.T @ spec_state
    state = vecs @ (coeff[:, None]*np.exp(-1j*np.outer(energies, times)))
    return np.sum(abs(state[:3])**2, axis=0)


tau = np.linspace(0, 5, 251)
for a, name in [(0, "Zero"), (.5, "Half")]:
    signal = spec_signal(a, tau)
    assert np.allclose(signal, spec_signal(-a, tau))
    data.append(curve("specSite"+name, tau, signal))
tau = np.linspace(0, 1.7, 171)
for a, name in [(.5, "Plus"), (-.5, "Minus")]:
    data.append(curve("specHop"+name, tau, spec_signal(a, tau, spec_bond)))
    data.append(curve("specOcc"+name, tau, spec_step(a, 1, tau)))
for g, name in [(1, "Full"), (.5, "Small")]:
    delta = (spec_step(.5, g, tau)-spec_step(-.5, g, tau))/g**2
    data.append(curve("specDelta"+name, tau, delta))
    assert np.isclose(delta[10], -(.1**6)/30, rtol=.03, atol=1e-10)

# Chapter 23. T = 1. Compare drives at the same phase in each period.
phase = np.linspace(0, 2*np.pi, 401)
for omega, label in [(1, "Slow"), (3, "Fast"), (3.97, "Near")]:
    density = .5+.25*np.sin(phase)
    speed = .25*omega*np.cos(phase)
    bond = np.sqrt(density*(1-density)-.25*speed**2)
    voltage = (.25*omega**2-1)*np.sin(phase)/(2*bond)
    np.testing.assert_allclose(2*(1-2*density)-2*bond*voltage,
                               -.25*omega**2*np.sin(phase), atol=1e-14)
    data.append(curve("tdBias"+label, phase, voltage))

# Chapter 26. The horizontal variable d is twice the leg duration divided by pi.
for d, tag in [(np.linspace(.1, 10, 701), "All"),
               (np.linspace(1.25, 2.25, 161), "Detail")]:
    p = np.sin(np.pi/2*np.sqrt(1+d*d))**2/(1+d*d)
    forward, reverse = (1-p)*(1-2*p), p-1
    np.testing.assert_allclose(forward+reverse, -2*p*(1-p), atol=1e-14)
    for name, value in [("Forward", forward), ("Reverse", reverse)]:
        error = 1-value if name == "Forward" else 1+value
        data.append(curve("pump"+name+tag, d, value if tag == "All" else error))

# Evolve both experiments at all momenta, matching both components at the turn.
def pump_trace(speed, cells, exchange):
    t = np.linspace(0, np.pi/(2*speed), 161)
    r = np.sqrt(1+speed**2)
    a = np.cos(r*t)+1j*np.sin(r*t)/r
    b = speed*np.sin(r*t)/r
    c, s = np.cos(speed*t), np.sin(speed*t)
    phase = np.exp(2j*np.pi*np.arange(cells)[:, None]/cells)
    z, w = (phase, 1) if exchange else (1, phase)
    left, right = c*a+s*b, z*(s*a-c*b)
    u, v = z*a[-1], w*b[-1]
    lo, hi = a*u+b*v, -b*u+np.conj(a)*v
    newleft, newright = np.conj(w)*(s*lo+c*hi), c*lo-s*hi
    np.testing.assert_allclose(np.abs(left)**2+np.abs(right)**2, 1, atol=1e-14)
    np.testing.assert_allclose(np.abs(newleft)**2+np.abs(newright)**2, 1, atol=1e-14)
    np.testing.assert_allclose(newleft[:, 0], left[-1], atol=1e-14)
    np.testing.assert_allclose(newright[:, 0]-right[..., -1], 0, atol=1e-14)
    return np.r_[np.mean(np.abs(np.atleast_2d(right))**2, axis=0),
                 np.mean(np.abs(newright[:, 1:])**2, axis=0)]

density = pump_trace(.5, 7, False)
np.testing.assert_allclose(density, pump_trace(.5, 7, True), atol=1e-14)
clock = np.linspace(0, 2, len(density))
for label, value in [("Density", density),
                     ("Right", np.where(clock <= 1, 0, density[160]-density)),
                     ("Left", -np.where(clock <= 1, density, density[160]))]:
    data.append(curve("pump"+label, clock, value))
p = .2*np.sin(np.pi*np.sqrt(1.25))**2
np.testing.assert_allclose(density[[160, -1]], [1-p, 2*p*(1-p)], atol=1e-14)


# Chapter 27. Cross sections of the one-spin disk. Parameterize by angle
# for a resolved vertical tangent at the pure-orbital boundary.
angle = np.linspace(-np.pi/2, np.pi/2, 361)
for x, tag in [(0, "Balanced"), (.5, "Biased")]:
    p = np.sqrt(1-x*x)*np.sin(angle)
    radius2 = x*x+p*p
    alpha = (1-np.sqrt(np.maximum(0, 1-radius2)))/2
    pure = np.divide(x*x+p*p*alpha, radius2, out=np.zeros_like(p), where=radius2>0)
    ensemble = np.where(p*p <= 2*x*(1-x), x, pure)
    muller = x*x+p*p/(2*(1+np.sqrt(np.maximum(0, 1-radius2))))
    np.testing.assert_allclose(radius2*(pure-muller), x*x*(1-radius2), atol=1e-14)
    assert np.all(muller <= ensemble+1e-14) and np.all(ensemble <= pure+1e-14)
    for name, value in [("Pure", pure), ("Ensemble", ensemble), ("Muller", muller)]:
        data.append(curve("rdm"+name+tag, p, value))


# Chapter 28. Compare analytic expressions with independent diagonalizations.
u = np.linspace(0, 8, 201)
c = np.hypot(u, 4)
q = 2/np.maximum(u, 2)
q0 = 4/(u+c)
np.testing.assert_allclose((u*q0**2-4*q0)/(1+q0**2), (u-c)/2)
for label, vals in [("HF", q), ("VAP", q0), ("Spin", 1-q*q),
                    ("Double", q*q/2), ("Exact", (1-u/c)/2),
                    ("Second", -u*u/16), ("Corr", (4-c)/2)]:
    data.append(curve("wf"+label, u, vals))
x = np.linspace(0, 1, 161)
data.append(curve("wfDet", x, 1.5*x*x-2*x))
data.append(curve("wfSing", x, (3*x*x-4*x)/(1+x*x)))
t = np.linspace(0, .5, 151)
c = np.hypot(1, 4*t)
for label, vals in [("Bind", 8/(1+c)), ("Project", 4/(1+4*t*t)),
                    ("Error", 512/((1+4*t*t)*(1+c)**3)),
                    ("Finite", (4*t-c)/2), ("Pole", -1/(16*t[1:]))]:
    data.append(curve("wf"+label, t[-len(vals):], vals))
np.testing.assert_allclose(8/(1+c)-4/(1+4*t*t),
                           512*t**4/((1+4*t*t)*(1+c)**3), atol=1e-14)
u = np.linspace(0, 12, 241)
e = u-2-np.sqrt(4+u*u/2)
e0 = u-np.hypot(u, 4)
for v, y, z in zip(u, e, e0):
    h = np.array([[v/2-2, v/2], [v/2, v/2+2]])
    total = np.kron(h, np.eye(2))+np.kron(np.eye(2), h)
    np.testing.assert_allclose([np.linalg.eigvalsh(a)[0] for a in
                                (total[:3, :3], total)], [y, z], atol=1e-13)
for label, vals in [("Pair", e), ("Both", e0), ("CID", np.minimum(e, 0))]:
    data.append(curve("wf"+label, u, vals))


# Chapter 29. U/t = 3 gives removal and addition weights 9/10 and 1/10.
x = np.linspace(-1.5, 6.5, 481)
for h, name in [(.48, "Wide"), (.18, "Narrow")]:
    line = .9/(x+1j*h)+.1/(x+1j*h-5)
    np.testing.assert_allclose(line, (x+1j*h-4.5)/((x+1j*h-2.5)**2-6.25))
    data.append(curve("gf"+name, x, -line.imag/np.pi))
u = np.linspace(0, 8, 201)
c = np.hypot(u, 4)
for name, y in [("Odd", (u+c)/2), ("Even", c), ("Charge", c-2), ("Triplet", (c-u)/2)]:
    data.append(curve("gf"+name, u, y))
s = np.linspace(0, 9, 181)
R = np.sqrt(4+s)
y = (10+s)/((4+s)**2+4)
local = np.zeros_like(y, dtype=complex)
for e in [-1, 1]:
    p = np.array([e-R, e+R])
    w = np.array([.5+e/R, .5-e/R])
    for n, val in enumerate([1, -e, 1+s]):
        np.testing.assert_allclose((w*p**n).sum(axis=0), val)
    g = (w/(1j-p)).sum(axis=0)
    np.testing.assert_allclose(g*(1j+e-s/(1j-3*e)), 1)
    local += g/2
np.testing.assert_allclose(local, -1j*y)
for name, z in [("Gap", 2*(R-1)), ("Bond", 1/R), ("Pos", y), ("Neg", -y)]:
    data.append(curve("gf"+name, s, z))
v = np.linspace(-3, 3, 181)
for name, w in [("Low", .5), ("Mid", 1), ("High", 2)]:
    data.append(curve("gf"+name, v, 2*v/(w*w+1+v*v)))
a = np.linspace(0, 5, 201)
data.append(curve("gfSource", a, a/(1+a*a)))


# Chapter 30. Dimer bounds and an independent field diagonalization.
u = np.linspace(3, 12, 181)
low, high = -1-4/(u*(u-2)), -1/(1+4/u**2)
exact = -2*u/(u+np.hypot(u, 4))
assert np.all((low < exact) & (exact < high))
for name, val in [("Lower", low), ("Upper", high), ("Exact", exact)]:
    data.append(curve("ex"+name, u, val))
mu = np.linspace(-2, 10, 241)
energies = np.array([0, -1, 4-np.sqrt(20), 7, 16])
grand = energies[:, None]-np.arange(5)[:, None]*mu
assert np.all(np.argmin(grand[:, (mu>2) & (mu<6)], axis=0)==2)
for tag, e in zip(["Empty", "One", "Two", "Three", "Full"], grand):
    data.append(curve("exGrand"+tag, mu, e+2*mu))
h = np.linspace(0, .35, 241)
c = np.linspace(0, 2, 241)
for t, label in [(.4, "Fast"), (.2, "Medium"), (.08, "Slow")]:
    j = (np.hypot(1, 4*t)-1)/2
    for field, argument, tag in [(h, h, "Field"), (c*j, c, "Scale")]:
        H = np.zeros((len(field), 3, 3))
        H[:, 0, 0] = 1
        H[:, 0, 1] = H[:, 1, 0] = -2*t
        H[:, 1, 2] = H[:, 2, 1] = -field
        energies, states = np.linalg.eigh(H)
        x = -energies[:, 0]
        np.testing.assert_allclose(x, 4*t*t/(1+x)+field**2/x)
        m = 2*states[:, 1, 0]*states[:, 2, 0]
        b = field/x
        np.testing.assert_allclose(m, 2*b/(1+(2*t/(1+x))**2+b*b), atol=1e-14)
        data.append(curve("ex"+tag+label, argument, m))
data.append(curve("exScaleLimit", c, 2*c/np.sqrt(1+4*c*c)))
for n, name in [(4, "Small"), (12, "Large")]:
    h = np.r_[0, np.cumsum(1/np.arange(1, n+1))]
    data.append(curve("exHarm"+name, np.arange(n+1), 1-h/h[-1]))


# Chapter 31. Check the fragment projector, the exact diagonal bath,
# and the local samples by diagonalizing the four-site chain.
x = np.linspace(0, 3, 181)
d = 1/np.hypot(1, x)
for name, y in [("Plus", (1+d)/2), ("Minus", (1-d)/2), ("Singular", x*d/2)]:
    data.append(curve("bath"+name, x, y))
data.append(curve("bathCoupling", (1-np.cos(x*np.pi/3))/2, np.sin(x*np.pi/3)/2))
x = np.linspace(0, 10, 161)
for name, (a, b, c) in zip(["A", "B", "C"], [(1, 1, 1), (2, 2, 2), (1, 2, 3)]):
    h = -np.diag([a,b,c], 1)-np.diag([a,b,c], -1)
    E, V = np.linalg.eigh(h)
    P = V[:, :2] @ V[:, :2].T
    if name == "A":
        P0 = P
        np.testing.assert_allclose(E, [-1.618034, -.618034, .618034, 1.618034], atol=1e-6)
    np.testing.assert_allclose(P, P0, atol=1e-14)
    energy = np.hypot(b,c)
    z = np.linspace(-4, 4, 81)+.67j
    g = (V[0]**2/(z[:, None]-E)).sum(1)
    delta = a*a/energy**2*(c*c/z+.5*b*b*(1/(z-energy)+1/(z+energy)))
    np.testing.assert_allclose(g*(z-delta), 1, atol=1e-13)
    y = a*a*(x+c*c)/(x+energy**2)
    for i in [16,64,144]:
        w = np.sqrt(x[i])
        sample = (V[0]**2/(1j*w-E)).sum()
        np.testing.assert_allclose((-1j*w)/sample-x[i], y[i], atol=1e-13)
    data.append(curve("bath"+name, x, y))


# Chapter 32. Local polynomial comparison and the thermal crossover.
from math import comb
y = np.linspace(0, 1, 241)
p = sum(comb(24, j)*y**j*(1-y)**(24-j) for j in range(12))
env = (4*y*(1-y))**12
assert np.all(abs(p-(y < 0.5)) <= env + 1.e-13)
data.extend([curve("volpoly", y, p), curve("volenv", y, env)])
c = np.linspace(.04, 6, 250)
x = np.exp(-c[:,None]*np.pi*(np.arange(220)+.5))
profile = c*(x/(1+x)**2).sum(axis=1)
assert abs(profile[0]-1/(2*np.pi)) < 1.e-10
data.append(curve("volK", c, profile))
m = 8
c = np.arange(.25,6.1,.25)
e = 2*np.sin(np.pi/(2*m)*(np.arange(m)+.5))
x = np.exp(-m*c[:,None]*e)
data.append(curve("volFinite", c, c*(x/(1+x)**2).sum(axis=1)))


# Chapter 33. A ring of unit circumference and a two-fragment bond.
x = np.linspace(0, 1, 241)
def periodic_wave(x):
    return .74*np.cos(2*np.pi*x) + .36*np.sin(6*np.pi*x)
nodes = np.arange(9)/9
samples = periodic_wave(nodes)
assert np.isclose(np.mean(samples**2), np.mean(periodic_wave(x[:-1])**2))
data.append(curve("meshPolynomial", x, periodic_wave(x)))
data.append(curve("meshSample", np.repeat(np.arange(10)/9, 2)[1:-1],
                  np.repeat(samples, 2)))
data.append(curve("meshNodes", nodes, samples))
for m, label in [(8,"Eight"), (16,"Sixteen")]:
    edges = np.arange(m+1)/m
    avg = 1+.68*m*np.diff(np.sin(2*np.pi*edges))/(2*np.pi)
    assert np.isclose(avg.mean(),1)
    data.append(curve("mesh"+label,np.repeat(edges,2)[1:-1],np.repeat(avg,2)))

# Bond-axis profiles with alpha=1, beta=2 and crossing at the origin.
z = np.linspace(-1.25, 1.25, 251)
p = 1/(1+np.exp(6*z))
base = .5*p+2*(1-p)
excess = 9/8/np.cosh(3*z)**2
assert np.allclose(base+excess,2.5-(3*p-1)**2/2)
data.extend([curve("molBackground", z, base),curve("molFull", z, base+excess),
             curve("molFraction", z, p),curve("molExtra", z, excess)])
z = np.linspace(-1,1,481)
for a,name in [(1,"One"),(2,"Two")]:
    rho = 2*a*np.cosh(2*a*z)/np.sinh(2*a)
    wall = a**2/2/np.cosh(2*a*z)**2
    assert abs(np.sum((rho[:-1]+rho[1:])*np.diff(z)/2)-2) < .0002 and np.isclose(wall.max(),a*a/2)
    data.extend([curve("molDensity"+name, z, rho),curve("molWall"+name,z,wall)])
p = np.linspace(0,1,201)
target = .5*p+2*(1-p)+4.5*p*(1-p)
data.append(curve("molLimit",p,target))
def tail_ratio(t):
    return np.sqrt(p*np.exp(-2*t)+(1-p)*np.exp(4*t))
err = []
for h, label in [(1,"One"),(.5,"Half"),(.125,"Fine")]:
    vh = (tail_ratio(h)+tail_ratio(-h)-2)/(2*h*h)
    low = (p*np.cosh(h)+(1-p)*np.cosh(2*h)-1)/(h*h)
    assert np.all(vh[1:-1]>low[1:-1]) and np.allclose(vh[[0,-1]],low[[0,-1]])
    err.append(np.max(np.abs(vh-target)))
    data.append(curve("molMesh"+label,p,vh))
assert err[2]<err[1]<err[0]

(HERE / "curves.tex").write_text("% Generated by figures.py\n" + "".join(data))
