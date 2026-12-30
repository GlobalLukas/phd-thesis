"""Generate the artwork of the front and back cover (figures/cover-front.pdf, figures/cover-back.pdf).

The curves are the worldlines of N particles with l spin states, obtained by solving the equations of motion of the
elliptic spin Ruijsenaars--Schneider model (eq:eoms) numerically, with x_i = i*theta_i, real eta = g and the reality
condition c_i = -i a_i^dagger. Time runs upwards, in the frame where the mean position is at rest. The colors indicate the
spin state. The positions theta_i are 2*pi-periodic, so that the curves continue from the back to the front cover.

Usage: python3 bin/cover.py (from the root of the repository; needs numpy, scipy and matplotlib)
"""
import numpy as np
import matplotlib
matplotlib.use("pdf")
import matplotlib.pyplot as plt
from matplotlib.collections import LineCollection
from scipy.integrate import solve_ivp

N, l, g, p = 14, 3, 0.6, 0.08   # particles, spin states, coupling constant, elliptic nome
T, samples, seed = 23.4375, 1500, 3
PAPER = "FAF8F4"
SPIN = ["EB4A3A", "4036B0", "00A38D"]   # figred, figblue, figgreen
Y0, Y1 = -5.0, 190.0                    # vertical extent of the curves in mm


def E1(w):
    """Logarithmic derivative of the odd theta function (appendix A)."""
    s = 0.5 * (w + 1) / (w - 1)
    for n in range(1, 14):
        s = s - p**n * w / (1 - p**n * w) + (p**n / w) / (1 - p**n / w)
    return s


def theta(w):
    r = w - 1                                           # up to the factor w^(-1/2), which cancels in Phi
    for n in range(1, 14):
        r = r * (1 - p**n * w) * (1 - p**n / w) / (1 - p**n)**2
    return r


def Phi(z, w):
    """Kronecker elliptic function."""
    return theta(z * w) / (theta(z) * theta(w))


def spins(y):
    x, a = y[:N].real, y[N:].reshape(N, l)
    return x, a, -1j * (a @ a.conj().T)                 # f_ij = a_i c_j


def rhs(t, y):
    x, a, f = spins(y)
    d = x[:, None] - x[None, :]
    w = np.exp(1j * d)
    np.fill_diagonal(w, 2)
    V = E1(w) - E1(np.exp(1j * d - g))
    np.fill_diagonal(V, 0)
    M = V * f
    gauge = -M.sum(1).real                              # rescaling symmetry a_i -> k_i a_i, c_i -> c_i / k_i
    da = (M.sum(1) + gauge)[:, None] * a - M @ a
    return np.concatenate([(1j * f.diagonal()).real + 0j, da.ravel()])


def lax_traces(y, z=0.31 + 0.17j):
    x, _, f = spins(y)
    L = Phi(z, np.exp(1j * (x[:, None] - x[None, :]) - g)) * f
    return np.array([np.trace(np.linalg.matrix_power(L, n)) for n in range(1, N + 1)])


def initial_data():
    r = np.random.default_rng(seed)
    x = np.arange(N) * 2 * np.pi / N + 0.25 * r.normal(size=N) * 2 * np.pi / N
    a = np.zeros((N, l), complex)
    for i in range(N):
        v = np.exp(1j * r.uniform(0, 6.28, l)) * 0.22
        v[i % 3] = np.exp(1j * r.uniform(0, 6.28))
        a[i] = v / np.linalg.norm(v) * 0.4 * np.exp(r.normal() * 0.5)
    return np.concatenate([x + 0j, a.ravel()])


# mixing of the spin colors in the perceptual color space OKLab
M1 = np.array([[.4122214708, .5363325363, .0514459929], [.2119034982, .6806995451, .1073969566], [.0883024619, .2817188376, .6299787005]])
M2 = np.array([[.2104542553, .7936177850, -.0040720468], [1.9779984951, -2.4285922050, .4505937099], [.0259040371, .7827717662, -.8086757660]])


def hexrgb(h):
    return np.array([int(h[i:i + 2], 16) / 255 for i in (0, 2, 4)])


def to_lab(c):
    lin = np.where(c <= .04045, c / 12.92, ((c + .055) / 1.055)**2.4)
    return np.cbrt(lin @ M1.T) @ M2.T


def to_rgb(L):
    lin = (L @ np.linalg.inv(M2).T)**3 @ np.linalg.inv(M1).T
    return np.clip(np.where(lin <= .0031308, lin * 12.92, 1.055 * np.clip(lin, 0, None)**(1 / 2.4) - .055), 0, 1)


def fade_out(X, y):
    """Fading of the curves on the back cover (0: full color, 1: paper), which rises towards the spine on the right."""
    start = 30 + 160 * np.clip((X - 135) / 73, 0, 1)**2
    s = np.clip((y - start) / 74, 0, 1)
    return s * s * (3 - 2 * s)


def draw(sol, filename, back=False):
    """Draw the worldlines on an A4 page."""
    fig = plt.figure(figsize=(210 / 25.4, 297 / 25.4), facecolor="#" + PAPER)
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(0, 210), ax.set_ylim(0, 297), ax.axis("off")
    x = sol.y[:N].real
    x = x - (x.mean(0) - x[:, 0].mean())
    a = sol.y[N:].reshape(N, l, -1)
    y = Y0 + (Y1 - Y0) * sol.t / sol.t[-1]
    weight = (abs(a)**2 / (abs(a)**2).sum(1, keepdims=True))**1.8
    weight /= weight.sum(1, keepdims=True)
    paper, lab = hexrgb(PAPER), to_lab(np.array([hexrgb(h) for h in SPIN]))
    for i in np.argsort(-x[:, -1]):
        color = to_rgb(np.einsum("at,ac->tc", weight[i], lab))
        for k in range(-4, 5):
            X = (x[i] / (2 * np.pi) + k) * 210
            if X.max() < -8 or X.min() > 218:
                continue
            q, c = np.stack([X, y], 1), color
            if back:
                s = fade_out(X, y)[:, None]
                q, c = q[s[:, 0] < 1], (color + (paper - color) * s)[s[:, 0] < 1]
                if len(q) < 2:
                    continue
            ax.plot(X, y, color=paper, lw=9, solid_capstyle="butt")
            near = np.abs(np.diff(q[:, 1])) < 1        # do not connect the parts between which the curve has faded out
            ax.add_collection(LineCollection(np.stack([q[:-1], q[1:]], 1)[near], colors=c[:-1][near], linewidths=6.4, capstyle="projecting", zorder=2))
            if q[-1, 1] == y[-1]:
                ax.plot([X[-1]], [y[-1]], "o", ms=13.4, color=c[-1], mec=paper, mew=1.4, zorder=3)
    fig.savefig(filename, facecolor=fig.get_facecolor())
    plt.close(fig)


if __name__ == "__main__":
    sol = solve_ivp(rhs, (0, T), initial_data(), method="DOP853", rtol=1e-10, atol=1e-11, t_eval=np.linspace(0, T, samples))
    ref = lax_traces(sol.y[:, 0])
    err = max(np.max(abs(lax_traces(sol.y[:, k]) - ref) / abs(ref)) for k in range(0, samples, 100))
    print(f"relative change of the traces of the powers of the Lax matrix: {err:.1e}")
    draw(sol, "figures/cover-front.pdf")
    draw(sol, "figures/cover-back.pdf", back=True)
