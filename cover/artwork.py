"""Generate the artwork of the cover. See README.md for how to change the cover.

    python3 cover/artwork.py                      front and back cover as they appear in the thesis
    python3 cover/artwork.py --spine 12 --bleed 3   in addition, the unfolded cover for the print shop (lengths in mm)
    python3 cover/artwork.py --solve              solve the equations of motion again instead of using worldlines.npz

The curves are the worldlines of N particles with l spin states, obtained by solving the equations of motion of the
elliptic spin Ruijsenaars--Schneider model (eq:eoms) numerically, with x_i = i*theta_i, real eta = g and the reality
condition c_i = -i a_i^dagger. Time runs upwards, in the frame where the mean position is at rest. The colors indicate the
spin state. The positions theta_i are 2*pi-periodic with 2*pi corresponding to the width of one page, so that the curves
continue without a seam from the back cover over the spine to the front cover.
"""
import argparse
from pathlib import Path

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
W, H = 210.0, 297.0                     # size of one page in mm
LINE, DOT = 6.4, 13.4                   # line width and diameter of the end points in pt
HERE = Path(__file__).resolve().parent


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


def solve():
    """Solve the equations of motion. Returns the positions theta_i(t) and the weights of the spin states."""
    sol = solve_ivp(rhs, (0, T), initial_data(), method="DOP853", rtol=1e-10, atol=1e-11, t_eval=np.linspace(0, T, samples))
    ref = lax_traces(sol.y[:, 0])
    err = max(np.max(abs(lax_traces(sol.y[:, k]) - ref) / abs(ref)) for k in range(0, samples, 100))
    print(f"relative change of the traces of the powers of the Lax matrix: {err:.1e}")
    x = sol.y[:N].real
    x = x - (x.mean(0) - x[:, 0].mean())
    a = abs(sol.y[N:].reshape(N, l, -1))**2
    return x, a / a.sum(1, keepdims=True)


def fade_out(X, y):
    """Fading of the curves on the back cover (0: full color, 1: paper), which rises towards the spine.

    X is the distance from the left edge of the back cover in mm.
    """
    start = 30 + 160 * np.clip((X - 135) / 73, 0, 1)**2
    s = np.clip((y - start) / 74, 0, 1)
    return s * s * (3 - 2 * s)


def draw(x, weight, filename, left, right, spine=0.0, bleed=0.0):
    """Draw the part left <= u <= right of the unfolded cover.

    u is the horizontal position in mm, where the front cover is 0 <= u <= W, the spine is -spine <= u <= 0 and the back
    cover is -spine-W <= u <= -spine.
    """
    width, height = right - left + 2 * bleed, H + 2 * bleed
    fig = plt.figure(figsize=(width / 25.4, height / 25.4), facecolor="#" + PAPER)
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(left - bleed, right + bleed), ax.set_ylim(-bleed, H + bleed), ax.axis("off")
    y = Y0 + (Y1 - Y0) * np.linspace(0, 1, x.shape[1])
    weight = weight**1.8                                # purer colors
    weight = weight / weight.sum(1, keepdims=True)
    paper, lab = hexrgb(PAPER), to_lab(np.array([hexrgb(h) for h in SPIN]))
    for i in np.argsort(-x[:, -1]):
        color = to_rgb(np.einsum("at,ac->tc", weight[i], lab))
        for k in range(-8, 9):
            u = (x[i] / (2 * np.pi) + k) * W
            if u.max() < left - bleed - 8 or u.min() > right + bleed + 8:
                continue
            s = np.where(u < -spine, fade_out(u + spine + W, y), 0)[:, None]
            c = color + (paper - color) * s
            visible = s[:, 0] < 1
            q = np.stack([u, y], 1)
            ax.plot(u, y, color=paper, lw=LINE + 2.6, solid_capstyle="butt")
            seg = visible[:-1] & visible[1:]
            ax.add_collection(LineCollection(np.stack([q[:-1], q[1:]], 1)[seg], colors=c[:-1][seg], linewidths=LINE, capstyle="projecting", zorder=2))
            if visible[-1]:
                ax.plot([u[-1]], [y[-1]], "o", ms=DOT, color=c[-1], mec=paper, mew=1.4, zorder=3)
    fig.savefig(filename, facecolor=fig.get_facecolor())
    plt.close(fig)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Generate the artwork of the cover (lengths in mm).")
    parser.add_argument("--spine", type=float, help="width of the spine")
    parser.add_argument("--bleed", type=float, default=3.0, help="bleed on all four sides (at most 5)")
    parser.add_argument("--solve", action="store_true", help="solve the equations of motion again")
    args = parser.parse_args()
    data = HERE / "worldlines.npz"
    if args.solve or not data.exists():
        x, weight = solve()
        np.savez_compressed(data, x=x.astype("f4"), weight=weight.astype("f4"))
    d = np.load(data)
    x, weight = d["x"].astype(float), d["weight"].astype(float)
    draw(x, weight, HERE / "artwork-front.pdf", 0, W)
    draw(x, weight, HERE / "artwork-back.pdf", -W, 0)
    if args.spine is not None:
        assert 0 <= args.bleed <= -Y0, "the curves only extend 5 mm below the page"
        draw(x, weight, HERE / "artwork-print.pdf", -W - args.spine, W, args.spine, args.bleed)
        (HERE / "dimensions.tex").write_text(
            "% written by artwork.py, lengths in mm\n"
            f"\\newcommand{{\\coverspine}}{{{args.spine:g}}}\n\\newcommand{{\\coverbleed}}{{{args.bleed:g}}}\n")
