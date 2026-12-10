"""Figure 1 for the F2[X] even-slice Chowla manuscript.

a  the saving rate delta(theta) = min(theta - 1/2, (1 - theta)/2)
b  polynomial loss vs pure exponential, for s = 3 and theta = 2/3
c  the explicit constant K = N!/c^N
"""
import math

import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

plt.rcParams.update({
    "font.family": "serif",
    "font.serif": ["Times New Roman", "DejaVu Serif"],
    "mathtext.fontset": "stix",
    "font.size": 8.4,
    "axes.linewidth": 0.6,
    "xtick.major.width": 0.6,
    "ytick.major.width": 0.6,
    "xtick.major.size": 2.6,
    "ytick.major.size": 2.6,
    "legend.frameon": False,
    "legend.fontsize": 7.0,
    "legend.handlelength": 1.8,
    "axes.labelsize": 8.4,
    "axes.titlesize": 8.6,
    "savefig.dpi": 600,
})

LN2 = math.log(2.0)


def delta(theta):
    return min(theta - 0.5, (1.0 - theta) / 2.0)


def Cexp(s):
    return max(2.0, math.sqrt(6.0 * s) - 1.0)


def constK(s, theta):
    c = delta(theta) * LN2 / 2.0
    N = math.ceil(Cexp(s))
    return math.factorial(N) / c ** N, c, N


fig = plt.figure(figsize=(6.45, 2.55))
gs = fig.add_gridspec(1, 3, wspace=0.46, left=0.085, right=0.988, top=0.855, bottom=0.185)

# ---------------------------------------------------------------- panel a
ax = fig.add_subplot(gs[0, 0])
th = np.linspace(0.5001, 0.9999, 500)
d = np.minimum(th - 0.5, (1 - th) / 2)
ax.plot(th, d, color="#2b2b2b", lw=1.0)
ax.fill_between(th, 0, d, color="#c3d4e8", alpha=0.95, lw=0)
ax.axvline(2 / 3, color="#b03030", lw=0.8, ls=(0, (4, 1.8)))
ax.plot([2 / 3], [1 / 6], marker="o", ms=2.6, mfc="white", mec="#b03030",
        mew=0.7, zorder=5)
ax.annotate(r"$\theta=2/3,\ \delta=1/6$", xy=(2 / 3, 1 / 6),
            xytext=(0.545, 0.128), fontsize=6.9,
            arrowprops=dict(arrowstyle="->", lw=0.45, color="#2b2b2b"))
ax.set_xlim(0.5, 1.0); ax.set_ylim(0, 0.19)
ax.set_xlabel(r"$\theta$")
ax.set_ylabel(r"$\delta_\theta$")
ax.set_title("saving rate", pad=3)

# ---------------------------------------------------------------- panel b
ax = fig.add_subplot(gs[0, 1])
s0, th0 = 3, 2 / 3
K0, c0, N0 = constK(s0, th0)
m = np.arange(2, 401)
poly = m ** Cexp(s0) * 2.0 ** (-delta(th0) * m)
pure = K0 * np.exp(-c0 * m)
ax.plot(m, poly, color="#b03030", lw=1.0, label=r"$m^{C_s}2^{-\delta_\theta m}$")
ax.plot(m, pure, color="#2b2b2b", lw=1.0, label=r"$K\,e^{-c m}$")
ax.set_yscale("log")
ax.set_xlim(2, 400)
ax.set_xlabel(r"$m$")
ax.set_ylabel("bound")
ax.legend(loc="upper right", handletextpad=0.6, borderaxespad=0.25)
ax.set_title(r"polynomial loss $\to$ exponential", pad=3)
ax.text(200, 1e3, r"$s=3,\ \theta=2/3$", fontsize=6.9)

# ---------------------------------------------------------------- panel c
ax = fig.add_subplot(gs[0, 2])
Ns = np.arange(1, 13)
for theta, col, ls in ((2 / 3, "#2b2b2b", "-"), (0.6, "#3c6e9f", (0, (4, 1.8))),
                       (0.9, "#4a8c5a", (0, (1, 1.5)))):
    cc = delta(theta) * LN2 / 2
    ax.plot(Ns, [math.factorial(int(n)) / cc ** n for n in Ns], color=col,
            lw=0.9, ls=ls, label=rf"$c={cc:.4f}$ ($\theta={theta:.2f}$)")
for s in (1, 2, 3, 5, 10):
    kk, cc, nn = constK(s, 2 / 3)
    ax.plot([nn], [kk], marker="o", ms=2.4, mfc="white", mec="#2b2b2b",
            mew=0.6, zorder=5)
ax.set_yscale("log")
ax.set_xlim(1, 12)
ax.set_xlabel(r"$N=\lceil C_s\rceil$")
ax.set_ylabel(r"$K=N!/c^{N}$")
ax.legend(loc="upper left", handletextpad=0.6, borderaxespad=0.25,
          labelspacing=0.28)
ax.set_title("explicit constant", pad=3)

for lbl, a in zip("abc", fig.axes):
    a.text(-0.03, 1.05, lbl, transform=a.transAxes, fontsize=9,
           fontweight="bold", va="bottom", ha="right")

fig.savefig(r"E:\科研\F2tEvenSlicesChowlaCN\fig\fig1.png", bbox_inches="tight",
            facecolor="white")

print("delta(2/3) =", delta(2 / 3))
for s in (1, 2, 3, 5, 10):
    k, c, n = constK(s, 2 / 3)
    print(f"s={s}: C_s={Cexp(s):.4f} N={n} c={c:.6f} K={k:.4g}")
print("theta=0.6 -> c=%.6f ; theta=0.9 -> c=%.6f" % (delta(0.6) * LN2 / 2, delta(0.9) * LN2 / 2))
print("ratio poly/pure at m=400: %.6f" % (pure[-1] / poly[-1]))
print("ratio poly/pure at m=2: %.6f" % (pure[0] / poly[0]))