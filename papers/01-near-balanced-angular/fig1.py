"""Figure 1 for the near-balanced angular window manuscript.

a  the window as a wedge in the (log q, log r/q) plane, with the critical hyperbola
b  the three discarded channels against the Hardy-Littlewood scale
c  the constant certificate 5.8 ln(53/47) < 0.697 < 5.802 ln(53/47)
"""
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
    "legend.handlelength": 1.7,
    "axes.labelsize": 8.4,
    "axes.titlesize": 8.6,
    "savefig.dpi": 600,
})

SLOPE = 6 / 53
L = np.log(53 / 47)
C1, C2 = 58 / 10, 5802 / 1000
TARGET = 697 / 1000

fig = plt.figure(figsize=(6.45, 2.55))
gs = fig.add_gridspec(1, 3, wspace=0.42, left=0.082, right=0.986, top=0.855, bottom=0.185)

# ---------------------------------------------------------------- panel a
ax = fig.add_subplot(gs[0, 0])
x = np.linspace(0.6, 12.4, 400)
ax.fill_between(x, -SLOPE * x, 0, color="#c3d4e8", lw=0, alpha=0.95,
                label=r"window $\mathcal{W}$")
ax.plot(x, np.zeros_like(x), color="#2b2b2b", lw=0.9)
ax.plot(x, -SLOPE * x, color="#b03030", lw=1.0)
for logN, ls in ((6.0, (0, (4, 1.8))), (12.0, (0, (1, 1.5)))):
    xx = np.linspace(logN / 2, 12.4, 200)
    ax.plot(xx, logN - 2 * xx, color="#3c6e9f", lw=0.8, ls=ls,
            label=r"$rq=N$" if logN == 12.0 else None)
    xc = 0.53 * logN
    ax.plot([xc], [-0.06 * logN], marker="o", ms=2.3, mfc="white",
            mec="#2b2b2b", mew=0.55, zorder=5)

ax.set_xlim(0.6, 12.4); ax.set_ylim(-1.9, 0.42)
ax.set_xlabel(r"$\log_{10}q$")
ax.set_ylabel(r"$\log_{10}(r/q)$")
ax.set_xticks([2, 5, 8, 11])
ax.set_yticks([-1.5, -1.0, -0.5, 0])
ax.text(8.4, -0.10, r"$r=q$", fontsize=7.1, color="#2b2b2b")
ax.text(7.6, -1.72, r"$r/q=q^{-6/53}$", fontsize=6.9,
        color="#b03030")
ax.annotate(r"$q=N^{0.53}$", xy=(6.36, -0.72), xytext=(6.95, -1.32),
            fontsize=6.8,
            arrowprops=dict(arrowstyle="->", lw=0.45, color="#2b2b2b"))
ax.legend(loc="lower left", handletextpad=0.9, handlelength=2.4,
          borderaxespad=0.35, frameon=True, facecolor="white",
          edgecolor="none", framealpha=0.95)
ax.set_title("angular window", pad=3)

# ---------------------------------------------------------------- panel b
ax = fig.add_subplot(gs[0, 1])
N = np.logspace(3, 30, 800)
lnN = np.log(N)
ax.plot(N, N / lnN**2, color="#2b2b2b", lw=1.0, label=r"$\mathfrak{s}(N)\sim N/\ln^2N$")
ax.plot(N, 3 * np.sqrt(N), color="#b03030", lw=1.0,
        label=r"$T+2\sqrt{N},\ T=\sqrt{N}$")
ax.plot(N, N**0.25 + 2 * np.sqrt(N), color="#3c6e9f", lw=0.9, ls=(0, (4, 1.8)),
        label=r"$T+2\sqrt{N},\ T=N^{1/4}$")
ax.plot(N, lnN / np.log(2), color="#4a8c5a", lw=0.9, ls=(0, (1, 1.5)),
        label=r"$\omega(N)\leq\log_2N$")
ax.set_xscale("log"); ax.set_yscale("log")
ax.set_xlim(1e3, 1e30); ax.set_ylim(2, 4e29)
ax.set_xlabel(r"$N$")
ax.set_ylabel("counting scale")
ax.legend(loc="upper left", handletextpad=0.6, borderaxespad=0.25,
          labelspacing=0.3)
ax.set_title("discarded mass vs. main scale", pad=3)

# ---------------------------------------------------------------- panel c
ax = fig.add_subplot(gs[0, 2])
lo, hi = C1 * L, C2 * L
ax.axvspan(lo, hi, color="#c3d4e8", alpha=0.95, lw=0)
ax.axvline(TARGET, color="#b03030", lw=1.2, zorder=4)
ax.annotate("", xy=(hi, 0.5), xytext=(lo, 0.5), zorder=3,
            arrowprops=dict(arrowstyle="<->", lw=0.8, color="#2b2b2b",
                            shrinkA=0, shrinkB=0))
ax.set_xlim(0.69674, 0.69712)
ax.set_ylim(0, 1)
ax.set_yticks([])
ax.set_xlabel("candidate constant")
for s in ("left", "right", "top"):
    ax.spines[s].set_visible(False)
ax.tick_params(axis="x", labelsize=7.0, pad=2)
ax.text(lo, 0.08, r"$0.696837$", fontsize=6.8, ha="center", va="bottom")
ax.text(hi, 0.92, r"$0.697077$", fontsize=6.8, ha="center", va="top")
ax.annotate(r"$0.697$", xy=(TARGET, 0.5), xytext=(TARGET + 0.00006, 0.28),
            fontsize=7.6, color="#b03030",
            arrowprops=dict(arrowstyle="->", lw=0.5, color="#b03030"))
ax.set_title("constant certificate", pad=3)

for lbl, a in zip("abc", fig.axes):
    a.text(-0.03, 1.05, lbl, transform=a.transAxes, fontsize=9,
           fontweight="bold", va="bottom", ha="right")

fig.savefig(r"E:\科研\NearBalancedAngularCN\fig\fig1.png", bbox_inches="tight",
            facecolor="white")
print("saved")