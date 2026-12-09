"""Build the figures of Section 4 (Figures 1-2) (figures/*.pdf) from the tables in tables/, which make_tables.py builds from the
simulation logs (tables/compare.tex is assembled from the compare/ logs). Run from this folder: python3 make_figures.py."""
import re
import os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import FixedLocator, NullLocator, FuncFormatter

COL = {16: "#257de0", 64: "#f47230"}          # categorical slots 1-2 (validated palette)
MK = {16: "o", 64: "s"}
GRAY = "0.45"
plt.rcParams.update({"font.size": 9, "axes.spines.top": False, "axes.spines.right": False,
                     "pdf.fonttype": 42, "axes.titlesize": 8.5, "axes.titlelocation": "left"})


def rows(path):
    """Numeric rows of a LaTeX tabular: lists of floats (non-numeric cells dropped)."""
    out = []
    for line in open(path):
        if not line.strip().endswith("\\\\") or "multicolumn" in line or "$m$" in line or "gamma" in line and "&" in line and "SW" in line:
            continue
        cells = [c.strip() for c in line.strip()[:-2].split("&")]
        vals = []
        for c in cells:
            c = c.replace(",", "").replace("$", "")
            m = re.match(r"^(-?[\d.]+)", c)
            if m:
                vals.append(float(m.group(1)))
                m2 = re.search(r"\(([\d.]+)\)", c)
                if m2:
                    vals.append(float(m2.group(1)))
        if vals:
            out.append(vals)
    return out


def style(ax, xlabel, ylabel):
    ax.set_xlabel(xlabel); ax.set_ylabel(ylabel)
    ax.grid(axis="y", color="0.9", lw=0.6)


def logticks(ax, ticks, axis="y"):
    a = ax.yaxis if axis == "y" else ax.xaxis
    a.set_major_locator(FixedLocator(ticks)); a.set_minor_locator(NullLocator())
    a.set_major_formatter(FuncFormatter(lambda v, _: f"{v:g}"))


def label_end(ax, x, y, text, dy=0):
    ax.annotate(text, (x, y), xytext=(6, dy), textcoords="offset points", va="center", fontsize=8, color="0.15")


os.makedirs("figures", exist_ok=True)

# Figure 1: d = 4, (a) nu known (tables/d4.tex), (b) nu unknown (tables/d4_whittle.tex)
# d4 columns: m, a2, nfreq, kappa, exact, mean, se, sd, pred_H, refined, limit, SWp
# d4_whittle columns: m, a2, mean_k, sd_k, pred_k, mean_u, sd_u, pred_u, skew, sd_nu, edge
from matplotlib.lines import Line2D
RK = rows("tables/d4.tex")
RU = [x for x in rows("tables/d4_whittle.tex") if x[0] >= 24]   # nu unknown: Whittle estimate + one step; m >= 24
fig, ax = plt.subplots(1, 2, figsize=(6.6, 2.8))
for a, R, isd, ipred in ((ax[0], RK, 7, 9), (ax[1], RU, 6, 7)):
    for t in (16, 64):
        r = [x for x in R if x[1] == t]
        m = [x[0] for x in r]
        a.plot(m, [x[isd] for x in r], "o-", color=COL[t], ms=6, mec="white", mew=1, lw=1.5)
        a.plot(m, [x[ipred] for x in r], "--", color=COL[t], lw=1.3)
        label_end(a, m[-1], r[-1][isd], rf"true $\alpha^2={t}$", dy=3 if t == 16 else -3)
    a.set_xlim(14, 54); a.set_xticks([16, 24, 32, 40]); a.set_ylim(bottom=0)
    style(a, "grid size $m$ (points per axis)", r"standard deviation of $\hat\alpha^2$")
ax[0].legend(handles=[Line2D([], [], marker="o", color="0.3", lw=1.5, label="simulation"),
                      Line2D([], [], ls="--", color="0.3", lw=1.3, label="theory")],
             frameon=False, fontsize=8, loc="upper right")
ax[0].set_ylim(0, 36); ax[1].set_ylim(0, 50)
ax[0].set_title(r"(a) $d=4$: $\nu$ known"); ax[1].set_title(r"(b) $d=4$: $\nu$ unknown")
fig.tight_layout(); fig.savefig("figures/d4.pdf"); plt.close(fig)

# Figure 2: (a) comparison in d = 2 (tables/compare.tex, part (a)); (b) d = 1 mixture (tables/d1.tex)
R = rows("tables/compare.tex" if os.path.exists("tables/compare.tex") else "compare.tex")
d2 = [x for x in R if len(x) == 8]      # m, n, mean, sd, sd_pred, mle_mean, mle_sd, mle_pred
D1 = rows("tables/d1.tex")              # gamma, n, nf, mc_sd, exact_sd, pred_H, refined, limit, bias_sd, SWp
fig, ax = plt.subplots(1, 2, figsize=(6.6, 2.8))
a = ax[0]
n = [x[1] for x in d2]
for isd, ipred, c, name in ((3, 4, COL[16], "ours"), (6, 7, COL[64], "MLE, range fixed")):
    a.plot(n, [x[isd] for x in d2], "o-", color=c, ms=6, mec="white", mew=1, lw=1.5)
    a.plot(n, [x[ipred] for x in d2], "--", color=c, lw=1.3)
    label_end(a, n[-1], d2[-1][isd], name)
a.legend(handles=[Line2D([], [], marker="o", color="0.3", lw=1.5, label="simulation"),
                  Line2D([], [], ls="--", color="0.3", lw=1.3, label="theory")],
         frameon=False, fontsize=8, loc="upper right")
a.set_xticks(n); a.set_xlim(0, 3700); a.set_ylim(0, 0.24)
a.set_title(r"(a) $d=2$: estimators of $\phi$")
style(a, "number of observations $n$", r"standard deviation of $\hat\phi$")
a = ax[1]
for g, c, name in ((0.2, COL[16], r"$\gamma=0.2$"), (0.5, COL[64], r"$\gamma=0.5$")):
    r = [x for x in D1 if abs(x[0] - g) < 1e-9]
    nf = [x[2] for x in r]
    a.plot(nf, [x[3] for x in r], "o-", color=c, ms=6, mec="white", mew=1, lw=1.5)
    a.plot(nf, [x[6] for x in r], "--", color=c, lw=1.3)
    label_end(a, nf[-1], r[-1][3], name)
a.set_xscale("log"); a.set_xticks([128, 512, 2048]); a.set_xticklabels(["128", "512", "2048"]); a.minorticks_off()
a.set_xlim(100, 5000); a.set_ylim(0, 2.7)
a.set_title(r"(b) $d=1$: mixture coefficient $\mu_1$")
style(a, "number of frequencies $n_f$ (log scale)", r"standard deviation of $\hat\mu_1$")
fig.tight_layout(); fig.savefig("figures/compare.pdf"); plt.close(fig)
# Figure S1: confidence intervals for alpha^2, d = 4, nu known (log ../d4sim/coverage_d4.out, from coverage_d4.py):
# (a) mean plug-in sd / Monte Carlo sd, (b) coverage at nominal level 0.95
CV = []
for line in open("../d4sim/coverage_d4.out"):
    mm = re.search(r"m=\s*(\d+) alpha\^2=\s*([\d.]+) n=\d+ \| MC sd\s+([\d.]+)\s+mean plug-in sd\s+([\d.]+).*95%: ([\d.]+)", line)
    if mm:
        CV.append([float(x) for x in mm.groups()])      # m, a2, mc_sd, plugin_sd, cov95
fig, ax = plt.subplots(1, 2, figsize=(6.6, 2.8))
for a, f, ref in ((ax[0], lambda x: x[3]/x[2], 1.0), (ax[1], lambda x: x[4], 0.95)):
    a.axhline(ref, ls="--", color="0.3", lw=1.3)
    for t in (16, 64):
        r = [x for x in CV if x[1] == t]
        y = [f(x) for x in r]
        a.plot([x[0] for x in r], y, "o-", color=COL[t], ms=6, mec="white", mew=1, lw=1.5)
        label_end(a, r[-1][0], y[-1], rf"true $\alpha^2={t}$", dy=-9 if t == 16 else 6)
    a.set_xlim(14, 54); a.set_xticks([16, 24, 32, 40])
    a.yaxis.set_major_formatter(FuncFormatter(lambda v, _: f"{v:.2f}"))
ax[0].set_ylim(0.9, 1.3); ax[0].set_yticks([0.9, 1.0, 1.1, 1.2, 1.3])
ax[1].set_ylim(0.88, 1.0); ax[1].set_yticks([0.90, 0.95, 1.00])
style(ax[0], "grid size $m$ (points per axis)", "estimated sd / simulated sd")
style(ax[1], "grid size $m$ (points per axis)", "coverage")
ax[0].legend(handles=[Line2D([], [], marker="o", color="0.3", lw=1.5, label="simulation"),
                      Line2D([], [], ls="--", color="0.3", lw=1.3, label="theory")],
             frameon=False, fontsize=8, loc="upper right")
ax[0].set_title(r"(a) $d=4$: standard deviation"); ax[1].set_title(r"(b) $d=4$: coverage at level 0.95")
fig.tight_layout(); fig.savefig("figures/coverage.pdf"); plt.close(fig)
print("figures written: d4, compare, coverage")
