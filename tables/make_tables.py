"""Build LaTeX tables in tables/ from the simulation logs (run from this folder: python3 make_tables.py).
Simulations use the ball |k| <= 0.8 pi/h (Theorem grid) and a fixed taper; logs ../d4sim/ball_live_*.out, ../verify/ball_an_mc_*.out."""
import re, glob, os, math
os.makedirs('tables', exist_ok=True)
BALL_C, K0J, beta = 0.8, 2.0, 2.5
def lim_sd(m, kappa):
    # first-order limit of Corollary matern on [0,1)^4 (L = 1): Var = kappa (2pi)^4 / (beta^2 pi^2 log(N/K0)), N = 2 pi BALL_C m/2
    N = 2*math.pi*BALL_C*m/2; K0 = 2*math.pi*K0J
    return math.sqrt(kappa*(2*math.pi)**4/(beta**2*math.pi**2*math.log(N/K0)))
rows = []
for f in [g for g in glob.glob('../d4sim/ball_live_known_m*.out') if '_sf' not in g]:   # the clipping check (_sf4) is reported separately
    for line in open(f):
        m = re.match(r"m=\s*(\d+) alpha\^2=\s*([\d.]+) nfreq=\s*(\d+) kappa=([\d.]+) .*exact E\[a2\^\]=\s*([-\d.]+) \| MC mean\s+([-\d.]+) \(se ([\d.]+)\) sd\s+([\d.]+) asym sd\s+([\d.]+) ref sd\s+([\d.]+) \| skew ([-+\d.]+) exkurt ([-+\d.]+) SW p=([\d.]+)", line)
        if m: rows.append(m.groups())
rows.sort(key=lambda g: (int(g[0]), float(g[1])))
with open('tables/d4.tex', 'w') as t:
    t.write("\\begin{tabular}{rrrrrrrrrrr}\n\\toprule\n$m$ & $\\alpha^2$ & \\#freq. & $\\kappa_\\chi$ & $\\hat\\alpha^2$ at $\\E\\hat\\mu$ & MC mean (se) & MC sd & "
            "\\multicolumn{3}{c}{predicted sd} & SW $p$\\\\\n\\cmidrule(lr){8-10}\n & & & & & & & $\\mu_0^2\\kappa_\\chi H_N^{-1}$ & refined & limit & \\\\\n\\midrule\n")
    for (m, a2, nf, ka, ex, mm, se, sd, asd, rsd, sk, ek, sw) in rows:
        t.write(f"{m} & {float(a2):.0f} & {int(nf):,} & {float(ka):.2f} & {float(ex):.2f} & {float(mm):.2f} ({float(se):.2f}) & {float(sd):.2f} & "
                f"{float(asd):.2f} & {float(rsd):.2f} & {lim_sd(int(m), float(ka)):.2f} & {float(sw):.2f}\\\\\n")
    if not rows: t.write("\\multicolumn{11}{c}{(simulation running)}\\\\\n")
    t.write("\\bottomrule\n\\end{tabular}\n")
rows1 = []
for f, lab in [('../verify/ball_an_mc_06.out', '0.2'), ('../verify/ball_an_mc_075.out', '0.5')]:
    if not os.path.exists(f): continue
    for line in open(f):
        m = re.match(r"\s*n=\s*(\d+) J=\s*(\d+) \| mu1: exact bias ([-+\d.]+), exact sd ([\d.]+), asymptotic sd ([\d.]+), refined sd ([\d.]+), limit sd ([\d.]+), MC sd ([\d.]+) \| standardized: skew ([-+\d.]+) exkurt ([-+\d.]+) SW p=([\d.]+) \| bias/sd ([-+\d.]+)", line)
        if m: rows1.append((lab,) + m.groups())
with open('tables/d1.tex', 'w') as t:
    t.write("\\begin{tabular}{rrrrrrrrrr}\n\\toprule\n$\\gamma$ & $n$ & $n_f$ & MC sd & exact sd & $\\mu_0^2\\kappa_\\chi H_N^{-1}$ & refined & limit & bias/sd & SW $p$\\\\\n\\midrule\n")
    for (g, n, J, b, esd, asd, rsd, lsd, msd, sk, ek, sw, bs) in rows1:
        t.write(f"{g} & {n} & {J} & {float(msd):.2f} & {float(esd):.2f} & {float(asd):.2f} & {float(rsd):.2f} & {float(lsd):.2f} & {float(bs):+.2f} & {float(sw):.3f}\\\\\n")
    if not rows1: t.write("\\multicolumn{10}{c}{(simulation running)}\\\\\n")
    t.write("\\bottomrule\n\\end{tabular}\n")
print(len(rows), "d=4 rows;", len(rows1), "d=1 rows")
def unknown_nu_table(prefix, out):
    rowsu = []
    for f in sorted(glob.glob('../d4sim/' + prefix + 'm*.out'), key=lambda s: int(re.findall(r'm(\d+)', s)[0])):
        pred = {}
        pf = re.sub(prefix, 'ball_predict_', f)
        if os.path.exists(pf):
            for line in open(pf):
                mm = re.match(r"m=(\d+) alpha\^2=\s*([\d.]+) (known|unknown)\s*: predicted sd\(alpha\^2\) =\s*([\d.]+)", line)
                if mm: pred[(mm.group(2), mm.group(3))] = float(mm.group(4))
        for line in open(f):
            mm = re.match(r"m=(\d+) alpha\^2=\s*([\d.]+) \| known nu: mean\s+([-\d.]+) sd\s+([\d.]+) \| unknown nu: mean\s+([-\d.]+) sd\s+([\d.]+) skew ([-+\d.]+) SW p=([\d.]+) \| corr ([-\d.]+) \| nu_hat mean ([\d.]+) sd ([\d.]+) edge ([\d.]+)", line)
            if mm:
                g = mm.groups(); rowsu.append(g + (pred.get((g[1], 'known')), pred.get((g[1], 'unknown'))))
    with open(out, 'w') as t:
        t.write("\\begin{tabular}{rrrrrrrrrrr}\n\\toprule\n & & \\multicolumn{3}{c}{$\\nu$ known} & \\multicolumn{4}{c}{$\\nu$ unknown} & & \\\\\n"
                "$m$ & $\\alpha^2$ & mean & sd & pred.\\ sd & mean & sd & pred.\\ sd & skew & sd$(\\hat\\nu)$ & edge\\\\\n\\midrule\n")
        for g in rowsu:
            pk = f"{g[12]:.2f}" if g[12] else "--"; pu = f"{g[13]:.2f}" if g[13] else "--"
            t.write(f"{g[0]} & {float(g[1]):.0f} & {float(g[2]):.2f} & {float(g[3]):.2f} & {pk} & {float(g[4]):.2f} & {float(g[5]):.2f} & {pu} & {float(g[6]):+.2f} & {float(g[10]):.3f} & {float(g[11]):.2f}\\\\\n")
        if not rowsu: t.write("\\multicolumn{11}{c}{(simulation running)}\\\\\n")
        t.write("\\bottomrule\n\\end{tabular}\n")
    print(len(rowsu), prefix, "rows")

unknown_nu_table('ball_live_unknown_', 'tables/d4_unknown_nu.tex')
unknown_nu_table('ball_live_whittle_', 'tables/d4_whittle.tex')
