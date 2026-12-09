"""Figures and performance tables of Section V from the stored closed-loop data (linear axes)."""
from pathlib import Path
import json
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT = Path(__file__).resolve().parents[1]
D = ROOT / "simulation" / "data"
load = lambda n: np.genfromtxt(D / n, delimiter=",", names=True)
# Styles are chosen to remain distinguishable in a grayscale print: every curve differs from its neighbors
# in line style or in lightness, and reference signals are black dashed lines drawn on top of the responses.
C = {"ofb": "#1f57b0", "nos": "#e0762a", "sfb": "#000000", "ref": "#52514e", "c2": "#19a89b"}
# Components of one signal differ in hue, in lightness, and in a sparse marker (filled circle, hollow square).
M1 = dict(marker="o", ms=4.2, mfc=C["ofb"], mec=C["ofb"])
M2 = dict(marker="s", ms=4.2, mfc="white", mec=C["c2"], mew=1.2)
REF = dict(color="#000000", ls=(0, (4, 3)), lw=0.9, zorder=5)
LAB = {"ofb": "Developed", "nos": r"Developed, $\beta_1=0$", "sfb": "State-feedback RISE"}
LS = {"ofb": "-", "nos": "-.", "sfb": (0, (1, 1.6))}
LW = {"ofb": 1.5, "nos": 1.1, "sfb": 1.2}
SHORT = {"ofb": "Developed", "nos": r"$\beta_1=0$", "sfb": "State feedback"}
plt.rcParams.update({"font.family": "serif", "font.size": 8, "axes.labelsize": 8, "legend.fontsize": 7,
                     "axes.spines.top": False, "axes.spines.right": False, "pdf.fonttype": 42,
                     "axes.grid": True, "grid.alpha": 0.2, "grid.linewidth": 0.5, "lines.linewidth": 1.1})
deg = np.degrees
nrm = lambda d, *k: np.sqrt(sum(d[c] ** 2 for c in k))
fmt = lambda v: ("%.2f" % v) if 0.1 <= abs(v) < 1000 else ("%.2e" % v).replace("e-0", "\\times10^{-").replace("e+0", "\\times10^{") + "}"
met = {}

# ---------------------------------------------------------------- two-link manipulator
R = {"ofb": load("ofb_h1e-7.csv"), "nos": load("nosign_h1e-7.csv"), "sfb": load("sfb_h1e-7.csv")}
ofb = R["ofb"]; t = ofb["t"]
s, c = np.sin(t), np.cos(t); w = 0.25 * np.exp(-s); xd = np.array([w * s, w * c])
def inset(a, box, xlim, ylim, draw, connectors=True):
    """Zoomed inset on linear axes; draw(axis) repeats the curves of the parent panel."""
    b = a.inset_axes(box); draw(b); b.set(xlim=xlim, ylim=ylim); b.tick_params(labelsize=6, length=2, pad=1.5)
    b.grid(True, alpha=0.2, linewidth=0.4)
    for s in b.spines.values(): s.set_visible(True); s.set_linewidth(0.6); s.set_color(C["ref"])
    if connectors: a.indicate_inset_zoom(b, edgecolor=C["ref"], alpha=0.6, linewidth=0.6)
    return b

fig, ax = plt.subplots(2, 2, figsize=(7.1, 3.9), constrained_layout=True)
a = ax[0, 0]
a.plot(t, deg(ofb["e1"] + xd[0]), color=C["ofb"], lw=2.0, markevery=(500, 1000), label=r"$x_1$", **M1); a.plot(t, deg(ofb["e2"] + xd[1]), color=C["c2"], lw=2.0, markevery=(500, 1000), **M2, label=r"$x_2$")
a.plot(t, deg(xd[0]), label=r"$x_{d,1}$, $x_{d,2}$", **REF); a.plot(t, deg(xd[1]), **REF)
a.set(xlabel="Time (s)", ylabel="Joint angle (deg)", title="(a)", xlim=(0, 10)); a.legend(ncol=3, frameon=False, loc="upper right", columnspacing=0.9)
a = ax[0, 1]
def errs(b):
    for k in ("nos", "ofb", "sfb"):
        b.plot(R[k]["t"], deg(nrm(R[k], "e1", "e2")), color=C[k], ls=LS[k], lw=LW[k], label=LAB[k])
errs(a); a.set(xlabel="Time (s)", ylabel=r"$\|e_1\|$ (deg)", title="(b)", xlim=(0, 20), ylim=(-3, 85)); a.legend(frameon=False, loc="upper right")
inset(a, [0.30, 0.17, 0.66, 0.34], (5, 20), (-0.15, 3.1), errs)
a = ax[1, 0]
a.plot(t, ofb["mu1"], color=C["ofb"], lw=2.0, markevery=(500, 1000), label=r"$\mu_1$", **M1); a.plot(t, ofb["mu2"], color=C["c2"], lw=2.0, markevery=(500, 1000), **M2, label=r"$\mu_2$")
a.plot(t, ofb["f1"], label=r"$f_1$, $f_2$", **REF); a.plot(t, ofb["f2"], **REF)
a.set(xlabel="Time (s)", ylabel=r"$f$, $\mu$ (rad/s$^2$)", title="(c)", xlim=(0, 10), ylim=(-27, 34)); a.legend(ncol=3, frameon=False, loc="upper right", columnspacing=0.9)
a = ax[1, 1]
def taus(b):
    b.plot(t, ofb["tau1"], color=C["ofb"], lw=1.3, label=r"$\tau_1$"); b.plot(t, ofb["tau2"], color=C["c2"], lw=1.3, ls=(0, (5, 1.5)), label=r"$\tau_2$")
taus(a); a.set(xlabel="Time (s)", ylabel=r"Torque (N$\cdot$m)", title="(d)", xlim=(0, 20), ylim=(-11, 40)); a.set_yticks([-10, 0, 10]); a.legend(frameon=False, loc="upper left", bbox_to_anchor=(0.03, 1.0))
b = inset(a, [0.42, 0.50, 0.55, 0.40], (0, 0.5), (-185, 40), taus, connectors=False); b.set_title("first 0.5 s", fontsize=6, pad=2)
fig.savefig(ROOT / "figures" / "two-link.pdf"); plt.close(fig)

m = t >= 10
rms = lambda v: float(np.sqrt(np.mean(v ** 2)))
tex = "\\setlength{\\tabcolsep}{2.5pt}\n\\begin{tabular}{lccc}\n\\toprule\nController & $\\|e_1\\|_{\\mathrm{RMS}}$ (deg) & $\\|\\dot e_1\\|_{\\mathrm{RMS}}$ (deg/s) & $\\|\\tau\\|_{\\mathrm{RMS}}$ (N$\\cdot$m)\\\\\n\\midrule\n"
for k in ("ofb", "nos", "sfb"):
    d = R[k]
    e, de, tau = deg(rms(nrm(d, "e1", "e2")[m])), deg(rms(nrm(d, "de1", "de2")[m])), rms(nrm(d, "tau1", "tau2")[m])
    tn = nrm(d, "tau1", "tau2"); en = deg(nrm(d, "e1", "e2"))
    met["twolink_" + k] = {"e_rms_deg": e, "de_rms_deg_s": de, "tau_rms": tau, "tau_peak": float(tn.max()), "e0_deg": float(en[0]),
                           "t_below_1deg": float(d["t"][np.where(en > 1)[0][-1]]) if (en > 1).any() else 0.0}
    tex += f"{LAB[k]} & ${fmt(e)}$ & ${fmt(de)}$ & ${tau:.2f}$\\\\\n"
(ROOT / "simulation" / "results-table.tex").write_text(tex + "\\bottomrule\n\\end{tabular}\n")
for h in ("1e-5", "1e-6", "1e-7"):
    d = load(f"ofb_h{h}.csv"); mm = d["t"] >= 10
    met[f"twolink_ofb_step_{h}"] = {"e_rms_deg": deg(rms(nrm(d, "e1", "e2")[mm])), "e2tilde_rms": rms(nrm(d, "vt1", "vt2")[mm])}
dd = deg(np.hypot(ofb["e1"] - R["sfb"]["e1"], ofb["e2"] - R["sfb"]["e2"])); et = nrm(ofb, "vt1", "vt2")
met["twolink_ofb_vs_sfb_max_deg"] = float(dd.max()); met["twolink_e2tilde_0"] = float(et[0])
met["twolink_e2tilde_t_below_0p01"] = float(t[np.where(et > 0.01)[0][-1]]); met["twolink_tau_absmax_after_0p5s"] = float(nrm(ofb, "tau1", "tau2")[t >= 0.5].max())
fmn = nrm(ofb, "ft1", "ft2"); met["twolink_f_minus_mu_t_below_1"] = float(t[np.where(fmn > 1.0)[0][-1]])
met["twolink_f_minus_mu_rms"] = rms(nrm(ofb, "ft1", "ft2")[m]); met["twolink_f_norm_max"] = float(nrm(ofb, "f1", "f2")[m].max())

# ---------------------------------------------------------------- unmanned underwater vehicle
U = {"ofb": load("uuv_ofb_h1e-7.csv"), "nos": load("uuv_nosign_h1e-7.csv"), "sfb": load("uuv_sfb_h1e-7.csv")}
u = U["ofb"]; t = u["t"]
pos = lambda d: nrm(d, "e1", "e2", "e3"); att = lambda d: deg(nrm(d, "e4", "e5", "e6"))
fig = plt.figure(figsize=(7.1, 3.9), constrained_layout=True); gs = fig.add_gridspec(2, 3)
a = fig.add_subplot(gs[0, 0], projection="3d")
a.plot(u["x"], u["y"], u["z"], color="#74aee8", lw=2.4, label="Developed")
a.plot(2 * np.cos(.5 * t), 2 * np.sin(.5 * t), .1 * t, label="Reference", **REF)
a.scatter([u["x"][0]], [u["y"][0]], [u["z"][0]], color="#000000", s=18, depthshade=False, zorder=6)
a.scatter([2], [0], [0], facecolors="white", edgecolors="#000000", linewidths=1.0, s=22, marker="s", depthshade=False, zorder=6)
a.set_xlabel("$x_1$ (m)", labelpad=-10); a.set_ylabel("$x_2$ (m)", labelpad=-10); a.set_zlabel("$x_3$ (m)", labelpad=-9)
a.tick_params(pad=-3, labelsize=6); a.set_title("(a)", y=0.98); a.legend(frameon=False, loc="upper left", bbox_to_anchor=(-0.32, 1.02), fontsize=6, handlelength=1.6, borderaxespad=0); a.view_init(24, -62)
def perr(b):
    for k in ("nos", "ofb", "sfb"): b.plot(U[k]["t"], pos(U[k]), color=C[k], ls=LS[k], lw=LW[k], label=LAB[k])
def aerr(b):
    for k in ("nos", "ofb", "sfb"): b.plot(U[k]["t"], att(U[k]), color=C[k], ls=LS[k], lw=LW[k], label=LAB[k])
a = fig.add_subplot(gs[0, 1]); perr(a); a.set(xlabel="Time (s)", ylabel=r"$\|e_{1,p}\|$ (m)", title="(b)", xlim=(0, 40), ylim=(-0.1, 2.75)); a.legend(frameon=False, loc="upper right")
inset(a, [0.30, 0.17, 0.66, 0.34], (10, 40), (-0.002, 0.034), perr)
a = fig.add_subplot(gs[0, 2]); aerr(a); a.set(xlabel="Time (s)", ylabel=r"$\|e_{1,a}\|$ (deg)", title="(c)", xlim=(0, 40))
a = fig.add_subplot(gs[1, 0])
a.plot(t, u["mu1"], color=C["ofb"], lw=2.0, markevery=(200, 400), label=r"$\mu_1$", **M1); a.plot(t, u["mu6"], color=C["c2"], lw=2.0, markevery=(200, 400), **M2, label=r"$\mu_6$")
a.plot(t, u["f1"], label=r"$f_1$, $f_6$", **REF); a.plot(t, u["f6"], **REF)
a.set(xlabel="Time (s)", ylabel=r"$f$, $\mu$", title="(d)", xlim=(0, 40), ylim=(-1.6, 2.2)); a.legend(ncol=3, frameon=False, loc="upper right", columnspacing=0.8, handlelength=1.4)
STY = ((C["ofb"], "-"), (C["c2"], (0, (5, 1.5))), ("#000000", (0, (1, 1.6))))
def frc(b):
    for i, (col, ls) in enumerate(STY): b.plot(t, u[f"tau{i+1}"], color=col, ls=ls, label=rf"$\tau_{i+1}$")
def mom(b):
    for i, (col, ls) in enumerate(STY): b.plot(t, u[f"tau{i+4}"], color=col, ls=ls, label=rf"$\tau_{i+4}$")
a = fig.add_subplot(gs[1, 1]); frc(a); a.set(xlabel="Time (s)", ylabel="Force (N)", title="(e)", xlim=(0, 40), ylim=(-420, 1450)); a.set_yticks([-400, 0, 400]); a.legend(frameon=False, loc="upper left", bbox_to_anchor=(0.03, 1.0), handlelength=1.4, labelspacing=0.2)
b = inset(a, [0.44, 0.52, 0.53, 0.38], (0, 2), (-600, 2700), frc, connectors=False); b.set_title("first 2 s", fontsize=6, pad=2)
a = fig.add_subplot(gs[1, 2]); mom(a); a.set(xlabel="Time (s)", ylabel=r"Moment (N$\cdot$m)", title="(f)", xlim=(0, 40), ylim=(-45, 150)); a.set_yticks([-40, 0, 40]); a.legend(frameon=False, loc="upper left", bbox_to_anchor=(0.03, 1.0), handlelength=1.4, labelspacing=0.2)
b = inset(a, [0.44, 0.52, 0.53, 0.38], (0, 3), (-120, 210), mom, connectors=False); b.set_title("first 3 s", fontsize=6, pad=2)
fig.savefig(ROOT / "figures" / "uuv.pdf"); plt.close(fig)

m = t >= 20
tex = "\\setlength{\\tabcolsep}{3pt}\n\\begin{tabular}{lcccc}\n\\toprule\nController & $\\|e_{1,p}\\|_{\\mathrm{RMS}}$ & $\\|e_{1,a}\\|_{\\mathrm{RMS}}$ & $\\|\\tau_p\\|_{\\mathrm{RMS}}$ & $\\|\\tau_a\\|_{\\mathrm{RMS}}$\\\\\n & (m) & (deg) & (N) & (N$\\cdot$m)\\\\\n\\midrule\n"
for k in ("ofb", "nos", "sfb"):
    d = U[k]; F = nrm(d, "tau1", "tau2", "tau3"); Mo = nrm(d, "tau4", "tau5", "tau6")
    ep, ea, fr, mr = rms(pos(d)[m]), rms(att(d)[m]), rms(F[m]), rms(Mo[m])
    fm = np.sqrt(sum((d[f"f{i}"] - d[f"mu{i}"]) ** 2 for i in range(1, 7)))
    met["uuv_" + k] = {"pos_rms_m": ep, "att_rms_deg": ea, "force_rms": fr, "moment_rms": mr, "force_peak": float(F.max()), "moment_peak": float(Mo.max()),
                       "pos0_m": float(pos(d)[0]), "att_max_deg": float(att(d).max()), "pitch_max_rad": float(np.abs(d["theta"]).max()),
                       "f_minus_mu_rms": rms(fm[m]), "e2tilde_rms": rms(d["et2n"][m]),
                       "t_below_1cm": float(d["t"][np.where(pos(d) > 0.01)[0][-1]])}
    tex += f"{LAB[k]} & ${fmt(ep)}$ & ${fmt(ea)}$ & ${fr:.1f}$ & ${mr:.2f}$\\\\\n"
(ROOT / "simulation" / "results-table-uuv.tex").write_text(tex + "\\bottomrule\n\\end{tabular}\n")
dp = np.sqrt(sum((u[f"e{i}"] - U["sfb"][f"e{i}"]) ** 2 for i in (1, 2, 3)))
met["uuv_ofb_vs_sfb_max_m"] = float(dp.max()); met["uuv_f_norm_max"] = float(np.sqrt(sum(u[f"f{i}"] ** 2 for i in range(1, 7)))[m].max())
for h in ("1e-5", "1e-6", "1e-7"):
    d = load(f"uuv_ofb_h{h}.csv"); mm = d["t"] >= 20
    met[f"uuv_ofb_step_{h}"] = {"pos_rms_m": rms(pos(d)[mm]), "att_rms_deg": rms(att(d)[mm])}
# Peak control effort of the developed controller from the finely logged initial transients
pk = load("ofb_peak.csv"); tn = nrm(pk, "tau1", "tau2"); i = int(tn.argmax())
met["twolink_ofb_peak"] = {"tau_peak": float(tn[i]), "t_peak_s": float(pk["t"][i]), "tau_initial": float(tn[0])}
pk = load("uuv_ofb_peak.csv"); F = nrm(pk, "tau1", "tau2", "tau3"); i = int(F.argmax())
met["uuv_ofb_peak"] = {"force_peak": float(F[i]), "t_peak_s": float(pk["t"][i]), "force_initial": float(F[0])}
(ROOT / "simulation" / "metrics.json").write_text(json.dumps(met, indent=2) + "\n")
print(json.dumps(met, indent=2))
