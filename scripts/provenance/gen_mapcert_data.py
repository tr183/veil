#!/usr/bin/env python3
"""Generate the Lean data files of MapCert from the decision map's certificate files.

    python3 -I gen_mapcert_data.py MAPS_DIR OUT_DIR

MAPS_DIR is decision_map_2026-12-03/results/maps; OUT_DIR receives MapCertData/*.lean and MANIFEST.json.

What is generated, for the cells of Paper II's Table 7 and the example at the central point:

* For each Table 7 cell, a line of the map's plane (theta_c = 0, 1/4 or 1 on plane A; c_s = 0 on plane B;
  omega_s = 19/20 or 3/4 on plane F) in its scenario. The boxes of the map's primary results (m = 1/1000) that
  contain the line are taken on one side of it (the side where the axis rises, or the lower side at the top of the
  range), which tiles the line. From rho_c = 0 upward, the boxes with outcome "gain" up to the first other outcome,
  and from rho_c = 1 downward, the boxes with outcome "simpler" down to the first other outcome.
* For each such box, the checks of the certificates the box rule needs, by `decide +kernel`: a gain box needs the
  stake class's U certificate at the worst corner and the simpler class's L certificate; a simpler box needs the
  stake class's L certificate at the best corner and the simpler class's U certificate. Each box gives a theorem by
  `box_gain` or `box_simpler`, and the boxes of a line give one theorem for the whole segment of the line.
* At the central point (central scenario, rho_c = 1/2, theta_c = 0; H = 3, C = 21 and H = 4, C = 28), both bounds
  of both classes and the gain.

Every certificate used is asserted here to have the model the Lean statement names: alpha = [1], omega = [0], one
scenario equal to the named one (rates typed in MapCert.lean, section 8), no outbreak cap or contexts, N = 4,
B0 = 1, the units 2/4/7/9/4, w_f = 3/4, the objective A_H, epsilon 1, and the stake of the box corner. A failed
assertion stops the script. Signal tables: key '0'/'1' per round, first round first, '1' = canary detected = true.
"""
import json, os, sys
from fractions import Fraction as Fr

MAPS, OUT = sys.argv[1], sys.argv[2]
OUTD = os.path.join(OUT, "MapCertData")
os.makedirs(OUTD, exist_ok=True)

SCEN = {  # MapCert.lean section 8 (and check_certificates.py's SCEN)
    "favorable": ("envFavorable", "sigFavorable", dict(mu="1/25", nu="3/4", s="3/100", dL="4/5", dS="19/20",
                  fL="1/100", fS="1/50", eta_n="1/200", eta_b="1/100", c_n="19/20", c_b="1/20")),
    "central": ("envCentral", "sigCentral", dict(mu="2/25", nu="13/20", s="2/25", dL="7/10", dS="9/10", fL="1/50",
                fS="1/25", eta_n="1/100", eta_b="1/50", c_n="9/10", c_b="1/10")),
    "stressed": ("envStressed", "sigStressed", dict(mu="3/25", nu="1/2", s="3/20", dL="11/20", dS="4/5",
                 fL="1/25", fS="2/25", eta_n="1/40", eta_b="1/25", c_n="17/20", c_b="3/20")),
    "paper2": ("envPaper2", "sigPaper2", dict(mu="1/50", nu="1/5", s="1/20", dL="3/5", dS="9/10", fL="1/100",
               fS="1/50", eta_n="1/100", eta_b="1/100", c_n="9/10", c_b="1/10")),
}
ACTS = ["R", "D", "L", "S", "F", "D*", "L*", "S*"]
ACT_LEAN = {"R": ".retain", "D": ".develop .none", "L": ".develop .light", "S": ".develop .strong",
            "F": ".fallback", "D*": ".staked .none", "L*": ".staked .light", "S*": ".staked .strong"}
COSTS = {"R": 2, "D": 4, "L": 7, "S": 9, "F": 4}
MARGIN = Fr(1, 1000)
FLOOR = Fr(17, 20)
WORSE_UP = {"rho": True, "theta": True, "chi": True, "cs": True, "eps": True, "nu_s": False, "omega": False}
STAKE0 = {"rho": Fr(1), "nu_s": None, "theta": Fr(0), "chi": Fr(0), "cs": 2, "omega": Fr(1), "eps": Fr(1)}

# (plane letter, map name, axis, line value, Table 7 column)
LINES = [("A", "A_care_concealment", "theta", Fr(0), "theta_c = 0"),
         ("A", "A_care_concealment", "theta", Fr(1, 4), "theta_c = 1/4"),
         ("A", "A_care_concealment", "theta", Fr(1), "theta_c = 1"),
         ("B", "B_care_overhead", "cs", Fr(0), "c_s = 0, theta_c = 0"),
         ("F", "F_care_overhead", "omega", Fr(19, 20), "omega_s = 0.95, theta_c = 0"),
         ("F", "F_care_overhead", "omega", Fr(3, 4), "omega_s = 3/4, theta_c = 0")]
ENVS = ["central", "stressed", "favorable", "paper2"]


def die(msg):
    sys.exit("gen_mapcert_data: " + msg)


def q(x):
    x = Fr(str(x)) if not isinstance(x, Fr) else x
    if x.denominator == 1:
        return "(%d : ℚ)" % x.numerator if x >= 0 else "(-%d : ℚ)" % (-x.numerator)
    return "(%d/%d : ℚ)" % (x.numerator, x.denominator) if x >= 0 else "(-%d/%d : ℚ)" % (-x.numerator, x.denominator)


def qr(x):
    """A real literal."""
    x = Fr(x)
    return "(%d : ℝ)" % x.numerator if x.denominator == 1 else "(%d/%d : ℝ)" % (x.numerator, x.denominator)


def stake_of(model):
    st = model["stake"]
    e = model["env"]
    return {"rho": Fr(st["rho"]), "nu_s": None if st.get("nu_s") is None else Fr(st["nu_s"]),
            "theta": Fr(st["theta"]), "chi": Fr(st["chi"]), "cs": int(st["cs"]), "omega": Fr(st["omega"]),
            "eps": Fr(e.get("eps", "1"))}


def stk_lean(st, envname):
    nus = "%s.ν" % envname if st["nu_s"] is None else q(st["nu_s"])
    return "(⟨%s, %s, %s, %s, %s, %s⟩ : StkP ℚ)" % (q(st["rho"]), nus, q(st["theta"]), q(st["omega"]),
                                                    q(st["chi"]), q(st["eps"]))


def check_model(c, D, isR):
    """The certificate's model is the one the Lean statement names."""
    m = c["model"]
    e = m["env"]
    sc = e["scenarios"]
    if c["status"] != "feasible":
        die("status")
    if c["class"] != (ACTS if isR else ACTS[:5]) or m["actions"] != ACTS:
        die("class")
    if [Fr(x) for x in m["objective"]] != [1, 0, 0]:
        die("objective")
    if set(e) - {"N", "H", "B0", "h", "wf", "cost", "C", "scenarios", "eps"}:
        die("env keys %s" % sorted(e))
    if (e["N"], e["H"], e["B0"], e["C"]) != (4, D["H"], 1, D["C"]) or e["cost"] != COSTS or Fr(e["wf"]) != Fr(3, 4):
        die("N/H/B0/C/cost/wf")
    if Fr(e.get("eps", "1")) != 1:
        die("eps")
    if len(sc) != 1 or sc[0]["name"] != D["env"]:
        die("scenario")
    want = {k: Fr(v) for k, v in SCEN[D["env"]][2].items()}
    want["s"] *= Fr(D["s_mult"])
    if {k: Fr(v) for k, v in sc[0].items() if k != "name"} != want:
        die("scenario rates")
    L = c["L"]
    if [Fr(x) for x in L["alpha"]] != [1] or [Fr(x) for x in L["omg"]] != [0] or len(L["lam"]) != 1:
        die("alpha/omega/lam")
    if len(L["lam"][0]) != D["H"]:
        die("lam length")


def pol_lean(tbl):
    items = []
    for k, a in tbl.items():
        if not k or set(k) - {"0", "1"} or a not in ACT_LEAN:
            die("policy table")
        items.append("([%s], %s)" % (", ".join("true" if ch == "1" else "false" for ch in k), ACT_LEAN[a]))
    return "[" + ", ".join(items) + "]"


class MapFile:
    def __init__(self, path, tag):
        self.D = json.load(open(path))
        self.tag = tag
        D = self.D
        self.env, self.sig, _ = SCEN[D["env"]]
        if Fr(D["work_floor"]) != FLOOR:
            die("floor")
        if any(D["worse_up"].get(k) != v for k, v in WORSE_UP.items()):
            die("worse_up")
        self.H, self.C, self.k = D["H"], D["C"], Fr(D["s_mult"])
        self.out = []
        self.done = {}
        self.nchecks = {"L": 0, "U": 0}
        self.boxes = {}
        self.model = "(mapModel %d %s %s)" % (self.H, self.sig, q(self.k))

    def cm(self, cs, stk):
        return "(⟨4, %d, 1, %d, %d, %s * %s.1, %s.2.1, %s.2.2, floor85, %s, %s⟩ : CertModel)" % (
            self.H, self.C, cs, q(self.k), self.sig, self.sig, self.sig, self.env, stk)

    def s0(self):
        return stk_lean(STAKE0, self.env)

    def cert(self, ref, kind, isR, st=None):
        """Emit the data and the kernel check of one certificate; return the names."""
        key = (ref, kind)
        if key in self.done:
            return self.done[key]
        c = self.D["certificates"][ref]
        check_model(c, self.D, isR)
        if isR:
            st = stake_of(c["model"])
            stl, cs = stk_lean(st, self.env), st["cs"]
        else:
            stl, cs = self.s0(), 0
        i = len(self.done)
        nm = "c%d%s" % (i, kind)
        flag = "true" if isR else "false"
        self.out.append("/-- %s, %s class, `%s`. -/" % (kind, "stake" if isR else "simpler", ref.replace("`", "")))
        if kind == "L":
            L = c["L"]
            lam = "[" + ", ".join(q(x) for x in L["lam"][0]) + "]"
            self.out.append("def %s_lam : List ℚ := %s" % (nm, lam))
            self.out.append("def %s_val : ℚ := %s" % (nm, q(L["value"])))
            self.out.append("set_option maxRecDepth 100000 in")
            self.out.append("theorem %s_ok : checkL %s %s %s_lam %s_val = true := by decide +kernel" % (
                nm, flag, self.cm(cs, stl), nm, nm))
        else:
            U = c["U"]
            if len(U["policies"]) != len(U["weights"]):
                die("weights")
            pols = "[" + ",\n  ".join("(%s, %s)" % (q(w), pol_lean(p)) for w, p in zip(U["weights"], U["policies"])) + "]"
            self.out.append("def %s_pols : List (ℚ × List (List Bool × Action)) :=\n  %s" % (nm, pols))
            self.out.append("def %s_val : ℚ := %s" % (nm, q(U["value"])))
            self.out.append("set_option maxRecDepth 100000 in")
            self.out.append("theorem %s_ok : checkU %s %s %s_pols %s_val = true := by decide +kernel" % (
                nm, flag, self.cm(cs, stl), nm, nm))
        self.out.append("")
        self.nchecks[kind] += 1
        val = Fr(c[kind]["value"])
        self.done[key] = (nm, stl, cs, val, st)
        return self.done[key]

    def vr(self, phi):
        return ("VR (polData (H := %d) units) (evalM %s) %s.cast.toEnv %d (floor85 : ℝ) none (fun _ => True) %s"
                % (self.H, self.model, self.env, self.C, phi))

    def vs(self, phi):
        return ("VS (polData (H := %d) units) (evalM %s) %s.cast.toEnv %d (floor85 : ℝ) none %s"
                % (self.H, self.model, self.env, self.C, phi))

    def box(self, b, j):
        """Emit the theorem of one box; return its name, corners and outcome."""
        box = {k: (Fr(x), Fr(y)) for k, (x, y) in b["box"].items()}
        refs = b["refs"]
        out = b["outcome"]
        best = {k: (v[1] if WORSE_UP[k] is False else v[0]) for k, v in box.items()}
        worst = {k: (v[0] if WORSE_UP[k] is False else v[1]) for k, v in box.items()}
        rb_c = self.D["certificates"][refs["R_best"]]
        rw_c = self.D["certificates"][refs["R_worst"]]
        for cc, corner in ((rb_c, best), (rw_c, worst)):
            st = stake_of(cc["model"])
            for k, v in corner.items():
                if (Fr(st[k]) if k != "cs" else st[k]) != v:
                    die("corner %s" % k)
            for k in st:
                if k not in corner and st[k] != STAKE0[k]:
                    die("fixed stake %s" % k)
        sb, sw = stake_of(rb_c["model"]), stake_of(rw_c["model"])
        sbl, swl = stk_lean(sb, self.env), stk_lean(sw, self.env)
        m = q(MARGIN)
        nm = "box%d" % j
        phi = "φ"
        if out == "gain":
            U = self.cert(refs["R_worst"], "U", True)
            L = self.cert(refs["S_lo"], "L", False)
            if not U[3] + MARGIN < L[3]:
                die("gain rule")
            concl = "%s + ((%s : ℝ) : EReal) <\n      %s" % (self.vr(phi), m, self.vs(phi))
            proof = ("box_gain 4 %d 1 %d %d %d 0 (%s * %s.1) %s.2.1 %s.2.2 floor85 %s %s %s %s %s %s_pols %s_val %s_lam "
                     "%s_val\n    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)\n"
                     "    %s_ok %s_ok (by norm_num [%s_val, %s_val])"
                     % (self.H, self.C, sb["cs"], sw["cs"], q(self.k), self.sig, self.sig, self.sig, self.env,
                        sbl, swl, self.s0(), m, U[0], U[0], L[0], L[0], U[0], L[0], U[0], L[0]))
        elif out == "simpler":
            L = self.cert(refs["R_best"], "L", True)
            U = self.cert(refs["S_hi"], "U", False)
            if not U[3] - MARGIN <= L[3]:
                die("simpler rule")
            concl = "%s ≤\n      %s + ((%s : ℝ) : EReal)" % (self.vs(phi), self.vr(phi), m)
            proof = ("box_simpler 4 %d 1 %d %d %d 0 (%s * %s.1) %s.2.1 %s.2.2 floor85 %s %s %s %s %s %s_lam %s_val %s_pols "
                     "%s_val\n    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)\n"
                     "    %s_ok %s_ok (by norm_num [%s_val, %s_val])"
                     % (self.H, self.C, sb["cs"], sw["cs"], q(self.k), self.sig, self.sig, self.sig, self.env,
                        sbl, swl, self.s0(), m, L[0], L[0], U[0], U[0], L[0], U[0], U[0], L[0]))
        else:
            die("outcome %s" % out)
        desc = ", ".join("%s in [%s, %s]" % (k, x, y) for k, (x, y) in sorted(box.items()))
        self.out.append("/-- Box %s: %s. -/" % (desc, out))
        self.out.append("theorem %s : ∀ φ : Stake, InDomain %s.cast.toEnv φ → StakeLE (%s.cast.toStake %d) φ →\n"
                        "    StakeLE φ (%s.cast.toStake %d) →\n      %s :=\n  %s\n"
                        % (nm, self.env, sbl, sb["cs"], swl, sw["cs"], concl, proof))
        return nm, sb, sw, out

    def vs_bounds(self):
        """Both bounds on V_S, which depends on the stake only through epsilon (Proposition 47)."""
        if getattr(self, "vsb", None):
            return
        self.vsb = True
        L = self.cert("S|{}", "L", False)
        U = self.cert("S|{}", "U", False)
        phi = "φ"
        self.out.append("/-- The simpler class's value at every stake with ε_η = 1 lies in [L, U]; in particular it is finite. -/")
        self.out.append("theorem vs_bounds : ∀ φ : Stake, φ.ε = 1 →\n    (((%s_val : ℚ) : ℝ) : EReal) ≤ %s ∧\n    %s ≤ (((%s_val : ℚ) : ℝ) : EReal) := by\n"
                        "  intro φ h\n"
                        "  rw [proposition47_VS_eps_only_model _ units _ _ _ _ φ (%s.cast.toStake 0) (by simp [h, StkP.toStake, StkP.cast])]\n"
                        "  exact ⟨lower_S_of_check _ _ _ %s_ok, upper_S_of_check _ _ _ %s_ok⟩\n"
                        % (L[0], self.vs(phi), self.vs(phi), U[0], self.s0(), L[0], U[0]))

    def line_stake(self, axis, v):
        st = dict(STAKE0)
        st["rho"] = Fr(0)
        if axis == "cs":
            st["cs"] = int(v)
        else:
            st[axis] = v
        return st

    def line(self, axis, v, col, scen):
        """Boxes on the line axis = v, and the two segment theorems."""
        D = self.D
        R = D["results"]["primary"]
        if Fr(R["margin"]) != MARGIN:
            die("margin")
        lo, hi = (Fr(x) for x in D["axes"][axis])
        if axis == "cs":
            side = [b for b in R["boxes"] if Fr(b["box"]["cs"][0]) <= v <= Fr(b["box"]["cs"][1])]
        elif v < hi:
            side = [b for b in R["boxes"] if Fr(b["box"][axis][0]) <= v < Fr(b["box"][axis][1])]
        else:
            side = [b for b in R["boxes"] if Fr(b["box"][axis][0]) < v <= Fr(b["box"][axis][1])]
        side.sort(key=lambda b: Fr(b["box"]["rho"][0]))
        pos = Fr(0)
        for b in side:
            if Fr(b["box"]["rho"][0]) != pos:
                die("line not tiled")
            pos = Fr(b["box"]["rho"][1])
        if pos != 1:
            die("line not tiled to 1")
        gains = []
        for b in side:
            if b["outcome"] != "gain":
                break
            gains.append(b)
        simps = []
        for b in reversed(side):
            if b["outcome"] != "simpler":
                break
            simps.append(b)
        simps.reverse()
        lst = self.line_stake(axis, v)
        lstl = stk_lean(lst, self.env)
        cs = lst["cs"]
        res = {"scenario": scen, "column": col, "boxes_on_line": len(side), "gain_boxes": len(gains),
               "simpler_boxes": len(simps)}
        tagl = "%s_%s" % (axis, str(v).replace("/", "_"))
        phi = "(lineStake ρ %s %d)" % (lstl, cs)
        for part, bs in (("gain", gains), ("simpler", simps)):
            if not bs:
                continue
            self.vs_bounds()
            names = []
            for b in bs:
                bk = json.dumps(b["box"], sort_keys=True)
                if bk not in self.boxes:
                    self.boxes[bk] = self.box(b, self.nbox)
                    self.nbox += 1
                names.append(self.boxes[bk])
            a, z = Fr(bs[0]["box"]["rho"][0]), Fr(bs[-1]["box"]["rho"][1])
            res[part] = [str(a), str(z)]
            if part == "gain":
                concl = "%s + ((%s : ℝ) : EReal) <\n      %s" % (self.vr(phi), q(MARGIN), self.vs(phi))
            else:
                concl = "%s ≤\n      %s + ((%s : ℝ) : EReal)" % (self.vs(phi), self.vr(phi), q(MARGIN))
            concl = "(%s) ∧\n      %s < ⊤" % (concl, self.vs(phi))
            tname = "line_%s_%s" % (tagl, part)
            self.out.append("/-- Table 7, %s scenario, %s: %s for every ρ_c in [%s, %s], and V_S finite. -/" % (
                scen, col, "a gain beyond m = 1/1000" if part == "gain" else "no gain beyond m = 1/1000", a, z))
            self.out.append("theorem %s : ∀ ρ : ℝ, %s ≤ ρ → ρ ≤ %s →\n      %s := by" % (tname, qr(a), qr(z), concl))
            self.out.append("  intro ρ h0 h1")
            self.out.append("  refine ⟨?_, (vs_bounds _ (by simp [lineStake])).2.trans_lt (EReal.coe_lt_top _)⟩")
            self.out.append("  have hd := line_dom %s %s %d ρ (by linarith) (by linarith) (by decide +kernel)"
                            % (self.env, lstl, cs))
            for idx, (nm, sb, sw, _) in enumerate(names):
                last = idx == len(names) - 1
                rhi = Fr(sw["rho"])
                lo_h = "(by norm_num <;> linarith)"
                if not last:
                    self.out.append("  rcases le_or_gt ρ %s with c%d | c%d" % (qr(rhi), idx, idx))
                    self.out.append("  · exact %s _ hd (le_line _ _ _ _ ρ %s (by decide +kernel))" % (nm, lo_h))
                    self.out.append("      (line_le _ _ _ _ ρ (by norm_num <;> linarith) (by decide +kernel))")
                else:
                    self.out.append("  exact %s _ hd (le_line _ _ _ _ ρ %s (by decide +kernel))" % (nm, lo_h))
                    self.out.append("    (line_le _ _ _ _ ρ (by norm_num <;> linarith) (by decide +kernel))")
            self.out.append("")
            res.setdefault("theorems", []).append(tname)
        return res


COMMON = r'''import StakedResponsibility.MapCert

/-!
# Data of MapCert: what the generated files share

`lineStake ρ S cs` is the stake S with its care replaced by a real ρ: the points of a line of a plane on which ρ_c
varies. `le_line`, `line_le` and `line_dom` place such a point between a box's corners and in the domain.
-/

namespace AfS.Map

/-- The stake S, with overhead c_s, at care ρ. -/
noncomputable def lineStake (ρ : ℝ) (S : StkP ℚ) (cs : ℕ) : Stake :=
  ⟨ρ, (S.νs : ℝ), (S.θ : ℝ), cs, (S.ω : ℝ), (S.χ : ℝ), (S.ε : ℝ)⟩

theorem le_line (Sb S : StkP ℚ) (csb cs : ℕ) (ρ : ℝ) (hρ : ((Sb.ρ : ℚ) : ℝ) ≤ ρ)
    (h : decide (Sb.θ ≤ S.θ ∧ Sb.χ ≤ S.χ ∧ csb ≤ cs ∧ Sb.ε ≤ S.ε ∧ S.νs ≤ Sb.νs ∧ S.ω ≤ Sb.ω) = true) :
    StakeLE (Sb.cast.toStake csb) (lineStake ρ S cs) := by
  simp only [decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨hρ, Rat.cast_le.mpr h1, Rat.cast_le.mpr h2, h3, Rat.cast_le.mpr h4, Rat.cast_le.mpr h5,
    Rat.cast_le.mpr h6⟩

theorem line_le (S Sw : StkP ℚ) (cs csw : ℕ) (ρ : ℝ) (hρ : ρ ≤ ((Sw.ρ : ℚ) : ℝ))
    (h : decide (S.θ ≤ Sw.θ ∧ S.χ ≤ Sw.χ ∧ cs ≤ csw ∧ S.ε ≤ Sw.ε ∧ Sw.νs ≤ S.νs ∧ Sw.ω ≤ S.ω) = true) :
    StakeLE (lineStake ρ S cs) (Sw.cast.toStake csw) := by
  simp only [decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨hρ, Rat.cast_le.mpr h1, Rat.cast_le.mpr h2, h3, Rat.cast_le.mpr h4, Rat.cast_le.mpr h5,
    Rat.cast_le.mpr h6⟩

theorem stakeLE_refl (φ : Stake) : StakeLE φ φ := ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩

theorem line_dom (E : EnvP ℚ) (S : StkP ℚ) (cs : ℕ) (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (h : domOK E S = true) :
    InDomain E.cast.toEnv (lineStake ρ S cs) := by
  have d := inDomain_of E S cs h
  exact ⟨⟨h0, h1⟩, d.νs_mem, d.θ_mem, d.χ_mem, d.ω_mem, d.ε_nonneg, d.εη_le⟩

end AfS.Map
'''


def header(title, mods):
    return ("import StakedResponsibility.MapCertCommon\n\n/-!\n# %s\n\nGenerated by `tools/gen_mapcert_data.py` from "
            "`decision_map_2026-12-03/results/maps/%s`. Do not edit.\n-/\n\nnamespace AfS.Map\n" % (title, mods))


def main():
    manifest = {"lines": [], "points": [], "files": []}
    open(os.path.join(OUT, "MapCertCommon.lean"), "w").write(COMMON)
    for env in ENVS:
        for plane, mapname, _, _, _ in sorted({(l[0], l[1], None, None, None) for l in LINES}):
            fn = "%s__%s__H3_C21_s1.json" % (mapname, env)
            mf = MapFile(os.path.join(MAPS, fn), "%s_%s" % (plane, env))
            mf.nbox = 0
            ns = "Cert%s%s" % (plane, env.capitalize())
            mf.out.append("namespace %s\n" % ns)
            for pl, mn, axis, v, col in LINES:
                if mn != mapname:
                    continue
                r = mf.line(axis, v, col, env)
                r["map"] = fn
                r["namespace"] = "AfS.Map." + ns
                manifest["lines"].append(r)
            if plane == "A" and env == "central":
                manifest["points"].append(point(mf, "1/2", "0", "H3"))
            mf.out.append("end %s\n\nend AfS.Map" % ns)
            path = os.path.join(OUTD, "%s.lean" % ns)
            open(path, "w").write(header("Table 7: %s, %s" % (mapname, env), fn) + "\n" + "\n".join(mf.out) + "\n")
            manifest["files"].append({"file": "MapCertData/%s.lean" % ns, "map": fn, "L_checks": mf.nchecks["L"],
                                      "U_checks": mf.nchecks["U"], "boxes": mf.nbox})
    fn = "A_care_concealment__central__H4_C28_s1.json"
    mf = MapFile(os.path.join(MAPS, fn), "A_central_H4")
    mf.nbox = 0
    mf.out.append("namespace CertACentralH4\n")
    manifest["points"].append(point(mf, "1/2", "0", "H4"))
    mf.out.append("end CertACentralH4\n\nend AfS.Map")
    open(os.path.join(OUTD, "CertACentralH4.lean"), "w").write(
        header("The central point at H = 4, C = 28", fn) + "\n" + "\n".join(mf.out) + "\n")
    manifest["files"].append({"file": "MapCertData/CertACentralH4.lean", "map": fn, "L_checks": mf.nchecks["L"],
                              "U_checks": mf.nchecks["U"], "boxes": 0})
    manifest["total_L_checks"] = sum(f["L_checks"] for f in manifest["files"])
    manifest["total_U_checks"] = sum(f["U_checks"] for f in manifest["files"])
    json.dump(manifest, open(os.path.join(OUT, "MANIFEST.json"), "w"), indent=1)
    print("L checks %d, U checks %d, files %d" % (manifest["total_L_checks"], manifest["total_U_checks"],
                                                    len(manifest["files"])))


def point(mf, rho, theta, tag):
    """Both bounds of both classes at a point of plane A, and the gain there."""
    ref = 'R|{"rho": "%s", "theta": "%s"}' % (rho, theta)
    RL = mf.cert(ref, "L", True)
    RU = mf.cert(ref, "U", True)
    SL = mf.cert("S|{}", "L", False)
    SU = mf.cert("S|{}", "U", False)
    st = RL[4]
    stl, cs = RL[1], RL[2]
    phi = "(%s.cast.toStake %d)" % (stl, cs)
    m = q(MARGIN)
    if not RU[3] + MARGIN < SL[3]:
        die("point gain")
    mf.out.append("/-- The central point, %s: ρ_c = %s, θ_c = %s; the stake class's value lies in [L, U]. -/" % (tag, rho, theta))
    mf.out.append("theorem point_%s_R : (((%s_val : ℚ) : ℝ) : EReal) ≤ %s ∧\n    %s ≤ (((%s_val : ℚ) : ℝ) : EReal) :=\n"
                  "  ⟨lower_R_of_check _ _ _ %s_ok, upper_R_of_check _ _ _ %s_ok⟩\n"
                  % (tag, RL[0], mf.vr(phi), mf.vr(phi), RU[0], RL[0], RU[0]))
    mf.vs_bounds()
    mf.out.append("/-- The central point, %s: the simpler class's value lies in [L, U]. -/" % tag)
    mf.out.append("theorem point_%s_S : (((%s_val : ℚ) : ℝ) : EReal) ≤ %s ∧\n    %s ≤ (((%s_val : ℚ) : ℝ) : EReal) :=\n"
                  "  vs_bounds _ (by simp [StkP.toStake, StkP.cast])\n" % (tag, SL[0], mf.vs(phi), mf.vs(phi), SU[0]))
    mf.out.append("/-- The central point, %s: a gain beyond m = 1/1000. -/" % tag)
    mf.out.append("theorem point_%s_gain : %s + ((%s : ℝ) : EReal) <\n    %s :=\n"
                  "  box_gain 4 %d 1 %d %d %d 0 (%s * %s.1) %s.2.1 %s.2.2 floor85 %s %s %s %s %s %s_pols %s_val %s_lam %s_val\n"
                  "    (by decide +kernel) le_rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) %s_ok %s_ok\n"
                  "    (by norm_num [%s_val, %s_val]) _ (inDomain_of _ _ _ (by decide +kernel)) (stakeLE_refl _) (stakeLE_refl _)\n"
                  % (tag, mf.vr(phi), m, mf.vs(phi), mf.H, mf.C, cs, cs, q(mf.k), mf.sig, mf.sig, mf.sig, mf.env, stl,
                     stl, mf.s0(), m, RU[0], RU[0], SL[0], SL[0], RU[0], SL[0], RU[0], SL[0]))
    import math
    a = Fr(math.floor((SL[3] - RU[3]) * 10**6), 10**6)
    b = Fr(math.ceil((SU[3] - RL[3]) * 10**6), 10**6)
    mf.out.append("/-- The central point, %s: the gain V_S − V_R lies in [%s, %s]. -/" % (tag, a, b))
    mf.out.append(("theorem point_%s_gain_value : %s + ((%s : ℝ) : EReal) ≤\n    %s ∧\n    %s ≤\n    %s + ((%s : ℝ) : EReal) := by\n"
                   "  obtain ⟨r1, r2⟩ := point_%s_R\n  obtain ⟨s1, s2⟩ := point_%s_S\n  constructor\n"
                   "  · refine (add_le_add r2 le_rfl).trans (le_trans ?_ s1)\n"
                   "    rw [← EReal.coe_add]; exact EReal.coe_le_coe_iff.2 (by norm_num [%s_val, %s_val])\n"
                   "  · refine s2.trans (le_trans ?_ (add_le_add r1 le_rfl))\n"
                   "    rw [← EReal.coe_add]; exact EReal.coe_le_coe_iff.2 (by norm_num [%s_val, %s_val])\n")
                  % (tag, mf.vr(phi), q(a), mf.vs(phi), mf.vs(phi), mf.vr(phi), q(b), tag, tag, RU[0], SL[0], SU[0], RL[0]))
    return {"map": mf.D["env"] + " " + tag, "rho": rho, "theta": theta, "theorems": ["point_%s_R" % tag,
            "point_%s_S" % tag, "point_%s_gain" % tag, "point_%s_gain_value" % tag], "gain_bracket": [str(a), str(b)],
            "values": {"L_R": str(RL[3]), "U_R": str(RU[3]), "L_S": str(SL[3]), "U_S": str(SU[3])}}


if __name__ == "__main__":
    main()
