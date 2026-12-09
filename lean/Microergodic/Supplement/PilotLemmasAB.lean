import Mathlib
import Microergodic.Families.AnyDesign

/-!
# Lemmas `lem:pilot` and `lem:ratiopilot` under Assumptions `ass:A`–`ass:B` only
(paper: Lemmas `lem:pilot`, `lem:ratiopilot`; Assumptions `ass:A`, `ass:B`)

`ContModelPaper.lem_pilot_model`/`lem_ratiopilot_model` (`Families.AnyDesign`) are stated for a model with a compatible basis
(Assumption `ass:C`). The paper's proofs need no basis: the mean step expands `v_k = E|X_k|²` from the jet of `f`.
Here the hypotheses are exactly the paper's:

* `AssABJet f c R β γ γR`: Assumption `ass:A` (ellipticity), Assumption `ass:B` (exponents
  `0 = γ_0 < ⋯ < γ_J ≤ d/2 < γ_{J+1} = γR`, coefficients `c_j ∈ C²(S^{d-1})` in the form `ω ↦ c_j(ω/|ω|)` `C²` on
  `{ω ≠ 0}` (as `JetFamily.CoeffC2`), `c_0 > 0`, `f = ∑_j c_j(ω/|ω|)|ω|^{-2β-γ_j} + R` for `|ω| ≥ 1`, (B1), and (B2):
  `R ∈ C²` on the open set `{|ω| > 1}` with `‖D^k R(ω)‖ ≤ C|ω|^{-2β-γR-k}` there, `k = 1, 2`), plus the standing
  conventions (`f` measurable and even, `β > d/2`).
* the design: any `D : ContDesign d J₀` with `D.Admissible` (its basis field is never used by the pilots).

**Proof.** The basis-free expansion of `v_k` is obtained by feeding the model-level machinery the canonical
"basis" built from `f` itself: `b_0 = f`, `b_j = (1-η₀) e_j(ω/|ω|)|ω|^{-2β-γ_j}` (`j ≥ 1`) with `e_j` the even part of
`c_j` (or `1` when that vanishes identically, with weight `0`), `μ = (1, 0, …, 0)`. Then `R̃ = f - ∑μ_jb_j = 0`, the
Lemma `lem:smooth` step for `B_0 = v_f` is exactly the paper's "apply `lem:smooth` to the jet of `f`", and
Assumption `ass:C` for this basis reduces to (B1)–(B2) for the even part of `R`. The only point needing care is that
`ass:C` asks for derivative bounds on the closed set `{|ω| ≥ 1}` while (B2) gives them on `{|ω| > 1}`:
`norm_fderiv_le_of_exterior` shows that a derivative at a point of the unit sphere (if it exists) is bounded by the
exterior bound (directional difference quotients from outside, mean value theorem), so nothing beyond (B2) is used.

* `AssABJet.toModel`: `ContModelPaper` for `D.withBasis (basisB f c β γ)`.
* **`lem_pilot_AB`** (isotropic: `c_0` constant on the sphere), **`lem_ratiopilot_AB`** (any direction dependence):
  `β̃ - β = U_N + V_N`, `U_N = O_P(R_N^{-d/2})`, `|V_N| ≤ C R_N^{-m}` for `0 < m ≤ min(2, γ_{J+1}, γ_j (j ≥ 1))`.
-/

open MeasureTheory GaussianLean Metric Real Filter Set
open scoped Topology

namespace Microergodic

set_option linter.unusedSectionVars false

/-! ### Derivatives on the unit sphere from exterior bounds -/

section Boundary

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma isOpen_exterior : IsOpen {x : E | 1 < ‖x‖} := isOpen_lt continuous_const continuous_norm

lemma exterior_mem_nhds {x : E} (h : 1 < ‖x‖) : {y : E | 1 < ‖y‖} ∈ 𝓝 x := isOpen_exterior.mem_nhds h

lemma one_lt_norm_add_smul {p v : E} (hp : ‖p‖ = 1) (hv : 0 < inner ℝ p v) {t : ℝ} (ht : 0 < t) :
    1 < ‖p + t • v‖ := by
  have h : ‖p + t • v‖ ^ 2 = 1 + 2 * t * inner ℝ p v + t ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_add_sq_real, hp, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht]; ring
  have h1 : 1 < ‖p + t • v‖ ^ 2 := by rw [h]; nlinarith [sq_nonneg (t * ‖v‖)]
  nlinarith [norm_nonneg (p + t • v)]

/-- Directional bound at a sphere point, for directions pointing outwards. -/
lemma dir_bound_of_exterior {g : E → F} {p v : E} {D : E →L[ℝ] F} (hp : ‖p‖ = 1) (hv : 0 < inner ℝ p v) {L : ℝ}
    (hd : DifferentiableOn ℝ g {x | 1 < ‖x‖}) (hb : ∀ x : E, 1 < ‖x‖ → ‖fderiv ℝ g x‖ ≤ L)
    (hg : HasFDerivAt g D p) : ‖D v‖ ≤ L * ‖v‖ := by
  have hφ : HasDerivAt (fun t : ℝ => g (p + t • v)) (D v) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
    have hg' : HasFDerivAt g D (p + (0 : ℝ) • v) := by simpa using hg
    exact hg'.comp_hasDerivAt (0 : ℝ) h1
  have key : ∀ t : ℝ, 0 < t → ‖g (p + t • v) - g p‖ ≤ L * ‖v‖ * t := by
    intro t ht
    have hcont : ContinuousOn (fun s : ℝ => g (p + (t - s) • v)) (Icc 0 t) := by
      intro s hs
      have hin : Continuous fun s : ℝ => p + (t - s) • v := by fun_prop
      refine ContinuousAt.continuousWithinAt (ContinuousAt.comp (g := g) ?_ hin.continuousAt)
      rcases eq_or_lt_of_le hs.2 with h | h
      · simp only [h, sub_self, zero_smul, add_zero]; exact hg.continuousAt
      · exact (hd.differentiableAt (exterior_mem_nhds
          (one_lt_norm_add_smul hp hv (sub_pos.2 h)))).continuousAt
    have hder : ∀ s ∈ Ico (0 : ℝ) t, HasDerivWithinAt (fun s : ℝ => g (p + (t - s) • v))
        (fderiv ℝ g (p + (t - s) • v) (-v)) (Ici s) s := by
      intro s hs
      have hx : 1 < ‖p + (t - s) • v‖ := one_lt_norm_add_smul hp hv (sub_pos.2 hs.2)
      have h1 : HasDerivAt (fun s : ℝ => p + (t - s) • v) (-v) s := by
        have := (((hasDerivAt_id s).const_sub t).smul_const v).const_add p
        simpa using this
      exact ((hd.differentiableAt (exterior_mem_nhds hx)).hasFDerivAt.comp_hasDerivAt s
        h1).hasDerivWithinAt
    have hbd : ∀ s ∈ Ico (0 : ℝ) t, ‖fderiv ℝ g (p + (t - s) • v) (-v)‖ ≤ L * ‖v‖ := by
      intro s hs
      have hx : 1 < ‖p + (t - s) • v‖ := one_lt_norm_add_smul hp hv (sub_pos.2 hs.2)
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [norm_neg]
      exact mul_le_mul_of_nonneg_right (hb _ hx) (norm_nonneg _)
    have := norm_image_sub_le_of_norm_deriv_right_le_segment hcont hder hbd t ⟨ht.le, le_rfl⟩
    simp only [sub_self, zero_smul, add_zero, sub_zero] at this
    rwa [norm_sub_rev]
  have ht := (continuous_norm.tendsto _).comp hφ.tendsto_slope_zero_right
  refine le_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with t (htp : 0 < t)
  simp only [Function.comp_apply, zero_add, zero_smul, add_zero, norm_smul, norm_inv, Real.norm_eq_abs,
    abs_of_pos htp]
  rw [inv_mul_le_iff₀ htp]
  linarith [key t htp]

/-- **A derivative on the unit sphere is bounded by the exterior bound.** If `g` is differentiable on `{|x| > 1}`
with `‖Dg‖ ≤ L` there, then `‖Dg(p)‖ ≤ L` for `|p| = 1` (`Dg(p) = 0` when `g` is not differentiable at `p`). -/
lemma norm_fderiv_le_of_exterior {g : E → F} {p : E} (hp : ‖p‖ = 1) {L : ℝ} (hL : 0 ≤ L)
    (hd : DifferentiableOn ℝ g {x | 1 < ‖x‖}) (hb : ∀ x : E, 1 < ‖x‖ → ‖fderiv ℝ g x‖ ≤ L) :
    ‖fderiv ℝ g p‖ ≤ L := by
  by_cases h : DifferentiableAt ℝ g p
  swap
  · rw [fderiv_zero_of_not_differentiableAt h, norm_zero]; exact hL
  set D := fderiv ℝ g p
  have pos : ∀ v, 0 < inner ℝ p v → ‖D v‖ ≤ L * ‖v‖ := fun v hv =>
    dir_bound_of_exterior hp hv hd hb h.hasFDerivAt
  refine ContinuousLinearMap.opNorm_le_bound _ hL fun v => ?_
  rcases lt_trichotomy (inner ℝ p v) 0 with h1 | h1 | h1
  · have := pos (-v) (by rw [inner_neg_right]; linarith)
    rwa [map_neg, norm_neg, norm_neg] at this
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    set t := ε / (L + ‖D p‖ + 1)
    have hden : 0 < L + ‖D p‖ + 1 := by positivity
    have ht : 0 < t := div_pos hε hden
    have h2 := pos (v + t • p) (by
      rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hp, h1]; simpa using ht)
    have h3 : ‖D v‖ ≤ ‖D (v + t • p)‖ + t * ‖D p‖ := by
      rw [map_add, map_smul]
      calc ‖D v‖ = ‖(D v + t • D p) - t • D p‖ := by rw [add_sub_cancel_right]
        _ ≤ ‖D v + t • D p‖ + ‖t • D p‖ := norm_sub_le _ _
        _ = _ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    have h4 : ‖v + t • p‖ ≤ ‖v‖ + t := by
      calc _ ≤ ‖v‖ + ‖t • p‖ := norm_add_le _ _
        _ = _ := by rw [norm_smul, hp, Real.norm_eq_abs, abs_of_pos ht, mul_one]
    have h5 : t * (L + ‖D p‖ + 1) = ε := div_mul_cancel₀ ε hden.ne'
    nlinarith [mul_le_mul_of_nonneg_left h4 hL, norm_nonneg (D p)]
  · exact pos v h1

/-- **Symbol bounds on `{|x| ≥ 1}` from bounds on `{|x| > 1}`** (`k = 1, 2`), for `F ∈ C²` on `{|x| > 1}`. -/
lemma iter_bound_closed {G : E → ℝ} {s C : ℝ} (hs : 0 ≤ s) (hC : 0 ≤ C) (hF : ContDiffOn ℝ 2 G {x | 1 < ‖x‖})
    (hb : ∀ k : ℕ, 1 ≤ k → k ≤ 2 → ∀ x : E, 1 < ‖x‖ → ‖iteratedFDeriv ℝ k G x‖ ≤ C * ‖x‖ ^ (-s - k))
    (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 2) (x : E) (hx : 1 ≤ ‖x‖) :
    ‖iteratedFDeriv ℝ k G x‖ ≤ C * ‖x‖ ^ (-s - k) := by
  rcases hx.lt_or_eq with h | h
  · exact hb k hk1 hk2 x h
  rw [← h, Real.one_rpow, mul_one]
  have ext : ∀ k : ℕ, 1 ≤ k → k ≤ 2 → ∀ y : E, 1 < ‖y‖ → ‖iteratedFDeriv ℝ k G y‖ ≤ C := by
    intro k hk1 hk2 y hy
    have hk : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    exact (hb k hk1 hk2 y hy).trans (mul_le_of_le_one_right hC
      (Real.rpow_le_one_of_one_le_of_nonpos hy.le (by linarith)))
  interval_cases k
  · rw [norm_iteratedFDeriv_one]
    exact norm_fderiv_le_of_exterior h.symm hC (hF.differentiableOn (by norm_num)) fun y hy => by
      rw [← norm_iteratedFDeriv_one]; exact ext 1 le_rfl (by norm_num) y hy
  · rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]
    have hF1 : ContDiffOn ℝ 1 (fderiv ℝ G) {x : E | 1 < ‖x‖} :=
      hF.fderiv_of_isOpen isOpen_exterior (by norm_num)
    exact norm_fderiv_le_of_exterior h.symm hC (hF1.differentiableOn one_ne_zero) fun y hy => by
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]; exact ext 2 (by norm_num) le_rfl y hy

end Boundary

/-! ### Assumptions `ass:A`–`ass:B` as in the paper -/

variable {d J : ℕ}

/-- **Assumptions `ass:A`–`ass:B`, exactly as in the paper** (with the standing conventions: `f` measurable and even,
`β > d/2`). `c j` is `c_j(θ, ·)`, `R` is `R_θ`, `γR` is `γ_{J+1}`. -/
structure AssABJet (f : Freq d → ℝ) (c : Fin (J + 1) → Freq d → ℝ) (R : Freq d → ℝ) (β : ℝ)
    (γ : Fin (J + 1) → ℝ) (γR : ℝ) : Prop where
  meas : Measurable f
  even : ∀ ω, f (-ω) = f ω
  two_beta : (d : ℝ) < 2 * β
  /-- Assumption `ass:A` -/
  ellip : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ ∀ ω, c₁ * (1 + ‖ω‖) ^ (-(2 * β)) ≤ f ω ∧ f ω ≤ c₂ * (1 + ‖ω‖) ^ (-(2 * β))
  gamma_zero : γ 0 = 0
  gamma_mono : StrictMono γ
  gamma_le : ∀ j, γ j ≤ d / 2
  gammaR : (d : ℝ) / 2 < γR
  /-- `c_j ∈ C²(S^{d-1})`, as `ω ↦ c_j(ω/|ω|)` `C²` on `{ω ≠ 0}` -/
  c_C2 : ∀ j, ContDiffOn ℝ 2 (fun ω => c j (‖ω‖⁻¹ • ω)) (puncture (Freq d))
  c0_pos : ∀ y ∈ sphere (0 : Freq d) 1, 0 < c 0 y
  expansion : ∀ ω : Freq d, 1 ≤ ‖ω‖ → f ω = ∑ j, jetTerm (c j) (2 * β + γ j) ω + R ω
  /-- (B1) -/
  B1 : ∃ C, ∀ ω : Freq d, 1 ≤ ‖ω‖ → |R ω| ≤ C * ‖ω‖ ^ (-(2 * β + γR))
  /-- (B2): `R ∈ C²` on `{|ω| > 1}` -/
  B2_C2 : ContDiffOn ℝ 2 R {ω : Freq d | 1 < ‖ω‖}
  /-- (B2): derivative bounds of orders `1, 2` on `{|ω| > 1}` -/
  B2 : ∃ C, ∀ k : ℕ, 1 ≤ k → k ≤ 2 → ∀ ω : Freq d, 1 < ‖ω‖ →
    ‖iteratedFDeriv ℝ k R ω‖ ≤ C * ‖ω‖ ^ (-(2 * β + γR) - k)

/-- The same design with another basis (the pilots do not use the basis). -/
def ContDesign.withBasis {J₀ : ℕ} (D : ContDesign d J₀) (b : Fin (J + 1) → Freq d → ℝ) : ContDesign d J :=
  ⟨D.L, D.K₀, D.R, D.χ, b⟩

lemma ContDesign.withBasis_admissible {J₀ : ℕ} {D : ContDesign d J₀} (hD : D.Admissible)
    (b : Fin (J + 1) → Freq d → ℝ) : (D.withBasis b).Admissible :=
  ⟨hD.L_pos, hD.K0_pos, hD.R_pos, hD.R_tendsto, hD.chi_smooth, hD.chi_compact, hD.chi_ne⟩

section Canonical

open Classical

/-- The even part of `c_j`. -/
noncomputable def csym (c : Fin (J + 1) → Freq d → ℝ) (j : Fin (J + 1)) (y : Freq d) : ℝ := (c j y + c j (-y)) / 2

/-- The basis coefficients: the even part of `c_j`, or `1` if it vanishes on the sphere. -/
noncomputable def eB (c : Fin (J + 1) → Freq d → ℝ) (j : Fin (J + 1)) : Freq d → ℝ :=
  if ∃ y ∈ sphere (0 : Freq d) 1, csym c j y ≠ 0 then csym c j else fun _ => 1

/-- The weights `1` (or `0` when the even part of `c_j` vanishes). -/
noncomputable def wB (c : Fin (J + 1) → Freq d → ℝ) (j : Fin (J + 1)) : ℝ :=
  if ∃ y ∈ sphere (0 : Freq d) 1, csym c j y ≠ 0 then 1 else 0

/-- The canonical basis: `b_0 = f`, `b_j = (1-η₀) e_j(ω/|ω|)|ω|^{-2β-γ_j}` for `j ≥ 1`. -/
noncomputable def basisB (f : Freq d → ℝ) (c : Fin (J + 1) → Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ)
    (j : Fin (J + 1)) : Freq d → ℝ :=
  if j = 0 then f else cutoffTerm (fun ω => eB c j (‖ω‖⁻¹ • ω)) (2 * β + γ j)

/-- `μ = (1, 0, …, 0)`. -/
noncomputable def muB : Fin (J + 1) → ℝ := fun j => if j = 0 then 1 else 0

end Canonical

namespace AssABJet

variable {f : Freq d → ℝ} {c : Fin (J + 1) → Freq d → ℝ} {R : Freq d → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ}
  {γR : ℝ} (H : AssABJet f c R β γ γR)
include H

lemma beta_pos : 0 < β := by
  have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  linarith [H.two_beta]

lemma gamma_nonneg (j : Fin (J + 1)) : 0 ≤ γ j := by
  rw [← H.gamma_zero]; exact H.gamma_mono.monotone (Fin.zero_le j)

lemma gammaR_pos : 0 < γR := by
  have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  linarith [H.gammaR]

lemma csym_C2 (j : Fin (J + 1)) :
    ContDiffOn ℝ 2 (fun ω => csym c j (‖ω‖⁻¹ • ω)) (puncture (Freq d)) := by
  have h1 := H.c_C2 j
  have h2 : ContDiffOn ℝ 2 (fun ω : Freq d => c j (‖-ω‖⁻¹ • -ω)) (puncture (Freq d)) :=
    h1.comp contDiff_neg.contDiffOn fun x hx => neg_ne_zero.2 hx
  have e : (fun ω : Freq d => csym c j (‖ω‖⁻¹ • ω)) =
      fun ω => (c j (‖ω‖⁻¹ • ω) + c j (‖-ω‖⁻¹ • -ω)) / 2 := by
    funext ω; simp only [csym, norm_neg, smul_neg]
  rw [e]
  exact (h1.add h2).div_const 2

lemma eB_C2 (j : Fin (J + 1)) : ContDiffOn ℝ 2 (fun ω => eB c j (‖ω‖⁻¹ • ω)) (puncture (Freq d)) := by
  unfold eB; split_ifs
  · exact H.csym_C2 j
  · exact contDiffOn_const

omit H in
lemma homog (e : Freq d → ℝ) : ∀ t : ℝ, 0 < t → ∀ x : Freq d, e (‖t • x‖⁻¹ • (t • x)) = e (‖x‖⁻¹ • x) :=
  fun t ht x => by
    have := dir_smul ht x
    simp only [dir] at this
    rw [this]

omit H in
lemma eB_even (j : Fin (J + 1)) (y : Freq d) : eB c j (-y) = eB c j y := by
  unfold eB; split_ifs
  · simp only [csym, neg_neg]; ring
  · rfl

omit H in
/-- `w_j · jet(e_j) = jet(csym c_j)`. -/
lemma wB_jet (j : Fin (J + 1)) (s : ℝ) {ω : Freq d} (hω : ω ≠ 0) :
    wB c j * jetTerm (eB c j) s ω = jetTerm (csym c j) s ω := by
  unfold wB eB; split_ifs with h
  · rw [one_mul]
  · push_neg at h
    unfold jetTerm
    rw [h _ (normalize_mem_sphere hω), zero_mul, zero_mul]

lemma sphere_nonempty (hd : 0 < d) : (sphere (0 : Freq d) 1).Nonempty := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  exact (NormedSpace.sphere_nonempty).2 zero_le_one

lemma ok0 (hd : 0 < d) : ∃ y ∈ sphere (0 : Freq d) 1, csym c 0 y ≠ 0 := by
  obtain ⟨y, hy⟩ := sphere_nonempty H hd
  refine ⟨y, hy, ?_⟩
  have h1 := H.c0_pos y hy
  have h2 := H.c0_pos (-y) (by simpa using hy)
  unfold csym; positivity

lemma eB0 (hd : 0 < d) : eB c 0 = csym c 0 := by unfold eB; rw [if_pos (H.ok0 hd)]
lemma wB0 (hd : 0 < d) : wB c 0 = 1 := by unfold wB; rw [if_pos (H.ok0 hd)]

/-- The even part of `R`. -/
noncomputable def Rs (R : Freq d → ℝ) (ω : Freq d) : ℝ := (R ω + R (-ω)) / 2

/-- `f = ∑_j jet(csym c_j) + R_s` for `|ω| ≥ 1`. -/
lemma f_sym {ω : Freq d} (hω : 1 ≤ ‖ω‖) :
    f ω = ∑ j, jetTerm (csym c j) (2 * β + γ j) ω + Rs R ω := by
  have e1 := H.expansion ω hω
  have e2 := H.expansion (-ω) (by rwa [norm_neg])
  have hs : ∑ j, jetTerm (csym c j) (2 * β + γ j) ω =
      (∑ j, jetTerm (c j) (2 * β + γ j) ω + ∑ j, jetTerm (c j) (2 * β + γ j) (-ω)) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [jetTerm, csym, norm_neg, smul_neg]; ring
  have hf : f ω = (f ω + f (-ω)) / 2 := by rw [H.even]; ring
  rw [hf, e1, e2, hs, Rs]; ring

/-- The row-`0` remainder `f - ∑_i w_i jet(e_i)` equals `R_s` on `{|ω| ≥ 1}`. -/
lemma row0_eq {ω : Freq d} (hω : 1 ≤ ‖ω‖) :
    f ω - ∑ i, wB c i * jetTerm (eB c i) (2 * β + γ i) ω = Rs R ω := by
  have hω0 : ω ≠ 0 := fun h => by rw [h, norm_zero] at hω; linarith
  rw [H.f_sym hω, Finset.sum_congr rfl fun i _ => wB_jet i _ hω0]; ring

lemma Rs_C2 : ContDiffOn ℝ 2 (Rs R) {ω : Freq d | 1 < ‖ω‖} := by
  have h2 : ContDiffOn ℝ 2 (fun ω : Freq d => R (-ω)) {ω : Freq d | 1 < ‖ω‖} :=
    H.B2_C2.comp contDiff_neg.contDiffOn fun x (hx : 1 < ‖x‖) => by simpa using hx
  exact (H.B2_C2.add h2).div_const 2

lemma Rs_bound : ∃ C, 0 ≤ C ∧ (∀ ω : Freq d, 1 ≤ ‖ω‖ → |Rs R ω| ≤ C * ‖ω‖ ^ (-(2 * β + γR))) ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ 2 → ∀ ω : Freq d, 1 < ‖ω‖ →
      ‖iteratedFDeriv ℝ k (Rs R) ω‖ ≤ C * ‖ω‖ ^ (-(2 * β + γR) - k) := by
  obtain ⟨C₁, h₁⟩ := H.B1
  obtain ⟨C₂, h₂⟩ := H.B2
  refine ⟨|C₁| + |C₂|, by positivity, fun ω hω => ?_, fun k hk1 hk2 ω hω => ?_⟩
  · have a1 := h₁ ω hω
    have a2 := h₁ (-ω) (by rwa [norm_neg])
    rw [norm_neg] at a2
    have hp : 0 ≤ ‖ω‖ ^ (-(2 * β + γR)) := Real.rpow_nonneg (norm_nonneg _) _
    unfold Rs
    rw [abs_div, abs_two, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have := abs_add_le (R ω) (R (-ω))
    have : C₁ * ‖ω‖ ^ (-(2 * β + γR)) ≤ |C₁| * ‖ω‖ ^ (-(2 * β + γR)) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hp
    nlinarith [abs_nonneg C₂]
  · have hopen := exterior_mem_nhds hω
    have hk : ((k : ℕ) : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hk2
    have hR1 : ContDiffAt ℝ k R ω := ((H.B2_C2.of_le hk).contDiffAt hopen)
    have hω' : 1 < ‖-ω‖ := by rwa [norm_neg]
    have hR2 : ContDiffAt ℝ k (R ∘ ⇑(LinearIsometryEquiv.neg ℝ (E := Freq d))) ω :=
      ((H.B2_C2.of_le hk).contDiffAt (exterior_mem_nhds hω')).comp ω
        (LinearIsometryEquiv.neg ℝ).contDiff.contDiffAt
    have e : Rs R = (2 : ℝ)⁻¹ • (R + R ∘ ⇑(LinearIsometryEquiv.neg ℝ (E := Freq d))) := by
      funext x; simp [Rs, smul_eq_mul]; ring
    have hS : ContDiffAt ℝ k (R + R ∘ ⇑(LinearIsometryEquiv.neg ℝ (E := Freq d))) ω := hR1.add hR2
    rw [e, iteratedFDeriv_const_smul_apply hS, iteratedFDeriv_add_apply hR1 hR2, norm_smul]
    have n2 : ‖iteratedFDeriv ℝ k (R ∘ ⇑(LinearIsometryEquiv.neg ℝ (E := Freq d))) ω‖ =
        ‖iteratedFDeriv ℝ k R (-ω)‖ :=
      LinearIsometryEquiv.norm_iteratedFDeriv_comp_right (LinearIsometryEquiv.neg ℝ (E := Freq d)) R ω k
    have b1 := h₂ k hk1 hk2 ω hω
    have b2 := h₂ k hk1 hk2 (-ω) hω'
    rw [norm_neg] at b2
    have hp : 0 ≤ ‖ω‖ ^ (-(2 * β + γR) - k) := Real.rpow_nonneg (norm_nonneg _) _
    have t := norm_add_le (iteratedFDeriv ℝ k R ω)
      (iteratedFDeriv ℝ k (R ∘ ⇑(LinearIsometryEquiv.neg ℝ (E := Freq d))) ω)
    have : C₂ * ‖ω‖ ^ (-(2 * β + γR) - k) ≤ |C₂| * ‖ω‖ ^ (-(2 * β + γR) - k) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hp
    rw [Real.norm_eq_abs, abs_inv, abs_two]
    have hC1 : 0 ≤ |C₁| * ‖ω‖ ^ (-(2 * β + γR) - k) := mul_nonneg (abs_nonneg _) hp
    rw [n2] at t
    have : (|C₁| + |C₂|) * ‖ω‖ ^ (-(2 * β + γR) - k) =
        |C₁| * ‖ω‖ ^ (-(2 * β + γR) - k) + |C₂| * ‖ω‖ ^ (-(2 * β + γR) - k) := by ring
    rw [this]
    linarith

omit H in
lemma sum_mu (ω : Freq d) : ∑ j, muB j * basisB f c β γ j ω = f ω := by
  rw [Finset.sum_eq_single (0 : Fin (J + 1))]
  · simp [muB, basisB]
  · intro b _ hb; simp [muB, hb]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **The paper's model as a `ContModelPaper`** with the canonical basis built from `f`. -/
theorem toModel (hd : 0 < d) {J₀ : ℕ} {D : ContDesign d J₀} (hD : D.Admissible) :
    ContModelPaper (D.withBasis (basisB f c β γ)) f muB (eB c) β γ γR := by
  obtain ⟨CR, hCR0, hR0, hRk⟩ := H.Rs_bound
  have hβ := H.beta_pos
  have hs : 0 ≤ 2 * β + γR := by linarith [H.gammaR_pos]
  have ha : ∀ j, 0 ≤ 2 * β + γ j := fun j => by linarith [H.gamma_nonneg j]
  set F0 : Freq d → ℝ := fun ω => f ω - ∑ i, wB c i * jetTerm (eB c i) (2 * β + γ i) ω with hF0
  have hF0eq : ∀ ω : Freq d, 1 ≤ ‖ω‖ → F0 ω = Rs R ω := fun ω hω => H.row0_eq hω
  have hF0ev : ∀ ω : Freq d, 1 < ‖ω‖ → F0 =ᶠ[𝓝 ω] Rs R := fun ω hω =>
    Filter.eventually_of_mem (exterior_mem_nhds hω) fun x (hx : 1 < ‖x‖) => hF0eq x hx.le
  have hF0C2 : ContDiffOn ℝ 2 F0 {ω : Freq d | 1 < ‖ω‖} :=
    H.Rs_C2.congr fun x (hx : 1 < ‖x‖) => hF0eq x hx.le
  have hF0k : ∀ k : ℕ, 1 ≤ k → k ≤ 2 → ∀ ω : Freq d, 1 < ‖ω‖ →
      ‖iteratedFDeriv ℝ k F0 ω‖ ≤ CR * ‖ω‖ ^ (-(2 * β + γR) - k) := by
    intro k hk1 hk2 ω hω
    rw [((hF0ev ω hω).iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds]; exact hRk k hk1 hk2 ω hω
  have hF0all : ∀ k ≤ 2, ∀ ω : Freq d, 1 ≤ ‖ω‖ →
      ‖iteratedFDeriv ℝ k F0 ω‖ ≤ CR * ‖ω‖ ^ (-(2 * β + γR) - k) := by
    intro k hk ω hω
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, hF0eq ω hω]; simpa using hR0 ω hω
    · exact iter_bound_closed hs hCR0 hF0C2 hF0k k hk1 hk ω hω
  -- the basis
  have hhom : ∀ j, ∀ t : ℝ, 0 < t → ∀ x : Freq d,
      (fun ω => eB c j (‖ω‖⁻¹ • ω)) (t • x) = (fun ω => eB c j (‖ω‖⁻¹ • ω)) x := fun j => homog (eB c j)
  choose C0 hC0 using fun j => (symbolBounds_cutoffTerm (hhom j) (H.eB_C2 j) (ha j)).2.1
  obtain ⟨c₁, c₂, hc₁, hfb⟩ := H.ellip
  have hw1 : ∀ (ω : Freq d) (a : ℝ), 0 ≤ a → (1 + ‖ω‖) ^ (-a) ≤ 1 := fun ω a ha =>
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith)
  have hfC2 : ContDiffOn ℝ 2 f {ω : Freq d | 1 < ‖ω‖} := by
    have hsum : ContDiffOn ℝ 2 (fun ω => ∑ j, jetTerm (csym c j) (2 * β + γ j) ω) {ω : Freq d | 1 < ‖ω‖} :=
      ContDiffOn.sum fun j _ => (homog_term_contDiffOn (a := 2 * β + γ j) (H.csym_C2 j)).mono
        fun x (hx : 1 < ‖x‖) => show x ≠ 0 from fun h => by rw [h, norm_zero] at hx; linarith
    exact (hsum.add H.Rs_C2).congr fun x (hx : 1 < ‖x‖) => H.f_sym hx.le
  have hC : AssC2 (basisB f c β γ) (eB c) β γ γR := {
    meas := fun j => by
      unfold basisB; split_ifs
      · exact H.meas
      · exact (cutoffTerm_contDiff (H.eB_C2 j)).continuous.measurable
    bdd := by
      refine ⟨|c₂| + ∑ j, |C0 j|, fun j ω => ?_⟩
      have hS : 0 ≤ ∑ j, |C0 j| := Finset.sum_nonneg fun j _ => abs_nonneg _
      unfold basisB; split_ifs
      · obtain ⟨h1, h2⟩ := hfb ω
        have hp : 0 < (1 + ‖ω‖) ^ (-(2 * β)) := Real.rpow_pos_of_pos (by positivity) _
        have h0 : 0 ≤ f ω := le_trans (by positivity) h1
        rw [abs_of_nonneg h0]
        have : c₂ * (1 + ‖ω‖) ^ (-(2 * β)) ≤ |c₂| := by
          calc _ ≤ |c₂| * (1 + ‖ω‖) ^ (-(2 * β)) := mul_le_mul_of_nonneg_right (le_abs_self _) hp.le
            _ ≤ |c₂| * 1 := mul_le_mul_of_nonneg_left (hw1 ω _ (by linarith)) (abs_nonneg _)
            _ = |c₂| := mul_one _
        linarith
      · have h1 := hC0 j ω
        have h2 : C0 j * (1 + ‖ω‖) ^ (-(2 * β + γ j)) ≤ |C0 j| := by
          calc _ ≤ |C0 j| * (1 + ‖ω‖) ^ (-(2 * β + γ j)) :=
                mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (by positivity) _)
            _ ≤ |C0 j| * 1 := mul_le_mul_of_nonneg_left (hw1 ω _ (ha j)) (abs_nonneg _)
            _ = |C0 j| := mul_one _
        have h3 : |C0 j| ≤ ∑ j, |C0 j| :=
          Finset.single_le_sum (f := fun j => |C0 j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)
        linarith [abs_nonneg c₂]
    even := fun j ω => by
      unfold basisB; split_ifs
      · exact H.even ω
      · simp only [cutoffTerm, homogTerm, ContDiffBump.neg, norm_neg, smul_neg, eB_even]
    b0_asymp := by simpa [basisB] using (⟨c₁, c₂, hc₁, hfb⟩ : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ ∀ ω,
      c₁ * (1 + ‖ω‖) ^ (-(2 * β)) ≤ f ω ∧ f ω ≤ c₂ * (1 + ‖ω‖) ^ (-(2 * β)))
    e_cont := fun j => ((H.eB_C2 j).continuousOn.mono sphere_subset_puncture).congr fun y hy => by
      have h : ‖y‖ = 1 := mem_sphere_zero_iff_norm.1 hy
      simp only [h, inv_one, one_smul]
    e_even := fun j y => eB_even j y
    e_ne := fun j => by
      by_cases h : ∃ y ∈ sphere (0 : Freq d) 1, csym c j y ≠ 0
      · obtain ⟨y, hy, hne⟩ := h
        exact ⟨y, hy, by unfold eB; rw [if_pos ⟨y, hy, hne⟩]; exact hne⟩
      · obtain ⟨y, hy⟩ := sphere_nonempty H hd
        exact ⟨y, hy, by unfold eB; rw [if_neg h]; norm_num⟩
    e0_pos := fun y hy => by
      rw [H.eB0 hd]; unfold csym
      have := H.c0_pos y hy
      have := H.c0_pos (-y) (by simpa using hy)
      positivity
    expansion := by
      refine ⟨Matrix.of fun j i => if j = 0 then wB c i else if i = j then 1 else 0, CR, fun j => ?_,
        fun i j hij => ?_, fun j k hk ω hω => ?_⟩
      · by_cases hj : j = 0
        · subst hj; simp [H.wB0 hd]
        · simp [hj]
      · have hj : j ≠ 0 := fun h => by subst h; exact absurd hij (not_lt.2 (Fin.zero_le i))
        simp [hj, hij.ne]
      · by_cases hj : j = 0
        · subst hj
          have e : (fun ω => basisB f c β γ 0 ω - ∑ i, (Matrix.of fun j i =>
              if j = 0 then wB c i else if i = j then (1 : ℝ) else 0) 0 i *
                jetTerm (eB c i) (2 * β + γ i) ω) = F0 := by
            funext x; simp [basisB, hF0]
          rw [e]; exact hF0all k hk ω hω
        · have hz : (fun ω => basisB f c β γ j ω - ∑ i, (Matrix.of fun j i =>
              if j = 0 then wB c i else if i = j then (1 : ℝ) else 0) j i *
                jetTerm (eB c i) (2 * β + γ i) ω) =ᶠ[𝓝 ω] (0 : Freq d → ℝ) :=
            Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds
              (show ω ∈ {x : Freq d | (1 / 2 : ℝ) < ‖x‖} by show (1 / 2 : ℝ) < ‖ω‖; linarith))
              fun x (hx : (1 / 2 : ℝ) < ‖x‖) => by
                simp only [basisB, if_neg hj, Matrix.of_apply, ite_mul, one_mul, zero_mul,
                  Finset.sum_ite_eq', Finset.mem_univ, if_true]
                rw [cutoffTerm_eq_of_lt hx, Pi.zero_apply]; simp [homogTerm, jetTerm]
          rw [(hz.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
          exact mul_nonneg hCR0 (Real.rpow_nonneg (norm_nonneg _) _)
    e_C2 := H.eB_C2
    b_C2 := fun j => by
      unfold basisB; split_ifs
      · exact hfC2
      · exact (cutoffTerm_contDiff (H.eB_C2 j)).contDiffOn }
  have hAB : AssAB f (basisB f c β γ) muB β γR := {
    meas := H.meas
    asymp := ⟨c₁, c₂, hc₁, hfb⟩
    rem_bdd := ⟨0, fun ω => by rw [sum_mu, sub_self, abs_zero]⟩
    rem_symbol := ⟨0, fun k _ ω _ => by
      have e : (fun ω => f ω - ∑ j, muB j * basisB f c β γ j ω) = (0 : Freq d → ℝ) :=
        funext fun ω => by rw [sum_mu, sub_self, Pi.zero_apply]
      rw [e, iteratedFDeriv_zero, Pi.zero_apply, norm_zero, zero_mul]⟩
    mu0_pos := by simp [muB] }
  exact ContModelPaper.ofAdmissible (ContDesign.withBasis_admissible hD _) hd hC hAB H.even
    (hfC2.differentiableOn (by norm_num)) H.two_beta H.gamma_zero H.gamma_mono H.gamma_le H.gammaR

end AssABJet

variable {f : Freq d → ℝ} {c : Fin (J + 1) → Freq d → ℝ} {R : Freq d → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ}
  {γR : ℝ}

/-- **Lemma `lem:pilot` under Assumptions `ass:A`–`ass:B` only** (isotropic case: `c_0` constant on the sphere),
for any admissible design: `β̃ - β = U_N + V_N`, `U_N = O_P(R_N^{-d/2})`, `|V_N| ≤ C R_N^{-m}`, for
`0 < m ≤ min(2, γ_{J+1}, γ_j (j ≥ 1))` (i.e. `m ≤ min(γ₁, 2)`, `γ₁` read as `γ_{J+1}` if `J = 0`). -/
theorem lem_pilot_AB (hd : 0 < d) {J₀ : ℕ} (D : ContDesign d J₀) (hD : D.Admissible)
    (H : AssABJet f c R β γ γR) [IsFiniteMeasure (spectralMeasure volume f)]
    (hiso : ∃ c₀, ∀ y ∈ sphere (0 : Freq d) 1, c 0 y = c₀) {m : ℝ} (hm0 : 0 < m) (hm2 : m ≤ 2) (hmR : m ≤ γR)
    (hmj : ∀ j, j ≠ 0 → m ≤ γ j) :
    ∃ (U : ℕ → (Freq d → ℝ) → ℝ) (V : ℕ → ℝ),
      (∀ N ω, D.pilotLP (spectralMeasure volume f) N ω - β = U N ω + V N) ∧
      IsBigOP (fun _ => gaussianField (spectralMeasure volume f)) atTop U (fun N => D.R N ^ (-((d : ℝ) / 2))) ∧
      ∃ C, ∀ᶠ N in atTop, |V N| ≤ C * D.R N ^ (-m) := by
  obtain ⟨c₀, hc⟩ := hiso
  have hiso' : ∃ c₀, ∀ y ∈ sphere (0 : Freq d) 1, eB c 0 y = c₀ := ⟨c₀, fun y hy => by
    rw [H.eB0 hd]; unfold csym; rw [hc y hy, hc (-y) (by simpa using hy)]; ring⟩
  exact (H.toModel hd hD).lem_pilot_model hiso' hm0 hm2 hmR hmj

/-- **Lemma `lem:ratiopilot` under Assumptions `ass:A`–`ass:B` only** (isotropic or not), for any admissible
design: `β̃ - β = U_N + V_N`, `U_N = O_P(R_N^{-d/2})`, `|V_N| ≤ C R_N^{-m}`, `0 < m ≤ min(2, γ_{J+1}, γ_j (j ≥ 1))`. -/
theorem lem_ratiopilot_AB (hd : 0 < d) {J₀ : ℕ} (D : ContDesign d J₀) (hD : D.Admissible)
    (H : AssABJet f c R β γ γR) [IsFiniteMeasure (spectralMeasure volume f)] {m : ℝ} (hm0 : 0 < m)
    (hm2 : m ≤ 2) (hmR : m ≤ γR) (hmj : ∀ j, j ≠ 0 → m ≤ γ j) :
    ∃ (U : ℕ → (Freq d → ℝ) → ℝ) (V : ℕ → ℝ),
      (∀ N ω, D.pilotRatio (spectralMeasure volume f) N ω - β = U N ω + V N) ∧
      IsBigOP (fun _ => gaussianField (spectralMeasure volume f)) atTop U (fun N => D.R N ^ (-((d : ℝ) / 2))) ∧
      ∃ C, ∀ᶠ N in atTop, |V N| ≤ C * D.R N ^ (-m) :=
  (H.toModel hd hD).lem_ratiopilot_model hm0 hm2 hmR hmj

end Microergodic
