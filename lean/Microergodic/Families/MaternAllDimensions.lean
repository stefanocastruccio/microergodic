import Mathlib
import Microergodic.Theorem1.JetDichotomy
import Microergodic.Families.MaternContinuous
import Microergodic.Theorem3.AsymptoticNormality
import Microergodic.Families.MaternCoefficients

/-!
# Corollary `cor:materall` (Matérn in every dimension), fully assembled
(paper: Corollary `cor:materall` and its proof)

Matérn family on `ℝ^d`, `d ≥ 1`, `ν > 0` known, `θ = (σ², α)` with `σ², α > 0`:
`f_θ(ω) = C_ν φ (α² + |ω|²)^{-β}`, `C_ν = Γ(ν + d/2)/(π^{d/2} Γ(ν))`, `φ = σ² α^{2ν}`, `β = ν + d/2`.

* `maternFam d ν`: the `JetFamily` with `J = ⌊d/4⌋`, `γ_j = 2j`, `c_j = C_ν φ binom(-β, j) α^{2j}`
  (`mwc_eq_choose`: the coefficient `mwc j β` is `Ring.choose (-β) j`).
* `maternFam_assumptionA`, `maternFam_assumptionB_paper`: Assumptions `ass:A` and `ass:B` (C² coefficients,
  `c₀ > 0`, (B1) with `γ_{J+1} = 2(J+1) > d/2`), with an explicit remainder bound from `mwR_val_le`.
* **Identifiability** (item 1): `cor_materall_ident_le3` (`d ≤ 3`: equivalent iff equal `φ`, singular iff
  different `φ`), `cor_materall_ident_ge4` (`d ≥ 4`: equivalent iff `θ = θ'`), `cor_materall_microergodic_le3`,
  `cor_materall_microergodic_ge4` (microergodic ⇔ function of `φ`, resp. every function, e.g. `α`, `σ²`),
  `cor_materall_c2` (`d ≥ 8`: `c₂` is a function of `(c₀, c₁)`).
* **Estimation** (item 2): `cor_materall_model` (the Matérn density and basis `(α_b² + |ω|²)^{-β-j}` satisfy the
  model of Theorem `thm:clt` in every dimension, with `μ_j = C_νφ binom(-β,j)(α² - α_b²)^j`), and
  `cor_materall_clt` (the CLT of Theorem `thm:clt` for this model); `maternFam_f_d4` identifies the `d = 4` density with
  the one of `cor_matern_matern` (Corollary `cor:matern`); `5 ≤ d ≤ 7`: `cor_materall_range` (FAMMaternRange).
-/

namespace Microergodic

open GaussianLean MeasureTheory Bornology Metric Finset Real Filter ProbabilityTheory
open scoped Topology

set_option linter.unusedSectionVars false

/-- `mwc m s = binom(-s, m)`. -/
theorem mwc_eq_choose (s : ℝ) (m : ℕ) : mwc m s = Ring.choose (-s) m := by
  induction m with
  | zero => simp [mwc_zero]
  | succ k ih =>
    rw [choose_succ_real, ← ih, mwc, mwc, prod_range_succ, Nat.factorial_succ, pow_succ]
    push_cast
    have : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    ring

/-- The Matérn parameters `θ = (σ², α)`, `σ², α > 0`. -/
@[ext] structure MatParam where
  σ2 : ℝ
  α : ℝ
  σ2_pos : 0 < σ2
  α_pos : 0 < α

/-- `C_ν = Γ(ν + d/2)/(π^{d/2} Γ(ν))`. -/
noncomputable def maternCnu (d : ℕ) (ν : ℝ) : ℝ := Gamma (ν + d / 2) / (π ^ ((d : ℝ) / 2) * Gamma ν)

/-- `φ = σ² α^{2ν}`. -/
noncomputable def MatParam.φ (ν : ℝ) (θ : MatParam) : ℝ := θ.σ2 * θ.α ^ (2 * ν)

lemma maternCnu_pos (d : ℕ) {ν : ℝ} (hν : 0 < ν) : 0 < maternCnu d ν := by
  unfold maternCnu
  have : (0 : ℝ) ≤ d / 2 := by positivity
  exact div_pos (Gamma_pos_of_pos (by linarith)) (mul_pos (by positivity) (Gamma_pos_of_pos hν))

lemma MatParam.φ_pos (ν : ℝ) (θ : MatParam) : 0 < θ.φ ν :=
  mul_pos θ.σ2_pos (rpow_pos_of_pos θ.α_pos _)

/-- **The Matérn jet family** in dimension `d`. -/
noncomputable def maternFam (d : ℕ) (ν : ℝ) : JetFamily MatParam d where
  β := ν + d / 2
  J := d / 4
  γ := fun j => 2 * j
  f := fun θ ω => maternCnu d ν * θ.φ ν * (θ.α ^ 2 + ‖ω‖ ^ 2) ^ (-(ν + d / 2))
  c := fun θ j _ => maternCnu d ν * θ.φ ν * mwc j (ν + d / 2) * (θ.α ^ 2) ^ j

variable {d : ℕ} {ν : ℝ}

lemma maternFam_f (θ : MatParam) :
    (maternFam d ν).f θ = mDensity (maternCnu d ν * θ.φ ν) (θ.α ^ 2) (ν + d / 2) := rfl

/-- The jet coefficients are `c_j = C_ν φ binom(-β, j) α^{2j}`. -/
theorem maternFam_c (θ : MatParam) (j : ℕ) (y : Freq d) :
    (maternFam d ν).c θ j y = maternCnu d ν * θ.φ ν * Ring.choose (-(ν + d / 2)) j * θ.α ^ (2 * j) := by
  simp only [maternFam, mwc_eq_choose, pow_mul]

theorem maternFam_assumptionA (hν : 0 < ν) : (maternFam d ν).AssumptionA := by
  refine ⟨by simp only [maternFam]; linarith, fun θ => ?_⟩
  have hd : (0 : ℝ) ≤ d / 2 := by positivity
  have hC : 0 < maternCnu d ν * θ.φ ν := mul_pos (maternCnu_pos d hν) (θ.φ_pos ν)
  obtain ⟨c₁, c₂, hc₁, h⟩ := (mDensity_assAB (d := d) hC (pow_pos θ.α_pos 2) one_pos
    (by linarith : 0 < ν + d / 2) 0).asymp
  refine ⟨c₁, max c₂ 1, hc₁, lt_of_lt_of_le one_pos (le_max_right _ _), fun ω => ?_⟩
  have e : -2 * (maternFam d ν).β = -(2 * (ν + d / 2)) := by simp only [maternFam]; ring
  rw [e, maternFam_f]
  obtain ⟨h1, h2⟩ := h ω
  have hX : 0 ≤ (1 + ‖ω‖) ^ (-(2 * (ν + d / 2))) := by positivity
  exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hX)⟩

theorem maternFam_exponents : (maternFam d ν).Exponents where
  gamma_zero := by simp [maternFam]
  gamma_lt := by intro i _; simp only [maternFam]; push_cast; linarith
  gamma_J_le := by
    simp only [maternFam]
    have := (matern_J_floor d).1
    exact_mod_cast this
  gamma_J1_gt := by
    simp only [maternFam]
    have := (matern_J_floor d).2
    exact_mod_cast this

/-- The (B1) expansion with an explicit remainder. -/
theorem maternFam_expansion (hν : 0 < ν) (θ : MatParam) :
    (maternFam d ν).IsExpansion ((maternFam d ν).f θ) ((maternFam d ν).c θ) := by
  set β := ν + (d : ℝ) / 2
  set n := d / 4 + 1
  set K := maternCnu d ν * θ.φ ν
  have hK : 0 < K := mul_pos (maternCnu_pos d hν) (θ.φ_pos ν)
  have hβ : 0 ≤ β := by have : (0 : ℝ) ≤ d / 2 := by positivity
                        simp only [β]; linarith
  refine ⟨K * (2 ^ (β + n) * (β + n) ^ n * |θ.α ^ 2| ^ n), fun ω hω => ?_⟩
  set r := ‖ω‖
  have hr : 0 < r := by linarith
  have key : (maternFam d ν).f θ ω - (maternFam d ν).jetSum ((maternFam d ν).c θ) ω =
      K * mwR n β (θ.α ^ 2) (0 + r ^ 2) := by
    simp only [JetFamily.jetSum, maternFam, mwR, zero_add, mul_sub, mul_sum]
    congr 1
    refine sum_congr rfl fun m _ => ?_
    have : (r ^ 2) ^ (-β - (m : ℝ)) = r ^ (-2 * β - 2 * (m : ℝ)) := by
      rw [← rpow_natCast, ← rpow_mul hr.le]; push_cast; ring_nf
    rw [this]; simp only [K, β]; ring
  have hb := mwR_val_le n hβ le_rfl hr (A := θ.α ^ 2) (by nlinarith [sq_nonneg θ.α, sq_nonneg r])
  have e : -(2 * β + 2 * (n : ℝ)) = -2 * (maternFam d ν).β - (maternFam d ν).γ ((maternFam d ν).J + 1) := by
    simp only [maternFam, n, β]; push_cast; ring
  rw [e] at hb
  rw [key, abs_mul, abs_of_pos hK]
  calc K * |mwR n β (θ.α ^ 2) (0 + r ^ 2)| ≤ K * (2 ^ (β + n) * (β + n) ^ n * |θ.α ^ 2| ^ n *
        r ^ (-2 * (maternFam d ν).β - (maternFam d ν).γ ((maternFam d ν).J + 1))) := by
          exact mul_le_mul_of_nonneg_left hb hK.le
    _ = _ := by ring

theorem maternFam_assumptionB_paper (hν : 0 < ν) : (maternFam d ν).AssumptionB_paper where
  exponents := maternFam_exponents
  coeff_C2 := fun _ _ _ => contDiffOn_const
  c0_pos := fun θ _ _ => by
    simp only [maternFam, mwc_zero, pow_zero, mul_one]
    exact mul_pos (maternCnu_pos d hν) (θ.φ_pos ν)
  expansion := maternFam_expansion hν

theorem maternFam_even : ∀ θ ω, (maternFam d ν).f θ (-ω) = (maternFam d ν).f θ ω := by
  intro θ ω; simp [maternFam]

theorem maternFam_measurable : ∀ θ, Measurable ((maternFam d ν).f θ) := fun θ => by
  rw [maternFam_f]
  exact (mDensity_contDiff (pow_pos θ.α_pos 2) _ _ (n := 0)).continuous.measurable

/-- The laws of the Matérn fields. -/
noncomputable def maternLaw (d : ℕ) {ν : ℝ} (hν : 0 < ν) : MatParam → Measure (Path d) :=
  fieldLawOfDensity (maternFam d ν).f
    (integrable_of_assumptionA _ (maternFam_assumptionA hν) fun θ => (maternFam_measurable θ).aestronglyMeasurable)

/-! ### The jet relation -/

lemma maternFam_jetMap_iff (hd : 0 < d) (hν : 0 < ν) (θ θ' : MatParam) :
    (maternFam d ν).jetMap θ = (maternFam d ν).jetMap θ' ↔
      ∀ j ≤ d / 4, θ.φ ν * mwc j (ν + d / 2) * (θ.α ^ 2) ^ j = θ'.φ ν * mwc j (ν + d / 2) * (θ'.α ^ 2) ^ j := by
  rw [JetFamily.jetMap_eq_iff]
  obtain ⟨y, hy, -⟩ := exists_unit hd
  have hC := (maternCnu_pos d hν).ne'
  constructor
  · intro h j hj
    have := h j hj y (by simpa using hy)
    simp only [maternFam] at this
    have e : ∀ x : ℝ, maternCnu d ν * x = maternCnu d ν * (θ'.φ ν * mwc j (ν + d / 2) * (θ'.α ^ 2) ^ j) →
        x = θ'.φ ν * mwc j (ν + d / 2) * (θ'.α ^ 2) ^ j := fun x hx => mul_left_cancel₀ hC hx
    exact e _ (by simpa only [mul_assoc] using this)
  · intro h j hj y _
    simp only [maternFam]
    simp only [mul_assoc] at h ⊢
    rw [h j hj]

lemma mwc_one_ne_zero {β : ℝ} (hβ : 0 < β) : mwc 1 β ≠ 0 := by
  rw [mwc_eq_choose]; exact choose_neg_ne_zero hβ 1

/-- `d ≤ 3`: the jet is `c₀ = C_ν φ`; equal jets iff equal `φ`. -/
theorem maternFam_jetMap_iff_le3 (hd : 0 < d) (hd3 : d ≤ 3) (hν : 0 < ν) (θ θ' : MatParam) :
    (maternFam d ν).jetMap θ = (maternFam d ν).jetMap θ' ↔ θ.φ ν = θ'.φ ν := by
  rw [maternFam_jetMap_iff hd hν]
  constructor
  · intro h; simpa [mwc_zero] using h 0 (by omega)
  · intro h j hj
    have : j = 0 := by omega
    subst this; simp [mwc_zero, h]

/-- `d ≥ 4`: the jet contains `c₁ = -C_ν β φ α²`; equal jets iff `θ = θ'`. -/
theorem maternFam_jetMap_iff_ge4 (hd4 : 4 ≤ d) (hν : 0 < ν) (θ θ' : MatParam) :
    (maternFam d ν).jetMap θ = (maternFam d ν).jetMap θ' ↔ θ = θ' := by
  rw [maternFam_jetMap_iff (by omega) hν]
  constructor
  · intro h
    have h0 := h 0 (by omega)
    simp only [mwc_zero, pow_zero, mul_one] at h0
    have h1 := h 1 (by omega)
    have hβ : 0 < ν + (d : ℝ) / 2 := by positivity
    rw [h0, pow_one, pow_one] at h1
    have ha2 : θ.α ^ 2 = θ'.α ^ 2 :=
      mul_left_cancel₀ (mul_ne_zero (θ'.φ_pos ν).ne' (mwc_one_ne_zero hβ)) h1
    have ha : θ.α = θ'.α := (pow_left_inj₀ θ.α_pos.le θ'.α_pos.le two_ne_zero).1 ha2
    have hs : θ.σ2 = θ'.σ2 := by
      unfold MatParam.φ at h0
      rw [ha] at h0
      exact mul_right_cancel₀ (rpow_pos_of_pos θ'.α_pos _).ne' h0
    exact MatParam.ext hs ha
  · rintro rfl _ _; rfl

/-- **Corollary `cor:materall`, identifiability, `d ≤ 3`** (Zhang 2004): on a bounded domain with nonempty
interior, the Matérn laws are equivalent iff `σ²α^{2ν} = σ'²α'^{2ν}`, and mutually singular otherwise. -/
theorem cor_materall_ident_le3 (hd : 0 < d) (hd3 : d ≤ 3) (hν : 0 < ν) (θ θ' : MatParam)
    {D : Set (Freq d)} (hD : IsBounded D) (hDi : (interior D).Nonempty) :
    (LawEquiv (maternLaw d hν) θ θ' D ↔ θ.φ ν = θ'.φ ν) ∧
      (LawSingular (maternLaw d hν) θ θ' D ↔ θ.φ ν ≠ θ'.φ ν) := by
  have h := thm_dichotomy_paper_iff (maternFam_assumptionA hν) (maternFam_assumptionB_paper hν)
    maternFam_even maternFam_measurable θ θ' hD hDi
  simp only [ne_eq, maternFam_jetMap_iff_le3 hd hd3 hν] at h
  exact h

/-- **Corollary `cor:materall`, identifiability, `d ≥ 4`** (Pillai 2026 for `d = 4`, Anderes 2010 for `d ≥ 5`):
the Matérn laws are equivalent iff `(σ², α) = (σ'², α')`, and mutually singular otherwise. -/
theorem cor_materall_ident_ge4 (hd4 : 4 ≤ d) (hν : 0 < ν) (θ θ' : MatParam)
    {D : Set (Freq d)} (hD : IsBounded D) (hDi : (interior D).Nonempty) :
    (LawEquiv (maternLaw d hν) θ θ' D ↔ θ = θ') ∧ (LawSingular (maternLaw d hν) θ θ' D ↔ θ ≠ θ') := by
  have h := thm_dichotomy_paper_iff (maternFam_assumptionA hν) (maternFam_assumptionB_paper hν)
    maternFam_even maternFam_measurable θ θ' hD hDi
  simp only [ne_eq, maternFam_jetMap_iff_ge4 hd4 hν] at h
  exact h

/-- `d ≤ 3`: a parameter function is microergodic iff it is a function of `φ = σ²α^{2ν}`. -/
theorem cor_materall_microergodic_le3 (hd : 0 < d) (hd3 : d ≤ 3) (hν : 0 < ν)
    {D : Set (Freq d)} (hD : IsBounded D) (hDi : (interior D).Nonempty) {X : Type*} (g : MatParam → X) :
    IsMicroergodic (maternLaw d hν) D g ↔ Function.FactorsThrough g (MatParam.φ ν) := by
  rw [maternLaw, isMicroergodic_iff_factorsThrough_jet_paper (maternFam_assumptionA hν)
    (maternFam_assumptionB_paper hν) maternFam_even maternFam_measurable hD hDi g]
  simp only [Function.FactorsThrough, maternFam_jetMap_iff_le3 hd hd3 hν]

/-- `d ≤ 3`: the range `α` is not microergodic (only `φ` is). -/
theorem cor_materall_alpha_not_microergodic_le3 (hd : 0 < d) (hd3 : d ≤ 3) (hν : 0 < ν)
    {D : Set (Freq d)} (hD : IsBounded D) (hDi : (interior D).Nonempty) :
    ¬ IsMicroergodic (maternLaw d hν) D MatParam.α := by
  rw [cor_materall_microergodic_le3 hd hd3 hν hD hDi]
  intro h
  have e := @h ⟨1, 1, one_pos, one_pos⟩ ⟨(2 : ℝ) ^ (-(2 * ν)), 2, by positivity, two_pos⟩ (by
    simp only [MatParam.φ, one_rpow, mul_one]
    rw [rpow_neg (by norm_num), inv_mul_cancel₀ (by positivity)])
  norm_num at e

/-- `d ≥ 4`: every parameter function, in particular `α` and `σ²`, is microergodic. -/
theorem cor_materall_microergodic_ge4 (hd4 : 4 ≤ d) (hν : 0 < ν)
    {D : Set (Freq d)} (hD : IsBounded D) (hDi : (interior D).Nonempty) {X : Type*} (g : MatParam → X) :
    IsMicroergodic (maternLaw d hν) D g := by
  rw [maternLaw, isMicroergodic_iff_factorsThrough_jet_paper (maternFam_assumptionA hν)
    (maternFam_assumptionB_paper hν) maternFam_even maternFam_measurable hD hDi g]
  intro a b hab
  rw [maternFam_jetMap_iff_ge4 hd4 hν] at hab
  rw [hab]

/-- The coefficients in the notation `maternC` of `Families.MaternCoefficients`. -/
theorem maternFam_c_eq (θ : MatParam) (j : ℕ) (y : Freq d) :
    (maternFam d ν).c θ j y = maternC (maternCnu d ν) (θ.φ ν) (ν + d / 2) (θ.α ^ 2) j := by
  rw [maternFam_c, maternC, pow_mul]

/-- `c₁ = -C_ν β φ α²`. -/
theorem cor_materall_c1 (θ : MatParam) (y : Freq d) :
    (maternFam d ν).c θ 1 y = -maternCnu d ν * (ν + d / 2) * θ.φ ν * θ.α ^ 2 := by
  rw [maternFam_c_eq, maternC_one, maternC]; simp; ring

/-- `d ≥ 8`: `c₂ = (β+1)/(2β) c₁²/c₀` is a function of `(c₀, c₁)` (larger jets identify nothing new). -/
theorem cor_materall_c2 (hν : 0 < ν) (θ : MatParam) (y : Freq d) :
    (maternFam d ν).c θ 2 y = (ν + d / 2 + 1) / (2 * (ν + d / 2)) * (maternFam d ν).c θ 1 y ^ 2 /
      (maternFam d ν).c θ 0 y := by
  simp only [maternFam_c_eq]
  have hβ : 0 < ν + (d : ℝ) / 2 := by positivity
  exact matern_c2 (maternCnu_pos d hν).ne' (θ.φ_pos ν).ne' hβ.ne'

/-! ### Estimation (item 2): Theorem `thm:clt` applies in every dimension -/

/-- `μ_j = C_νφ binom(-β, j)(α² - α_b²)^j`. -/
theorem cor_materall_mu (θ : MatParam) (αb2 : ℝ) (j : Fin (d / 4 + 1)) :
    mMu (maternCnu d ν * θ.φ ν) (θ.α ^ 2) αb2 (ν + d / 2) (d / 4) j =
      maternCnu d ν * θ.φ ν * Ring.choose (-(ν + d / 2)) j * (θ.α ^ 2 - αb2) ^ (j : ℕ) := by
  rw [mMu, mwc_eq_choose]

/-- **The Matérn model of Theorem `thm:clt` in every dimension**: the Matérn density with the basis
`b_j = (α_b² + |ω|²)^{-β-j}`, `j ≤ J = ⌊d/4⌋`, satisfies Assumptions A–C (`ContModelPaper`), with the concrete
continuous design `mCont`. -/
theorem cor_materall_model (hd : 0 < d) (hν : 0 < ν) (θ : MatParam) {αb2 : ℝ} (hA : 0 < αb2) :
    ContModelPaper (mCont d (d / 4) αb2 (ν + d / 2)) ((maternFam d ν).f θ)
      (mMu (maternCnu d ν * θ.φ ν) (θ.α ^ 2) αb2 (ν + d / 2) (d / 4)) (mDir (d / 4)) (ν + d / 2)
      (mGamma (d / 4)) (mGammaR (d / 4)) :=
  matern_contModelPaper hd (by omega) (by omega) hA (mul_pos (maternCnu_pos d hν) (θ.φ_pos ν))
    (pow_pos θ.α_pos 2) (by linarith)

lemma maternFam_isFinite (hν : 0 < ν) (θ : MatParam) :
    IsFiniteMeasure (spectralMeasure volume ((maternFam d ν).f θ)) :=
  isFiniteMeasure_spectralMeasure volume (integrable_of_assumptionA _ (maternFam_assumptionA hν)
    (fun θ => (maternFam_measurable θ).aestronglyMeasurable) θ)

/-- **Corollary `cor:materall`, estimation**: the CLT of Theorem `thm:clt` for the Matérn field in every
dimension `d ≥ 1` (all jet amplitudes `μ_j`, `j ≤ ⌊d/4⌋`, jointly, normalized by `√D_N`). -/
theorem cor_materall_clt (hd : 0 < d) (hν : 0 < ν) (θ : MatParam) {αb2 : ℝ} (hA : 0 < αb2)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → EuclideanSpace ℝ (Fin (d / 4 + 1))}
    (hY : HasLaw Y (multivariateGaussian 0
      (((mMu (maternCnu d ν * θ.φ ν) (θ.α ^ 2) αb2 (ν + d / 2) (d / 4)) 0 ^ 2 *
        (mCont d (d / 4) αb2 (ν + d / 2)).kappa) • (contG (mDir (d := d) (d / 4)) (mGamma (d / 4)))⁻¹)) P') :
    haveI := maternFam_isFinite (d := d) hν θ
    (contG (mDir (d := d) (d / 4)) (mGamma (d / 4))).PosDef ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ)
        (sqrtD ((mCont d (d / 4) αb2 (ν + d / 2)).K N) (mCont d (d / 4) αb2 (ν + d / 2)).a)
        (WithLp.toLp 2 ((mCont d (d / 4) αb2 (ν + d / 2)).est
            (spectralMeasure (volume : Measure (Freq d)) ((maternFam d ν).f θ)) N ω) -
          WithLp.toLp 2 (mMu (maternCnu d ν * θ.φ ν) (θ.α ^ 2) αb2 (ν + d / 2) (d / 4))))
      atTop Y (fun _ => gaussianField (spectralMeasure (volume : Measure (Freq d)) ((maternFam d ν).f θ))) P' :=
  by
  have := maternFam_isFinite (d := d) hν θ
  exact thm_clt_full2 _ _ _ _ _ _ _ (cor_materall_model hd hν θ hA) hY

end Microergodic
