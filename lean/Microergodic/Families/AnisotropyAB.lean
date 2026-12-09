import Mathlib
import Microergodic.Families.MaternAllDimensions
import Microergodic.Families.Anisotropy

/-!
# Corollary `cor:families`(3) / `cor:familiesfull`(3): geometric anisotropy, Assumptions A–B and identification
(paper: the paper Corollary `cor:families`(3); the paper Corollary `cor:familiesfull`(3))

`f_θ(ω) = C_ν φ (α² + |Aω|²)^{-β}`, `β = ν + d/2`, `θ = (φ, α, A)` with `φ, α > 0`, `A` invertible, `ν > 0` known.

* `anisoFam d ν`: the `JetFamily`, `J = ⌊d/4⌋`, `γ_j = 2j`, direction-dependent coefficients
  `c_j(θ, y) = C_ν φ binom(-β, j) α^{2j} |Ay|^{-2β-2j}`.
* `anisoFam_assumptionA`, `anisoFam_assumptionB_paper`: Assumptions `ass:A`, `ass:B` (the coefficients are `C²`
  on `ℝ^d ∖ {0}` as functions of the direction, `c₀ > 0`, (B1) with `γ_{J+1} = 2(J+1) > d/2`).
* `aniso_jet_iff`: equal `d`-jets iff `φ^{-1/β}AᵀA` agree, and, when `d ≥ 4`, also `α^{-2}AᵀA` agree.
* `cor_families_aniso`: **Theorem `thm:dichotomy` for the anisotropic Matérn family**: on a bounded domain with
  nonempty interior the laws are equivalent iff `φ^{-1/β}AᵀA = φ'^{-1/β}A'ᵀA'` (and `α^{-2}AᵀA = α'^{-2}A'ᵀA'` when
  `d ≥ 4`), and mutually singular otherwise; `cor_families_aniso_microergodic`: microergodic ⇔ function of these
  matrices.
-/

namespace Microergodic

open GaussianLean MeasureTheory Bornology Metric Finset Real Matrix

set_option linter.unusedSectionVars false

variable {d : ℕ} {ν : ℝ}

/-- Anisotropy parameters `θ = (φ, α, A)`. -/
structure AnisoParam (d : ℕ) where
  φ : ℝ
  α : ℝ
  A : Matrix (Fin d) (Fin d) ℝ
  φ_pos : 0 < φ
  α_pos : 0 < α
  det_ne : A.det ≠ 0

/-- `ω ↦ Aω` on `ℝ^d`. -/
noncomputable def aL (A : Matrix (Fin d) (Fin d) ℝ) : Freq d →L[ℝ] Freq d :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)

lemma aL_apply (A : Matrix (Fin d) (Fin d) ℝ) (ω : Freq d) : (aL A ω).ofLp = A *ᵥ ω.ofLp := by
  rfl

lemma aL_inv_cancel {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.det ≠ 0) (ω : Freq d) : aL A⁻¹ (aL A ω) = ω := by
  have h : (aL A⁻¹ (aL A ω)).ofLp = ω.ofLp := by
    rw [aL_apply, aL_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (Ne.isUnit hA), Matrix.one_mulVec]
  ext i
  exact congrFun h i

lemma aL_ne_zero {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.det ≠ 0) {ω : Freq d} (hω : ω ≠ 0) : aL A ω ≠ 0 := by
  intro h; apply hω; rw [← aL_inv_cancel hA ω, h, map_zero]

/-- `‖Aω‖² = ωᵀAᵀAω`. -/
lemma aL_norm_sq (A : Matrix (Fin d) (Fin d) ℝ) (ω : Freq d) : ‖aL A ω‖ ^ 2 = qf (Aᵀ * A) ω.ofLp := by
  rw [qf_AtA, ← aL_apply, EuclideanSpace.norm_eq, sq_sqrt (by positivity)]
  simp [dotProduct, sq]

/-- `m|ω| ≤ |Aω| ≤ M|ω|`. -/
lemma aL_bounds {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.det ≠ 0) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ ω, m * ‖ω‖ ≤ ‖aL A ω‖ ∧ ‖aL A ω‖ ≤ M * ‖ω‖ := by
  refine ⟨(‖aL A⁻¹‖ + 1)⁻¹, ‖aL A‖ + 1, by positivity, by positivity, fun ω => ⟨?_, ?_⟩⟩
  · have h1 : ‖ω‖ ≤ ‖aL A⁻¹‖ * ‖aL A ω‖ := by
      conv_lhs => rw [← aL_inv_cancel hA ω]
      exact (aL A⁻¹).le_opNorm _
    rw [inv_mul_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg (aL A ω)]
  · nlinarith [(aL A).le_opNorm ω, norm_nonneg ω]

/-- **The anisotropic Matérn jet family.** -/
noncomputable def anisoFam (d : ℕ) (ν : ℝ) : JetFamily (AnisoParam d) d where
  β := ν + d / 2
  J := d / 4
  γ := fun j => 2 * j
  f := fun θ ω => maternCnu d ν * θ.φ * (θ.α ^ 2 + ‖aL θ.A ω‖ ^ 2) ^ (-(ν + d / 2))
  c := fun θ j y => maternCnu d ν * θ.φ * mwc j (ν + d / 2) * (θ.α ^ 2) ^ j *
    ‖aL θ.A y‖ ^ (-(2 * (ν + d / 2)) - 2 * j)

lemma anisoFam_f (θ : AnisoParam d) (ω : Freq d) :
    (anisoFam d ν).f θ ω = mDensity (maternCnu d ν * θ.φ) (θ.α ^ 2) (ν + d / 2) (aL θ.A ω) := rfl

lemma one_add_rpow_cmp {m M r s β : ℝ} (hm : 0 < m) (hM : 0 < M) (hr : 0 ≤ r) (hβ : 0 ≤ β)
    (h1 : m * r ≤ s) (h2 : s ≤ M * r) :
    (max M 1) ^ (-(2 * β)) * (1 + r) ^ (-(2 * β)) ≤ (1 + s) ^ (-(2 * β)) ∧
      (1 + s) ^ (-(2 * β)) ≤ (min m 1) ^ (-(2 * β)) * (1 + r) ^ (-(2 * β)) := by
  have hs : 0 ≤ s := le_trans (by positivity) h1
  have hmin : 0 < min m 1 := lt_min hm one_pos
  constructor
  · rw [← mul_rpow (by positivity) (by positivity)]
    refine rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
    have := le_max_left M 1; have := le_max_right M 1
    nlinarith
  · rw [← mul_rpow hmin.le (by positivity)]
    refine rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
    have := min_le_left m 1; have := min_le_right m 1
    nlinarith

theorem anisoFam_assumptionA (hν : 0 < ν) : (anisoFam d ν).AssumptionA := by
  refine ⟨by simp only [anisoFam]; linarith, fun θ => ?_⟩
  have hd : (0 : ℝ) ≤ d / 2 := by positivity
  set β := ν + (d : ℝ) / 2
  have hβ : 0 < β := by simp only [β]; linarith
  set K := maternCnu d ν * θ.φ
  have hK : 0 < K := mul_pos (maternCnu_pos d hν) θ.φ_pos
  obtain ⟨m, M, hm, hM, hb⟩ := aL_bounds θ.det_ne
  have ha : 0 < θ.α ^ 2 := pow_pos θ.α_pos 2
  refine ⟨K * ((θ.α ^ 2 + 1) ^ (-β) * (max M 1) ^ (-(2 * β))),
    K * ((min (θ.α ^ 2) 1 / 2) ^ (-β) * (min m 1) ^ (-(2 * β))), by positivity, by
      have : 0 < min m 1 := lt_min hm one_pos
      have : 0 < min (θ.α ^ 2) 1 := lt_min ha one_pos
      positivity, fun ω => ?_⟩
  have e : -2 * (anisoFam d ν).β = -(2 * β) := by simp only [anisoFam, β]; ring
  rw [e]
  show K * ((θ.α ^ 2 + 1) ^ (-β) * (max M 1) ^ (-(2 * β))) * (1 + ‖ω‖) ^ (-(2 * β)) ≤
      K * (θ.α ^ 2 + ‖aL θ.A ω‖ ^ 2) ^ (-β) ∧
    K * (θ.α ^ 2 + ‖aL θ.A ω‖ ^ 2) ^ (-β) ≤
      K * ((min (θ.α ^ 2) 1 / 2) ^ (-β) * (min m 1) ^ (-(2 * β))) * (1 + ‖ω‖) ^ (-(2 * β))
  obtain ⟨b1, b2⟩ := mw_bracket ha hβ.le le_rfl (norm_nonneg (aL θ.A ω))
  obtain ⟨c1, c2⟩ := one_add_rpow_cmp hm hM (norm_nonneg ω) hβ.le (hb ω).1 (hb ω).2
  have p1 : 0 ≤ (θ.α ^ 2 + 1) ^ (-β) := by positivity
  have p2 : 0 ≤ (min (θ.α ^ 2) 1 / 2) ^ (-β) := by
    have : 0 < min (θ.α ^ 2) 1 := lt_min ha one_pos
    positivity
  constructor
  · have := mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left c1 p1) b1) hK.le
    linarith
  · have := mul_le_mul_of_nonneg_left (le_trans b2 (mul_le_mul_of_nonneg_left c2 p2)) hK.le
    linarith

theorem anisoFam_exponents : (anisoFam d ν).Exponents where
  gamma_zero := by simp [anisoFam]
  gamma_lt := by intro i _; simp only [anisoFam]; push_cast; linarith
  gamma_J_le := by simp only [anisoFam]; exact_mod_cast (matern_J_floor d).1
  gamma_J1_gt := by simp only [anisoFam]; exact_mod_cast (matern_J_floor d).2

/-- The jet term in the direction of `ω`: `‖A dir ω‖^x ‖ω‖^x = ‖Aω‖^x`. -/
lemma aL_dir_rpow (A : Matrix (Fin d) (Fin d) ℝ) {ω : Freq d} (hω : ω ≠ 0) (x : ℝ) :
    ‖aL A (dir ω)‖ ^ x * ‖ω‖ ^ x = ‖aL A ω‖ ^ x := by
  have hr : 0 < ‖ω‖ := norm_pos_iff.2 hω
  rw [dir, map_smul, norm_smul, norm_inv, norm_norm, ← mul_rpow (by positivity) hr.le,
    mul_comm, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]

theorem anisoFam_expansion (hν : 0 < ν) (θ : AnisoParam d) :
    (anisoFam d ν).IsExpansion ((anisoFam d ν).f θ) ((anisoFam d ν).c θ) := by
  set β := ν + (d : ℝ) / 2
  set n := d / 4 + 1
  set K := maternCnu d ν * θ.φ
  have hK : 0 < K := mul_pos (maternCnu_pos d hν) θ.φ_pos
  have hβ : 0 ≤ β := by have : (0 : ℝ) ≤ d / 2 := by positivity
                        simp only [β]; linarith
  obtain ⟨m, M, hm, hM, hb⟩ := aL_bounds θ.det_ne
  set E := -2 * (anisoFam d ν).β - (anisoFam d ν).γ ((anisoFam d ν).J + 1)
  have hE : E = -(2 * β + 2 * (n : ℝ)) := by simp only [E, anisoFam, n, β]; push_cast; ring
  have hE0 : E ≤ 0 := by rw [hE]; have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  refine ⟨K * (2 ^ (β + n) * (β + n) ^ n * |θ.α ^ 2| ^ n) * m ^ E, fun ω hω => ?_⟩
  set r := ‖ω‖
  have hr : 0 < r := by linarith
  have hω0 : ω ≠ 0 := norm_pos_iff.1 hr
  set s := ‖aL θ.A ω‖
  have hs : 0 < s := norm_pos_iff.2 (aL_ne_zero θ.det_ne hω0)
  have key : (anisoFam d ν).f θ ω - (anisoFam d ν).jetSum ((anisoFam d ν).c θ) ω =
      K * mwR n β (θ.α ^ 2) (0 + s ^ 2) := by
    simp only [JetFamily.jetSum, anisoFam, mwR, zero_add, mul_sub, mul_sum]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    have h1 : (s ^ 2) ^ (-β - (j : ℝ)) = s ^ (-(2 * β) - 2 * (j : ℝ)) := by
      rw [← rpow_natCast, ← rpow_mul hs.le]; push_cast; ring_nf
    have h2 := aL_dir_rpow θ.A hω0 (-(2 * β) - 2 * (j : ℝ))
    rw [show -2 * β - 2 * (j : ℝ) = -(2 * β) - 2 * (j : ℝ) by ring, h1]
    simp only [K, β] at h2 ⊢
    rw [← h2]; ring
  have hb' := mwR_val_le n hβ le_rfl hs (A := θ.α ^ 2) (by nlinarith [sq_nonneg θ.α, sq_nonneg s])
  rw [zero_add] at key hb'
  rw [← hE] at hb'
  rw [key, abs_mul, abs_of_pos hK]
  have hsm : s ^ E ≤ m ^ E * r ^ E := by
    rw [← mul_rpow hm.le hr.le]
    exact rpow_le_rpow_of_nonpos (by positivity) (hb ω).1 hE0
  have hQ : 0 ≤ 2 ^ (β + n) * (β + n) ^ n * |θ.α ^ 2| ^ n := by positivity
  calc K * |mwR n β (θ.α ^ 2) (s ^ 2)| ≤ K * (2 ^ (β + n) * (β + n) ^ n * |θ.α ^ 2| ^ n * s ^ E) :=
        mul_le_mul_of_nonneg_left hb' hK.le
    _ ≤ K * (2 ^ (β + n) * (β + n) ^ n * |θ.α ^ 2| ^ n * (m ^ E * r ^ E)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsm hQ) hK.le
    _ = _ := by ring

theorem anisoFam_coeffC2 : (anisoFam d ν).CoeffC2 := by
  intro θ j _
  refine contDiffOn_const.mul ?_
  intro x hx
  have hx' : x ≠ 0 := hx
  have hL : aL θ.A (dir x) ≠ 0 := aL_ne_zero θ.det_ne (by
    intro h; have := norm_dir hx'; rw [h, norm_zero] at this; exact zero_ne_one this)
  have h1 : ContDiffWithinAt ℝ 2 (fun ω => aL θ.A (dir ω)) (puncture (Freq d)) x :=
    (aL θ.A).contDiff.contDiffAt.comp_contDiffWithinAt x (contDiffOn_dir x hx)
  have h2 : ContDiffWithinAt ℝ 2 (fun ω => ‖aL θ.A (dir ω)‖) (puncture (Freq d)) x :=
    (contDiffAt_norm ℝ hL).comp_contDiffWithinAt x h1
  exact h2.rpow_const_of_ne (norm_ne_zero_iff.2 hL)

theorem anisoFam_assumptionB_paper (hν : 0 < ν) : (anisoFam d ν).AssumptionB_paper where
  exponents := anisoFam_exponents
  coeff_C2 := anisoFam_coeffC2
  c0_pos := fun θ y hy => by
    simp only [anisoFam, mwc_zero, pow_zero, mul_one]
    have hy0 : y ≠ 0 := by intro h; rw [h, norm_zero] at hy; exact zero_ne_one hy
    have := norm_pos_iff.2 (aL_ne_zero θ.det_ne hy0)
    exact mul_pos (mul_pos (maternCnu_pos d hν) θ.φ_pos) (rpow_pos_of_pos this _)
  expansion := anisoFam_expansion hν

theorem anisoFam_even : ∀ θ ω, (anisoFam d ν).f θ (-ω) = (anisoFam d ν).f θ ω := by
  intro θ ω; simp [anisoFam]

theorem anisoFam_measurable : ∀ θ, Measurable ((anisoFam d ν).f θ) := fun θ => by
  have : (anisoFam d ν).f θ = fun ω => mDensity (maternCnu d ν * θ.φ) (θ.α ^ 2) (ν + d / 2) (aL θ.A ω) := rfl
  rw [this]
  exact ((mDensity_contDiff (pow_pos θ.α_pos 2) _ _ (n := 0)).continuous.comp (aL θ.A).continuous).measurable

/-- The laws of the anisotropic Matérn fields. -/
noncomputable def anisoLaw (d : ℕ) {ν : ℝ} (hν : 0 < ν) : AnisoParam d → Measure (Path d) :=
  fieldLawOfDensity (anisoFam d ν).f
    (integrable_of_assumptionA _ (anisoFam_assumptionA hν) fun θ => (anisoFam_measurable θ).aestronglyMeasurable)

/-! ### Identification -/

/-- `φ^{-1/β} AᵀA`. -/
noncomputable def AnisoParam.M0 (β : ℝ) (θ : AnisoParam d) : Matrix (Fin d) (Fin d) ℝ :=
  θ.φ ^ (-1 / β) • (θ.Aᵀ * θ.A)

/-- `α^{-2} AᵀA`. -/
noncomputable def AnisoParam.M1 (θ : AnisoParam d) : Matrix (Fin d) (Fin d) ℝ :=
  (θ.α ^ 2)⁻¹ • (θ.Aᵀ * θ.A)

lemma isSymm_AtA (A : Matrix (Fin d) (Fin d) ℝ) : (Aᵀ * A).IsSymm := by
  simp [Matrix.IsSymm, Matrix.transpose_mul]

lemma qf_smul_left (t : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) (y : Fin d → ℝ) : qf (t • M) y = t * qf M y := by
  simp only [qf]; rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- Equality of symmetric matrices `t•AᵀA` from the values of `t‖Ay‖²` on the unit sphere. -/
lemma smul_AtA_eq_of_sphere {t t' : ℝ} {A A' : Matrix (Fin d) (Fin d) ℝ}
    (h : ∀ y : Freq d, ‖y‖ = 1 → t * ‖aL A y‖ ^ 2 = t' * ‖aL A' y‖ ^ 2) :
    t • (Aᵀ * A) = t' • (A'ᵀ * A') := by
  refine quadForm_ext ((isSymm_AtA A).smul t) ((isSymm_AtA A').smul t') fun y => ?_
  rw [qf_smul_left, qf_smul_left]
  set w : Freq d := WithLp.toLp 2 y
  rcases eq_or_ne w 0 with hw | hw
  · have : y = 0 := by simpa [w] using congrArg WithLp.ofLp hw
    subst this; simp [qf]
  · have hr : 0 < ‖w‖ := norm_pos_iff.2 hw
    have hu := h (‖w‖⁻¹ • w) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne'])
    simp only [map_smul, norm_smul, norm_inv, norm_norm, mul_pow] at hu
    have hy : y = w.ofLp := rfl
    rw [hy, ← aL_norm_sq, ← aL_norm_sq]
    have hp : (‖w‖⁻¹) ^ 2 ≠ 0 := by positivity
    have : t * ‖aL A w‖ ^ 2 * (‖w‖⁻¹) ^ 2 = t' * ‖aL A' w‖ ^ 2 * (‖w‖⁻¹) ^ 2 := by linarith
    exact mul_right_cancel₀ hp this

/-- Conversely, equal matrices give equal `t‖Ay‖²`. -/
lemma sphere_of_smul_AtA_eq {t t' : ℝ} {A A' : Matrix (Fin d) (Fin d) ℝ}
    (h : t • (Aᵀ * A) = t' • (A'ᵀ * A')) (y : Freq d) : t * ‖aL A y‖ ^ 2 = t' * ‖aL A' y‖ ^ 2 := by
  rw [aL_norm_sq, aL_norm_sq, ← qf_smul_left, ← qf_smul_left, h]

lemma c0_eq (θ : AnisoParam d) (y : Freq d) :
    (anisoFam d ν).c θ 0 y = maternCnu d ν * θ.φ * ‖aL θ.A y‖ ^ (-(2 * (ν + d / 2))) := by
  simp [anisoFam, mwc_zero]

/-- `c_j = c₀ · binom-type factor · (α²‖Ay‖^{-2})^j`, so `c_j` is determined by `c₀` and `α²‖Ay‖^{-2}`. -/
lemma cj_eq (θ : AnisoParam d) (j : ℕ) {y : Freq d} (hy : aL θ.A y ≠ 0) :
    (anisoFam d ν).c θ j y = (anisoFam d ν).c θ 0 y * mwc j (ν + d / 2) * (θ.α ^ 2 * (‖aL θ.A y‖ ^ 2)⁻¹) ^ j := by
  rw [c0_eq]
  simp only [anisoFam]
  have hs : 0 < ‖aL θ.A y‖ := norm_pos_iff.2 hy
  rw [rpow_sub hs, mul_pow, inv_pow, ← pow_mul, show (2 * (j : ℝ)) = ((2 * j : ℕ) : ℝ) by push_cast; ring,
    rpow_natCast]
  field_simp
  ring

/-- `c₀` determines `φ^{-1/β}‖Ay‖²`. -/
lemma c0_iff (hν : 0 < ν) (θ θ' : AnisoParam d) {y : Freq d} (hy : y ≠ 0) :
    (anisoFam d ν).c θ 0 y = (anisoFam d ν).c θ' 0 y ↔
      θ.φ ^ (-1 / (ν + d / 2)) * ‖aL θ.A y‖ ^ 2 = θ'.φ ^ (-1 / (ν + d / 2)) * ‖aL θ'.A y‖ ^ 2 := by
  set β := ν + (d : ℝ) / 2
  have hβ : 0 < β := by have : (0 : ℝ) ≤ d / 2 := by positivity
                        simp only [β]; linarith
  have hs := norm_pos_iff.2 (aL_ne_zero θ.det_ne hy)
  have hs' := norm_pos_iff.2 (aL_ne_zero θ'.det_ne hy)
  rw [c0_eq, c0_eq]
  have hC := maternCnu_pos d hν
  -- `x ↦ x^{-1/β}` is injective on `(0,∞)` and maps `φ s^{-2β}` to `φ^{-1/β} s²`
  have key : ∀ (φ s : ℝ), 0 < φ → 0 < s → (φ * s ^ (-(2 * β))) ^ (-1 / β) = φ ^ (-1 / β) * s ^ 2 := by
    intro φ s hφ hs
    rw [mul_rpow hφ.le (by positivity), ← rpow_mul hs.le,
      show -(2 * β) * (-1 / β) = (2 : ℕ) by field_simp; norm_num, rpow_natCast]
  constructor
  · intro h
    have h' : θ.φ * ‖aL θ.A y‖ ^ (-(2 * β)) = θ'.φ * ‖aL θ'.A y‖ ^ (-(2 * β)) := by
      rw [mul_assoc, mul_assoc] at h; exact mul_left_cancel₀ hC.ne' h
    rw [← key _ _ θ.φ_pos hs, ← key _ _ θ'.φ_pos hs', h']
  · intro h
    rw [← key _ _ θ.φ_pos hs, ← key _ _ θ'.φ_pos hs'] at h
    have hinj := (rpow_left_injOn (x := -1 / β) (div_ne_zero (by norm_num) hβ.ne'))
    have h' : θ.φ * ‖aL θ.A y‖ ^ (-(2 * β)) = θ'.φ * ‖aL θ'.A y‖ ^ (-(2 * β)) :=
      hinj (mul_pos θ.φ_pos (rpow_pos_of_pos hs _)).le (mul_pos θ'.φ_pos (rpow_pos_of_pos hs' _)).le h
    rw [mul_assoc, mul_assoc, h']

/-- **Identification for geometric anisotropy**: equal `d`-jets iff `φ^{-1/β}AᵀA` agree and, when `d ≥ 4`,
`α^{-2}AᵀA` agree. -/
theorem aniso_jet_iff (hd : 0 < d) (hν : 0 < ν) (θ θ' : AnisoParam d) :
    (anisoFam d ν).jetMap θ = (anisoFam d ν).jetMap θ' ↔
      θ.M0 (ν + d / 2) = θ'.M0 (ν + d / 2) ∧ (4 ≤ d → θ.M1 = θ'.M1) := by
  rw [JetFamily.jetMap_eq_iff]
  set β := ν + (d : ℝ) / 2
  have hβ : 0 < β := by have : (0 : ℝ) ≤ d / 2 := by positivity
                        simp only [β]; linarith
  have hm1 : mwc 1 β ≠ 0 := mwc_one_ne_zero hβ
  have hC := maternCnu_pos d hν
  have hy0 : ∀ y : Freq d, ‖y‖ = 1 → y ≠ 0 := fun y hy h => by rw [h, norm_zero] at hy; exact zero_ne_one hy
  -- on the sphere, given equal `c₀`, `c₁` equal iff `α^{-2}‖Ay‖²` equal
  have c1_iff : ∀ y : Freq d, y ≠ 0 → (anisoFam d ν).c θ 0 y = (anisoFam d ν).c θ' 0 y →
      ((anisoFam d ν).c θ 1 y = (anisoFam d ν).c θ' 1 y ↔
        (θ.α ^ 2)⁻¹ * ‖aL θ.A y‖ ^ 2 = (θ'.α ^ 2)⁻¹ * ‖aL θ'.A y‖ ^ 2) := by
    intro y hy h0
    have hs := norm_pos_iff.2 (aL_ne_zero θ.det_ne hy)
    have hs' := norm_pos_iff.2 (aL_ne_zero θ'.det_ne hy)
    rw [cj_eq θ 1 (aL_ne_zero θ.det_ne hy), cj_eq θ' 1 (aL_ne_zero θ'.det_ne hy), h0, pow_one, pow_one]
    have hc0 : (anisoFam d ν).c θ' 0 y * mwc 1 (ν + d / 2) ≠ 0 := by
      rw [c0_eq]; exact mul_ne_zero (mul_pos (mul_pos hC θ'.φ_pos) (rpow_pos_of_pos hs' _)).ne' hm1
    rw [mul_right_inj' hc0]
    have ha := pow_pos θ.α_pos 2
    have ha' := pow_pos θ'.α_pos 2
    constructor
    · intro h
      have := congrArg (·⁻¹) h
      simp only [mul_inv, inv_inv] at this
      linarith [this]
    · intro h
      have := congrArg (·⁻¹) h
      simp only [mul_inv, inv_inv] at this
      linarith [this]
  constructor
  · intro h
    have h0 : ∀ y : Freq d, ‖y‖ = 1 → (anisoFam d ν).c θ 0 y = (anisoFam d ν).c θ' 0 y :=
      fun y hy => h 0 (Nat.zero_le _) y hy
    refine ⟨smul_AtA_eq_of_sphere fun y hy => (c0_iff hν θ θ' (hy0 y hy)).1 (h0 y hy), fun hd4 => ?_⟩
    exact smul_AtA_eq_of_sphere fun y hy => by
      have := (c1_iff y (hy0 y hy) (h0 y hy)).1 (h 1 (by simp only [anisoFam]; omega) y hy)
      linarith
  · rintro ⟨h0, h1⟩ j hj y hy
    have hc0 : (anisoFam d ν).c θ 0 y = (anisoFam d ν).c θ' 0 y :=
      (c0_iff hν θ θ' (hy0 y hy)).2 (sphere_of_smul_AtA_eq h0 y)
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · exact hc0
    have hd4 : 4 ≤ d := by simp only [anisoFam] at hj; omega
    have hr : (θ.α ^ 2)⁻¹ * ‖aL θ.A y‖ ^ 2 = (θ'.α ^ 2)⁻¹ * ‖aL θ'.A y‖ ^ 2 := sphere_of_smul_AtA_eq (h1 hd4) y
    have hs := norm_pos_iff.2 (aL_ne_zero θ.det_ne (hy0 y hy))
    have hs' := norm_pos_iff.2 (aL_ne_zero θ'.det_ne (hy0 y hy))
    have hr' : θ.α ^ 2 * (‖aL θ.A y‖ ^ 2)⁻¹ = θ'.α ^ 2 * (‖aL θ'.A y‖ ^ 2)⁻¹ := by
      have := congrArg (·⁻¹) hr
      simpa only [mul_inv, inv_inv, mul_comm] using this
    rw [cj_eq θ j (aL_ne_zero θ.det_ne (hy0 y hy)), cj_eq θ' j (aL_ne_zero θ'.det_ne (hy0 y hy)), hc0, hr']

/-- **Corollary `cor:families`(3) (geometric anisotropy), identification** from Theorem `thm:dichotomy`:
on a bounded domain with nonempty interior, the laws are equivalent iff `φ^{-1/β}AᵀA` agree and, when `d ≥ 4`,
`α^{-2}AᵀA` agree; mutually singular otherwise. -/
theorem cor_families_aniso (hd : 0 < d) (hν : 0 < ν) (θ θ' : AnisoParam d)
    {D : Set (Freq d)} (hD : IsBounded D) (hDi : (interior D).Nonempty) :
    (LawEquiv (anisoLaw d hν) θ θ' D ↔ θ.M0 (ν + d / 2) = θ'.M0 (ν + d / 2) ∧ (4 ≤ d → θ.M1 = θ'.M1)) ∧
      (LawSingular (anisoLaw d hν) θ θ' D ↔
        ¬ (θ.M0 (ν + d / 2) = θ'.M0 (ν + d / 2) ∧ (4 ≤ d → θ.M1 = θ'.M1))) := by
  have h := thm_dichotomy_paper_iff (anisoFam_assumptionA hν) (anisoFam_assumptionB_paper hν)
    anisoFam_even anisoFam_measurable θ θ' hD hDi
  simp only [ne_eq, aniso_jet_iff hd hν] at h
  exact h

/-- Microergodic parameter functions are exactly the functions of `φ^{-1/β}AᵀA` (and of `α^{-2}AᵀA` when
`d ≥ 4`). -/
theorem cor_families_aniso_microergodic (hd : 0 < d) (hν : 0 < ν)
    {D : Set (Freq d)} (hD : IsBounded D) (hDi : (interior D).Nonempty) {X : Type*} (g : AnisoParam d → X) :
    IsMicroergodic (anisoLaw d hν) D g ↔
      ∀ θ θ' : AnisoParam d, θ.M0 (ν + d / 2) = θ'.M0 (ν + d / 2) → (4 ≤ d → θ.M1 = θ'.M1) → g θ = g θ' := by
  rw [anisoLaw, isMicroergodic_iff_factorsThrough_jet_paper (anisoFam_assumptionA hν)
    (anisoFam_assumptionB_paper hν) anisoFam_even anisoFam_measurable hD hDi g]
  simp only [Function.FactorsThrough, aniso_jet_iff hd hν]
  exact ⟨fun h θ θ' h0 h1 => h ⟨h0, h1⟩, fun h θ θ' hh => h θ θ' hh.1 hh.2⟩

end Microergodic
