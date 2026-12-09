import Mathlib
import Microergodic.Theorem1.JetDichotomy

/-!
# Non-vacuity of Theorem `thm:dichotomy` (`thm_dichotomy_paper`): an explicit jet family
(paper: Assumptions `ass:A`, `ass:B`; Theorem `thm:dichotomy`)

The hypotheses of `thm_dichotomy_paper` are satisfied by an explicit family, and both alternatives of the
dichotomy occur. In `d = 1`, with `Θ = (0, ∞)`:

`f_θ(ω) = θ (1 + |ω|²)⁻¹` (the Ornstein–Uhlenbeck / Matérn-`1/2` spectral density up to normalisation, with the
variance-type parameter `θ`), `β = 1`, `J = 0`, `γ_j = 2j` (so `γ₀ = 0`, `γ₁ = 2`), `c₀(θ, y) = θ`.

* `cauchyFamily`: the `JetFamily`.
* `cauchyFamily_assumptionA`, `cauchyFamily_assumptionB_paper`, `cauchyFamily_even`, `cauchyFamily_measurable`:
  all hypotheses of `thm_dichotomy_paper`.
* `cauchyFamily_jetMap_ne`: `θ ≠ θ' → M_1(θ) ≠ M_1(θ')`.
* `cauchy_singular_unitInterval`: the concrete case `D = [0,1]` (as a subset of `ℝ¹ = EuclideanSpace ℝ (Fin 1)`).
-/

namespace Microergodic

open GaussianLean MeasureTheory Bornology Metric

/-- The parameter space `Θ = (0, ∞)`. -/
abbrev PosReal := {θ : ℝ // 0 < θ}

/-- The explicit jet family: `d = 1`, `f_θ(ω) = θ/(1+|ω|²)`, `β = 1`, `J = 0`, `γ_j = 2j`, `c_j(θ, y) = θ`. -/
noncomputable def cauchyFamily : JetFamily PosReal 1 where
  β := 1
  J := 0
  γ := fun j => 2 * j
  f := fun θ ω => θ.1 / (1 + ‖ω‖ ^ 2)
  c := fun θ _ _ => θ.1

lemma one_add_rpow_neg_two {r : ℝ} (hr : 0 ≤ r) : (1 + r) ^ (-2 * (1 : ℝ)) = ((1 + r) ^ 2)⁻¹ := by
  rw [show (-2 * (1 : ℝ)) = -(2 : ℝ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_two]

theorem cauchyFamily_assumptionA : cauchyFamily.AssumptionA := by
  refine ⟨by norm_num [cauchyFamily], fun θ => ⟨θ.1, 2 * θ.1, θ.2, by linarith [θ.2], fun ω => ?_⟩⟩
  have hθ := θ.2
  have hr := norm_nonneg ω
  simp only [cauchyFamily]
  rw [one_add_rpow_neg_two hr]
  set r := ‖ω‖
  have h1 : 0 < 1 + r ^ 2 := by positivity
  have h2 : 0 < (1 + r) ^ 2 := by positivity
  constructor
  · rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hθ.le h1 (by nlinarith)
  · rw [← div_eq_mul_inv, div_le_div_iff₀ h1 h2]
    nlinarith [sq_nonneg (r - 1)]

theorem cauchyFamily_exponents : cauchyFamily.Exponents where
  gamma_zero := by simp [cauchyFamily]
  gamma_lt := by intro i hi; simp only [cauchyFamily] at *; push_cast; linarith
  gamma_J_le := by simp [cauchyFamily]
  gamma_J1_gt := by simp [cauchyFamily]; norm_num

theorem cauchyFamily_expansion (θ : PosReal) : cauchyFamily.IsExpansion (cauchyFamily.f θ) (cauchyFamily.c θ) := by
  refine ⟨θ.1, fun ω hω => ?_⟩
  have hθ := θ.2
  simp only [JetFamily.jetSum, cauchyFamily, zero_add, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.cast_zero, Nat.cast_one]
  set r := ‖ω‖
  have hr : 0 < r := by linarith
  rw [show (-2 * (1 : ℝ) - 2 * 0) = -((2 : ℕ) : ℝ) by norm_num,
    show (-2 * (1 : ℝ) - 2 * 1) = -((4 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg hr.le, Real.rpow_neg hr.le, Real.rpow_natCast, Real.rpow_natCast]
  have h1 : 0 < 1 + r ^ 2 := by positivity
  have hr2 : 0 < r ^ 2 := by positivity
  have heq : θ.1 / (1 + r ^ 2) - θ.1 * (r ^ 2)⁻¹ = -(θ.1 / (r ^ 2 * (1 + r ^ 2))) := by
    field_simp; ring
  rw [heq, abs_neg, abs_of_pos (by positivity), ← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have : r ^ 4 ≤ r ^ 2 * (1 + r ^ 2) := by nlinarith
  nlinarith

theorem cauchyFamily_coeffC2 : cauchyFamily.CoeffC2 := fun _ _ _ => contDiffOn_const

theorem cauchyFamily_assumptionB_paper : cauchyFamily.AssumptionB_paper where
  exponents := cauchyFamily_exponents
  coeff_C2 := cauchyFamily_coeffC2
  c0_pos := fun θ _ _ => θ.2
  expansion := cauchyFamily_expansion

theorem cauchyFamily_even : ∀ θ ω, cauchyFamily.f θ (-ω) = cauchyFamily.f θ ω := by
  intro θ ω; simp [cauchyFamily]

theorem cauchyFamily_measurable : ∀ θ, Measurable (cauchyFamily.f θ) := by
  intro θ
  show Measurable fun ω : Freq 1 => θ.1 / (1 + ‖ω‖ ^ 2)
  exact (continuous_const.div (continuous_const.add (continuous_norm.pow 2))
    (fun ω => (by positivity : (0 : ℝ) < 1 + ‖ω‖ ^ 2).ne')).measurable

/-- Different parameters have different `1`-jets: `M_1(θ) = (c₀(θ, ·)) = (θ)`. -/
theorem cauchyFamily_jetMap_ne {θ θ' : PosReal} (h : θ ≠ θ') :
    cauchyFamily.jetMap θ ≠ cauchyFamily.jetMap θ' := by
  intro hj
  rw [JetFamily.jetMap_eq_iff] at hj
  have := hj 0 le_rfl (EuclideanSpace.single 0 1) (by simp)
  exact h (Subtype.ext this)

theorem cauchyFamily_jetMap_eq_iff (θ θ' : PosReal) :
    cauchyFamily.jetMap θ = cauchyFamily.jetMap θ' ↔ θ = θ' :=
  ⟨fun h => by_contra fun hne => cauchyFamily_jetMap_ne hne h, fun h => h ▸ rfl⟩

theorem cauchyFamily_integrable (θ : PosReal) : Integrable (cauchyFamily.f θ) :=
  integrable_of_assumptionA cauchyFamily cauchyFamily_assumptionA
    (fun θ => (cauchyFamily_measurable θ).aestronglyMeasurable) θ

/-- The laws of the stationary Gaussian fields with spectral densities `f_θ = θ/(1+|ω|²)` on `ℝ¹`. -/
noncomputable def cauchyLaw : PosReal → Measure (Path 1) :=
  fieldLawOfDensity cauchyFamily.f cauchyFamily_integrable

/-- The two equivalences for this family on a bounded `D` with nonempty interior: equivalent iff `θ = θ'`,
singular iff `θ ≠ θ'`. -/
theorem cauchy_dichotomy_iff (θ θ' : PosReal) {D : Set (Freq 1)} (hD : IsBounded D)
    (hDi : (interior D).Nonempty) :
    (LawEquiv cauchyLaw θ θ' D ↔ θ = θ') ∧ (LawSingular cauchyLaw θ θ' D ↔ θ ≠ θ') := by
  have h := thm_dichotomy_paper_iff cauchyFamily_assumptionA cauchyFamily_assumptionB_paper cauchyFamily_even
    cauchyFamily_measurable θ θ' hD hDi
  simp only [ne_eq, cauchyFamily_jetMap_eq_iff] at h
  exact h

/-- The unit interval `[0, 1]` as a subset of `ℝ¹ = EuclideanSpace ℝ (Fin 1)`. -/
def unitInterval1 : Set (Freq 1) := {x | x 0 ∈ Set.Icc (0 : ℝ) 1}

lemma norm_freq1 (x : Freq 1) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

theorem unitInterval1_isBounded : IsBounded unitInterval1 := by
  refine (isBounded_closedBall (x := (0 : Freq 1)) (r := 1)).subset fun x hx => ?_
  obtain ⟨h0, h1⟩ := hx
  rw [mem_closedBall, dist_zero_right, norm_freq1, abs_of_nonneg h0]
  exact h1

theorem unitInterval1_interior_nonempty : (interior unitInterval1).Nonempty := by
  have hc : Continuous fun x : Freq 1 => x 0 := by fun_prop
  have hopen : IsOpen {x : Freq 1 | x 0 ∈ Set.Ioo (0 : ℝ) 1} := isOpen_Ioo.preimage hc
  refine ⟨EuclideanSpace.single 0 (1 / 2), interior_maximal (fun x hx => ?_) hopen ?_⟩
  · exact Set.Ioo_subset_Icc_self hx
  · simp; norm_num

/-- **Concrete conclusion on `[0, 1]`**: the laws of the fields with spectral densities `θ/(1+ω²)` and
`θ'/(1+ω²)` restricted to `[0,1]` are mutually singular iff `θ ≠ θ'`, and equivalent iff `θ = θ'`. -/
theorem cauchy_unitInterval (θ θ' : PosReal) :
    (LawEquiv cauchyLaw θ θ' unitInterval1 ↔ θ = θ') ∧ (LawSingular cauchyLaw θ θ' unitInterval1 ↔ θ ≠ θ') :=
  cauchy_dichotomy_iff θ θ' unitInterval1_isBounded unitInterval1_interior_nonempty

end Microergodic
