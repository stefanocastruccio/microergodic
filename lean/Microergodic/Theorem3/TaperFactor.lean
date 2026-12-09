import Mathlib
import Microergodic.Grid.LimitObjects

/-!
# `κ_χ = ∑_{m ∈ Λ} |ρ_χ(m)|² = L^d ∫χ⁴/(∫χ²)²` in every dimension
(paper: definition of `κ_χ` before Theorem `thm:clt`; Section `sec:grid`)

`ρ_χ(m) = ∫χ²(t)e^{-i⟪m,t⟫}dt / ∫χ²` for `m ∈ Λ = (2π/L)ℤ^d` (`rhoChiSq χ L m = |ρ_χ(m)|²`). For a continuous,
compactly supported `χ` with support in a cube `a + [0, L]^d`, Parseval's identity on the torus `ℝ^d/ℤ^d`
(Mathlib's `hasSum_sq_mFourierCoeff`), applied to `s ↦ χ(a + Ls)²`, gives

  `∑_m |∫χ²e^{-i⟪m,t⟫}|² = L^d ∫χ⁴`, hence `∑_m |ρ_χ(m)|² = κ_χ = L^d∫χ⁴/(∫χ²)²` (`hasSum_rhoChiSq`).
-/

open MeasureTheory Complex GaussianLean Set UnitAddTorus
open scoped Real RealInnerProductSpace

namespace Microergodic

set_option linter.unusedSectionVars false

/- Mathlib's Parseval identity on the torus is stated for the Haar probability measure on `UnitAddCircle`
(a local instance of `Mathlib/Analysis/Fourier/AddCircleMulti.lean`); we use the same instance, which avoids a costly
unification with `AddCircle.measureSpace 1`. -/
attribute [local instance high] instMeasureSpaceUnitAddCircle

variable {d : ℕ}

/-- `|ρ_χ(m)|² = |∫χ²(t) e^{-i⟪m,t⟫} dt|² / (∫χ²)²`, `m = (2π/L) m'`, `m' ∈ ℤ^d`. -/
noncomputable def rhoChiSq (χ : Freq d → ℝ) (L : ℝ) (m : Fin d → ℤ) : ℝ :=
  ‖∫ t, ((χ t ^ 2 : ℝ) : ℂ) * Complex.exp (-(⟪latticePt d (2 * π / L) m, t⟫ : ℂ) * Complex.I)‖ ^ 2 /
    (∫ t, χ t ^ 2) ^ 2

lemma rhoChiSq_nonneg (χ : Freq d → ℝ) (L : ℝ) (m : Fin d → ℤ) : 0 ≤ rhoChiSq χ L m := by
  unfold rhoChiSq; positivity

/-- The cube `a + [0, L]^d`. -/
def cubeSet (a : Freq d) (L : ℝ) : Set (Freq d) := {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + L}

/-- A continuous function supported in the closed cube vanishes off the open cube. -/
lemma lt_of_ne_zero {χ : Freq d → ℝ} (hχ : Continuous χ) {a : Freq d} {L : ℝ}
    (hsupp : tsupport χ ⊆ cubeSet a L) {t : Freq d} (ht : χ t ≠ 0) (i : Fin d) :
    a i < t i ∧ t i < a i + L := by
  have hU : IsOpen (Function.support χ) := hχ.isOpen_support
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU t ht
  have hmem : ∀ y ∈ Metric.ball t ε, a i ≤ y i ∧ y i ≤ a i + L := fun y hy =>
    hsupp (subset_tsupport _ (hball hy)) i
  set v : Freq d := EuclideanSpace.single i (ε / 2)
  have hv : ‖v‖ = ε / 2 := by simp [v, abs_of_pos hε]
  have h1 : t - v ∈ Metric.ball t ε := by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hv]; linarith
  have h2 : t + v ∈ Metric.ball t ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hv]; linarith
  have e1 : (t - v) i = t i - ε / 2 := by simp [v]
  have e2 : (t + v) i = t i + ε / 2 := by simp [v]
  have := hmem _ h1; have := hmem _ h2
  constructor <;> linarith

/-- **Change of variables from the unit box.** If `Ψ` vanishes where `χ` does, then
`∫_{(0,1]^d} Ψ(a + L s) ds = L^{-d} ∫ Ψ`. -/
lemma integral_box_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {χ : Freq d → ℝ} (hχ : Continuous χ) {a : Freq d} {L : ℝ} (hL : 0 < L)
    (hsupp : tsupport χ ⊆ cubeSet a L) (Ψ : Freq d → E) (hΨ : ∀ y, χ y = 0 → Ψ y = 0) :
    ∫ (s : Fin d → ℝ) in {s : Fin d → ℝ | ∀ i, s i ∈ Ioc ((0 : Fin d → ℝ) i) ((0 : Fin d → ℝ) i + 1)},
      Ψ (a + L • WithLp.toLp 2 s) = (L ^ d)⁻¹ • ∫ y, Ψ y := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
    have h1 : ∫ (s : Fin d → ℝ), Ψ (a + L • WithLp.toLp 2 s) = ∫ t : Freq d, Ψ (a + L • t) :=
      hmp.integral_comp' (g := fun t : Freq d => Ψ (a + L • t))
    rw [h1, Measure.integral_comp_smul (μ := (volume : Measure (Freq d))) (f := fun y : Freq d => Ψ (a + y)), finrank_euclideanSpace_fin,
      integral_add_left_eq_self (fun y => Ψ y) a]
    congr 1
    rw [abs_of_pos (by positivity)]
  · intro s hs
    apply hΨ
    by_contra hne
    apply hs
    intro i
    obtain ⟨h1, h2⟩ := lt_of_ne_zero hχ hsupp hne i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1 h2
    simp only [Pi.zero_apply, zero_add, mem_Ioc]
    constructor
    · by_contra h; push Not at h; nlinarith
    · by_contra h; push Not at h; nlinarith

/-- The function `x ↦ χ(a + L x)²` on the torus `ℝ^d/ℤ^d` (via the representatives in `(0,1]^d`). -/
noncomputable def torusFun (χ : Freq d → ℝ) (a : Freq d) (L : ℝ) (x : UnitAddTorus (Fin d)) : ℂ :=
  ((χ (a + L • WithLp.toLp 2 (fun i => ((AddCircle.equivIoc 1 0 (x i)) : ℝ))) ^ 2 : ℝ) : ℂ)

lemma torusFun_coe (χ : Freq d → ℝ) (a : Freq d) (L : ℝ) {s : Fin d → ℝ} (hs : ∀ i, s i ∈ Ioc (0 : ℝ) (0 + 1)) :
    torusFun χ a L (fun i => (s i : AddCircle (1 : ℝ))) = ((χ (a + L • WithLp.toLp 2 s) ^ 2 : ℝ) : ℂ) := by
  unfold torusFun
  have : (fun i => ((AddCircle.equivIoc 1 0 ((s i : AddCircle (1 : ℝ)))) : ℝ)) = s := by
    funext i; rw [AddCircle.equivIoc_coe_eq (hs i)]
  rw [this]

lemma measurable_torusFun {χ : Freq d → ℝ} (hχ : Continuous χ) (a : Freq d) (L : ℝ) :
    Measurable (torusFun χ a L) := by
  have hc : Continuous fun v : Fin d → ℝ => ((χ (a + L • WithLp.toLp 2 v) ^ 2 : ℝ) : ℂ) := by
    have : Continuous fun v : Fin d → ℝ => (WithLp.toLp 2 v : Freq d) := PiLp.continuous_toLp 2 _
    fun_prop
  have hm : Measurable fun x : UnitAddTorus (Fin d) =>
      ((measurableEquivPiIoc (fun _ : Fin d => (0 : ℝ))) x).val :=
    measurable_subtypeVal.comp (measurableEquivPiIoc _).measurable
  exact hc.measurable.comp hm

lemma mFourier_coe (n : Fin d → ℤ) (s : Fin d → ℝ) :
    mFourier n (fun i => (s i : AddCircle (1 : ℝ))) =
      Complex.exp ((2 * π * ∑ i, (n i : ℝ) * s i : ℝ) * Complex.I) := by
  simp only [mFourier, ContinuousMap.coe_mk, AddCircle.fourier_coe_apply]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **Parseval on the torus** for an `L²` function given pointwise. -/
theorem hasSum_sq_mFourierCoeff_of_memLp {g : UnitAddTorus (Fin d) → ℂ}
    (hg : MemLp g 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    HasSum (fun n => ‖mFourierCoeff g n‖ ^ 2) (∫ t, ‖g t‖ ^ 2) := by
  have hP := @hasSum_sq_mFourierCoeff (Fin d) _ (hg.toLp g)
  have hae : ((hg.toLp g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) : UnitAddTorus (Fin d) → ℂ)
      =ᵐ[volume] g := hg.coeFn_toLp
  have hcoef : ∀ n, mFourierCoeff (d := Fin d) (⇑(hg.toLp g)) n = mFourierCoeff g n := fun n =>
    integral_congr_ae (by filter_upwards [hae] with x hx; rw [hx])
  have hnorm : ∫ t, ‖(hg.toLp g : UnitAddTorus (Fin d) → ℂ) t‖ ^ 2 = ∫ t, ‖g t‖ ^ 2 :=
    integral_congr_ae (by filter_upwards [hae] with x hx; rw [hx])
  rw [hnorm] at hP
  exact hP.congr_fun fun n => by rw [hcoef]

variable {χ : Freq d → ℝ} {a : Freq d} {L : ℝ}

lemma inner_latticePt (L : ℝ) (m : Fin d → ℤ) (y : Freq d) :
    ⟪latticePt d (2 * π / L) m, y⟫ = ∑ i, 2 * π / L * (m i : ℝ) * y i := by
  simp only [PiLp.inner_apply, latticePt_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The Fourier coefficients of `χ(a + L·)²`**: `|ĝ(n)| = L^{-d} |∫χ² e^{-i⟪(2π/L)n, t⟫}|`. -/
lemma norm_mFourierCoeff_torusFun (hχ : Continuous χ) (hL : 0 < L) (hsupp : tsupport χ ⊆ cubeSet a L)
    (n : Fin d → ℤ) :
    ‖mFourierCoeff (torusFun χ a L) n‖ = (L ^ d)⁻¹ *
      ‖∫ t, ((χ t ^ 2 : ℝ) : ℂ) * Complex.exp (-(⟪latticePt d (2 * π / L) n, t⟫ : ℂ) * Complex.I)‖ := by
  set ph : Freq d → ℂ := fun y =>
    Complex.exp ((-(2 * π * ∑ i, (n i : ℝ) * (L⁻¹ * (y i - a i))) : ℝ) * Complex.I) with hph
  have hΨ : ∀ y, χ y = 0 → ph y * ((χ y ^ 2 : ℝ) : ℂ) = 0 := fun y hy => by simp [hy]
  rw [mFourierCoeff_eq_integral _ _ 0]
  have hbox := integral_box_eq hχ hL hsupp (fun y => ph y * ((χ y ^ 2 : ℝ) : ℂ)) hΨ
  have hcongr : ∫ (s : Fin d → ℝ) in {s : Fin d → ℝ | ∀ i, s i ∈ Ioc ((0 : Fin d → ℝ) i) ((0 : Fin d → ℝ) i + 1)},
      mFourier (-n) (fun i => (s i : AddCircle (1 : ℝ))) • torusFun χ a L (fun i => (s i : AddCircle (1 : ℝ))) =
      ∫ (s : Fin d → ℝ) in {s : Fin d → ℝ | ∀ i, s i ∈ Ioc ((0 : Fin d → ℝ) i) ((0 : Fin d → ℝ) i + 1)},
      ph (a + L • WithLp.toLp 2 s) * ((χ (a + L • WithLp.toLp 2 s) ^ 2 : ℝ) : ℂ) := by
    refine setIntegral_congr_fun (MeasurableSet.univ_pi' fun i => measurableSet_Ioc) fun s hs => ?_
    simp only [mem_ofPred_eq] at hs
    rw [torusFun_coe χ a L hs, mFourier_coe, smul_eq_mul]
    congr 1
    simp only [hph, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    congr 1
    have : ∀ i, L⁻¹ * (a i + L * s i - a i) = s i := fun i => by field_simp; ring
    simp only [this, Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, mul_neg]
  rw [hcongr, hbox, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  congr 1
  -- factor the phase
  set c : ℂ := Complex.exp ((2 * π * ∑ i, (n i : ℝ) * (L⁻¹ * a i) : ℝ) * Complex.I)
  have hc : ‖c‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hpt : ∀ y, ph y * ((χ y ^ 2 : ℝ) : ℂ) =
      c * (((χ y ^ 2 : ℝ) : ℂ) * Complex.exp (-(⟪latticePt d (2 * π / L) n, y⟫ : ℂ) * Complex.I)) := by
    intro y
    have hr : (-(2 * π * ∑ i, (n i : ℝ) * (L⁻¹ * (y i - a i)))) =
        (2 * π * ∑ i, (n i : ℝ) * (L⁻¹ * a i)) + -(∑ i, 2 * π / L * (n i : ℝ) * y i) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    simp only [hph, c, inner_latticePt]
    rw [mul_comm (((χ y ^ 2 : ℝ) : ℂ)), ← mul_assoc, ← Complex.exp_add, hr]
    congr 2
    push_cast
    ring
  simp_rw [hpt]
  rw [integral_const_mul, norm_mul, hc, one_mul]

/-- **Parseval for `κ_χ`**: `∑_{m∈Λ}|ρ_χ(m)|² = L^d∫χ⁴/(∫χ²)²`. -/
theorem hasSum_rhoChiSq (hχ : Continuous χ) (hcs : HasCompactSupport χ) (hL : 0 < L)
    (hsupp : tsupport χ ⊆ cubeSet a L) : HasSum (rhoChiSq χ L) (kappaChi χ L) := by
  obtain ⟨C, hC⟩ := hχ.bounded_above_of_compact_support hcs
  have hmeas := measurable_torusFun hχ a L
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    (inferInstance : IsProbabilityMeasure (AddCircle.haarAddCircle (T := 1)))
  have : IsFiniteMeasure (volume : Measure (UnitAddTorus (Fin d))) := by
    unfold UnitAddTorus; infer_instance
  have hmem : MemLp (torusFun χ a L) 2 (volume : Measure (UnitAddTorus (Fin d))) := by
    refine MemLp.of_bound hmeas.aestronglyMeasurable (C ^ 2) (Filter.Eventually.of_forall fun x => ?_)
    simp only [torusFun, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (sq_nonneg _)]
    have := hC (a + L • WithLp.toLp 2 (fun i => ((AddCircle.equivIoc 1 0 (x i)) : ℝ)))
    rw [Real.norm_eq_abs] at this
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have hP := hasSum_sq_mFourierCoeff_of_memLp hmem
  -- the total
  have htot : ∫ t, ‖torusFun χ a L t‖ ^ 2 = (L ^ d)⁻¹ * ∫ y, χ y ^ 4 := by
    rw [integral_preimage _ 0]
    have hbox := integral_box_eq hχ hL hsupp (fun y => χ y ^ 4) (fun y hy => by simp [hy])
    rw [smul_eq_mul] at hbox
    rw [← hbox]
    refine setIntegral_congr_fun (MeasurableSet.univ_pi' fun i => measurableSet_Ioc) fun s hs => ?_
    simp only [mem_ofPred_eq] at hs
    rw [torusFun_coe χ a L hs, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  rw [htot] at hP
  have hL' : (L ^ d) ≠ 0 := by positivity
  have key := hP.mul_left (L ^ (2 * d) / (∫ t, χ t ^ 2) ^ 2)
  convert key using 1
  · funext n
    rw [norm_mFourierCoeff_torusFun hχ hL hsupp n, rhoChiSq]
    generalize ‖∫ t, ((χ t ^ 2 : ℝ) : ℂ) * Complex.exp (-(⟪latticePt d (2 * π / L) n, t⟫ : ℂ) * Complex.I)‖ = Z
    rw [mul_pow, inv_pow, pow_mul]
    field_simp
    ring
  · rw [kappaChi, pow_mul]
    field_simp
    ring

theorem rhoChiSq_summable (hχ : Continuous χ) (hcs : HasCompactSupport χ) (hL : 0 < L)
    (hsupp : tsupport χ ⊆ cubeSet a L) : Summable (rhoChiSq χ L) :=
  (hasSum_rhoChiSq hχ hcs hL hsupp).summable

theorem tsum_rhoChiSq (hχ : Continuous χ) (hcs : HasCompactSupport χ) (hL : 0 < L)
    (hsupp : tsupport χ ⊆ cubeSet a L) : ∑' m, rhoChiSq χ L m = kappaChi χ L :=
  (hasSum_rhoChiSq hχ hcs hL hsupp).tsum_eq

end Microergodic
