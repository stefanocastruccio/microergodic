import Mathlib
import GaussianLean.PowerTerms.CutoffPower

/-!
# Power terms II: existence of the homogeneous leading term
(paper: Lemma `lem:power`, value bound.)

With `D = d + s > 0` and `F = powFT ζ s`, the dyadic rescalings `a_K(ξ) = 2^{KD} F(2^K ξ)` converge, because their
increments are `2^{KD} R₂(2^K ξ)` with `R₂ = scaleDefect ζ s 2` rapidly decreasing. The limit `L` is homogeneous of
degree `-D` under every dilation (again by rapid decay of `R_λ`) and radial, hence `L(ξ) = A |ξ|^{-D}`, and
`F - L = -∑_K 2^{KD} R₂(2^K ·)` decays faster than any power on `|ξ| ≥ 1`.

Main result: `powFT_asymptotic`.
-/

open Real MeasureTheory Complex Filter Topology Metric
open scoped ContDiff RealInnerProductSpace

set_option linter.unusedSectionVars false

noncomputable section

namespace GaussianLean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Bound of a rapidly decreasing function by a pure power off the origin. -/
lemma RapidDecay.le_rpow {F : Type*} [NormedAddCommGroup F] {R : V → F} (hR : RapidDecay R) {M : ℝ}
    (hM : 0 ≤ M) : ∃ C, 0 ≤ C ∧ ∀ η : V, η ≠ 0 → ‖R η‖ ≤ C * ‖η‖ ^ (-M) := by
  obtain ⟨C, hC0, hC⟩ := hR.nonneg_const M
  refine ⟨C, hC0, fun η hη => (hC η).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ hC0
  exact rpow_le_rpow_of_nonpos (norm_pos_iff.2 hη) (by linarith [norm_nonneg η]) (by linarith)

/-- **Dyadic bound.** `‖2^{KD} R(2^K ξ)‖ ≤ C |ξ|^{-M} (2^{D-M})^K`. -/
lemma dyadic_term_bound {F : Type*} [NormedAddCommGroup F] {R : V → F} (hR : RapidDecay R) {D M : ℝ}
    (hM : 0 ≤ M) : ∃ C, 0 ≤ C ∧ ∀ ξ : V, ξ ≠ 0 → ∀ K : ℕ,
      ((2 : ℝ) ^ K) ^ D * ‖R ((2 : ℝ) ^ K • ξ)‖ ≤ C * ‖ξ‖ ^ (-M) * ((2 : ℝ) ^ (D - M)) ^ K := by
  obtain ⟨C, hC0, hC⟩ := hR.le_rpow hM
  refine ⟨C, hC0, fun ξ hξ K => ?_⟩
  have h2K : (0 : ℝ) < 2 ^ K := by positivity
  have hne : (2 : ℝ) ^ K • ξ ≠ 0 := smul_ne_zero h2K.ne' hξ
  calc ((2 : ℝ) ^ K) ^ D * ‖R ((2 : ℝ) ^ K • ξ)‖
      ≤ ((2 : ℝ) ^ K) ^ D * (C * ‖(2 : ℝ) ^ K • ξ‖ ^ (-M)) :=
        mul_le_mul_of_nonneg_left (hC _ hne) (by positivity)
    _ = C * ‖ξ‖ ^ (-M) * ((2 : ℝ) ^ (D - M)) ^ K := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos h2K, mul_rpow h2K.le (norm_nonneg _)]
      rw [← rpow_natCast, ← rpow_natCast, ← rpow_mul (by norm_num : (0:ℝ) ≤ 2),
        ← rpow_mul (by norm_num : (0:ℝ) ≤ 2), ← rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
      have : (2 : ℝ) ^ ((K : ℝ) * D) * (2 : ℝ) ^ ((K : ℝ) * -M) = (2 : ℝ) ^ ((D - M) * K) := by
        rw [← rpow_add (by norm_num)]; ring_nf
      rw [← this]; ring

variable {ζ : V → ℝ} {s : ℝ}

/-- `D = d + s`. -/
abbrev Dexp (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (s : ℝ) : ℝ := dimR V + s

/-- The dyadic rescalings `a_K(ξ) = 2^{KD} F(2^K ξ)`. -/
def dyadSeq (ζ : V → ℝ) (s : ℝ) (K : ℕ) (ξ : V) : ℂ :=
  ((((2 : ℝ) ^ K) ^ Dexp V s : ℝ) : ℂ) * powFT ζ s ((2 : ℝ) ^ K • ξ)

/-- The dyadic increments `2^{KD} R₂(2^K ξ)`. -/
def dyadIncr (ζ : V → ℝ) (s : ℝ) (K : ℕ) (ξ : V) : ℂ :=
  ((((2 : ℝ) ^ K) ^ Dexp V s : ℝ) : ℂ) * scaleDefect ζ s 2 ((2 : ℝ) ^ K • ξ)

lemma dyadSeq_succ (K : ℕ) (ξ : V) :
    dyadSeq ζ s (K + 1) ξ = dyadSeq ζ s K ξ + dyadIncr ζ s K ξ := by
  simp only [dyadSeq, dyadIncr, scaleDefect, smul_smul]
  have h1 : (((2 : ℝ) ^ (K + 1)) ^ Dexp V s) = ((2 : ℝ) ^ K) ^ Dexp V s * 2 ^ (dimR V + s) := by
    rw [pow_succ, mul_rpow (by positivity) (by norm_num)]
  rw [h1, show (2 : ℝ) * 2 ^ K = 2 ^ (K + 1) by ring, pow_succ]
  push_cast
  ring_nf

lemma dyadSeq_eq_sum (K : ℕ) (ξ : V) :
    dyadSeq ζ s K ξ = powFT ζ s ξ + ∑ k ∈ Finset.range K, dyadIncr ζ s k ξ := by
  induction K with
  | zero => simp [dyadSeq]
  | succ K ih => rw [dyadSeq_succ, ih, Finset.sum_range_succ, add_assoc]

/-- Increments bound. -/
lemma dyadIncr_bound [Nontrivial V] (hζ : IsCutoff ζ) (hs : -dimR V < s) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C, 0 ≤ C ∧ ∀ ξ : V, ξ ≠ 0 → ∀ K : ℕ,
      ‖dyadIncr ζ s K ξ‖ ≤ C * ‖ξ‖ ^ (-M) * ((2 : ℝ) ^ (Dexp V s - M)) ^ K := by
  obtain ⟨C, hC0, hC⟩ := dyadic_term_bound (D := Dexp V s) (scaleDefect_rapidDecay hζ hs two_pos) hM
  refine ⟨C, hC0, fun ξ hξ K => ?_⟩
  rw [dyadIncr, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact hC ξ hξ K

lemma geom_ratio_lt_one {D M : ℝ} (h : D < M) : (2 : ℝ) ^ (D - M) < 1 :=
  rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)

lemma dyadIncr_summable [Nontrivial V] (hζ : IsCutoff ζ) (hs : -dimR V < s) {ξ : V} (hξ : ξ ≠ 0) :
    Summable (fun K => dyadIncr ζ s K ξ) := by
  have hD : 0 < Dexp V s := by simp only [Dexp]; linarith
  obtain ⟨C, -, hC⟩ := dyadIncr_bound hζ hs (M := Dexp V s + 1) (by linarith)
  refine Summable.of_norm_bounded (g := fun K => C * ‖ξ‖ ^ (-(Dexp V s + 1)) * _ ^ K) ?_
    (fun K => hC ξ hξ K)
  exact (summable_geometric_of_lt_one (by positivity) (geom_ratio_lt_one (by linarith))).mul_left _

/-- The error term `E = -∑_K 2^{KD} R₂(2^K ·)`. -/
def powErr (ζ : V → ℝ) (s : ℝ) (ξ : V) : ℂ := -∑' K, dyadIncr ζ s K ξ

/-- The leading term `L = F - E = lim_K a_K`. -/
def powLead (ζ : V → ℝ) (s : ℝ) (ξ : V) : ℂ := powFT ζ s ξ - powErr ζ s ξ

lemma tendsto_dyadSeq [Nontrivial V] (hζ : IsCutoff ζ) (hs : -dimR V < s) {ξ : V} (hξ : ξ ≠ 0) :
    Tendsto (fun K => dyadSeq ζ s K ξ) atTop (𝓝 (powLead ζ s ξ)) := by
  have h := (dyadIncr_summable hζ hs hξ).hasSum.tendsto_sum_nat
  simp only [powLead, powErr, sub_neg_eq_add]
  simp_rw [dyadSeq_eq_sum]
  exact h.const_add _

/-- **Error bound.** `‖E(ξ)‖ ≤ C |ξ|^{-M}` for `ξ ≠ 0`, whenever `M > D`. -/
lemma powErr_bound [Nontrivial V] (hζ : IsCutoff ζ) (hs : -dimR V < s) {M : ℝ} (hM : Dexp V s < M) :
    ∃ C, ∀ ξ : V, ξ ≠ 0 → ‖powErr ζ s ξ‖ ≤ C * ‖ξ‖ ^ (-M) := by
  have hD : 0 < Dexp V s := by simp only [Dexp]; linarith
  obtain ⟨C, hC0, hC⟩ := dyadIncr_bound hζ hs (M := M) (by linarith)
  set q := (2 : ℝ) ^ (Dexp V s - M)
  have hq1 : q < 1 := geom_ratio_lt_one hM
  have hq0 : 0 ≤ q := by positivity
  refine ⟨C * (1 - q)⁻¹, fun ξ hξ => ?_⟩
  have hsg : Summable (fun K : ℕ => C * ‖ξ‖ ^ (-M) * q ^ K) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left _
  rw [powErr, norm_neg]
  calc ‖∑' K, dyadIncr ζ s K ξ‖ ≤ ∑' K : ℕ, C * ‖ξ‖ ^ (-M) * q ^ K :=
        tsum_of_norm_bounded hsg.hasSum (fun K => hC ξ hξ K)
    _ = C * (1 - q)⁻¹ * ‖ξ‖ ^ (-M) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]; ring

/-- `2^{KD} R_λ(2^K ξ) → 0`. -/
lemma tendsto_dyad_scaleDefect [Nontrivial V] (hζ : IsCutoff ζ) (hs : -dimR V < s) {lam : ℝ}
    (hl : 0 < lam) {ξ : V} (hξ : ξ ≠ 0) :
    Tendsto (fun K : ℕ => ((((2 : ℝ) ^ K) ^ Dexp V s : ℝ) : ℂ) * scaleDefect ζ s lam ((2 : ℝ) ^ K • ξ))
      atTop (𝓝 0) := by
  have hD : 0 < Dexp V s := by simp only [Dexp]; linarith
  obtain ⟨C, -, hC⟩ := dyadic_term_bound (D := Dexp V s) (M := Dexp V s + 1)
    (scaleDefect_rapidDecay hζ hs hl) (by linarith)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hg : Tendsto (fun K : ℕ => C * ‖ξ‖ ^ (-(Dexp V s + 1)) * ((2 : ℝ) ^ (Dexp V s - (Dexp V s + 1))) ^ K)
      atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (geom_ratio_lt_one (D := Dexp V s) (M := Dexp V s + 1) (by linarith))).const_mul
      (C * ‖ξ‖ ^ (-(Dexp V s + 1)))
    simpa using this
  refine squeeze_zero (fun K => norm_nonneg _) (fun K => ?_) hg
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact hC ξ hξ K

/-- **Homogeneity of the leading term.** `λ^D L(λ ξ) = L(ξ)`. -/
theorem powLead_homog [Nontrivial V] (hζ : IsCutoff ζ) (hs : -dimR V < s) {lam : ℝ} (hl : 0 < lam)
    {ξ : V} (hξ : ξ ≠ 0) :
    ((lam ^ Dexp V s : ℝ) : ℂ) * powLead ζ s (lam • ξ) = powLead ζ s ξ := by
  have h1 := (tendsto_dyadSeq hζ hs (smul_ne_zero hl.ne' hξ)).const_mul ((lam ^ Dexp V s : ℝ) : ℂ)
  have h2 : Tendsto (fun K => ((lam ^ Dexp V s : ℝ) : ℂ) * dyadSeq ζ s K (lam • ξ)) atTop
      (𝓝 (powLead ζ s ξ)) := by
    have := (tendsto_dyadSeq hζ hs hξ).add (tendsto_dyad_scaleDefect hζ hs hl hξ)
    rw [add_zero] at this
    refine this.congr (fun K => ?_)
    simp only [dyadSeq, scaleDefect, smul_smul, mul_comm lam]
    ring
  exact tendsto_nhds_unique h1 h2

theorem powLead_radial [Nontrivial V] (hζ : IsCutoff ζ) (hs : -dimR V < s) {ξ ξ' : V} (hξ : ξ ≠ 0)
    (h : ‖ξ‖ = ‖ξ'‖) : powLead ζ s ξ = powLead ζ s ξ' := by
  have hξ' : ξ' ≠ 0 := by rw [← norm_ne_zero_iff, ← h]; exact norm_ne_zero_iff.2 hξ
  refine tendsto_nhds_unique (tendsto_dyadSeq hζ hs hξ) ((tendsto_dyadSeq hζ hs hξ').congr fun K => ?_)
  simp only [dyadSeq]
  rw [powFT_radial hζ s (by simp [norm_smul, h] : ‖(2 : ℝ) ^ K • ξ'‖ = ‖(2 : ℝ) ^ K • ξ‖)]

/-- A fixed unit vector. -/
def fixedUnitVec (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Nontrivial V] : V :=
  ‖(exists_ne (0 : V)).choose‖⁻¹ • (exists_ne (0 : V)).choose

lemma norm_fixedUnitVec [Nontrivial V] : ‖fixedUnitVec V‖ = 1 := by
  have h := (exists_ne (0 : V)).choose_spec
  rw [fixedUnitVec, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

lemma fixedUnitVec_ne_zero [Nontrivial V] : fixedUnitVec V ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_fixedUnitVec]; exact one_ne_zero

/-- The constant `A = L(u)`. -/
def powConst (ζ : V → ℝ) (s : ℝ) [Nontrivial V] : ℂ := powLead ζ s (fixedUnitVec V)

theorem powLead_eq [Nontrivial V] (hζ : IsCutoff ζ) (hs : -dimR V < s) {ξ : V} (hξ : ξ ≠ 0) :
    powLead ζ s ξ = powConst ζ s * ((‖ξ‖ ^ (-Dexp V s) : ℝ) : ℂ) := by
  have hn : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  rw [powLead_radial hζ hs hξ (by rw [norm_smul, norm_fixedUnitVec, Real.norm_eq_abs, abs_of_pos hn, mul_one] :
    ‖ξ‖ = ‖‖ξ‖ • fixedUnitVec V‖)]
  have h := powLead_homog hζ hs hn (fixedUnitVec_ne_zero (V := V)) (s := s) (ζ := ζ)
  rw [powConst, ← h, rpow_neg hn.le]
  push_cast
  rw [mul_comm, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast (rpow_pos_of_pos hn _).ne'), one_mul]

/-- **Leading asymptotics (value).** `F(ξ) = A |ξ|^{-(d+s)} + E(ξ)` for `ξ ≠ 0`, with `|E(ξ)| ≤ C_M |ξ|^{-M}`
on `|ξ| ≥ 1` for every `M`. -/
theorem powFT_asymptotic [Nontrivial V] (hζ : IsCutoff ζ) (hs : -dimR V < s) (M : ℝ) :
    ∃ C, ∀ ξ : V, 1 ≤ ‖ξ‖ →
      ‖powFT ζ s ξ - powConst ζ s * ((‖ξ‖ ^ (-Dexp V s) : ℝ) : ℂ)‖ ≤ C * ‖ξ‖ ^ (-M) := by
  obtain ⟨C, hC⟩ := powErr_bound hζ hs (M := max M (Dexp V s + 1)) (by
    linarith [le_max_right M (Dexp V s + 1)])
  refine ⟨max C 0, fun ξ hξ => ?_⟩
  have hξ0 : ξ ≠ 0 := by rw [← norm_pos_iff]; linarith
  rw [← powLead_eq hζ hs hξ0, powLead, sub_sub_cancel]
  refine (hC ξ hξ0).trans ?_
  calc C * ‖ξ‖ ^ (-max M (Dexp V s + 1)) ≤ max C 0 * ‖ξ‖ ^ (-max M (Dexp V s + 1)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max C 0 * ‖ξ‖ ^ (-M) := by
        apply mul_le_mul_of_nonneg_left _ (le_max_right _ _)
        exact rpow_le_rpow_of_exponent_le hξ (by linarith [le_max_left M (Dexp V s + 1)])

/-- The dyadic rescalings converge to `A |ξ|^{-D}`. -/
theorem tendsto_dyadSeq_const [Nontrivial V] (hζ : IsCutoff ζ) (hs : -dimR V < s) {ξ : V}
    (hξ : ξ ≠ 0) : Tendsto (fun K => dyadSeq ζ s K ξ) atTop
      (𝓝 (powConst ζ s * ((‖ξ‖ ^ (-Dexp V s) : ℝ) : ℂ))) := by
  rw [← powLead_eq hζ hs hξ]; exact tendsto_dyadSeq hζ hs hξ

/-- **Global bound.** `|F(ξ)| ≤ C |ξ|^{-D}` for all `ξ ≠ 0`. -/
theorem powFT_global_bound [Nontrivial V] (hζ : IsCutoff ζ) (hs : -dimR V < s) :
    ∃ C, ∀ ξ : V, ξ ≠ 0 → ‖powFT ζ s ξ‖ ≤ C * ‖ξ‖ ^ (-Dexp V s) := by
  have hD : 0 < Dexp V s := by simp only [Dexp]; linarith
  obtain ⟨C, hC⟩ := powFT_asymptotic hζ hs (Dexp V s)
  set B := ∫ x, ‖powMul ζ s x‖
  refine ⟨max (C + ‖powConst ζ s‖) B, fun ξ hξ => ?_⟩
  have hn := norm_pos_iff.2 hξ
  have hp : 0 < ‖ξ‖ ^ (-Dexp V s) := rpow_pos_of_pos hn _
  by_cases h1 : 1 ≤ ‖ξ‖
  · have := hC ξ h1
    have h2 : ‖powFT ζ s ξ‖ ≤ C * ‖ξ‖ ^ (-Dexp V s) + ‖powConst ζ s‖ * ‖ξ‖ ^ (-Dexp V s) := by
      have := norm_le_insert' (powFT ζ s ξ) (powConst ζ s * ((‖ξ‖ ^ (-Dexp V s) : ℝ) : ℂ))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp] at this
      linarith [hC ξ h1]
    refine h2.trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hp.le
  · rw [not_le] at h1
    have hB : ‖powFT ζ s ξ‖ ≤ B := norm_paperFT_le _ ξ
    have h3 : 1 ≤ ‖ξ‖ ^ (-Dexp V s) := by
      rw [rpow_neg hn.le]; exact one_le_inv₀ (rpow_pos_of_pos hn _) |>.2
        (rpow_le_one hn.le h1.le hD.le)
    have hB0 : 0 ≤ B := integral_nonneg fun x => norm_nonneg _
    calc ‖powFT ζ s ξ‖ ≤ B := hB
      _ ≤ max (C + ‖powConst ζ s‖) B * 1 := by rw [mul_one]; exact le_max_right _ _
      _ ≤ max (C + ‖powConst ζ s‖) B * ‖ξ‖ ^ (-Dexp V s) :=
          mul_le_mul_of_nonneg_left h3 (le_trans hB0 (le_max_right _ _))

end GaussianLean
