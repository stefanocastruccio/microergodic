import Mathlib
import Microergodic.Families.MaternBasis

/-!
# Non-vacuity, part 2: the Matérn density satisfies Assumptions `ass:A`–`ass:B` (`AssAB`)
(paper: Corollary `cor:materall`: "`μ_j = C_νφ binom(-β, j)(α² - α_b²)^j` and `f_θ = ∑_j μ_j b_j` …
with remainder of relative order `2(J+1)`")

`f(ω) = C₀(α² + |ω|²)^{-β}` (`C₀ = σ²·const > 0`), the basis `b_j = (α_b² + |ω|²)^{-β-j}` and
`μ_j = C₀ binom(-β, j)(α² - α_b²)^j`. Then `f - ∑_j μ_j b_j = C₀ R_{J+1}(β; α² - α_b², α_b² + |ω|²)`
(`mDensity_sub`), whose symbol bounds hold for `|ω| ≥ R₀` by `mwR_symbol` and for `1 ≤ |ω| ≤ R₀` by compactness
(`mw_extend`). Main result: `mDensity_assAB`.
-/

open MeasureTheory GaussianLean Metric Finset Real
open scoped Topology

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d : ℕ}

/-- The Matérn spectral density `C₀(α² + |ω|²)^{-β}` (`α2 = α²`). -/
noncomputable def mDensity (C0 α2 β : ℝ) : Freq d → ℝ := fun ω => C0 * (α2 + ‖ω‖ ^ 2) ^ (-β)

/-- `μ_j = C₀ binom(-β, j)(α² - α_b²)^j`. -/
noncomputable def mMu (C0 α2 A β : ℝ) (J : ℕ) : Fin (J + 1) → ℝ :=
  fun j => C0 * mwc j β * (α2 - A) ^ (j : ℕ)

lemma mDensity_contDiff {α2 : ℝ} (hα : 0 < α2) (C0 β : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (mDensity (d := d) C0 α2 β) :=
  contDiff_const.mul ((contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne fun ω => by positivity)

/-- `f - ∑_j μ_j b_j = C₀ R_{J+1}(β; α² - α_b², α_b² + |ω|²)`. -/
theorem mDensity_sub (C0 α2 A β : ℝ) (J : ℕ) (ω : Freq d) :
    mDensity C0 α2 β ω - ∑ j, mMu C0 α2 A β J j * mBasis A J β j ω =
      C0 * mwR (J + 1) β (α2 - A) (A + ‖ω‖ ^ 2) := by
  rw [mwR, mul_sub, mul_sum, mDensity, show α2 - A + (A + ‖ω‖ ^ 2) = α2 + ‖ω‖ ^ 2 by ring]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun m => C0 * (mwc m β * (α2 - A) ^ m * (A + ‖ω‖ ^ 2) ^ (-β - m))) (J + 1)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mMu, mBasis]
  rw [show -(β + ((j : ℕ) : ℝ)) = -β - ((j : ℕ) : ℝ) by ring]
  ring

/-- **Extension of symbol bounds from `|ω| ≥ R₀` to `|ω| ≥ 1`** by compactness. -/
theorem mw_extend {F : Freq d → ℝ} (hF : ContDiff ℝ 2 F) {R₀ C M : ℝ} (hR : 1 ≤ R₀) (hM : 0 ≤ M)
    (h : ∀ k ≤ 2, ∀ ω : Freq d, R₀ ≤ ‖ω‖ → ‖iteratedFDeriv ℝ k F ω‖ ≤ C * ‖ω‖ ^ (-M - k)) :
    ∃ C', ∀ k ≤ 2, ∀ ω : Freq d, 1 ≤ ‖ω‖ → ‖iteratedFDeriv ℝ k F ω‖ ≤ C' * ‖ω‖ ^ (-M - k) := by
  have hb : ∀ k ≤ 2, ∃ B, ∀ ω ∈ closedBall (0 : Freq d) R₀, ‖iteratedFDeriv ℝ k F ω‖ ≤ B := by
    intro k hk
    have hk' : ((k : ℕ) : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hk
    exact (isCompact_closedBall (0 : Freq d) R₀).exists_bound_of_continuousOn
      (hF.continuous_iteratedFDeriv hk').continuousOn
  obtain ⟨B0, h0⟩ := hb 0 (by norm_num)
  obtain ⟨B1, h1⟩ := hb 1 (by norm_num)
  obtain ⟨B2, h2⟩ := hb 2 le_rfl
  set B := |B0| + |B1| + |B2|
  have hB : ∀ k ≤ 2, ∀ ω ∈ closedBall (0 : Freq d) R₀, ‖iteratedFDeriv ℝ k F ω‖ ≤ B := by
    intro k hk ω hω
    interval_cases k
    · exact (h0 ω hω).trans ((le_abs_self _).trans (by simp only [B]; linarith [abs_nonneg B1, abs_nonneg B2]))
    · exact (h1 ω hω).trans ((le_abs_self _).trans (by simp only [B]; linarith [abs_nonneg B0, abs_nonneg B2]))
    · exact (h2 ω hω).trans ((le_abs_self _).trans (by simp only [B]; linarith [abs_nonneg B0, abs_nonneg B1]))
  refine ⟨max C (B * R₀ ^ (M + 2)), fun k hk ω hω => ?_⟩
  have hr : 0 < ‖ω‖ := by linarith
  rcases le_or_gt R₀ ‖ω‖ with hR' | hR'
  · exact (h k hk ω hR').trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg hr.le _))
  · have hk' : (k : ℝ) ≤ 2 := by exact_mod_cast hk
    have hB0 : 0 ≤ B := by positivity
    have e1 : R₀ ^ (-M - k) ≤ ‖ω‖ ^ (-M - k) := rpow_le_rpow_of_nonpos hr hR'.le (by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)
    have e2 : 1 ≤ R₀ ^ (M + 2) * R₀ ^ (-M - k) := by
      rw [← rpow_add (by linarith)]
      exact one_le_rpow hR (by linarith)
    have e3 : 1 ≤ R₀ ^ (M + 2) * ‖ω‖ ^ (-M - k) :=
      e2.trans (mul_le_mul_of_nonneg_left e1 (rpow_nonneg (by linarith) _))
    calc ‖iteratedFDeriv ℝ k F ω‖ ≤ B := hB k hk ω (mem_closedBall_zero_iff.2 hR'.le)
      _ ≤ B * (R₀ ^ (M + 2) * ‖ω‖ ^ (-M - k)) := le_mul_of_one_le_right hB0 e3
      _ = (B * R₀ ^ (M + 2)) * ‖ω‖ ^ (-M - k) := by ring
      _ ≤ max C (B * R₀ ^ (M + 2)) * ‖ω‖ ^ (-M - k) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (rpow_nonneg hr.le _)

lemma mwR_shift_contDiff {A α2 : ℝ} (hA : 0 < A) (hα : 0 < α2) (n : ℕ) (β : ℝ) :
    ContDiff ℝ 2 (fun ω : Freq d => mwR n β (α2 - A) (A + ‖ω‖ ^ 2)) := by
  unfold mwR
  refine ContDiff.sub ((contDiff_const.add (contDiff_const.add (contDiff_norm_sq ℝ))).rpow_const_of_ne
    fun ω => by nlinarith [sq_nonneg ‖ω‖]) ?_
  refine ContDiff.sum fun m _ => contDiff_const.mul ?_
  exact (contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne fun ω => by positivity

/-- **Assumptions `ass:A`–`ass:B` for the Matérn density with the Matérn basis.** -/
theorem mDensity_assAB {C0 α2 A β : ℝ} (hC : 0 < C0) (hα : 0 < α2) (hA : 0 < A) (hβ : 0 < β) (J : ℕ) :
    AssAB (mDensity (d := d) C0 α2 β) (mBasis A J β) (mMu C0 α2 A β J) β (mGammaR J) where
  meas := (mDensity_contDiff hα C0 β (n := 0)).continuous.measurable
  asymp := by
    refine ⟨C0 * (α2 + 1) ^ (-β), C0 * (min α2 1 / 2) ^ (-β), by positivity, fun ω => ?_⟩
    obtain ⟨h1, h2⟩ := mw_bracket hα hβ.le le_rfl (norm_nonneg ω)
    simp only [mDensity]
    constructor
    · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 hC.le
    · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 hC.le
  rem_bdd := by
    refine ⟨C0 * (min α2 1 / 2) ^ (-β) + ∑ j, |mMu C0 α2 A β J j| * (min A 1 / 2) ^ (-(β + J)),
      fun ω => ?_⟩
    have hf : |mDensity C0 α2 β ω| ≤ C0 * (min α2 1 / 2) ^ (-β) := by
      have h2 := (mw_bracket hα hβ.le le_rfl (norm_nonneg ω)).2
      have h3 : (1 + ‖ω‖) ^ (-(2 * β)) ≤ 1 :=
        rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith)
      have hk : 0 ≤ (min α2 1 / 2) ^ (-β) := by positivity
      rw [mDensity, abs_mul, abs_of_pos hC, abs_of_pos (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ hC.le
      nlinarith
    have hs : |∑ j, mMu C0 α2 A β J j * mBasis A J β j ω| ≤
        ∑ j, |mMu C0 α2 A β J j| * (min A 1 / 2) ^ (-(β + J)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (mBasis_abs_le hA J hβ.le le_rfl j ω) (abs_nonneg _)
    exact (abs_sub _ _).trans (add_le_add hf hs)
  rem_symbol := by
    set δ := α2 - A
    set G : Freq d → ℝ := fun ω => mwR (J + 1) β δ (A + ‖ω‖ ^ 2)
    have hG : ContDiff ℝ 2 G := mwR_shift_contDiff hA hα (J + 1) β
    have hFG : (fun ω => mDensity C0 α2 β ω - ∑ j, mMu C0 α2 A β J j * mBasis A J β j ω) =
        fun ω => C0 * G ω := funext fun ω => mDensity_sub C0 α2 A β J ω
    have hF : ContDiff ℝ 2 (fun ω => C0 * G ω) := contDiff_const.mul hG
    set R₀ : ℝ := 1 + 2 * |δ|
    have hR : 1 ≤ R₀ := by simp only [R₀]; linarith [abs_nonneg δ]
    have hRδ : -(R₀ ^ 2 / 2) ≤ δ := by
      have : R₀ ≤ R₀ ^ 2 := by nlinarith
      have := neg_abs_le δ
      simp only [R₀] at *; nlinarith
    have hsym := mwR_symbol (V := Freq d) (J + 1) (s := β) (S := β) (A := δ) (B := A) (R₀ := R₀)
      hβ.le le_rfl hA.le (by simp only [δ]; linarith) hR hRδ (F := G) (fun y _ => rfl)
    have hbd : ∀ k ≤ 2, ∀ ω : Freq d, R₀ ≤ ‖ω‖ →
        ‖iteratedFDeriv ℝ k (fun ω => C0 * G ω) ω‖ ≤
          (C0 * (3 * mwK (J + 1) β δ)) * ‖ω‖ ^ (-(2 * β + mGammaR J) - k) := by
      intro k hk ω hω
      have hk' : ((k : ℕ) : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hk
      have e : iteratedFDeriv ℝ k (fun ω => C0 * G ω) ω = C0 • iteratedFDeriv ℝ k G ω :=
        iteratedFDeriv_const_smul_apply' (𝕜 := ℝ) (a := C0) (f := G) (x := ω) (i := k)
          ((hG.of_le hk').contDiffAt)
      rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos hC, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hC.le
      have := hsym k hk ω hω
      rw [show 2 * β + 2 * ((J + 1 : ℕ) : ℝ) = 2 * β + mGammaR J by rw [mGammaR]; push_cast; ring] at this
      exact this
    obtain ⟨C', hC'⟩ := mw_extend hF hR (by rw [mGammaR]; positivity) hbd
    exact ⟨C', fun k hk ω hω => by rw [hFG]; exact hC' k hk ω hω⟩
  mu0_pos := by simp [mMu, mwc_zero, hC]

end Microergodic
