import Mathlib
import Microergodic.Grid.Theorem5bModel
import Microergodic.Theorem3.GramLimit
import GaussianLean.Lattice.Counting

/-!
# Lemma `lem:gridpilot`: the frequency set of the gridded ratio pilot
(paper: Section `app:gridbeta`, Lemma `lem:gridpilot` and its proof: "The variance is `O(M^{-d})`
as before", which uses `#𝓡''_M ≍ M^d`)

* `Mη_tendsto`: `M = ⌊h^{-(1-η)}⌋ → ∞` for `η < 1`;
* `ratioSet_card`: `#𝓡''_M ≥ cM^d` eventually;
* `add_self_mem_ratioSet`: `k ∈ 𝓡''_M ⇒ 2k ∈ 𝒦_N` once `M ≤ cπ/h` (true for `h` small, since `M ≤ h^{-(1-η)}`),
  so both coefficients of the pilot are in the band of the estimator.
-/

open MeasureTheory Filter GaussianLean Finset
open scoped Real Topology

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d J : ℕ}

namespace GridModelPaper

variable {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : GridModelPaper D f μ e β γ γR)
include M

/-- `h^{-(1-η)} → ∞` for `η < 1`. -/
lemma hpow_tendsto {η : ℝ} (hη : η < 1) : Tendsto (fun N => D.h N ^ (-(1 - η))) atTop atTop := by
  have h1 : Tendsto (fun N => (D.h N)⁻¹ ^ (1 - η)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp M.inv_h_tendsto
  refine h1.congr fun N => ?_
  rw [Real.inv_rpow (M.design.h_pos N).le, ← Real.rpow_neg (M.design.h_pos N).le]

/-- **`M = ⌊h^{-(1-η)}⌋ → ∞`** for `η < 1`. -/
lemma Mη_tendsto {η : ℝ} (hη : η < 1) : Tendsto (fun N => ((D.Mη η N : ℕ) : ℝ)) atTop atTop := by
  have h := M.hpow_tendsto hη
  refine tendsto_atTop_mono' atTop ?_ (h.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  filter_upwards [h.eventually_ge_atTop 1] with N hN
  exact floor_ge_half hN

/-- **`#𝓡''_M ≥ cM^d`** eventually (`η < 1`). -/
theorem ratioSet_card {η : ℝ} (hη : η < 1) :
    ∃ c > 0, ∀ᶠ N in atTop, c * ((D.Mη η N : ℕ) : ℝ) ^ d ≤ ((D.ratioSet η N).card : ℝ) := by
  classical
  have hMt := M.Mη_tendsto hη
  set R : ℕ → ℝ := fun N => max (((D.Mη η N : ℕ) : ℝ) / 2) 1
  have hRp : ∀ N, 0 < R N := fun N => lt_of_lt_of_le one_pos (le_max_right _ _)
  have hR : Tendsto R atTop atTop :=
    tendsto_atTop_mono (fun N => le_max_left _ _) (hMt.atTop_div_const (by norm_num))
  obtain ⟨c, hc, h⟩ := card_annulus_lower M.d_pos M.design.L_pos M.design.K0_pos hRp hR
    (a := 3 / 5) (b := 9 / 10) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨c / 2 ^ d, by positivity, ?_⟩
  filter_upwards [h, hMt.eventually_ge_atTop 2] with N hN hM2
  have hRe : R N = ((D.Mη η N : ℕ) : ℝ) / 2 := max_eq_left (by linarith)
  rw [hRe] at hN
  have e : c / 2 ^ d * ((D.Mη η N : ℕ) : ℝ) ^ d = c * (((D.Mη η N : ℕ) : ℝ) / 2) ^ d := by
    rw [div_pow]; ring
  rw [e]
  refine hN.trans (Nat.cast_le.2 (Finset.card_le_card fun k hk => ?_))
  obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hk
  unfold GridDesign.ratioSet
  refine Finset.mem_filter.2 ⟨h1, by linarith⟩

omit M in
lemma norm_freqPt_add_self' (L : ℝ) (k : Fin d → ℤ) : ‖freqPt L (k + k)‖ = 2 * ‖freqPt L k‖ := by
  simp only [freqPt]
  rw [← latticePt_add, ← two_smul ℝ, norm_smul, Real.norm_two]

omit M in
lemma lexPos_add_self' {k : Fin d → ℤ} (h : lexPos k) : lexPos (k + k) := by
  obtain ⟨i, hi, hj⟩ := h
  exact ⟨i, by simp only [Pi.add_apply]; omega, fun j hji => by simp [hj j hji]⟩

/-- `𝓡''_M ⊆ 𝒦_N` and `2𝓡''_M ⊆ 𝒦_N` once `M ≤ cπ/h`. -/
lemma ratioSet_sub_K {η : ℝ} {N : ℕ} (hMN : ((D.Mη η N : ℕ) : ℝ) ≤ D.R N) {k : Fin d → ℤ}
    (hk : k ∈ D.ratioSet η N) : k ∈ D.K N ∧ k + k ∈ D.K N := by
  classical
  unfold GridDesign.ratioSet at hk
  obtain ⟨hkF, h4⟩ := Finset.mem_filter.1 hk
  obtain ⟨hl, h1, h2⟩ := (mem_freqSet M.design.L_pos).1 hkF
  have hM0 : (0 : ℝ) ≤ (D.Mη η N : ℕ) := Nat.cast_nonneg _
  have hMN' : ((D.Mη η N : ℕ) : ℝ) ≤ D.c * π / D.h N := hMN
  refine ⟨(mem_freqSet M.design.L_pos).2 ⟨hl, h1, by linarith⟩,
    (mem_freqSet M.design.L_pos).2 ⟨lexPos_add_self' hl, ?_, ?_⟩⟩ <;> rw [norm_freqPt_add_self']
  · linarith [norm_nonneg (freqPt D.L k)]
  · linarith

/-- **`M ≤ cπ/h` eventually** (`0 < η`), so `ratioSet_sub_K` applies for all large `N`. -/
lemma Mη_le_R {η : ℝ} (hη : 0 < η) : ∀ᶠ N in atTop, ((D.Mη η N : ℕ) : ℝ) ≤ D.R N := by
  have hcπ : 0 < D.c * π := mul_pos M.design.c_pos Real.pi_pos
  have hh : Tendsto (fun N => D.h N ^ η) atTop (𝓝 0) := by
    have := ((Real.continuousAt_rpow_const 0 η (Or.inr hη.le)).tendsto).comp M.design.h_tendsto
    rwa [Real.zero_rpow hη.ne'] at this
  filter_upwards [hh.eventually (gt_mem_nhds hcπ)] with N hN
  have hpos := M.design.h_pos N
  have hfl : ((D.Mη η N : ℕ) : ℝ) ≤ D.h N ^ (-(1 - η)) := Nat.floor_le (Real.rpow_nonneg hpos.le _)
  refine hfl.trans ?_
  unfold GridDesign.R
  rw [le_div_iff₀ hpos]
  have e : D.h N ^ (-(1 - η)) * D.h N = D.h N ^ η := by
    conv_lhs => rhs; rw [← Real.rpow_one (D.h N)]
    rw [← Real.rpow_add hpos]; ring_nf
  rw [e]; exact hN.le

end GridModelPaper

end Microergodic
