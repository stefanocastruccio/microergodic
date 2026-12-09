import Mathlib
import GaussianLean.Lattice.PSeries

/-!
# Symbol bounds under a linear change of variables

* `norm_iteratedFDeriv_comp_equiv`: `‖D^k(F∘L)(x)‖ ≤ ‖D^kF(Lx)‖‖L‖^k` for a continuous linear equivalence `L`
  (no smoothness of `F` needed);
* `symbol_extend_punct`: a symbol bound `‖D^kF(ω)‖ ≤ C|ω|^{-M-k}` on `{|ω| ≥ R₀}` extends to `{|ω| ≥ 1}` when `F` is
  `C²` off the origin (compactness of the annulus);
* `symbol_comp_equiv`: symbol bounds on `{|x| ≥ 1}` (`k ≤ 2`) are preserved by `F ↦ F ∘ L`.
-/

open Real Metric

namespace GaussianLean

variable {d : ℕ}

lemma norm_iteratedFDeriv_comp_equiv (L : Freq d ≃L[ℝ] Freq d) (F : Freq d → ℝ) (x : Freq d) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (F ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ k F (L x)‖ * ‖(L : Freq d →L[ℝ] Freq d)‖ ^ k := by
  have h := L.iteratedFDerivWithin_comp_right F (s := Set.univ) uniqueDiffOn_univ (x := x) (Set.mem_univ _) k
  simp only [Set.preimage_univ, iteratedFDerivWithin_univ] at h
  rw [h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp [Finset.prod_const]

/-- **Extension of symbol bounds from `|ω| ≥ R₀` to `|ω| ≥ 1`** for `F ∈ C²(ℝ^d ∖ {0})`. -/
theorem symbol_extend_punct {F : Freq d → ℝ} (hF : ContDiffOn ℝ 2 F {x | x ≠ 0}) {R₀ C M : ℝ} (hR : 1 ≤ R₀)
    (hM : 0 ≤ M) (h : ∀ k ≤ 2, ∀ ω : Freq d, R₀ ≤ ‖ω‖ → ‖iteratedFDeriv ℝ k F ω‖ ≤ C * ‖ω‖ ^ (-M - k)) :
    ∃ C', ∀ k ≤ 2, ∀ ω : Freq d, 1 ≤ ‖ω‖ → ‖iteratedFDeriv ℝ k F ω‖ ≤ C' * ‖ω‖ ^ (-M - k) := by
  set Ks : Set (Freq d) := closedBall 0 R₀ ∩ {ω | 1 ≤ ‖ω‖}
  have hK : IsCompact Ks := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hKs : Ks ⊆ {x | x ≠ 0} := fun x hx h0 => by
    have := hx.2; simp only [Set.mem_ofPred_eq, h0, norm_zero] at this; linarith
  have hopen : IsOpen {x : Freq d | x ≠ 0} := isOpen_ne
  have hb : ∀ k ≤ 2, ∃ B, ∀ ω ∈ Ks, ‖iteratedFDeriv ℝ k F ω‖ ≤ B := by
    intro k hk
    have hk' : ((k : ℕ) : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hk
    have hc : ContinuousOn (iteratedFDeriv ℝ k F) {x | x ≠ 0} :=
      (hF.continuousOn_iteratedFDerivWithin hk' hopen.uniqueDiffOn).congr
        (iteratedFDerivWithin_of_isOpen k hopen).symm
    exact hK.exists_bound_of_continuousOn (hc.mono hKs)
  obtain ⟨B0, h0⟩ := hb 0 (by norm_num)
  obtain ⟨B1, h1⟩ := hb 1 (by norm_num)
  obtain ⟨B2, h2⟩ := hb 2 le_rfl
  set B := |B0| + |B1| + |B2|
  have hB : ∀ k ≤ 2, ∀ ω ∈ Ks, ‖iteratedFDeriv ℝ k F ω‖ ≤ B := by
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
    calc ‖iteratedFDeriv ℝ k F ω‖ ≤ B := hB k hk ω ⟨mem_closedBall_zero_iff.2 hR'.le, hω⟩
      _ ≤ B * (R₀ ^ (M + 2) * ‖ω‖ ^ (-M - k)) := le_mul_of_one_le_right hB0 e3
      _ = (B * R₀ ^ (M + 2)) * ‖ω‖ ^ (-M - k) := by ring
      _ ≤ max C (B * R₀ ^ (M + 2)) * ‖ω‖ ^ (-M - k) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (rpow_nonneg hr.le _)

/-- **Symbol bounds are invariant under a linear change of variables.** -/
theorem symbol_comp_equiv {F : Freq d → ℝ} (hF : ContDiffOn ℝ 2 F {x | x ≠ 0}) {C M : ℝ} (hM : 0 ≤ M)
    (h : ∀ k ≤ 2, ∀ x : Freq d, 1 ≤ ‖x‖ → ‖iteratedFDeriv ℝ k F x‖ ≤ C * ‖x‖ ^ (-M - k))
    (L : Freq d ≃L[ℝ] Freq d) :
    ∃ C', ∀ k ≤ 2, ∀ ω : Freq d, 1 ≤ ‖ω‖ → ‖iteratedFDeriv ℝ k (F ∘ L) ω‖ ≤ C' * ‖ω‖ ^ (-M - k) := by
  set nL := ‖(L : Freq d →L[ℝ] Freq d)‖
  set m : ℝ := (‖(L.symm : Freq d →L[ℝ] Freq d)‖ + 1)⁻¹
  have hm0 : 0 < m := by positivity
  have hm1 : m ≤ 1 := inv_le_one_of_one_le₀ (by linarith [norm_nonneg (L.symm : Freq d →L[ℝ] Freq d)])
  have hlow : ∀ ω, m * ‖ω‖ ≤ ‖L ω‖ := by
    intro ω
    have h1 : ‖ω‖ ≤ ‖(L.symm : Freq d →L[ℝ] Freq d)‖ * ‖L ω‖ := by
      conv_lhs => rw [← L.symm_apply_apply ω]
      exact (L.symm : Freq d →L[ℝ] Freq d).le_opNorm _
    simp only [m]
    rw [inv_mul_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg (L ω)]
  have hFL : ContDiffOn ℝ 2 (F ∘ L) {x | x ≠ 0} :=
    hF.comp L.contDiff.contDiffOn fun x hx => by simpa using hx
  refine symbol_extend_punct hFL (R₀ := m⁻¹) (C := |C| * m ^ (-M - 2) * (nL + 1) ^ 2)
    (one_le_inv₀ hm0 |>.2 hm1) hM fun k hk ω hω => ?_
  have hω0 : 0 < ‖ω‖ := lt_of_lt_of_le (by positivity) hω
  have hLω : 1 ≤ ‖L ω‖ := by
    have := hlow ω
    have : 1 ≤ m * ‖ω‖ := by rw [← inv_mul_le_iff₀ hm0, mul_one]; exact hω
    linarith
  have hk' : (k : ℝ) ≤ 2 := by exact_mod_cast hk
  have hb := h k hk (L ω) hLω
  have hb' : ‖iteratedFDeriv ℝ k F (L ω)‖ ≤ |C| * ‖L ω‖ ^ (-M - k) :=
    hb.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (rpow_nonneg (by linarith) _))
  have e1 : ‖L ω‖ ^ (-M - k) ≤ m ^ (-M - k) * ‖ω‖ ^ (-M - k) := by
    rw [← mul_rpow hm0.le hω0.le]
    exact rpow_le_rpow_of_nonpos (by positivity) (hlow ω) (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)
  have e2 : m ^ (-M - k) ≤ m ^ (-M - 2) := rpow_le_rpow_of_exponent_ge hm0 hm1 (by linarith)
  have e3 : nL ^ k ≤ (nL + 1) ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (by linarith) k).trans
      (pow_le_pow_right₀ (by linarith [norm_nonneg (L : Freq d →L[ℝ] Freq d)]) hk)
  have hp1 : 0 ≤ ‖ω‖ ^ (-M - k) := rpow_nonneg hω0.le _
  have hp2 : 0 ≤ m ^ (-M - k) := rpow_nonneg hm0.le _
  calc ‖iteratedFDeriv ℝ k (F ∘ L) ω‖ ≤ ‖iteratedFDeriv ℝ k F (L ω)‖ * nL ^ k :=
        norm_iteratedFDeriv_comp_equiv L F ω k
    _ ≤ (|C| * (m ^ (-M - 2) * ‖ω‖ ^ (-M - k))) * (nL + 1) ^ 2 := by
        refine mul_le_mul (hb'.trans (mul_le_mul_of_nonneg_left (e1.trans
          (mul_le_mul_of_nonneg_right e2 hp1)) (abs_nonneg _))) e3 (by positivity) (by positivity)
    _ = |C| * m ^ (-M - 2) * (nL + 1) ^ 2 * ‖ω‖ ^ (-M - k) := by ring

end GaussianLean
