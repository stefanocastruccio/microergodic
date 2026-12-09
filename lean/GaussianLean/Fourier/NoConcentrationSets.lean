import Mathlib
import GaussianLean.Lattice.Counting
import GaussianLean.Fourier.NoConcentration
import GaussianLean.PeriodogramRegression.Factors

/-!
# Lemma `lem:noconc` (No concentration), all four claims, on the paper's frequency sets `𝒦_N`
(paper: Lemma `lem:noconc` and its proof)

The paper: `w(k)² = ∑_i ā_i(k)²/D_{N,ii}` with `ā_i(k) ≍ |k|^{-γ_i}` for `|k| ≥ K₀` and `D_{N,ii} ≍ ∑_k |k|^{-2γ_i}`
(Lemma `lem:G`), `0 ≤ 2γ_i ≤ d`. Then
1. `∑_{k ∈ 𝒦_N} w(k)² = O(1)`;
2. `∑_{k ∈ 𝒦_N} η(k) w(k)² → 0` for bounded `η ≥ 0` with `η(k) → 0` as `|k| → ∞`;
3. the `w²`-mass of the boundary layer `𝒮_r = {k ∈ 𝒦_N : dist(k, Λ \ 𝒦_N) ≤ r}` tends to `0` for each `r`;
4. `max_{k ∈ 𝒦_N} w(k) → 0`.

Formalization (`lem_noconc`): `𝒦_N = freqSet d L K₀ N` (integer coordinates `m`, `k = (2π/L)m`), `𝒮_r` is
`bdryLayer (2π/L) 𝒦_N r`, `W N k` stands for `w(k)²`. Hypotheses: only the upper half `|ā_i(k)| ≤ C_i|k|^{-γ_i}`
(`|k| ≥ K₀`) of `ā_i ≍ |k|^{-γ_i}` and the lower half `D_{N,ii} ≥ c·rate_i(N)` of `D_{N,ii} ≍ ∑_k|k|^{-2γ_i}` are
used, where `rate_i(N) = N^{d-2γ_i}` (`2γ_i < d`) or `log N` (`2γ_i = d`) is the order of `∑_{k∈𝒦_N}|k|^{-2γ_i}`
(Lemma `lem:G`; `D_{N,ii} ≥ 0` as a sum of squares). "`η(k) → 0` as `|k| → ∞`" on the lattice is
`Tendsto η cofinite (𝓝 0)` (which implies boundedness). Claim 4 is stated for `w(k)²`.
The lattice counts are `powerEnvelope_inputs` (`Lattice.Counting`); the `ε`-argument is `noconc_eta`.
-/

open Filter Topology Finset GaussianLean
open scoped Real

noncomputable section

namespace GaussianLean

variable {d : ℕ}

/-- **Lemma `lem:noconc` (No concentration).** `W N k = ∑_i ā_i(k)²/D_{N,ii}` is the paper's `w(k)²`. -/
theorem lem_noconc {n : ℕ} (hd : 0 < d) {L K₀ : ℝ} (hL : 0 < L) (hK : 0 < K₀)
    {γ : Fin n → ℝ} (hγ : ∀ i, 0 ≤ γ i) (hγd : ∀ i, 2 * γ i ≤ d)
    (abar : Fin n → (Fin d → ℤ) → ℝ) (Cg : Fin n → ℝ)
    (habar : ∀ i k, K₀ ≤ ‖freqPt L k‖ → |abar i k| ≤ Cg i * ‖freqPt L k‖ ^ (-γ i))
    (D : ℕ → Fin n → ℝ) (hD0 : ∀ N i, 0 ≤ D N i)
    (hD : ∀ i, ∃ c > 0, ∀ᶠ N in atTop, c * envRate d (γ i) ((N : ℕ) : ℝ) ≤ D N i) :
    let W : ℕ → (Fin d → ℤ) → ℝ := fun N k => ∑ i, abar i k ^ 2 / D N i
    (∃ B, ∀ᶠ N in atTop, ∑ k ∈ freqSet d L K₀ ((N : ℕ) : ℝ), W N k ≤ B) ∧
    (∀ η : (Fin d → ℤ) → ℝ, (∀ k, 0 ≤ η k) → Tendsto η cofinite (𝓝 0) →
      Tendsto (fun N => ∑ k ∈ freqSet d L K₀ ((N : ℕ) : ℝ), η k * W N k) atTop (𝓝 0)) ∧
    (∀ r : ℝ, Tendsto (fun N => ∑ k ∈ bdryLayer (2 * π / L) (freqSet d L K₀ ((N : ℕ) : ℝ)) r, W N k) atTop (𝓝 0)) ∧
    (∀ δ > 0, ∀ᶠ N in atTop, ∀ k ∈ freqSet d L K₀ ((N : ℕ) : ℝ), W N k ≤ δ) := by
  intro W
  have hR : Tendsto (fun N : ℕ => ((N : ℕ) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨hmass, hloc, hlayer⟩ := powerEnvelope_inputs (L := L) hd hL hK hγ hγd Cg hR hD
  have hW0 : ∀ N k, 0 ≤ W N k := fun N k => sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hD0 N i)
  -- pointwise comparison with the envelope
  have hsq : ∀ i k, K₀ ≤ ‖freqPt L k‖ → abar i k ^ 2 ≤ (Cg i * ‖freqPt L k‖ ^ (-γ i)) ^ 2 := by
    intro i k hk
    have h := habar i k hk
    rw [← sq_abs (abar i k)]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hmemK : ∀ N k, k ∈ freqSet d L K₀ ((N : ℕ) : ℝ) → K₀ ≤ ‖freqPt L k‖ := fun N k hk =>
    ((mem_freqSet hL).1 hk).2.1
  have hWle : ∀ N (S : Finset (Fin d → ℤ)), (∀ k ∈ S, K₀ ≤ ‖freqPt L k‖) →
      ∑ k ∈ S, W N k ≤ ∑ i, (∑ k ∈ S, (Cg i * ‖freqPt L k‖ ^ (-γ i)) ^ 2) / D N i := by
    intro N S hS
    simp only [W]
    rw [Finset.sum_comm]
    refine sum_le_sum fun i _ => ?_
    rw [Finset.sum_div]
    exact sum_le_sum fun k hk => div_le_div_of_nonneg_right (hsq i k (hS k hk)) (hD0 N i)
  have hDinf : ∀ i, Tendsto (fun N => D N i) atTop atTop := by
    intro i
    obtain ⟨c, hc, hDc⟩ := hD i
    have hrate : Tendsto (fun N : ℕ => envRate d (γ i) ((N : ℕ) : ℝ)) atTop atTop := by
      unfold envRate; split_ifs with h
      · exact (tendsto_rpow_atTop (by linarith)).comp hR
      · exact Real.tendsto_log_atTop.comp hR
    exact tendsto_atTop_mono' _ hDc (hrate.const_mul_atTop hc)
  -- 1. total mass
  have h1 : ∃ B, ∀ᶠ N in atTop, ∑ k ∈ freqSet d L K₀ ((N : ℕ) : ℝ), W N k ≤ B := by
    obtain ⟨B, hB⟩ := hmass
    refine ⟨∑ _i : Fin n, B, ?_⟩
    filter_upwards [hB, eventually_all.2 fun i => (hDinf i).eventually_gt_atTop 0] with N hN hN0
    refine (hWle N _ (hmemK N)).trans (sum_le_sum fun i _ => ?_)
    rw [div_le_iff₀ (hN0 i)]
    exact hN i
  refine ⟨h1, ?_, ?_, ?_⟩
  · -- 2. η-weighted mass
    intro η hη0 hηlim
    obtain ⟨B, hB⟩ := h1
    refine noconc_eta_eventually (fun N : ℕ => freqSet d L K₀ ((N : ℕ) : ℝ)) W hW0 hB η hη0 hηlim fun F => ?_
    have := noconc_finite abar D hDinf F
    simpa [W] using this
  · -- 3. boundary layers
    intro r
    have hT : Tendsto (fun N => ∑ i, (∑ k ∈ bdryLayer (2 * π / L) (freqSet d L K₀ ((N : ℕ) : ℝ)) r,
        (Cg i * ‖freqPt L k‖ ^ (-γ i)) ^ 2) / D N i) atTop (𝓝 0) := by
      have := tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun i _ => hlayer r i
      simpa using this
    refine squeeze_zero (fun N => sum_nonneg fun k _ => hW0 N k) (fun N => hWle N _ fun k hk =>
      hmemK N k ((mem_bdryLayer.1 hk).1)) hT
  · -- 4. the maximum
    intro δ hδ
    set A := ∑ i, (Cg i * K₀ ^ (-γ i)) ^ 2
    have hmax := noconc_max (A := A) (fun N k => if K₀ ≤ ‖freqPt L k‖ then W N k else 0) D hDinf
      (fun N k => by
        split_ifs with hk
        · simp only [W]
          refine sum_le_sum fun i _ => div_le_div_of_nonneg_right ?_ (hD0 N i)
          refine (hsq i k hk).trans ?_
          have hk0 : 0 < ‖freqPt L k‖ := hK.trans_le hk
          have hr : ‖freqPt L k‖ ^ (-γ i) ≤ K₀ ^ (-γ i) :=
            Real.rpow_le_rpow_of_nonpos hK hk (by linarith [hγ i])
          have hCg : 0 ≤ Cg i := by
            have := (abs_nonneg _).trans (habar i k hk)
            exact nonneg_of_mul_nonneg_left this (Real.rpow_pos_of_pos hk0 _)
          have h0 : 0 ≤ Cg i * ‖freqPt L k‖ ^ (-γ i) := mul_nonneg hCg (Real.rpow_nonneg hk0.le _)
          refine (pow_le_pow_left₀ h0 (mul_le_mul_of_nonneg_left hr hCg) 2).trans ?_
          exact single_le_sum (f := fun i => (Cg i * K₀ ^ (-γ i)) ^ 2) (fun i _ => sq_nonneg _)
            (mem_univ i)
        · exact sum_nonneg fun i _ => div_nonneg (sum_nonneg fun i _ => sq_nonneg _) (hD0 N i)) δ hδ
    filter_upwards [hmax] with N hN k hk
    simpa [hmemK N k hk] using hN k

end GaussianLean
