import Mathlib

/-!
# Localized Fourier analysis XI: Lemma `lem:noconc` (No concentration)
(paper: Lemma `lem:noconc` and its proof)

The paper's weights are `w(k)² = ∑_i ā_i(k)²/D_{N,ii}` on the frequency set `𝒦_N`, with `ā_i(k)² ≍ |k|^{-2γ_i}`
bounded and `D_{N,ii} → ∞`. The proof has three analytic steps, which we prove in abstract form:
* `noconc_finite`: for each fixed finite set `F` of frequencies, `∑_{k ∈ F} w_N(k)² → 0` (because
  `D_{N,ii} → ∞`);
* `noconc_eta`: if `∑_{k ∈ 𝒦_N} w_N(k)² ≤ B` and `η ≥ 0` is bounded with `η(k) → 0` at infinity (outside finite
  sets), then `∑_{k ∈ 𝒦_N} η(k) w_N(k)² → 0` (the `ε`/finite-set argument of the paper);
* `noconc_max`: `max_k w_N(k) → 0`, from `w_N(k)² ≤ ∑_i A_i/D_{N,ii}`.
The bound `∑_k w(k)² = O(1)` and the boundary-layer masses are lattice-point counts of the type proved in
`GaussianLean/Lattice/RadialRates.lean` (`D_{N,ii} ≍ ∑_k |k|^{-2γ_i}`); the boundary-layer part is the special case
`η = indicator` of a set that is eventually avoided, handled by `noconc_eta` once the layer mass is shown to vanish.
-/

open Filter Topology Finset

noncomputable section

namespace GaussianLean

variable {ι : Type*}

/-- **`∑_{k ∈ F} w_N(k)² → 0` for every fixed finite `F`.** With `w_N(k)² = ∑_{i < n} a_i(k)²/D_N(i)` and `D_N(i) → ∞` (no bound on `a` is needed for
a fixed finite set). -/
theorem noconc_finite {n : ℕ} (a : Fin n → ι → ℝ)
    (D : ℕ → Fin n → ℝ) (hD : ∀ i, Tendsto (fun N => D N i) atTop atTop) (F : Finset ι) :
    Tendsto (fun N => ∑ k ∈ F, ∑ i, a i k ^ 2 / D N i) atTop (𝓝 0) := by
  have h1 : ∀ i, Tendsto (fun N => (D N i)⁻¹) atTop (𝓝 0) := fun i => (hD i).inv_tendsto_atTop
  have hA : ∀ i k, Tendsto (fun N => a i k ^ 2 / D N i) atTop (𝓝 0) := by
    intro i k
    have := (h1 i).const_mul (a i k ^ 2)
    simpa [div_eq_mul_inv] using this
  have : Tendsto (fun N => ∑ k ∈ F, ∑ i, a i k ^ 2 / D N i) atTop (𝓝 (∑ k ∈ F, ∑ i : Fin n, (0 : ℝ))) :=
    tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun i _ => hA i k
  simpa using this

/-- **The `η`-weighted mass tends to `0`.** -/
theorem noconc_eta (K : ℕ → Finset ι) (W : ℕ → ι → ℝ) (hW : ∀ N k, 0 ≤ W N k) {B : ℝ}
    (hB : ∀ N, ∑ k ∈ K N, W N k ≤ B) (η : ι → ℝ) (hη0 : ∀ k, 0 ≤ η k) {Mη : ℝ}
    (hηb : ∀ k, η k ≤ Mη) (hηlim : ∀ ε > 0, ∃ F : Finset ι, ∀ k ∉ F, η k ≤ ε)
    (hloc : ∀ F : Finset ι, Tendsto (fun N => ∑ k ∈ F, W N k) atTop (𝓝 0)) :
    Tendsto (fun N => ∑ k ∈ K N, η k * W N k) atTop (𝓝 0) := by
  classical
  have hB0 : 0 ≤ B := le_trans (sum_nonneg fun k _ => hW 0 k) (hB 0)
  set M := max Mη 0
  have hM0 : 0 ≤ M := le_max_right _ _
  rw [Metric.tendsto_atTop]
  intro δ hδ
  set ε := δ / (2 * (B + 1))
  have hε : 0 < ε := by positivity
  obtain ⟨F, hF⟩ := hηlim ε hε
  have hl := hloc F
  rw [Metric.tendsto_atTop] at hl
  obtain ⟨N0, hN0⟩ := hl (δ / (2 * (M + 1))) (by positivity)
  refine ⟨N0, fun N hN => ?_⟩
  have hfin := hN0 N hN
  rw [Real.dist_eq, sub_zero] at hfin ⊢
  have hFn : 0 ≤ ∑ k ∈ F, W N k := sum_nonneg fun k _ => hW N k
  rw [abs_of_nonneg hFn] at hfin
  have hS0 : 0 ≤ ∑ k ∈ K N, η k * W N k := sum_nonneg fun k _ => mul_nonneg (hη0 k) (hW N k)
  rw [abs_of_nonneg hS0]
  have hpt : ∀ k, η k * W N k ≤ M * (if k ∈ F then W N k else 0) + ε * W N k := by
    intro k
    by_cases hk : k ∈ F
    · simp only [hk, ↓reduceIte]
      have : η k * W N k ≤ M * W N k :=
        mul_le_mul_of_nonneg_right ((hηb k).trans (le_max_left _ _)) (hW N k)
      nlinarith [mul_nonneg hε.le (hW N k)]
    · simp only [hk, ↓reduceIte, mul_zero, zero_add]
      exact mul_le_mul_of_nonneg_right (hF k hk) (hW N k)
  have hsplit : ∑ k ∈ K N, (if k ∈ F then W N k else 0) ≤ ∑ k ∈ F, W N k := by
    rw [← sum_filter]
    apply sum_le_sum_of_subset_of_nonneg
    · intro k hk; exact (mem_filter.1 hk).2
    · intro k _ _; exact hW N k
  calc ∑ k ∈ K N, η k * W N k
      ≤ ∑ k ∈ K N, (M * (if k ∈ F then W N k else 0) + ε * W N k) := sum_le_sum fun k _ => hpt k
    _ = M * ∑ k ∈ K N, (if k ∈ F then W N k else 0) + ε * ∑ k ∈ K N, W N k := by
        rw [sum_add_distrib, mul_sum, mul_sum]
    _ ≤ M * ∑ k ∈ F, W N k + ε * B := by
        gcongr
        exact hB N
    _ ≤ M * (δ / (2 * (M + 1))) + ε * B := by gcongr
    _ < δ := by
        have h1 : M * (δ / (2 * (M + 1))) < δ / 2 := by
          rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        have h2 : ε * B ≤ δ / 2 := by
          simp only [ε]
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        linarith

/-- **`max_k w_N(k) → 0`**, from `w_N(k)² ≤ ∑_i A/D_N(i)` with `D_N(i) → ∞`. -/
theorem noconc_max {n : ℕ} (W : ℕ → ι → ℝ) {A : ℝ}
    (D : ℕ → Fin n → ℝ) (hD : ∀ i, Tendsto (fun N => D N i) atTop atTop)
    (hW : ∀ N k, W N k ≤ ∑ i, A / D N i) :
    ∀ δ > 0, ∀ᶠ N in atTop, ∀ k, W N k ≤ δ := by
  intro δ hδ
  have h : Tendsto (fun N => ∑ i, A / D N i) atTop (𝓝 0) := by
    have : Tendsto (fun N => ∑ i, A / D N i) atTop (𝓝 (∑ _i : Fin n, (0 : ℝ))) :=
      tendsto_finsetSum _ fun i _ => by
        simpa [div_eq_mul_inv] using ((hD i).inv_tendsto_atTop).const_mul A
    simpa using this
  filter_upwards [h.eventually (ge_mem_nhds hδ)] with N hN k
  exact (hW N k).trans hN

end GaussianLean
