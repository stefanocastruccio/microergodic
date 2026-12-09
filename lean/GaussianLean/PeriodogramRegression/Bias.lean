import Mathlib

/-!
# Step 1 of the proof of `thm:clt` in abstract form: the normalized bias vanishes

The bias of the least-squares estimator is `E μ̂ - μ = H⁻¹ ∑_k a(k) ϱ_k`, where `ϱ_k` is the remainder of (C3).
After normalization, coordinate `i` is `b_{N,i} = D_{N,ii}^{-1/2} ∑_{k ∈ 𝒦_N} a_i(k) ϱ_k` with
`D_{N,ii} = ∑_{k ∈ 𝒦_N} a_i(k)²`.

`bias_ratio_tendsto_zero`: if `|ϱ_N(k)| ≤ η(k)` with `∑_k η(k)² < ∞` over the whole index set (on the lattice:
`η(k) = C|k|^{-γ_{J+1}}`, square summable because `2γ_{J+1} > d`), `|a_N(k)| ≤ A` and `D_N → ∞`, then
`b_N → 0`. Proof: split off a finite set `F` (whose contribution is `O(D_N^{-1/2})`) and bound the rest by
Cauchy–Schwarz, `|∑_{k ∉ F} a ϱ| ≤ D_N^{1/2} (∑_{k ∉ F} η²)^{1/2}`.

This replaces the paper's three-case comparison of lattice sums (proof of `thm:clt`, Step 1) by a uniform argument
that needs only square summability of the remainder bound and the divergence of `D_N`.
-/

open Filter Topology Finset

namespace GaussianLean

variable {ι : Type*}

theorem bias_ratio_tendsto_zero (K : ℕ → Finset ι) (a ρ : ℕ → ι → ℝ) (η : ι → ℝ)
    (hρ : ∀ N, ∀ k ∈ K N, |ρ N k| ≤ η k) (hη : Summable fun k => η k ^ 2) {A : ℝ}
    (ha : ∀ N, ∀ k ∈ K N, |a N k| ≤ A)
    (hD : Tendsto (fun N => ∑ k ∈ K N, a N k ^ 2) atTop atTop) :
    Tendsto (fun N => (∑ k ∈ K N, a N k * ρ N k) / Real.sqrt (∑ k ∈ K N, a N k ^ 2)) atTop (𝓝 0) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- choose the finite set `F`
  obtain ⟨F, hF⟩ := (summable_iff_vanishing.mp hη) (Metric.ball 0 ((ε / 2) ^ 2))
    (Metric.ball_mem_nhds _ (by positivity))
  set CF : ℝ := ∑ k ∈ F, |A| * |η k|
  have hCF : 0 ≤ CF := sum_nonneg fun _ _ => by positivity
  -- `CF / √D_N < ε/2` eventually
  have hsq : Tendsto (fun N => Real.sqrt (∑ k ∈ K N, a N k ^ 2)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hD
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp ((tendsto_atTop.mp hsq) (2 * (CF + 1) / ε))
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp ((tendsto_atTop.mp hD) 1)
  refine ⟨max N0 N1, fun N hN => ?_⟩
  set D := ∑ k ∈ K N, a N k ^ 2
  have hD1 : 1 ≤ D := hN1 N (le_of_max_le_right hN)
  have hDpos : 0 < Real.sqrt D := Real.sqrt_pos.mpr (by linarith)
  have hsqD : 2 * (CF + 1) / ε ≤ Real.sqrt D := hN0 N (le_of_max_le_left hN)
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hDpos, div_lt_iff₀ hDpos]
  -- split the sum
  have hsplit : ∑ k ∈ K N, a N k * ρ N k =
      ∑ k ∈ K N ∩ F, a N k * ρ N k + ∑ k ∈ K N \ F, a N k * ρ N k :=
    (sum_inter_add_sum_sdiff _ _ _).symm
  -- finite part
  have hfin : |∑ k ∈ K N ∩ F, a N k * ρ N k| ≤ CF := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k ∈ K N ∩ F, |a N k * ρ N k| ≤ ∑ k ∈ K N ∩ F, |A| * |η k| := by
          refine sum_le_sum fun k hk => ?_
          have hkK := (mem_inter.mp hk).1
          rw [abs_mul]
          refine mul_le_mul ((ha N k hkK).trans (le_abs_self _)) ((hρ N k hkK).trans (le_abs_self _))
            (abs_nonneg _) (abs_nonneg _)
      _ ≤ CF := sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ => by positivity
  -- tail part, Cauchy–Schwarz
  have htail : |∑ k ∈ K N \ F, a N k * ρ N k| ≤ Real.sqrt D * (ε / 2) := by
    have hcs := sum_mul_sq_le_sq_mul_sq (K N \ F) (a N) (ρ N)
    have hA2 : ∑ k ∈ K N \ F, a N k ^ 2 ≤ D :=
      sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => sq_nonneg _
    have hρ2 : ∑ k ∈ K N \ F, ρ N k ^ 2 ≤ (ε / 2) ^ 2 := by
      have h1 : ∑ k ∈ K N \ F, ρ N k ^ 2 ≤ ∑ k ∈ K N \ F, η k ^ 2 := by
        refine sum_le_sum fun k hk => ?_
        have := hρ N k (mem_sdiff.mp hk).1
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) this 2
      have h2 := hF (K N \ F) disjoint_sdiff_self_left
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at h2
      linarith [le_abs_self (∑ k ∈ K N \ F, η k ^ 2)]
    have : (∑ k ∈ K N \ F, a N k * ρ N k) ^ 2 ≤ (Real.sqrt D * (ε / 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      exact hcs.trans (mul_le_mul hA2 hρ2 (sum_nonneg fun _ _ => sq_nonneg _) (by linarith))
    exact abs_le_of_sq_le_sq' this (by positivity) |>.2 |> fun h => abs_le.mpr
      ⟨by nlinarith [abs_le_of_sq_le_sq' this (by positivity)], h⟩
  have hCFlt : CF < Real.sqrt D * (ε / 2) := by
    have : 2 * (CF + 1) ≤ Real.sqrt D * ε := by
      rwa [div_le_iff₀ hε] at hsqD
    nlinarith
  rw [hsplit]
  calc |∑ k ∈ K N ∩ F, a N k * ρ N k + ∑ k ∈ K N \ F, a N k * ρ N k|
      ≤ |∑ k ∈ K N ∩ F, a N k * ρ N k| + |∑ k ∈ K N \ F, a N k * ρ N k| := abs_add_le _ _
    _ < Real.sqrt D * (ε / 2) + Real.sqrt D * (ε / 2) := by linarith
    _ = ε * Real.sqrt D := by ring

end GaussianLean
