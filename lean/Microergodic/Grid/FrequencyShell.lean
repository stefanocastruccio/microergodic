import Mathlib
import Microergodic.Grid.C1C3
import GaussianLean.Lattice.RiemannCells
import GaussianLean.Matrices.GramDeviation
import GaussianLean.Lattice.ShellRiemannSums

/-!
# The half lattice, evenness, and the full frequency shell
(paper: Section `app:grid`, "Riemann sums": "the integrand is even … so the half ball gives half the
integral over the full ball")

* `sum_lexPos_half`: for an even summand and a symmetric index set not containing `0`, the sum over the
  lexicographically positive half is half the full sum.
* `fullSet L K₀ R = {m : K₀ ≤ |(2π/L)m| ≤ R}`, with `D.K N = (fullSet …).filter lexPos` (`K_eq_filter`).
* `gridB_neg`, `GridModelPaper.a_neg`: `B^h_b(-k) = B^h_b(k)` (the window is symmetric), so `a^h(-k) = a^h(k)`.
* `aliasSum_neg`, `gDir_neg`: `Ψ_i` and `g_j` are even (the `e_i` are even).

The half lattice, `fullSet`, `aliasSum_neg` and the Riemann sums (`tendsto_err_sum`, `tendsto_main_sum`) are general and live in `GaussianLean/Lattice/HalfLattice.lean`, `GaussianLean/Lattice/AliasedPowerSums.lean`, `GaussianLean/Lattice/ShellRiemannSums.lean`.
-/

open MeasureTheory Filter GaussianLean Metric
open scoped Real Topology

namespace Microergodic

variable {d J : ℕ}

theorem GridDesign.K_eq_filter (D : GridDesign d J) (hL : 0 < D.L) (N : ℕ) [DecidablePred (lexPos (d := d))] :
    D.K N = (fullSet d D.L D.K₀ (D.c * π / D.h N)).filter lexPos := by
  ext m
  rw [Finset.mem_filter, mem_fullSet hL, GridDesign.K, mem_freqSet hL]
  tauto

lemma GridDesign.K_subset_fullSet (D : GridDesign d J) (hL : 0 < D.L) (N : ℕ) :
    D.K N ⊆ fullSet d D.L D.K₀ (D.c * π / D.h N) := by
  classical
  rw [D.K_eq_filter hL N]; exact Finset.filter_subset _ _

/-- Sums over `𝒦_N` of even summands are half the sums over the full shell. -/
theorem GridDesign.sum_K_half (D : GridDesign d J) (hL : 0 < D.L) (hK : 0 < D.K₀) (N : ℕ)
    {F : (Fin d → ℤ) → ℝ} (hF : ∀ m, F (-m) = F m) :
    ∑ m ∈ D.K N, F m = (∑ m ∈ fullSet d D.L D.K₀ (D.c * π / D.h N), F m) / 2 := by
  classical
  rw [D.K_eq_filter hL N]
  exact sum_lexPos_half (fun m hm => fullSet_neg hL hm) (zero_not_mem_fullSet hL hK) hF

/-! ### Evenness -/

/-- `B^h_b(-k) = B^h_b(k)`: the window `½(|T(ω-k)|² + |T(ω+k)|²)` is symmetric in `k`. -/
theorem gridB_neg (D : GridDesign d J) {b : Freq d → ℝ} (hb : Integrable b) (N : ℕ) (k : Freq d) :
    gridB b D.χ (D.h N) (D.t N) (-k) = gridB b D.χ (D.h N) (D.t N) k := by
  rw [gridB_eq_window D hb, gridB_eq_window D hb]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [sub_neg_eq_add, ← sub_eq_add_neg]
  ring

theorem GridModelPaper.a_neg {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ}
    {e : Fin (J + 1) → Freq d → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}
    (M : GridModelPaper D f μ e β γ γR) (N : ℕ) (m : Fin d → ℤ) (j : Fin (J + 1)) :
    D.a N (-m) j = D.a N m j := by
  simp only [GridDesign.a, GridDesign.B0, freqPt_neg, gridB_neg D (M.b_int j), gridB_neg D (M.b_int 0)]

lemma gDir_neg {e : Fin (J + 1) → Freq d → ℝ} (he : ∀ j y, e j (-y) = e j y) (β : ℝ) (γ : Fin (J + 1) → ℝ)
    (j : Fin (J + 1)) (u : Freq d) : gDir e β γ j (-u) = gDir e β γ j u := by
  simp only [gDir, norm_neg, smul_neg, he, aliasSum_neg (he _)]

/-! ## Part II: `diag_rate` and `normGram_tendsto` from the regressor expansion

# `diag_rate` and `normGram_tendsto` from the regressor expansion
(paper: Section `app:grid`, "Regressors and remainder" (display `a^h_j(k) = |k|^{-γ_j}g_j(hk) + …`)
and "Riemann sums")

`GridRegExpansion D e β γ`: `|a^h_j(k) - |k|^{-γ_j} g_j(hk)| ≤ η(k)|k|^{-γ_j}` on `𝒦_N`, eventually in `N`, with
`η(k) → 0` as `|k| → ∞` (the paper's display with `O(|k|^{-γ_j-δ_*})`, in the weaker `o(|k|^{-γ_j})` form that
suffices here).

From the model, (C1) and this expansion:
* `GridModelPaper.diag_rate_of_expansion`: `D_{N,jj} ≥ c h^{2γ_j-d}` (`γ_j < d/2`) and `D_{N,jj} ≥ c log(1/h)`
  (`γ_j = d/2`);
* `GridModelPaper.normGram_tendsto_of_expansion`: `H̃_N → G_c = gridGc e β γ c`.
Proof: Riemann sums in `u = hk` with the integrable singularity `|u|^{-γ_i-γ_j}` (`tendsto_main_sum`), the error
sums (`tendsto_err_sum`), evenness (half lattice), and for the boundary coordinate a dyadic count over a cone where
`|g_J| ≥ c > 0` (`lattice_cone_log_lower`, `GcHyp.gDir_lower`).
-/

namespace GcHyp

variable {e : Fin (J + 1) → Freq d → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {c : ℝ} (H : GcHyp e β γ c)
include H

/-- The hypotheses hold for any other `c' ∈ (0,1)`. -/
lemma with_c {c' : ℝ} (h0 : 0 < c') (h1 : c' < 1) : GcHyp e β γ c' :=
  { H with c_pos := h0, c_lt_one := h1 }

/-- **`|g_j|` is bounded below near `0` in a cone around a direction where `e_j ≠ 0`** (paper: `g_j(ty) → ẽ_j(y)`,
uniformly: `g_j(u) - ẽ_j(u/|u|) = O(|u|^{2β})`). -/
theorem gDir_lower (j : Fin (J + 1)) {y₀ : Freq d} (hy₀ : y₀ ∈ sphere (0 : Freq d) 1) (hne : e j y₀ ≠ 0) :
    ∃ r₀ > 0, r₀ ≤ c * π ∧ ∃ ρ₀ > 0, ∀ u : Freq d, u ≠ 0 → ‖u‖ ≤ r₀ → ‖‖u‖⁻¹ • u - y₀‖ ≤ ρ₀ →
      |e j y₀ / e 0 y₀| / 2 ≤ |gDir e β γ j u| := by
  set n := e j y₀
  set δ₀ := e 0 y₀
  have hδ₀ : 0 < δ₀ := H.e0_pos y₀ hy₀
  have hn : 0 < |n| := abs_pos.2 hne
  set ε₁ := min (|n| / 4) (δ₀ / 2)
  have hε₁ : 0 < ε₁ := lt_min (by positivity) (by positivity)
  -- continuity of `e_j`, `e_0` at `y₀` on the sphere
  obtain ⟨ρj, hρj, hej⟩ := Metric.continuousWithinAt_iff.1 (H.e_cont j y₀ hy₀) (ε₁ / 2) (by positivity)
  obtain ⟨ρ0, hρ0, he0⟩ := Metric.continuousWithinAt_iff.1 (H.e_cont 0 y₀ hy₀) (ε₁ / 2) (by positivity)
  -- bounds on the alias sums
  obtain ⟨Mj, hMj⟩ := (isCompact_closedBall (0 : Freq d) (c * π)).exists_bound_of_continuousOn
    (H.continuousOn_alias j _ (H.s_gt j))
  obtain ⟨M0, hM0⟩ := (isCompact_closedBall (0 : Freq d) (c * π)).exists_bound_of_continuousOn
    (H.continuousOn_alias 0 _ H.two_beta)
  have hsj : 0 < 2 * β + γ j := by linarith [H.beta_pos, H.gamma_nonneg j]
  have hs0 : 0 < 2 * β := by linarith [H.beta_pos]
  have hcont : ContinuousAt (fun x : ℝ => (x ^ (2 * β + γ j) * |Mj|, x ^ (2 * β) * |M0|)) 0 :=
    ((Real.continuousAt_rpow_const _ _ (Or.inr hsj.le)).mul continuousAt_const).prodMk
      ((Real.continuousAt_rpow_const _ _ (Or.inr hs0.le)).mul continuousAt_const)
  have hval : (((0:ℝ) ^ (2 * β + γ j) * |Mj|, (0:ℝ) ^ (2 * β) * |M0|) : ℝ × ℝ) = (0, 0) := by
    simp [Real.zero_rpow hsj.ne', Real.zero_rpow hs0.ne']
  have hT := hcont.tendsto
  rw [hval] at hT
  have hev := hT.eventually (prod_mem_nhds (gt_mem_nhds (show (0:ℝ) < ε₁ / 2 by positivity))
    (gt_mem_nhds (show (0:ℝ) < ε₁ / 2 by positivity)))
  obtain ⟨r₁, hr₁, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set r₀ := min (c * π) (r₁ / 2)
  have hr₀ : 0 < r₀ := lt_min H.r_pos (by positivity)
  have hr₀b := hball (show dist r₀ 0 < r₁ by
    rw [Real.dist_eq, sub_zero, abs_of_pos hr₀]; exact lt_of_le_of_lt (min_le_right _ _) (by linarith))
  simp only [Set.mem_prod, Set.mem_setOf_eq] at hr₀b
  refine ⟨r₀, hr₀, min_le_left _ _, min ρj ρ0 / 2, by positivity, fun u hu0 hur hdir => ?_⟩
  have hu : 0 < ‖u‖ := norm_pos_iff.2 hu0
  have hsph := normalize_mem_sphere hu0
  have hd1 : dist (‖u‖⁻¹ • u) y₀ < ρj := by
    rw [dist_eq_norm]; exact lt_of_le_of_lt hdir (by linarith [min_le_left ρj ρ0])
  have hd2 : dist (‖u‖⁻¹ • u) y₀ < ρ0 := by
    rw [dist_eq_norm]; exact lt_of_le_of_lt hdir (by linarith [min_le_right ρj ρ0])
  have h1 := hej hsph hd1
  have h2 := he0 hsph hd2
  rw [Real.dist_eq] at h1 h2
  have hub : u ∈ closedBall (0 : Freq d) (c * π) := mem_closedBall_zero_iff.2 (hur.trans (min_le_left _ _))
  have hΨj : |aliasSum (e j) (2 * β + γ j) u| ≤ |Mj| := by
    have := hMj u hub; rw [Real.norm_eq_abs] at this; exact this.trans (le_abs_self _)
  have hΨ0 : |aliasSum (e 0) (2 * β) u| ≤ |M0| := by
    have := hM0 u hub; rw [Real.norm_eq_abs] at this; exact this.trans (le_abs_self _)
  have hpj : ‖u‖ ^ (2 * β + γ j) ≤ r₀ ^ (2 * β + γ j) := Real.rpow_le_rpow hu.le hur hsj.le
  have hp0 : ‖u‖ ^ (2 * β) ≤ r₀ ^ (2 * β) := Real.rpow_le_rpow hu.le hur hs0.le
  have hA : |‖u‖ ^ (2 * β + γ j) * aliasSum (e j) (2 * β + γ j) u| < ε₁ / 2 := by
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hu.le _)]
    calc ‖u‖ ^ (2 * β + γ j) * |aliasSum (e j) (2 * β + γ j) u| ≤ r₀ ^ (2 * β + γ j) * |Mj| :=
          mul_le_mul hpj hΨj (abs_nonneg _) (Real.rpow_nonneg hr₀.le _)
      _ < ε₁ / 2 := hr₀b.1
  have hB : |‖u‖ ^ (2 * β) * aliasSum (e 0) (2 * β) u| < ε₁ / 2 := by
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hu.le _)]
    calc ‖u‖ ^ (2 * β) * |aliasSum (e 0) (2 * β) u| ≤ r₀ ^ (2 * β) * |M0| :=
          mul_le_mul hp0 hΨ0 (abs_nonneg _) (Real.rpow_nonneg hr₀.le _)
      _ < ε₁ / 2 := hr₀b.2
  set Num := e j (‖u‖⁻¹ • u) + ‖u‖ ^ (2 * β + γ j) * aliasSum (e j) (2 * β + γ j) u
  set Den := e 0 (‖u‖⁻¹ • u) + ‖u‖ ^ (2 * β) * aliasSum (e 0) (2 * β) u
  have hNum : |Num - n| < ε₁ := by
    have := abs_add_le (e j (‖u‖⁻¹ • u) - n) (‖u‖ ^ (2 * β + γ j) * aliasSum (e j) (2 * β + γ j) u)
    simp only [Num]
    rw [show e j (‖u‖⁻¹ • u) + ‖u‖ ^ (2 * β + γ j) * aliasSum (e j) (2 * β + γ j) u - n =
      e j (‖u‖⁻¹ • u) - n + ‖u‖ ^ (2 * β + γ j) * aliasSum (e j) (2 * β + γ j) u by ring]
    linarith
  have hDen : |Den - δ₀| < ε₁ := by
    have := abs_add_le (e 0 (‖u‖⁻¹ • u) - δ₀) (‖u‖ ^ (2 * β) * aliasSum (e 0) (2 * β) u)
    simp only [Den]
    rw [show e 0 (‖u‖⁻¹ • u) + ‖u‖ ^ (2 * β) * aliasSum (e 0) (2 * β) u - δ₀ =
      e 0 (‖u‖⁻¹ • u) - δ₀ + ‖u‖ ^ (2 * β) * aliasSum (e 0) (2 * β) u by ring]
    linarith
  have hε1 : ε₁ ≤ |n| / 4 := min_le_left _ _
  have hε2 : ε₁ ≤ δ₀ / 2 := min_le_right _ _
  have hDpos : δ₀ / 2 ≤ Den := by have := (abs_lt.1 hDen).1; linarith
  have hDle : Den ≤ 3 * δ₀ / 2 := by have := (abs_lt.1 hDen).2; linarith
  have hNlo : 3 * |n| / 4 ≤ |Num| := by
    have := abs_sub_abs_le_abs_sub n Num
    rw [abs_sub_comm] at this; linarith
  have hDp : 0 < Den := by linarith
  have hg : gDir e β γ j u = Num / Den := rfl
  rw [hg, abs_div, abs_div, abs_of_pos hDp, abs_of_pos hδ₀, le_div_iff₀ hDp]
  calc |n| / δ₀ / 2 * Den ≤ |n| / δ₀ / 2 * (3 * δ₀ / 2) := mul_le_mul_of_nonneg_left hDle (by positivity)
    _ = 3 * |n| / 4 := by field_simp; ring
    _ ≤ |Num| := hNlo

end GcHyp

/-- **"Regressors and remainder"** (display before "Riemann sums"), in `o`-form: uniformly in `h`,
`a^h_j(k) = |k|^{-γ_j} g_j(hk) + o(|k|^{-γ_j})` on `𝒦_N`. -/
def GridRegExpansion (D : GridDesign d J) (e : Fin (J + 1) → Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) : Prop :=
  ∃ η : (Fin d → ℤ) → ℝ, Tendsto η cofinite (𝓝 0) ∧ ∀ᶠ N in atTop, ∀ k ∈ D.K N, ∀ j,
    |D.a N k j - ‖freqPt D.L k‖ ^ (-γ j) * gDir e β γ j (D.h N • freqPt D.L k)| ≤
      |η k| * ‖freqPt D.L k‖ ^ (-γ j)

/-- The main term `|k|^{-γ_j} g_j(hk)` of the regressors. -/
noncomputable def GridDesign.mainReg (D : GridDesign d J) (e : Fin (J + 1) → Freq d → ℝ) (β : ℝ)
    (γ : Fin (J + 1) → ℝ) (N : ℕ) (k : Fin d → ℤ) (j : Fin (J + 1)) : ℝ :=
  ‖freqPt D.L k‖ ^ (-γ j) * gDir e β γ j (D.h N • freqPt D.L k)

/-- The integrals `∫_{|u| ≤ cπ} |u|^{-γ_i-γ_j} g_i g_j` of `G_c`. -/
noncomputable def gcInt (e : Fin (J + 1) → Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (c : ℝ)
    (i j : Fin (J + 1)) : ℝ :=
  ∫ u in closedBall (0 : Freq d) (c * π), ‖u‖ ^ (-(γ i + γ j)) * gDir e β γ i u * gDir e β γ j u

namespace GridModelPaper

variable {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : GridModelPaper D f μ e β γ γR)
include M

lemma mainReg_neg (N : ℕ) (k : Fin d → ℤ) (j : Fin (J + 1)) :
    D.mainReg e β γ N (-k) j = D.mainReg e β γ N k j := by
  simp only [GridDesign.mainReg, freqPt_neg, norm_neg, smul_neg, gDir_neg M.basis.e_even]

lemma norm_pos_of_full {N : ℕ} {k : Fin d → ℤ} (hk : k ∈ fullSet d D.L D.K₀ (D.c * π / D.h N)) :
    0 < ‖freqPt D.L k‖ :=
  lt_of_lt_of_le M.design.K0_pos ((mem_fullSet M.design.L_pos).1 hk).1

lemma smul_mem_punc {N : ℕ} {k : Fin d → ℤ} (hk : k ∈ fullSet d D.L D.K₀ (D.c * π / D.h N)) :
    D.h N • freqPt D.L k ∈ puncBall d (D.c * π) := by
  have hh := M.design.h_pos N
  have hk1 := ((mem_fullSet M.design.L_pos).1 hk).2
  have hk0 := M.norm_pos_of_full hk
  refine ⟨mem_closedBall_zero_iff.2 ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg hh.le]
    rw [le_div_iff₀ hh] at hk1; linarith
  · rw [Set.mem_singleton_iff, smul_eq_zero, not_or]
    exact ⟨hh.ne', norm_pos_iff.1 hk0⟩

/-- `|k|^{-γ_j}|g_j(hk)| ≤ C|k|^{-γ_j}` on the full shell. -/
lemma mainReg_bound : ∃ C ≥ 0, ∀ N, ∀ k ∈ fullSet d D.L D.K₀ (D.c * π / D.h N), ∀ j,
    |D.mainReg e β γ N k j| ≤ C * ‖freqPt D.L k‖ ^ (-γ j) := by
  choose C hC0 hC using fun j => M.gcHyp.gDir_bdd j
  refine ⟨∑ j, C j, Finset.sum_nonneg fun j _ => hC0 j, fun N k hk j => ?_⟩
  have h1 := hC j _ (M.smul_mem_punc hk)
  have h2 : C j ≤ ∑ j, C j := Finset.single_le_sum (fun j _ => hC0 j) (Finset.mem_univ j)
  simp only [GridDesign.mainReg, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (h1.trans h2) (Real.rpow_nonneg (norm_nonneg _) _)

/-- (C1) on the full shell, by evenness. -/
lemma C1_full (W : GridWindowFacts D β) : ∃ C ≥ 0, ∀ N, ∀ k ∈ fullSet d D.L D.K₀ (D.c * π / D.h N), ∀ j,
    |D.a N k j| ≤ C * ‖freqPt D.L k‖ ^ (-γ j) := by
  classical
  obtain ⟨C, hC⟩ := M.C1_of_window W
  refine ⟨|C|, abs_nonneg _, fun N k hk j => ?_⟩
  have hk0 : k ≠ 0 := freqPt_ne_zero_of_mem M.design.L_pos M.design.K0_pos hk
  have hp : 0 ≤ ‖freqPt D.L k‖ ^ (-γ j) := Real.rpow_nonneg (norm_nonneg _) _
  rcases lexPos_or_lexPos_neg hk0 with h | h
  · have hK : k ∈ D.K N := by
      rw [D.K_eq_filter M.design.L_pos N]; exact Finset.mem_filter.2 ⟨hk, h⟩
    exact (hC N k hK j).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hp)
  · have hK : -k ∈ D.K N := by
      rw [D.K_eq_filter M.design.L_pos N]
      exact Finset.mem_filter.2 ⟨fullSet_neg M.design.L_pos hk, h⟩
    have := hC N (-k) hK j
    rw [M.a_neg, freqPt_neg, norm_neg] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hp)

lemma c'_bounds : 0 < (1 + D.c) / 2 ∧ (1 + D.c) / 2 < 1 ∧ D.c < (1 + D.c) / 2 := by
  have := M.design.c_pos; have := M.design.c_lt_one
  refine ⟨by linarith, by linarith, by linarith⟩

/-- **Main sums** (Riemann sums): `h^{d-γ_i-γ_j} ∑_{𝒦_N} |k|^{-γ_i-γ_j} g_i g_j(hk) → ½(L/2π)^d ∫ |u|^{-γ_i-γ_j} g_i g_j`. -/
theorem main_tendsto (i j : Fin (J + 1)) (hij : γ i + γ j < d) :
    Tendsto (fun N => D.h N ^ ((d : ℝ) - (γ i + γ j)) *
      ∑ k ∈ D.K N, D.mainReg e β γ N k i * D.mainReg e β γ N k j) atTop
      (𝓝 ((D.L / (2 * π)) ^ d * gcInt e β γ D.c i j / 2)) := by
  obtain ⟨hc'0, hc'1, hcc'⟩ := M.c'_bounds
  set c' := (1 + D.c) / 2
  have H' := M.gcHyp.with_c hc'0 hc'1
  obtain ⟨Ci, hCi0, hCi⟩ := H'.gDir_bdd i
  obtain ⟨Cj, hCj0, hCj⟩ := H'.gDir_bdd j
  have hs0 : 0 ≤ γ i + γ j := add_nonneg (M.gamma_nonneg i) (M.gamma_nonneg j)
  have hT := tendsto_main_sum (d := d) M.design.L_pos M.design.K0_pos M.design.c_pos hcc' M.d_pos hs0 hij
    (φ := fun u => gDir e β γ i u * gDir e β γ j u) (A := Ci * Cj) (by positivity)
    ((H'.continuousOn_gDir i).mul (H'.continuousOn_gDir j))
    (fun u hu => by rw [abs_mul]; exact mul_le_mul (hCi u hu) (hCj u hu) (abs_nonneg _) hCi0)
    M.design.h_pos M.design.h_tendsto
  have hT2 := hT.div_const 2
  have hint : ∫ u in closedBall (0 : Freq d) (D.c * π), ‖u‖ ^ (-(γ i + γ j)) *
      (gDir e β γ i u * gDir e β γ j u) = gcInt e β γ D.c i j := by
    unfold gcInt; congr 1; funext u; ring
  rw [hint, mul_div_assoc] at hT2
  rw [mul_div_assoc]
  refine hT2.congr fun N => ?_
  rw [D.sum_K_half M.design.L_pos M.design.K0_pos N (fun k => by rw [M.mainReg_neg, M.mainReg_neg]),
    mul_div_assoc]
  congr 2
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk0 := M.norm_pos_of_full hk
  simp only [GridDesign.mainReg]
  rw [neg_add, Real.rpow_add hk0]; ring

/-- **Error sums**: `h^{d-γ_i-γ_j}(H_{N,ij} - ∑_{𝒦_N} main_i main_j) → 0`. -/
theorem err_tendsto (W : GridWindowFacts D β) (X : GridRegExpansion D e β γ) (i j : Fin (J + 1)) (hij : γ i + γ j < d) :
    Tendsto (fun N => D.h N ^ ((d : ℝ) - (γ i + γ j)) * (gramOn (D.K N) (D.a N) i j -
      ∑ k ∈ D.K N, D.mainReg e β γ N k i * D.mainReg e β γ N k j)) atTop (𝓝 0) := by
  obtain ⟨η, hη, hX⟩ := X
  obtain ⟨C₁, hC₁0, hC₁⟩ := M.C1_full W
  obtain ⟨Cg, hCg0, hCg⟩ := M.mainReg_bound
  have hs0 : 0 ≤ γ i + γ j := add_nonneg (M.gamma_nonneg i) (M.gamma_nonneg j)
  have hE := (tendsto_err_sum M.design.L_pos M.design.K0_pos M.design.c_pos hs0 hij hη M.design.h_pos
    M.design.h_tendsto).const_mul (C₁ + Cg)
  rw [mul_zero] at hE
  refine squeeze_zero_norm' ?_ hE
  filter_upwards [hX] with N hN
  have hhp : 0 < D.h N ^ ((d : ℝ) - (γ i + γ j)) := Real.rpow_pos_of_pos (M.design.h_pos N) _
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hhp, gramOn_apply', ← Finset.sum_sub_distrib]
  have hsub := D.K_subset_fullSet M.design.L_pos N
  calc D.h N ^ ((d : ℝ) - (γ i + γ j)) * |∑ k ∈ D.K N, (D.a N k i * D.a N k j -
        D.mainReg e β γ N k i * D.mainReg e β γ N k j)|
      ≤ D.h N ^ ((d : ℝ) - (γ i + γ j)) * ∑ k ∈ D.K N, (C₁ + Cg) * (|η k| * ‖freqPt D.L k‖ ^ (-(γ i + γ j))) := by
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_))
          hhp.le
        have hkf := hsub hk
        have hk0 := M.norm_pos_of_full hkf
        have e1 := hN k hk i
        have e2 := hN k hk j
        have b1 := hC₁ N k hkf j
        have b2 := hCg N k hkf i
        set x := ‖freqPt D.L k‖
        have hxi : 0 ≤ x ^ (-γ i) := Real.rpow_nonneg hk0.le _
        have hxj : 0 ≤ x ^ (-γ j) := Real.rpow_nonneg hk0.le _
        have hsplit : x ^ (-(γ i + γ j)) = x ^ (-γ i) * x ^ (-γ j) := by
          rw [neg_add, Real.rpow_add hk0]
        rw [hsplit]
        have hdec : D.a N k i * D.a N k j - D.mainReg e β γ N k i * D.mainReg e β γ N k j =
            (D.a N k i - D.mainReg e β γ N k i) * D.a N k j +
              D.mainReg e β γ N k i * (D.a N k j - D.mainReg e β γ N k j) := by ring
        rw [hdec]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have t1 : |D.a N k i - D.mainReg e β γ N k i| * |D.a N k j| ≤
            (|η k| * x ^ (-γ i)) * (C₁ * x ^ (-γ j)) :=
          mul_le_mul e1 b1 (abs_nonneg _) (by positivity)
        have t2 : |D.mainReg e β γ N k i| * |D.a N k j - D.mainReg e β γ N k j| ≤
            (Cg * x ^ (-γ i)) * (|η k| * x ^ (-γ j)) :=
          mul_le_mul b2 e2 (abs_nonneg _) (by positivity)
        nlinarith
    _ ≤ D.h N ^ ((d : ℝ) - (γ i + γ j)) * ∑ k ∈ fullSet d D.L D.K₀ (D.c * π / D.h N),
          (C₁ + Cg) * (|η k| * ‖freqPt D.L k‖ ^ (-(γ i + γ j))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub
          fun k _ _ => by positivity) hhp.le
    _ = (C₁ + Cg) * (D.h N ^ ((d : ℝ) - (γ i + γ j)) * ∑ k ∈ fullSet d D.L D.K₀ (D.c * π / D.h N),
          |η k| * ‖freqPt D.L k‖ ^ (-(γ i + γ j))) := by rw [← Finset.mul_sum]; ring

/-- **The scaled Gram entries converge**: `h^{d-γ_i-γ_j} H_{N,ij} → ½(L/2π)^d ∫|u|^{-γ_i-γ_j} g_i g_j`. -/
theorem gram_scaled_tendsto (W : GridWindowFacts D β) (X : GridRegExpansion D e β γ) (i j : Fin (J + 1)) (hij : γ i + γ j < d) :
    Tendsto (fun N => D.h N ^ ((d : ℝ) - (γ i + γ j)) * gramOn (D.K N) (D.a N) i j) atTop
      (𝓝 ((D.L / (2 * π)) ^ d * gcInt e β γ D.c i j / 2)) := by
  have h := (M.err_tendsto W X i j hij).add (M.main_tendsto i j hij)
  rw [zero_add] at h
  refine h.congr fun N => ?_
  ring

lemma gcInt_diag_nonneg (i : Fin (J + 1)) : 0 ≤ gcInt e β γ D.c i i := by
  refine setIntegral_nonneg measurableSet_closedBall fun u _ => ?_
  rw [mul_assoc]; exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (mul_self_nonneg _)

lemma gridGc_interior {i j : Fin (J + 1)} (hb : ¬ (γ i = d / 2 ∨ γ j = d / 2)) :
    gridGc e β γ D.c i j = gcInt e β γ D.c i j / √(gcInt e β γ D.c i i * gcInt e β γ D.c j j) := by
  have hsq : ∀ l, ∫ u in closedBall (0 : Freq d) (D.c * π), ‖u‖ ^ (-(2 * γ l)) * gDir e β γ l u ^ 2 =
      gcInt e β γ D.c l l := by
    intro l; unfold gcInt; congr 1; funext u; rw [show -(γ l + γ l) = -(2 * γ l) by ring]; ring
  simp only [gridGc, hb, ite_false, hsq]; rfl

lemma gcInt_diag_pos {i : Fin (J + 1)} (hi : γ i < d / 2) : 0 < gcInt e β γ D.c i i := by
  have hpd := M.gram_posDef.diag_pos (i := i)
  rw [M.gridGc_interior (by rintro (h | h) <;> linarith)] at hpd
  rcases (M.gcInt_diag_nonneg i).lt_or_eq with h | h
  · exact h
  · rw [← h] at hpd; simp at hpd

lemma h_pos' (N : ℕ) : 0 < D.h N := M.design.h_pos N

/-- `H̃_{N,ij} → (G_c)_{ij}` for `γ_i, γ_j < d/2`. -/
theorem normGram_entry_interior (W : GridWindowFacts D β) (X : GridRegExpansion D e β γ) {i j : Fin (J + 1)} (hi : γ i < d / 2)
    (hj : γ j < d / 2) :
    Tendsto (fun N => normGram (D.K N) (D.a N) i j) atTop (𝓝 (gridGc e β γ D.c i j)) := by
  have hH := M.gram_scaled_tendsto W X i j (by linarith)
  have hDi := M.gram_scaled_tendsto W X i i (by linarith)
  have hDj := M.gram_scaled_tendsto W X j j (by linarith)
  set Q := (D.L / (2 * π)) ^ d
  have hQ : 0 < Q := by have := M.design.L_pos; positivity
  have hPi := M.gcInt_diag_pos hi
  have hPj := M.gcInt_diag_pos hj
  have hne : √(Q * gcInt e β γ D.c i i / 2 * (Q * gcInt e β γ D.c j j / 2)) ≠ 0 :=
    (Real.sqrt_pos.2 (by positivity)).ne'
  have hlim := hH.div (hDi.mul hDj).sqrt hne
  have hval : Q * gcInt e β γ D.c i j / 2 / √(Q * gcInt e β γ D.c i i / 2 * (Q * gcInt e β γ D.c j j / 2)) =
      gridGc e β γ D.c i j := by
    rw [M.gridGc_interior (by rintro (h | h) <;> linarith)]
    have e1 : Q * gcInt e β γ D.c i i / 2 * (Q * gcInt e β γ D.c j j / 2) =
        (Q / 2) ^ 2 * (gcInt e β γ D.c i i * gcInt e β γ D.c j j) := by ring
    rw [e1, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
      show Q * gcInt e β γ D.c i j / 2 = Q / 2 * gcInt e β γ D.c i j by ring,
      mul_div_mul_left _ _ (by positivity)]
  rw [hval] at hlim
  refine hlim.congr fun N => ?_
  have hh := M.h_pos' N
  set w := D.h N ^ ((d : ℝ) - (γ i + γ j))
  set A := D.h N ^ ((d : ℝ) - (γ i + γ i))
  set B := D.h N ^ ((d : ℝ) - (γ j + γ j))
  have hw : 0 < w := Real.rpow_pos_of_pos hh _
  have hAB : A * B = w ^ 2 := by
    simp only [A, B, w]
    rw [← Real.rpow_add hh, ← Real.rpow_natCast, ← Real.rpow_mul hh.le]; congr 1; push_cast; ring
  have hDi0 : 0 ≤ gramDiag (D.K N) (D.a N) i := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hDj0 : 0 ≤ gramDiag (D.K N) (D.a N) j := Finset.sum_nonneg fun k _ => sq_nonneg _
  show w * gramOn (D.K N) (D.a N) i j / √(A * gramOn (D.K N) (D.a N) i i * (B * gramOn (D.K N) (D.a N) j j)) = _
  rw [gramOn_apply_diag, gramOn_apply_diag, normGram_apply']
  have e2 : A * gramDiag (D.K N) (D.a N) i * (B * gramDiag (D.K N) (D.a N) j) =
      w ^ 2 * (gramDiag (D.K N) (D.a N) i * gramDiag (D.K N) (D.a N) j) := by rw [← hAB]; ring
  rw [e2, Real.sqrt_mul (by positivity), Real.sqrt_sq hw.le, Real.sqrt_mul hDi0, mul_div_mul_left _ _ hw.ne']

/-- Lower rate for `γ_j < d/2`: `D_{N,jj} ≥ c h^{2γ_j - d}`. -/
theorem diag_interior (W : GridWindowFacts D β) (X : GridRegExpansion D e β γ) {j : Fin (J + 1)} (hj : γ j < d / 2) :
    ∃ c > 0, ∀ᶠ N in atTop, c * D.h N ^ (2 * γ j - d) ≤ gramDiag (D.K N) (D.a N) j := by
  have hD := M.gram_scaled_tendsto W X j j (by linarith)
  set P := (D.L / (2 * π)) ^ d * gcInt e β γ D.c j j / 2
  have hP : 0 < P := by
    have := M.design.L_pos; have := M.gcInt_diag_pos hj; positivity
  refine ⟨P / 2, by positivity, ?_⟩
  filter_upwards [hD.eventually (lt_mem_nhds (show P / 2 < P by linarith))] with N hN
  have hh := M.h_pos' N
  rw [gramOn_apply_diag] at hN
  have hx : D.h N ^ (2 * γ j - d) * D.h N ^ ((d : ℝ) - (γ j + γ j)) = 1 := by
    rw [← Real.rpow_add hh]; simp [show 2 * γ j - (d : ℝ) + ((d : ℝ) - (γ j + γ j)) = 0 by ring]
  have hp : 0 < D.h N ^ (2 * γ j - d) := Real.rpow_pos_of_pos hh _
  calc P / 2 * D.h N ^ (2 * γ j - d) ≤ D.h N ^ ((d : ℝ) - (γ j + γ j)) * gramDiag (D.K N) (D.a N) j *
        D.h N ^ (2 * γ j - d) := mul_le_mul_of_nonneg_right hN.le hp.le
    _ = gramDiag (D.K N) (D.a N) j := by rw [mul_comm, ← mul_assoc, hx, one_mul]

lemma inv_h_tendsto : Tendsto (fun N => (D.h N)⁻¹) atTop atTop :=
  tendsto_inv_nhdsGT_zero.comp M.h_nhdsGT

lemma log_inv_h_tendsto : Tendsto (fun N => Real.log (1 / D.h N)) atTop atTop := by
  simp only [one_div]; exact Real.tendsto_log_atTop.comp M.inv_h_tendsto

/-- Lower rate at the boundary `γ_j = d/2`: `D_{N,jj} ≥ c log(1/h)` (dyadic shells over a cone where
`|g_j| ≥ c > 0`). -/
theorem diag_boundary (X : GridRegExpansion D e β γ) {j : Fin (J + 1)} (hj : γ j = d / 2) :
    ∃ c > 0, ∀ᶠ N in atTop, c * Real.log (1 / D.h N) ≤ gramDiag (D.K N) (D.a N) j := by
  classical
  obtain ⟨y₀, hy₀, hne⟩ := M.basis.e_ne j
  have hy₀n : ‖y₀‖ = 1 := mem_sphere_zero_iff_norm.1 hy₀
  set q := |e j y₀ / e 0 y₀|
  have hq : 0 < q := abs_pos.2 (div_ne_zero hne (M.basis.e0_pos y₀ hy₀).ne')
  obtain ⟨r₀, hr₀, hr₀c, ρ₀, hρ₀, hlow⟩ := M.gcHyp.gDir_lower j hy₀ hne
  obtain ⟨η, hη, hX⟩ := X
  set ηt : (Fin d → ℤ) → ℝ := fun m => |η m| + |η (-m)|
  have hηt : Tendsto ηt cofinite (𝓝 0) := by
    have h1 : Tendsto (fun m : Fin d → ℤ => -m) cofinite cofinite := neg_injective.tendsto_cofinite
    have := (hη.abs).add ((hη.comp h1).abs)
    simpa using this
  have hbad : {m | ¬ ηt m < q / 4}.Finite :=
    Filter.eventually_cofinite.1 (hηt.eventually (gt_mem_nhds (by positivity)))
  set R₁ := D.K₀ + ∑ m ∈ hbad.toFinset, ‖freqPt D.L m‖ + 1
  have hK0 := M.design.K0_pos
  have hR₁K : D.K₀ ≤ R₁ := by
    have : 0 ≤ ∑ m ∈ hbad.toFinset, ‖freqPt D.L m‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  have hR₁ : 0 < R₁ := by linarith
  have hgood : ∀ m, R₁ ≤ ‖freqPt D.L m‖ → ηt m < q / 4 := by
    intro m hm
    by_contra hb
    have hmem : m ∈ hbad.toFinset := by rw [Set.Finite.mem_toFinset]; exact hb
    have : ‖freqPt D.L m‖ ≤ ∑ m ∈ hbad.toFinset, ‖freqPt D.L m‖ :=
      Finset.single_le_sum (f := fun m => ‖freqPt D.L m‖) (fun _ _ => norm_nonneg _) hmem
    linarith
  have ha : 0 < 2 * π / D.L := by have := M.design.L_pos; positivity
  obtain ⟨cc, hcc, X₀, hcone⟩ := lattice_cone_log_lower ha M.d_pos hy₀n hρ₀ hR₁
  set c₀ := (q / 4) ^ 2 * cc / 2
  have hc₀ : 0 < c₀ := by positivity
  refine ⟨c₀ / 2, by positivity, ?_⟩
  have hev1 : ∀ᶠ N in atTop, X₀ ≤ r₀ / D.h N := by
    have := (M.inv_h_tendsto.const_mul_atTop hr₀).eventually_ge_atTop X₀
    filter_upwards [this] with N hN; rwa [div_eq_mul_inv]
  have hev2 : ∀ᶠ N in atTop, 2 * |Real.log r₀| ≤ Real.log (1 / D.h N) :=
    M.log_inv_h_tendsto.eventually_ge_atTop _
  filter_upwards [hX, hev1, hev2] with N hN hN1 hN2
  have hh := M.h_pos' N
  set T := fullSet d D.L D.K₀ (D.c * π / D.h N)
  set Xr := r₀ / D.h N
  set cone : (Fin d → ℤ) → Prop := fun m => R₁ ≤ ‖latticePt d (2 * π / D.L) m‖ ∧
    ‖latticePt d (2 * π / D.L) m‖ ≤ Xr ∧
    ‖‖latticePt d (2 * π / D.L) m‖⁻¹ • latticePt d (2 * π / D.L) m - y₀‖ ≤ ρ₀
  have hT : ∀ m, R₁ ≤ ‖latticePt d (2 * π / D.L) m‖ → ‖latticePt d (2 * π / D.L) m‖ ≤ Xr →
      ‖‖latticePt d (2 * π / D.L) m‖⁻¹ • latticePt d (2 * π / D.L) m - y₀‖ ≤ ρ₀ → m ∈ T := by
    intro m h1 h2 _
    rw [mem_fullSet M.design.L_pos]
    refine ⟨hR₁K.trans h1, h2.trans ?_⟩
    exact div_le_div_of_nonneg_right hr₀c hh.le
  have hlog := hcone Xr hN1 T hT
  -- pointwise lower bound on the cone
  have hpt : ∀ k ∈ T.filter cone, (q / 4) ^ 2 * ‖freqPt D.L k‖ ^ (-(d : ℝ)) ≤ D.a N k j ^ 2 := by
    intro k hk
    obtain ⟨hkT, hc1, hc2, hc3⟩ := Finset.mem_filter.1 hk
    change R₁ ≤ ‖freqPt D.L k‖ at hc1
    change ‖freqPt D.L k‖ ≤ Xr at hc2
    change ‖‖freqPt D.L k‖⁻¹ • freqPt D.L k - y₀‖ ≤ ρ₀ at hc3
    have hk0 : 0 < ‖freqPt D.L k‖ := lt_of_lt_of_le hR₁ hc1
    set x := ‖freqPt D.L k‖
    have hxp : 0 < x ^ (-γ j) := Real.rpow_pos_of_pos hk0 _
    -- the error bound transported to `k`
    have herr : |D.a N k j - D.mainReg e β γ N k j| ≤ ηt k * x ^ (-γ j) := by
      have hk00 : k ≠ 0 := freqPt_ne_zero_of_mem M.design.L_pos hK0 hkT
      rcases lexPos_or_lexPos_neg hk00 with hl | hl
      · have hK : k ∈ D.K N := by
          rw [D.K_eq_filter M.design.L_pos N]; exact Finset.mem_filter.2 ⟨hkT, hl⟩
        refine (hN k hK j).trans (mul_le_mul_of_nonneg_right ?_ hxp.le)
        simp only [ηt]; linarith [abs_nonneg (η (-k))]
      · have hK : -k ∈ D.K N := by
          rw [D.K_eq_filter M.design.L_pos N]
          exact Finset.mem_filter.2 ⟨fullSet_neg M.design.L_pos hkT, hl⟩
        have := hN (-k) hK j
        have e1 : D.a N (-k) j = D.a N k j := M.a_neg N k j
        have e2 : ‖freqPt D.L (-k)‖ ^ (-γ j) * gDir e β γ j (D.h N • freqPt D.L (-k)) =
            D.mainReg e β γ N k j := M.mainReg_neg N k j
        rw [e1, e2, freqPt_neg, norm_neg] at this
        refine this.trans (mul_le_mul_of_nonneg_right ?_ hxp.le)
        simp only [ηt]; linarith [abs_nonneg (η k)]
    have hηk := hgood k hc1
    -- the main term is large on the cone
    have hmain : q / 2 * x ^ (-γ j) ≤ |D.mainReg e β γ N k j| := by
      have hu0 : D.h N • freqPt D.L k ≠ 0 := smul_ne_zero hh.ne' (norm_pos_iff.1 hk0)
      have hur : ‖D.h N • freqPt D.L k‖ ≤ r₀ := by
        rw [norm_smul, Real.norm_of_nonneg hh.le]
        have := hc2; simp only [Xr] at this; rw [le_div_iff₀ hh] at this; linarith
      have hdir : ‖‖D.h N • freqPt D.L k‖⁻¹ • (D.h N • freqPt D.L k) - y₀‖ ≤ ρ₀ := by
        rw [normalize_smul_pos hh]; exact hc3
      have := hlow _ hu0 hur hdir
      have hm : |D.mainReg e β γ N k j| = |gDir e β γ j (D.h N • freqPt D.L k)| * x ^ (-γ j) := by
        simp only [GridDesign.mainReg, abs_mul, x]; rw [abs_of_pos hxp, mul_comm]
      rw [hm]; exact mul_le_mul_of_nonneg_right this hxp.le
    have hlo : q / 4 * x ^ (-γ j) ≤ |D.a N k j| := by
      have h1 := abs_sub_abs_le_abs_sub (D.mainReg e β γ N k j) (D.a N k j)
      rw [abs_sub_comm] at h1
      have h2 : ηt k * x ^ (-γ j) ≤ q / 4 * x ^ (-γ j) := mul_le_mul_of_nonneg_right hηk.le hxp.le
      linarith
    have hsq : (x ^ (-γ j)) ^ 2 = x ^ (-(d : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hk0.le, hj]; congr 1; push_cast; ring
    calc (q / 4) ^ 2 * x ^ (-(d : ℝ)) = (q / 4 * x ^ (-γ j)) ^ 2 := by rw [mul_pow, hsq]
      _ ≤ |D.a N k j| ^ 2 := pow_le_pow_left₀ (by positivity) hlo 2
      _ = D.a N k j ^ 2 := sq_abs _
  have hsum : (q / 4) ^ 2 * (cc * Real.log Xr) ≤ ∑ k ∈ T, D.a N k j ^ 2 := by
    calc (q / 4) ^ 2 * (cc * Real.log Xr) ≤ (q / 4) ^ 2 * ∑ k ∈ T.filter cone, ‖freqPt D.L k‖ ^ (-(d : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = ∑ k ∈ T.filter cone, (q / 4) ^ 2 * ‖freqPt D.L k‖ ^ (-(d : ℝ)) := Finset.mul_sum _ _ _
      _ ≤ ∑ k ∈ T.filter cone, D.a N k j ^ 2 := Finset.sum_le_sum hpt
      _ ≤ ∑ k ∈ T, D.a N k j ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
  have hhalf : gramDiag (D.K N) (D.a N) j = (∑ k ∈ T, D.a N k j ^ 2) / 2 :=
    D.sum_K_half M.design.L_pos hK0 N (F := fun k => D.a N k j ^ 2) (fun k => by simp only [M.a_neg])
  have hlogX : Real.log (1 / D.h N) / 2 ≤ Real.log Xr := by
    have : Real.log Xr = Real.log r₀ + Real.log (1 / D.h N) := by
      simp only [Xr]; rw [div_eq_mul_one_div, Real.log_mul hr₀.ne' (by positivity)]
    rw [this]; linarith [neg_abs_le (Real.log r₀)]
  rw [hhalf]
  have hL0 : 0 ≤ Real.log (1 / D.h N) := le_trans (by positivity) hN2
  calc c₀ / 2 * Real.log (1 / D.h N) = (q / 4) ^ 2 * (cc * (Real.log (1 / D.h N) / 2)) / 2 := by
        simp only [c₀]; ring
    _ ≤ (q / 4) ^ 2 * (cc * Real.log Xr) / 2 := by gcongr
    _ ≤ (∑ k ∈ T, D.a N k j ^ 2) / 2 := by gcongr

/-- **`diag_rate`** from the regressor expansion. -/
theorem diag_rate_of_expansion (W : GridWindowFacts D β) (X : GridRegExpansion D e β γ) (j : Fin (J + 1)) :
    ∃ c > 0, ∀ᶠ N in atTop,
      c * (if γ j < d / 2 then D.h N ^ (2 * γ j - d) else Real.log (1 / D.h N)) ≤ gramDiag (D.K N) (D.a N) j := by
  by_cases hj : γ j < d / 2
  · simp only [hj, ite_true]; exact M.diag_interior W X hj
  · simp only [hj, ite_false]
    exact M.diag_boundary X (le_antisymm (M.gamma_le j) (not_lt.1 hj))

/-- `H̃_{N,iJ} → 0` for `γ_i < d/2 = γ_J`: `|H_{N,iJ}| ≤ C h^{γ_i-d/2}`, `D_{N,ii} ≥ c h^{2γ_i-d}`,
`D_{N,JJ} ≥ c log(1/h)`. -/
theorem offdiag_boundary (W : GridWindowFacts D β) (X : GridRegExpansion D e β γ) {i j : Fin (J + 1)} (hi : γ i < d / 2)
    (hj : γ j = d / 2) : Tendsto (fun N => normGram (D.K N) (D.a N) i j) atTop (𝓝 0) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := M.C1_full W
  have hs0 : 0 ≤ γ i + γ j := add_nonneg (M.gamma_nonneg i) (M.gamma_nonneg j)
  have hs : γ i + γ j < d := by rw [hj]; linarith
  obtain ⟨C₃, hC₃0, hC₃⟩ := lattice_rpow_sum_le (d := d) hs0 hs
  obtain ⟨ci, hci, hDi⟩ := M.diag_interior W X hi
  obtain ⟨cj, hcj, hDj⟩ := M.diag_boundary X hj
  set a := 2 * π / D.L
  have ha : 0 < a := by have := M.design.L_pos; positivity
  set ε := (d : ℝ) / 2 - γ i
  have hε : 0 < ε := by simp only [ε]; linarith
  have hdε : (d : ℝ) - (γ i + γ j) = ε := by simp only [ε]; rw [hj]; ring
  have hcπ : 0 < D.c * π := mul_pos M.design.c_pos Real.pi_pos
  set B := C₁ ^ 2 * ((a ^ d)⁻¹ * C₃) * (D.c * π) ^ ε
  set K := B / (√ci * √cj)
  have hB : 0 ≤ B := by positivity
  have hlim : Tendsto (fun N => K / √(Real.log (1 / D.h N))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp M.log_inv_h_tendsto)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hDi, hDj, M.log_inv_h_tendsto.eventually_gt_atTop 0] with N hN1 hN2 hL
  have hh := M.h_pos' N
  set Di := gramDiag (D.K N) (D.a N) i
  set Dj := gramDiag (D.K N) (D.a N) j
  have hsub := D.K_subset_fullSet M.design.L_pos N
  -- numerator
  have hH : |gramOn (D.K N) (D.a N) i j| ≤ B * (D.h N ^ ε)⁻¹ := by
    rw [gramOn_apply']
    have h1 : ∑ k ∈ D.K N, |D.a N k i * D.a N k j| ≤
        ∑ k ∈ fullSet d D.L D.K₀ (D.c * π / D.h N), C₁ ^ 2 * ‖freqPt D.L k‖ ^ (-(γ i + γ j)) := by
      refine (Finset.sum_le_sum fun k hk => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
      have hkf := hsub hk
      have hk0 := M.norm_pos_of_full hkf
      rw [abs_mul, neg_add, Real.rpow_add hk0]
      calc |D.a N k i| * |D.a N k j| ≤ (C₁ * ‖freqPt D.L k‖ ^ (-γ i)) * (C₁ * ‖freqPt D.L k‖ ^ (-γ j)) :=
            mul_le_mul (hC₁ N k hkf i) (hC₁ N k hkf j) (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have h2 := hC₃ a ha (D.c * π / D.h N) (by positivity) (fullSet d D.L D.K₀ (D.c * π / D.h N))
      fun m hm => ⟨freqPt_ne_zero_of_mem M.design.L_pos M.design.K0_pos hm,
        ((mem_fullSet M.design.L_pos).1 hm).2⟩
    rw [hdε, Real.div_rpow hcπ.le hh.le] at h2
    have hpos : 0 < a ^ d := by positivity
    have h3 : ∑ k ∈ fullSet d D.L D.K₀ (D.c * π / D.h N), ‖freqPt D.L k‖ ^ (-(γ i + γ j)) ≤
        (a ^ d)⁻¹ * C₃ * ((D.c * π) ^ ε / D.h N ^ ε) := by
      rw [mul_assoc, le_inv_mul_iff₀ hpos]; exact h2
    refine (Finset.abs_sum_le_sum_abs _ _).trans (h1.trans ?_)
    rw [← Finset.mul_sum]
    calc C₁ ^ 2 * ∑ k ∈ fullSet d D.L D.K₀ (D.c * π / D.h N), ‖freqPt D.L k‖ ^ (-(γ i + γ j))
        ≤ C₁ ^ 2 * ((a ^ d)⁻¹ * C₃ * ((D.c * π) ^ ε / D.h N ^ ε)) :=
          mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
      _ = B * (D.h N ^ ε)⁻¹ := by simp only [B]; ring
  -- denominators
  have hpow : 0 < D.h N ^ ε := Real.rpow_pos_of_pos hh _
  have hsqi : √ci * (D.h N ^ ε)⁻¹ ≤ √Di := by
    have e1 : ci * D.h N ^ (2 * γ i - d) = (√ci * (D.h N ^ ε)⁻¹) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hci.le, inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul hh.le,
        ← Real.rpow_neg hh.le]
      congr 2; simp only [ε]; push_cast; ring
    rw [e1] at hN1
    exact Real.le_sqrt_of_sq_le hN1
  have hsqj : √cj * √(Real.log (1 / D.h N)) ≤ √Dj := by
    rw [← Real.sqrt_mul hcj.le]; exact Real.sqrt_le_sqrt hN2
  have hden : 0 < √ci * (D.h N ^ ε)⁻¹ * (√cj * √(Real.log (1 / D.h N))) := by positivity
  rw [Real.norm_eq_abs, normGram_apply', abs_div, abs_of_nonneg (by positivity : 0 ≤ √Di * √Dj)]
  calc |gramOn (D.K N) (D.a N) i j| / (√Di * √Dj)
      ≤ B * (D.h N ^ ε)⁻¹ / (√ci * (D.h N ^ ε)⁻¹ * (√cj * √(Real.log (1 / D.h N)))) :=
        div_le_div₀ (by positivity) hH hden (mul_le_mul hsqi hsqj (by positivity) (Real.sqrt_nonneg _))
    _ = K / √(Real.log (1 / D.h N)) := by
        simp only [K]; field_simp

lemma normGram_symm {ι : Type*} {p : ℕ} (K : Finset ι) (a : ι → Fin p → ℝ) (i j : Fin p) :
    normGram K a i j = normGram K a j i := by
  have : gramOn K a i j = gramOn K a j i := by
    rw [gramOn_apply', gramOn_apply']; exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [normGram_apply', normGram_apply', this, mul_comm (√(gramDiag K a i))]

/-- **`normGram_tendsto`** from the regressor expansion: `H̃_N → G_c`. -/
theorem normGram_tendsto_of_expansion (W : GridWindowFacts D β) (X : GridRegExpansion D e β γ) :
    Tendsto (fun N => normGram (D.K N) (D.a N)) atTop (𝓝 (gridGc e β γ D.c)) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  by_cases hb : γ i = d / 2 ∨ γ j = d / 2
  · have hG : gridGc e β γ D.c i j = if i = j then 1 else 0 := by simp only [gridGc, hb, ite_true]
    rw [hG]
    split_ifs with hij
    · subst hij
      obtain ⟨c, hc, hD⟩ := M.diag_rate_of_expansion W X i
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hD, M.log_inv_h_tendsto.eventually_gt_atTop 0] with N hN hL
      have hpos : 0 < gramDiag (D.K N) (D.a N) i := by
        refine lt_of_lt_of_le ?_ hN
        split_ifs
        · exact mul_pos hc (Real.rpow_pos_of_pos (M.h_pos' N) _)
        · exact mul_pos hc hL
      rw [normGram_apply', gramOn_apply_diag, Real.mul_self_sqrt hpos.le, div_self hpos.ne']
    · rcases hb with h | h
      · have hj' : γ j < d / 2 := lt_of_le_of_ne (M.gamma_le j)
          (fun h' => hij (M.gamma_mono.injective (h.trans h'.symm)))
        exact (M.offdiag_boundary W X hj' h).congr fun N => M.normGram_symm _ _ _ _
      · have hi' : γ i < d / 2 := lt_of_le_of_ne (M.gamma_le i)
          (fun h' => hij (M.gamma_mono.injective (h'.trans h.symm)))
        exact M.offdiag_boundary W X hi' h
  · have hi : γ i < d / 2 := lt_of_le_of_ne (M.gamma_le i) fun h => hb (Or.inl h)
    have hj : γ j < d / 2 := lt_of_le_of_ne (M.gamma_le j) fun h => hb (Or.inr h)
    exact M.normGram_entry_interior W X hi hj

end GridModelPaper

end Microergodic
