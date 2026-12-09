import Mathlib
import Microergodic.Theorem3.GramLimit

/-!
# Lemma `lem:G` (Riemann sums and the matrix `G`) on the paper's frequency sets `𝒦_N`, `N → ∞`
(paper: Lemma `lem:G`; Theorem `thm:clt`)

The paper: with `D_N = diag(H_N)` and `H̃_N = D_N^{-1/2} H_N D_N^{-1/2}`, `D_{N,jj}` has the asymptotics of
Theorem `thm:clt` (order `N^{d-2γ_j}`, or `log N` when `2γ_j = d`), `D_{N,jj} → ∞`, `H̃_N → G`, `G` positive definite.

`lem_G_paper` instantiates the `ContGramSetup` results of `Microergodic/Theorem3/GramLimit.lean` (proved for any radii `R_N → ∞`) to the
paper's `𝒦_N = freqSet d L K₀ N`, `N ∈ ℕ` (via `R_N = max N 1`, equal to `N` for `N ≥ 1`), and adds the matching
upper bound `D_{N,jj} ≤ C·rate_j(N)` (from (C1) and `sum_rpow_freqSet_le`), so `D_{N,jj} ≍ rate_j(N)`.
Differences in form: `G = contG e γ` is written with ball integrals
`∫_{|u|≤1}|u|^{-γ_i-γ_j}ẽ_iẽ_j / (…)^{1/2}`; the paper's polar form `Υ_{ij}√((d-2γ_i)(d-2γ_j))/(d-γ_i-γ_j)` is
the same number after polar coordinates (not formalized here). The exact constants
`D_{N,jj} ∼ ½(L/2π)^d‖ẽ_j‖²∫_{K₀}^N r^{d-1-2γ_j}dr` are not restated (only `≍`; the boundary constant is
`TCFLogLattice.tendsto_sum_freqSet_inv_dim_div_log` for `|k|^{-d}`).
-/

open MeasureTheory Filter Matrix GaussianLean Metric
open scoped Real Topology

namespace Microergodic

variable {d J : ℕ} {L K₀ : ℝ} {R : ℕ → ℝ} {e : Fin (J + 1) → Freq d → ℝ} {γ : Fin (J + 1) → ℝ}
  {a : (Fin d → ℤ) → Fin (J + 1) → ℝ}

/-- The same setup with the paper's radii `R_N = max N 1`. -/
lemma ContGramSetup.toNat (H : ContGramSetup L K₀ R e γ a) :
    ContGramSetup L K₀ (fun N : ℕ => max (N : ℝ) 1) e γ a :=
  { H with
    R_pos := fun _ => lt_of_lt_of_le one_pos (le_max_right _ _)
    R_tendsto := tendsto_atTop_mono (fun _ => le_max_left _ _) tendsto_natCast_atTop_atTop }

lemma eventually_max_eq : ∀ᶠ N : ℕ in atTop, max (N : ℝ) 1 = N :=
  (eventually_ge_atTop 1).mono fun N hN => max_eq_left (by exact_mod_cast hN)

/-- **Lemma `lem:G`** on `𝒦_N = {k ∈ Λ⁺ : K₀ ≤ |k| ≤ N}`. -/
theorem lem_G_paper (H : ContGramSetup L K₀ R e γ a) :
    (∀ j, ∃ c > 0, ∃ C, ∀ᶠ N : ℕ in atTop,
      c * envRate d (γ j) N ≤ gramDiag (freqSet d L K₀ N) a j ∧
      gramDiag (freqSet d L K₀ N) a j ≤ C * envRate d (γ j) N) ∧
    (∀ j, Tendsto (fun N : ℕ => gramDiag (freqSet d L K₀ N) a j) atTop atTop) ∧
    Tendsto (fun N : ℕ => normGram (freqSet d L K₀ N) a) atTop (𝓝 (contG e γ)) ∧
    (contG e γ).PosDef := by
  have H' := H.toNat
  have hev := eventually_max_eq
  refine ⟨fun j => ?_, fun j => ?_, ?_, H'.contG_posDef⟩
  · obtain ⟨c, hc, hlow⟩ := H'.diag_envRate j
    obtain ⟨Ca, -, hCa⟩ := H.C1
    obtain ⟨C, -, hC⟩ := sum_rpow_freqSet_le H.d_pos H.L_pos H.K0_pos (H.gamma_nonneg j)
      (by linarith [H.gamma_le j])
    refine ⟨c, hc, Ca ^ 2 * C, ?_⟩
    filter_upwards [hlow, hev, eventually_ge_atTop ⌈max K₀ (Real.exp 1)⌉₊] with N h1 h2 h3
    rw [h2] at h1
    refine ⟨h1, ?_⟩
    have hN : max K₀ (Real.exp 1) ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h3)
    have hS := hC N (le_trans (le_max_left _ _) hN) (le_trans (le_max_right _ _) hN)
    unfold gramDiag
    calc ∑ k ∈ freqSet d L K₀ N, a k j ^ 2 ≤ ∑ k ∈ freqSet d L K₀ N, Ca ^ 2 * ‖freqPt L k‖ ^ (-(2 * γ j)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkK := ((mem_freqSet H.L_pos).1 hk).2.1
          have hk0 : 0 < ‖freqPt L k‖ := H.K0_pos.trans_le hkK
          have h := hCa k hkK j
          have hx : (Ca * ‖freqPt L k‖ ^ (-γ j)) ^ 2 = Ca ^ 2 * ‖freqPt L k‖ ^ (-(2 * γ j)) := by
            exact sq_mul_rpow_neg hk0.le
          rw [← hx, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) h 2
      _ = Ca ^ 2 * ∑ k ∈ freqSet d L K₀ N, ‖freqPt L k‖ ^ (-(2 * γ j)) := by rw [Finset.mul_sum]
      _ ≤ Ca ^ 2 * (C * envRate d (γ j) N) := mul_le_mul_of_nonneg_left hS (sq_nonneg _)
      _ = _ := by ring
  · refine (H'.diag_tendsto j).congr' ?_
    filter_upwards [hev] with N hN
    simp only [hN]
  · refine H'.normGram_tendsto.congr' ?_
    filter_upwards [hev] with N hN
    simp only [hN]

end Microergodic
