import Mathlib
import GaussianLean.Lattice.HalfAnnulusRates

/-!
# Lemma `lem:lattice`, logarithmic variant: the rate `C A e_{d-1-s}(N) (log N)^r`
(paper: Lemma `lem:lattice`, last sentence of the statement and of the proof)

* Uses `lem_lattice_rate_local` (in `Lattice.HalfAnnulusRates`): bounds assumed only on `K₀ - 2ρ ≤ |ω| ≤ N + 2ρ`.
* `one_add_abs_log_div_le`: on that range, `1 + |log(|ω|/N)| ≤ (1 + c₀) log N`.
* `lem_lattice_rate_phi_log`: **the paper's logarithmic variant**: if
  `|φ(ω)| + |ω|‖∇φ(ω)‖ ≤ A(1 + |log(|ω|/N)|)^r` (`r ≥ 0`), then
  `|∑_{𝒦_N}|k|^{-s}φ(k) - (L/2π)^d∫_{Ω_N}|ω|^{-s}φ| ≤ C A e_{d-1-s}(N)(log N)^r`, `N ≥ N₀`.
-/

open MeasureTheory Filter Finset Metric
open scoped Real Topology

noncomputable section

namespace GaussianLean

variable {d : ℕ}

/-- The log weight on the relevant range: `1 + |log(x/N)| ≤ (1 + c₀) log N` for `κ ≤ x ≤ N + b`, `N ≥ e`,
`c₀ = 1 + |log κ| + b`. -/
lemma one_add_abs_log_div_le {κ b : ℝ} (hκ : 0 < κ) (hb : 0 ≤ b) {N x : ℝ} (hN : Real.exp 1 ≤ N)
    (hx1 : κ ≤ x) (hx2 : x ≤ N + b) :
    1 + |Real.log (x / N)| ≤ (1 + (1 + |Real.log κ| + b)) * Real.log N := by
  have hN1 : 1 ≤ N := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hN
  have hN0 : 0 < N := by linarith
  have hx0 : 0 < x := hκ.trans_le hx1
  have hl : 1 ≤ Real.log N := by rw [Real.le_log_iff_exp_le hN0]; exact hN
  rw [Real.log_div hx0.ne' hN0.ne']
  have hup : Real.log x - Real.log N ≤ b := by
    have h1 : Real.log x ≤ Real.log (N + b) := Real.log_le_log hx0 hx2
    have h2 : Real.log (N + b) - Real.log N ≤ (N + b) / N - 1 := by
      rw [← Real.log_div (by linarith) hN0.ne']; exact Real.log_le_sub_one_of_pos (by positivity)
    have h3 : (N + b) / N - 1 ≤ b := by
      rw [add_div, div_self hN0.ne', add_sub_cancel_left, div_le_iff₀ hN0]; nlinarith
    linarith
  have hlo : Real.log κ - Real.log N ≤ Real.log x - Real.log N := by
    linarith [Real.log_le_log hκ hx1]
  have := neg_abs_le (Real.log κ)
  have := abs_nonneg (Real.log κ)
  rw [abs_sub_comm]
  have habs : |Real.log N - Real.log x| ≤ |Real.log κ| + b + Real.log N :=
    abs_le.2 ⟨by linarith, by linarith⟩
  nlinarith

/-- **Lemma `lem:lattice`, logarithmic variant** (paper form): for `r ≥ 0`, if
`|φ(ω)| + |ω|‖∇φ(ω)‖ ≤ A(1 + |log(|ω|/N)|)^r` on `{|ω| ≥ K₀ - 2ρ}` (`φ` differentiable there), then
`|∑_{𝒦_N}|k|^{-s}φ(k) - (L/2π)^d ∫_{Ω_N}|ω|^{-s}φ| ≤ C A e_{d-1-s}(N) (log N)^r` for `N ≥ N₀`. -/
theorem lem_lattice_rate_phi_log (hd : 0 < d) {L K₀ : ℝ} (hL : 0 < L)
    (hK : 2 * (2 * π / L * √d / 2) < K₀) (s : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ C, 0 ≤ C ∧ ∃ N₀, ∀ N, N₀ ≤ N → ∀ (φ : Freq d → ℝ) (A : ℝ), 0 ≤ A →
      (∀ ω : Freq d, K₀ - 2 * (2 * π / L * √d / 2) ≤ ‖ω‖ →
        DifferentiableAt ℝ φ ω ∧
          |φ ω| + ‖ω‖ * ‖fderiv ℝ φ ω‖ ≤ A * (1 + |Real.log (‖ω‖ / N)|) ^ r) →
      |∑ m ∈ freqSet d L K₀ N, ‖freqPt L m‖ ^ (-s) * φ (freqPt L m) -
          (L / (2 * π)) ^ d * ∫ ω in OmegaN hd K₀ N, ‖ω‖ ^ (-s) * φ ω| ≤
        C * A * rateE ((d : ℝ) - 1 - s) N * Real.log N ^ r := by
  obtain ⟨C, hC0, N₀, hC⟩ := lem_lattice_rate_local hd hL hK s
  set ρ := 2 * π / L * √d / 2 with hρ_def
  have hρ : 0 ≤ ρ := by positivity
  set κ := K₀ - 2 * ρ
  have hκ : 0 < κ := by simp only [κ]; linarith
  set c₀ := 1 + |Real.log κ| + 2 * ρ
  set Bw := (1 + c₀) ^ r
  have hBw : 0 ≤ Bw := Real.rpow_nonneg (by positivity) _
  refine ⟨C * (1 + |s|) * Bw, by positivity, max N₀ (Real.exp 1), fun N hN φ A hA hφ => ?_⟩
  have hNe : Real.exp 1 ≤ N := le_trans (le_max_right _ _) hN
  have hN0 : 0 < N := lt_of_lt_of_le (Real.exp_pos 1) hNe
  have hlN : 0 ≤ Real.log N := Real.log_nonneg (le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hNe)
  set A' := A * Bw * Real.log N ^ r
  have hA' : 0 ≤ A' := by positivity
  -- the weight on the relevant range
  have hw : ∀ ω : Freq d, κ ≤ ‖ω‖ → ‖ω‖ ≤ N + 2 * ρ →
      A * (1 + |Real.log (‖ω‖ / N)|) ^ r ≤ A' := by
    intro ω h1 h2
    have h := one_add_abs_log_div_le hκ (by positivity : 0 ≤ 2 * ρ) hNe h1 h2
    have : (1 + |Real.log (‖ω‖ / N)|) ^ r ≤ Bw * Real.log N ^ r := by
      rw [← Real.mul_rpow (by positivity) hlN]
      exact Real.rpow_le_rpow (by positivity) h hr
    calc A * (1 + |Real.log (‖ω‖ / N)|) ^ r ≤ A * (Bw * Real.log N ^ r) := by gcongr
      _ = A' := by simp only [A']; ring
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hb : ∀ ω : Freq (n + 1), κ ≤ ‖ω‖ → ‖ω‖ ≤ N + 2 * ρ →
      DifferentiableAt ℝ φ ω ∧ |φ ω| ≤ A' ∧ ‖fderiv ℝ φ ω‖ ≤ A' * ‖ω‖⁻¹ := by
    intro ω h1 h2
    obtain ⟨hd', hs⟩ := hφ ω h1
    have hw' := hw ω h1 h2
    have hω0 : 0 < ‖ω‖ := hκ.trans_le h1
    have := abs_nonneg (φ ω)
    have := norm_nonneg (fderiv ℝ φ ω)
    refine ⟨hd', by nlinarith, ?_⟩
    rw [← div_eq_mul_inv, le_div_iff₀ hω0]
    nlinarith
  have hne : ∀ ω : Freq (n + 1), κ ≤ ‖ω‖ → ω ≠ 0 := by
    rintro ω h rfl; rw [norm_zero] at h; linarith
  have h := hC N (le_trans (le_max_left _ _) hN) (fun x => ‖x‖ ^ (-s) * φ x) ((1 + |s|) * A')
    (by positivity)
    (fun ω hω => ((contDiffAt_norm ℝ (hne ω hω) (n := 1)).differentiableAt one_ne_zero |>.rpow_const
      (Or.inl (norm_ne_zero_iff.2 (hne ω hω)))).mul (hφ ω hω).1)
    fun ω hω1 hω2 => by
      obtain ⟨h1, h2, h3⟩ := hb ω hω1 hω2
      obtain ⟨-, hder⟩ := fderiv_rpow_mul_le (s := s) (hne ω hω1) h1 h2 h3
      refine ⟨?_, hder⟩
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      have := Real.rpow_nonneg (norm_nonneg ω) (-s)
      have : |φ ω| ≤ (1 + |s|) * A' := le_trans h2 (le_mul_of_one_le_left hA' (by linarith [abs_nonneg s]))
      calc ‖ω‖ ^ (-s) * |φ ω| ≤ ‖ω‖ ^ (-s) * ((1 + |s|) * A') := by gcongr
        _ = _ := by ring
  calc _ ≤ C * ((1 + |s|) * A') * rateE (((n + 1 : ℕ) : ℝ) - 1 - s) N := h
    _ = _ := by simp only [A']; ring

end GaussianLean
