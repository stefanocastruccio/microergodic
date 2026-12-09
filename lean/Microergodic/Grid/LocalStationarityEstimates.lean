import Mathlib
import Microergodic.Grid.WindowCell

/-!
# Uniform local stationarity on the grid: the analytic estimates
(paper: Section `app:grid`, Lemma `lem:disctaper`, Lemma `lem:alias`, "Uniform versions of Lemmas
`lem:loc`–`lem:locstat`", items 1–4; Lemma `lem:locstat`)

Let `κ = 2π/h`, `Q_0 = [-κ/2, κ/2)^d` and `T = T_N` the grid window (`κ`-periodic). For a density `F`,
`F_h = ∑_p F(· + κp)` (`perSum`). The covariance of two gridded coefficients is a cell integral
`Σ(x, x+m) = ∫_{Q_0} F_h(x+η) T(η) conj T(η-m) dη`, and the local stationarity rests on

* `cell_pair_le`: `‖∫_{Q_0} G‖ ≤ B K (1+|m|)^{-(A-q)}` whenever `|G(η)| ≤ B(1+|η|)^q |T(η)||T(η-m)|` on `Q_0`, for
  `|m| ≤ 2cπ/h` (Lemma `lem:disctaper` in summed form, the cell bound `|T(η)| ≲ (1+|η|)^{-A}`, Peetre, and the peak sum
  of Lemma `lem:alias`);
* `perSum_slow`: `|F_h(x+u) - F_h(x)| ≤ K(1+|u|)^{s+1} F_h(x) (1+|x|)^{-1}` for `K₀ ≤ |x| ≤ cπ/h` and **all** `u`, when
  `F ≍ (1+|ω|)^{-s}` and `|∇F(ω)| ≤ C|ω|^{-s-1}` for `|ω| > R` (the symbol bounds of Lemma `lem:alias` for `F_h`, proved
  termwise by the mean value theorem; the paper's split at `r_h` is the case distinction `|u| ≤ |x|/2`);
* `perSum_le_bracket`, `le_perSum`: `F(x) ≤ F_h(x) ≤ C(1+|x|)^{-s}` on `|x| ≤ cπ/h`.
-/

open MeasureTheory Filter GaussianLean Set Complex
open scoped Real Topology ComplexConjugate RealInnerProductSpace ENNReal

namespace GaussianLean

variable {d : ℕ}

/-- The cell bound in norm form: `|T(η)| ≤ √(C K_M) (1+|η|)^{-M/2}` on `Q_0`. -/
lemma norm_T_cell_le (hd : 0 < d) {T : Freq d → ℂ} {C M h : ℝ} (hM : (d : ℝ) < M) (hC : 0 ≤ C)
    (hT : ∀ ξ, ‖T ξ‖ ^ 2 ≤ C * perWeight d (2 * π / h) M ξ) (hh : 0 < h) (hhd : h ≤ π / √d) (hh1 : h ≤ 1)
    {η : Freq d} (hη : η ∈ latticeCell d (2 * π / h) 0) :
    ‖T η‖ ≤ Real.sqrt (C * (1 + (π / √d) ^ (-M) * latticeZeta d M * (1 + √d * π) ^ M)) *
      (1 + ‖η‖) ^ (-(M / 2)) := by
  have h1 := window_cell_le hd hM hC hT hh hhd hh1 hη
  have hK : 0 ≤ C * (1 + (π / √d) ^ (-M) * latticeZeta d M * (1 + √d * π) ^ M) := by
    refine mul_nonneg hC (add_nonneg zero_le_one (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (tsum_nonneg fun p => Real.rpow_nonneg (norm_nonneg _) _)) (Real.rpow_nonneg (by positivity) _)))
  have e : (1 + ‖η‖) ^ (-M) = ((1 + ‖η‖) ^ (-(M / 2))) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; ring_nf
  rw [e] at h1
  have hr : 0 ≤ (1 + ‖η‖) ^ (-(M / 2)) := Real.rpow_nonneg (by positivity) _
  calc ‖T η‖ = Real.sqrt (‖T η‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (C * (1 + (π / √d) ^ (-M) * latticeZeta d M * (1 + √d * π) ^ M) *
        ((1 + ‖η‖) ^ (-(M / 2))) ^ 2) := Real.sqrt_le_sqrt h1
    _ = _ := by rw [Real.sqrt_mul hK, Real.sqrt_sq hr]

/-- **Two windows over one cell.** If `|G(η)| ≤ B(1+|η|)^q |T(η)||T(η-m)|` on `Q_0`, `q > d`, `A - q > d`,
`|T|² ≤ C P_{2A}`, and `|m| ≤ 2cπ/h`, then `‖∫_{Q_0} G‖ ≤ B K (1+|m|)^{-(A-q)}` with `K` independent of `h`, `m`. -/
theorem cell_pair_le (hd : 0 < d) {T : Freq d → ℂ} {C A q h c : ℝ} (hq : (d : ℝ) < q) (hAq : (d : ℝ) < A - q)
    (hC : 0 ≤ C) (hT : ∀ ξ, ‖T ξ‖ ^ 2 ≤ C * perWeight d (2 * π / h) (2 * A) ξ) (hh : 0 < h)
    (hhd : h ≤ π / √d) (hh1 : h ≤ 1) (hc0 : 0 ≤ c) (hc : c < 1) (hh2 : h ≤ (2 - 2 * c) * π)
    {m : Freq d} (hm : ‖m‖ ≤ 2 * c * π / h) {G : Freq d → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hG : ∀ η ∈ latticeCell d (2 * π / h) 0, ‖G η‖ ≤ B * (1 + ‖η‖) ^ q * (‖T η‖ * ‖T (η - m)‖)) :
    ‖∫ η in latticeCell d (2 * π / h) 0, G η‖ ≤
      B * (Real.sqrt (C * (1 + (π / √d) ^ (-(2 * A)) * latticeZeta d (2 * A) * (1 + √d * π) ^ (2 * A))) *
        Real.sqrt C * bracketInt d q * (1 + ((2 - 2 * c) * π) ^ (-(A - q)) * latticeZeta d (A - q) *
          (1 + 2 * c * π) ^ (A - q))) * (1 + ‖m‖) ^ (-(A - q)) := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hA : (d : ℝ) < A := by linarith
  set κ := 2 * π / h with hκdef
  have hκ : 0 < κ := by positivity
  set Q := latticeCell d κ 0
  set K1 := Real.sqrt (C * (1 + (π / √d) ^ (-(2 * A)) * latticeZeta d (2 * A) * (1 + √d * π) ^ (2 * A)))
  set s := A - q
  have hs0 : 0 ≤ s := by linarith
  have hK1 : 0 ≤ K1 := Real.sqrt_nonneg _
  have hT1 : ∀ η ∈ Q, ‖T η‖ ≤ K1 * (1 + ‖η‖) ^ (-A) := fun η hη => by
    have := norm_T_cell_le hd (by linarith) hC hT hh hhd hh1 hη
    rwa [show 2 * A / 2 = A by ring] at this
  have hT2 : ∀ ξ, ‖T ξ‖ ≤ Real.sqrt C * perWeight d κ A ξ := norm_le_sqrt_perWeight hκ hA hC hT
  -- pointwise bound in `ℝ≥0∞`
  set br : Freq d → ℝ≥0∞ := fun η => ENNReal.ofReal ((1 + ‖η‖) ^ (-s))
  have hpt : ∀ η ∈ Q, ENNReal.ofReal ‖G η‖ ≤ ENNReal.ofReal (B * K1 * Real.sqrt C) * (br η * perW d κ A (η - m)) := by
    intro η hη
    have hpw : 0 ≤ perWeight d κ A (η - m) := tsum_nonneg fun p => Real.rpow_nonneg (by positivity) _
    have h1 : ‖G η‖ ≤ B * K1 * Real.sqrt C * ((1 + ‖η‖) ^ (-s) * perWeight d κ A (η - m)) := by
      refine (hG η hη).trans ?_
      have e : (1 + ‖η‖) ^ q * (1 + ‖η‖) ^ (-A) = (1 + ‖η‖) ^ (-s) := by
        rw [← Real.rpow_add (by positivity)]; simp only [s]; ring_nf
      calc B * (1 + ‖η‖) ^ q * (‖T η‖ * ‖T (η - m)‖)
          ≤ B * (1 + ‖η‖) ^ q * ((K1 * (1 + ‖η‖) ^ (-A)) * (Real.sqrt C * perWeight d κ A (η - m))) := by
            gcongr
            · exact hT1 η hη
            · exact hT2 _
        _ = B * K1 * Real.sqrt C * (((1 + ‖η‖) ^ q * (1 + ‖η‖) ^ (-A)) * perWeight d κ A (η - m)) := by ring
        _ = _ := by rw [e]
    refine (ENNReal.ofReal_le_ofReal h1).trans (le_of_eq ?_)
    simp only [br]
    rw [perW_eq_ofReal hκ hA, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  have hmeas : Measurable fun η => ENNReal.ofReal (B * K1 * Real.sqrt C) * (br η * perW d κ A (η - m)) := by
    refine measurable_const.mul ((ENNReal.measurable_ofReal.comp (Continuous.rpow_const
      (continuous_const.add continuous_norm) fun ω => Or.inl (ne_of_gt (lt_of_lt_of_le one_pos
        (le_add_of_nonneg_right (norm_nonneg _))))).measurable).mul (measurable_perW κ A m))
  have hbr := lintegral_bracket_perW_le (κ := κ) (a := A) (s := s) hs0 (by simp only [s]; linarith) m
  rw [show A - s = q by simp only [s]; ring] at hbr
  -- the peak sum at `-m`
  have hm' : ‖-m‖ ≤ (2 * c) * π / h := by rw [norm_neg]; linarith
  obtain ⟨hsum, hpk⟩ := tsum_peaks_le (k := -m) (s := s) (c := 2 * c) hAq (by linarith) hh hh2 hm'
  rw [norm_neg] at hpk
  set Z := ((2 - 2 * c) * π) ^ (-s) * latticeZeta d s
  have hZ : 0 ≤ Z := mul_nonneg (Real.rpow_nonneg (by nlinarith [Real.pi_pos]) _)
    (tsum_nonneg fun p => Real.rpow_nonneg (norm_nonneg _) _)
  have hr : 1 + ‖m‖ ≤ (1 + 2 * c * π) / h := by
    rw [le_div_iff₀ hh]
    rw [le_div_iff₀ hh] at hm
    nlinarith [norm_nonneg m]
  have hhs := Microergodic.rpow_le_of_le_div hh (by positivity) (by positivity) hr hs0
  have hpk' : ∑' p : Fin d → ℤ, (1 + ‖-m + latticePt d κ p‖) ^ (-s) ≤ (1 + Z * (1 + 2 * c * π) ^ s) *
      (1 + ‖m‖) ^ (-s) := by
    refine hpk.trans ?_
    have := mul_le_mul_of_nonneg_left hhs hZ
    simp only [Z] at this ⊢
    nlinarith [this]
  have hE : ∑' p : Fin d → ℤ, ENNReal.ofReal ((1 + ‖-m + latticePt d κ p‖) ^ (-s)) ≤
      ENNReal.ofReal ((1 + Z * (1 + 2 * c * π) ^ s) * (1 + ‖m‖) ^ (-s)) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun p => Real.rpow_nonneg (by positivity) _) hsum]
    exact ENNReal.ofReal_le_ofReal hpk'
  have hI : 0 ≤ bracketInt d q := bracketInt_nonneg _
  have hL : ∫⁻ η in Q, ENNReal.ofReal ‖G η‖ ≤
      ENNReal.ofReal (B * (K1 * Real.sqrt C * bracketInt d q * (1 + Z * (1 + 2 * c * π) ^ s)) *
        (1 + ‖m‖) ^ (-s)) := by
    calc ∫⁻ η in Q, ENNReal.ofReal ‖G η‖
        ≤ ∫⁻ η in Q, ENNReal.ofReal (B * K1 * Real.sqrt C) * (br η * perW d κ A (η - m)) :=
          setLIntegral_mono hmeas hpt
      _ ≤ ∫⁻ η, ENNReal.ofReal (B * K1 * Real.sqrt C) * (br η * perW d κ A (η - m)) :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (B * K1 * Real.sqrt C) * ∫⁻ η, br η * perW d κ A (η - m) :=
          lintegral_const_mul _ ((ENNReal.measurable_ofReal.comp (Continuous.rpow_const
            (continuous_const.add continuous_norm) fun ω => Or.inl (ne_of_gt (lt_of_lt_of_le one_pos
              (le_add_of_nonneg_right (norm_nonneg _))))).measurable).mul (measurable_perW κ A m))
      _ ≤ ENNReal.ofReal (B * K1 * Real.sqrt C) * (ENNReal.ofReal (bracketInt d q) *
            ENNReal.ofReal ((1 + Z * (1 + 2 * c * π) ^ s) * (1 + ‖m‖) ^ (-s))) := by
          gcongr
          exact hbr.trans (by gcongr)
      _ = _ := by
          rw [← ENNReal.ofReal_mul hI, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  refine (norm_integral_le_lintegral_norm _).trans ((ENNReal.toReal_le_of_le_ofReal (by positivity) hL).trans
    (le_of_eq ?_))
  simp only [Z, s, K1]

end GaussianLean
