import Mathlib
import GaussianLean.Tapers.AliasedWindows

/-!
# Integrating a log-weighted decaying density against a periodic, localized window

Let `L(ω) = 1 + log(1+|ω|)`. This file extends `integral_abs_mul_window_le` (`Tapers.AliasedWindows`) to densities with
logarithmic weights, `|g(ω)| ≤ A(1+|ω|)^{-s}L(ω)^r`:

* `one_add_log_le_mul_bracket`: `L(ω) ≤ L(κ)(1+|ω-κ|)` (Peetre for the logarithm);
* `one_add_log_pow_le_rpow`: `L^r ≤ C_{r,δ}(1+|ω|)^δ` for every `δ > 0`;
* `integrable_bracket_log`: `(1+|ω|)^{-t}L(ω)^r` is integrable for `t > d`;
* `integral_abs_mul_window_le_log`: `∫|g||T(ω-k)|² ≤ ACI ∑_p (1+|-k+κp|)^{-s}L(-k+κp)^r` when
  `|T|² ≤ C P_{κ,M}`, `M - s - r > d`;
* `tsum_peaks_log_le`: for `|k| ≤ cπ/h`, `0 < c ≤ 1`, `d < s₀ ≤ s ≤ s₁`, the peak sum is
  `≤ (1+|k|)^{-s}L(k)^r + Z h^s (1 + log(1+3π/h))^r` with `Z` independent of `h`, `k`, `s`.
-/

open MeasureTheory Real
open scoped ENNReal

namespace GaussianLean

variable {d : ℕ}

/-- **Peetre for the logarithm**: `1 + log(1+|ω|) ≤ (1 + log(1+|κ|))(1+|ω-κ|)`. -/
lemma one_add_log_le_mul_bracket (ω κ : Freq d) :
    1 + Real.log (1 + ‖ω‖) ≤ (1 + Real.log (1 + ‖κ‖)) * (1 + ‖ω - κ‖) := by
  have h1 : 1 + ‖ω‖ ≤ (1 + ‖κ‖) * (1 + ‖ω - κ‖) := by
    have := norm_le_norm_add_norm_sub' ω κ
    nlinarith [norm_nonneg κ, norm_nonneg (ω - κ)]
  have hl : Real.log (1 + ‖ω‖) ≤ Real.log (1 + ‖κ‖) + ‖ω - κ‖ := by
    calc Real.log (1 + ‖ω‖) ≤ Real.log ((1 + ‖κ‖) * (1 + ‖ω - κ‖)) :=
          Real.log_le_log (by positivity) h1
      _ = Real.log (1 + ‖κ‖) + Real.log (1 + ‖ω - κ‖) := Real.log_mul (by positivity) (by positivity)
      _ ≤ _ := by
          have := Real.log_le_sub_one_of_pos (show 0 < 1 + ‖ω - κ‖ by positivity)
          linarith
  have hL : 0 ≤ Real.log (1 + ‖κ‖) := Real.log_nonneg (by linarith [norm_nonneg κ])
  nlinarith [norm_nonneg (ω - κ)]

lemma one_le_one_add_log_one_add {x : ℝ} (hx : 0 ≤ x) : 1 ≤ 1 + Real.log (1 + x) := by
  have : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith)
  linarith

/-- `(1 + log(1+x))^r ≤ (1 + (r+1)/δ)^r (1+x)^δ` for `x ≥ 0`, `δ > 0`. -/
lemma one_add_log_pow_le_rpow {x δ : ℝ} (hx : 0 ≤ x) (hδ : 0 < δ) (r : ℕ) :
    (1 + Real.log (1 + x)) ^ r ≤ (1 + (r + 1) / δ) ^ r * (1 + x) ^ δ := by
  set ε := δ / (r + 1) with hεdef
  have hε : 0 < ε := by positivity
  have hx1 : 1 ≤ 1 + x := by linarith
  have h1 : 1 ≤ (1 + x) ^ ε := Real.one_le_rpow hx1 hε.le
  have hlog : Real.log (1 + x) ≤ (1 + x) ^ ε / ε := Real.log_le_rpow_div (by linarith) hε
  have hinv : 1 / ε = (r + 1) / δ := by rw [hεdef]; field_simp
  have hL : 1 + Real.log (1 + x) ≤ (1 + (r + 1) / δ) * (1 + x) ^ ε := by
    rw [← hinv]
    have : (1 + x) ^ ε / ε = 1 / ε * (1 + x) ^ ε := by ring
    nlinarith
  have hL0 : 0 ≤ 1 + Real.log (1 + x) := le_trans zero_le_one (one_le_one_add_log_one_add hx)
  calc (1 + Real.log (1 + x)) ^ r ≤ ((1 + (r + 1) / δ) * (1 + x) ^ ε) ^ r := pow_le_pow_left₀ hL0 hL r
    _ = (1 + (r + 1) / δ) ^ r * (1 + x) ^ (ε * r) := by
        rw [mul_pow, ← Real.rpow_natCast ((1 + x) ^ ε), ← Real.rpow_mul (by linarith)]
    _ ≤ (1 + (r + 1) / δ) ^ r * (1 + x) ^ δ := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 ?_) (by positivity)
        rw [hεdef, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith

/-- `(1+|ω|)^{-t}(1 + log(1+|ω|))^r ≤ C(1+|ω|)^{-(t-δ)}`. -/
lemma bracket_log_le {t δ : ℝ} (hδ : 0 < δ) (r : ℕ) (ω : Freq d) :
    (1 + ‖ω‖) ^ (-t) * (1 + Real.log (1 + ‖ω‖)) ^ r ≤
      (1 + (r + 1) / δ) ^ r * (1 + ‖ω‖) ^ (-(t - δ)) := by
  have h := one_add_log_pow_le_rpow (norm_nonneg ω) hδ r
  have hp : 0 < 1 + ‖ω‖ := by positivity
  calc (1 + ‖ω‖) ^ (-t) * (1 + Real.log (1 + ‖ω‖)) ^ r
      ≤ (1 + ‖ω‖) ^ (-t) * ((1 + (r + 1) / δ) ^ r * (1 + ‖ω‖) ^ δ) :=
        mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hp.le _)
    _ = (1 + (r + 1) / δ) ^ r * ((1 + ‖ω‖) ^ (-t) * (1 + ‖ω‖) ^ δ) := by ring
    _ = (1 + (r + 1) / δ) ^ r * (1 + ‖ω‖) ^ (-(t - δ)) := by
        rw [← Real.rpow_add hp]; ring_nf

lemma continuous_bracket_log (t : ℝ) (r : ℕ) :
    Continuous fun ω : Freq d => (1 + ‖ω‖) ^ (-t) * (1 + Real.log (1 + ‖ω‖)) ^ r := by
  have c1 : Continuous fun ω : Freq d => 1 + ‖ω‖ := continuous_const.add continuous_norm
  refine (c1.rpow_const fun ω => Or.inl (by positivity)).mul ?_
  exact (continuous_const.add (c1.log fun ω => by positivity)).pow r

/-- `(1+|ω|)^{-t}(1 + log(1+|ω|))^r` is integrable for `t > d`. -/
theorem integrable_bracket_log {t : ℝ} (ht : (d : ℝ) < t) (r : ℕ) :
    Integrable fun ω : Freq d => (1 + ‖ω‖) ^ (-t) * (1 + Real.log (1 + ‖ω‖)) ^ r := by
  set δ := (t - d) / 2
  have hδ : 0 < δ := by simp only [δ]; linarith
  have hI := (integrable_bracket (d := d) (r := t - δ) (by simp only [δ]; linarith)).const_mul
    ((1 + (r + 1) / δ) ^ r)
  refine hI.mono' (continuous_bracket_log t r).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
    (pow_nonneg (le_trans zero_le_one (one_le_one_add_log_one_add (norm_nonneg ω))) r))]
  exact bracket_log_le hδ r ω

/-- `∑_p (1+|y+κp|)^{-M}(1 + log(1+|y+κp|))^r` converges for `M > d`. -/
theorem summable_shift_bracket_log {κ M : ℝ} (hκ : 0 < κ) (hM : (d : ℝ) < M) (r : ℕ) (y : Freq d) :
    Summable fun p : Fin d → ℤ =>
      (1 + ‖y + latticePt d κ p‖) ^ (-M) * (1 + Real.log (1 + ‖y + latticePt d κ p‖)) ^ r := by
  set δ := (M - d) / 2
  have hδ : 0 < δ := by simp only [δ]; linarith
  have hS := (summable_shift_bracket (d := d) hκ (M := M - δ) (by simp only [δ]; linarith) y).mul_left
    ((1 + (r + 1) / δ) ^ r)
  refine Summable.of_nonneg_of_le (fun p => mul_nonneg (Real.rpow_nonneg (by positivity) _)
    (pow_nonneg (le_trans zero_le_one (one_le_one_add_log_one_add (norm_nonneg _))) r)) (fun p => ?_) hS
  exact bracket_log_le hδ r _

/-- **Integral bound with a logarithmic weight** (Lemma `lem:alias` + Peetre for a periodic localized window):
`∫|g||T(ω-k)|² ≤ A C I_{M-s-r} ∑_p (1+|-k+κp|)^{-s}(1 + log(1+|-k+κp|))^r`. -/
theorem integral_abs_mul_window_le_log {g : Freq d → ℝ} {A s : ℝ} {r : ℕ} (hs : (d : ℝ) < s)
    (hgm : AEStronglyMeasurable g)
    (hgA : ∀ ω, |g ω| ≤ A * (1 + ‖ω‖) ^ (-s) * (1 + Real.log (1 + ‖ω‖)) ^ r)
    {T : Freq d → ℂ} (hTc : Continuous T) {C M κ : ℝ} (hκ : 0 < κ) (hM : s + r + d < M) (hC : 0 ≤ C)
    (hT : ∀ ξ, ‖T ξ‖ ^ 2 ≤ C * perWeight d κ M ξ) (k : Freq d) :
    ∫ ω, |g ω| * ‖T (ω - k)‖ ^ 2 ≤
      A * C * bracketInt d (M - s - r) * ∑' p : Fin d → ℤ,
        (1 + ‖-k + latticePt d κ p‖) ^ (-s) * (1 + Real.log (1 + ‖-k + latticePt d κ p‖)) ^ r := by
  have hs0 : 0 ≤ s := (Nat.cast_nonneg d).trans hs.le
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hMd : (d : ℝ) < M := by linarith
  have hMs : (d : ℝ) < M - s - r := by linarith
  have hA : 0 ≤ A := by
    have h0 := (abs_nonneg _).trans (hgA 0)
    rw [mul_assoc] at h0
    exact nonneg_of_mul_nonneg_left h0 (mul_pos (rpow_pos_of_pos (by positivity) _)
      (pow_pos (lt_of_lt_of_le zero_lt_one (one_le_one_add_log_one_add (norm_nonneg _))) r))
  have hI := bracketInt_nonneg (d := d) (M - s - r)
  set Lg : Freq d → ℝ := fun ω => 1 + Real.log (1 + ‖ω‖) with hLg
  have hLg1 : ∀ ω, 1 ≤ Lg ω := fun ω => one_le_one_add_log_one_add (norm_nonneg ω)
  have hsumk : Summable fun p : Fin d → ℤ =>
      (1 + ‖-k + latticePt d κ p‖) ^ (-s) * Lg (-k + latticePt d κ p) ^ r :=
    summable_shift_bracket_log hκ hs r (-k)
  set B := A * C * bracketInt d (M - s - r) * ∑' p : Fin d → ℤ,
        (1 + ‖-k + latticePt d κ p‖) ^ (-s) * Lg (-k + latticePt d κ p) ^ r
  have hB : 0 ≤ B := by
    have : 0 ≤ ∑' p : Fin d → ℤ, (1 + ‖-k + latticePt d κ p‖) ^ (-s) * Lg (-k + latticePt d κ p) ^ r :=
      tsum_nonneg fun p => mul_nonneg (rpow_nonneg (by positivity) _) (pow_nonneg (by linarith [hLg1 (-k + latticePt d κ p)]) _)
    positivity
  have hF : 0 ≤ᵐ[volume] fun ω => |g ω| * ‖T (ω - k)‖ ^ 2 :=
    Filter.Eventually.of_forall fun ω => by positivity
  have hmeasT : AEStronglyMeasurable (fun ω => ‖T (ω - k)‖ ^ 2) volume :=
    ((hTc.comp (continuous_id.sub continuous_const)).norm.pow 2).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae hF (hgm.norm.congr (Filter.Eventually.of_forall fun ω => by
    simp [Real.norm_eq_abs]) |>.mul hmeasT)]
  refine ENNReal.toReal_le_of_le_ofReal hB ?_
  set F : (Fin d → ℤ) → Freq d → ℝ := fun p ω =>
    A * C * ((1 + ‖ω‖) ^ (-s) * Lg ω ^ r * (1 + ‖ω - (k - latticePt d κ p)‖) ^ (-M))
  have hFnn : ∀ p ω, 0 ≤ F p ω := fun p ω => by
    simp only [F]
    exact mul_nonneg (mul_nonneg hA hC) (mul_nonneg (mul_nonneg (by positivity)
      (pow_nonneg (by linarith [hLg1 ω]) _)) (by positivity))
  have hFsum : ∀ ω, Summable fun p => F p ω := fun ω => by
    have := (summable_shift_bracket (d := d) hκ hMd (ω - k)).mul_left (A * C * ((1 + ‖ω‖) ^ (-s) * Lg ω ^ r))
    refine this.congr fun p => ?_
    simp only [F]
    rw [show ω - (k - latticePt d κ p) = ω - k + latticePt d κ p by abel]; ring
  have hpt : ∀ ω, |g ω| * ‖T (ω - k)‖ ^ 2 ≤ ∑' p, F p ω := by
    intro ω
    have h1 := hT (ω - k)
    have e : ∑' p, F p ω = A * (1 + ‖ω‖) ^ (-s) * Lg ω ^ r * (C * perWeight d κ M (ω - k)) := by
      simp only [F, perWeight, ← tsum_mul_left]
      refine tsum_congr fun p => ?_
      rw [show ω - (k - latticePt d κ p) = ω - k + latticePt d κ p by abel]; ring
    rw [e]
    exact mul_le_mul (hgA ω) h1 (by positivity) (mul_nonneg (mul_nonneg hA (by positivity))
      (pow_nonneg (by linarith [hLg1 ω]) _))
  have hmeasF : ∀ p, AEMeasurable (fun ω => ENNReal.ofReal (F p ω)) volume := fun p => by
    refine ENNReal.measurable_ofReal.comp_aemeasurable ?_
    refine Continuous.aemeasurable ?_
    have c1 := continuous_bracket_log (d := d) s r
    have c2 : Continuous fun ω : Freq d => (1 + ‖ω - (k - latticePt d κ p)‖) ^ (-M) :=
      Continuous.rpow_const (continuous_const.add (continuous_id.sub continuous_const).norm) fun ω =>
        Or.inl (ne_of_gt (lt_of_lt_of_le one_pos (le_add_of_nonneg_right (norm_nonneg _))))
    exact continuous_const.mul (c1.mul c2)
  -- the Peetre step with the logarithm
  have hpeakT : ∀ p : Fin d → ℤ, ∫⁻ ω, ENNReal.ofReal (F p ω) ≤
      ENNReal.ofReal (A * C * bracketInt d (M - s - r) *
        ((1 + ‖-k + latticePt d κ p‖) ^ (-s) * Lg (-k + latticePt d κ p) ^ r)) := by
    intro p
    set y := k - latticePt d κ p
    have hy : -k + latticePt d κ p = -y := by simp only [y]; abel
    have hint : Integrable (fun ω : Freq d => (1 + ‖y‖) ^ (-s) * Lg y ^ r * (1 + ‖ω - y‖) ^ (-(M - s - r))) :=
      ((integrable_bracket hMs).comp_sub_right y).const_mul _
    have hpt2 : ∀ ω, (1 + ‖ω‖) ^ (-s) * Lg ω ^ r * (1 + ‖ω - y‖) ^ (-M) ≤
        (1 + ‖y‖) ^ (-s) * Lg y ^ r * (1 + ‖ω - y‖) ^ (-(M - s - r)) := by
      intro ω
      have h1 := peetre_rpow_abs ω y s
      rw [abs_of_nonneg hs0] at h1
      have h2 : Lg ω ^ r ≤ Lg y ^ r * (1 + ‖ω - y‖) ^ r := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith [hLg1 ω]) (one_add_log_le_mul_bracket ω y) r
      have hq : 0 < 1 + ‖ω - y‖ := by positivity
      have e : (1 + ‖ω - y‖) ^ s * (1 + ‖ω - y‖) ^ (r : ℕ) * (1 + ‖ω - y‖) ^ (-M) =
          (1 + ‖ω - y‖) ^ (-(M - s - r)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hq, ← Real.rpow_add hq]; ring_nf
      have hLy : 0 ≤ Lg y ^ r := pow_nonneg (by linarith [hLg1 y]) _
      have hLω : 0 ≤ Lg ω ^ r := pow_nonneg (by linarith [hLg1 ω]) _
      calc (1 + ‖ω‖) ^ (-s) * Lg ω ^ r * (1 + ‖ω - y‖) ^ (-M)
          ≤ ((1 + ‖ω - y‖) ^ s * (1 + ‖y‖) ^ (-s)) * (Lg y ^ r * (1 + ‖ω - y‖) ^ r) *
              (1 + ‖ω - y‖) ^ (-M) := by gcongr
        _ = (1 + ‖y‖) ^ (-s) * Lg y ^ r * ((1 + ‖ω - y‖) ^ s * (1 + ‖ω - y‖) ^ (r : ℕ) *
              (1 + ‖ω - y‖) ^ (-M)) := by ring
        _ = _ := by rw [e]
    have e : ∀ ω, ENNReal.ofReal (F p ω) = ENNReal.ofReal (A * C) *
        ENNReal.ofReal ((1 + ‖ω‖) ^ (-s) * Lg ω ^ r * (1 + ‖ω - y‖) ^ (-M)) := fun ω => by
      simp only [F]; rw [ENNReal.ofReal_mul (mul_nonneg hA hC)]
    simp_rw [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hb : ∫⁻ ω : Freq d, ENNReal.ofReal ((1 + ‖ω‖) ^ (-s) * Lg ω ^ r * (1 + ‖ω - y‖) ^ (-M)) ≤
        ENNReal.ofReal ((1 + ‖y‖) ^ (-s) * Lg y ^ r * bracketInt d (M - s - r)) := by
      calc ∫⁻ ω : Freq d, ENNReal.ofReal ((1 + ‖ω‖) ^ (-s) * Lg ω ^ r * (1 + ‖ω - y‖) ^ (-M))
          ≤ ∫⁻ ω : Freq d, ENNReal.ofReal ((1 + ‖y‖) ^ (-s) * Lg y ^ r * (1 + ‖ω - y‖) ^ (-(M - s - r))) :=
            lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (hpt2 ω)
        _ = ENNReal.ofReal (∫ ω : Freq d, (1 + ‖y‖) ^ (-s) * Lg y ^ r * (1 + ‖ω - y‖) ^ (-(M - s - r))) :=
            (ofReal_integral_eq_lintegral_ofReal hint
              (Filter.Eventually.of_forall fun ω => mul_nonneg (mul_nonneg (by positivity)
                (pow_nonneg (by linarith [hLg1 y]) _)) (by positivity))).symm
        _ = ENNReal.ofReal ((1 + ‖y‖) ^ (-s) * Lg y ^ r * bracketInt d (M - s - r)) := by
            rw [integral_const_mul, bracketInt,
              integral_sub_right_eq_self (fun η : Freq d => (1 + ‖η‖) ^ (-(M - s - r))) y]
    calc ENNReal.ofReal (A * C) * ∫⁻ ω, ENNReal.ofReal ((1 + ‖ω‖) ^ (-s) * Lg ω ^ r * (1 + ‖ω - y‖) ^ (-M))
        ≤ ENNReal.ofReal (A * C) * ENNReal.ofReal ((1 + ‖y‖) ^ (-s) * Lg y ^ r * bracketInt d (M - s - r)) := by
          gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_mul (mul_nonneg hA hC), hy, norm_neg]
          congr 1
          simp only [Lg, norm_neg]
          ring
  have hsumP : Summable fun p : Fin d → ℤ =>
      A * C * bracketInt d (M - s - r) * ((1 + ‖-k + latticePt d κ p‖) ^ (-s) * Lg (-k + latticePt d κ p) ^ r) :=
    hsumk.mul_left _
  calc ∫⁻ ω, ENNReal.ofReal (|g ω| * ‖T (ω - k)‖ ^ 2)
      ≤ ∫⁻ ω, ∑' p, ENNReal.ofReal (F p ω) := lintegral_mono fun ω => by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun p => hFnn p ω) (hFsum ω)]
        exact ENNReal.ofReal_le_ofReal (hpt ω)
    _ = ∑' p, ∫⁻ ω, ENNReal.ofReal (F p ω) := lintegral_tsum hmeasF
    _ ≤ ∑' p : Fin d → ℤ, ENNReal.ofReal (A * C * bracketInt d (M - s - r) *
          ((1 + ‖-k + latticePt d κ p‖) ^ (-s) * Lg (-k + latticePt d κ p) ^ r)) :=
        tsum_le_tsum hpeakT
    _ = ENNReal.ofReal (∑' p : Fin d → ℤ, A * C * bracketInt d (M - s - r) *
          ((1 + ‖-k + latticePt d κ p‖) ^ (-s) * Lg (-k + latticePt d κ p) ^ r)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun p => mul_nonneg (by positivity)
          (mul_nonneg (by positivity) (pow_nonneg (by linarith [hLg1 (-k + latticePt d κ p)]) _))) hsumP).symm
    _ = ENNReal.ofReal B := by rw [tsum_mul_left]

/-- The lattice constant with a logarithmic weight, `Z_{t,r} = ∑_{p ∈ ℤ^d} |p|^{-t}(1 + log(1+|p|))^r`. -/
noncomputable def latticeZetaLog (d : ℕ) (t : ℝ) (r : ℕ) : ℝ :=
  ∑' p : Fin d → ℤ, ‖latticePt d 1 p‖ ^ (-t) * (1 + Real.log (1 + ‖latticePt d 1 p‖)) ^ r

lemma summable_latticeZetaLog {t : ℝ} (ht : (d : ℝ) < t) (r : ℕ) :
    Summable fun p : Fin d → ℤ => ‖latticePt d 1 p‖ ^ (-t) * (1 + Real.log (1 + ‖latticePt d 1 p‖)) ^ r := by
  set δ := (t - d) / 2
  have hδ : 0 < δ := by simp only [δ]; linarith
  have hS := (summable_lattice_rpow_all (d := d) one_pos (r := -(t - δ)) (by simp only [δ]; linarith)).mul_left
    ((1 + (r + 1) / δ) ^ r * 2 ^ δ)
  refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    (pow_nonneg (le_trans zero_le_one (one_le_one_add_log_one_add (norm_nonneg _))) r)) (fun p => ?_) hS
  by_cases hp : p = 0
  · subst hp
    have h0 : latticePt d 1 (0 : Fin d → ℤ) = 0 := by ext i; simp [latticePt]
    have htδ : 0 < t - δ := by simp only [δ]; linarith
    have ht0 : 0 < t := by linarith
    rw [h0, norm_zero, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith), zero_mul, mul_zero]
  · have hp1 := one_le_norm_latticePt hp
    set x := ‖latticePt d 1 p‖
    have hx0 : 0 < x := by linarith
    have h1 := one_add_log_pow_le_rpow hx0.le hδ r
    have h2 : (1 + x) ^ δ ≤ 2 ^ δ * x ^ δ := by
      rw [← Real.mul_rpow (by norm_num) hx0.le]
      exact Real.rpow_le_rpow (by linarith) (by linarith) hδ.le
    have e : x ^ (-t) * x ^ δ = x ^ (-(t - δ)) := by rw [← Real.rpow_add hx0]; ring_nf
    calc x ^ (-t) * (1 + Real.log (1 + x)) ^ r ≤ x ^ (-t) * ((1 + (r + 1) / δ) ^ r * (2 ^ δ * x ^ δ)) := by
          gcongr; exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = (1 + (r + 1) / δ) ^ r * 2 ^ δ * (x ^ (-t) * x ^ δ) := by ring
      _ = _ := by rw [e]

lemma latticeZetaLog_nonneg (t : ℝ) (r : ℕ) : 0 ≤ latticeZetaLog d t r :=
  tsum_nonneg fun p => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    (pow_nonneg (le_trans zero_le_one (one_le_one_add_log_one_add (norm_nonneg _))) r)

/-- `1 + log(1 + ab) ≤ (1 + log(1+a))(1 + log(1+b))` type bound used for alias peaks. -/
lemma one_add_log_mul_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1 + Real.log (1 + a * b) ≤ (1 + Real.log (1 + a)) * (1 + Real.log (1 + b)) := by
  have h1 : 1 + a * b ≤ (1 + a) * (1 + b) := by nlinarith
  have hl : Real.log (1 + a * b) ≤ Real.log (1 + a) + Real.log (1 + b) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) h1
  have la : 0 ≤ Real.log (1 + a) := Real.log_nonneg (by linarith)
  have lb : 0 ≤ Real.log (1 + b) := Real.log_nonneg (by linarith)
  nlinarith

/-- **The peak sum with a logarithmic weight**: for `|k| ≤ cπ/h`, `0 < c ≤ 1`, `0 < h ≤ (2-c)π` and
`d < s₀ ≤ s ≤ s₁`,
`∑_p (1+|k+κp|)^{-s}L(k+κp)^r ≤ (1+|k|)^{-s}L(k)^r + Z h^s (1 + log(1 + 3π/h))^r`, `κ = 2π/h`, with
`Z = max(((2-c)π)^{-s₀}, ((2-c)π)^{-s₁}) Z_{s₀,r}`. -/
theorem tsum_peaks_log_le {s s₀ s₁ c h : ℝ} (hs₀ : (d : ℝ) < s₀) (hs0 : s₀ ≤ s) (hs1 : s ≤ s₁) (r : ℕ)
    (hc0 : 0 < c) (hc : c ≤ 1) (hh : 0 < h) (hh2 : h ≤ (2 - c) * π)
    {k : Freq d} (hk : ‖k‖ ≤ c * π / h) :
    ∑' p : Fin d → ℤ, (1 + ‖k + latticePt d (2 * π / h) p‖) ^ (-s) *
        (1 + Real.log (1 + ‖k + latticePt d (2 * π / h) p‖)) ^ r ≤
      (1 + ‖k‖) ^ (-s) * (1 + Real.log (1 + ‖k‖)) ^ r +
        max (((2 - c) * π) ^ (-s₀)) (((2 - c) * π) ^ (-s₁)) * latticeZetaLog d s₀ r * h ^ s *
          (1 + Real.log (1 + 3 * π / h)) ^ r := by
  classical
  have hs : (d : ℝ) < s := lt_of_lt_of_le hs₀ hs0
  have hκ : 0 < 2 * π / h := by positivity
  have h2c : 0 < (2 - c) * π := mul_pos (by linarith) Real.pi_pos
  set F : (Fin d → ℤ) → ℝ := fun p => (1 + ‖k + latticePt d (2 * π / h) p‖) ^ (-s) *
    (1 + Real.log (1 + ‖k + latticePt d (2 * π / h) p‖)) ^ r
  have hF : Summable F := summable_shift_bracket_log hκ hs r k
  set Lh := 1 + Real.log (1 + 3 * π / h)
  have hLh : 1 ≤ Lh := one_le_one_add_log_one_add (by positivity)
  set Mx := max (((2 - c) * π) ^ (-s₀)) (((2 - c) * π) ^ (-s₁))
  have hMx : 0 ≤ Mx := le_trans (Real.rpow_nonneg h2c.le _) (le_max_left _ _)
  have hZS := summable_latticeZetaLog (d := d) hs₀ r
  -- bound on the terms `p ≠ 0`
  have hterm : ∀ p : Fin d → ℤ, (if p = 0 then 0 else F p) ≤
      Mx * h ^ s * Lh ^ r * (‖latticePt d 1 p‖ ^ (-s₀) * (1 + Real.log (1 + ‖latticePt d 1 p‖)) ^ r) := by
    intro p
    by_cases hp : p = 0
    · simp only [hp, ↓reduceIte]
      have h0 : latticePt d 1 (0 : Fin d → ℤ) = 0 := by ext i; simp [latticePt]
      have : (0:ℝ) < s₀ := lt_of_le_of_lt (Nat.cast_nonneg d) hs₀
      rw [h0, norm_zero, Real.zero_rpow (by linarith), zero_mul, mul_zero]
    · simp only [hp, ↓reduceIte, F]
      have hp1 := one_le_norm_latticePt hp
      set q := ‖latticePt d 1 p‖
      have hsep := sep_ball (c' := c) hh hk hp
      set ρ := ‖k + latticePt d (2 * π / h) p‖
      have hlow : (2 - c) * π * q / h ≤ ρ := hsep
      have hlow0 : 0 < (2 - c) * π * q / h := by positivity
      -- upper bound `ρ ≤ (3π/h) q`
      have hup : ρ ≤ 3 * π / h * q := by
        have hnorm : ‖latticePt d (2 * π / h) p‖ = 2 * π / h * q := by
          rw [latticePt_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hκ]
        have := norm_add_le k (latticePt d (2 * π / h) p)
        rw [hnorm] at this
        have hk' : ‖k‖ ≤ π / h * q := by
          refine hk.trans ?_
          rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hh]
          nlinarith [Real.pi_pos]
        have : 3 * π / h * q = π / h * q + 2 * π / h * q := by ring
        linarith
      have h1 : (1 + ρ) ^ (-s) ≤ ((2 - c) * π) ^ (-s) * q ^ (-s) * h ^ s := by
        calc (1 + ρ) ^ (-s) ≤ ((2 - c) * π * q / h) ^ (-s) :=
              Real.rpow_le_rpow_of_nonpos hlow0 (by linarith) (by linarith)
          _ = ((2 - c) * π) ^ (-s) * q ^ (-s) * h ^ s := by
              rw [Real.div_rpow (by positivity) hh.le, Real.mul_rpow h2c.le (by linarith),
                Real.rpow_neg hh.le s]
              field_simp
      have h2 : ((2 - c) * π) ^ (-s) ≤ Mx := by
        rcases le_or_gt 1 ((2 - c) * π) with h21 | h21
        · exact (Real.rpow_le_rpow_of_exponent_le h21 (by linarith)).trans (le_max_left _ _)
        · exact (Real.rpow_le_rpow_of_exponent_ge h2c h21.le (by linarith)).trans (le_max_right _ _)
      have h3 : q ^ (-s) ≤ q ^ (-s₀) := Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
      have h4 : 1 + Real.log (1 + ρ) ≤ Lh * (1 + Real.log (1 + q)) := by
        have := one_add_log_mul_le (a := 3 * π / h) (b := q) (by positivity) (by linarith)
        refine le_trans ?_ this
        have : Real.log (1 + ρ) ≤ Real.log (1 + 3 * π / h * q) :=
          Real.log_le_log (by positivity) (by linarith)
        linarith
      have hLρ : 0 ≤ 1 + Real.log (1 + ρ) := le_trans zero_le_one (one_le_one_add_log_one_add (norm_nonneg _))
      have h4r : (1 + Real.log (1 + ρ)) ^ r ≤ Lh ^ r * (1 + Real.log (1 + q)) ^ r := by
        rw [← mul_pow]; exact pow_le_pow_left₀ hLρ h4 r
      have hq0 : 0 ≤ q ^ (-s) := Real.rpow_nonneg (by linarith) _
      have hhs : 0 ≤ h ^ s := Real.rpow_nonneg hh.le _
      have hLL : 0 ≤ Lh ^ r * (1 + Real.log (1 + q)) ^ r := mul_nonneg (pow_nonneg (by linarith) _)
        (pow_nonneg (le_trans zero_le_one (one_le_one_add_log_one_add (by linarith))) _)
      calc (1 + ρ) ^ (-s) * (1 + Real.log (1 + ρ)) ^ r
          ≤ (((2 - c) * π) ^ (-s) * q ^ (-s) * h ^ s) * (Lh ^ r * (1 + Real.log (1 + q)) ^ r) := by
            gcongr
        _ ≤ (Mx * q ^ (-s₀) * h ^ s) * (Lh ^ r * (1 + Real.log (1 + q)) ^ r) := by
            gcongr
        _ = _ := by ring
  have hsumT : Summable fun p : Fin d → ℤ => if p = 0 then 0 else F p := by
    refine hF.of_norm_bounded (g := F) fun p => ?_
    by_cases hp : p = 0
    · simp only [hp, ↓reduceIte, norm_zero]
      exact mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (pow_nonneg (le_trans zero_le_one (one_le_one_add_log_one_add (norm_nonneg _))) r)
    · simp only [hp, ↓reduceIte, Real.norm_eq_abs]
      exact le_of_eq (abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (pow_nonneg (le_trans zero_le_one (one_le_one_add_log_one_add (norm_nonneg _))) r)))
  have hsplit : ∑' p, F p = F 0 + ∑' p, (if p = 0 then 0 else F p) := hF.tsum_eq_add_tsum_ite 0
  have hF0 : F 0 = (1 + ‖k‖) ^ (-s) * (1 + Real.log (1 + ‖k‖)) ^ r := by
    simp only [F]
    have : latticePt d (2 * π / h) (0 : Fin d → ℤ) = 0 := by ext i; simp [latticePt]
    rw [this, add_zero]
  rw [hsplit, hF0]
  refine add_le_add le_rfl ?_
  calc ∑' p, (if p = 0 then 0 else F p) ≤ ∑' p : Fin d → ℤ, Mx * h ^ s * Lh ^ r *
        (‖latticePt d 1 p‖ ^ (-s₀) * (1 + Real.log (1 + ‖latticePt d 1 p‖)) ^ r) :=
        hsumT.tsum_le_tsum hterm (hZS.mul_left _)
    _ = Mx * latticeZetaLog d s₀ r * h ^ s * Lh ^ r := by
        rw [tsum_mul_left]; unfold latticeZetaLog; ring

end GaussianLean
