import Mathlib
import GaussianLean.Tapers.AliasedWindows
import GaussianLean.PeriodogramRegression.TaperedQuadForms

/-!
# Smoothing a symbol with a logarithmic ratio weight against a periodic, localized window

For a window `T` with `|T|² ≤ C P_{κ,M}` (`κ = 2π/h`), a reference scale `X ≍ 1+|z|` with `hX ≤ b`, and a density
`|g(ω)| ≤ G(1+|ω|)^{-t}{1 + |log((1+|ω|)/X)|}`:

  `∫|g(ω)||T(ω-z)|² dω ≤ K G X^{-t}`  (`integral_window_ratio_le`),

with `K` independent of `h`, `z`, `X`, `g`, `G`. The logarithm is split as `|log r| ≤ (r^ε + r^{-ε})/ε`
(`abs_log_le_rpow_add`), and each power is handled by `integral_abs_mul_window_le` (Lemma `lem:alias` with Peetre):
the peak at `z` gives `(1+|z|)^{-τ} ≲ X^{-τ}` and the aliased peaks `h^τ ≲ X^{-τ}`. This is the form needed for the
logarithmic commutator `∂_βb + 2log|x| b = {-2log(|ω|/|x|) + ℓ}b + …`, whose weight `log(|ω|/|x|)` is of size
`log(1/(h|x|))` at the aliased peaks.

Also: the smooth logarithm `Q(ω) = ½log(1+|ω|²)` (`logQ`): `C²`,
`|Q(ω) - log(1+|ω|)| ≤ log 2`, `0 ≤ Q(ω) - log|ω| ≤ ½|ω|^{-2}`.
-/

open MeasureTheory Real

namespace GaussianLean

variable {d : ℕ}

/-- `|log r| ≤ (r^ε + r^{-ε})/ε` for `r, ε > 0`. -/
lemma abs_log_le_rpow_add {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    |Real.log r| ≤ (r ^ ε + r ^ (-ε)) / ε := by
  rcases le_total 1 r with h | h
  · rw [abs_of_nonneg (Real.log_nonneg h)]
    have h1 := Real.log_le_rpow_div hr.le hε
    have : 0 ≤ r ^ (-ε) / ε := by positivity
    rw [add_div]; linarith
  · rw [abs_of_nonpos (Real.log_nonpos hr.le h), ← Real.log_inv]
    have h1 := Real.log_le_rpow_div (inv_pos.2 hr).le hε
    rw [Real.inv_rpow hr.le, ← Real.rpow_neg hr.le] at h1
    have : 0 ≤ r ^ ε / ε := by positivity
    rw [add_div]; linarith

/-- One power: `∫(1+|ω|)^{-τ}|T(ω-z)|² ≤ C I_{M-τ}(a^τ + Z_τ b^τ) X^{-τ}`. -/
lemma integral_window_pow_le {T : Freq d → ℂ} (hTc : Continuous T) {C M h c τ : ℝ} (hτ : (d : ℝ) < τ)
    (hM : τ + d < M) (hC : 0 ≤ C) (hT : ∀ ξ, ‖T ξ‖ ^ 2 ≤ C * perWeight d (2 * π / h) M ξ) (hh : 0 < h)
    (hc : c < 2) (hh2 : h ≤ (2 - c) * π) {z : Freq d} (hz : ‖z‖ ≤ c * π / h) {X a b : ℝ} (hX : 0 < X)
    (ha : 0 < a) (hb : 0 ≤ b) (hXz : X ≤ a * (1 + ‖z‖)) (hXh : h * X ≤ b) :
    ∫ ω, (1 + ‖ω‖) ^ (-τ) * ‖T (ω - z)‖ ^ 2 ≤
      C * bracketInt d (M - τ) * (a ^ τ + ((2 - c) * π) ^ (-τ) * latticeZeta d τ * b ^ τ) * X ^ (-τ) := by
  have hτ0 : 0 ≤ τ := (Nat.cast_nonneg d).trans hτ.le
  have key := integral_abs_mul_window_le (g := fun ω : Freq d => (1 + ‖ω‖) ^ (-τ)) (A := 1) hτ
    (integrable_bracket (d := d) hτ).aestronglyMeasurable
    (fun ω => by rw [abs_of_nonneg (by positivity), one_mul]) hTc hM hC hT hh hc hh2 hz
  have e : ∫ ω, |(1 + ‖ω‖) ^ (-τ)| * ‖T (ω - z)‖ ^ 2 = ∫ ω, (1 + ‖ω‖) ^ (-τ) * ‖T (ω - z)‖ ^ 2 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only
    rw [abs_of_nonneg (by positivity)]
  rw [e] at key
  have hz1 : 0 < 1 + ‖z‖ := by positivity
  have b1 : (1 + ‖z‖) ^ (-τ) ≤ a ^ τ * X ^ (-τ) := by
    have h1 : X / a ≤ 1 + ‖z‖ := by rw [div_le_iff₀ ha]; linarith
    calc (1 + ‖z‖) ^ (-τ) ≤ (X / a) ^ (-τ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
      _ = a ^ τ * X ^ (-τ) := by
          rw [Real.div_rpow hX.le ha.le, Real.rpow_neg ha.le, div_eq_mul_inv, inv_inv, mul_comm]
  have b2 : h ^ τ ≤ b ^ τ * X ^ (-τ) := by
    have h1 : h ≤ b / X := by rw [le_div_iff₀ hX]; exact hXh
    calc h ^ τ ≤ (b / X) ^ τ := Real.rpow_le_rpow hh.le h1 hτ0
      _ = b ^ τ * X ^ (-τ) := by
          rw [Real.div_rpow hb hX.le, Real.rpow_neg hX.le, div_eq_mul_inv]
  have hZ : 0 ≤ ((2 - c) * π) ^ (-τ) * latticeZeta d τ := mul_nonneg
    (Real.rpow_nonneg (mul_pos (by linarith) Real.pi_pos).le _)
    (tsum_nonneg fun p => Real.rpow_nonneg (norm_nonneg _) _)
  have hI := bracketInt_nonneg (d := d) (M - τ)
  refine key.trans ?_
  rw [one_mul]
  calc C * bracketInt d (M - τ) * ((1 + ‖z‖) ^ (-τ) + ((2 - c) * π) ^ (-τ) * latticeZeta d τ * h ^ τ)
      ≤ C * bracketInt d (M - τ) * (a ^ τ * X ^ (-τ) +
          ((2 - c) * π) ^ (-τ) * latticeZeta d τ * (b ^ τ * X ^ (-τ))) := by
        gcongr
    _ = _ := by ring

/-- The constant of `integral_window_pow_le`. -/
noncomputable def winConst (d : ℕ) (C M c τ a b : ℝ) : ℝ :=
  C * bracketInt d (M - τ) * (a ^ τ + ((2 - c) * π) ^ (-τ) * latticeZeta d τ * b ^ τ)

lemma winConst_nonneg {C M c τ a b : ℝ} (hC : 0 ≤ C) (hc : c < 2) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ winConst d C M c τ a b := by
  have hZ : 0 ≤ ((2 - c) * π) ^ (-τ) * latticeZeta d τ := mul_nonneg
    (Real.rpow_nonneg (mul_pos (by linarith) Real.pi_pos).le _)
    (tsum_nonneg fun p => Real.rpow_nonneg (norm_nonneg _) _)
  have hI := bracketInt_nonneg (d := d) (M - τ)
  unfold winConst
  have : 0 ≤ a ^ τ := Real.rpow_nonneg ha _
  have : 0 ≤ b ^ τ := Real.rpow_nonneg hb _
  positivity

/-- **Window bound with a logarithmic ratio weight**: `|g(ω)| ≤ G(1+|ω|)^{-t}{1+|log((1+|ω|)/X)|}` gives
`∫|g(ω)||T(ω-z)|² ≤ K G X^{-t}` for `X ≤ a(1+|z|)`, `hX ≤ b`, `|z| ≤ cπ/h`, with `K` independent of `h, z, X, g, G`. -/
theorem integral_window_ratio_le {C M c t ε a b : ℝ} (hC : 0 ≤ C) (hc : c < 2) (hε : 0 < ε)
    (htε : (d : ℝ) < t - ε) (hM : t + ε + d < M) (ha : 0 < a) (hb : 0 ≤ b) :
    ∃ K, 0 ≤ K ∧ ∀ (T : Freq d → ℂ), Continuous T → ∀ (BT : ℝ), (∀ ξ, ‖T ξ‖ ^ 2 ≤ BT) →
      ∀ (h : ℝ), (∀ ξ, ‖T ξ‖ ^ 2 ≤ C * perWeight d (2 * π / h) M ξ) → 0 < h → h ≤ (2 - c) * π →
      ∀ (z : Freq d), ‖z‖ ≤ c * π / h → ∀ (X : ℝ), 0 < X → X ≤ a * (1 + ‖z‖) → h * X ≤ b →
      ∀ (g : Freq d → ℝ) (G : ℝ), AEStronglyMeasurable g volume →
      (∀ ω, |g ω| ≤ G * (1 + ‖ω‖) ^ (-t) * (1 + |Real.log ((1 + ‖ω‖) / X)|)) →
      ∫ ω, |g ω| * ‖T (ω - z)‖ ^ 2 ≤ K * G * X ^ (-t) := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  set K1 := winConst d C M c t a b
  set K2 := winConst d C M c (t - ε) a b
  set K3 := winConst d C M c (t + ε) a b
  have hK1 := winConst_nonneg (d := d) (M := M) (τ := t) hC hc ha.le hb
  have hK2 := winConst_nonneg (d := d) (M := M) (τ := t - ε) hC hc ha.le hb
  have hK3 := winConst_nonneg (d := d) (M := M) (τ := t + ε) hC hc ha.le hb
  refine ⟨K1 + K2 / ε + K3 / ε, by positivity, fun T hTc BT hTb h hT hh hh2 z hz X hX hXz hXh g G hgm hg => ?_⟩
  have hG : 0 ≤ G := by
    have h1 := (abs_nonneg _).trans (hg 0)
    have h2 : 0 < (1 + ‖(0 : Freq d)‖) ^ (-t) * (1 + |Real.log ((1 + ‖(0 : Freq d)‖) / X)|) := by positivity
    rw [mul_assoc] at h1
    exact nonneg_of_mul_nonneg_left h1 h2
  set W : Freq d → ℝ := fun ω => ‖T (ω - z)‖ ^ 2
  have hWc : Continuous W := (hTc.comp (continuous_id.sub continuous_const)).norm.pow 2
  have hWb : ∀ ω, |W ω| ≤ BT := fun ω => by rw [abs_of_nonneg (by positivity)]; exact hTb _
  have hint : ∀ τ : ℝ, (d : ℝ) < τ → Integrable fun ω => (1 + ‖ω‖) ^ (-τ) * W ω := fun τ hτ =>
    integrable_mul_of_continuous_bdd (integrable_bracket hτ) hWc hWb
  have i1 := hint t (by linarith)
  have i2 := hint (t - ε) htε
  have i3 := hint (t + ε) (by linarith)
  have p1 := integral_window_pow_le (τ := t) hTc (by linarith) (by linarith) hC hT hh hc hh2 hz hX ha hb hXz hXh
  have p2 := integral_window_pow_le (τ := t - ε) hTc htε (by linarith) hC hT hh hc hh2 hz hX ha hb hXz hXh
  have p3 := integral_window_pow_le (τ := t + ε) hTc (by linarith) (by linarith) hC hT hh hc hh2 hz hX ha hb hXz hXh
  -- the pointwise majorant
  set maj : Freq d → ℝ := fun ω => G * ((1 + ‖ω‖) ^ (-t) * W ω + X ^ (-ε) / ε * ((1 + ‖ω‖) ^ (-(t - ε)) * W ω) +
    X ^ ε / ε * ((1 + ‖ω‖) ^ (-(t + ε)) * W ω))
  have hmaj : ∀ ω, |g ω| * W ω ≤ maj ω := by
    intro ω
    have hω : 0 < 1 + ‖ω‖ := by positivity
    have hr : 0 < (1 + ‖ω‖) / X := div_pos hω hX
    have hl := abs_log_le_rpow_add hr hε
    have e1 : ((1 + ‖ω‖) / X) ^ ε = (1 + ‖ω‖) ^ ε * X ^ (-ε) := by
      rw [Real.div_rpow hω.le hX.le, Real.rpow_neg hX.le, div_eq_mul_inv]
    have e2 : ((1 + ‖ω‖) / X) ^ (-ε) = (1 + ‖ω‖) ^ (-ε) * X ^ ε := by
      rw [Real.div_rpow hω.le hX.le, Real.rpow_neg hω.le, Real.rpow_neg hX.le, div_eq_mul_inv, inv_inv]
    have f1 : (1 + ‖ω‖) ^ (-t) * (1 + ‖ω‖) ^ ε = (1 + ‖ω‖) ^ (-(t - ε)) := by
      rw [← Real.rpow_add hω]; ring_nf
    have f2 : (1 + ‖ω‖) ^ (-t) * (1 + ‖ω‖) ^ (-ε) = (1 + ‖ω‖) ^ (-(t + ε)) := by
      rw [← Real.rpow_add hω]; ring_nf
    have hW0 : 0 ≤ W ω := by positivity
    have hpt : (1 + ‖ω‖) ^ (-t) * (1 + |Real.log ((1 + ‖ω‖) / X)|) ≤
        (1 + ‖ω‖) ^ (-t) + X ^ (-ε) / ε * (1 + ‖ω‖) ^ (-(t - ε)) + X ^ ε / ε * (1 + ‖ω‖) ^ (-(t + ε)) := by
      have h0 : 0 ≤ (1 + ‖ω‖) ^ (-t) := by positivity
      calc (1 + ‖ω‖) ^ (-t) * (1 + |Real.log ((1 + ‖ω‖) / X)|)
          ≤ (1 + ‖ω‖) ^ (-t) * (1 + (((1 + ‖ω‖) / X) ^ ε + ((1 + ‖ω‖) / X) ^ (-ε)) / ε) := by gcongr
        _ = (1 + ‖ω‖) ^ (-t) + X ^ (-ε) / ε * ((1 + ‖ω‖) ^ (-t) * (1 + ‖ω‖) ^ ε) +
            X ^ ε / ε * ((1 + ‖ω‖) ^ (-t) * (1 + ‖ω‖) ^ (-ε)) := by
            rw [e1, e2]; field_simp; ring
        _ = _ := by rw [f1, f2]
    calc |g ω| * W ω ≤ (G * (1 + ‖ω‖) ^ (-t) * (1 + |Real.log ((1 + ‖ω‖) / X)|)) * W ω :=
          mul_le_mul_of_nonneg_right (hg ω) hW0
      _ = G * ((1 + ‖ω‖) ^ (-t) * (1 + |Real.log ((1 + ‖ω‖) / X)|)) * W ω := by ring
      _ ≤ G * ((1 + ‖ω‖) ^ (-t) + X ^ (-ε) / ε * (1 + ‖ω‖) ^ (-(t - ε)) +
            X ^ ε / ε * (1 + ‖ω‖) ^ (-(t + ε))) * W ω := by gcongr
      _ = maj ω := by simp only [maj]; ring
  have imaj : Integrable maj := ((i1.add (i2.const_mul _)).add (i3.const_mul _)).const_mul G
  have hle := integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => by positivity) imaj
    (Filter.Eventually.of_forall hmaj)
  refine hle.trans ?_
  simp only [maj]
  have i12 : Integrable fun ω => (1 + ‖ω‖) ^ (-t) * W ω + X ^ (-ε) / ε * ((1 + ‖ω‖) ^ (-(t - ε)) * W ω) :=
    i1.add (i2.const_mul _)
  have eI : ∫ ω, ((1 + ‖ω‖) ^ (-t) * W ω + X ^ (-ε) / ε * ((1 + ‖ω‖) ^ (-(t - ε)) * W ω) +
      X ^ ε / ε * ((1 + ‖ω‖) ^ (-(t + ε)) * W ω)) = (∫ ω, (1 + ‖ω‖) ^ (-t) * W ω) +
      X ^ (-ε) / ε * (∫ ω, (1 + ‖ω‖) ^ (-(t - ε)) * W ω) +
      X ^ ε / ε * (∫ ω, (1 + ‖ω‖) ^ (-(t + ε)) * W ω) := by
    rw [integral_add i12 (i3.const_mul _), integral_add i1 (i2.const_mul _),
      integral_const_mul, integral_const_mul]
  rw [integral_const_mul, eI]
  have hXe : 0 < X ^ ε := Real.rpow_pos_of_pos hX _
  have hXe' : 0 < X ^ (-ε) := Real.rpow_pos_of_pos hX _
  have q2 : X ^ (-ε) * X ^ (-(t - ε)) = X ^ (-t) := by rw [← Real.rpow_add hX]; ring_nf
  have q3 : X ^ ε * X ^ (-(t + ε)) = X ^ (-t) := by rw [← Real.rpow_add hX]; ring_nf
  have hXt : 0 ≤ X ^ (-t) := (Real.rpow_pos_of_pos hX _).le
  calc G * ((∫ ω, (1 + ‖ω‖) ^ (-t) * W ω) + X ^ (-ε) / ε * (∫ ω, (1 + ‖ω‖) ^ (-(t - ε)) * W ω) +
        X ^ ε / ε * (∫ ω, (1 + ‖ω‖) ^ (-(t + ε)) * W ω))
      ≤ G * (K1 * X ^ (-t) + X ^ (-ε) / ε * (K2 * X ^ (-(t - ε))) + X ^ ε / ε * (K3 * X ^ (-(t + ε)))) := by
        gcongr
        exacts [p1, p2, p3]
    _ = G * (K1 * X ^ (-t) + K2 / ε * (X ^ (-ε) * X ^ (-(t - ε))) + K3 / ε * (X ^ ε * X ^ (-(t + ε)))) := by
        ring
    _ = (K1 + K2 / ε + K3 / ε) * G * X ^ (-t) := by rw [q2, q3]; ring

/-! ### The smooth logarithm `Q(ω) = ½log(1+|ω|²)` -/

/-- `Q(ω) = ½log(1+|ω|²)`. -/
noncomputable def logQ (ω : Freq d) : ℝ := Real.log (1 + ‖ω‖ ^ 2) / 2

lemma contDiff_logQ : ContDiff ℝ 2 (logQ (d := d)) := by
  unfold logQ
  have h1 : ContDiff ℝ 2 (fun ω : Freq d => 1 + ‖ω‖ ^ 2) := contDiff_const.add (contDiff_norm_sq ℝ)
  exact (h1.log fun ω => by positivity).div_const 2

end GaussianLean
