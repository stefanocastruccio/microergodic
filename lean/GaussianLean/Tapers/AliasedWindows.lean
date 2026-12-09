import Mathlib
import GaussianLean.Fourier.Aliasing
import GaussianLean.Lattice.Peetre
import GaussianLean.Fourier.SchurBessel

/-!
# Integrating a decaying density against a periodic, localized window
(paper: Section `app:grid`, "Regressors and remainder": "`ϱ^h_k = O(|k|^{-γ_{J+1}})`, by
Lemma `lem:alias` with `s = 2β+γ_{J+1}`, together with Lemma `lem:peetre` on `Q_k'` and item 2 off `Q_k'`";
the same estimate gives (C1) for the numerators `B^h_j(k)`)

Let `|g(ω)| ≤ A(1+|ω|)^{-s}`, `s > d`, and let `T` be a window whose square is dominated by the periodized
weight `P_{κ,M}(ξ) = ∑_p (1+|ξ+κp|)^{-M}`, `κ = 2π/h`, `M > s + d` (this is the decay of Lemma `lem:disctaper`
in `dist_h`). Then for `|k| ≤ cπ/h`, `c < 2`, `h ≤ (2-c)π`:
`∫ |g(ω)| |T(ω-k)|² dω ≤ A C I_{M-s} {(1+|k|)^{-s} + ((2-c)π)^{-s} S_s h^s}` (`integral_abs_mul_window_le`).
Peetre moves the density to the peaks `k - κp` of the window, and the peaks with `p ≠ 0` are the alias tail of
Lemma `lem:alias` (`alias_tail_le`, `sep_ball`).
-/

open MeasureTheory Real
open scoped ENNReal

namespace GaussianLean

variable {d : ℕ}

/-- The periodized weight `P_{κ,M}(ξ) = ∑_p (1+|ξ+κp|)^{-M}`. -/
noncomputable def perWeight (d : ℕ) (κ M : ℝ) (ξ : Freq d) : ℝ :=
  ∑' p : Fin d → ℤ, (1 + ‖ξ + latticePt d κ p‖) ^ (-M)

lemma latticePt_neg' (a : ℝ) (p : Fin d → ℤ) : latticePt d a (-p) = -latticePt d a p := by
  ext i; simp [latticePt]

lemma finrank_freq : (Module.finrank ℝ (Freq d) : ℝ) = d := by
  rw [finrank_euclideanSpace_fin]

/-- `∫ (1+|η|)^{-r} < ∞` for `r > d`. -/
lemma integrable_bracket {r : ℝ} (hr : (d : ℝ) < r) :
    Integrable (fun η : Freq d => (1 + ‖η‖) ^ (-r)) :=
  integrable_one_add_norm (by rw [finrank_freq]; exact hr)

/-- `I_r = ∫(1+|η|)^{-r}`. -/
noncomputable def bracketInt (d : ℕ) (r : ℝ) : ℝ := ∫ η : Freq d, (1 + ‖η‖) ^ (-r)

lemma bracketInt_nonneg (r : ℝ) : 0 ≤ bracketInt d r :=
  integral_nonneg fun η => rpow_nonneg (by positivity) _

/-- **Peetre step**: `∫⁻ (1+|ω|)^{-s}(1+|ω-y|)^{-M} ≤ (1+|y|)^{-s} I_{M-s}` for `s ≥ 0`, `M - s > d`. -/
theorem lintegral_bracket_mul_le {s M : ℝ} (hs : 0 ≤ s) (hM : (d : ℝ) < M - s) (y : Freq d) :
    ∫⁻ ω : Freq d, ENNReal.ofReal ((1 + ‖ω‖) ^ (-s) * (1 + ‖ω - y‖) ^ (-M)) ≤
      ENNReal.ofReal ((1 + ‖y‖) ^ (-s) * bracketInt d (M - s)) := by
  have hpt : ∀ ω : Freq d, (1 + ‖ω‖) ^ (-s) * (1 + ‖ω - y‖) ^ (-M) ≤
      (1 + ‖y‖) ^ (-s) * (1 + ‖ω - y‖) ^ (-(M - s)) := by
    intro ω
    have h1 := peetre_rpow_abs ω y s
    rw [abs_of_nonneg hs] at h1
    have h2 : (1 + ‖ω - y‖) ^ s * (1 + ‖ω - y‖) ^ (-M) = (1 + ‖ω - y‖) ^ (-(M - s)) := by
      rw [← rpow_add (by positivity)]; ring_nf
    calc (1 + ‖ω‖) ^ (-s) * (1 + ‖ω - y‖) ^ (-M)
        ≤ (1 + ‖ω - y‖) ^ s * (1 + ‖y‖) ^ (-s) * (1 + ‖ω - y‖) ^ (-M) :=
          mul_le_mul_of_nonneg_right h1 (rpow_nonneg (by positivity) _)
      _ = (1 + ‖y‖) ^ (-s) * ((1 + ‖ω - y‖) ^ s * (1 + ‖ω - y‖) ^ (-M)) := by ring
      _ = _ := by rw [h2]
  have hint : Integrable (fun ω : Freq d => (1 + ‖y‖) ^ (-s) * (1 + ‖ω - y‖) ^ (-(M - s))) :=
    ((integrable_bracket hM).comp_sub_right y).const_mul _
  calc ∫⁻ ω : Freq d, ENNReal.ofReal ((1 + ‖ω‖) ^ (-s) * (1 + ‖ω - y‖) ^ (-M))
      ≤ ∫⁻ ω : Freq d, ENNReal.ofReal ((1 + ‖y‖) ^ (-s) * (1 + ‖ω - y‖) ^ (-(M - s))) :=
        lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (hpt ω)
    _ = ENNReal.ofReal (∫ ω : Freq d, (1 + ‖y‖) ^ (-s) * (1 + ‖ω - y‖) ^ (-(M - s))) :=
        (ofReal_integral_eq_lintegral_ofReal hint
          (Filter.Eventually.of_forall fun ω => by positivity)).symm
    _ = ENNReal.ofReal ((1 + ‖y‖) ^ (-s) * bracketInt d (M - s)) := by
        rw [integral_const_mul, bracketInt,
          integral_sub_right_eq_self (fun η : Freq d => (1 + ‖η‖) ^ (-(M - s))) y]

/-- `∑_p (1+|y+κp|)^{-M}` converges for `M > d`, `κ > 0`. -/
theorem summable_shift_bracket {κ M : ℝ} (hκ : 0 < κ) (hM : (d : ℝ) < M) (y : Freq d) :
    Summable fun p : Fin d → ℤ => (1 + ‖y + latticePt d κ p‖) ^ (-M) := by
  have hM0 : 0 ≤ M := le_trans (Nat.cast_nonneg d) hM.le
  have hS : Summable fun p : Fin d → ℤ => (1 + ‖latticePt d κ p‖) ^ (-M) :=
    summable_one_add_norm_lattice hκ hM
  refine Summable.of_nonneg_of_le (fun p => rpow_nonneg (by positivity) _) (fun p => ?_)
    (hS.mul_left ((1 + ‖y‖) ^ M))
  have := peetre_rpow_abs (y + latticePt d κ p) (latticePt d κ p) M
  rw [abs_of_nonneg hM0, add_sub_cancel_right] at this
  exact this

/-- **The peak sum**: `∑_p (1+|k+κp|)^{-s} ≤ (1+|k|)^{-s} + ((2-c)π)^{-s} S_s h^s` on `|k| ≤ cπ/h`. -/
theorem tsum_peaks_le {s c h : ℝ} (hs : (d : ℝ) < s) (hc : c < 2) (hh : 0 < h) (hh2 : h ≤ (2 - c) * π)
    {k : Freq d} (hk : ‖k‖ ≤ c * π / h) :
    Summable (fun p : Fin d → ℤ => (1 + ‖k + latticePt d (2 * π / h) p‖) ^ (-s)) ∧
    ∑' p : Fin d → ℤ, (1 + ‖k + latticePt d (2 * π / h) p‖) ^ (-s) ≤
      (1 + ‖k‖) ^ (-s) + ((2 - c) * π) ^ (-s) * latticeZeta d s * h ^ s := by
  have hs0 : 0 < s := lt_of_le_of_lt (Nat.cast_nonneg d) hs
  have hκ : 0 < (2 - c) * π := mul_pos (by linarith) pi_pos
  have hφ : ∀ ξ : Freq d, 1 ≤ ‖ξ‖ → ‖(1 + ‖ξ‖) ^ (-s)‖ ≤ 1 * ‖ξ‖ ^ (-s) := by
    intro ξ hξ
    rw [Real.norm_of_nonneg (rpow_nonneg (by positivity) _), one_mul]
    exact rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
  obtain ⟨hsum, hbound⟩ := alias_tail_le (E := ℝ) hs zero_le_one hφ hκ hh hh2 k
    (fun p hp => sep_ball hh hk hp)
  have hsum' : Summable (fun p : Fin d → ℤ => (1 + ‖k + latticePt d (2 * π / h) p‖) ^ (-s)) :=
    summable_shift_bracket (by positivity) hs k
  refine ⟨hsum', ?_⟩
  have hsplit := periodization_split (fun ξ : Freq d => (1 + ‖ξ‖) ^ (-s)) h k hsum
  rw [hsplit]
  refine add_le_add le_rfl ((le_abs_self _).trans ?_)
  rw [← Real.norm_eq_abs]
  simpa using hbound

/-- **Integral bound** (Lemma `lem:alias` + Peetre for a periodic localized window). -/
theorem integral_abs_mul_window_le {g : Freq d → ℝ} {A s : ℝ} (hs : (d : ℝ) < s)
    (hgm : AEStronglyMeasurable g) (hgA : ∀ ω, |g ω| ≤ A * (1 + ‖ω‖) ^ (-s))
    {T : Freq d → ℂ} (hTc : Continuous T) {C M h c : ℝ} (hM : s + d < M) (hC : 0 ≤ C)
    (hT : ∀ ξ, ‖T ξ‖ ^ 2 ≤ C * perWeight d (2 * π / h) M ξ) (hh : 0 < h) (hc : c < 2)
    (hh2 : h ≤ (2 - c) * π) {k : Freq d} (hk : ‖k‖ ≤ c * π / h) :
    ∫ ω, |g ω| * ‖T (ω - k)‖ ^ 2 ≤
      A * C * bracketInt d (M - s) * ((1 + ‖k‖) ^ (-s) + ((2 - c) * π) ^ (-s) * latticeZeta d s * h ^ s) := by
  have hs0 : 0 ≤ s := (Nat.cast_nonneg d).trans hs.le
  have hMd : (d : ℝ) < M := by linarith
  have hMs : (d : ℝ) < M - s := by linarith
  have hA : 0 ≤ A := by
    have := (abs_nonneg _).trans (hgA 0)
    exact nonneg_of_mul_nonneg_left this (rpow_pos_of_pos (by positivity) _)
  set κ := 2 * π / h with hκdef
  have hκ : 0 < κ := by positivity
  obtain ⟨hsumk, hpeak⟩ := tsum_peaks_le (k := -k) hs hc hh hh2 (by rwa [norm_neg])
  set B := A * C * bracketInt d (M - s) *
    ((1 + ‖k‖) ^ (-s) + ((2 - c) * π) ^ (-s) * latticeZeta d s * h ^ s)
  have hI := bracketInt_nonneg (d := d) (M - s)
  have hB : 0 ≤ B := by
    have : 0 ≤ (1 + ‖k‖) ^ (-s) + ((2 - c) * π) ^ (-s) * latticeZeta d s * h ^ s := by
      have h1 : 0 ≤ ∑' p : Fin d → ℤ, (1 + ‖-k + latticePt d (2 * π / h) p‖) ^ (-s) :=
        tsum_nonneg fun p => rpow_nonneg (by positivity) _
      rw [norm_neg] at hpeak; linarith
    positivity
  have hF : 0 ≤ᵐ[volume] fun ω => |g ω| * ‖T (ω - k)‖ ^ 2 :=
    Filter.Eventually.of_forall fun ω => by positivity
  have hmeasT : AEStronglyMeasurable (fun ω => ‖T (ω - k)‖ ^ 2) volume :=
    ((hTc.comp (continuous_id.sub continuous_const)).norm.pow 2).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae hF (hgm.norm.congr (Filter.Eventually.of_forall fun ω => by
    simp [Real.norm_eq_abs]) |>.mul hmeasT)]
  refine ENNReal.toReal_le_of_le_ofReal hB ?_
  -- the terms of the periodized weight
  set F : (Fin d → ℤ) → Freq d → ℝ := fun p ω =>
    A * C * ((1 + ‖ω‖) ^ (-s) * (1 + ‖ω - (k - latticePt d κ p)‖) ^ (-M))
  have hFnn : ∀ p ω, 0 ≤ F p ω := fun p ω => by
    simp only [F]; exact mul_nonneg (mul_nonneg hA hC) (by positivity)
  have hFsum : ∀ ω, Summable fun p => F p ω := fun ω => by
    have := (summable_shift_bracket (d := d) hκ hMd (ω - k)).mul_left (A * C * (1 + ‖ω‖) ^ (-s))
    refine this.congr fun p => ?_
    simp only [F]
    rw [show ω - (k - latticePt d κ p) = ω - k + latticePt d κ p by abel]; ring
  have hpt : ∀ ω, |g ω| * ‖T (ω - k)‖ ^ 2 ≤ ∑' p, F p ω := by
    intro ω
    have h1 := hT (ω - k)
    have e : ∑' p, F p ω = A * (1 + ‖ω‖) ^ (-s) * (C * perWeight d κ M (ω - k)) := by
      simp only [F, perWeight, ← tsum_mul_left]
      refine tsum_congr fun p => ?_
      rw [show ω - (k - latticePt d κ p) = ω - k + latticePt d κ p by abel]; ring
    rw [e]
    exact mul_le_mul (hgA ω) h1 (by positivity) (by positivity)
  have hmeasF : ∀ p, AEMeasurable (fun ω => ENNReal.ofReal (F p ω)) volume := fun p => by
    refine ENNReal.measurable_ofReal.comp_aemeasurable ?_
    refine Continuous.aemeasurable ?_
    have c1 : Continuous fun ω : Freq d => (1 + ‖ω‖) ^ (-s) :=
      Continuous.rpow_const (continuous_const.add continuous_norm) fun ω =>
        Or.inl (ne_of_gt (lt_of_lt_of_le one_pos (le_add_of_nonneg_right (norm_nonneg ω))))
    have c2 : Continuous fun ω : Freq d => (1 + ‖ω - (k - latticePt d κ p)‖) ^ (-M) :=
      Continuous.rpow_const (continuous_const.add (continuous_id.sub continuous_const).norm) fun ω =>
        Or.inl (ne_of_gt (lt_of_lt_of_le one_pos (le_add_of_nonneg_right (norm_nonneg _))))
    exact continuous_const.mul (c1.mul c2)
  have hpeakT : ∀ p : Fin d → ℤ, ∫⁻ ω, ENNReal.ofReal (F p ω) ≤
      ENNReal.ofReal (A * C * bracketInt d (M - s) * (1 + ‖-k + latticePt d κ p‖) ^ (-s)) := by
    intro p
    have e : ∀ ω, ENNReal.ofReal (F p ω) = ENNReal.ofReal (A * C) *
        ENNReal.ofReal ((1 + ‖ω‖) ^ (-s) * (1 + ‖ω - (k - latticePt d κ p)‖) ^ (-M)) := fun ω => by
      simp only [F]; rw [ENNReal.ofReal_mul (mul_nonneg hA hC)]
    simp_rw [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hb := lintegral_bracket_mul_le hs0 hMs (k - latticePt d κ p)
    calc ENNReal.ofReal (A * C) * ∫⁻ ω, ENNReal.ofReal ((1 + ‖ω‖) ^ (-s) *
          (1 + ‖ω - (k - latticePt d κ p)‖) ^ (-M))
        ≤ ENNReal.ofReal (A * C) * ENNReal.ofReal ((1 + ‖k - latticePt d κ p‖) ^ (-s) *
            bracketInt d (M - s)) := by gcongr
      _ = _ := by
        rw [← ENNReal.ofReal_mul (mul_nonneg hA hC),
          show -k + latticePt d κ p = -(k - latticePt d κ p) by abel, norm_neg]
        ring_nf
  have hsumP : Summable fun p : Fin d → ℤ =>
      A * C * bracketInt d (M - s) * (1 + ‖-k + latticePt d κ p‖) ^ (-s) :=
    hsumk.mul_left _
  calc ∫⁻ ω, ENNReal.ofReal (|g ω| * ‖T (ω - k)‖ ^ 2)
      ≤ ∫⁻ ω, ∑' p, ENNReal.ofReal (F p ω) := lintegral_mono fun ω => by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun p => hFnn p ω) (hFsum ω)]
        exact ENNReal.ofReal_le_ofReal (hpt ω)
    _ = ∑' p, ∫⁻ ω, ENNReal.ofReal (F p ω) := lintegral_tsum hmeasF
    _ ≤ ∑' p : Fin d → ℤ, ENNReal.ofReal
          (A * C * bracketInt d (M - s) * (1 + ‖-k + latticePt d κ p‖) ^ (-s)) :=
        tsum_le_tsum hpeakT
    _ = ENNReal.ofReal (∑' p : Fin d → ℤ,
          A * C * bracketInt d (M - s) * (1 + ‖-k + latticePt d κ p‖) ^ (-s)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun p => by positivity) hsumP).symm
    _ ≤ ENNReal.ofReal B := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [tsum_mul_left]
        rw [norm_neg] at hpeak
        exact mul_le_mul_of_nonneg_left hpeak (by positivity)

end GaussianLean
