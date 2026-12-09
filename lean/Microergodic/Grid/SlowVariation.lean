import Mathlib
import Microergodic.Grid.JetSmoothing

/-!
# The periodized density varies slowly (Lemma `lem:alias`, symbol bounds of `f_h`, uniform in `h`)
(paper: Section `app:grid`, Lemma `lem:alias` (derivative part) and "Uniform versions", items 2–3)

For `F ≍ (1+|ω|)^{-s}` (`s > d`) with `|∇F(ω)| ≤ C|ω|^{-s-1}` for `|ω| > R`, the periodization
`F_h = ∑_p F(· + 2πp/h)` satisfies, uniformly in small `h`, for `K₀ ≤ |x| ≤ cπ/h` (`c < 1`) and every `u`,

  `|F_h(x+u) - F_h(x)| ≤ K (1+|u|)^{s+1} F_h(x) (1+|x|)^{-1}`  (`perSum_slow`).

For `|u| ≤ |x|/2`, `|x| ≥ 2R+2`, this is the mean value theorem applied termwise (the segments `[x+κp, x+u+κp]` stay
in `{|ω| > R}`: for `p = 0` by `|u| ≤ |x|/2`, for `p ≠ 0` by the separation `sep_ball`), which gives
`|F_h(x+u) - F_h(x)| ≤ C|u|(|x|^{-s-1} + h^{s+1})`; otherwise `F_h` is bounded and `F_h(x) ≥ F(x) ≳ (1+|x|)^{-s}`.
Also `F(x) ≤ F_h(x) ≤ C(1+|x|)^{-s}` (`le_perSum`, `perSum_le_bracket`).
-/

open MeasureTheory Filter GaussianLean Set
open scoped Real Topology

namespace Microergodic

variable {d : ℕ}

lemma latticePt_zero' (a : ℝ) : latticePt d a 0 = 0 := by ext i; simp [latticePt]

/-- `F(x) ≤ F_h(x)` for `F ≥ 0`. -/
lemma le_perSum {F : Freq d → ℝ} (hF0 : ∀ ω, 0 ≤ F ω) {κ : ℝ} {x : Freq d}
    (hs : Summable fun p => F (x + latticePt d κ p)) : F x ≤ perSum F κ x := by
  have := hs.le_tsum 0 (fun p _ => hF0 _)
  simpa [perSum, latticePt_zero'] using this

/-- `F_h(x) ≤ C(1+|x|)^{-s}` on `|x| ≤ cπ/h`, `h ≤ min 1 ((2-c)π)`. -/
lemma perSum_le_bracket {F : Freq d → ℝ} {s c₂ c h : ℝ} (hs : (d : ℝ) < s) (hF0 : ∀ ω, 0 ≤ F ω)
    (hup : ∀ ω, F ω ≤ c₂ * (1 + ‖ω‖) ^ (-s)) (hc0 : 0 ≤ c) (hc : c < 2) (hh : 0 < h) (hh1 : h ≤ 1)
    (hh2 : h ≤ (2 - c) * π) {x : Freq d} (hx : ‖x‖ ≤ c * π / h) :
    perSum F (2 * π / h) x ≤ c₂ * (1 + ((2 - c) * π) ^ (-s) * latticeZeta d s * (1 + c * π) ^ s) *
      (1 + ‖x‖) ^ (-s) := by
  have hs0 : 0 ≤ s := (Nat.cast_nonneg d).trans hs.le
  have hc₂ : 0 ≤ c₂ := by
    have := (hF0 0).trans (hup 0)
    exact nonneg_of_mul_nonneg_left this (Real.rpow_pos_of_pos (by positivity) _)
  obtain ⟨hsum, hpk⟩ := tsum_peaks_le (k := x) hs hc hh hh2 hx
  have hsF : Summable fun p => F (x + latticePt d (2 * π / h) p) :=
    Summable.of_nonneg_of_le (fun p => hF0 _) (fun p => hup _) (hsum.mul_left c₂)
  have hr : 1 + ‖x‖ ≤ (1 + c * π) / h := by
    rw [le_div_iff₀ hh]; rw [le_div_iff₀ hh] at hx; nlinarith [norm_nonneg x]
  have hhs := rpow_le_of_le_div hh (by positivity) (by positivity) hr hs0
  have hZ : 0 ≤ ((2 - c) * π) ^ (-s) * latticeZeta d s := mul_nonneg
    (Real.rpow_nonneg (by nlinarith [Real.pi_pos]) _) (tsum_nonneg fun p => Real.rpow_nonneg (norm_nonneg _) _)
  calc perSum F (2 * π / h) x ≤ ∑' p : Fin d → ℤ, c₂ * (1 + ‖x + latticePt d (2 * π / h) p‖) ^ (-s) :=
        hsF.tsum_le_tsum (fun p => hup _) (hsum.mul_left c₂)
    _ = c₂ * ∑' p : Fin d → ℤ, (1 + ‖x + latticePt d (2 * π / h) p‖) ^ (-s) := tsum_mul_left
    _ ≤ c₂ * ((1 + ‖x‖) ^ (-s) + ((2 - c) * π) ^ (-s) * latticeZeta d s * h ^ s) :=
        mul_le_mul_of_nonneg_left hpk hc₂
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left hhs hZ
        rw [mul_assoc c₂]
        refine mul_le_mul_of_nonneg_left ?_ hc₂
        nlinarith

/-- **Mean value step on a segment**: `|F(z+u) - F(z)| ≤ C₁ ρ^{-(s+1)} |u|` when every point of `[z, z+u]` has norm
`≥ ρ > R`. -/
lemma abs_sub_le_of_seg {F : Freq d → ℝ} {s C₁ R ρ : ℝ} (hs : 0 ≤ s + 1) (hR : 0 ≤ R)
    (hFd : ∀ ω, R < ‖ω‖ → DifferentiableAt ℝ F ω)
    (hFg : ∀ ω, R < ‖ω‖ → ‖fderiv ℝ F ω‖ ≤ C₁ * ‖ω‖ ^ (-(s + 1))) (hC₁ : 0 ≤ C₁) (hRρ : R < ρ)
    {z u : Freq d} (hseg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ρ ≤ ‖z + t • u‖) :
    |F (z + u) - F z| ≤ C₁ * ρ ^ (-(s + 1)) * ‖u‖ := by
  have hρ : 0 < ρ := by linarith
  have hmem : ∀ w ∈ segment ℝ z (z + u), ρ ≤ ‖w‖ := by
    intro w hw
    rw [segment_eq_image'] at hw
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hw
    simpa [add_sub_cancel_left] using hseg t ht0 ht1
  have hd : ∀ w ∈ segment ℝ z (z + u), DifferentiableAt ℝ F w := fun w hw =>
    hFd w (lt_of_lt_of_le hRρ (hmem w hw))
  have hb : ∀ w ∈ segment ℝ z (z + u), ‖fderiv ℝ F w‖ ≤ C₁ * ρ ^ (-(s + 1)) := by
    intro w hw
    have hw' := hmem w hw
    refine (hFg w (lt_of_lt_of_le hRρ hw')).trans (mul_le_mul_of_nonneg_left ?_ hC₁)
    exact Real.rpow_le_rpow_of_nonpos hρ hw' (by linarith)
  have := (convex_segment z (z + u)).norm_image_sub_le_of_norm_fderiv_le hd hb (left_mem_segment ℝ _ _)
    (right_mem_segment ℝ _ _)
  rwa [Real.norm_eq_abs, add_sub_cancel_left] at this

/-- **`F_h` varies slowly**, uniformly in small `h`. -/
theorem perSum_slow (hd : 0 < d) {F : Freq d → ℝ} {s c₁ c₂ C₁ R K₀ c : ℝ} (hs : (d : ℝ) < s) (hc₁ : 0 < c₁)
    (hlo : ∀ ω, c₁ * (1 + ‖ω‖) ^ (-s) ≤ F ω) (hup : ∀ ω, F ω ≤ c₂ * (1 + ‖ω‖) ^ (-s)) (hR : 0 ≤ R)
    (hFd : ∀ ω, R < ‖ω‖ → DifferentiableAt ℝ F ω)
    (hFg : ∀ ω, R < ‖ω‖ → ‖fderiv ℝ F ω‖ ≤ C₁ * ‖ω‖ ^ (-(s + 1))) (hK0 : 0 < K₀) (hc0 : 0 < c) (hc : c < 1) :
    ∃ K h₀, 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ → ∀ x u : Freq d, K₀ ≤ ‖x‖ → ‖x‖ ≤ c * π / h →
      |perSum F (2 * π / h) (x + u) - perSum F (2 * π / h) x| ≤
        K * (1 + ‖u‖) ^ (s + 1) * perSum F (2 * π / h) x * (1 + ‖x‖)⁻¹ := by
  have hs0 : 0 ≤ s := (Nat.cast_nonneg d).trans hs.le
  have hF0 : ∀ ω, 0 ≤ F ω := fun ω => (by positivity : 0 ≤ c₁ * (1 + ‖ω‖) ^ (-s)).trans (hlo ω)
  have hc₂ : 0 ≤ c₂ := by
    have := (hF0 0).trans (hup 0)
    exact nonneg_of_mul_nonneg_left this (Real.rpow_pos_of_pos (by positivity) _)
  have hC₁ : 0 ≤ max C₁ 0 := le_max_right _ _
  have hFg' : ∀ ω, R < ‖ω‖ → ‖fderiv ℝ F ω‖ ≤ max C₁ 0 * ‖ω‖ ^ (-(s + 1)) := fun ω hω =>
    (hFg ω hω).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  set C₁' := max C₁ 0
  set c' := 3 / 2 * c with hc'
  have hc'2 : c' < 2 := by simp only [c']; linarith
  have hκ' : 0 < (2 - c') * π := mul_pos (by linarith) Real.pi_pos
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
  set R0 := 2 * R + 2
  set h₀ := min 1 (min (π / √d) ((2 - c') * π / (R + 1)))
  have hh₀ : 0 < h₀ := lt_min one_pos (lt_min (by positivity) (by positivity))
  set S := latticeZeta d (s + 1)
  have hS : 0 ≤ S := tsum_nonneg fun p => Real.rpow_nonneg (norm_nonneg _) _
  set U := c₂ * (1 + (π / √d) ^ (-s) * latticeZeta d s)
  set Q := 1 + 1 / K₀
  set Λ := max 2 (1 + R0)
  have hΛ : 0 < Λ := lt_of_lt_of_le two_pos (le_max_left _ _)
  set KA := C₁' * (2 ^ (s + 1) + ((2 - c') * π) ^ (-(s + 1)) * S * (c * π) ^ (s + 1)) * Q ^ (s + 1) / c₁
  set KB := 2 * U * Λ ^ (s + 1) / c₁
  refine ⟨KA + KB, h₀, hh₀, fun h hh hhh x u hx0 hx1 => ?_⟩
  have hh1 : h ≤ 1 := hhh.trans (min_le_left _ _)
  have hhd : h ≤ π / √d := hhh.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hhR : h ≤ (2 - c') * π / (R + 1) := hhh.trans ((min_le_right _ _).trans (min_le_right _ _))
  set κ := 2 * π / h
  have hX : 0 < ‖x‖ := lt_of_lt_of_le hK0 hx0
  set X := ‖x‖
  -- summability and the uniform bound
  have hFabs : ∀ ω, |F ω| ≤ c₂ * (1 + ‖ω‖) ^ (-s) := fun ω => by rw [abs_of_nonneg (hF0 ω)]; exact hup ω
  have hbd : ∀ ω, Summable (fun p => F (ω + latticePt d κ p)) ∧ |perSum F κ ω| ≤ U := by
    intro ω
    obtain ⟨h1, h2⟩ := perSum_bound hd hs hFabs hh hhd ω
    refine ⟨h1, h2.trans ?_⟩
    have : h ^ s ≤ 1 := Real.rpow_le_one hh.le hh1 hs0
    have hZ : 0 ≤ (π / √d) ^ (-s) * latticeZeta d s := mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (tsum_nonneg fun p => Real.rpow_nonneg (norm_nonneg _) _)
    simp only [U]
    exact mul_le_mul_of_nonneg_left (by nlinarith) hc₂
  have hlow : c₁ * (1 + X) ^ (-s) ≤ perSum F κ x := (hlo x).trans (le_perSum hF0 (hbd x).1)
  have hPx : 0 ≤ perSum F κ x := (by positivity : 0 ≤ c₁ * (1 + X) ^ (-s)).trans hlow
  have hX1 : 0 < 1 + X := by positivity
  -- the target in terms of `(1+X)^{-(s+1)}`
  have hrhs : ∀ K', 0 ≤ K' → K' * (1 + ‖u‖) ^ (s + 1) * (c₁ * (1 + X) ^ (-(s + 1))) ≤
      K' * (1 + ‖u‖) ^ (s + 1) * perSum F κ x * (1 + X)⁻¹ := by
    intro K' hK'
    have e : c₁ * (1 + X) ^ (-(s + 1)) = c₁ * (1 + X) ^ (-s) * (1 + X)⁻¹ := by
      rw [show -(s + 1) = -s + -1 by ring, Real.rpow_add hX1, Real.rpow_neg_one]; ring
    rw [e]
    have h2 : c₁ * (1 + X) ^ (-s) * (1 + X)⁻¹ ≤ perSum F κ x * (1 + X)⁻¹ :=
      mul_le_mul_of_nonneg_right hlow (by positivity)
    have h3 : 0 ≤ K' * (1 + ‖u‖) ^ (s + 1) := by positivity
    calc K' * (1 + ‖u‖) ^ (s + 1) * (c₁ * (1 + X) ^ (-s) * (1 + X)⁻¹)
        ≤ K' * (1 + ‖u‖) ^ (s + 1) * (perSum F κ x * (1 + X)⁻¹) := mul_le_mul_of_nonneg_left h2 h3
      _ = _ := by ring
  have hKA0 : 0 ≤ KA := by simp only [KA]; positivity
  have hKB0 : 0 ≤ KB := by
    have : 0 ≤ U := (abs_nonneg _).trans (hbd x).2
    simp only [KB]; positivity
  have hfinal : ∀ K', K' ≤ KA + KB → 0 ≤ K' →
      K' * (1 + ‖u‖) ^ (s + 1) * perSum F κ x * (1 + X)⁻¹ ≤
        (KA + KB) * (1 + ‖u‖) ^ (s + 1) * perSum F κ x * (1 + X)⁻¹ := by
    intro K' hK' _
    gcongr
  by_cases hcase : R0 ≤ X ∧ ‖u‖ ≤ X / 2
  · -- the termwise mean value theorem
    obtain ⟨hXR, hu⟩ := hcase
    refine le_trans ?_ (hfinal KA (by linarith) hKA0)
    have hs1 := (hbd (x + u)).1
    have hs2 := (hbd x).1
    have hdiff : perSum F κ (x + u) - perSum F κ x =
        ∑' p, (F (x + latticePt d κ p + u) - F (x + latticePt d κ p)) := by
      simp only [perSum]
      rw [← hs1.tsum_sub hs2]
      refine tsum_congr fun p => ?_
      rw [show x + u + latticePt d κ p = x + latticePt d κ p + u by abel]
    set A0 := C₁' * 2 ^ (s + 1) * X ^ (-(s + 1)) * ‖u‖
    set A1 := C₁' * ((2 - c') * π / h) ^ (-(s + 1)) * ‖u‖
    set b : (Fin d → ℤ) → ℝ := fun p => (if p = 0 then A0 else 0) + A1 * ‖latticePt d 1 p‖ ^ (-(s + 1))
    have hSs : Summable fun p : Fin d → ℤ => ‖latticePt d 1 p‖ ^ (-(s + 1)) :=
      summable_lattice_rpow_all one_pos (by linarith)
    have hbs : Summable b := (summable_of_ne_finset_zero (s := {0}) (fun p hp => by
      simp only [Finset.mem_singleton] at hp; simp [hp])).add (hSs.mul_left A1)
    have hA0 : 0 ≤ A0 := by simp only [A0]; positivity
    have hA1 : 0 ≤ A1 := by simp only [A1]; positivity
    have hterm : ∀ p, |F (x + latticePt d κ p + u) - F (x + latticePt d κ p)| ≤ b p := by
      intro p
      by_cases hp : p = 0
      · subst hp
        simp only [latticePt_zero', add_zero, b, ↓reduceIte]
        have hρ : R < X / 2 := by simp only [R0] at hXR; linarith
        have key := abs_sub_le_of_seg (s := s) (ρ := X / 2) (z := x) (u := u) (by linarith) hR hFd hFg' hC₁ hρ
          (fun t ht0 ht1 => by
            have h1 : ‖t • u‖ ≤ X / 2 := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
              nlinarith [norm_nonneg u]
            have := norm_sub_norm_le x (-(t • u))
            rw [sub_neg_eq_add, norm_neg] at this
            linarith)
        have e : (X / 2) ^ (-(s + 1)) = 2 ^ (s + 1) * X ^ (-(s + 1)) := by
          rw [Real.div_rpow hX.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), div_eq_mul_inv,
            inv_inv, mul_comm]
        have h0 : (0 : ℝ) ≤ A1 * ‖(0 : Freq d)‖ ^ (-(s + 1)) := by positivity
        rw [e] at key
        have key' : |F (x + u) - F x| ≤ A0 := key.trans (le_of_eq (by simp only [A0]; ring))
        linarith [key']
      · simp only [hp, ↓reduceIte, zero_add, b]
        have hp1 := one_le_norm_latticePt hp
        set ρ := (2 - c') * π * ‖latticePt d 1 p‖ / h
        have hρ1 : (2 - c') * π / h ≤ ρ := by
          simp only [ρ]
          rw [div_le_div_iff_of_pos_right hh]
          exact le_mul_of_one_le_right hκ'.le hp1
        have hRh : R + 1 ≤ (2 - c') * π / h := by
          rw [le_div_iff₀ hh]; rw [le_div_iff₀ (by linarith)] at hhR; linarith
        have key := abs_sub_le_of_seg (s := s) (ρ := ρ) (z := x + latticePt d κ p) (u := u) (by linarith) hR hFd
          hFg' hC₁ (by linarith) (fun t ht0 ht1 => by
            have h1 : ‖x + t • u‖ ≤ c' * π / h := by
              have : ‖t • u‖ ≤ X / 2 := by
                rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
                nlinarith [norm_nonneg u]
              have h2 := norm_add_le x (t • u)
              have e : c' * π / h = 3 / 2 * (c * π / h) := by simp only [c']; ring
              rw [e]; linarith
            have := sep_ball hh h1 hp
            rw [show x + latticePt d κ p + t • u = x + t • u + latticePt d (2 * π / h) p by abel]
            exact this)
        refine key.trans (le_of_eq ?_)
        simp only [ρ, A1]
        rw [show (2 - c') * π * ‖latticePt d 1 p‖ / h = (2 - c') * π / h * ‖latticePt d 1 p‖ by ring,
          Real.mul_rpow (by positivity) (norm_nonneg _)]
        ring
    have hsumb : ∑' p, b p = A0 + A1 * S := by
      simp only [b]
      rw [(summable_of_ne_finset_zero (s := {0}) (fun p hp => by
        simp only [Finset.mem_singleton] at hp; simp [hp])).tsum_add (hSs.mul_left A1), tsum_ite_eq, tsum_mul_left]
      rfl
    have hsd' : Summable fun p => F (x + latticePt d κ p + u) - F (x + latticePt d κ p) := by
      refine (hs1.sub hs2).congr fun p => ?_
      rw [show x + u + latticePt d κ p = x + latticePt d κ p + u by abel]
    have hmain : |perSum F κ (x + u) - perSum F κ x| ≤ A0 + A1 * S := by
      rw [hdiff, ← hsumb]
      refine (norm_tsum_le_tsum_norm (f := fun p => F (x + latticePt d κ p + u) - F (x + latticePt d κ p))
        (hsd'.abs.congr fun p => by simp [Real.norm_eq_abs])).trans ?_ |>.trans' (le_of_eq (by rw [Real.norm_eq_abs]))
      exact (hsd'.abs.congr fun p => by simp [Real.norm_eq_abs]).tsum_le_tsum
        (fun p => by rw [Real.norm_eq_abs]; exact hterm p) hbs
    -- `A1 ≤ C₁'((2-c')π)^{-(s+1)}(cπ)^{s+1} X^{-(s+1)} |u|`
    have hhX : h ≤ c * π / X := by rw [le_div_iff₀ hX]; rw [le_div_iff₀ hh] at hx1; linarith
    have hA1' : A1 ≤ C₁' * ((2 - c') * π) ^ (-(s + 1)) * (c * π) ^ (s + 1) * X ^ (-(s + 1)) * ‖u‖ := by
      simp only [A1]
      rw [Real.div_rpow hκ'.le hh.le, Real.rpow_neg hh.le, div_eq_mul_inv, inv_inv]
      have : h ^ (s + 1) ≤ (c * π) ^ (s + 1) * X ^ (-(s + 1)) := by
        calc h ^ (s + 1) ≤ (c * π / X) ^ (s + 1) := Real.rpow_le_rpow hh.le hhX (by linarith)
          _ = _ := by rw [Real.div_rpow (by positivity) hX.le, Real.rpow_neg hX.le, div_eq_mul_inv]
      have h0 : 0 ≤ C₁' * ((2 - c') * π) ^ (-(s + 1)) * ‖u‖ := by positivity
      nlinarith [mul_le_mul_of_nonneg_left this h0]
    -- `X^{-(s+1)} ≤ Q^{s+1}(1+X)^{-(s+1)}`
    have hXQ : X ^ (-(s + 1)) ≤ Q ^ (s + 1) * (1 + X) ^ (-(s + 1)) := by
      have h1 : 1 + X ≤ X * Q := by
        have : 1 ≤ X / K₀ := (one_le_div hK0).2 hx0
        have e : X * Q = X + X / K₀ := by simp only [Q]; ring
        linarith
      have hQ : 0 < Q := by simp only [Q]; positivity
      have h2 : X⁻¹ ≤ Q * (1 + X)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hX1, inv_mul_le_iff₀ hX]; exact h1
      calc X ^ (-(s + 1)) = (X⁻¹) ^ (s + 1) := by rw [Real.rpow_neg hX.le, Real.inv_rpow hX.le]
        _ ≤ (Q * (1 + X)⁻¹) ^ (s + 1) := Real.rpow_le_rpow (by positivity) h2 (by linarith)
        _ = Q ^ (s + 1) * (1 + X) ^ (-(s + 1)) := by
          rw [Real.mul_rpow hQ.le (by positivity), Real.inv_rpow hX1.le, Real.rpow_neg hX1.le]
    have hu1 : ‖u‖ ≤ (1 + ‖u‖) ^ (s + 1) := by
      calc ‖u‖ ≤ 1 + ‖u‖ := by linarith
        _ = (1 + ‖u‖) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg u]) (by linarith)
    refine hmain.trans (le_trans ?_ (hrhs KA hKA0))
    set W := C₁' * (2 ^ (s + 1) + ((2 - c') * π) ^ (-(s + 1)) * S * (c * π) ^ (s + 1))
    have hW : 0 ≤ W := by simp only [W]; positivity
    have h1 : A0 + A1 * S ≤ W * X ^ (-(s + 1)) * ‖u‖ := by
      have := mul_le_mul_of_nonneg_right hA1' hS
      simp only [A0, W] at this ⊢
      nlinarith [this]
    have h2 : W * X ^ (-(s + 1)) * ‖u‖ ≤ W * (Q ^ (s + 1) * (1 + X) ^ (-(s + 1))) * (1 + ‖u‖) ^ (s + 1) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hXQ hW) hu1 (norm_nonneg _) (by positivity)
    refine h1.trans (h2.trans (le_of_eq ?_))
    simp only [KA, W]
    field_simp
  · -- the crude bound
    refine le_trans ?_ (hfinal KB (by linarith) hKB0)
    have hU := (hbd (x + u)).2
    have hU' := (hbd x).2
    have hcr : |perSum F κ (x + u) - perSum F κ x| ≤ 2 * U := by
      calc _ ≤ |perSum F κ (x + u)| + |perSum F κ x| := abs_sub _ _
        _ ≤ 2 * U := by linarith
    have hΛu : 1 + X ≤ Λ * (1 + ‖u‖) := by
      rcases not_and_or.1 hcase with h1 | h1
      · push Not at h1
        calc 1 + X ≤ 1 + R0 := by linarith
          _ ≤ Λ * 1 := by rw [mul_one]; exact le_max_right _ _
          _ ≤ Λ * (1 + ‖u‖) := mul_le_mul_of_nonneg_left (by linarith [norm_nonneg u]) hΛ.le
      · push Not at h1
        calc 1 + X ≤ 2 * (1 + ‖u‖) := by linarith
          _ ≤ Λ * (1 + ‖u‖) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have hpow : 1 ≤ Λ ^ (s + 1) * ((1 + ‖u‖) ^ (s + 1) * (1 + X) ^ (-(s + 1))) := by
      rw [← mul_assoc, ← Real.mul_rpow hΛ.le (by positivity), Real.rpow_neg hX1.le, ← div_eq_mul_inv,
        le_div_iff₀ (by positivity), one_mul]
      exact Real.rpow_le_rpow hX1.le hΛu (by linarith)
    refine hcr.trans (le_trans ?_ (hrhs KB hKB0))
    have hU0 : 0 ≤ U := (abs_nonneg _).trans hU'
    calc 2 * U = 2 * U * 1 := (mul_one _).symm
      _ ≤ 2 * U * (Λ ^ (s + 1) * ((1 + ‖u‖) ^ (s + 1) * (1 + X) ^ (-(s + 1)))) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _ := by simp only [KB]; field_simp

end Microergodic
