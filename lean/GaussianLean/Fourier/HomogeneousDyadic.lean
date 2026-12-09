import Mathlib
import GaussianLean.Fourier.FourierDecay

/-!
# Localized Fourier analysis IX: Lemma `lem:homog` (Homogeneous symbol estimate) by dyadic decomposition
(paper: Lemma `lem:homog` and its proof)

The paper: let `g` be supported in `{|x| ≤ 1/2}`, smooth on `{x ≠ 0}`, with `|∂^a g(x)| ≤ C|x|^{s-|a|}`, `s > -d`.
Write `g = ∑_{q ≥ 0} g_q`, `g_q(x) = g(x)ψ(2^q x) = 2^{-qs} G_q(2^q x)` with `G_q` supported in the annulus and with
uniformly bounded derivatives up to order `L`. Then `|ĝ_q(ω)| ≤ C 2^{-q(s+d)} min{1, (2^{-q}|ω|)^{-L}}` and summing
over `q` gives `|ĝ(ω)| ≤ C|ω|^{-d-s}` for `|ω| ≥ 1`.

## What is proved
* `dyadic_sum_le` (the summation step): for `0 < a < L` and `x ≥ 1`,
  `∑_q (2^q)^{-a} min{1, (x/2^q)^{-L}} ≤ K_{a,L} x^{-a}` (all partial sums; `a = s + d`).
* `fourier_piece_bound` (the per-piece step): for `G ∈ C^L` with integrable derivatives,
  `|𝓕 G(w)| ≤ ∫|G|` and `|w|^L |𝓕 G(w)| ≤ 2^L ∑_{i ≤ L} ∫ |D^i G|` (Mathlib's integration-by-parts bound), and
  `fourier_comp_smul`: `𝓕[G(t·)](w) = t^{-d} 𝓕 G(w/t)`, `t > 0`.
* `lem_homog_of_decomposition`: the conclusion of Lemma `lem:homog`, `|𝓕 g(ω)| ≤ C |ω|^{-(s+d)}` for `|ω| ≥ 1`,
  for any `g = ∑_q 2^{-qs} G_q(2^q ·)` (in `L¹`) whose pieces satisfy the two bounds of `fourier_piece_bound` with
  constants uniform in `q`.
The only step not formalized is the construction of the pieces (the smooth dyadic partition of unity
`∑_q ψ(2^q x) = 1` and the Leibniz-rule verification that the `G_q` have uniformly bounded derivatives); it enters
as the hypotheses of `lem_homog_of_decomposition`. Derivatives `∂^b ĝ` reduce to `b = 0` as in the paper
(`∂^b ĝ` is the transform of `(-ix)^b g`, which satisfies the hypotheses with `s + |b|`).
-/

open Real MeasureTheory Finset
open scoped FourierTransform

noncomputable section

set_option linter.unusedSectionVars false

namespace GaussianLean

/-! ### The dyadic summation -/

lemma two_rpow_pow (e : ℝ) (q : ℕ) : ((2 : ℝ) ^ e) ^ q = ((2 : ℝ) ^ q) ^ e := by
  conv_lhs => rw [← rpow_natCast, ← rpow_mul (by norm_num : (0:ℝ) ≤ 2), mul_comm,
    rpow_mul (by norm_num : (0:ℝ) ≤ 2), rpow_natCast]

/-- The constant of the dyadic summation. -/
def dyadicConst (a L : ℝ) : ℝ := 1 / (1 - (2 : ℝ) ^ (-a)) + (2 : ℝ) ^ (L - a) / ((2 : ℝ) ^ (L - a) - 1)

/-- **Dyadic summation.** For `0 < a < L` and `x ≥ 1`, every partial sum of
`∑_q (2^q)^{-a} min{1, (x/2^q)^{-L}}` is at most `K_{a,L} x^{-a}`. -/
theorem dyadic_sum_le {a L x : ℝ} (ha : 0 < a) (hL : a < L) (hx : 1 ≤ x) (n : ℕ) :
    ∑ q ∈ range n, ((2 : ℝ) ^ q) ^ (-a) * min 1 ((x / 2 ^ q) ^ (-L)) ≤ dyadicConst a L * x ^ (-a) := by
  have hx0 : 0 < x := by linarith
  set r1 : ℝ := (2 : ℝ) ^ (-a)
  set r2 : ℝ := (2 : ℝ) ^ (L - a)
  have hr1 : 0 < r1 := rpow_pos_of_pos (by norm_num) _
  have hr1' : r1 < 1 := rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hr2 : 1 < r2 := one_lt_rpow (by norm_num) (by linarith)
  have hex : ∃ q : ℕ, x ≤ (2 : ℝ) ^ q :=
    (pow_unbounded_of_one_lt x one_lt_two).imp fun _ h => h.le
  set q0 := Nat.find hex
  have hq0 : x ≤ (2 : ℝ) ^ q0 := Nat.find_spec hex
  have hq0' : (2 : ℝ) ^ q0 ≤ 2 * x := by
    rcases Nat.eq_zero_or_pos q0 with h | h
    · rw [h, pow_zero]; linarith
    · have := Nat.find_min hex (show q0 - 1 < q0 by omega)
      push Not at this
      have e : (2 : ℝ) ^ q0 = 2 * 2 ^ (q0 - 1) := by
        rw [← pow_succ']; congr 1; omega
      linarith
  have h2q : ∀ q : ℕ, 0 < (2 : ℝ) ^ q := fun q => by positivity
  set T : ℕ → ℝ := fun q => ((2 : ℝ) ^ q) ^ (-a) * min 1 ((x / 2 ^ q) ^ (-L))
  have hT0 : ∀ q, 0 ≤ T q := fun q => mul_nonneg (rpow_nonneg (h2q q).le _)
    (le_min zero_le_one (rpow_nonneg (div_pos hx0 (h2q q)).le _))
  -- large `q`
  have hbig : ∀ q, T q ≤ r1 ^ q := by
    intro q
    rw [two_rpow_pow]
    calc T q ≤ ((2 : ℝ) ^ q) ^ (-a) * 1 :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (rpow_nonneg (h2q q).le _)
      _ = _ := mul_one _
  -- small `q`
  have hsmall : ∀ q, T q ≤ x ^ (-L) * r2 ^ q := by
    intro q
    rw [two_rpow_pow]
    calc T q ≤ ((2 : ℝ) ^ q) ^ (-a) * (x / 2 ^ q) ^ (-L) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (rpow_nonneg (h2q q).le _)
      _ = x ^ (-L) * ((2 : ℝ) ^ q) ^ (L - a) := by
          rw [div_rpow hx0.le (h2q q).le, rpow_neg (h2q q).le L, div_inv_eq_mul,
            show L - a = (-a) + L by ring, rpow_add (h2q q)]
          ring
  -- split the range
  rw [← sum_filter_add_sum_filter_not (range n) (fun q => q < q0)]
  have hA : ∑ q ∈ (range n).filter (fun q => q < q0), T q ≤
      (2 : ℝ) ^ (L - a) / (r2 - 1) * x ^ (-a) := by
    calc ∑ q ∈ (range n).filter (fun q => q < q0), T q ≤ ∑ q ∈ range q0, T q := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro q hq; simp only [mem_filter, mem_range] at hq ⊢; exact hq.2
          · intro q _ _; exact hT0 q
      _ ≤ ∑ q ∈ range q0, x ^ (-L) * r2 ^ q := sum_le_sum fun q _ => hsmall q
      _ = x ^ (-L) * ((r2 ^ q0 - 1) / (r2 - 1)) := by rw [← mul_sum, geom_sum_eq hr2.ne']
      _ ≤ x ^ (-L) * (r2 ^ q0 / (r2 - 1)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) (by linarith))
            (rpow_nonneg hx0.le _)
      _ ≤ x ^ (-L) * ((2 : ℝ) ^ (L - a) * x ^ (L - a) / (r2 - 1)) := by
          have H : r2 ^ q0 ≤ (2 : ℝ) ^ (L - a) * x ^ (L - a) := by
            show ((2 : ℝ) ^ (L - a)) ^ q0 ≤ _
            rw [two_rpow_pow, ← mul_rpow (by norm_num) hx0.le]
            exact rpow_le_rpow (h2q q0).le hq0' (by linarith)
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right H (by linarith))
            (rpow_nonneg hx0.le _)
      _ = (2 : ℝ) ^ (L - a) / (r2 - 1) * (x ^ (-L) * x ^ (L - a)) := by ring
      _ = (2 : ℝ) ^ (L - a) / (r2 - 1) * x ^ (-a) := by
          rw [← rpow_add hx0]; ring_nf
  have hB : ∑ q ∈ (range n).filter (fun q => ¬ q < q0), T q ≤ 1 / (1 - r1) * x ^ (-a) := by
    calc ∑ q ∈ (range n).filter (fun q => ¬ q < q0), T q ≤ ∑ q ∈ Ico q0 n, T q := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro q hq; simp only [mem_filter, mem_range, not_lt] at hq; simp [hq.1, hq.2]
          · intro q _ _; exact hT0 q
      _ ≤ ∑ q ∈ Ico q0 n, r1 ^ q := sum_le_sum fun q _ => hbig q
      _ ≤ r1 ^ q0 / (1 - r1) := geom_sum_Ico_le_of_lt_one hr1.le hr1'
      _ ≤ x ^ (-a) / (1 - r1) := by
          have H : r1 ^ q0 ≤ x ^ (-a) := by
            show ((2 : ℝ) ^ (-a)) ^ q0 ≤ _
            rw [two_rpow_pow]
            exact rpow_le_rpow_of_nonpos hx0 hq0 (by linarith)
          exact div_le_div_of_nonneg_right H (by linarith)
      _ = 1 / (1 - r1) * x ^ (-a) := by ring
  calc _ ≤ (2 : ℝ) ^ (L - a) / (r2 - 1) * x ^ (-a) + 1 / (1 - r1) * x ^ (-a) := add_le_add hA hB
    _ = dyadicConst a L * x ^ (-a) := by unfold dyadicConst; ring

/-- The dyadic series converges, with the same bound. -/
theorem dyadic_tsum_le {a L x : ℝ} (ha : 0 < a) (hL : a < L) (hx : 1 ≤ x) :
    Summable (fun q : ℕ => ((2 : ℝ) ^ q) ^ (-a) * min 1 ((x / 2 ^ q) ^ (-L))) ∧
    ∑' q : ℕ, ((2 : ℝ) ^ q) ^ (-a) * min 1 ((x / 2 ^ q) ^ (-L)) ≤ dyadicConst a L * x ^ (-a) := by
  have hx0 : 0 < x := by linarith
  have hT0 : ∀ q : ℕ, 0 ≤ ((2 : ℝ) ^ q) ^ (-a) * min 1 ((x / 2 ^ q) ^ (-L)) := fun q =>
    mul_nonneg (rpow_nonneg (by positivity) _) (le_min zero_le_one (rpow_nonneg (by positivity) _))
  have hs : Summable (fun q : ℕ => ((2 : ℝ) ^ q) ^ (-a) * min 1 ((x / 2 ^ q) ^ (-L))) :=
    summable_of_sum_range_le hT0 (fun n => dyadic_sum_le ha hL hx n)
  exact ⟨hs, hs.tsum_le_of_sum_range_le (fun n => dyadic_sum_le ha hL hx n)⟩

/-! ### The per-piece Fourier bounds -/

section Pieces

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Scaling: `𝓕[G(t·)](w) = t^{-n} 𝓕 G(w/t)` for `t > 0`, `n = dim V`. -/
theorem fourier_comp_smul (G : V → ℂ) {t : ℝ} (ht : 0 < t) (w : V) :
    𝓕 (fun x => G (t • x)) w = ((t ^ Module.finrank ℝ V)⁻¹ : ℝ) • 𝓕 G (t⁻¹ • w) := by
  rw [Real.fourier_eq, Real.fourier_eq]
  have h := Measure.integral_comp_smul (μ := (volume : Measure V))
    (fun u : V => 𝐞 (-⟪u, t⁻¹ • w⟫) • G u) t
  have e : ∀ x : V, 𝐞 (-⟪t • x, t⁻¹ • w⟫) • G (t • x) = 𝐞 (-⟪x, w⟫) • G (t • x) := by
    intro x
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
  simp only [e] at h
  rw [h, abs_of_pos (by positivity)]

/-- **Per-piece bound** (integration by parts, Mathlib's `pow_mul_norm_iteratedFDeriv_fourier_le`):
`|w|^L |𝓕 G(w)| ≤ 2^L ∑_{i ≤ L} ∫ |D^i G|`. -/
theorem fourier_piece_bound {G : V → ℂ} {L : ℕ} (hG : ContDiff ℝ L G)
    (hint : ∀ i ≤ L, Integrable (fun v => ‖iteratedFDeriv ℝ i G v‖)) (w : V) :
    ‖w‖ ^ L * ‖𝓕 G w‖ ≤ 2 ^ L * ∑ i ∈ range (L + 1), ∫ v, ‖iteratedFDeriv ℝ i G v‖ := by
  have h := Real.pow_mul_norm_iteratedFDeriv_fourier_le (K := 0) (N := (L : ℕ∞))
    (by exact_mod_cast hG) (fun k n hk hn => by
      have hk0 : k = 0 := by exact_mod_cast nonpos_iff_eq_zero.1 hk
      subst hk0
      simpa using hint n (by exact_mod_cast hn)) (k := 0) (n := L) le_rfl le_rfl w
  simp only [norm_iteratedFDeriv_zero, pow_zero, zero_add, one_mul, range_one,
    singleton_product, sum_map] at h
  convert h using 3
  · simp
  · show _ = ∫ (v : V), ‖v‖ ^ 0 * ‖iteratedFDeriv ℝ _ G v‖
    simp only [pow_zero, one_mul]
    rfl

lemma norm_fourier_le_integral (G : V → ℂ) (w : V) : ‖𝓕 G w‖ ≤ ∫ v, ‖G v‖ :=
  Real.norm_fourier_le_integral_norm G w

/-- **Lemma `lem:homog`, from a dyadic decomposition.** Let `n = dim V`, `0 < s + n < L`, and let `G_q` (`q ∈ ℕ`)
be integrable with `∫|G_q| ≤ B₁`, `|𝓕 G_q| ≤ A₀` and `|w|^L |𝓕 G_q(w)| ≤ A_L` (uniformly in `q`; see
`norm_fourier_le_integral` and `fourier_piece_bound`). Then `g = ∑_q 2^{-qs} G_q(2^q ·)` satisfies
`|𝓕 g(ω)| ≤ max(A₀, A_L) K_{s+n,L} |ω|^{-(s+n)}` for `|ω| ≥ 1`. -/
theorem lem_homog_of_decomposition {s : ℝ} {L : ℕ}
    (ha : 0 < s + Module.finrank ℝ V) (hL : s + Module.finrank ℝ V < L)
    (G : ℕ → V → ℂ) (hGi : ∀ q, Integrable (G q)) {B₁ A₀ A_L : ℝ}
    (hB₁ : ∀ q, ∫ v, ‖G q v‖ ≤ B₁) (hA₀ : ∀ q w, ‖𝓕 (G q) w‖ ≤ A₀)
    (hA_L : ∀ q w, ‖w‖ ^ L * ‖𝓕 (G q) w‖ ≤ A_L) (ω : V) (hω : 1 ≤ ‖ω‖) :
    ‖𝓕 (fun x => ∑' q : ℕ, (((2 : ℝ) ^ q) ^ (-s)) • G q (((2 : ℝ) ^ q) • x)) ω‖ ≤
      max A₀ A_L * dyadicConst (s + Module.finrank ℝ V) L * ‖ω‖ ^ (-(s + Module.finrank ℝ V)) := by
  set n := Module.finrank ℝ V
  set a := s + n
  have h2 : ∀ q : ℕ, 0 < (2 : ℝ) ^ q := fun q => by positivity
  set gq : ℕ → V → ℂ := fun q x => (((2 : ℝ) ^ q) ^ (-s)) • G q (((2 : ℝ) ^ q) • x)
  have hgqi : ∀ q, Integrable (gq q) := by
    intro q
    have h1 : Integrable (fun x => G q (((2 : ℝ) ^ q) • x)) := (hGi q).comp_smul (h2 q).ne'
    exact h1.smul (((2 : ℝ) ^ q) ^ (-s))
  -- `‖𝓕 g_q(ω)‖ = (2^q)^{-a} ‖𝓕 G_q(ω/2^q)‖`
  have hpow : ∀ q : ℕ, ((2 : ℝ) ^ q) ^ (-s) * (((2 : ℝ) ^ q) ^ n)⁻¹ = ((2 : ℝ) ^ q) ^ (-a) := by
    intro q
    rw [← rpow_natCast ((2 : ℝ) ^ q) n, ← rpow_neg (h2 q).le, ← rpow_add (h2 q)]
    congr 1; simp only [a]; ring
  have hFq : ∀ q, 𝓕 (gq q) ω = (((2 : ℝ) ^ q) ^ (-a)) • 𝓕 (G q) (((2 : ℝ) ^ q)⁻¹ • ω) := by
    intro q
    have e1 : 𝓕 (gq q) ω = (((2 : ℝ) ^ q) ^ (-s)) • 𝓕 (fun x => G q (((2 : ℝ) ^ q) • x)) ω := by
      simp only [gq, Real.fourier_eq]
      rw [← integral_smul]
      congr 1; funext v
      rw [smul_comm]
    rw [e1, fourier_comp_smul _ (h2 q), smul_smul, hpow]
  -- the bound for each piece
  have hω0 : 0 < ‖ω‖ := by linarith
  set M0 := max A₀ A_L
  have hpiece : ∀ q, ‖𝓕 (gq q) ω‖ ≤
      M0 * (((2 : ℝ) ^ q) ^ (-a) * min 1 ((‖ω‖ / 2 ^ q) ^ (-(L : ℝ)))) := by
    intro q
    rw [hFq, norm_smul, Real.norm_eq_abs, abs_of_pos (rpow_pos_of_pos (h2 q) _)]
    set w := ((2 : ℝ) ^ q)⁻¹ • ω
    have hw : ‖w‖ = ‖ω‖ / 2 ^ q := by
      simp only [w, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (h2 q)]; ring
    have hw0 : 0 < ‖w‖ := by rw [hw]; positivity
    have b1 : ‖𝓕 (G q) w‖ ≤ M0 * 1 := (hA₀ q w).trans (by rw [mul_one]; exact le_max_left _ _)
    have b2 : ‖𝓕 (G q) w‖ ≤ M0 * (‖ω‖ / 2 ^ q) ^ (-(L : ℝ)) := by
      rw [← hw, rpow_neg hw0.le, rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hw0 L),
        mul_comm]
      exact (hA_L q w).trans (le_max_right _ _)
    have hM0 : 0 ≤ M0 := le_trans (norm_nonneg _) (b1.trans (by rw [mul_one]))
    have hmin : ‖𝓕 (G q) w‖ ≤ M0 * min 1 ((‖ω‖ / 2 ^ q) ^ (-(L : ℝ))) := by
      rcases le_total 1 ((‖ω‖ / 2 ^ q) ^ (-(L : ℝ))) with h | h
      · rw [min_eq_left h]; exact b1
      · rw [min_eq_right h]; exact b2
    calc ((2 : ℝ) ^ q) ^ (-a) * ‖𝓕 (G q) w‖
        ≤ ((2 : ℝ) ^ q) ^ (-a) * (M0 * min 1 ((‖ω‖ / 2 ^ q) ^ (-(L : ℝ)))) :=
          mul_le_mul_of_nonneg_left hmin (rpow_nonneg (h2 q).le _)
      _ = _ := by ring
  obtain ⟨hsum, htsum⟩ := dyadic_tsum_le (x := ‖ω‖) ha (by exact_mod_cast hL) hω
  have hM0 : 0 ≤ M0 := le_trans (norm_nonneg _) ((hA₀ 0 0).trans (le_max_left _ _))
  have hsumn : Summable (fun q => ‖𝓕 (gq q) ω‖) :=
    Summable.of_nonneg_of_le (fun q => norm_nonneg _) hpiece (hsum.mul_left M0)
  -- interchange of `𝓕` and `∑`
  have hint_norm : ∀ q, ∫ v, ‖gq q v‖ ≤ B₁ * ((2 : ℝ) ^ (-a)) ^ q := by
    intro q
    have e : ∫ v, ‖gq q v‖ = ((2 : ℝ) ^ q) ^ (-s) * ((((2 : ℝ) ^ q) ^ n)⁻¹ * ∫ v, ‖G q v‖) := by
      simp only [gq, norm_smul, Real.norm_eq_abs, abs_of_pos (rpow_pos_of_pos (h2 q) _)]
      rw [integral_const_mul]
      have := Measure.integral_comp_smul (μ := (volume : Measure V)) (fun v => ‖G q v‖) ((2 : ℝ) ^ q)
      rw [this, abs_inv, abs_of_pos (by positivity), smul_eq_mul]
    rw [e, ← mul_assoc, hpow, two_rpow_pow]
    have hB0 : 0 ≤ B₁ := (integral_nonneg fun v => norm_nonneg _).trans (hB₁ q)
    calc ((2 : ℝ) ^ q) ^ (-a) * ∫ v, ‖G q v‖ ≤ ((2 : ℝ) ^ q) ^ (-a) * B₁ :=
          mul_le_mul_of_nonneg_left (hB₁ q) (rpow_nonneg (h2 q).le _)
      _ = _ := mul_comm _ _
  have hgeo : Summable (fun q : ℕ => B₁ * ((2 : ℝ) ^ (-a)) ^ q) :=
    (summable_geometric_of_lt_one (rpow_nonneg (by norm_num) _)
      (rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))).mul_left _
  have hsumI : Summable (fun q => ∫ v, ‖gq q v‖) :=
    Summable.of_nonneg_of_le (fun q => integral_nonneg fun v => norm_nonneg _) hint_norm hgeo
  have hswap : 𝓕 (fun x => ∑' q, gq q x) ω = ∑' q, 𝓕 (gq q) ω := by
    simp only [Real.fourier_eq]
    have hF : ∀ q, Integrable (fun v => 𝐞 (-⟪v, ω⟫) • gq q v) := fun q =>
      (fourierIntegral_convergent_iff ω).2 (hgqi q)
    have hFs : Summable (fun q => ∫ v, ‖𝐞 (-⟪v, ω⟫) • gq q v‖) := by
      simpa [Circle.norm_smul] using hsumI
    rw [integral_tsum_of_summable_integral_norm hF hFs]
    congr 1; funext v
    simp only [Circle.smul_def, smul_eq_mul]
    rw [tsum_mul_left]
  change ‖𝓕 (fun x => ∑' q, gq q x) ω‖ ≤ _
  rw [hswap]
  calc ‖∑' q, 𝓕 (gq q) ω‖ ≤ ∑' q, ‖𝓕 (gq q) ω‖ := norm_tsum_le_tsum_norm hsumn
    _ ≤ ∑' q, M0 * (((2 : ℝ) ^ q) ^ (-a) * min 1 ((‖ω‖ / 2 ^ q) ^ (-(L : ℝ)))) :=
        hsumn.tsum_le_tsum hpiece (hsum.mul_left M0)
    _ = M0 * ∑' q : ℕ, ((2 : ℝ) ^ q) ^ (-a) * min 1 ((‖ω‖ / 2 ^ q) ^ (-(L : ℝ))) := tsum_mul_left
    _ ≤ M0 * (dyadicConst a L * ‖ω‖ ^ (-a)) := mul_le_mul_of_nonneg_left htsum hM0
    _ = _ := by ring

end Pieces

end GaussianLean
