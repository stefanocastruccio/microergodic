import Mathlib
import GaussianLean.Lattice.HalfAnnulusSums
import GaussianLean.Lattice.Counting
import GaussianLean.Lattice.RadialRates
import GaussianLean.Fourier.SchurBessel

/-!
# Lemma `lem:lattice`, "in particular": the rate `C A e_{d-1-s}(N)` for `F = |ω|^{-s} φ`
(paper: Lemma `lem:lattice`, last paragraph of the proof)

Lattice counts with the rate function `rateE` of `Lattice.RadialRates`, for every real exponent:

* `sum_rpow_rateE`: `∑_{K₀ ≤ |am| ≤ R} |am|^{-t} ≤ C e_{d-t}(R)` for all `t ∈ ℝ` (`t < 0`, `0 ≤ t < d`, `t = d`, `t > d`);
* `sum_one_add_rpow_rateE`: `∑_{|am'| ≤ R} (1+|am'|)^{-s} ≤ C e_{d-s}(R)` (any dimension, including `0`);
* `slab_rateE`: the hyperplane slab `{|a m₁| ≤ r, K₁ ≤ |am| ≤ R}`, mass `≤ C e_{d-1-s}(R)` (fibres over `m₁`);
* `shell_rateE`: the spherical shell `{R - r < |am| ≤ R}`, mass `≤ C e_{d-1-s}(R)`, any `s`;
* `lem_lattice_rate`: the assembly. For `F` differentiable on `{|ω| ≥ K₀ - 2ρ}` with `|F(ω)| ≤ A|ω|^{-s}`,
  `‖DF(ω)‖ ≤ A|ω|^{-s-1}` there, `|∑_{𝒦_N} F(k) - (L/2π)^d ∫_{Ω_N} F| ≤ C A e_{d-1-s}(N)` for `N ≥ N₀`
  (`C`, `N₀` independent of `F` and `A`). The boundary set of `Ω_N` is covered by the two spheres and the hyperplane.
* `lem_lattice_rate_phi`: the paper's form, `F = |ω|^{-s} φ` with `|φ| ≤ A`, `‖Dφ(ω)‖ ≤ A|ω|^{-1}`.
-/

open MeasureTheory Filter Finset Metric
open scoped Real Topology

noncomputable section

namespace GaussianLean

variable {d : ℕ}

lemma one_le_rateE (a : ℝ) {R : ℝ} (hR : Real.exp 1 ≤ R) : 1 ≤ rateE a R := by
  have hR1 : 1 ≤ R := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hR
  unfold rateE
  split_ifs with h1 h2
  · exact Real.one_le_rpow hR1 h1.le
  · rw [Real.le_log_iff_exp_le (by linarith)]; exact hR
  · exact le_rfl

lemma rateE_nonneg (a : ℝ) {R : ℝ} (hR : Real.exp 1 ≤ R) : 0 ≤ rateE a R :=
  zero_le_one.trans (one_le_rateE a hR)

/-- `(b + R)^a ≤ C e_a(R)` for `1 ≤ b ≤ R`, `R ≥ e`. -/
lemma add_rpow_le_rateE (a : ℝ) {b : ℝ} (hb : 1 ≤ b) :
    ∃ C, 0 ≤ C ∧ ∀ R, b ≤ R → Real.exp 1 ≤ R → (b + R) ^ a ≤ C * rateE a R := by
  refine ⟨2 ^ |a|, by positivity, fun R hbR hR => ?_⟩
  have hR1 : 1 ≤ R := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hR
  by_cases ha : 0 < a
  · rw [rateE_of_pos ha, abs_of_pos ha, ← Real.mul_rpow (by norm_num) (by linarith)]
    exact Real.rpow_le_rpow (by linarith) (by linarith) ha.le
  · have h1 : (b + R) ^ a ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (not_lt.1 ha)
    have h2 : (1 : ℝ) ≤ 2 ^ |a| := Real.one_le_rpow (by norm_num) (abs_nonneg _)
    have h3 := one_le_rateE a hR
    nlinarith

/-- **Power sums with the rate `e_{d-t}`, every real `t`.** -/
lemma sum_rpow_rateE (hd : 0 < d) {a K₀ : ℝ} (ha : 0 < a) (hK : 0 < K₀) (t : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ R, K₀ ≤ R → Real.exp 1 ≤ R → ∀ S : Finset (Fin d → ℤ),
      (∀ m ∈ S, K₀ ≤ ‖latticePt d a m‖ ∧ ‖latticePt d a m‖ ≤ R) →
      ∑ m ∈ S, ‖latticePt d a m‖ ^ (-t) ≤ C * rateE ((d : ℝ) - t) R := by
  rcases lt_trichotomy t d with htd | htd | htd
  · rcases le_or_gt 0 t with ht0 | ht0
    · obtain ⟨C, hC0, hC⟩ := sum_rpow_ball_le (d := d) ha ht0 htd
      refine ⟨C, hC0, fun R _ hR S hS => ?_⟩
      rw [rateE_of_pos (by linarith)]
      exact hC R (by linarith [Real.exp_pos 1]) S fun m hm =>
        ⟨ne_zero_of_norm_ge hK (hS m hm).1, (hS m hm).2⟩
    · obtain ⟨Cc, hCc0, hCc⟩ := card_ball_le hd ha
      refine ⟨Cc, hCc0, fun R hKR hR S hS => ?_⟩
      have hR0 : 0 < R := by linarith [Real.exp_pos 1]
      rw [rateE_of_pos (by linarith)]
      have hcard := hCc R hR0.le S fun m hm => ⟨ne_zero_of_norm_ge hK (hS m hm).1, (hS m hm).2⟩
      calc ∑ m ∈ S, ‖latticePt d a m‖ ^ (-t) ≤ ∑ _m ∈ S, R ^ (-t) :=
            sum_le_sum fun m hm => Real.rpow_le_rpow (norm_nonneg _) (hS m hm).2 (by linarith)
        _ = S.card * R ^ (-t) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ Cc * R ^ d * R ^ (-t) := by gcongr
        _ = Cc * R ^ ((d : ℝ) - t) := by
            rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hR0]; ring_nf
  · obtain ⟨C, hC0, hC⟩ := sum_rpow_neg_d_le hd ha hK
    refine ⟨2 * C, by positivity, fun R hKR hR S hS => ?_⟩
    have he1 : 1 ≤ R := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hR
    have hl : 1 ≤ Real.log R := by rw [Real.le_log_iff_exp_le (by linarith)]; exact hR
    rw [htd, sub_self, rateE_zero]
    refine (hC R hKR he1 S hS).trans ?_
    nlinarith
  · set W : (Fin d → ℤ) → ℝ := fun m => (1 + ‖latticePt d a m‖) ^ (-t)
    have hWs : Summable W := summable_one_add_norm_lattice ha htd
    have hW0 : ∀ m, 0 ≤ W m := fun m => Real.rpow_nonneg (by positivity) _
    set cK := K₀ / (1 + K₀)
    have hcK : 0 < cK := by positivity
    refine ⟨cK ^ (-t) * ∑' m, W m, by have : 0 ≤ ∑' m, W m := tsum_nonneg hW0; positivity, fun R _ _ S hS => ?_⟩
    rw [rateE_of_neg (by linarith), mul_one]
    have hpt : ∀ m ∈ S, ‖latticePt d a m‖ ^ (-t) ≤ cK ^ (-t) * W m := by
      intro m hm
      set x := ‖latticePt d a m‖
      have hlow : cK * (1 + x) ≤ x := by
        simp only [cK]
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [(hS m hm).1]
      calc x ^ (-t) ≤ (cK * (1 + x)) ^ (-t) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hlow (by linarith [hd])
        _ = cK ^ (-t) * W m := Real.mul_rpow hcK.le (by positivity)
    calc ∑ m ∈ S, ‖latticePt d a m‖ ^ (-t) ≤ ∑ m ∈ S, cK ^ (-t) * W m := sum_le_sum hpt
      _ = cK ^ (-t) * ∑ m ∈ S, W m := by rw [mul_sum]
      _ ≤ _ := by gcongr; exact hWs.sum_le_tsum _ fun m _ => hW0 m

lemma le_norm_latticePt_of_ne_zero {a : ℝ} (ha : 0 < a) {m : Fin d → ℤ} (hm : m ≠ 0) :
    a ≤ ‖latticePt d a m‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hm
  have h1 := abs_apply_le_norm (latticePt d a m) i
  rw [latticePt_apply, abs_mul, abs_of_pos ha] at h1
  have h2 : (1 : ℝ) ≤ |(m i : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hi
  nlinarith

/-- **Shifted power sums** `∑_{|am| ≤ R} (1+|am|)^{-s} ≤ C e_{d-s}(R)`, any dimension `d ≥ 0`, any `s`. -/
lemma sum_one_add_rpow_rateE {a : ℝ} (ha : 0 < a) (s : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ R, Real.exp 1 ≤ R → ∀ T : Finset (Fin d → ℤ), (∀ m ∈ T, ‖latticePt d a m‖ ≤ R) →
      ∑ m ∈ T, (1 + ‖latticePt d a m‖) ^ (-s) ≤ C * rateE ((d : ℝ) - s) R := by
  classical
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    refine ⟨1, zero_le_one, fun R hR T _ => ?_⟩
    have hT : T.card ≤ 1 := Finset.card_le_one.2 fun x _ y _ => Subsingleton.elim x y
    have h1 : ∀ m ∈ T, (1 + ‖latticePt 0 a m‖) ^ (-s) = 1 := by
      intro m _
      have : ‖latticePt 0 a m‖ = 0 := by
        rw [norm_eq_zero]; exact Subsingleton.elim _ _
      rw [this, add_zero, Real.one_rpow]
    rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one, one_mul]
    exact le_trans (by exact_mod_cast hT) (one_le_rateE _ hR)
  set a' := min a 1
  have ha' : 0 < a' := lt_min ha one_pos
  obtain ⟨C, hC0, hC⟩ := sum_rpow_rateE hd ha ha' s
  set c := (1 + 1 / a') ^ |s|
  have hia : 0 < 1 / a' := by positivity
  have hc1 : 1 ≤ c := Real.one_le_rpow (by linarith) (abs_nonneg _)
  refine ⟨1 + c * C, by positivity, fun R hR T hT => ?_⟩
  have hR1 : a' ≤ R := (min_le_right _ _).trans (le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hR)
  rw [← sum_filter_add_sum_filter_not T (fun m => m = 0)]
  have hz : ∑ m ∈ T.filter (fun m => m = 0), (1 + ‖latticePt d a m‖) ^ (-s) ≤ 1 := by
    have hcard : (T.filter fun m => m = 0).card ≤ 1 :=
      Finset.card_le_one.2 fun x hx y hy => by rw [(mem_filter.1 hx).2, (mem_filter.1 hy).2]
    have h1 : ∀ m ∈ T.filter (fun m => m = 0), (1 + ‖latticePt d a m‖) ^ (-s) = 1 := by
      intro m hm
      rw [(mem_filter.1 hm).2]
      have : latticePt d a 0 = 0 := by ext i; simp
      rw [this, norm_zero, add_zero, Real.one_rpow]
    rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hcard
  have hnz : ∑ m ∈ T.filter (fun m => ¬ m = 0), (1 + ‖latticePt d a m‖) ^ (-s) ≤
      c * ∑ m ∈ T.filter (fun m => ¬ m = 0), ‖latticePt d a m‖ ^ (-s) := by
    rw [mul_sum]
    refine sum_le_sum fun m hm => ?_
    set x := ‖latticePt d a m‖
    have hx : a' ≤ x := (min_le_left _ _).trans (le_norm_latticePt_of_ne_zero ha (mem_filter.1 hm).2)
    have hx0 : 0 < x := ha'.trans_le hx
    rcases le_or_gt 0 s with hs | hs
    · calc (1 + x) ^ (-s) ≤ x ^ (-s) := Real.rpow_le_rpow_of_nonpos hx0 (by linarith) (by linarith)
        _ ≤ c * x ^ (-s) := le_mul_of_one_le_left (Real.rpow_nonneg hx0.le _) hc1
    · have hle : 1 + x ≤ (1 + 1 / a') * x := by
        rw [add_mul, one_mul, div_mul_eq_mul_div, one_mul, add_comm]
        have : 1 ≤ x / a' := by rw [le_div_iff₀ ha']; linarith
        linarith
      calc (1 + x) ^ (-s) ≤ ((1 + 1 / a') * x) ^ (-s) := Real.rpow_le_rpow (by positivity) hle (by linarith)
        _ = c * x ^ (-s) := by
            rw [Real.mul_rpow (by positivity) hx0.le]; simp only [c, abs_of_neg hs]
  have hb := hC R hR1 hR (T.filter fun m => ¬ m = 0) fun m hm =>
    ⟨(min_le_left _ _).trans (le_norm_latticePt_of_ne_zero ha (mem_filter.1 hm).2), hT m (mem_filter.1 hm).1⟩
  have h1 := one_le_rateE ((d : ℝ) - s) hR
  have hc0 : 0 ≤ c := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hb hc0]

lemma norm_latticePt_sq_succ {d' : ℕ} (a : ℝ) (m : Fin (d' + 1) → ℤ) :
    ‖latticePt (d' + 1) a m‖ ^ 2 = (a * (m 0 : ℝ)) ^ 2 + ‖latticePt d' a (Fin.tail m)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp [latticePt_apply, Fin.tail, ← abs_mul, sq_abs]

lemma norm_latticePt_le_tail_add {d' : ℕ} (a : ℝ) (m : Fin (d' + 1) → ℤ) :
    ‖latticePt (d' + 1) a m‖ ≤ |a * (m 0 : ℝ)| + ‖latticePt d' a (Fin.tail m)‖ := by
  have h := norm_latticePt_sq_succ a m
  have h0 : 0 ≤ |a * (m 0 : ℝ)| + ‖latticePt d' a (Fin.tail m)‖ := by positivity
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) h0 two_ne_zero).1 ?_
  rw [h, add_sq, sq_abs]
  nlinarith [abs_nonneg (a * (m 0 : ℝ)), norm_nonneg (latticePt d' a (Fin.tail m))]

/-- **The hyperplane slab** `{|a m₁| ≤ r, K₁ ≤ |am| ≤ R}` in dimension `d = d' + 1`: mass `≤ C e_{d-1-s}(R)`,
every real `s` (sharp version of `LatticeCounting.slab_sum_le`). -/
lemma slab_rateE {d' : ℕ} {a K₁ r : ℝ} (ha : 0 < a) (hK : 0 < K₁) (hr : 0 ≤ r) (s : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ R, Real.exp 1 ≤ R → ∀ S : Finset (Fin (d' + 1) → ℤ),
      (∀ m ∈ S, |a * (m 0 : ℝ)| ≤ r ∧ K₁ ≤ ‖latticePt (d' + 1) a m‖ ∧ ‖latticePt (d' + 1) a m‖ ≤ R) →
      ∑ m ∈ S, ‖latticePt (d' + 1) a m‖ ^ (-s) ≤ C * rateE ((d' : ℝ) - s) R := by
  classical
  obtain ⟨C', hC'0, hC'⟩ := sum_one_add_rpow_rateE (d := d') ha s
  set q : ℤ := ⌊r / a⌋
  set I : Finset ℤ := Finset.Icc (-q) q
  set cK := K₁ / (1 + K₁)
  have hcK : 0 < cK := by positivity
  set c := cK ^ (-s) + (1 + r) ^ (-s)
  have hc0 : 0 ≤ c := by positivity
  set W : (Fin d' → ℤ) → ℝ := fun m' => (1 + ‖latticePt d' a m'‖) ^ (-s)
  refine ⟨c * (I.card * C'), by positivity, fun R hR S hS => ?_⟩
  have hpt : ∀ m ∈ S, ‖latticePt (d' + 1) a m‖ ^ (-s) ≤ c * W (Fin.tail m) := by
    intro m hm
    obtain ⟨h0, hK1, -⟩ := hS m hm
    set x := ‖latticePt (d' + 1) a m‖
    set x' := ‖latticePt d' a (Fin.tail m)‖
    have hx0 : 0 ≤ x' := norm_nonneg _
    have hxx : x' ≤ x := norm_latticePt_tail_le a m
    have hxu : x ≤ r + x' := (norm_latticePt_le_tail_add a m).trans (by linarith)
    have hxpos : 0 < x := hK.trans_le hK1
    rcases le_or_gt 0 s with hs | hs
    · have hlow : cK * (1 + x') ≤ x := by
        simp only [cK]
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        rcases le_total K₁ x' with h | h <;> nlinarith
      calc x ^ (-s) ≤ (cK * (1 + x')) ^ (-s) := Real.rpow_le_rpow_of_nonpos (by positivity) hlow (by linarith)
        _ = cK ^ (-s) * W (Fin.tail m) := Real.mul_rpow hcK.le (by positivity)
        _ ≤ c * W (Fin.tail m) := by
            gcongr
            simp only [c]; linarith [Real.rpow_nonneg (by linarith : (0:ℝ) ≤ 1 + r) (-s)]
    · have hup : x ≤ (1 + r) * (1 + x') := by nlinarith
      calc x ^ (-s) ≤ ((1 + r) * (1 + x')) ^ (-s) := Real.rpow_le_rpow hxpos.le hup (by linarith)
        _ = (1 + r) ^ (-s) * W (Fin.tail m) := Real.mul_rpow (by linarith) (by positivity)
        _ ≤ c * W (Fin.tail m) := by
            gcongr
            simp only [c]; linarith [Real.rpow_nonneg hcK.le (-s)]
  have hmaps : ∀ m ∈ S, m 0 ∈ I := by
    intro m hm
    have h0 := (hS m hm).1
    rw [abs_mul, abs_of_pos ha, ← le_div_iff₀' ha, abs_le] at h0
    refine Finset.mem_Icc.2 ⟨?_, Int.le_floor.2 h0.2⟩
    have : -(m 0) ≤ q := Int.le_floor.2 (by push_cast; linarith [h0.1])
    linarith
  have hfib : ∀ i ∈ I, ∑ m ∈ S.filter (fun m => m 0 = i), W (Fin.tail m) ≤ C' * rateE ((d' : ℝ) - s) R := by
    intro i _
    have hinj : Set.InjOn (Fin.tail : (Fin (d' + 1) → ℤ) → (Fin d' → ℤ))
        ((S.filter fun m => m 0 = i : Finset _) : Set (Fin (d' + 1) → ℤ)) := by
      intro x hx y hy hxy
      have hx0 := (mem_filter.1 hx).2
      have hy0 := (mem_filter.1 hy).2
      rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y, hxy, hx0, hy0]
    rw [← sum_image (f := W) hinj]
    refine hC' R hR _ fun m' hm' => ?_
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hm'
    exact (norm_latticePt_tail_le a m).trans (hS m (mem_filter.1 hm).1).2.2
  have hrate := rateE_nonneg ((d' : ℝ) - s) hR
  calc ∑ m ∈ S, ‖latticePt (d' + 1) a m‖ ^ (-s) ≤ ∑ m ∈ S, c * W (Fin.tail m) := sum_le_sum hpt
    _ = c * ∑ i ∈ I, ∑ m ∈ S.filter (fun m => m 0 = i), W (Fin.tail m) := by
        rw [← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to hmaps]
    _ ≤ c * ∑ _i ∈ I, C' * rateE ((d' : ℝ) - s) R := by
        gcongr with i hi
        exact hfib i hi
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

/-- **The spherical shell** `{R - r < |am| ≤ R}`, every real `s`: mass `≤ C (1+R)^{d-1-s}`. -/
lemma shell_rateE (hd : 0 < d) {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (s : ℝ) :
    ∃ C, 0 ≤ C ∧ ∃ R₀, ∀ R ≥ R₀, ∀ S : Finset (Fin d → ℤ),
      (∀ m ∈ S, R - r < ‖latticePt d a m‖ ∧ ‖latticePt d a m‖ ≤ R) →
      ∑ m ∈ S, ‖latticePt d a m‖ ^ (-s) ≤ C * (1 + R) ^ ((d : ℝ) - 1 - s) := by
  obtain ⟨C, hC0, R₀, hC⟩ := shell_sum_le hd ha (γ := 0) le_rfl hr
  refine ⟨C * 4 ^ |s|, by positivity, max R₀ (2 * r + 1), fun R hR S hS => ?_⟩
  have hR1 : 2 * r + 1 ≤ R := le_of_max_le_right hR
  have hcard := hC R (le_of_max_le_left hR) S hS
  simp only [mul_zero, neg_zero, Real.rpow_zero, sum_const, nsmul_eq_mul, mul_one, sub_zero] at hcard
  have hw : ∀ m ∈ S, ‖latticePt d a m‖ ^ (-s) ≤ 4 ^ |s| * (1 + R) ^ (-s) := by
    intro m hm
    have h1 : (1 + R) / 4 ≤ ‖latticePt d a m‖ := by linarith [(hS m hm).1]
    have h2 : ‖latticePt d a m‖ ≤ 1 + R := by linarith [(hS m hm).2]
    rcases le_or_gt 0 s with hs | hs
    · calc ‖latticePt d a m‖ ^ (-s) ≤ ((1 + R) / 4) ^ (-s) :=
            Real.rpow_le_rpow_of_nonpos (by linarith) h1 (by linarith)
        _ = 4 ^ |s| * (1 + R) ^ (-s) := by
            rw [abs_of_nonneg hs, Real.div_rpow (by linarith) (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 4)]
            field_simp
    · calc ‖latticePt d a m‖ ^ (-s) ≤ (1 + R) ^ (-s) := Real.rpow_le_rpow (norm_nonneg _) h2 (by linarith)
        _ ≤ 4 ^ |s| * (1 + R) ^ (-s) :=
            le_mul_of_one_le_left (Real.rpow_nonneg (by linarith) _) (Real.one_le_rpow (by norm_num) (abs_nonneg _))
  calc ∑ m ∈ S, ‖latticePt d a m‖ ^ (-s) ≤ ∑ _m ∈ S, 4 ^ |s| * (1 + R) ^ (-s) := sum_le_sum hw
    _ = S.card * (4 ^ |s| * (1 + R) ^ (-s)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ C * (1 + R) ^ ((d : ℝ) - 1) * (4 ^ |s| * (1 + R) ^ (-s)) := by
        have := Real.rpow_nonneg (by linarith : (0:ℝ) ≤ 1 + R) (-s)
        gcongr
    _ = _ := by
        rw [show (d : ℝ) - 1 - s = ((d : ℝ) - 1) + (-s) by ring, Real.rpow_add (by linarith)]; ring

/-- `e_a(R + b) ≤ C e_a(R)` for `0 ≤ b ≤ R`, `R ≥ e`. -/
lemma rateE_add_le (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    ∃ C, 0 ≤ C ∧ ∀ R, b ≤ R → Real.exp 1 ≤ R → rateE a (R + b) ≤ C * rateE a R := by
  refine ⟨2 ^ |a| + 2, by positivity, fun R hbR hR => ?_⟩
  have hR1 : 1 ≤ R := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hR
  have h1 := one_le_rateE a hR
  by_cases ha : 0 < a
  · rw [rateE_of_pos ha, abs_of_pos ha]
    have : (R + b) ^ a ≤ 2 ^ a * R ^ a := by
      rw [← Real.mul_rpow (by norm_num) (by linarith)]
      exact Real.rpow_le_rpow (by linarith) (by linarith) ha.le
    have := Real.rpow_nonneg (by linarith : (0:ℝ) ≤ R) a
    nlinarith
  · by_cases h0 : a = 0
    · subst h0
      rw [rateE_zero]
      simp only [abs_zero, Real.rpow_zero]
      have hl : 1 ≤ Real.log R := by rw [Real.le_log_iff_exp_le (by linarith)]; exact hR
      have : Real.log (R + b) ≤ Real.log 2 + Real.log R := by
        rw [← Real.log_mul (by norm_num) (by linarith)]
        exact Real.log_le_log (by linarith) (by linarith)
      have h2 : Real.log 2 < 1 := by
        have := Real.log_two_lt_d9; linarith
      nlinarith
    · rw [rateE_of_neg (lt_of_le_of_ne (not_lt.1 ha) h0)]
      have : (1 : ℝ) ≤ 2 ^ |a| := Real.one_le_rpow (by norm_num) (abs_nonneg _)
      linarith

/-- `|ω| ≍ |k|` near `k`: if `|ω - k| ≤ θ|k|`, `0 ≤ θ < 1`, `|t| ≤ M`, then `|ω|^t ≤ (1-θ)^{-M} |k|^t`. -/
lemma rpow_norm_le_of_near {E : Type*} [NormedAddCommGroup E] {ω k : E} {θ t M : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) (hk : 0 < ‖k‖) (hωk : ‖ω - k‖ ≤ θ * ‖k‖) (htM : |t| ≤ M) :
    ‖ω‖ ^ t ≤ (1 - θ) ^ (-M) * ‖k‖ ^ t := by
  have h1 := norm_sub_norm_le k ω
  have h2 := norm_sub_norm_le ω k
  rw [norm_sub_rev] at h1
  have hθ : 0 < 1 - θ := by linarith
  have hlow : (1 - θ) * ‖k‖ ≤ ‖ω‖ := by nlinarith
  have hu0 : 0 < ‖ω‖ := lt_of_lt_of_le (by positivity) hlow
  have hup : ‖ω‖ ≤ (1 - θ)⁻¹ * ‖k‖ := by
    rw [inv_mul_eq_div, le_div_iff₀ hθ]; nlinarith
  have hM : (1 - θ) ^ (-|t|) ≤ (1 - θ) ^ (-M) :=
    Real.rpow_le_rpow_of_exponent_ge hθ (by linarith) (by linarith)
  have hkt := Real.rpow_nonneg hk.le t
  rcases le_or_gt 0 t with ht | ht
  · calc ‖ω‖ ^ t ≤ ((1 - θ)⁻¹ * ‖k‖) ^ t := Real.rpow_le_rpow hu0.le hup ht
      _ = (1 - θ) ^ (-|t|) * ‖k‖ ^ t := by
          rw [Real.mul_rpow (by positivity) hk.le, Real.inv_rpow hθ.le, abs_of_nonneg ht,
            Real.rpow_neg hθ.le]
      _ ≤ _ := by gcongr
  · calc ‖ω‖ ^ t ≤ ((1 - θ) * ‖k‖) ^ t := Real.rpow_le_rpow_of_nonpos (by positivity) hlow ht.le
      _ = (1 - θ) ^ (-|t|) * ‖k‖ ^ t := by
          rw [Real.mul_rpow hθ.le hk.le, abs_of_neg ht, neg_neg]
      _ ≤ _ := by gcongr

/-- The frontier of `Ω_N` lies on the two spheres and the hyperplane `ω₁ = 0`. -/
lemma frontier_OmegaN_cases (hd : 0 < d) {K₀ N : ℝ} {x : Freq d} (hx : x ∈ frontier (OmegaN hd K₀ N)) :
    K₀ ≤ ‖x‖ ∧ ‖x‖ ≤ N ∧ (‖x‖ = K₀ ∨ ‖x‖ = N ∨ x ⟨0, hd⟩ = 0) := by
  have hc := hx.1
  obtain ⟨h1, h2⟩ := closure_OmegaN_subset hd K₀ N hc
  refine ⟨h1, h2, ?_⟩
  have hx0 : 0 ≤ x ⟨0, hd⟩ := by
    have : closure (OmegaN hd K₀ N) ⊆ {ω : Freq d | 0 ≤ ω ⟨0, hd⟩} :=
      closure_minimal (fun ω hω => hω.1.le) (isClosed_le continuous_const (continuous_coord _))
    exact this hc
  by_contra hne
  push Not at hne
  obtain ⟨hK, hN, h0⟩ := hne
  have hU : IsOpen {ω : Freq d | 0 < ω ⟨0, hd⟩ ∧ K₀ < ‖ω‖ ∧ ‖ω‖ < N} := by
    have := ((isOpen_lt continuous_const (continuous_coord _)).inter
      ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)) :
      IsOpen ({ω : Freq d | 0 < ω ⟨0, hd⟩} ∩ ({ω : Freq d | K₀ < ‖ω‖} ∩ {ω : Freq d | ‖ω‖ < N})))
    exact this
  have hsub : {ω : Freq d | 0 < ω ⟨0, hd⟩ ∧ K₀ < ‖ω‖ ∧ ‖ω‖ < N} ⊆ OmegaN hd K₀ N :=
    fun ω hω => ⟨hω.1, hω.2.1.le, hω.2.2.le⟩
  exact hx.2 (interior_maximal hsub hU ⟨lt_of_le_of_ne hx0 (Ne.symm h0), lt_of_le_of_ne h1 (Ne.symm hK),
    lt_of_le_of_ne h2 hN⟩)

lemma sum_le_three_filter {ι : Type*} (S : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ S, 0 ≤ f i) (P Q R : ι → Prop)
    [DecidablePred P] [DecidablePred Q] [DecidablePred R] (h : ∀ i ∈ S, P i ∨ Q i ∨ R i) :
    ∑ i ∈ S, f i ≤ ∑ i ∈ S.filter P, f i + ∑ i ∈ S.filter Q, f i + ∑ i ∈ S.filter R, f i := by
  simp only [sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have := hf i hi
  rcases h i hi with h | h | h <;> split_ifs <;> linarith

/-- `lem_lattice_rate` with the size bounds needed only on `K₀ - 2ρ ≤ |ω| ≤ N + 2ρ` (the general form). -/
theorem lem_lattice_rate_local (hd : 0 < d) {L K₀ : ℝ} (hL : 0 < L)
    (hK : 2 * (2 * π / L * √d / 2) < K₀) (s : ℝ) :
    ∃ C, 0 ≤ C ∧ ∃ N₀, ∀ N, N₀ ≤ N → ∀ (F : Freq d → ℝ) (A : ℝ), 0 ≤ A →
      (∀ ω : Freq d, K₀ - 2 * (2 * π / L * √d / 2) ≤ ‖ω‖ → DifferentiableAt ℝ F ω) →
      (∀ ω : Freq d, K₀ - 2 * (2 * π / L * √d / 2) ≤ ‖ω‖ → ‖ω‖ ≤ N + 2 * (2 * π / L * √d / 2) →
        |F ω| ≤ A * ‖ω‖ ^ (-s) ∧ ‖fderiv ℝ F ω‖ ≤ A * ‖ω‖ ^ (-s - 1)) →
      |∑ m ∈ freqSet d L K₀ N, F (freqPt L m) - (L / (2 * π)) ^ d * ∫ ω in OmegaN hd K₀ N, F ω| ≤
        C * A * rateE ((d : ℝ) - 1 - s) N := by
  classical
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  set a := 2 * π / L with ha_def
  have ha : 0 < a := by positivity
  set ρ := a * √((d' + 1 : ℕ) : ℝ) / 2 with hρ_def
  have hρ : 0 < ρ := by
    have : 0 < √((d' + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
    positivity
  have hK0 : 0 < K₀ := by linarith
  set K₁ := K₀ - ρ
  have hK₁ : ρ < K₁ := by simp only [K₁]; linarith
  have hK₁0 : 0 < K₁ := by linarith
  set θ := ρ / K₁
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ < 1 := (div_lt_one hK₁0).2 hK₁
  set M := |s| + 1
  set c := (1 - θ) ^ (-M)
  have hc : 0 ≤ c := Real.rpow_nonneg (by linarith) _
  have hcast : (((d' + 1 : ℕ) : ℝ) - 1 - s) = (d' : ℝ) - s := by push_cast; ring
  obtain ⟨Cg, hCg0, hCg⟩ := sum_rpow_rateE (Nat.succ_pos d') ha hK0 (s + 1)
  obtain ⟨Cin, hCin0, hCin⟩ := sum_rpow_rateE (Nat.succ_pos d') ha hK₁0 s
  set R1 := max (K₀ + ρ) (Real.exp 1)
  set Din := Cin * rateE (((d' + 1 : ℕ) : ℝ) - s) R1
  have hDin : 0 ≤ Din := mul_nonneg hCin0 (rateE_nonneg _ (le_max_right _ _))
  obtain ⟨Csh, hCsh0, R₀, hsh⟩ := shell_rateE (Nat.succ_pos d') ha (r := 2 * ρ + 1) (by linarith) s
  obtain ⟨C2, hC20, h2⟩ := add_rpow_le_rateE (((d' + 1 : ℕ) : ℝ) - 1 - s) (b := 1 + ρ) (by linarith)
  obtain ⟨Csl, hCsl0, hsl⟩ := slab_rateE (d' := d') ha hK₁0 hρ.le s
  obtain ⟨C3, hC30, h3⟩ := rateE_add_le ((d' : ℝ) - s) hρ.le
  refine ⟨c * (ρ * Cg + Din + Csh * C2 + Csl * C3), by positivity,
    max (max K₀ (Real.exp 1)) (max (1 + ρ) R₀), fun N hN F A hA hFd0 hF => ?_⟩
  have hNK : K₀ ≤ N := le_trans (le_max_left _ _) (le_max_left _ _ |>.trans hN)
  have hNe : Real.exp 1 ≤ N := le_trans (le_max_right _ _) (le_max_left _ _ |>.trans hN)
  have hN1 : 1 + ρ ≤ N := le_trans (le_max_left _ _) (le_max_right _ _ |>.trans hN)
  have hNR : R₀ ≤ N := le_trans (le_max_right _ _) (le_max_right _ _ |>.trans hN)
  set r := rateE (((d' + 1 : ℕ) : ℝ) - 1 - s) N
  have hr1 : 1 ≤ r := one_le_rateE _ hNe
  -- `|ω| ≍ |k|` on the balls
  have hnear : ∀ k ω : Freq (d' + 1), K₁ ≤ ‖k‖ → ‖ω - k‖ ≤ ρ →
      K₀ - 2 * ρ ≤ ‖ω‖ ∧ ∀ t, |t| ≤ M → ‖ω‖ ^ t ≤ c * ‖k‖ ^ t := by
    intro k ω hk hωk
    have hk0 : 0 < ‖k‖ := hK₁0.trans_le hk
    refine ⟨?_, fun t ht => rpow_norm_le_of_near hθ0 hθ1 hk0 (hωk.trans ?_) ht⟩
    · have := norm_sub_norm_le k ω
      rw [norm_sub_rev] at this
      simp only [K₁] at hk; linarith
    · simp only [θ]; rw [div_mul_eq_mul_div, le_div_iff₀ hK₁0]; nlinarith
  have hMs : |-s| ≤ M := by rw [abs_neg]; simp only [M]; linarith
  have hMs1 : |-(s + 1)| ≤ M := by
    rw [abs_neg]; simp only [M]
    exact abs_le.2 ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩
  set G : (Fin (d' + 1) → ℤ) → ℝ := fun m => A * c * ‖freqPt L m‖ ^ (-(s + 1))
  set Fs : (Fin (d' + 1) → ℤ) → ℝ := fun m => A * c * ‖freqPt L m‖ ^ (-s)
  set Ω := OmegaN hd K₀ N
  set B : Finset (Fin (d' + 1) → ℤ) := (box (d' + 1) ⌈(N + ρ) / a⌉₊).filter fun m =>
    (closedBall (freqPt L m) ρ ∩ frontier Ω).Nonempty
  have hB : ∀ m, (closedBall (freqPt L m) ρ ∩ frontier Ω).Nonempty ↔ m ∈ B := by
    intro m
    refine ⟨fun h => mem_filter.2 ⟨mem_box_of_norm_le ha ?_, h⟩, fun h => (mem_filter.1 h).2⟩
    obtain ⟨x, hx1, hx2⟩ := h
    obtain ⟨-, hxN, -⟩ := frontier_OmegaN_cases hd hx2
    rw [mem_closedBall, dist_eq_norm] at hx1
    have := norm_sub_norm_le (freqPt L m) x
    rw [norm_sub_rev] at this
    linarith
  have hBprop : ∀ m ∈ B, K₁ ≤ ‖freqPt L m‖ ∧ ‖freqPt L m‖ ≤ N + ρ ∧
      (‖freqPt L m‖ ≤ K₀ + ρ ∨ N - ρ ≤ ‖freqPt L m‖ ∨ |a * (m 0 : ℝ)| ≤ ρ) := by
    intro m hm
    obtain ⟨x, hx1, hx2⟩ := (hB m).2 hm
    obtain ⟨hxK, hxN, hcase⟩ := frontier_OmegaN_cases hd hx2
    rw [mem_closedBall, dist_eq_norm] at hx1
    have h1 := norm_sub_norm_le (freqPt L m) x
    have h2 := norm_sub_norm_le x (freqPt L m)
    rw [norm_sub_rev] at h1
    refine ⟨by simp only [K₁]; linarith, by linarith, ?_⟩
    rcases hcase with h | h | h
    · left; linarith
    · right; left; linarith
    · right; right
      have hc0 := abs_apply_le_norm (x - freqPt L m) 0
      have e0 : (⟨0, hd⟩ : Fin (d' + 1)) = 0 := rfl
      rw [e0] at h
      rw [PiLp.sub_apply, h, zero_sub, abs_neg, latticePt_apply] at hc0
      linarith
  have hFd : ∀ ω : Freq (d' + 1), K₀ - 2 * ρ ≤ ‖ω‖ → DifferentiableAt ℝ F ω := hFd0
  have hG : ∀ m ∈ freqSet (d' + 1) L K₀ N, ∀ ω ∈ closedBall (freqPt L m) ρ, ‖fderiv ℝ F ω‖ ≤ G m := by
    intro m hm ω hω
    rw [mem_closedBall, dist_eq_norm] at hω
    have hk : K₁ ≤ ‖freqPt L m‖ := by
      have := ((mem_freqSet hL).1 hm).2.1; simp only [K₁]; linarith
    obtain ⟨hω0, hpow⟩ := hnear _ ω hk hω
    have e : -s - 1 = -(s + 1) := by ring
    have hup : ‖ω‖ ≤ N + 2 * ρ := by
      have := ((mem_freqSet hL).1 hm).2.2
      have := norm_le_norm_add_norm_sub' ω (freqPt L m)
      linarith
    have := (hF ω hω0 hup).2
    rw [e] at this
    calc ‖fderiv ℝ F ω‖ ≤ A * ‖ω‖ ^ (-(s + 1)) := this
      _ ≤ A * (c * ‖freqPt L m‖ ^ (-(s + 1))) := mul_le_mul_of_nonneg_left (hpow _ hMs1) hA
      _ = G m := by simp only [G]; ring
  have hFs : ∀ m ∈ B, ∀ ω ∈ latticeCell (d' + 1) a m, |F ω| ≤ Fs m := by
    intro m hm ω hω
    have hb : dist ω (freqPt L m) ≤ ρ := latticeCell_subset_closedBall ha m hω
    rw [dist_eq_norm] at hb
    obtain ⟨hω0, hpow⟩ := hnear _ ω (hBprop m hm).1 hb
    have hup : ‖ω‖ ≤ N + 2 * ρ := by
      have := (hBprop m hm).2.1
      have := norm_le_norm_add_norm_sub' ω (freqPt L m)
      linarith
    calc |F ω| ≤ A * ‖ω‖ ^ (-s) := (hF ω hω0 hup).1
      _ ≤ A * (c * ‖freqPt L m‖ ^ (-s)) := mul_le_mul_of_nonneg_left (hpow _ hMs) hA
      _ = Fs m := by simp only [Fs]; ring
  have hmain := lem_lattice_paper hd hL hK hFd G Fs hG B hB hFs
  -- the gradient sum
  have hSG : ∑ m ∈ freqSet (d' + 1) L K₀ N, G m ≤ A * c * (Cg * r) := by
    simp only [G]
    rw [← mul_sum]
    gcongr
    have h := hCg N hNK hNe _ fun m hm => ⟨((mem_freqSet hL).1 hm).2.1, ((mem_freqSet hL).1 hm).2.2⟩
    have e : ((d' + 1 : ℕ) : ℝ) - (s + 1) = ((d' + 1 : ℕ) : ℝ) - 1 - s := by ring
    rwa [e] at h
  -- the boundary sum
  have hSB : ∑ m ∈ B, Fs m ≤ A * c * (Din + Csh * C2 * r + Csl * C3 * r) := by
    simp only [Fs]
    rw [← mul_sum]
    gcongr
    refine (sum_le_three_filter B _ (fun m _ => Real.rpow_nonneg (norm_nonneg _) _)
      (fun m => ‖freqPt L m‖ ≤ K₀ + ρ) (fun m => N - ρ ≤ ‖freqPt L m‖) (fun m => |a * (m 0 : ℝ)| ≤ ρ)
      fun m hm => (hBprop m hm).2.2).trans ?_
    gcongr ?_ + ?_ + ?_
    · exact hCin R1 (by simp only [R1, K₁]; linarith [le_max_left (K₀ + ρ) (Real.exp 1)])
        (le_max_right _ _) _ fun m hm => ⟨(hBprop m (mem_filter.1 hm).1).1,
          (mem_filter.1 hm).2.trans (le_max_left _ _)⟩
    · have h := hsh (N + ρ) (by linarith) (B.filter fun m => N - ρ ≤ ‖freqPt L m‖) fun m hm =>
        ⟨by linarith [(mem_filter.1 hm).2], (hBprop m (mem_filter.1 hm).1).2.1⟩
      have e : 1 + (N + ρ) = (1 + ρ) + N := by ring
      rw [e] at h
      have h' := h2 N hN1 hNe
      calc _ ≤ Csh * ((1 + ρ) + N) ^ (((d' + 1 : ℕ) : ℝ) - 1 - s) := h
        _ ≤ Csh * (C2 * r) := mul_le_mul_of_nonneg_left h' hCsh0
        _ = Csh * C2 * r := by ring
    · have h := hsl (N + ρ) (by linarith) (B.filter fun m => |a * (m 0 : ℝ)| ≤ ρ) fun m hm =>
        ⟨(mem_filter.1 hm).2, (hBprop m (mem_filter.1 hm).1).1, (hBprop m (mem_filter.1 hm).1).2.1⟩
      have h' := h3 N (by linarith) hNe
      have er : r = rateE ((d' : ℝ) - s) N := by simp only [r]; rw [hcast]
      rw [er]
      calc _ ≤ Csl * rateE ((d' : ℝ) - s) (N + ρ) := h
        _ ≤ Csl * (C3 * rateE ((d' : ℝ) - s) N) := mul_le_mul_of_nonneg_left h' hCsl0
        _ = _ := by ring
  have hAc : 0 ≤ A * c := mul_nonneg hA hc
  calc _ ≤ ρ * ∑ m ∈ freqSet (d' + 1) L K₀ N, G m + ∑ m ∈ B, Fs m := hmain
    _ ≤ ρ * (A * c * (Cg * r)) + A * c * (Din + Csh * C2 * r + Csl * C3 * r) := by
        gcongr
    _ ≤ ρ * (A * c * (Cg * r)) + A * c * (Din * r + Csh * C2 * r + Csl * C3 * r) := by
        gcongr; exact le_mul_of_one_le_right hDin hr1
    _ = c * (ρ * Cg + Din + Csh * C2 + Csl * C3) * A * r := by ring

/-- **Lemma `lem:lattice`, "in particular"**: if `F` is differentiable on `{|ω| ≥ K₀ - 2ρ}` with `|F(ω)| ≤ A|ω|^{-s}`
and `‖DF(ω)‖ ≤ A|ω|^{-s-1}` there, then `|∑_{𝒦_N} F(k) - (L/2π)^d ∫_{Ω_N} F| ≤ C A e_{d-1-s}(N)` for `N ≥ N₀`, with
`C, N₀` depending only on `d, L, K₀, s`. Every real `s` is allowed (the paper: `s ≤ d`). -/
theorem lem_lattice_rate (hd : 0 < d) {L K₀ : ℝ} (hL : 0 < L)
    (hK : 2 * (2 * π / L * √d / 2) < K₀) (s : ℝ) :
    ∃ C, 0 ≤ C ∧ ∃ N₀, ∀ N, N₀ ≤ N → ∀ (F : Freq d → ℝ) (A : ℝ), 0 ≤ A →
      (∀ ω : Freq d, K₀ - 2 * (2 * π / L * √d / 2) ≤ ‖ω‖ →
        DifferentiableAt ℝ F ω ∧ |F ω| ≤ A * ‖ω‖ ^ (-s) ∧ ‖fderiv ℝ F ω‖ ≤ A * ‖ω‖ ^ (-s - 1)) →
      |∑ m ∈ freqSet d L K₀ N, F (freqPt L m) - (L / (2 * π)) ^ d * ∫ ω in OmegaN hd K₀ N, F ω| ≤
        C * A * rateE ((d : ℝ) - 1 - s) N := by
  obtain ⟨C, hC0, N₀, hC⟩ := lem_lattice_rate_local hd hL hK s
  exact ⟨C, hC0, N₀, fun N hN F A hA hF => hC N hN F A hA (fun ω hω => (hF ω hω).1)
    (fun ω hω _ => (hF ω hω).2)⟩

/-- Product rule bound for `|ω|^{-s} φ(ω)`: `‖D(|·|^{-s}φ)(ω)‖ ≤ (1+|s|) A |ω|^{-s-1}` when `|φ| ≤ A`,
`‖Dφ(ω)‖ ≤ A|ω|^{-1}`. -/
lemma fderiv_rpow_mul_le {n : ℕ} {φ : Freq (n + 1) → ℝ} {ω : Freq (n + 1)} {s A : ℝ} (hω : ω ≠ 0)
    (hφ : DifferentiableAt ℝ φ ω) (hφA : |φ ω| ≤ A) (hDφ : ‖fderiv ℝ φ ω‖ ≤ A * ‖ω‖⁻¹) :
    DifferentiableAt ℝ (fun x => ‖x‖ ^ (-s) * φ x) ω ∧
      ‖fderiv ℝ (fun x => ‖x‖ ^ (-s) * φ x) ω‖ ≤ (1 + |s|) * A * ‖ω‖ ^ (-s - 1) := by
  have hpos : 0 < ‖ω‖ := norm_pos_iff.2 hω
  have hn : DifferentiableAt ℝ (fun x : Freq (n + 1) => ‖x‖) ω :=
    (contDiffAt_norm ℝ hω (n := 1)).differentiableAt one_ne_zero
  have hD1 : ‖fderiv ℝ (fun x : Freq (n + 1) => ‖x‖) ω‖ = 1 := norm_fderiv_norm hn
  have hg : HasFDerivAt (fun x : Freq (n + 1) => ‖x‖ ^ (-s))
      ((-s * ‖ω‖ ^ (-s - 1)) • fderiv ℝ (fun x : Freq (n + 1) => ‖x‖) ω) ω :=
    (Real.hasDerivAt_rpow_const (Or.inl hpos.ne')).comp_hasFDerivAt ω hn.hasFDerivAt
  have hprod : HasFDerivAt (fun x => ‖x‖ ^ (-s) * φ x) _ ω := hg.mul hφ.hasFDerivAt
  refine ⟨hprod.differentiableAt, ?_⟩
  rw [hprod.fderiv]
  have hA : 0 ≤ A := (abs_nonneg _).trans hφA
  have e : ‖ω‖ ^ (-s) * ‖ω‖⁻¹ = ‖ω‖ ^ (-s - 1) := by
    rw [Real.rpow_sub hpos, Real.rpow_one, div_eq_mul_inv]
  have hp := Real.rpow_nonneg hpos.le (-s - 1)
  calc ‖‖ω‖ ^ (-s) • fderiv ℝ φ ω + φ ω • ((-s * ‖ω‖ ^ (-s - 1)) • fderiv ℝ (fun x : Freq (n + 1) => ‖x‖) ω)‖
      ≤ ‖‖ω‖ ^ (-s) • fderiv ℝ φ ω‖ + ‖φ ω • ((-s * ‖ω‖ ^ (-s - 1)) •
          fderiv ℝ (fun x : Freq (n + 1) => ‖x‖) ω)‖ := norm_add_le _ _
    _ = ‖ω‖ ^ (-s) * ‖fderiv ℝ φ ω‖ + |φ ω| * (|s| * ‖ω‖ ^ (-s - 1)) := by
        rw [norm_smul, norm_smul, norm_smul, hD1, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg hpos.le _), abs_mul, abs_neg, abs_of_nonneg hp, mul_one]
    _ ≤ ‖ω‖ ^ (-s) * (A * ‖ω‖⁻¹) + A * (|s| * ‖ω‖ ^ (-s - 1)) := by
        gcongr
    _ = (1 + |s|) * A * ‖ω‖ ^ (-s - 1) := by
        rw [mul_left_comm, e]; ring

/-- **Lemma `lem:lattice`, "in particular", paper form**: `F = |ω|^{-s}φ` with `|φ| ≤ A`, `‖∇φ(ω)‖ ≤ A|ω|^{-1}`
(`φ` differentiable on `{|ω| ≥ K₀ - 2ρ}`): `|∑_{𝒦_N} F(k) - (L/2π)^d ∫_{Ω_N} F| ≤ C A e_{d-1-s}(N)`, `N ≥ N₀`. -/
theorem lem_lattice_rate_phi (hd : 0 < d) {L K₀ : ℝ} (hL : 0 < L)
    (hK : 2 * (2 * π / L * √d / 2) < K₀) (s : ℝ) :
    ∃ C, 0 ≤ C ∧ ∃ N₀, ∀ N, N₀ ≤ N → ∀ (φ : Freq d → ℝ) (A : ℝ), 0 ≤ A →
      (∀ ω : Freq d, K₀ - 2 * (2 * π / L * √d / 2) ≤ ‖ω‖ →
        DifferentiableAt ℝ φ ω ∧ |φ ω| ≤ A ∧ ‖fderiv ℝ φ ω‖ ≤ A * ‖ω‖⁻¹) →
      |∑ m ∈ freqSet d L K₀ N, ‖freqPt L m‖ ^ (-s) * φ (freqPt L m) -
          (L / (2 * π)) ^ d * ∫ ω in OmegaN hd K₀ N, ‖ω‖ ^ (-s) * φ ω| ≤
        C * A * rateE ((d : ℝ) - 1 - s) N := by
  obtain ⟨C, hC0, N₀, hC⟩ := lem_lattice_rate hd hL hK s
  refine ⟨C * (1 + |s|), by positivity, N₀, fun N hN φ A hA hφ => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hρ : 0 < 2 * π / L * √((n + 1 : ℕ) : ℝ) / 2 := by
    have : 0 < √((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
    positivity
  have h := hC N hN (fun x => ‖x‖ ^ (-s) * φ x) ((1 + |s|) * A) (by positivity) fun ω hω => by
    have hω0 : ω ≠ 0 := by
      rintro rfl; rw [norm_zero] at hω; linarith
    obtain ⟨h1, h2, h3⟩ := hφ ω hω
    obtain ⟨hdiff, hder⟩ := fderiv_rpow_mul_le (s := s) hω0 h1 h2 h3
    refine ⟨hdiff, ?_, hder⟩
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have := Real.rpow_nonneg (norm_nonneg ω) (-s)
    have : |φ ω| ≤ (1 + |s|) * A := le_trans h2 (le_mul_of_one_le_left hA (by linarith [abs_nonneg s]))
    calc ‖ω‖ ^ (-s) * |φ ω| ≤ ‖ω‖ ^ (-s) * ((1 + |s|) * A) := by gcongr
      _ = _ := by ring
  calc _ ≤ C * ((1 + |s|) * A) * rateE (((n + 1 : ℕ) : ℝ) - 1 - s) N := h
    _ = _ := by ring

end GaussianLean
