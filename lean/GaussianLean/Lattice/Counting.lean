import Mathlib
import GaussianLean.Lattice.HalfLattice
import GaussianLean.Lattice.ShellRiemannSums

/-!
# Lattice counting and power sums over balls, shells and the frequency sets `freqSet`
(used in the paper's Lemma `lem:noconc`,
Lemma `lem:G` and Proposition `prop:onestep`)

* `card_ball_le`, `sum_rpow_ball_le`: `#{0 < |am| ≤ R} ≤ CR^d`, `∑_{0<|am|≤R}|am|^{-s} ≤ CR^{d-s}` (`0 ≤ s < d`);
* `sum_rpow_neg_d_dyadic`, `sum_rpow_neg_d_le`: dyadic shells for `s = d` (the `log` rate);
* `shell_sum_le`, `slab_sum_le`: spherical shells and slabs along a coordinate hyperplane;
* `sum_rpow_freqSet_le`, `env_mass_freqSet`, `layer_ratio_tendsto`, `powerEnvelope_inputs`: power envelopes
  `|k|^{-2γ}` on `freqSet` (mass `O(rate)`, vanishing boundary layers), `envRate d γ R = R^{d-2γ}` or `log R`;
* `card_annulus_lower`: `#{k ∈ freqSet : aR < |k| < bR} ≥ cR^d` eventually;

The original module docstrings follow, as section headers.
-/

/-! ## Lattice counting for Lemma `lem:noconc` on the frequency sets `𝒦_N`
(paper: Lemma `lem:noconc` and its proof: "`D_{N,ii} ≍ ∑_k |k|^{-2γ_i}` … The layer `𝒮_r` consists of
points with `|k| ≤ K₀ + r`, of points within `r` of the sphere `|k| = N`, and of points within `r` of the boundary
hyperplane of the half lattice. The first part has vanishing mass …; the other two have mass
`O((r+1)N^{d-1-2γ_i})/D_{N,ii}`, respectively `O((r+1)∑_{k' ∈ Λ', |k'| ≤ N}(1+|k'|)^{-2γ_i})/D_{N,ii}` with `Λ'` a
`(d-1)`-dimensional lattice, and both ratios tend to `0`")

For the frequency sets `𝒦_R = {k ∈ Λ⁺ : K₀ ≤ |k| ≤ R}` (`freqSet`) and the power envelopes `|k|^{-2γ}`,
`0 ≤ 2γ ≤ d`, with a normalization `D_N ≥ c·rate(R_N)`, `rate(R) = R^{d-2γ}` (`2γ < d`) or `log R` (`2γ = d`):

* `sum_rpow_freqSet_le`: `∑_{𝒦_R} |k|^{-2γ} ≤ C·rate(R)` (for `2γ = d` by dyadic shells, `sum_rpow_neg_d_le`);
* `layer_rpow_ratio_tendsto`: `∑_{𝒮_r(𝒦_{R_N})} |k|^{-2γ} / D_N → 0` for every `r`, via the decomposition of the
  layer into a fixed finite set, a spherical shell (`shell_count_le`) and a slab along the hyperplane `k₁ = 0`
  (reduction to the `(d-1)`-dimensional lattice, `slab_sum_le`).
-/

open MeasureTheory Filter Finset GaussianLean Metric
open scoped Real Topology

namespace GaussianLean

variable {d : ℕ}

/-! ### Counting and power sums in balls -/

/-- Lattice points in a ball: `#{m ≠ 0 : |a m| ≤ R} ≤ C R^d`. -/
lemma card_ball_le (hd : 0 < d) {a : ℝ} (ha : 0 < a) :
    ∃ C, 0 ≤ C ∧ ∀ R ≥ 0, ∀ S : Finset (Fin d → ℤ), (∀ m ∈ S, m ≠ 0 ∧ ‖latticePt d a m‖ ≤ R) →
      (S.card : ℝ) ≤ C * R ^ d := by
  obtain ⟨C, hC0, hC⟩ := lattice_rpow_sum_le (d := d) le_rfl (by exact_mod_cast hd)
  refine ⟨C / a ^ d, by positivity, fun R hR S hS => ?_⟩
  have h := hC a ha R hR S hS
  simp only [neg_zero, Real.rpow_zero, sum_const, nsmul_eq_mul, mul_one, sub_zero, Real.rpow_natCast] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

/-- Power sums in balls, `0 ≤ s < d`: `∑_{0 < |a m| ≤ R} |a m|^{-s} ≤ C R^{d-s}`. -/
lemma sum_rpow_ball_le {a s : ℝ} (ha : 0 < a) (hs0 : 0 ≤ s) (hs : s < d) :
    ∃ C, 0 ≤ C ∧ ∀ R ≥ 0, ∀ S : Finset (Fin d → ℤ), (∀ m ∈ S, m ≠ 0 ∧ ‖latticePt d a m‖ ≤ R) →
      ∑ m ∈ S, ‖latticePt d a m‖ ^ (-s) ≤ C * R ^ ((d : ℝ) - s) := by
  obtain ⟨C, hC0, hC⟩ := lattice_rpow_sum_le (d := d) hs0 hs
  refine ⟨C / a ^ d, by positivity, fun R hR S hS => ?_⟩
  have h := hC a ha R hR S hS
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

lemma ne_zero_of_norm_ge {a K₀ : ℝ} (hK : 0 < K₀) {m : Fin d → ℤ} (h : K₀ ≤ ‖latticePt d a m‖) : m ≠ 0 := by
  rintro rfl
  have : latticePt d a 0 = 0 := by ext i; simp
  rw [this, norm_zero] at h; linarith

/-- **Dyadic shells**: `∑_{K₀ ≤ |a m| ≤ 2^J K₀} |a m|^{-d} ≤ C (J + 1)`. -/
lemma sum_rpow_neg_d_dyadic (hd : 0 < d) {a K₀ : ℝ} (ha : 0 < a) (hK : 0 < K₀) :
    ∃ C, 0 ≤ C ∧ ∀ J : ℕ, ∀ S : Finset (Fin d → ℤ),
      (∀ m ∈ S, K₀ ≤ ‖latticePt d a m‖ ∧ ‖latticePt d a m‖ ≤ 2 ^ J * K₀) →
      ∑ m ∈ S, ‖latticePt d a m‖ ^ (-(d : ℝ)) ≤ C * (J + 1) := by
  classical
  obtain ⟨Cc, hCc0, hCc⟩ := card_ball_le hd ha
  refine ⟨Cc * 2 ^ d, by positivity, fun J => ?_⟩
  induction J with
  | zero =>
    intro S hS
    have hcard := hCc K₀ hK.le S fun m hm => ⟨ne_zero_of_norm_ge hK (hS m hm).1, by simpa using (hS m hm).2⟩
    calc ∑ m ∈ S, ‖latticePt d a m‖ ^ (-(d : ℝ)) ≤ ∑ _m ∈ S, K₀ ^ (-(d : ℝ)) :=
          sum_le_sum fun m hm => Real.rpow_le_rpow_of_nonpos hK (hS m hm).1 (by simp)
      _ = S.card * K₀ ^ (-(d : ℝ)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ Cc * K₀ ^ d * K₀ ^ (-(d : ℝ)) := by gcongr
      _ = Cc := by
          rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hK]; simp
      _ ≤ Cc * 2 ^ d * ((0 : ℕ) + 1) := by
          simp only [CharP.cast_eq_zero, zero_add, mul_one]
          exact le_mul_of_one_le_right hCc0 (one_le_pow₀ (by norm_num))
  | succ J ih =>
    intro S hS
    have hsplit := Finset.sum_filter_add_sum_filter_not S (fun m => ‖latticePt d a m‖ ≤ 2 ^ J * K₀)
      (fun m => ‖latticePt d a m‖ ^ (-(d : ℝ)))
    rw [← hsplit]
    have h1 := ih (S.filter fun m => ‖latticePt d a m‖ ≤ 2 ^ J * K₀) fun m hm =>
      ⟨(hS m (mem_filter.1 hm).1).1, (mem_filter.1 hm).2⟩
    have hJ : 0 < (2 : ℝ) ^ J * K₀ := by positivity
    set T := S.filter fun m => ¬ ‖latticePt d a m‖ ≤ 2 ^ J * K₀
    have hcard := hCc (2 ^ (J + 1) * K₀) (by positivity) T fun m hm =>
      ⟨ne_zero_of_norm_ge hK (hS m (mem_filter.1 hm).1).1, (hS m (mem_filter.1 hm).1).2⟩
    have h2 : ∑ m ∈ T, ‖latticePt d a m‖ ^ (-(d : ℝ)) ≤ Cc * 2 ^ d := by
      calc ∑ m ∈ T, ‖latticePt d a m‖ ^ (-(d : ℝ)) ≤ ∑ _m ∈ T, (2 ^ J * K₀) ^ (-(d : ℝ)) :=
            sum_le_sum fun m hm => Real.rpow_le_rpow_of_nonpos hJ (not_le.1 (mem_filter.1 hm).2).le (by simp)
        _ = T.card * (2 ^ J * K₀) ^ (-(d : ℝ)) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ Cc * (2 ^ (J + 1) * K₀) ^ d * (2 ^ J * K₀) ^ (-(d : ℝ)) := by gcongr
        _ = Cc * 2 ^ d := by
            rw [show (2 : ℝ) ^ (J + 1) * K₀ = 2 * (2 ^ J * K₀) by ring, mul_pow, mul_assoc, mul_assoc,
              ← Real.rpow_natCast (2 ^ J * K₀), ← Real.rpow_add hJ]
            simp
    push_cast
    linarith

/-- **Logarithmic power sums**: `∑_{K₀ ≤ |a m| ≤ R} |a m|^{-d} ≤ C (1 + log R)` for `R ≥ K₀`, `R ≥ 1`. -/
lemma sum_rpow_neg_d_le (hd : 0 < d) {a K₀ : ℝ} (ha : 0 < a) (hK : 0 < K₀) :
    ∃ C, 0 ≤ C ∧ ∀ R, K₀ ≤ R → 1 ≤ R → ∀ S : Finset (Fin d → ℤ),
      (∀ m ∈ S, K₀ ≤ ‖latticePt d a m‖ ∧ ‖latticePt d a m‖ ≤ R) →
      ∑ m ∈ S, ‖latticePt d a m‖ ^ (-(d : ℝ)) ≤ C * (1 + Real.log R) := by
  obtain ⟨C, hC0, hC⟩ := sum_rpow_neg_d_dyadic hd ha hK
  refine ⟨C * (2 + |Real.log K₀| / Real.log 2 + 1 / Real.log 2), by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity, fun R hKR hR1 S hS => ?_⟩
  set J := ⌈Real.logb 2 (R / K₀)⌉₊
  have hRK : 0 < R / K₀ := div_pos (by linarith) hK
  have hJ : R ≤ 2 ^ J * K₀ := by
    have h1 : Real.logb 2 (R / K₀) ≤ J := Nat.le_ceil _
    rw [Real.logb_le_iff_le_rpow (by norm_num) hRK, Real.rpow_natCast, div_le_iff₀ hK] at h1
    exact h1
  have h := hC J S fun m hm => ⟨(hS m hm).1, (hS m hm).2.trans hJ⟩
  refine h.trans ?_
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hJle : (J : ℝ) ≤ Real.logb 2 (R / K₀) + 1 := (Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num)
    ((one_le_div hK).2 hKR))).le
  have hlogb : Real.logb 2 (R / K₀) ≤ (Real.log R + |Real.log K₀|) / Real.log 2 := by
    rw [Real.logb, Real.log_div (by linarith) hK.ne']
    gcongr
    linarith [neg_abs_le (Real.log K₀)]
  have hlogR : 0 ≤ Real.log R := Real.log_nonneg hR1
  calc C * ((J : ℝ) + 1) ≤ C * ((Real.log R + |Real.log K₀|) / Real.log 2 + 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hC0
    _ ≤ C * (2 + |Real.log K₀| / Real.log 2 + 1 / Real.log 2) * (1 + Real.log R) := by
        rw [mul_assoc]
        gcongr
        have e : (Real.log R + |Real.log K₀|) / Real.log 2 = Real.log R * (1 / Real.log 2) +
            |Real.log K₀| / Real.log 2 := by ring
        rw [e]
        have h1 : 0 ≤ |Real.log K₀| / Real.log 2 := by positivity
        have h2 : 0 ≤ 1 / Real.log 2 := by positivity
        nlinarith

/-! ### The three parts of a boundary layer -/

/-- `y^{n+1} - x^{n+1} ≤ (n+1)(y-x) y^n` for `0 ≤ x ≤ y`. -/
lemma pow_succ_sub_pow_succ_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (n : ℕ) :
    y ^ (n + 1) - x ^ (n + 1) ≤ (n + 1) * (y - x) * y ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hy : 0 ≤ y := hx.trans hxy
    have h1 : x ^ (n + 1) ≤ y ^ (n + 1) := pow_le_pow_left₀ hx hxy _
    have e : y ^ (n + 1 + 1) - x ^ (n + 1 + 1) = y * (y ^ (n + 1) - x ^ (n + 1)) + x ^ (n + 1) * (y - x) := by
      ring
    rw [e]
    have h2 : y * (y ^ (n + 1) - x ^ (n + 1)) ≤ y * ((n + 1) * (y - x) * y ^ n) := mul_le_mul_of_nonneg_left ih hy
    have h3 : x ^ (n + 1) * (y - x) ≤ y ^ (n + 1) * (y - x) := mul_le_mul_of_nonneg_right h1 (by linarith)
    push_cast
    have : y * ((n + 1) * (y - x) * y ^ n) + y ^ (n + 1) * (y - x) = (n + 1 + 1) * (y - x) * y ^ (n + 1) := by
      ring
    linarith

/-- The fixed finite part `{K₀ ≤ |k| ≤ K₀ + r}`. -/
lemma inner_sum_le (hd : 0 < d) {a K₀ γ r : ℝ} (ha : 0 < a) (hK : 0 < K₀) (hγ : 0 ≤ γ) (hr : 0 ≤ r) :
    ∃ C, 0 ≤ C ∧ ∀ S : Finset (Fin d → ℤ), (∀ m ∈ S, K₀ ≤ ‖latticePt d a m‖ ∧ ‖latticePt d a m‖ ≤ K₀ + r) →
      ∑ m ∈ S, ‖latticePt d a m‖ ^ (-(2 * γ)) ≤ C := by
  obtain ⟨Cc, hCc0, hCc⟩ := card_ball_le hd ha
  refine ⟨Cc * (K₀ + r) ^ d * K₀ ^ (-(2 * γ)), by positivity, fun S hS => ?_⟩
  have hcard := hCc (K₀ + r) (by linarith) S fun m hm => ⟨ne_zero_of_norm_ge hK (hS m hm).1, (hS m hm).2⟩
  calc ∑ m ∈ S, ‖latticePt d a m‖ ^ (-(2 * γ)) ≤ ∑ _m ∈ S, K₀ ^ (-(2 * γ)) :=
        sum_le_sum fun m hm => Real.rpow_le_rpow_of_nonpos hK (hS m hm).1 (by linarith)
    _ = S.card * K₀ ^ (-(2 * γ)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by gcongr

/-- **The spherical shell** `{R - r < |k| ≤ R}`: mass `O((1+R)^{d-1-2γ})`. -/
lemma shell_sum_le (hd : 0 < d) {a γ r : ℝ} (ha : 0 < a) (hγ : 0 ≤ γ) (hr : 0 ≤ r) :
    ∃ C, 0 ≤ C ∧ ∃ R₀, ∀ R ≥ R₀, ∀ S : Finset (Fin d → ℤ),
      (∀ m ∈ S, R - r < ‖latticePt d a m‖ ∧ ‖latticePt d a m‖ ≤ R) →
      ∑ m ∈ S, ‖latticePt d a m‖ ^ (-(2 * γ)) ≤ C * (1 + R) ^ ((d : ℝ) - 1 - 2 * γ) := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  set κ := a * √((d' + 1 : ℕ) : ℝ) / 2
  have hκ : 0 ≤ κ := by positivity
  set ω := unitBallVol (d' + 1)
  have hω : 0 ≤ ω := unitBallVol_nonneg
  refine ⟨ω * (d' + 1) * (r + 2 * κ) * (1 + κ) ^ d' / a ^ (d' + 1) * 4 ^ (2 * γ), by positivity,
    2 * r + 2 * κ + 1, fun R hR S hS => ?_⟩
  have hR1 : 1 ≤ R := by linarith
  have hRr : R / 2 ≤ R - r := by linarith
  -- counting
  have hcount := shell_count_le hd ha (κ := κ) le_rfl (show κ ≤ R - r by linarith) (show R - r ≤ R by linarith)
    S fun m hm => ⟨(hS m hm).1.le, (hS m hm).2⟩
  have hgeo := pow_succ_sub_pow_succ_le (x := R - r - κ) (y := R + κ) (by linarith) (by linarith) d'
  have hcard : (S.card : ℝ) ≤ ω * (d' + 1) * (r + 2 * κ) * (1 + κ) ^ d' / a ^ (d' + 1) * (1 + R) ^ d' := by
    have h1 : (R + κ) ^ d' ≤ ((1 + κ) * (1 + R)) ^ d' := pow_le_pow_left₀ (by linarith) (by nlinarith) _
    rw [mul_pow] at h1
    have h2 : a ^ (d' + 1) * (S.card : ℝ) ≤ ω * ((d' + 1) * (r + 2 * κ) * ((1 + κ) ^ d' * (1 + R) ^ d')) := by
      calc a ^ (d' + 1) * (S.card : ℝ) ≤ ((R + κ) ^ (d' + 1) - (R - r - κ) ^ (d' + 1)) * ω := hcount
        _ ≤ ((d' + 1) * (R + κ - (R - r - κ)) * (R + κ) ^ d') * ω :=
            mul_le_mul_of_nonneg_right hgeo hω
        _ = ω * ((d' + 1) * (r + 2 * κ) * (R + κ) ^ d') := by ring
        _ ≤ ω * ((d' + 1) * (r + 2 * κ) * ((1 + κ) ^ d' * (1 + R) ^ d')) := by
            gcongr
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  -- weights
  have hw : ∀ m ∈ S, ‖latticePt (d' + 1) a m‖ ^ (-(2 * γ)) ≤ 4 ^ (2 * γ) * (1 + R) ^ (-(2 * γ)) := by
    intro m hm
    have h1 : (1 + R) / 4 ≤ ‖latticePt (d' + 1) a m‖ := by linarith [(hS m hm).1]
    calc ‖latticePt (d' + 1) a m‖ ^ (-(2 * γ)) ≤ ((1 + R) / 4) ^ (-(2 * γ)) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) h1 (by linarith)
      _ = 4 ^ (2 * γ) * (1 + R) ^ (-(2 * γ)) := by
          rw [Real.div_rpow (by linarith) (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 4)]
          field_simp
  calc ∑ m ∈ S, ‖latticePt (d' + 1) a m‖ ^ (-(2 * γ)) ≤ ∑ _m ∈ S, 4 ^ (2 * γ) * (1 + R) ^ (-(2 * γ)) :=
        sum_le_sum hw
    _ = S.card * (4 ^ (2 * γ) * (1 + R) ^ (-(2 * γ))) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (ω * (d' + 1) * (r + 2 * κ) * (1 + κ) ^ d' / a ^ (d' + 1) * (1 + R) ^ d') *
          (4 ^ (2 * γ) * (1 + R) ^ (-(2 * γ))) := by gcongr
    _ = _ := by
        have e : (1 + R) ^ d' * (1 + R) ^ (-(2 * γ)) = (1 + R) ^ (((d' + 1 : ℕ) : ℝ) - 1 - 2 * γ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add (by linarith)]; push_cast; ring_nf
        rw [← e]; ring

/-- The `(d-1)`-dimensional projection does not increase norms. -/
lemma norm_latticePt_tail_le {d' : ℕ} (a : ℝ) (m : Fin (d' + 1) → ℤ) :
    ‖latticePt d' a (Fin.tail m)‖ ≤ ‖latticePt (d' + 1) a m‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  rw [Fin.sum_univ_succ]
  have : ∑ i : Fin d', ‖latticePt d' a (Fin.tail m) i‖ ^ 2 = ∑ i : Fin d', ‖latticePt (d' + 1) a m i.succ‖ ^ 2 := by
    simp [latticePt_apply, Fin.tail]
  rw [this]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- **The slab along the hyperplane** `{0 ≤ k₁ ≤ r}`: by projection to the `(d-1)`-dimensional lattice, its mass is
`O((1+R)^{max(0, d - 1/2 - 2γ)})` (`d = d' + 1`). -/
lemma slab_sum_le {d' : ℕ} {a K₀ γ r : ℝ} (ha : 0 < a) (hK : 0 < K₀) (hγ : 0 ≤ γ) :
    ∃ C, 0 ≤ C ∧ ∀ R ≥ 0, ∀ S : Finset (Fin (d' + 1) → ℤ),
      (∀ m ∈ S, 0 ≤ m 0 ∧ a * (m 0 : ℝ) ≤ r ∧ K₀ ≤ ‖latticePt (d' + 1) a m‖ ∧ ‖latticePt (d' + 1) a m‖ ≤ R) →
      ∑ m ∈ S, ‖latticePt (d' + 1) a m‖ ^ (-(2 * γ)) ≤ C * (1 + R) ^ (max 0 ((d' : ℝ) + 1 / 2 - 2 * γ)) := by
  classical
  set q : ℤ := ⌊r / a⌋
  set I : Finset ℤ := Finset.Icc 0 q
  set cK := K₀ / (1 + K₀)
  have hcK : 0 < cK := by positivity
  set W : (Fin d' → ℤ) → ℝ := fun m' => (1 + ‖latticePt d' a m'‖) ^ (-((d' : ℝ) + 1 / 2))
  have hWs : Summable W := summable_one_add_norm_lattice ha (by linarith)
  have hW0 : ∀ m', 0 ≤ W m' := fun m' => Real.rpow_nonneg (by positivity) _
  set Lc := ∑' m', W m'
  set e := max 0 ((d' : ℝ) + 1 / 2 - 2 * γ)
  have hLc : 0 ≤ Lc := tsum_nonneg hW0
  refine ⟨cK ^ (-(2 * γ)) * (I.card * Lc), by positivity, fun R hR S hS => ?_⟩
  -- pointwise
  have hpt : ∀ m ∈ S, ‖latticePt (d' + 1) a m‖ ^ (-(2 * γ)) ≤ cK ^ (-(2 * γ)) * (1 + R) ^ e * W (Fin.tail m) := by
    intro m hm
    obtain ⟨-, -, hK1, hR1⟩ := hS m hm
    set x := ‖latticePt d' a (Fin.tail m)‖
    have hx0 : 0 ≤ x := norm_nonneg _
    have hxm : x ≤ ‖latticePt (d' + 1) a m‖ := norm_latticePt_tail_le a m
    have hlow : cK * (1 + x) ≤ ‖latticePt (d' + 1) a m‖ := by
      simp only [cK]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      rcases le_total K₀ x with h | h <;> nlinarith
    calc ‖latticePt (d' + 1) a m‖ ^ (-(2 * γ)) ≤ (cK * (1 + x)) ^ (-(2 * γ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hlow (by linarith)
      _ = cK ^ (-(2 * γ)) * ((1 + x) ^ ((d' : ℝ) + 1 / 2 - 2 * γ) * W (Fin.tail m)) := by
          rw [Real.mul_rpow hcK.le (by positivity)]
          simp only [W, x]
          rw [← Real.rpow_add (by positivity)]; ring_nf
      _ ≤ cK ^ (-(2 * γ)) * ((1 + R) ^ e * W (Fin.tail m)) := by
          gcongr
          calc (1 + x) ^ ((d' : ℝ) + 1 / 2 - 2 * γ) ≤ (1 + x) ^ e :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_right _ _)
            _ ≤ (1 + R) ^ e := Real.rpow_le_rpow (by positivity) (by linarith) (le_max_left _ _)
      _ = _ := by ring
  -- fibers over the first coordinate
  have hmaps : ∀ m ∈ S, m 0 ∈ I := by
    intro m hm
    obtain ⟨h0, hr, -, -⟩ := hS m hm
    refine Finset.mem_Icc.2 ⟨h0, Int.le_floor.2 ?_⟩
    rw [le_div_iff₀ ha]; linarith
  have hfib : ∀ i ∈ I, ∑ m ∈ S.filter (fun m => m 0 = i), W (Fin.tail m) ≤ Lc := by
    intro i _
    have hinj : Set.InjOn (Fin.tail : (Fin (d' + 1) → ℤ) → (Fin d' → ℤ))
        ((S.filter fun m => m 0 = i : Finset _) : Set (Fin (d' + 1) → ℤ)) := by
      intro x hx y hy hxy
      have hx0 := (mem_filter.1 hx).2
      have hy0 := (mem_filter.1 hy).2
      rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y, hxy, hx0, hy0]
    rw [← sum_image (f := W) hinj]
    exact hWs.sum_le_tsum _ fun m' _ => hW0 m'
  calc ∑ m ∈ S, ‖latticePt (d' + 1) a m‖ ^ (-(2 * γ)) ≤ ∑ m ∈ S, cK ^ (-(2 * γ)) * (1 + R) ^ e * W (Fin.tail m) :=
        sum_le_sum hpt
    _ = cK ^ (-(2 * γ)) * (1 + R) ^ e * ∑ i ∈ I, ∑ m ∈ S.filter (fun m => m 0 = i), W (Fin.tail m) := by
        rw [← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to hmaps]
    _ ≤ cK ^ (-(2 * γ)) * (1 + R) ^ e * ∑ _i ∈ I, Lc := by
        gcongr with i hi
        exact hfib i hi
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

/-! ### The frequency sets -/

/-- The growth rate of `D_{N,jj}`: `R^{d-2γ}` if `2γ < d`, `log R` if `2γ = d` (Theorem `thm:clt`). -/
noncomputable def envRate (d : ℕ) (γ R : ℝ) : ℝ := if 2 * γ < d then R ^ ((d : ℝ) - 2 * γ) else Real.log R

/-- The three parts of a boundary layer of `𝒦_R`. -/
lemma bdryLayer_freqSet_cases (hd : 0 < d) {L K₀ R r : ℝ} (hL : 0 < L) {k : Fin d → ℤ}
    (hk : k ∈ bdryLayer (2 * π / L) (freqSet d L K₀ R) r) :
    k ∈ freqSet d L K₀ R ∧ (‖freqPt L k‖ ≤ K₀ + r ∨ R - r < ‖freqPt L k‖ ∨ 2 * π / L * (k ⟨0, hd⟩ : ℝ) ≤ r) := by
  obtain ⟨hkK, l, hlK, hlk⟩ := mem_bdryLayer.1 hk
  refine ⟨hkK, ?_⟩
  have hkK' := (mem_freqSet hL).1 hkK
  rw [mem_freqSet hL] at hlK
  have hdist : ‖freqPt L l - freqPt L k‖ ≤ r := by rwa [latticePt_sub]
  have h1 := norm_sub_norm_le (freqPt L l) (freqPt L k)
  have h2 := norm_sub_norm_le (freqPt L k) (freqPt L l)
  rw [norm_sub_rev] at h2
  by_cases hlex : lexPos l
  · by_cases hl0 : K₀ ≤ ‖freqPt L l‖
    · have hlR : R < ‖freqPt L l‖ := by
        by_contra h; exact hlK ⟨hlex, hl0, not_lt.1 h⟩
      right; left; linarith
    · left; linarith
  · right; right
    have hl0 : l ⟨0, hd⟩ ≤ 0 := by
      by_contra h
      exact hlex ⟨⟨0, hd⟩, not_le.1 h, fun j hj => absurd (Fin.lt_def.1 hj) (Nat.not_lt_zero _)⟩
    have hc := abs_apply_le_norm (freqPt L l - freqPt L k) ⟨0, hd⟩
    rw [latticePt_sub, latticePt_apply] at hc
    have ha : 0 < 2 * π / L := by positivity
    have : (2 * π / L) * ((k ⟨0, hd⟩ : ℝ) - (l ⟨0, hd⟩ : ℝ)) ≤ r := by
      have e : ((l - k) ⟨0, hd⟩ : ℝ) = (l ⟨0, hd⟩ : ℝ) - (k ⟨0, hd⟩ : ℝ) := by push_cast [Pi.sub_apply]; ring
      rw [e, abs_mul, abs_of_pos ha] at hc
      rw [latticePt_sub] at hdist
      nlinarith [neg_abs_le ((l ⟨0, hd⟩ : ℝ) - (k ⟨0, hd⟩ : ℝ)), hdist]
    have hl0' : ((l ⟨0, hd⟩ : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hl0
    nlinarith

/-- Ratios `C(1+R)^e / D → 0` when `D ≥ c·rate(R)` and `e` is below the rate exponent. -/
lemma rpow_ratio_tendsto {γ : ℝ} {R D : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hD : ∃ c > 0, ∀ᶠ N in atTop, c * envRate d γ (R N) ≤ D N) {C e : ℝ} (hC : 0 ≤ C)
    (he : if 2 * γ < d then e < (d : ℝ) - 2 * γ else e ≤ 0) :
    Tendsto (fun N => C * (1 + R N) ^ e / D N) atTop (𝓝 0) := by
  obtain ⟨c, hc, hDc⟩ := hD
  by_cases h2 : 2 * γ < d
  · simp only [h2, ite_true] at he
    set s := (d : ℝ) - 2 * γ
    have hs : 0 < s := by simp only [s]; linarith
    have hlim : Tendsto (fun N => C * 2 ^ |e| / c * R N ^ (-(s - e))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by linarith : 0 < s - e)).comp hR).const_mul (C * 2 ^ |e| / c)
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [hDc, hR.eventually_ge_atTop 1] with N hN hR1
      have hrate : 0 < envRate d γ (R N) := by
        simp only [envRate, h2, ite_true]; exact Real.rpow_pos_of_pos (by linarith) _
      have := Real.rpow_nonneg (by linarith : (0:ℝ) ≤ 1 + R N) e
      exact div_nonneg (by positivity) (by nlinarith)
    · filter_upwards [hDc, hR.eventually_ge_atTop 1] with N hN hR1
      have hRp : 0 < R N := by linarith
      have hrate : envRate d γ (R N) = R N ^ s := by simp only [envRate, h2, ite_true, s]
      rw [hrate] at hN
      have hRs : 0 < R N ^ s := Real.rpow_pos_of_pos hRp _
      have hpow : (1 + R N) ^ e ≤ 2 ^ |e| * R N ^ e := by
        rcases le_or_gt 0 e with he0 | he0
        · rw [abs_of_nonneg he0, ← Real.mul_rpow (by norm_num) hRp.le]
          exact Real.rpow_le_rpow (by linarith) (by linarith) he0
        · calc (1 + R N) ^ e ≤ R N ^ e := Real.rpow_le_rpow_of_nonpos hRp (by linarith) he0.le
            _ ≤ 2 ^ |e| * R N ^ e := le_mul_of_one_le_left (Real.rpow_nonneg hRp.le _)
                (Real.one_le_rpow (by norm_num) (abs_nonneg _))
      rw [div_le_iff₀ (by nlinarith)]
      calc C * (1 + R N) ^ e ≤ C * (2 ^ |e| * R N ^ e) := mul_le_mul_of_nonneg_left hpow hC
        _ = C * 2 ^ |e| / c * R N ^ (-(s - e)) * (c * R N ^ s) := by
            rw [show -(s - e) = e - s by ring, Real.rpow_sub hRp]
            field_simp
        _ ≤ C * 2 ^ |e| / c * R N ^ (-(s - e)) * D N := by
            gcongr
  · simp only [h2, ite_false] at he
    have hlog : Tendsto (fun N => Real.log (R N)) atTop atTop := Real.tendsto_log_atTop.comp hR
    have hlim : Tendsto (fun N => C / c * (Real.log (R N))⁻¹) atTop (𝓝 0) := by
      simpa using hlog.inv_tendsto_atTop.const_mul (C / c)
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [hDc, hlog.eventually_ge_atTop 1, hR.eventually_ge_atTop 0] with N hN hl hR0
      simp only [envRate, h2, ite_false] at hN
      have := Real.rpow_nonneg (by linarith : (0:ℝ) ≤ 1 + (R N)) e
      · exact div_nonneg (by positivity) (by nlinarith)
    · filter_upwards [hDc, hlog.eventually_ge_atTop 1, hR.eventually_ge_atTop 0] with N hN hl hR0
      simp only [envRate, h2, ite_false] at hN
      have hDp : 0 < D N := by nlinarith
      have hpow : (1 + R N) ^ e ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) he
      rw [div_le_iff₀ hDp]
      calc C * (1 + R N) ^ e ≤ C := mul_le_of_le_one_right hC hpow
        _ = C / c * (Real.log (R N))⁻¹ * (c * Real.log (R N)) := by field_simp
        _ ≤ C / c * (Real.log (R N))⁻¹ * D N := by gcongr

/-- **Envelope mass** (Lemma `lem:noconc`, `D_{N,ii} ≍ ∑_k |k|^{-2γ_i}`): `∑_{𝒦_R} |k|^{-2γ} ≤ C·rate(R)`. -/
lemma sum_rpow_freqSet_le (hd : 0 < d) {L K₀ γ : ℝ} (hL : 0 < L) (hK : 0 < K₀) (hγ : 0 ≤ γ)
    (hγd : 2 * γ ≤ d) : ∃ C, 0 ≤ C ∧ ∀ R, K₀ ≤ R → Real.exp 1 ≤ R →
      ∑ k ∈ freqSet d L K₀ R, ‖freqPt L k‖ ^ (-(2 * γ)) ≤ C * envRate d γ R := by
  have ha : 0 < 2 * π / L := by positivity
  by_cases h2 : 2 * γ < d
  · obtain ⟨C, hC0, hC⟩ := sum_rpow_ball_le (d := d) ha (by linarith) h2
    refine ⟨C, hC0, fun R hKR hR => ?_⟩
    simp only [envRate, h2, ite_true]
    exact hC R (by linarith [Real.exp_pos 1]) _ fun m hm => by
      obtain ⟨-, h1, h2⟩ := (mem_freqSet hL).1 hm
      exact ⟨ne_zero_of_norm_ge hK h1, h2⟩
  · have h2' : 2 * γ = d := le_antisymm hγd (not_lt.1 h2)
    obtain ⟨C, hC0, hC⟩ := sum_rpow_neg_d_le hd ha hK
    refine ⟨2 * C, by positivity, fun R hKR hR => ?_⟩
    have he1 : 1 ≤ R := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hR
    have hl : 1 ≤ Real.log R := by rw [Real.le_log_iff_exp_le (by linarith)]; exact hR
    simp only [envRate, h2, ite_false]
    rw [h2']
    refine (hC R hKR he1 _ fun m hm => by
      obtain ⟨-, h1, h2⟩ := (mem_freqSet hL).1 hm
      exact ⟨h1, h2⟩).trans ?_
    nlinarith

/-- **`∑_{𝒦_{R_N}} |k|^{-2γ} = O(D_N)`.** -/
theorem env_mass_freqSet (hd : 0 < d) {L K₀ γ : ℝ} (hL : 0 < L) (hK : 0 < K₀) (hγ : 0 ≤ γ)
    (hγd : 2 * γ ≤ d) {R D : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hD : ∃ c > 0, ∀ᶠ N in atTop, c * envRate d γ (R N) ≤ D N) :
    ∃ B, ∀ᶠ N in atTop, ∑ k ∈ freqSet d L K₀ (R N), ‖freqPt L k‖ ^ (-(2 * γ)) ≤ B * D N := by
  obtain ⟨C, hC0, hC⟩ := sum_rpow_freqSet_le hd hL hK hγ hγd
  obtain ⟨c, hc, hDc⟩ := hD
  refine ⟨C / c, ?_⟩
  filter_upwards [hDc, hR.eventually_ge_atTop K₀, hR.eventually_ge_atTop (Real.exp 1)] with N hN h1 h2
  refine (hC _ h1 h2).trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  nlinarith

/-- **Boundary layers of `𝒦_{R_N}` carry vanishing mass** (Lemma `lem:noconc`). -/
theorem layer_ratio_tendsto (hd : 0 < d) {L K₀ γ : ℝ} (hL : 0 < L) (hK : 0 < K₀) (hγ : 0 ≤ γ)
    (hγd : 2 * γ ≤ d) {R D : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hD : ∃ c > 0, ∀ᶠ N in atTop, c * envRate d γ (R N) ≤ D N) (r : ℝ) :
    Tendsto (fun N => (∑ k ∈ bdryLayer (2 * π / L) (freqSet d L K₀ (R N)) r, ‖freqPt L k‖ ^ (-(2 * γ))) / D N)
      atTop (𝓝 0) := by
  classical
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have ha : 0 < 2 * π / L := by positivity
  set r' := max r 0
  have hr' : 0 ≤ r' := le_max_right _ _
  obtain ⟨CA, hCA0, hCA⟩ := inner_sum_le hd ha hK hγ hr'
  obtain ⟨CB, hCB0, R₀, hCB⟩ := shell_sum_le hd ha hγ hr'
  obtain ⟨CC, hCC0, hCC⟩ := slab_sum_le (d' := d') (r := r') ha hK hγ
  have hdpos : (0 : ℝ) < ((d' + 1 : ℕ) : ℝ) := by positivity
  have hcast : ((d' + 1 : ℕ) : ℝ) = (d' : ℝ) + 1 := by push_cast; ring
  -- the three ratios
  have hA := rpow_ratio_tendsto hR hD (C := CA) (e := 0) hCA0 (by split_ifs <;> linarith)
  have hB := rpow_ratio_tendsto hR hD (C := CB) (e := ((d' + 1 : ℕ) : ℝ) - 1 - 2 * γ) hCB0
    (by split_ifs with h <;> linarith)
  have hCl := rpow_ratio_tendsto hR hD (C := CC) (e := max 0 ((d' : ℝ) + 1 / 2 - 2 * γ)) hCC0 (by
    split_ifs with h
    · rw [hcast] at h ⊢; exact max_lt (by linarith) (by linarith)
    · rw [hcast] at h; exact max_le le_rfl (by linarith))
  have hsum := (hA.add hB).add hCl
  simp only [add_zero] at hsum
  obtain ⟨c, hc, hDc⟩ := hD
  refine squeeze_zero' ?_ ?_ hsum
  · filter_upwards [hDc, hR.eventually_gt_atTop 1] with N hN hR1
    have hrate : 0 < envRate (d' + 1) γ (R N) := by
      unfold envRate; split_ifs
      · exact Real.rpow_pos_of_pos (by linarith) _
      · exact Real.log_pos hR1
    exact div_nonneg (sum_nonneg fun k _ => Real.rpow_nonneg (norm_nonneg _) _) (by nlinarith)
  filter_upwards [hDc, hR.eventually_gt_atTop 1, hR.eventually_ge_atTop R₀] with N hN hR1 hRR
  have hrate : 0 < envRate (d' + 1) γ (R N) := by
    unfold envRate; split_ifs
    · exact Real.rpow_pos_of_pos (by linarith) _
    · exact Real.log_pos hR1
  have hDp : 0 < D N := by nlinarith
  set Lay := bdryLayer (2 * π / L) (freqSet (d' + 1) L K₀ (R N)) r
  set f : (Fin (d' + 1) → ℤ) → ℝ := fun k => ‖freqPt L k‖ ^ (-(2 * γ))
  have hf0 : ∀ k, 0 ≤ f k := fun k => Real.rpow_nonneg (norm_nonneg _) _
  set P1 : (Fin (d' + 1) → ℤ) → Prop := fun k => ‖freqPt L k‖ ≤ K₀ + r'
  set P2 : (Fin (d' + 1) → ℤ) → Prop := fun k => R N - r' < ‖freqPt L k‖
  set P3 : (Fin (d' + 1) → ℤ) → Prop := fun k => 2 * π / L * (k 0 : ℝ) ≤ r'
  have hpt : ∀ k ∈ Lay, f k ≤ (if P1 k then f k else 0) + (if P2 k then f k else 0) + (if P3 k then f k else 0) := by
    intro k hk
    obtain ⟨-, hc⟩ := bdryLayer_freqSet_cases hd hL hk
    have hr : r ≤ r' := le_max_left _ _
    rcases hc with h | h | h
    · have : P1 k := by simp only [P1]; linarith
      simp only [this, ite_true]; split_ifs <;> linarith [hf0 k]
    · have : P2 k := by simp only [P2]; linarith
      simp only [this, ite_true]; split_ifs <;> linarith [hf0 k]
    · have : P3 k := by simp only [P3]; exact h.trans hr
      simp only [this, ite_true]; split_ifs <;> linarith [hf0 k]
  have hmem : ∀ k ∈ Lay, k ∈ freqSet (d' + 1) L K₀ (R N) := fun k hk => bdryLayer_subset _ _ _ hk
  have hS1 := hCA (Lay.filter P1) fun m hm => by
    obtain ⟨hmL, h1⟩ := mem_filter.1 hm
    exact ⟨((mem_freqSet hL).1 (hmem m hmL)).2.1, h1⟩
  have hS2 := hCB (R N) hRR (Lay.filter P2) fun m hm => by
    obtain ⟨hmL, h1⟩ := mem_filter.1 hm
    exact ⟨h1, ((mem_freqSet hL).1 (hmem m hmL)).2.2⟩
  have hS3 := hCC (R N) (by linarith) (Lay.filter P3) fun m hm => by
    obtain ⟨hmL, h1⟩ := mem_filter.1 hm
    obtain ⟨hlex, hK1, hR2⟩ := (mem_freqSet hL).1 (hmem m hmL)
    exact ⟨lexPos_zero_coord_nonneg (Nat.succ_pos d') hlex, h1, hK1, hR2⟩
  have hX : ∑ k ∈ Lay, f k ≤ CA + CB * (1 + R N) ^ (((d' + 1 : ℕ) : ℝ) - 1 - 2 * γ) +
      CC * (1 + R N) ^ max 0 ((d' : ℝ) + 1 / 2 - 2 * γ) := by
    calc ∑ k ∈ Lay, f k ≤ ∑ k ∈ Lay, ((if P1 k then f k else 0) + (if P2 k then f k else 0) +
          (if P3 k then f k else 0)) := sum_le_sum hpt
      _ = ∑ k ∈ Lay.filter P1, f k + ∑ k ∈ Lay.filter P2, f k + ∑ k ∈ Lay.filter P3, f k := by
          rw [sum_add_distrib, sum_add_distrib, sum_filter, sum_filter, sum_filter]
      _ ≤ _ := add_le_add (add_le_add hS1 hS2) hS3
  have e0 : (1 + R N) ^ (0 : ℝ) = 1 := Real.rpow_zero _
  rw [e0, mul_one, ← add_div, ← add_div]
  exact div_le_div_of_nonneg_right hX hDp.le

/-! ### Power envelopes on the frequency sets -/

lemma sq_mul_rpow_neg {C x γ : ℝ} (hx : 0 ≤ x) : (C * x ^ (-γ)) ^ 2 = C ^ 2 * x ^ (-(2 * γ)) := by
  rw [mul_pow, ← Real.rpow_natCast (x ^ (-γ)), ← Real.rpow_mul hx]; congr 2; push_cast; ring

/-- **The envelope inputs of `LatticeStep2` for `𝒦_N = 𝒦_{R_N}` and `g_j(k) = C_j|k|^{-γ_j}`**
(Lemma `lem:noconc`): mass `O(D_{N,jj})`, vanishing mass of fixed finite sets and of boundary layers, given
`D_{N,jj} ≥ c·rate_j(R_N)` (Lemma `lem:G`). -/
theorem powerEnvelope_inputs {p : ℕ} (hd : 0 < d) {L K₀ : ℝ} (hL : 0 < L) (hK : 0 < K₀)
    {γ : Fin p → ℝ} (hγ : ∀ j, 0 ≤ γ j) (hγd : ∀ j, 2 * γ j ≤ d) (Cg : Fin p → ℝ)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) {D : ℕ → Fin p → ℝ}
    (hD : ∀ j, ∃ c > 0, ∀ᶠ N in atTop, c * envRate d (γ j) (R N) ≤ D N j) :
    (∃ B, ∀ᶠ N in atTop, ∀ j, ∑ k ∈ freqSet d L K₀ (R N), (Cg j * ‖freqPt L k‖ ^ (-γ j)) ^ 2 ≤ B * D N j) ∧
    (∀ F : Finset (Fin d → ℤ), ∀ j, Tendsto (fun N => ∑ k ∈ F, (Cg j * ‖freqPt L k‖ ^ (-γ j)) ^ 2 / D N j)
      atTop (𝓝 0)) ∧
    (∀ r : ℝ, ∀ j, Tendsto (fun N => (∑ k ∈ bdryLayer (2 * π / L) (freqSet d L K₀ (R N)) r,
      (Cg j * ‖freqPt L k‖ ^ (-γ j)) ^ 2) / D N j) atTop (𝓝 0)) := by
  have hDinf : ∀ j, Tendsto (fun N => D N j) atTop atTop := by
    intro j
    obtain ⟨c, hc, hDc⟩ := hD j
    have hrate : Tendsto (fun N => envRate d (γ j) (R N)) atTop atTop := by
      unfold envRate; split_ifs with h
      · exact (tendsto_rpow_atTop (by linarith)).comp hR
      · exact Real.tendsto_log_atTop.comp hR
    exact tendsto_atTop_mono' _ hDc (hrate.const_mul_atTop hc)
  refine ⟨?_, ?_, ?_⟩
  · choose B hB using fun j => env_mass_freqSet hd hL hK (hγ j) (hγd j) hR (hD j)
    refine ⟨∑ j, Cg j ^ 2 * |B j|, ?_⟩
    filter_upwards [eventually_all.2 hB, eventually_all.2 fun j => (hDinf j).eventually_ge_atTop 0]
      with N hN hN0 j
    simp_rw [sq_mul_rpow_neg (norm_nonneg _)]
    rw [← Finset.mul_sum]
    calc Cg j ^ 2 * ∑ k ∈ freqSet d L K₀ (R N), ‖freqPt L k‖ ^ (-(2 * γ j)) ≤ Cg j ^ 2 * (|B j| * D N j) :=
          mul_le_mul_of_nonneg_left ((hN j).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (hN0 j)))
            (sq_nonneg _)
      _ = (Cg j ^ 2 * |B j|) * D N j := by ring
      _ ≤ (∑ i, Cg i ^ 2 * |B i|) * D N j :=
          mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun i => Cg i ^ 2 * |B i|)
            (fun i _ => by positivity) (Finset.mem_univ j)) (hN0 j)
  · intro F j
    have := (hDinf j).inv_tendsto_atTop.const_mul (∑ k ∈ F, (Cg j * ‖freqPt L k‖ ^ (-γ j)) ^ 2)
    simpa [Finset.sum_div, div_eq_mul_inv, Finset.sum_mul] using this
  · intro r j
    have h := (layer_ratio_tendsto hd hL hK (hγ j) (hγd j) hR (hD j) r).const_mul (Cg j ^ 2)
    simp only [mul_zero] at h
    refine h.congr fun N => ?_
    simp_rw [sq_mul_rpow_neg (norm_nonneg _)]
    rw [← Finset.mul_sum]; ring

end GaussianLean

/-! ## Lattice points in annuli of `𝒦_R`: the lower count `#{k ∈ 𝒦_R : aR < |k| < bR} ≥ cR^d`
(paper: proofs of Lemmas `lem:pilot` ("`∑_k w_k² ≍ N^{-d}`", "the centered regressor is of order `1` on
`𝓡_N`") and `lem:ratiopilot` ("variance `O(#𝓡'_N)` for the sum, hence `O(N^{-d})` for the average"))

`card_annulus_lower`: from the Riemann sums of `GKGram.tendsto_main_sum` (Lemma `lem:lattice`) applied to the continuous
bump `φ(u) = max(0, min(|u| - a, b - |u|))`, whose integral is positive, and the half-lattice symmetry
`sum_freqSet_half`.
-/

open MeasureTheory Filter Finset GaussianLean Metric
open scoped Real Topology

namespace GaussianLean

set_option linter.unusedSectionVars false

variable {d : ℕ}

/-- The bump `φ(u) = max(0, min(|u| - a, b - |u|))`. -/
noncomputable def annBump (a b : ℝ) (u : Freq d) : ℝ := max 0 (min (‖u‖ - a) (b - ‖u‖))

lemma annBump_cont (a b : ℝ) : Continuous (annBump (d := d) a b) := by
  unfold annBump; fun_prop

lemma annBump_nonneg (a b : ℝ) (u : Freq d) : 0 ≤ annBump a b u := le_max_left _ _

lemma annBump_le {a b : ℝ} (hb : b ≤ 1) (u : Freq d) : annBump a b u ≤ 1 := by
  unfold annBump
  refine max_le zero_le_one ((min_le_right _ _).trans ?_)
  linarith [norm_nonneg u]

lemma annBump_pos_iff {a b : ℝ} (u : Freq d) : 0 < annBump a b u ↔ a < ‖u‖ ∧ ‖u‖ < b := by
  unfold annBump
  rw [lt_max_iff, lt_min_iff]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact absurd h (lt_irrefl 0)
    · exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact Or.inr ⟨by linarith, by linarith⟩

lemma annBump_eq_zero_of {a b : ℝ} {u : Freq d} (h : b ≤ ‖u‖) : annBump a b u = 0 := by
  refine le_antisymm (not_lt.1 fun hp => ?_) (annBump_nonneg _ _ _)
  have := ((annBump_pos_iff u).1 hp).2; linarith

lemma integral_annBump_pos (hd : 0 < d) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    0 < ∫ u, annBump (d := d) a b u := by
  have hc : HasCompactSupport (annBump (d := d) a b) :=
    HasCompactSupport.intro (isCompact_closedBall (0 : Freq d) b) fun u hu => by
      rw [mem_closedBall, dist_zero_right, not_le] at hu
      exact annBump_eq_zero_of hu.le
  set u0 : Freq d := PiLp.single 2 (⟨0, hd⟩ : Fin d) ((a + b) / 2)
  have hu0 : ‖u0‖ = (a + b) / 2 := by
    simp only [u0, PiLp.norm_single, Real.norm_eq_abs]; rw [abs_of_nonneg (by linarith)]
  refine (annBump_cont a b).integral_pos_of_hasCompactSupport_nonneg_ne_zero hc
    (fun u => annBump_nonneg a b u) (x := u0) (ne_of_gt ?_)
  rw [annBump_pos_iff, hu0]; constructor <;> linarith

/-- **Lower count in annuli**: for `0 ≤ a < b ≤ 1`, `#{k ∈ 𝒦_{R_N} : aR_N < |k| < bR_N} ≥ cR_N^d` eventually. -/
theorem card_annulus_lower (hd : 0 < d) {L K₀ : ℝ} (hL : 0 < L) (hK : 0 < K₀) {R : ℕ → ℝ}
    (hRp : ∀ N, 0 < R N) (hR : Tendsto R atTop atTop) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ c > 0, ∀ᶠ N in atTop, c * R N ^ d ≤
      (((freqSet d L K₀ (R N)).filter fun k => a * R N < ‖freqPt L k‖ ∧ ‖freqPt L k‖ < b * R N).card : ℝ) := by
  classical
  set φ : Freq d → ℝ := annBump a b
  have hcc : π⁻¹ < 2 * π⁻¹ := by have := Real.pi_pos; nlinarith [inv_pos.2 this]
  have hT := tendsto_main_sum (d := d) hL hK (inv_pos.2 Real.pi_pos) hcc hd (s := 0) le_rfl
    (by exact_mod_cast hd) (φ := φ) (A := 1) zero_le_one ((annBump_cont a b).continuousOn)
    (fun u _ => by rw [abs_of_nonneg (annBump_nonneg a b u)]; exact annBump_le hb u)
    (h := fun N => (R N)⁻¹) (fun N => inv_pos.2 (hRp N)) (tendsto_inv_atTop_zero.comp hR)
  set V := (L / (2 * π)) ^ d * ∫ u in closedBall (0 : Freq d) (π⁻¹ * π), ‖u‖ ^ (-(0 : ℝ)) * φ u
  have hV : 0 < V := by
    have e : ∫ u in closedBall (0 : Freq d) (π⁻¹ * π), ‖u‖ ^ (-(0 : ℝ)) * φ u = ∫ u, φ u := by
      rw [inv_mul_cancel₀ Real.pi_ne_zero]
      simp only [neg_zero, Real.rpow_zero, one_mul]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_
      rw [mem_closedBall, dist_zero_right, not_le] at hu
      exact annBump_eq_zero_of (by linarith)
    simp only [V, e]
    exact mul_pos (by positivity) (integral_annBump_pos hd ha hab)
  refine ⟨V / 4, by positivity, ?_⟩
  filter_upwards [hT.eventually (lt_mem_nhds (half_lt_self hV))] with N hN
  have hRN := hRp N
  have hrad : π⁻¹ * π / (R N)⁻¹ = R N := by rw [inv_mul_cancel₀ Real.pi_ne_zero, one_div, inv_inv]
  simp only [neg_zero, Real.rpow_zero, one_mul, sub_zero, hrad] at hN
  -- the full sum is twice the half sum
  have hhalf := sum_freqSet_half (d := d) hL hK (R := R N) (F := fun m => φ ((R N)⁻¹ • freqPt L m))
    (fun m => by simp only [φ, annBump, freqPt_neg, smul_neg, norm_neg])
  -- the half sum is at most the count
  have hcount : ∑ m ∈ freqSet d L K₀ (R N), φ ((R N)⁻¹ • freqPt L m) ≤
      (((freqSet d L K₀ (R N)).filter fun k => a * R N < ‖freqPt L k‖ ∧ ‖freqPt L k‖ < b * R N).card : ℝ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_le_sum fun m _ => ?_
    have hn : ‖(R N)⁻¹ • freqPt L m‖ = ‖freqPt L m‖ / R N := by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hRN).le, inv_mul_eq_div]
    split_ifs with h
    · simpa using annBump_le hb _
    · refine le_of_eq (le_antisymm (not_lt.1 fun hp => h ?_) (annBump_nonneg _ _ _))
      rw [annBump_pos_iff, hn, lt_div_iff₀ hRN, div_lt_iff₀ hRN] at hp
      exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have hRd : 0 < R N ^ d := by positivity
  have hRd' : (R N)⁻¹ ^ ((d : ℝ)) = (R N ^ d)⁻¹ := by
    rw [Real.inv_rpow hRN.le, Real.rpow_natCast]
  rw [hRd'] at hN
  have h2 : V / 2 * R N ^ d < ∑ m ∈ fullSet d L K₀ (R N), φ ((R N)⁻¹ • freqPt L m) := by
    have := mul_lt_mul_of_pos_left hN hRd
    rwa [← mul_assoc, mul_inv_cancel₀ hRd.ne', one_mul, mul_comm] at this
  rw [hhalf] at hcount
  nlinarith

end GaussianLean

/-! ## Lattice sums with logarithmic weights over `𝒦_N`
(paper: proof of Proposition `prop:onestep`, (c): "`∑_{|k|≤N}|k|^{-γ_i}log^r|k| ≍ N^{d-γ_i}log^r N`")

With `log|k|` read as `1 + log(1+|k|)` (as the paper allows: "`log|k|` in such bounds may be read as `1+log|k|`"),
for `0 ≤ γ < d` and `r ∈ ℕ`:

-/

open MeasureTheory Filter Finset GaussianLean Metric Asymptotics
open scoped Real Topology

namespace GaussianLean

variable {d : ℕ}

end GaussianLean
