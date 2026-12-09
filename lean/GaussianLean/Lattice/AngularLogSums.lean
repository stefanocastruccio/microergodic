import Mathlib
import GaussianLean.Lattice.HalfAnnulusRates
import GaussianLean.Lattice.RiemannCells
import GaussianLean.Lattice.AliasedPowerSums
import GaussianLean.Lattice.HalfLattice

/-!
# Log-scale Riemann sums `∑_{K₀ ≤ |k| ≤ R} |k|^{-d} ψ(k/|k|) ∼ c_ψ log R` for continuous angular `ψ`
(paper: proof of Lemma `lem:G`, the boundary case `2γ_j = d`)

For `ψ` continuous on the unit sphere and `φ(u) = ψ(u/|u|)` (`homExt ψ`), over the lattice `(2π/L)ℤ^d`:

* `block_tendsto`: the dyadic blocks `T_j = ∑_{K₀2^j < |k| ≤ K₀2^{j+1}} |k|^{-d}φ(k)` satisfy
  `(2π/L)^d T_j → blockI ψ = ∫_{|u| ≤ 1} φ̃ - ∫_{|u| ≤ 1/2} φ̃`, `φ̃(u) = max(|u|,¼)^{-d}φ(u)`
  (Riemann sums `tendsto_singular_riemann` at the scales `δ_j = (2π/L)/(K₀2^{j+1})`, homogeneity of `φ`);
* `tendsto_wsum_fullSet_div_log`: Cesàro over the blocks: `(∑_{K₀ ≤ |k| ≤ R} |k|^{-d}φ(k)) / log R →
  blockI ψ / ((2π/L)^d log 2)`.
The identification `blockI ψ = log 2 · ∫_{S^{d-1}} ψ dσ` is in `Microergodic/Theorem3/BoundaryLogConstant.lean`.
-/

open MeasureTheory Filter Finset Metric
open scoped Real Topology

noncomputable section

namespace GaussianLean

variable {d : ℕ}

/-- The degree-`0` homogeneous extension `φ(u) = ψ(u/|u|)`. -/
def homExt (ψ : Freq d → ℝ) (u : Freq d) : ℝ := ψ (‖u‖⁻¹ • u)

lemma homExt_smul (ψ : Freq d → ℝ) {t : ℝ} (ht : 0 < t) (u : Freq d) : homExt ψ (t • u) = homExt ψ u := by
  simp only [homExt]; rw [normalize_smul_pos ht]

lemma continuousOn_homExt {ψ : Freq d → ℝ} (hψ : ContinuousOn ψ (sphere 0 1)) :
    ContinuousOn (homExt ψ) {u : Freq d | u ≠ 0} := by
  have hn : ContinuousOn (fun u : Freq d => ‖u‖⁻¹ • u) {u : Freq d | u ≠ 0} :=
    (continuous_norm.continuousOn.inv₀ fun u hu => norm_ne_zero_iff.2 hu).smul continuousOn_id
  exact hψ.comp hn fun u hu => normalize_mem_sphere hu

lemma homExt_bound {ψ : Freq d → ℝ} (hψ : ContinuousOn ψ (sphere 0 1)) :
    ∃ A, 0 ≤ A ∧ ∀ u : Freq d, u ≠ 0 → |homExt ψ u| ≤ A := by
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : Freq d) 1).exists_bound_of_continuousOn hψ
  refine ⟨max C 0, le_max_right _ _, fun u hu => ?_⟩
  have := hC _ (normalize_mem_sphere hu)
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)

/-- Half-open lattice annuli `{lo < |k| ≤ hi}`. -/
def blk (d : ℕ) (L lo hi : ℝ) : Finset (Fin d → ℤ) := (fullSet d L lo hi).filter fun m => lo < ‖freqPt L m‖

lemma mem_blk {L lo hi : ℝ} (hL : 0 < L) {m : Fin d → ℤ} :
    m ∈ blk d L lo hi ↔ lo < ‖freqPt L m‖ ∧ ‖freqPt L m‖ ≤ hi := by
  unfold blk
  rw [mem_filter, mem_fullSet hL]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.le, h.2⟩, h.1⟩⟩

/-- `∑_{k ∈ S} |k|^{-d} φ(k)`. -/
def wsum (ψ : Freq d → ℝ) (L : ℝ) (S : Finset (Fin d → ℤ)) : ℝ :=
  ∑ m ∈ S, ‖freqPt L m‖ ^ (-(d : ℝ)) * homExt ψ (freqPt L m)

/-- `φ̃(u) = max(|u|, ¼)^{-d} φ(u)`. -/
def phiT (ψ : Freq d → ℝ) (u : Freq d) : ℝ := (max ‖u‖ (1 / 4)) ^ (-(d : ℝ)) * homExt ψ u

/-- The block constant `∫_{|u| ≤ 1} φ̃ - ∫_{|u| ≤ 1/2} φ̃` (`= ∫_{1/2 < |u| ≤ 1}|u|^{-d}φ`). -/
def blockI (ψ : Freq d → ℝ) : ℝ :=
  (∫ u in closedBall (0 : Freq d) 1, ‖u‖ ^ (-(0 : ℝ)) * phiT ψ u) -
    ∫ u in closedBall (0 : Freq d) (1 / 2), ‖u‖ ^ (-(0 : ℝ)) * phiT ψ u

lemma finset_box_iff {δ r : ℝ} (hδ : 0 < δ) (m : Fin d → ℤ) :
    m ∈ (box d ⌈r / δ⌉₊).filter (fun m => δ ≤ ‖latticePt d δ m‖ ∧ ‖latticePt d δ m‖ ≤ r) ↔
      δ ≤ ‖latticePt d δ m‖ ∧ ‖latticePt d δ m‖ ≤ r := by
  rw [mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_box_of_norm_le hδ h.2, h⟩⟩

/-- **Dyadic blocks.** `(2π/L)^d ∑_{K₀2^j < |k| ≤ K₀2^{j+1}} |k|^{-d}φ(k) → blockI ψ`. -/
theorem block_tendsto (hd : 0 < d) {L K₀ : ℝ} (hL : 0 < L) (hK : 0 < K₀) {ψ : Freq d → ℝ}
    (hψ : ContinuousOn ψ (sphere 0 1)) :
    Tendsto (fun j : ℕ => (2 * π / L) ^ d * wsum ψ L (blk d L (K₀ * 2 ^ j) (K₀ * 2 ^ (j + 1)))) atTop
      (𝓝 (blockI ψ)) := by
  classical
  set a := 2 * π / L with ha_def
  have ha : 0 < a := by positivity
  obtain ⟨A, hA0, hA⟩ := homExt_bound hψ
  set c : ℕ → ℝ := fun j => K₀ * 2 ^ (j + 1)
  have hc : ∀ j, 0 < c j := fun j => by positivity
  set δ : ℕ → ℝ := fun j => (c j)⁻¹ * a
  have hδ0 : ∀ j, 0 < δ j := fun j => mul_pos (inv_pos.2 (hc j)) ha
  have hδ : Tendsto δ atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hδ0⟩
    have h2 : Tendsto (fun j : ℕ => c j) atTop atTop := by
      refine Tendsto.const_mul_atTop hK ?_
      exact (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 1)
    simpa using h2.inv_tendsto_atTop.mul_const a
  have hδt : Tendsto δ atTop (𝓝 0) := tendsto_nhdsWithin_iff.1 hδ |>.1
  -- the bounded continuous integrand
  have hφc : ContinuousOn (phiT ψ) (closedBall 0 2 \ {0}) := by
    refine ContinuousOn.mul ?_ ((continuousOn_homExt hψ).mono fun u hu => hu.2)
    refine (continuous_norm.max continuous_const).continuousOn.rpow_const fun u _ => Or.inl ?_
    exact (lt_of_lt_of_le (by norm_num) (le_max_right _ _)).ne'
  have hφb : ∀ u ∈ closedBall (0 : Freq d) 2 \ {0}, |phiT ψ u| ≤ 4 ^ d * A := by
    intro u hu
    have hu0 : u ≠ 0 := hu.2
    simp only [phiT]
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    have h1 : (max ‖u‖ (1 / 4)) ^ (-(d : ℝ)) ≤ 4 ^ d := by
      calc (max ‖u‖ (1 / 4)) ^ (-(d : ℝ)) ≤ (1 / 4 : ℝ) ^ (-(d : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) (le_max_right _ _) (by simp)
        _ = 4 ^ d := by
            rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow, inv_inv]
    exact mul_le_mul h1 (hA u hu0) (abs_nonneg _) (by positivity)
  set S : ℝ → ℕ → Finset (Fin d → ℤ) := fun r j =>
    (box d ⌈r / δ j⌉₊).filter (fun m => δ j ≤ ‖latticePt d (δ j) m‖ ∧ ‖latticePt d (δ j) m‖ ≤ r)
  have h1 := tendsto_singular_riemann (φ := phiT ψ) (s := 0) (r := 1) (r' := 2) hd le_rfl
    (by exact_mod_cast hd) one_pos (by norm_num) (by positivity) hφc hφb hδ (Eventually.of_forall hδ0) hδt
    (S 1) fun j m => finset_box_iff (hδ0 j) m
  have h2 := tendsto_singular_riemann (φ := phiT ψ) (s := 0) (r := 1 / 2) (r' := 2) hd le_rfl
    (by exact_mod_cast hd) (by norm_num) (by norm_num) (by positivity) hφc hφb hδ (Eventually.of_forall hδ0) hδt
    (S (1 / 2)) fun j m => finset_box_iff (hδ0 j) m
  refine (h1.sub h2).congr fun j => ?_
  -- the scaled sums are the dyadic block
  set g : (Fin d → ℤ) → ℝ := fun m => ‖latticePt d (δ j) m‖ ^ (-(0 : ℝ)) * phiT ψ (latticePt d (δ j) m)
  have hsplit := sum_filter_add_sum_filter_not (S 1 j) (fun m => ‖latticePt d (δ j) m‖ ≤ 1 / 2) g
  have e1 : (S 1 j).filter (fun m => ‖latticePt d (δ j) m‖ ≤ 1 / 2) = S (1 / 2) j := by
    ext m
    rw [mem_filter, finset_box_iff (hδ0 j), finset_box_iff (hδ0 j)]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans (by norm_num)⟩, h.2⟩⟩
  have hpt : ∀ m, latticePt d (δ j) m = (c j)⁻¹ • freqPt L m := fun m => latticePt_mul_smul _ _ m
  have hnorm : ∀ m, ‖latticePt d (δ j) m‖ = (c j)⁻¹ * ‖freqPt L m‖ := fun m => by
    rw [hpt, norm_smul, Real.norm_of_nonneg (inv_pos.2 (hc j)).le]
  have e2 : (S 1 j).filter (fun m => ¬ ‖latticePt d (δ j) m‖ ≤ 1 / 2) =
      blk d L (K₀ * 2 ^ j) (K₀ * 2 ^ (j + 1)) := by
    ext m
    rw [mem_filter, finset_box_iff (hδ0 j), mem_blk hL, hnorm, not_le]
    have hcj : c j = 2 * (K₀ * 2 ^ j) := by simp only [c]; ring
    have hc' := hc j
    constructor
    · rintro ⟨⟨-, h2⟩, h3⟩
      rw [inv_mul_le_iff₀ hc', mul_one] at h2
      rw [lt_inv_mul_iff₀ hc'] at h3
      constructor
      · rw [hcj] at h3; linarith
      · exact h2
    · rintro ⟨h2, h3⟩
      have hm0 : m ≠ 0 := by
        rintro rfl
        have : freqPt L (0 : Fin d → ℤ) = 0 := by ext i; simp
        rw [this, norm_zero] at h2
        have : 0 < K₀ * 2 ^ j := by positivity
        linarith
      have hge : δ j ≤ ‖latticePt d (δ j) m‖ := le_norm_latticePt_of_ne_zero (hδ0 j) hm0
      rw [hnorm] at hge
      refine ⟨⟨hge, ?_⟩, ?_⟩
      · rw [inv_mul_le_iff₀ hc', mul_one]; exact h3
      · rw [lt_inv_mul_iff₀ hc', hcj]; linarith
  have hval : ∀ m ∈ blk d L (K₀ * 2 ^ j) (K₀ * 2 ^ (j + 1)),
      δ j ^ d * g m = a ^ d * (‖freqPt L m‖ ^ (-(d : ℝ)) * homExt ψ (freqPt L m)) := by
    intro m hm
    have hx := (mem_blk hL).1 hm
    have hcj : c j = 2 * (K₀ * 2 ^ j) := by simp only [c]; ring
    have hc' := hc j
    set x := ‖freqPt L m‖ with hxdef
    have hx0 : 0 < x := lt_of_le_of_lt (by positivity) hx.1
    have hmax : max ((c j)⁻¹ * x) (1 / 4) = (c j)⁻¹ * x := by
      refine max_eq_left ?_
      have : 1 / 2 < (c j)⁻¹ * x := by rw [lt_inv_mul_iff₀ hc', hcj]; linarith [hx.1]
      linarith
    simp only [g, phiT, hnorm, neg_zero, Real.rpow_zero, one_mul]
    rw [← hxdef, hmax, hpt, homExt_smul ψ (inv_pos.2 hc'), Real.mul_rpow (inv_pos.2 hc').le hx0.le]
    simp only [δ]
    rw [mul_pow, ← Real.rpow_natCast ((c j)⁻¹)]
    have hcpow : ((c j)⁻¹) ^ ((d : ℕ) : ℝ) * ((c j)⁻¹) ^ (-(d : ℝ)) = 1 := by
      rw [← Real.rpow_add (inv_pos.2 hc')]; simp
    calc ((c j)⁻¹) ^ ((d : ℕ) : ℝ) * a ^ d * ((c j)⁻¹ ^ (-(d : ℝ)) * x ^ (-(d : ℝ)) * homExt ψ (freqPt L m))
        = (((c j)⁻¹) ^ ((d : ℕ) : ℝ) * ((c j)⁻¹) ^ (-(d : ℝ))) * (a ^ d * (x ^ (-(d : ℝ)) *
            homExt ψ (freqPt L m))) := by ring
      _ = _ := by rw [hcpow, one_mul]
  show δ j ^ d * ∑ m ∈ S 1 j, g m - δ j ^ d * ∑ m ∈ S (1 / 2) j, g m = _
  rw [← hsplit, e1, e2, mul_add, add_sub_cancel_left, mul_sum, sum_congr rfl hval, wsum, mul_sum]

lemma wsum_blk_split {ψ : Freq d → ℝ} {L lo mid hi : ℝ} (hL : 0 < L) (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    wsum ψ L (blk d L lo hi) = wsum ψ L (blk d L lo mid) + wsum ψ L (blk d L mid hi) := by
  classical
  unfold wsum
  rw [← sum_filter_add_sum_filter_not (blk d L lo hi) (fun m => ‖freqPt L m‖ ≤ mid)]
  congr 1
  · refine sum_congr ?_ fun _ _ => rfl
    ext m; simp only [mem_filter, mem_blk hL]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans h2⟩, h.2⟩⟩
  · refine sum_congr ?_ fun _ _ => rfl
    ext m; simp only [mem_filter, mem_blk hL, not_le]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨lt_of_le_of_lt h1 h.1, h.2⟩, h.1⟩⟩

lemma wsum_fullSet_split {ψ : Freq d → ℝ} {L K₀ R : ℝ} (hL : 0 < L) (hR : K₀ ≤ R) :
    wsum ψ L (fullSet d L K₀ R) = wsum ψ L (fullSet d L K₀ K₀) + wsum ψ L (blk d L K₀ R) := by
  classical
  unfold wsum
  rw [← sum_filter_add_sum_filter_not (fullSet d L K₀ R) (fun m => ‖freqPt L m‖ ≤ K₀)]
  congr 1
  · refine sum_congr ?_ fun _ _ => rfl
    ext m; simp only [mem_filter, mem_fullSet hL]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hR⟩, h.2⟩⟩
  · refine sum_congr ?_ fun _ _ => rfl
    ext m; simp only [mem_filter, mem_fullSet hL, mem_blk hL, not_le]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.le, h.2⟩, h.1⟩⟩

/-- **Log-scale Riemann sums**: `(∑_{K₀ ≤ |k| ≤ R} |k|^{-d}φ(k)) / log R → blockI ψ / ((2π/L)^d log 2)`. -/
theorem tendsto_wsum_fullSet_div_log (hd : 0 < d) {L K₀ : ℝ} (hL : 0 < L) (hK : 0 < K₀) {ψ : Freq d → ℝ}
    (hψ : ContinuousOn ψ (sphere 0 1)) :
    Tendsto (fun R => wsum ψ L (fullSet d L K₀ R) / Real.log R) atTop
      (𝓝 (blockI ψ / ((2 * π / L) ^ d * Real.log 2))) := by
  classical
  set a := 2 * π / L with ha_def
  have ha : 0 < a := by positivity
  have had : 0 < a ^ d := by positivity
  obtain ⟨A, hA0, hA⟩ := homExt_bound hψ
  obtain ⟨Cc, hCc0, hCc⟩ := card_ball_le hd ha
  set T : ℕ → ℝ := fun j => wsum ψ L (blk d L (K₀ * 2 ^ j) (K₀ * 2 ^ (j + 1)))
  set ℓ := blockI ψ / a ^ d
  have hT : Tendsto T atTop (𝓝 ℓ) := by
    refine ((block_tendsto hd hL hK hψ).div_const (a ^ d)).congr fun j => ?_
    simp only [T, ha_def]; field_simp
  set P : ℕ → ℝ := fun n => wsum ψ L (blk d L K₀ (K₀ * 2 ^ n))
  have hPsum : ∀ n, P n = ∑ j ∈ range n, T j := by
    intro n
    induction n with
    | zero =>
      simp only [P, pow_zero, mul_one, range_zero, sum_empty]
      have : blk d L K₀ K₀ = ∅ := Finset.eq_empty_of_forall_notMem fun m hm => by
        have := (mem_blk hL).1 hm; linarith [this.1, this.2]
      rw [this]; simp [wsum]
    | succ n ih =>
      rw [sum_range_succ, ← ih]
      exact wsum_blk_split hL (le_mul_of_one_le_right hK.le (one_le_pow₀ (by norm_num)))
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)) hK.le)
  have hP : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * P n) atTop (𝓝 ℓ) := by
    simpa only [hPsum] using hT.cesaro
  -- the dyadic index of `R`
  set n : ℝ → ℕ := fun R => ⌊Real.logb 2 (R / K₀)⌋₊
  have hn_le : ∀ R, K₀ ≤ R → K₀ * 2 ^ n R ≤ R := by
    intro R hR
    have hy : 0 < R / K₀ := div_pos (by linarith) hK
    have h1 : ((n R : ℕ) : ℝ) ≤ Real.logb 2 (R / K₀) :=
      Nat.floor_le (Real.logb_nonneg one_lt_two ((one_le_div hK).2 hR))
    rw [Real.le_logb_iff_rpow_le one_lt_two hy, Real.rpow_natCast, le_div_iff₀ hK] at h1
    linarith
  have hn_lt : ∀ R, K₀ ≤ R → R < K₀ * 2 ^ (n R + 1) := by
    intro R hR
    have hy : 0 < R / K₀ := div_pos (by linarith) hK
    have h1 : Real.logb 2 (R / K₀) < ((n R + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one _
    rw [Real.logb_lt_iff_lt_rpow one_lt_two hy, Real.rpow_natCast, div_lt_iff₀ hK] at h1
    linarith
  have hlogb : ∀ R, K₀ ≤ R → Real.logb 2 (R / K₀) - 1 ≤ (n R : ℝ) ∧ (n R : ℝ) ≤ Real.logb 2 (R / K₀) := by
    intro R hR
    exact ⟨by linarith [Nat.lt_floor_add_one (Real.logb 2 (R / K₀))],
      Nat.floor_le (Real.logb_nonneg one_lt_two ((one_le_div hK).2 hR))⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogbR : ∀ R, 0 < R → Real.logb 2 (R / K₀) = (Real.log R - Real.log K₀) / Real.log 2 := by
    intro R hR
    rw [Real.logb, Real.log_div hR.ne' hK.ne']
  have hnR : Tendsto (fun R => (n R : ℝ)) atTop atTop := by
    have h : Tendsto (fun R => (Real.log R - Real.log K₀) / Real.log 2 - 1) atTop atTop := by
      refine tendsto_atTop_add_const_right _ _ ?_
      exact (tendsto_atTop_add_const_right _ _ Real.tendsto_log_atTop).atTop_div_const hlog2
    refine tendsto_atTop_mono' _ ?_ h
    filter_upwards [eventually_ge_atTop K₀] with R hR
    rw [← hlogbR R (by linarith)]; exact (hlogb R hR).1
  have hnN : Tendsto n atTop atTop := tendsto_natCast_atTop_iff.1 hnR
  have hratio : Tendsto (fun R => (n R : ℝ) / Real.log R) atTop (𝓝 (1 / Real.log 2)) := by
    have hl : Tendsto (fun R => 1 / Real.log 2 - (Real.log K₀ + Real.log 2) / Real.log 2 / Real.log R) atTop
        (𝓝 (1 / Real.log 2)) := by
      simpa using (tendsto_const_nhds (x := 1 / Real.log 2)).sub
        (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
    have hu : Tendsto (fun R => 1 / Real.log 2 - Real.log K₀ / Real.log 2 / Real.log R) atTop
        (𝓝 (1 / Real.log 2)) := by
      simpa using (tendsto_const_nhds (x := 1 / Real.log 2)).sub
        (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
    · filter_upwards [eventually_ge_atTop K₀, eventually_gt_atTop 1] with R hR hR1
      have hlR : 0 < Real.log R := Real.log_pos hR1
      have h := (hlogb R hR).1
      rw [hlogbR R (by linarith)] at h
      rw [le_div_iff₀ hlR]
      have e : (1 / Real.log 2 - (Real.log K₀ + Real.log 2) / Real.log 2 / Real.log R) * Real.log R =
          (Real.log R - Real.log K₀) / Real.log 2 - 1 := by field_simp; ring
      rw [e]; exact h
    · filter_upwards [eventually_ge_atTop K₀, eventually_gt_atTop 1] with R hR hR1
      have hlR : 0 < Real.log R := Real.log_pos hR1
      have h := (hlogb R hR).2
      rw [hlogbR R (by linarith)] at h
      rw [div_le_iff₀ hlR]
      have e : (1 / Real.log 2 - Real.log K₀ / Real.log 2 / Real.log R) * Real.log R =
          (Real.log R - Real.log K₀) / Real.log 2 := by field_simp
      rw [e]; exact h
  -- the remainder block
  set Cr := A * Cc * 2 ^ d
  have hrem : ∀ R, K₀ ≤ R → |wsum ψ L (blk d L (K₀ * 2 ^ n R) R)| ≤ Cr := by
    intro R hR
    set lo := K₀ * 2 ^ n R
    have hlo : 0 < lo := by positivity
    have hcard := hCc (2 * lo) (by positivity) (blk d L lo R) fun m hm => by
      have h := (mem_blk hL).1 hm
      refine ⟨ne_zero_of_norm_ge hlo h.1.le, h.2.trans ?_⟩
      have := hn_lt R hR
      rw [pow_succ] at this; simp only [lo]; linarith
    unfold wsum
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ m ∈ blk d L lo R, |‖freqPt L m‖ ^ (-(d : ℝ)) * homExt ψ (freqPt L m)|
        ≤ ∑ _m ∈ blk d L lo R, lo ^ (-(d : ℝ)) * A := by
          refine sum_le_sum fun m hm => ?_
          have h := (mem_blk hL).1 hm
          have hx : 0 < ‖freqPt L m‖ := hlo.trans h.1
          rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hx.le _)]
          exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hlo h.1.le (by simp))
            (hA _ (norm_pos_iff.1 hx)) (abs_nonneg _) (Real.rpow_nonneg hlo.le _)
      _ = (blk d L lo R).card * (lo ^ (-(d : ℝ)) * A) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ Cc * (2 * lo) ^ d * (lo ^ (-(d : ℝ)) * A) := by
          have := Real.rpow_nonneg hlo.le (-(d : ℝ))
          gcongr
      _ = Cr := by
          rw [mul_pow, Real.rpow_neg hlo.le, Real.rpow_natCast]
          simp only [Cr]; field_simp
  have hremT : Tendsto (fun R => wsum ψ L (blk d L (K₀ * 2 ^ n R) R) / Real.log R) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := Cr)).div_atTop Real.tendsto_log_atTop)
    filter_upwards [eventually_ge_atTop K₀, eventually_gt_atTop 1] with R hR hR1
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.log_pos hR1)]
    exact div_le_div_of_nonneg_right (hrem R hR) (Real.log_pos hR1).le
  have hZ : Tendsto (fun R => wsum ψ L (fullSet d L K₀ K₀) / Real.log R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hmain := (hZ.add (((hP.comp hnN).mul hratio))).add hremT
  rw [zero_add, add_zero] at hmain
  have e : ℓ * (1 / Real.log 2) = blockI ψ / (a ^ d * Real.log 2) := by
    simp only [ℓ]; field_simp
  rw [e] at hmain
  refine hmain.congr' ?_
  filter_upwards [eventually_ge_atTop K₀, eventually_gt_atTop 1, hnN.eventually_ge_atTop 1] with R hR hR1 hn1
  have hlR : 0 < Real.log R := Real.log_pos hR1
  have hn0 : (0 : ℝ) < n R := by exact_mod_cast hn1
  simp only [Function.comp_apply]
  rw [wsum_fullSet_split hL hR, wsum_blk_split hL (le_mul_of_one_le_right hK.le (one_le_pow₀ (by norm_num)))
    (hn_le R hR)]
  field_simp
  simp only [P]; ring

end GaussianLean
