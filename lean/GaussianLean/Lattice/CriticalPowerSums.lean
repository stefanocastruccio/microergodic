import Mathlib
import GaussianLean.Fourier.Tiling
import GaussianLean.Lattice.AnnulusIntegrals
import GaussianLean.Lattice.Counting

/-!
# The exact logarithmic growth of `∑_{K₀ ≤ |k| ≤ R} |k|^{-d}` over the lattice `(2π/L)ℤ^d`
(paper: Theorem `thm:clt`, the formula `D_{N,jj} ∼ ½‖ẽ_j‖²(L/2π)^d log N` for `γ_j = d/2`;
Lemma `lem:lattice`)

For the lattice `Λ = a ℤ^d`, `a = 2π/L`, and `F(u) = |u|^{-d}`, the cell-tiling comparison
`lattice_sum_comparison_cells` (`GaussianLean/Fourier/Tiling.lean`) on the closed annulus `{K₁ ≤ |u| ≤ R}` and the polar integral
`∫_{K₁ ≤ |u| < R} |u|^{-d} = d|B₁| log(R/K₁)` (`integral_annulus_inv_dim`) give

  `∑_{K₀ ≤ |k| ≤ R} |k|^{-d} = (L/2π)^d d|B₁| log R + O(1)`  (`sum_fullSet_inv_dim_sub_log_bdd`),

hence, with `|S^{d-1}| = d|B₁|`,

* `tendsto_sum_fullSet_inv_dim_div_log`: `(∑_{K₀ ≤ |k| ≤ R} |k|^{-d}) / log R → (L/2π)^d |S^{d-1}|`;
* `tendsto_sum_freqSet_inv_dim_div_log`: the same over the half lattice `𝒦 = freqSet`, with the factor `½`;
* `sphereArea_four`: `|S³| = 4|B₁| = 2π²` in `ℝ⁴`.

The error is controlled by the gradient sum `ρ∑ d(|k|-ρ)^{-d-1}` (a convergent lattice series) and the two boundary
layers (a fixed finite set near `|u| = K₁`, and `O(R^d)` points of size `O(R^{-d})` near `|u| = R`).
-/

open MeasureTheory Filter Finset Metric
open scoped Real Topology

namespace GaussianLean

set_option linter.unusedSectionVars false

variable {d : ℕ}

/-- **Mean value bound** for `t ↦ t^{-s}` on `[c, ∞)`: `|x^{-s} - y^{-s}| ≤ s c^{-s-1} |x - y|`. -/
lemma abs_rpow_neg_sub_le {s c x y : ℝ} (hs : 0 ≤ s) (hc : 0 < c) (hx : c ≤ x) (hy : c ≤ y) :
    |x ^ (-s) - y ^ (-s)| ≤ s * c ^ (-s - 1) * |x - y| := by
  have hder : ∀ t ∈ Set.Ici c, HasDerivWithinAt (fun t : ℝ => t ^ (-s)) (-s * t ^ (-s - 1)) (Set.Ici c) t :=
    fun t ht => (Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le hc ht).ne')).hasDerivWithinAt
  have hbd : ∀ t ∈ Set.Ici c, ‖-s * t ^ (-s - 1)‖ ≤ s * c ^ (-s - 1) := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hc ht
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hs, abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hc ht (by linarith)) hs
  have h := (convex_Ici c).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd hy hx
  simpa [Real.norm_eq_abs] using h

/-- The closed annulus `{K₁ ≤ |u| ≤ R}`. -/
def cAnn (d : ℕ) (K₁ R : ℝ) : Set (Freq d) := {u | K₁ ≤ ‖u‖ ∧ ‖u‖ ≤ R}

lemma isClosed_cAnn (K₁ R : ℝ) : IsClosed (cAnn d K₁ R) :=
  (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)

lemma norm_eq_of_mem_frontier_cAnn {K₁ R : ℝ} {u : Freq d} (hu : u ∈ frontier (cAnn d K₁ R)) :
    ‖u‖ = K₁ ∨ ‖u‖ = R := by
  have h1 : u ∈ cAnn d K₁ R := (isClosed_cAnn K₁ R).frontier_subset hu
  have hint : {v : Freq d | K₁ < ‖v‖ ∧ ‖v‖ < R} ⊆ interior (cAnn d K₁ R) :=
    interior_maximal (fun v hv => ⟨hv.1.le, hv.2.le⟩)
      ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
  have h2 : u ∉ interior (cAnn d K₁ R) := fun h => hu.2 h
  by_contra hne
  push Not at hne
  exact h2 (hint ⟨lt_of_le_of_ne h1.1 (Ne.symm hne.1), lt_of_le_of_ne h1.2 hne.2⟩)

lemma norm_sub_le_of_mem_cell {a : ℝ} {m : Fin d → ℤ} {ω : Freq d}
    (hω : ω ∈ closedBall (lcPt d a m) (a * √d / 2)) :
    |‖ω‖ - ‖latticePt d a m‖| ≤ a * √d / 2 := by
  have := abs_norm_sub_norm_le ω (lcPt d a m)
  rw [mem_closedBall, dist_eq_norm] at hω
  exact this.trans hω

/-- **Cell comparison on the closed annulus**: for `2ρ < K₁ ≤ R` (`ρ = a√d/2`, `a = 2π/L`),
`|∑_{K₁ ≤ |k| ≤ R} |k|^{-d} - (L/2π)^d ∫_{K₁ ≤ |u| ≤ R} |u|^{-d}|` is at most the gradient sum plus the two boundary
layers. -/
theorem sum_fullSet_inv_dim_cell {L K₁ R : ℝ} (hL : 0 < L)
    (hK₁ : 2 * (2 * π / L * √d / 2) < K₁) (hKR : K₁ ≤ R) :
    |∑ m ∈ fullSet d L K₁ R, ‖freqPt L m‖ ^ (-(d : ℝ)) -
        ((2 * π / L) ^ d)⁻¹ * ∫ u in cAnn d K₁ R, ‖u‖ ^ (-(d : ℝ))| ≤
      (2 * π / L * √d / 2) * ∑ m ∈ fullSet d L K₁ R, (d * (‖freqPt L m‖ - 2 * π / L * √d / 2) ^ (-(d : ℝ) - 1)) +
      ∑ m ∈ fullSet d L (K₁ - 2 * π / L * √d / 2) (K₁ + 2 * π / L * √d / 2) ∪
          fullSet d L (R - 2 * π / L * √d / 2) (R + 2 * π / L * √d / 2),
        (‖freqPt L m‖ - 2 * π / L * √d / 2) ^ (-(d : ℝ)) := by
  classical
  set a := 2 * π / L with ha_def
  have ha : 0 < a := by positivity
  set ρ := a * √d / 2 with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  set W : Set (Freq d) := cAnn d (K₁ - 2 * ρ) (R + 2 * ρ) with hWdef
  have hW : IsCompact W := isCompact_of_isClosed_isBounded (isClosed_cAnn _ _)
    ((isBounded_closedBall (x := (0 : Freq d)) (r := R + 2 * ρ)).subset fun u hu => by
      rw [mem_closedBall, dist_zero_right]; exact hu.2)
  have hW0 : 0 < K₁ - 2 * ρ := by linarith
  have hFc : ContinuousOn (fun u : Freq d => ‖u‖ ^ (-(d : ℝ))) W :=
    continuous_norm.continuousOn.rpow_const fun u hu =>
      Or.inl (lt_of_lt_of_le hW0 hu.1).ne'
  have hcell : ∀ m, ∀ ω ∈ latticeCell d a m, |‖ω‖ - ‖freqPt L m‖| ≤ ρ := fun m ω hω =>
    norm_sub_le_of_mem_cell (latticeCell_subset_closedBall ha m hω)
  have hball : ∀ m, ∀ ω ∈ closedBall (lcPt d a m) ρ, |‖ω‖ - ‖freqPt L m‖| ≤ ρ := fun m ω hω =>
    norm_sub_le_of_mem_cell hω
  have hcellW : ∀ m, K₁ - ρ ≤ ‖freqPt L m‖ → ‖freqPt L m‖ ≤ R + ρ → latticeCell d a m ⊆ W := by
    intro m h1 h2 ω hω
    have := abs_le.1 (hcell m ω hω)
    exact ⟨by linarith, by linarith⟩
  have h := lattice_sum_comparison_cells (d := d) ha (Ω := cAnn d K₁ R) (isClosed_cAnn _ _).measurableSet
    (fullSet d L K₁ R) (fullSet d L (K₁ - ρ) (K₁ + ρ) ∪ fullSet d L (R - ρ) (R + ρ))
    (fun m hm => by
      have := hm (mem_closedBall_self hρ0)
      exact (mem_fullSet hL).2 this)
    (fun m hm => ⟨lcPt d a m, mem_closedBall_self hρ0, by
      rw [(isClosed_cAnn _ _).closure_eq]; exact (mem_fullSet hL).1 hm⟩)
    (fun m ⟨u, hu1, hu2⟩ => by
      have hb := abs_le.1 (hball m u hu1)
      rcases norm_eq_of_mem_frontier_cAnn hu2 with h | h
      · exact Finset.mem_union_left _ ((mem_fullSet hL).2 ⟨by linarith, by linarith⟩)
      · exact Finset.mem_union_right _ ((mem_fullSet hL).2 ⟨by linarith, by linarith⟩))
    (hFc.integrableOn_compact hW)
    (fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    (fun m hm => by
      obtain ⟨h1, h2⟩ := (mem_fullSet hL).1 hm
      exact hcellW m (by linarith) (by linarith))
    (fun m hm => by
      rcases Finset.mem_union.1 hm with hm | hm <;> obtain ⟨h1, h2⟩ := (mem_fullSet hL).1 hm
      · exact hcellW m (by linarith) (by linarith)
      · exact hcellW m (by linarith) (by linarith))
    (fun m => (d : ℝ) * (‖freqPt L m‖ - ρ) ^ (-(d : ℝ) - 1))
    (fun m => (‖freqPt L m‖ - ρ) ^ (-(d : ℝ)))
    (fun m hm ω hω => by
      obtain ⟨h1, -⟩ := (mem_fullSet hL).1 hm
      have hb := abs_le.1 (hcell m ω hω)
      have hc : 0 < ‖freqPt L m‖ - ρ := by linarith
      have := abs_rpow_neg_sub_le (s := d) (Nat.cast_nonneg d) hc (x := ‖ω‖) (y := ‖freqPt L m‖)
        (by linarith) (by linarith)
      calc _ = |‖ω‖ ^ (-(d : ℝ)) - ‖freqPt L m‖ ^ (-(d : ℝ))| := rfl
        _ ≤ d * (‖freqPt L m‖ - ρ) ^ (-(d : ℝ) - 1) * |‖ω‖ - ‖freqPt L m‖| := this
        _ ≤ d * (‖freqPt L m‖ - ρ) ^ (-(d : ℝ) - 1) * ρ :=
            mul_le_mul_of_nonneg_left (hcell m ω hω) (by positivity)
        _ = _ := by ring)
    (fun m hm ω hω => by
      have hlow : K₁ - ρ ≤ ‖freqPt L m‖ := by
        rcases Finset.mem_union.1 hm with hm | hm <;> obtain ⟨h1, h2⟩ := (mem_fullSet hL).1 hm <;> linarith
      have hb := abs_le.1 (hcell m ω hω)
      have hc : 0 < ‖freqPt L m‖ - ρ := by linarith
      rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact Real.rpow_le_rpow_of_nonpos hc (by linarith) (by simp))
  exact h

lemma sum_union_le_of_nonneg {ι : Type*} [DecidableEq ι] (s t : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : ∑ i ∈ s ∪ t, f i ≤ ∑ i ∈ s, f i + ∑ i ∈ t, f i := by
  have := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have h0 : 0 ≤ ∑ i ∈ s ∩ t, f i := Finset.sum_nonneg fun i hi => hf i (Finset.mem_inter.1 hi).1
  linarith

/-- `∫_{K₁ ≤ |u| ≤ R} |u|^{-d} = d|B₁| log(R/K₁)`. -/
lemma integral_cAnn_inv_dim (hd : 0 < d) {K₁ R : ℝ} (hK : 0 < K₁) (hKR : K₁ ≤ R) :
    ∫ u in cAnn d K₁ R, ‖u‖ ^ (-(d : ℝ)) = d * volume.real (ball (0 : Freq d) 1) * Real.log (R / K₁) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hae : cAnn d K₁ R =ᵐ[volume] (annulus K₁ R : Set (Freq d)) := by
    refine (ae_eq_set).2 ⟨measure_mono_null (t := sphere (0 : Freq d) R) (fun u hu => ?_)
      (Measure.addHaar_sphere volume _ _), by
        refine measure_mono_null (t := ∅) (fun u hu => ?_) measure_empty
        exact hu.2 ⟨hu.1.1, hu.1.2.le⟩⟩
    rw [mem_sphere, dist_zero_right]
    by_contra h
    exact hu.2 ⟨hu.1.1, lt_of_le_of_ne hu.1.2 h⟩
  rw [setIntegral_congr_set hae]
  have := integral_annulus_inv_dim (E := Freq d) volume hK hKR
  rwa [finrank_euclideanSpace_fin] at this

lemma card_fullSet_le (hd : 0 < d) {L : ℝ} (hL : 0 < L) :
    ∃ C, 0 ≤ C ∧ ∀ K R, 0 < K → K ≤ R → ((fullSet d L K R).card : ℝ) ≤ C * R ^ d := by
  obtain ⟨C, hC0, hC⟩ := card_ball_le hd (a := 2 * π / L) (by positivity)
  refine ⟨C, hC0, fun K R hK hKR => hC R (by linarith) _ fun m hm => ?_⟩
  obtain ⟨h1, h2⟩ := (mem_fullSet hL).1 hm
  exact ⟨ne_zero_of_norm_ge hK h1, h2⟩

/-- **`∑_{K₀ ≤ |k| ≤ R} |k|^{-d} = (L/2π)^d d|B₁| log R + O(1)`.** -/
theorem sum_fullSet_inv_dim_sub_log_bdd (hd : 0 < d) {L K₀ : ℝ} (hL : 0 < L) (hK : 0 < K₀) :
    ∃ C R₁, ∀ R ≥ R₁, |∑ m ∈ fullSet d L K₀ R, ‖freqPt L m‖ ^ (-(d : ℝ)) -
      (L / (2 * π)) ^ d * (d * volume.real (ball (0 : Freq d) 1)) * Real.log R| ≤ C := by
  classical
  set a := 2 * π / L with ha_def
  have ha : 0 < a := by positivity
  set ρ := a * √d / 2 with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  set K₁ := K₀ + 3 * ρ
  have hK₁ : 2 * ρ < K₁ := by simp only [K₁]; linarith
  set F : (Fin d → ℤ) → ℝ := fun m => ‖freqPt L m‖ ^ (-(d : ℝ))
  set e : ℝ := -(d : ℝ) - 1
  have he : e < -(d : ℝ) := by simp only [e]; linarith
  have hsum := summable_lattice_rpow_all (d := d) ha he
  set T := ∑' m : Fin d → ℤ, ‖latticePt d a m‖ ^ e
  obtain ⟨Cc, hCc0, hCc⟩ := card_fullSet_le hd hL
  set Cin := ∑ m ∈ fullSet d L (K₁ - ρ) (K₁ + ρ), (‖freqPt L m‖ - ρ) ^ (-(d : ℝ))
  set C₀ := ∑ m ∈ fullSet d L K₀ K₁, F m
  set c := (L / (2 * π)) ^ d * (d * volume.real (ball (0 : Freq d) 1))
  refine ⟨C₀ + |c * Real.log K₁| + ρ * (d * (2 ^ (-e) * T)) + (Cin + Cc * 2 ^ d),
    max K₁ (5 * ρ + 1), fun R hR => ?_⟩
  have hK₁R : K₁ ≤ R := le_trans (le_max_left _ _) hR
  have hR5 : 5 * ρ + 1 ≤ R := le_trans (le_max_right _ _) hR
  have hFnn : ∀ m, 0 ≤ F m := fun m => Real.rpow_nonneg (norm_nonneg _) _
  -- K₀ vs K₁
  have hsplit : |∑ m ∈ fullSet d L K₀ R, F m - ∑ m ∈ fullSet d L K₁ R, F m| ≤ C₀ := by
    have hsub : fullSet d L K₁ R ⊆ fullSet d L K₀ R := fun m hm => by
      obtain ⟨h1, h2⟩ := (mem_fullSet hL).1 hm; exact (mem_fullSet hL).2 ⟨by linarith, h2⟩
    have hcov : fullSet d L K₀ R ⊆ fullSet d L K₀ K₁ ∪ fullSet d L K₁ R := fun m hm => by
      obtain ⟨h1, h2⟩ := (mem_fullSet hL).1 hm
      rcases le_total ‖freqPt L m‖ K₁ with h | h
      · exact Finset.mem_union_left _ ((mem_fullSet hL).2 ⟨h1, h⟩)
      · exact Finset.mem_union_right _ ((mem_fullSet hL).2 ⟨h, h2⟩)
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => hFnn m)
    have h2 := (Finset.sum_le_sum_of_subset_of_nonneg hcov (fun m _ _ => hFnn m)).trans
      (sum_union_le_of_nonneg _ _ fun m _ => hFnn m)
    rw [abs_of_nonneg (by linarith)]; linarith
  -- the cell comparison
  have hcellb := sum_fullSet_inv_dim_cell (d := d) hL hK₁ hK₁R
  rw [integral_cAnn_inv_dim hd (by linarith) hK₁R] at hcellb
  have hint : ((2 * π / L) ^ d)⁻¹ * (d * volume.real (ball (0 : Freq d) 1) * Real.log (R / K₁)) =
      c * Real.log R - c * Real.log K₁ := by
    rw [Real.log_div (by linarith) (by linarith), ← inv_pow, inv_div]; simp only [c]; ring
  rw [hint] at hcellb
  -- the gradient sum
  have hgrad : ∑ m ∈ fullSet d L K₁ R, (d * (‖freqPt L m‖ - ρ) ^ (-(d : ℝ) - 1)) ≤ d * (2 ^ (-e) * T) := by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d)
    calc ∑ m ∈ fullSet d L K₁ R, (‖freqPt L m‖ - ρ) ^ e
        ≤ ∑ m ∈ fullSet d L K₁ R, 2 ^ (-e) * ‖latticePt d a m‖ ^ e := by
          refine Finset.sum_le_sum fun m hm => ?_
          obtain ⟨h1, -⟩ := (mem_fullSet hL).1 hm
          have hk : 0 < ‖freqPt L m‖ := by linarith
          have h2 : ‖freqPt L m‖ / 2 ≤ ‖freqPt L m‖ - ρ := by linarith
          calc (‖freqPt L m‖ - ρ) ^ e ≤ (‖freqPt L m‖ / 2) ^ e :=
                Real.rpow_le_rpow_of_nonpos (by positivity) h2 (by simp only [e]; linarith)
            _ = 2 ^ (-e) * ‖latticePt d a m‖ ^ e := by
                rw [Real.div_rpow hk.le (by norm_num), Real.rpow_neg (by norm_num), div_eq_mul_inv, mul_comm]
      _ = 2 ^ (-e) * ∑ m ∈ fullSet d L K₁ R, ‖latticePt d a m‖ ^ e := by rw [Finset.mul_sum]
      _ ≤ 2 ^ (-e) * T := mul_le_mul_of_nonneg_left
          (hsum.sum_le_tsum _ fun m _ => Real.rpow_nonneg (norm_nonneg _) _) (by positivity)
  -- the boundary layers
  have hout : ∑ m ∈ fullSet d L (R - ρ) (R + ρ), (‖freqPt L m‖ - ρ) ^ (-(d : ℝ)) ≤ Cc * 2 ^ d := by
    have hR2 : 0 < R - 2 * ρ := by linarith
    have hterm : ∀ m ∈ fullSet d L (R - ρ) (R + ρ), (‖freqPt L m‖ - ρ) ^ (-(d : ℝ)) ≤
        ((R - 2 * ρ) ^ d)⁻¹ := by
      intro m hm
      obtain ⟨h1, -⟩ := (mem_fullSet hL).1 hm
      rw [← Real.rpow_natCast, ← Real.rpow_neg hR2.le]
      exact Real.rpow_le_rpow_of_nonpos hR2 (by linarith) (by simp)
    refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
    rw [nsmul_eq_mul]
    have hcard := hCc (R - ρ) (R + ρ) (by linarith) (by linarith)
    have hq : ((R + ρ) / (R - 2 * ρ)) ^ d ≤ 2 ^ d :=
      pow_le_pow_left₀ (div_nonneg (by linarith) hR2.le) ((div_le_iff₀ hR2).2 (by linarith)) d
    calc ((fullSet d L (R - ρ) (R + ρ)).card : ℝ) * ((R - 2 * ρ) ^ d)⁻¹
        ≤ Cc * (R + ρ) ^ d * ((R - 2 * ρ) ^ d)⁻¹ :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = Cc * ((R + ρ) / (R - 2 * ρ)) ^ d := by rw [div_pow]; ring
      _ ≤ Cc * 2 ^ d := mul_le_mul_of_nonneg_left hq hCc0
  have hbdry := sum_union_le_of_nonneg (fullSet d L (K₁ - ρ) (K₁ + ρ)) (fullSet d L (R - ρ) (R + ρ))
    (f := fun m => (‖freqPt L m‖ - ρ) ^ (-(d : ℝ))) (fun m hm => by
      obtain ⟨h1, -⟩ := (mem_fullSet hL).1 hm
      exact Real.rpow_nonneg (by linarith) _)
  have hgradρ := mul_le_mul_of_nonneg_left hgrad hρ0
  have hlog := le_abs_self (c * Real.log K₁)
  have hlog' := neg_abs_le (c * Real.log K₁)
  rw [← ha_def, ← hρ] at hcellb
  simp only [F] at hsplit
  rw [abs_le] at hsplit hcellb ⊢
  constructor <;> linarith [hsplit.1, hsplit.2, hcellb.1, hcellb.2]

/-- A bounded error is `o(log R)`. -/
lemma tendsto_div_log_of_bdd {f : ℝ → ℝ} {c C R₁ : ℝ} (hf : ∀ R ≥ R₁, |f R - c * Real.log R| ≤ C) :
    Tendsto (fun R => f R / Real.log R) atTop (𝓝 c) := by
  have h0 : Tendsto (fun R => (f R - c * Real.log R) / Real.log R) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := C)).div_atTop Real.tendsto_log_atTop)
    filter_upwards [eventually_ge_atTop R₁, Real.tendsto_log_atTop.eventually_gt_atTop 0] with R hR hl
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hl]
    exact div_le_div_of_nonneg_right (hf R hR) hl.le
  have h1 := h0.add_const c
  rw [zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 0] with R hl
  field_simp; ring

/-- **`(∑_{K₀ ≤ |k| ≤ R} |k|^{-d}) / log R → (L/2π)^d |S^{d-1}|`** (`|S^{d-1}| = d|B₁|`). -/
theorem tendsto_sum_fullSet_inv_dim_div_log (hd : 0 < d) {L K₀ : ℝ} (hL : 0 < L) (hK : 0 < K₀) :
    Tendsto (fun R => (∑ m ∈ fullSet d L K₀ R, ‖freqPt L m‖ ^ (-(d : ℝ))) / Real.log R) atTop
      (𝓝 ((L / (2 * π)) ^ d * (d * volume.real (ball (0 : Freq d) 1)))) := by
  obtain ⟨C, R₁, h⟩ := sum_fullSet_inv_dim_sub_log_bdd hd hL hK
  exact tendsto_div_log_of_bdd h

/-- **The half lattice**: `(∑_{k ∈ 𝒦, K₀ ≤ |k| ≤ R} |k|^{-d}) / log R → ½(L/2π)^d |S^{d-1}|`. -/
theorem tendsto_sum_freqSet_inv_dim_div_log (hd : 0 < d) {L K₀ : ℝ} (hL : 0 < L) (hK : 0 < K₀) :
    Tendsto (fun R => (∑ m ∈ freqSet d L K₀ R, ‖freqPt L m‖ ^ (-(d : ℝ))) / Real.log R) atTop
      (𝓝 ((L / (2 * π)) ^ d * (d * volume.real (ball (0 : Freq d) 1)) / 2)) := by
  refine ((tendsto_sum_fullSet_inv_dim_div_log hd hL hK).div_const 2).congr fun R => ?_
  rw [sum_freqSet_half hL hK (fun m => by rw [freqPt_neg, norm_neg])]
  ring

/-- `|S³| = 4|B₁| = 2π²`. -/
theorem sphereArea_four : (4 : ℕ) * volume.real (ball (0 : Freq 4) 1) = 2 * π ^ 2 := by
  rw [measureReal_def, EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
  have hG : Real.Gamma ((4 : ℕ) / 2 + 1) = 2 := by
    rw [show ((4 : ℕ) : ℝ) / 2 + 1 = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
  rw [show (((4 : ℕ) : ℝ)) = ((4 : ℕ) : ℝ) from rfl]
  rw [ENNReal.toReal_ofReal (by positivity)]
  have hs : √π ^ 4 = π ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt Real.pi_pos.le]
  push_cast at hG ⊢
  rw [hG, hs]; ring

/-- **Negligible weights**: if `η → 0` along the cofinite filter, `w ≥ 0`, `D_N → ∞` and `∑_{S_N} w / D_N → c`, then
`∑_{S_N} |η| w / D_N → 0`. -/
theorem tendsto_sum_abs_mul_div_of_cofinite {ι : Type*} {η w : ι → ℝ} (hη : Tendsto η cofinite (𝓝 0))
    (hw : ∀ i, 0 ≤ w i) {S : ℕ → Finset ι} {D : ℕ → ℝ} {c : ℝ} (hD : Tendsto D atTop atTop)
    (hc : Tendsto (fun N => (∑ i ∈ S N, w i) / D N) atTop (𝓝 c)) :
    Tendsto (fun N => (∑ i ∈ S N, |η i| * w i) / D N) atTop (𝓝 0) := by
  classical
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ := ε / (2 * (|c| + 1))
  have hδ : 0 < δ := by positivity
  have hfin : {i | ¬ (η i ∈ ball (0 : ℝ) δ)}.Finite :=
    Filter.eventually_cofinite.1 (hη.eventually (ball_mem_nhds 0 hδ))
  set F0 := hfin.toFinset
  set K := ∑ i ∈ F0, |η i| * w i
  have hK : Tendsto (fun N => K / D N) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hD
  filter_upwards [hD.eventually_gt_atTop 0, hK.eventually (gt_mem_nhds (half_pos hε)),
    hc.eventually (gt_mem_nhds (lt_of_le_of_lt (le_abs_self c) (lt_add_one |c|)))] with N hDN hKN hcN
  have hsplit : ∑ i ∈ S N, |η i| * w i ≤ K + δ * ∑ i ∈ S N, w i := by
    rw [← Finset.sum_filter_add_sum_filter_not (S N) (· ∈ F0)]
    refine add_le_add ?_ ?_
    · exact Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => (Finset.mem_filter.1 hi).2)
        (fun i _ _ => mul_nonneg (abs_nonneg _) (hw i))
    · rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun i hi => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun i _ _ => mul_nonneg hδ.le (hw i))
      have hi2 := (Finset.mem_filter.1 hi).2
      have : |η i| < δ := by
        by_contra h
        exact hi2 (hfin.mem_toFinset.2 fun hb => h (by simpa [Real.dist_eq] using hb))
      exact mul_le_mul_of_nonneg_right this.le (hw i)
  have h0 : 0 ≤ ∑ i ∈ S N, |η i| * w i := Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (hw i)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg h0 hDN.le)]
  calc (∑ i ∈ S N, |η i| * w i) / D N ≤ (K + δ * ∑ i ∈ S N, w i) / D N :=
        div_le_div_of_nonneg_right hsplit hDN.le
    _ = K / D N + δ * ((∑ i ∈ S N, w i) / D N) := by ring
    _ < ε / 2 + δ * (|c| + 1) := by
        refine add_lt_add_of_lt_of_le hKN (mul_le_mul_of_nonneg_left hcN.le hδ.le)
    _ = ε := by simp only [δ]; field_simp; ring

end GaussianLean
