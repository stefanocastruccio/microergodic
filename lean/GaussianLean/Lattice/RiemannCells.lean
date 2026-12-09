import Mathlib
import GaussianLean.Tapers.WindowRiemann

/-!
# Riemann sums with a modulus of continuity, and lattice sums of `|k|^{-s}` by cells
(paper: Section `app:grid`, "Riemann sums"; Lemma `lem:lattice`)

* `riemann_modulus`: for `F` continuous, supported in `B(0,ρ)`, with oscillation `≤ ε` at distance `≤ h√d/2`,
  `|h^d ∑_m F(hm) - ∫F| ≤ ε K_{d,ρ}` (cell tiling, as `riemann_real`).
* `tendsto_riemann`: for `F` continuous with compact support and `δ_N → 0⁺`, `δ^d ∑_m F(δm) → ∫F`.
* `sum_le_setIntegral_of_cells`: a weighted lattice sum is bounded by an integral when the weights are dominated on
  the cells.
* `lattice_rpow_sum_le`: `δ^d ∑_{0 < |δm| ≤ R} |δm|^{-s} ≤ C R^{d-s}` for `0 ≤ s < d`, uniformly in `δ`.
-/

open MeasureTheory Real Metric Filter
open scoped Topology

namespace GaussianLean

variable {d : ℕ}

/-- **Riemann sums with a modulus of continuity.** -/
theorem riemann_modulus {F : Freq d → ℝ} {ρ h ε : ℝ} (hd : 0 < d) (hρ : 0 ≤ ρ) (hF : SuppIn F ρ)
    (hcont : Continuous F) (hε : 0 ≤ ε)
    (hosc : ∀ x y, ‖x - y‖ ≤ h * √d / 2 → |F x - F y| ≤ ε) (hh : 0 < h) (hh1 : h ≤ 1) :
    |h ^ d * ∑ m ∈ box d ⌈ρ / h⌉₊, F (latticePt d h m) - ∫ x, F x| ≤
      ε * (2 * (ρ + 2 * √d + 1) + 3) ^ d := by
  classical
  set R := ρ + √d + 1
  set ρc := h * √d / 2
  have hsd : 0 ≤ √(d : ℝ) := Real.sqrt_nonneg _
  have hsd0 : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
  have hρc : ρc ≤ √d / 2 := by
    simp only [ρc]; have := mul_le_mul_of_nonneg_right hh1 hsd; linarith
  have hρc0 : 0 < ρc := by positivity
  set n := ⌈(R + √d) / h⌉₊
  set Ω : Set (Freq d) := closedBall 0 R
  have hFi : Integrable F := hcont.integrable_of_hasCompactSupport (hasCompactSupport_of_suppIn hF)
  set S := (box d n).filter fun m => (closedBall (lcPt d h m) ρc ∩ closure Ω).Nonempty
  set B := (box d n).filter fun m => (closedBall (lcPt d h m) ρc ∩ frontier Ω).Nonempty
  have hbox : ∀ m, ‖latticePt d h m‖ ≤ R + √d → m ∈ box d n := fun m hm => mem_box_of_norm_le hh hm
  have hnear : ∀ m, (closedBall (lcPt d h m) ρc ∩ closure Ω).Nonempty → ‖latticePt d h m‖ ≤ R + √d := by
    rintro m ⟨z, hz1, hz2⟩
    rw [closure_closedBall, mem_closedBall_zero_iff] at hz2
    rw [mem_closedBall, dist_eq_norm] at hz1
    have := norm_sub_norm_le (lcPt d h m) z
    rw [norm_sub_rev] at this
    rw [← lcPt_eq_latticePt]; linarith
  have hS_in : ∀ m, closedBall (lcPt d h m) ρc ⊆ Ω → m ∈ S := by
    intro m hm
    have hc : lcPt d h m ∈ closedBall (lcPt d h m) ρc ∩ closure Ω :=
      ⟨mem_closedBall_self hρc0.le, subset_closure (hm (mem_closedBall_self hρc0.le))⟩
    exact Finset.mem_filter.2 ⟨hbox m (hnear m ⟨_, hc⟩), ⟨_, hc⟩⟩
  have hS_out : ∀ m ∈ S, (closedBall (lcPt d h m) ρc ∩ closure Ω).Nonempty :=
    fun m hm => (Finset.mem_filter.1 hm).2
  have hB : ∀ m, (closedBall (lcPt d h m) ρc ∩ frontier Ω).Nonempty → m ∈ B := by
    rintro m ⟨z, hz1, hz2⟩
    refine Finset.mem_filter.2 ⟨hbox m (hnear m ⟨z, hz1, frontier_subset_closure hz2⟩), ⟨z, hz1, hz2⟩⟩
  have hG : ∀ m ∈ S, ∀ ω ∈ latticeCell d h m, |F ω - F (lcPt d h m)| ≤ ρc * (ε / ρc) := by
    intro m _ ω hω
    have h1 := latticeCell_subset_closedBall hh m hω
    rw [mem_closedBall, dist_eq_norm] at h1
    rw [mul_div_cancel₀ _ hρc0.ne']
    exact hosc _ _ h1
  have hFs : ∀ m ∈ B, ∀ ω ∈ latticeCell d h m, |F ω| ≤ 0 := by
    intro m hm ω hω
    obtain ⟨z, hz1, hz2⟩ := (Finset.mem_filter.1 hm).2
    have hzR : ‖z‖ = R := by
      have := frontier_closedBall_subset_sphere hz2; rwa [mem_sphere_zero_iff_norm] at this
    have h1 := latticeCell_subset_closedBall hh m hω
    rw [mem_closedBall, dist_eq_norm] at h1 hz1
    have h2 : ‖z - ω‖ ≤ 2 * ρc := by
      have := norm_sub_le (z - lcPt d h m) (ω - lcPt d h m)
      rw [sub_sub_sub_cancel_right] at this
      have hρcd : ρc = h * √d / 2 := rfl
      linarith
    have hR : R = ρ + √d + 1 := rfl
    have h3 : ρ < ‖ω‖ := by
      have := norm_sub_norm_le z ω; linarith
    rw [zero_of_suppIn hF h3, abs_zero]
  have hmain := lattice_sum_comparison_cells hh (Ω := Ω) measurableSet_closedBall S B hS_in hS_out hB
    (F := F) (W := Set.univ) hFi.integrableOn (Set.subset_univ _) (fun _ _ => Set.subset_univ _)
    (fun _ _ => Set.subset_univ _) (fun _ => ε / ρc) (fun _ => 0) hG hFs
  simp only [Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul] at hmain
  have hΩ : ∫ ω in Ω, F ω = ∫ ω, F ω :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      have hx' : R < ‖x‖ := by simpa [Ω] using hx
      have hR : R = ρ + √d + 1 := rfl
      exact zero_of_suppIn hF (by linarith)
  have hsum : ∑ m ∈ S, F (lcPt d h m) = ∑ m ∈ box d ⌈ρ / h⌉₊, F (latticePt d h m) := by
    have z1 : ∀ m ∉ S, F (latticePt d h m) = 0 := by
      intro m hm
      by_contra hne
      have hn := hF _ hne
      apply hm
      refine hS_in m fun ω hω => ?_
      rw [mem_closedBall, dist_eq_norm] at hω
      rw [mem_closedBall_zero_iff]
      have := norm_le_norm_add_norm_sub' ω (lcPt d h m)
      rw [lcPt_eq_latticePt] at this hω
      have hR : R = ρ + √d + 1 := rfl
      linarith
    have z2 : ∀ m ∉ box d ⌈ρ / h⌉₊, F (latticePt d h m) = 0 := by
      intro m hm; by_contra hne; exact hm (mem_box_of_norm_le hh (hF _ hne))
    show ∑ m ∈ S, F (latticePt d h m) = _
    have t1 : ∑' m, F (latticePt d h m) = ∑ m ∈ S, F (latticePt d h m) := tsum_eq_sum z1
    have t2 : ∑' m, F (latticePt d h m) = ∑ m ∈ box d ⌈ρ / h⌉₊, F (latticePt d h m) := tsum_eq_sum z2
    rw [← t1, t2]
  rw [hsum, hΩ] at hmain
  have hpos : 0 < h ^ d := pow_pos hh d
  have hcard : (h ^ d) * (S.card : ℝ) ≤ (2 * (ρ + 2 * √d + 1) + 3) ^ d := by
    have hc1 : (S.card : ℝ) ≤ (2 * n + 1) ^ d := by
      have := Finset.card_filter_le (box d n) fun m => (closedBall (lcPt d h m) ρc ∩ closure Ω).Nonempty
      rw [card_box] at this; exact_mod_cast this
    have hn : (n : ℝ) ≤ (R + √d) / h + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : h * (2 * (n : ℝ) + 1) ≤ 2 * (ρ + 2 * √d + 1) + 3 := by
      have : h * (n : ℝ) ≤ R + √d + h := by
        calc h * (n : ℝ) ≤ h * ((R + √d) / h + 1) := mul_le_mul_of_nonneg_left hn hh.le
          _ = R + √d + h := by field_simp
      simp only [R] at this; nlinarith
    calc h ^ d * (S.card : ℝ) ≤ h ^ d * (2 * n + 1) ^ d := mul_le_mul_of_nonneg_left hc1 hpos.le
      _ = (h * (2 * n + 1)) ^ d := by rw [mul_pow]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h2 d
  have e : h ^ d * ∑ m ∈ box d ⌈ρ / h⌉₊, F (latticePt d h m) - ∫ x, F x =
      h ^ d * (∑ m ∈ box d ⌈ρ / h⌉₊, F (latticePt d h m) - (h ^ d)⁻¹ * ∫ ω, F ω) := by
    field_simp
  rw [e, abs_mul, abs_of_pos hpos]
  calc h ^ d * |∑ m ∈ box d ⌈ρ / h⌉₊, F (latticePt d h m) - (h ^ d)⁻¹ * ∫ ω, F ω|
      ≤ h ^ d * (ρc * ((S.card : ℝ) * (ε / ρc))) := mul_le_mul_of_nonneg_left hmain hpos.le
    _ = ε * (h ^ d * (S.card : ℝ)) := by field_simp
    _ ≤ ε * (2 * (ρ + 2 * √d + 1) + 3) ^ d := mul_le_mul_of_nonneg_left hcard hε

/-- A finite lattice sum over any index set containing the support equals the sum over the box. -/
lemma sum_eq_sum_box {F : Freq d → ℝ} {ρ δ : ℝ} (hδ : 0 < δ) (hF : SuppIn F ρ) (S : Finset (Fin d → ℤ))
    (hS : ∀ m, F (latticePt d δ m) ≠ 0 → m ∈ S) :
    ∑ m ∈ S, F (latticePt d δ m) = ∑ m ∈ box d ⌈ρ / δ⌉₊, F (latticePt d δ m) := by
  have z1 : ∀ m ∉ S, F (latticePt d δ m) = 0 := fun m hm => by by_contra h; exact hm (hS m h)
  have z2 : ∀ m ∉ box d ⌈ρ / δ⌉₊, F (latticePt d δ m) = 0 := by
    intro m hm; by_contra hne; exact hm (mem_box_of_norm_le hδ (hF _ hne))
  have t1 : ∑' m, F (latticePt d δ m) = ∑ m ∈ S, F (latticePt d δ m) := tsum_eq_sum z1
  have t2 : ∑' m, F (latticePt d δ m) = ∑ m ∈ box d ⌈ρ / δ⌉₊, F (latticePt d δ m) := tsum_eq_sum z2
  rw [← t1, t2]

/-- **Riemann sums converge** for a continuous function supported in a ball. -/
theorem tendsto_riemann {F : Freq d → ℝ} {ρ : ℝ} (hd : 0 < d) (hρ : 0 ≤ ρ) (hF : SuppIn F ρ)
    (hcont : Continuous F) {ι : Type*} {l : Filter ι} {δ : ι → ℝ} (hδ : Tendsto δ l (𝓝[>] 0)) :
    Tendsto (fun N => δ N ^ d * ∑ m ∈ box d ⌈ρ / δ N⌉₊, F (latticePt d (δ N) m)) l (𝓝 (∫ x, F x)) := by
  have hu : UniformContinuous F := (hasCompactSupport_of_suppIn hF).uniformContinuous_of_continuous hcont
  rw [Metric.uniformContinuous_iff] at hu
  rw [Metric.tendsto_nhds]
  intro ε hε
  set K := (2 * (ρ + 2 * √d + 1) + 3) ^ d
  have hK : 0 ≤ K := by positivity
  obtain ⟨η, hη, hηF⟩ := hu (ε / (2 * (K + 1))) (by positivity)
  have hsd0 : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
  have h1 : ∀ᶠ N in l, 0 < δ N := hδ (self_mem_nhdsWithin)
  have h2 : ∀ᶠ N in l, δ N < min 1 (η / √d) := by
    have : Set.Iio (min 1 (η / √d)) ∈ 𝓝[>] (0:ℝ) :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_min one_pos (by positivity)))
    exact hδ this
  filter_upwards [h1, h2] with N hN0 hN1
  have hN1' : δ N ≤ 1 := (lt_of_lt_of_le hN1 (min_le_left _ _)).le
  have hN2 : δ N * √d < η := by
    have := lt_of_lt_of_le hN1 (min_le_right _ _)
    rwa [lt_div_iff₀ hsd0] at this
  have hosc : ∀ x y, ‖x - y‖ ≤ δ N * √d / 2 → |F x - F y| ≤ ε / (2 * (K + 1)) := by
    intro x y hxy
    have : dist x y < η := by rw [dist_eq_norm]; nlinarith
    exact (hηF this).le
  have hb := riemann_modulus hd hρ hF hcont (by positivity) hosc hN0 hN1'
  rw [Real.dist_eq]
  calc _ ≤ ε / (2 * (K + 1)) * K := hb
    _ < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith

/-- **Lattice sums are dominated by integrals over a region containing the cells.** -/
theorem sum_le_setIntegral_of_cells {δ : ℝ} (hδ : 0 < δ) (S : Finset (Fin d → ℤ)) {U : Set (Freq d)}
    (hU : MeasurableSet U) (hsub : ∀ m ∈ S, latticeCell d δ m ⊆ U) {g : Freq d → ℝ}
    (hgi : IntegrableOn g U) (hg0 : ∀ u ∈ U, 0 ≤ g u) (w : (Fin d → ℤ) → ℝ)
    (hw : ∀ m ∈ S, ∀ᵐ u ∂(volume.restrict (latticeCell d δ m)), w m ≤ g u) :
    δ ^ d * ∑ m ∈ S, w m ≤ ∫ u in U, g u := by
  have e1 : δ ^ d * ∑ m ∈ S, w m = ∑ m ∈ S, ∫ _ in latticeCell d δ m, w m := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [setIntegral_const, latticeCell_real_volume hδ, smul_eq_mul]
  have e2 : ∑ m ∈ S, ∫ _ in latticeCell d δ m, w m ≤ ∑ m ∈ S, ∫ u in latticeCell d δ m, g u := by
    refine Finset.sum_le_sum fun m hm => ?_
    refine setIntegral_mono_ae_restrict ?_ (hgi.mono_set (hsub m hm)) (hw m hm)
    exact integrableOn_const (latticeCell_volume_lt_top hδ m).ne
  have e3 : ∑ m ∈ S, ∫ u in latticeCell d δ m, g u = ∫ u in ⋃ m ∈ S, latticeCell d δ m, g u :=
    (integral_biUnion_finset S (fun m _ => latticeCell_measurableSet δ m)
      (fun m _ m' _ hmm' => latticeCell_disjoint hδ hmm') (fun m hm => hgi.mono_set (hsub m hm))).symm
  have e4 : ∫ u in ⋃ m ∈ S, latticeCell d δ m, g u ≤ ∫ u in U, g u :=
    setIntegral_mono_set hgi ((ae_restrict_iff' hU).2 (Eventually.of_forall hg0))
      (Eventually.of_forall fun u hu => Set.iUnion₂_subset hsub hu)
  linarith

lemma nontrivial_freq' (hd : 0 < d) : Nontrivial (Freq d) := by
  have : Module.finrank ℝ (Freq d) = d := finrank_euclideanSpace_fin
  exact Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)

lemma ae_ne_zero_freq' (hd : 0 < d) : ∀ᵐ x ∂(volume : Measure (Freq d)), x ≠ 0 := by
  have := nontrivial_freq' hd
  exact Measure.ae_ne _ _

lemma finrank_freq' : Module.finrank ℝ (Freq d) = d := finrank_euclideanSpace_fin

lemma integrableOn_rpow_neg_norm {s : ℝ} (hd : 0 < d) (hs : s < d) (r : ℝ) :
    IntegrableOn (fun u : Freq d => ‖u‖ ^ (-s)) (closedBall 0 r) := by
  have h := integrableOn_ball_of_norm_le_rpow (μ := volume) (E := Freq d) (f := fun u : Freq d => ‖u‖ ^ (-s))
    (C := 1) (α := s) (r := r + 1) (by rw [finrank_freq']; exact hd) (by rw [finrank_freq']; exact hs)
    (Eventually.of_forall fun x => by
      rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)])
    (continuous_norm.measurable.pow_const _).aestronglyMeasurable
  exact h.mono_set (closedBall_subset_ball (by linarith))

/-- `∫_{|u| ≤ r} |u|^{-s} = r^{d-s} ∫_{|u| ≤ 1} |u|^{-s}`. -/
lemma setIntegral_rpow_neg_norm_closedBall {s r : ℝ} (hr : 0 < r) :
    ∫ u in closedBall (0 : Freq d) r, ‖u‖ ^ (-s) =
      r ^ ((d : ℝ) - s) * ∫ u in closedBall (0 : Freq d) 1, ‖u‖ ^ (-s) := by
  rw [← integral_indicator measurableSet_closedBall, ← integral_indicator measurableSet_closedBall]
  have hc := Measure.integral_comp_smul (μ := (volume : Measure (Freq d)))
    ((closedBall (0 : Freq d) r).indicator fun u => ‖u‖ ^ (-s)) r
  rw [finrank_freq'] at hc
  have hfun : (fun v : Freq d => (closedBall (0 : Freq d) r).indicator (fun u => ‖u‖ ^ (-s)) (r • v)) =
      fun v => r ^ (-s) * (closedBall (0 : Freq d) 1).indicator (fun u => ‖u‖ ^ (-s)) v := by
    funext v
    by_cases hv : ‖v‖ ≤ 1
    · have h1 : r • v ∈ closedBall (0 : Freq d) r := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr.le]; nlinarith [norm_nonneg v]
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem (mem_closedBall_zero_iff.2 hv), norm_smul,
        Real.norm_of_nonneg hr.le, Real.mul_rpow hr.le (norm_nonneg _)]
    · have h1 : r • v ∉ closedBall (0 : Freq d) r := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr.le]; push Not at hv ⊢; nlinarith
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (by rwa [mem_closedBall_zero_iff]), mul_zero]
  rw [hfun, integral_const_mul] at hc
  have hrd : (0 : ℝ) < r ^ d := pow_pos hr d
  rw [abs_of_pos (inv_pos.2 hrd), smul_eq_mul] at hc
  have : ∫ x, (closedBall (0 : Freq d) r).indicator (fun u => ‖u‖ ^ (-s)) x =
      r ^ d * (r ^ (-s) * ∫ v, (closedBall (0 : Freq d) 1).indicator (fun u => ‖u‖ ^ (-s)) v) := by
    rw [hc]; field_simp
  rw [this, ← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hr, ← sub_eq_add_neg]

/-- **Lattice sums of `|k|^{-s}`, `0 ≤ s < d`**: `δ^d ∑_{0 < |δm| ≤ R} |δm|^{-s} ≤ C R^{d-s}`, uniformly in `δ > 0`. -/
theorem lattice_rpow_sum_le {s : ℝ} (hs0 : 0 ≤ s) (hs : s < d) :
    ∃ C, 0 ≤ C ∧ ∀ δ > 0, ∀ R ≥ 0, ∀ S : Finset (Fin d → ℤ), (∀ m ∈ S, m ≠ 0 ∧ ‖latticePt d δ m‖ ≤ R) →
      δ ^ d * ∑ m ∈ S, ‖latticePt d δ m‖ ^ (-s) ≤ C * R ^ ((d : ℝ) - s) := by
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; simp at hs; linarith
    · exact h
  set c₁ : ℝ := 1 + √d / 2
  have hc₁ : 1 ≤ c₁ := by simp only [c₁]; linarith [Real.sqrt_nonneg (d : ℝ)]
  set I₁ := ∫ u in closedBall (0 : Freq d) 1, ‖u‖ ^ (-s)
  have hI₁ : 0 ≤ I₁ := setIntegral_nonneg measurableSet_closedBall fun u _ => Real.rpow_nonneg (norm_nonneg _) _
  refine ⟨c₁ ^ s * (c₁ ^ ((d : ℝ) - s) * I₁), by positivity, fun δ hδ R hR S hS => ?_⟩
  rcases hR.lt_or_eq with hR | hR
  swap
  · -- `R = 0`: no nonzero lattice point
    have : S = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun m hm => ?_
      obtain ⟨hm0, hmR⟩ := hS m hm
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hm0
      have h1 := abs_apply_le_norm (latticePt d δ m) i
      rw [latticePt_apply, abs_mul, abs_of_pos hδ] at h1
      have h2 : (1 : ℝ) ≤ |(m i : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hi
      rw [← hR] at hmR; nlinarith
    subst this; simp only [Finset.sum_empty, mul_zero]
    positivity
  -- norms of nonzero lattice points are at least `δ`
  have hge : ∀ m ∈ S, δ ≤ ‖latticePt d δ m‖ := by
    intro m hm
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (hS m hm).1
    have h1 := abs_apply_le_norm (latticePt d δ m) i
    rw [latticePt_apply, abs_mul, abs_of_pos hδ] at h1
    have h2 : (1 : ℝ) ≤ |(m i : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hi
    nlinarith
  have hcell : ∀ m ∈ S, ∀ u ∈ latticeCell d δ m, ‖u‖ ≤ c₁ * ‖latticePt d δ m‖ := by
    intro m hm u hu
    have h1 := latticeCell_subset_closedBall hδ m hu
    rw [mem_closedBall, dist_eq_norm, lcPt_eq_latticePt] at h1
    have h2 := norm_le_norm_add_norm_sub' u (latticePt d δ m)
    have h3 := hge m hm
    have : δ * √d / 2 ≤ ‖latticePt d δ m‖ * (√d / 2) := by
      have := mul_le_mul_of_nonneg_right h3 (by positivity : (0:ℝ) ≤ √d / 2); linarith
    simp only [c₁]; nlinarith
  have hb := sum_le_setIntegral_of_cells hδ S (U := closedBall 0 (c₁ * R)) measurableSet_closedBall
    (g := fun u => c₁ ^ s * ‖u‖ ^ (-s))
    (fun m hm u hu => mem_closedBall_zero_iff.2 ((hcell m hm u hu).trans
      (mul_le_mul_of_nonneg_left (hS m hm).2 (by linarith))))
    ((integrableOn_rpow_neg_norm hd hs _).const_mul _) (fun u _ => by positivity)
    (fun m => ‖latticePt d δ m‖ ^ (-s)) (fun m hm => by
      have hnull : ∀ᵐ u ∂(volume : Measure (Freq d)), u ≠ 0 := ae_ne_zero_freq' hd
      refine (ae_restrict_iff' (latticeCell_measurableSet δ m)).2 ?_
      filter_upwards [hnull] with u hu0 hu
      have hu1 := hcell m hm u hu
      have hpos : 0 < ‖u‖ := norm_pos_iff.2 hu0
      have hmpos : 0 < ‖latticePt d δ m‖ := lt_of_lt_of_le hδ (hge m hm)
      have : (c₁ * ‖latticePt d δ m‖) ^ (-s) ≤ ‖u‖ ^ (-s) :=
        Real.rpow_le_rpow_of_nonpos hpos hu1 (by linarith)
      rw [Real.mul_rpow (by linarith) hmpos.le] at this
      have hc : 0 < c₁ ^ s := Real.rpow_pos_of_pos (by linarith) _
      calc ‖latticePt d δ m‖ ^ (-s) = c₁ ^ s * (c₁ ^ (-s) * ‖latticePt d δ m‖ ^ (-s)) := by
            rw [← mul_assoc, ← Real.rpow_add (by linarith)]; simp
        _ ≤ c₁ ^ s * ‖u‖ ^ (-s) := mul_le_mul_of_nonneg_left this hc.le)
  refine hb.trans (le_of_eq ?_)
  rw [integral_const_mul, setIntegral_rpow_neg_norm_closedBall (by positivity),
    Real.mul_rpow (by linarith) hR.le]
  ring

/-! ### Shells and cutoffs -/

/-- `ω_d = |B(0,1)|`. -/
noncomputable def unitBallVol (d : ℕ) : ℝ := volume.real (closedBall (0 : Freq d) 1)

lemma unitBallVol_nonneg : 0 ≤ unitBallVol d := measureReal_nonneg

lemma volume_shell {a b : ℝ} (hd : 0 < d) (ha : 0 ≤ a) (hab : a ≤ b) :
    volume.real (closedBall (0 : Freq d) b \ ball 0 a) = (b ^ d - a ^ d) * unitBallVol d := by
  have := nontrivial_freq' hd
  rw [measureReal_sdiff (ball_subset_closedBall.trans (closedBall_subset_closedBall hab)) measurableSet_ball
      measure_closedBall_lt_top.ne,
    ← Measure.addHaar_real_closedBall_eq_addHaar_real_ball,
    Measure.addHaar_real_closedBall' _ _ (ha.trans hab),
    Measure.addHaar_real_closedBall' _ _ ha, finrank_freq']
  unfold unitBallVol; ring

/-- **Lattice points in a shell**: `δ^d #{m : a ≤ |δm| ≤ b} ≤ ((b+κ)^d - (a-κ)^d) ω_d` when `δ√d/2 ≤ κ ≤ a`. -/
lemma shell_count_le {δ κ a b : ℝ} (hd : 0 < d) (hδ : 0 < δ) (hκ : δ * √d / 2 ≤ κ) (ha : κ ≤ a) (hab : a ≤ b)
    (S : Finset (Fin d → ℤ)) (hS : ∀ m ∈ S, a ≤ ‖latticePt d δ m‖ ∧ ‖latticePt d δ m‖ ≤ b) :
    δ ^ d * (S.card : ℝ) ≤ ((b + κ) ^ d - (a - κ) ^ d) * unitBallVol d := by
  have hκ0 : 0 ≤ κ := le_trans (by positivity) hκ
  have hU : MeasurableSet (closedBall (0 : Freq d) (b + κ) \ ball 0 (a - κ)) :=
    measurableSet_closedBall.diff measurableSet_ball
  have hfin : volume (closedBall (0 : Freq d) (b + κ) \ ball 0 (a - κ)) ≠ ⊤ :=
    ((measure_mono Set.sdiff_subset).trans_lt measure_closedBall_lt_top).ne
  have hb := sum_le_setIntegral_of_cells hδ S hU ?_ (g := fun _ => (1 : ℝ)) (integrableOn_const hfin)
    (fun _ _ => zero_le_one) (fun _ => 1) (fun m _ => Eventually.of_forall fun _ => le_rfl)
  · rw [setIntegral_const, smul_eq_mul, mul_one, volume_shell hd (by linarith) (by linarith)] at hb
    simpa using hb
  · intro m hm u hu
    have h1 := latticeCell_subset_closedBall hδ m hu
    rw [mem_closedBall, dist_eq_norm, lcPt_eq_latticePt] at h1
    have h2 := norm_le_norm_add_norm_sub' u (latticePt d δ m)
    have h3 := norm_sub_norm_le (latticePt d δ m) u
    rw [norm_sub_rev] at h3
    obtain ⟨hm1, hm2⟩ := hS m hm
    refine ⟨mem_closedBall_zero_iff.2 (by linarith), fun h => ?_⟩
    rw [mem_ball_zero_iff] at h; linarith

/-- Inner cutoff: `0` on `|u| ≤ η`, `1` on `|u| ≥ 2η`. -/
noncomputable def cutIn (η : ℝ) (u : Freq d) : ℝ := min 1 (max 0 (‖u‖ / η - 1))

/-- Outer cutoff: `1` on `|u| ≤ r`, `0` on `|u| ≥ r + κ`. -/
noncomputable def cutOut (r κ : ℝ) (u : Freq d) : ℝ := min 1 (max 0 ((r + κ - ‖u‖) / κ))

lemma continuous_cutIn (η : ℝ) : Continuous (cutIn (d := d) η) := by
  unfold cutIn; fun_prop

lemma continuous_cutOut (r κ : ℝ) : Continuous (cutOut (d := d) r κ) := by
  unfold cutOut; fun_prop

lemma cutIn_mem (η : ℝ) (u : Freq d) : 0 ≤ cutIn η u ∧ cutIn η u ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

lemma cutOut_mem (r κ : ℝ) (u : Freq d) : 0 ≤ cutOut r κ u ∧ cutOut r κ u ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

lemma cutIn_eq_one {η : ℝ} (hη : 0 < η) {u : Freq d} (hu : 2 * η ≤ ‖u‖) : cutIn η u = 1 := by
  unfold cutIn
  have : 1 ≤ ‖u‖ / η - 1 := by rw [le_sub_iff_add_le, le_div_iff₀ hη]; linarith
  rw [max_eq_right (by linarith), min_eq_left this]

lemma cutIn_eq_zero {η : ℝ} (hη : 0 < η) {u : Freq d} (hu : ‖u‖ ≤ η) : cutIn η u = 0 := by
  unfold cutIn
  have : ‖u‖ / η - 1 ≤ 0 := by rw [sub_nonpos, div_le_one hη]; exact hu
  rw [max_eq_left this, min_eq_right zero_le_one]

lemma cutOut_eq_one {r κ : ℝ} (hκ : 0 < κ) {u : Freq d} (hu : ‖u‖ ≤ r) : cutOut r κ u = 1 := by
  unfold cutOut
  have : 1 ≤ (r + κ - ‖u‖) / κ := by rw [le_div_iff₀ hκ]; linarith
  rw [max_eq_right (by linarith), min_eq_left this]

lemma cutOut_eq_zero {r κ : ℝ} (hκ : 0 < κ) {u : Freq d} (hu : r + κ ≤ ‖u‖) : cutOut r κ u = 0 := by
  unfold cutOut
  have : (r + κ - ‖u‖) / κ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hκ.le
  rw [max_eq_left this, min_eq_right zero_le_one]

/-! ### Riemann sums with an integrable power singularity -/

/-- **Riemann sums for `|u|^{-s} φ(u)` on a ball, `0 ≤ s < d`**, with `φ` bounded and continuous on the punctured
ball: `δ^d ∑_{t ≤ |δm| ≤ r} |δm|^{-s} φ(δm) → ∫_{|u| ≤ r} |u|^{-s} φ(u) du` as `δ → 0⁺`, `t → 0⁺`. -/
theorem tendsto_singular_riemann {φ : Freq d → ℝ} {s r r' A : ℝ} (hd : 0 < d) (hs0 : 0 ≤ s) (hs : s < d)
    (hr : 0 < r) (hrr : r < r') (hA : 0 ≤ A) (hφc : ContinuousOn φ (closedBall 0 r' \ {0}))
    (hφb : ∀ u ∈ closedBall (0 : Freq d) r' \ {0}, |φ u| ≤ A)
    {ι : Type*} {l : Filter ι} {δ t : ι → ℝ} (hδ : Tendsto δ l (𝓝[>] 0)) (ht : ∀ᶠ N in l, 0 < t N)
    (ht0 : Tendsto t l (𝓝 0)) (S : ι → Finset (Fin d → ℤ))
    (hS : ∀ N m, m ∈ S N ↔ t N ≤ ‖latticePt d (δ N) m‖ ∧ ‖latticePt d (δ N) m‖ ≤ r) :
    Tendsto (fun N => δ N ^ d * ∑ m ∈ S N, ‖latticePt d (δ N) m‖ ^ (-s) * φ (latticePt d (δ N) m)) l
      (𝓝 (∫ u in closedBall (0 : Freq d) r, ‖u‖ ^ (-s) * φ u)) := by
  classical
  have hds : 0 < (d : ℝ) - s := by linarith
  obtain ⟨C₃, hC₃0, hC₃⟩ := lattice_rpow_sum_le (d := d) hs0 hs
  set I₁ := ∫ u in closedBall (0 : Freq d) 1, ‖u‖ ^ (-s)
  have hI₁ : 0 ≤ I₁ := setIntegral_nonneg measurableSet_closedBall fun u _ => Real.rpow_nonneg (norm_nonneg _) _
  set F : Freq d → ℝ := fun u => ‖u‖ ^ (-s) * φ u with hFdef
  have hFb : ∀ u : Freq d, u ≠ 0 → ‖u‖ < r' → |F u| ≤ A * ‖u‖ ^ (-s) := by
    intro u hu0 hur
    simp only [F, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg u) _)]
    rw [mul_comm A]
    exact mul_le_mul_of_nonneg_left (hφb u ⟨mem_closedBall_zero_iff.2 hur.le, hu0⟩)
      (Real.rpow_nonneg (norm_nonneg _) _)
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- choice of `η`
  obtain ⟨η, hη0, hηr, hηε⟩ : ∃ η, 0 < η ∧ 4 * η ≤ r ∧
      A * (C₃ + I₁) * (2 * η) ^ ((d : ℝ) - s) ≤ ε / 8 := by
    have hc : ContinuousAt (fun x : ℝ => A * (C₃ + I₁) * (2 * x) ^ ((d : ℝ) - s)) 0 :=
      continuousAt_const.mul ((Real.continuousAt_rpow_const _ _ (Or.inr hds.le)).comp
        (continuousAt_const.mul continuousAt_id))
    have h0 : A * (C₃ + I₁) * (2 * 0) ^ ((d : ℝ) - s) = 0 := by
      simp [Real.zero_rpow hds.ne']
    have hc' := hc.tendsto
    rw [h0] at hc'
    have hev := hc'.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 8 by positivity))
    obtain ⟨η₁, hη₁, hball⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨min (η₁ / 2) (r / 4), by positivity, by
      have := min_le_right (η₁ / 2) (r / 4); linarith, (hball ?_).le⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  -- choice of `κ`
  obtain ⟨κ, hκ0, hκr, hκr2, hκε⟩ : ∃ κ, 0 < κ ∧ 2 * κ < r' - r ∧ κ ≤ r / 2 ∧
      A * η ^ (-s) * (((r + 2 * κ) ^ d - (r - κ) ^ d) * unitBallVol d) ≤ ε / 8 := by
    have hc : ContinuousAt (fun x : ℝ => A * η ^ (-s) * (((r + 2 * x) ^ d - (r - x) ^ d) * unitBallVol d)) 0 :=
      by fun_prop
    have h0 : A * η ^ (-s) * (((r + 2 * 0) ^ d - (r - 0) ^ d) * unitBallVol d) = 0 := by simp
    have hc' := hc.tendsto
    rw [h0] at hc'
    have hev := hc'.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 8 by positivity))
    obtain ⟨κ₁, hκ₁, hball⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨min (κ₁ / 2) (min ((r' - r) / 4) (r / 2)), by
      have : 0 < r' - r := by linarith
      positivity, ?_, ?_, (hball ?_).le⟩
    · have h1 := min_le_right (κ₁ / 2) (min ((r' - r) / 4) (r / 2))
      have h2 := min_le_left ((r' - r) / 4) (r / 2)
      have : 0 < r' - r := by linarith
      linarith
    · exact (min_le_right _ _).trans (min_le_right _ _)
    · have hpos : 0 < min (κ₁ / 2) (min ((r' - r) / 4) (r / 2)) := by
        have : 0 < r' - r := by linarith
        positivity
      rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  -- the smoothed function
  set G : Freq d → ℝ := fun u => cutIn η u * cutOut r κ u * F u with hGdef
  have hGzero : ∀ u, G u ≠ 0 → η < ‖u‖ ∧ ‖u‖ < r + κ := by
    intro u hu
    refine ⟨lt_of_not_ge fun h => hu ?_, lt_of_not_ge fun h => hu ?_⟩
    · simp [G, cutIn_eq_zero hη0 h]
    · simp [G, cutOut_eq_zero hκ0 h]
  have hGsupp : SuppIn G (r + κ) := fun u hu => (hGzero u hu).2.le
  have hGcont : Continuous G := by
    set V : Set (Freq d) := {u | η / 2 < ‖u‖ ∧ ‖u‖ < r'}
    have hVo : IsOpen V := (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
    have hVsub : V ⊆ closedBall 0 r' \ {0} := fun u hu =>
      ⟨mem_closedBall_zero_iff.2 hu.2.le, fun h => by
        rw [Set.mem_singleton_iff] at h; have := hu.1; rw [h, norm_zero] at this; linarith⟩
    refine ContinuousOn.continuous_of_tsupport_subset (s := V) ?_ hVo ?_
    · refine (((continuous_cutIn η).continuousOn).mul (continuous_cutOut r κ).continuousOn).mul ?_
      refine ContinuousOn.mul ?_ (hφc.mono hVsub)
      refine ContinuousOn.rpow_const continuous_norm.continuousOn fun u hu => Or.inl ?_
      exact (lt_trans (by positivity) hu.1).ne'
    · have hcl : IsClosed {u : Freq d | η ≤ ‖u‖ ∧ ‖u‖ ≤ r + κ} :=
        (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
      refine (closure_minimal (fun u hu => ?_) hcl).trans fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
      exact ⟨(hGzero u hu).1.le, (hGzero u hu).2.le⟩
  have hlim := tendsto_riemann hd (by linarith) hGsupp hGcont hδ
  -- integral comparison
  set U : Set (Freq d) := closedBall 0 (r + 2 * κ) \ ball 0 (r - κ)
  have hUm : MeasurableSet U := measurableSet_closedBall.diff measurableSet_ball
  have hUfin : volume U ≠ ⊤ := ((measure_mono Set.sdiff_subset).trans_lt measure_closedBall_lt_top).ne
  have hint : |(∫ u in closedBall (0 : Freq d) r, F u) - ∫ u, G u| ≤ ε / 4 := by
    set f₁ := (closedBall (0 : Freq d) r).indicator F
    set g₁ : Freq d → ℝ := fun u => A * (closedBall (0 : Freq d) (2 * η)).indicator (fun u => ‖u‖ ^ (-s)) u +
      A * η ^ (-s) * U.indicator (fun _ => (1 : ℝ)) u
    have hg₁i : Integrable g₁ := by
      refine Integrable.add ?_ ?_
      · exact ((integrable_indicator_iff measurableSet_closedBall).2
          (integrableOn_rpow_neg_norm hd hs _)).const_mul _
      · exact ((integrable_indicator_iff hUm).2 (integrableOn_const hUfin)).const_mul _
    have hnull := ae_ne_zero_freq' hd
    have hf₁meas : AEStronglyMeasurable f₁ volume := by
      refine (aestronglyMeasurable_indicator_iff measurableSet_closedBall).2 ?_
      have h1 : ContinuousOn F (closedBall (0 : Freq d) r \ {0}) := by
        refine ContinuousOn.mul ?_ (hφc.mono (Set.sdiff_subset_sdiff_left (closedBall_subset_closedBall hrr.le)))
        exact ContinuousOn.rpow_const continuous_norm.continuousOn fun u hu =>
          Or.inl (norm_ne_zero_iff.2 hu.2)
      have h2 := h1.aestronglyMeasurable (μ := volume) (measurableSet_closedBall.diff (measurableSet_singleton 0))
      have h3 : (closedBall (0 : Freq d) r \ {0} : Set (Freq d)) =ᵐ[(volume : Measure (Freq d))] closedBall (0 : Freq d) r :=
        diff_null_ae_eq_self (by haveI := nontrivial_freq' hd; exact measure_singleton (0 : Freq d))
      rwa [Measure.restrict_congr_set h3] at h2
    have hf₁i : Integrable f₁ := by
      refine (((integrable_indicator_iff measurableSet_closedBall).2
          (integrableOn_rpow_neg_norm hd hs r)).const_mul A).mono' hf₁meas ?_
      filter_upwards [hnull] with u hu0
      by_cases hu : u ∈ closedBall (0 : Freq d) r
      · simp only [f₁, Set.indicator_of_mem hu, Real.norm_eq_abs]
        exact hFb u hu0 (lt_of_le_of_lt (mem_closedBall_zero_iff.1 hu) hrr)
      · simp only [f₁, Set.indicator_of_notMem hu, norm_zero]
        positivity
    have hGi : Integrable G := hGcont.integrable_of_hasCompactSupport (hasCompactSupport_of_suppIn hGsupp)
    have hpt : ∀ᵐ u ∂(volume : Measure (Freq d)), ‖f₁ u - G u‖ ≤ g₁ u := by
      filter_upwards [hnull] with u hu0
      have hg0 : 0 ≤ g₁ u := by
        simp only [g₁]
        refine add_nonneg (mul_nonneg hA (Set.indicator_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) _))
          (mul_nonneg (mul_nonneg hA (Real.rpow_nonneg hη0.le _)) (Set.indicator_nonneg (fun _ _ => zero_le_one) _))
      rw [Real.norm_eq_abs]
      by_cases hur : ‖u‖ ≤ r
      · have hu : u ∈ closedBall (0 : Freq d) r := mem_closedBall_zero_iff.2 hur
        simp only [f₁, Set.indicator_of_mem hu, G, cutOut_eq_one hκ0 hur, mul_one]
        by_cases h2 : 2 * η ≤ ‖u‖
        · rw [cutIn_eq_one hη0 h2, one_mul, sub_self, abs_zero]; exact hg0
        · push Not at h2
          have hu2 : u ∈ closedBall (0 : Freq d) (2 * η) := mem_closedBall_zero_iff.2 h2.le
          have hci := cutIn_mem η u
          have : |F u - cutIn η u * F u| ≤ |F u| := by
            rw [show F u - cutIn η u * F u = (1 - cutIn η u) * F u by ring, abs_mul,
              abs_of_nonneg (by linarith)]
            exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
          refine this.trans ((hFb u hu0 (by linarith)).trans ?_)
          simp only [g₁, Set.indicator_of_mem hu2]
          have : 0 ≤ A * η ^ (-s) * U.indicator (fun _ => (1 : ℝ)) u :=
            mul_nonneg (mul_nonneg hA (Real.rpow_nonneg hη0.le _)) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
          linarith
      · push Not at hur
        have hu : u ∉ closedBall (0 : Freq d) r := by rw [mem_closedBall_zero_iff]; linarith
        simp only [f₁, Set.indicator_of_notMem hu, zero_sub, abs_neg]
        by_cases h3 : r + κ ≤ ‖u‖
        · simp only [G, cutOut_eq_zero hκ0 h3, mul_zero, zero_mul, abs_zero]; exact hg0
        · push Not at h3
          have huU : u ∈ U := ⟨mem_closedBall_zero_iff.2 (by linarith), fun h => by
            rw [mem_ball_zero_iff] at h; linarith⟩
          have hci := cutIn_mem η u
          have hco := cutOut_mem r κ u
          have h4 : |G u| ≤ |F u| := by
            simp only [G, abs_mul, abs_of_nonneg hci.1, abs_of_nonneg hco.1]
            calc cutIn η u * cutOut r κ u * |F u| ≤ 1 * |F u| :=
                  mul_le_mul_of_nonneg_right (by nlinarith [hci.1, hci.2, hco.1, hco.2]) (abs_nonneg _)
              _ = |F u| := one_mul _
          have h5 : ‖u‖ ^ (-s) ≤ η ^ (-s) :=
            Real.rpow_le_rpow_of_nonpos hη0 (by linarith) (by linarith)
          refine h4.trans ((hFb u hu0 (by linarith)).trans ?_)
          simp only [g₁, Set.indicator_of_mem huU]
          have : 0 ≤ A * (closedBall (0 : Freq d) (2 * η)).indicator (fun u => ‖u‖ ^ (-s)) u :=
            mul_nonneg hA (Set.indicator_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) _)
          nlinarith [mul_le_mul_of_nonneg_left h5 hA]
    have hI : ∫ u in closedBall (0 : Freq d) r, F u = ∫ u, f₁ u :=
      (integral_indicator measurableSet_closedBall).symm
    have hg₁int : ∫ u, g₁ u = A * ((2 * η) ^ ((d : ℝ) - s) * I₁) +
        A * η ^ (-s) * (((r + 2 * κ) ^ d - (r - κ) ^ d) * unitBallVol d) := by
      simp only [g₁]
      rw [integral_add, integral_const_mul, integral_const_mul, integral_indicator measurableSet_closedBall,
        integral_indicator hUm, setIntegral_const, smul_eq_mul, mul_one,
        setIntegral_rpow_neg_norm_closedBall (by positivity), volume_shell hd (by linarith) (by linarith)]
      · exact ((integrable_indicator_iff measurableSet_closedBall).2
          (integrableOn_rpow_neg_norm hd hs _)).const_mul _
      · exact ((integrable_indicator_iff hUm).2 (integrableOn_const hUfin)).const_mul _
    have hI' : (∫ u in closedBall (0 : Freq d) r, F u) - ∫ u, G u = ∫ u, (f₁ u - G u) := by
      rw [integral_sub hf₁i hGi, ← hI]
    rw [hI']
    refine (abs_integral_le_integral_abs).trans ?_
    refine (integral_mono_ae (hf₁i.sub hGi).abs hg₁i (by filter_upwards [hpt] with u hu; simpa [Real.norm_eq_abs] using hu)).trans ?_
    rw [hg₁int]
    have : A * ((2 * η) ^ ((d : ℝ) - s) * I₁) ≤ A * (C₃ + I₁) * (2 * η) ^ ((d : ℝ) - s) := by
      have h0 : 0 ≤ (2 * η) ^ ((d : ℝ) - s) := Real.rpow_nonneg (by positivity) _
      nlinarith [mul_nonneg (mul_nonneg hA hC₃0) h0]
    linarith
  -- sum comparison
  have hsum : ∀ᶠ N in l, |δ N ^ d * ∑ m ∈ S N, F (latticePt d (δ N) m) -
      δ N ^ d * ∑ m ∈ box d ⌈(r + κ) / δ N⌉₊, G (latticePt d (δ N) m)| ≤ ε / 4 := by
    have hsd0 : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
    have h1 : ∀ᶠ N in l, 0 < δ N := hδ self_mem_nhdsWithin
    have h2 : ∀ᶠ N in l, δ N < 2 * κ / √d :=
      hδ (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (div_pos (mul_pos two_pos hκ0) hsd0)))
    have h3 : ∀ᶠ N in l, t N < η := ht0 (Iio_mem_nhds hη0)
    filter_upwards [h1, h2, h3, ht] with N hN0 hN1 hN2 hN3
    have hκN : δ N * √d / 2 ≤ κ := by
      rw [lt_div_iff₀ hsd0] at hN1; linarith
    set P := latticePt d (δ N)
    set Sh := (box d ⌈(r + κ) / δ N⌉₊).filter fun m => r < ‖P m‖ ∧ ‖P m‖ ≤ r + κ
    have hdisj : Disjoint (S N) Sh := by
      rw [Finset.disjoint_left]
      intro m hm hm'
      have := ((hS N m).1 hm).2
      have := (Finset.mem_filter.1 hm').2.1
      linarith
    have hboxeq : ∑ m ∈ box d ⌈(r + κ) / δ N⌉₊, G (P m) = ∑ m ∈ S N ∪ Sh, G (P m) := by
      refine (sum_eq_sum_box hN0 hGsupp _ fun m hm => ?_).symm
      obtain ⟨h1, h2⟩ := hGzero _ hm
      by_cases hmr : ‖P m‖ ≤ r
      · exact Finset.mem_union_left _ ((hS N m).2 ⟨by linarith, hmr⟩)
      · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨mem_box_of_norm_le hN0 h2.le, ?_, h2.le⟩)
        linarith
    rw [hboxeq, Finset.sum_union hdisj]
    have hA1 : |δ N ^ d * ∑ m ∈ S N, (F (P m) - G (P m))| ≤ ε / 8 := by
      have hb : ∀ m ∈ S N, |F (P m) - G (P m)| ≤
          A * (if ‖P m‖ ≤ 2 * η then ‖P m‖ ^ (-s) else 0) := by
        intro m hm
        obtain ⟨hm1, hm2⟩ := (hS N m).1 hm
        change t N ≤ ‖P m‖ at hm1
        change ‖P m‖ ≤ r at hm2
        have hm0 : P m ≠ 0 := fun h => by rw [h, norm_zero] at hm1; linarith
        simp only [G, cutOut_eq_one hκ0 hm2, mul_one]
        split_ifs with h2
        · have hci := cutIn_mem η (P m)
          rw [show F (P m) - cutIn η (P m) * F (P m) = (1 - cutIn η (P m)) * F (P m) by ring, abs_mul,
            abs_of_nonneg (by linarith)]
          refine (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans ?_
          exact hFb _ hm0 (by linarith)
        · push Not at h2
          rw [cutIn_eq_one hη0 h2.le, one_mul, sub_self, abs_zero, mul_zero]
      rw [abs_mul, abs_of_pos (pow_pos hN0 d)]
      calc δ N ^ d * |∑ m ∈ S N, (F (P m) - G (P m))|
          ≤ δ N ^ d * ∑ m ∈ S N, A * (if ‖P m‖ ≤ 2 * η then ‖P m‖ ^ (-s) else 0) :=
            mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hb))
              (pow_pos hN0 d).le
        _ = A * (δ N ^ d * ∑ m ∈ (S N).filter (fun m => ‖P m‖ ≤ 2 * η), ‖P m‖ ^ (-s)) := by
            rw [← Finset.mul_sum, Finset.sum_filter]; ring
        _ ≤ A * (C₃ * (2 * η) ^ ((d : ℝ) - s)) := by
            refine mul_le_mul_of_nonneg_left (hC₃ (δ N) hN0 (2 * η) (by positivity) _ fun m hm => ?_) hA
            obtain ⟨hm, hm2⟩ := Finset.mem_filter.1 hm
            obtain ⟨hm1, -⟩ := (hS N m).1 hm
            change t N ≤ ‖P m‖ at hm1
            refine ⟨fun h => ?_, hm2⟩
            rw [h] at hm1; simp only [P, latticePt] at hm1
            have : (WithLp.toLp 2 (fun i : Fin d => δ N * ((0 : Fin d → ℤ) i : ℝ)) : Freq d) = 0 := by
              ext i; simp
            rw [this, norm_zero] at hm1; linarith
        _ ≤ ε / 8 := by
            have h0 : 0 ≤ (2 * η) ^ ((d : ℝ) - s) := Real.rpow_nonneg (by positivity) _
            nlinarith [mul_nonneg (mul_nonneg hA hI₁) h0]
    have hA2 : |δ N ^ d * ∑ m ∈ Sh, G (P m)| ≤ ε / 8 := by
      have hb : ∀ m ∈ Sh, |G (P m)| ≤ A * η ^ (-s) := by
        intro m hm
        obtain ⟨-, hm1, hm2⟩ := Finset.mem_filter.1 hm
        have hm0 : P m ≠ 0 := fun h => by rw [h, norm_zero] at hm1; linarith
        have hci := cutIn_mem η (P m)
        have hco := cutOut_mem r κ (P m)
        have h4 : |G (P m)| ≤ |F (P m)| := by
          simp only [G, abs_mul, abs_of_nonneg hci.1, abs_of_nonneg hco.1]
          calc cutIn η (P m) * cutOut r κ (P m) * |F (P m)| ≤ 1 * |F (P m)| :=
                mul_le_mul_of_nonneg_right (by nlinarith [hci.1, hci.2, hco.1, hco.2]) (abs_nonneg _)
            _ = |F (P m)| := one_mul _
        have h5 : ‖P m‖ ^ (-s) ≤ η ^ (-s) :=
          Real.rpow_le_rpow_of_nonpos hη0 (by linarith) (by linarith)
        refine h4.trans ((hFb _ hm0 (by linarith)).trans ?_)
        exact mul_le_mul_of_nonneg_left h5 hA
      have hcnt := shell_count_le hd hN0 hκN (by linarith) (by linarith : r ≤ r + κ) Sh fun m hm =>
        ⟨(Finset.mem_filter.1 hm).2.1.le, (Finset.mem_filter.1 hm).2.2⟩
      rw [abs_mul, abs_of_pos (pow_pos hN0 d)]
      calc δ N ^ d * |∑ m ∈ Sh, G (P m)| ≤ δ N ^ d * ∑ m ∈ Sh, A * η ^ (-s) :=
            mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hb))
              (pow_pos hN0 d).le
        _ = A * η ^ (-s) * (δ N ^ d * (Sh.card : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ A * η ^ (-s) * (((r + κ + κ) ^ d - (r - κ) ^ d) * unitBallVol d) :=
            mul_le_mul_of_nonneg_left hcnt (mul_nonneg hA (Real.rpow_nonneg hη0.le _))
        _ ≤ ε / 8 := by rw [show r + κ + κ = r + 2 * κ by ring]; exact hκε
    have e : δ N ^ d * ∑ m ∈ S N, F (P m) - δ N ^ d * (∑ m ∈ S N, G (P m) + ∑ m ∈ Sh, G (P m)) =
        δ N ^ d * ∑ m ∈ S N, (F (P m) - G (P m)) - δ N ^ d * ∑ m ∈ Sh, G (P m) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    linarith
  filter_upwards [hsum, Metric.tendsto_nhds.1 hlim (ε / 4) (by positivity)] with N h1 h2
  rw [Real.dist_eq] at h2 ⊢
  have : |δ N ^ d * ∑ m ∈ S N, ‖latticePt d (δ N) m‖ ^ (-s) * φ (latticePt d (δ N) m) -
      ∫ u in closedBall (0 : Freq d) r, ‖u‖ ^ (-s) * φ u| ≤ ε / 4 + ε / 4 + ε / 4 := by
    have e := abs_sub_le (δ N ^ d * ∑ m ∈ S N, F (latticePt d (δ N) m))
      (δ N ^ d * ∑ m ∈ box d ⌈(r + κ) / δ N⌉₊, G (latticePt d (δ N) m)) (∫ u in closedBall (0 : Freq d) r, F u)
    have e2 := abs_sub_le (δ N ^ d * ∑ m ∈ box d ⌈(r + κ) / δ N⌉₊, G (latticePt d (δ N) m)) (∫ u, G u)
      (∫ u in closedBall (0 : Freq d) r, F u)
    rw [abs_sub_comm (∫ u, G u)] at e2
    simp only [F] at e e2 h1 hint
    linarith
  linarith

/-! ### A logarithmic lower bound for lattice sums of `|k|^{-d}` over a cone -/

lemma latticePt_mul_smul (c b : ℝ) (m : Fin d → ℤ) : latticePt d (c * b) m = c • latticePt d b m := by
  ext i; simp [latticePt_apply]; ring

/-- `‖x/|x| - y/|y|‖ ≤ 2‖x - y‖/‖y‖`. -/
lemma norm_normalize_sub_le {x y : Freq d} (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ 2 * ‖x - y‖ / ‖y‖ := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
  have e : ‖x‖⁻¹ • x - ‖y‖⁻¹ • y = ‖y‖⁻¹ • (x - y) + (‖x‖⁻¹ - ‖y‖⁻¹) • x := by
    rw [smul_sub, sub_smul]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hy0.le), Real.norm_eq_abs, inv_sub_inv hx0.ne' hy0.ne',
    abs_div, abs_of_pos (mul_pos hx0 hy0)]
  have h1 : |‖y‖ - ‖x‖| ≤ ‖x - y‖ := by rw [norm_sub_rev x y]; exact abs_norm_sub_norm_le y x
  have : |‖y‖ - ‖x‖| / (‖x‖ * ‖y‖) * ‖x‖ = |‖y‖ - ‖x‖| / ‖y‖ := by field_simp
  rw [this]
  calc ‖y‖⁻¹ * ‖x - y‖ + |‖y‖ - ‖x‖| / ‖y‖ ≤ ‖x - y‖ / ‖y‖ + ‖x - y‖ / ‖y‖ := by
        rw [inv_mul_eq_div]; gcongr
    _ = 2 * ‖x - y‖ / ‖y‖ := by ring

lemma normalize_smul_pos {t : ℝ} (ht : 0 < t) (u : Freq d) : ‖t • u‖⁻¹ • (t • u) = ‖u‖⁻¹ • u := by
  rw [norm_smul, Real.norm_of_nonneg ht.le, smul_smul, mul_inv, mul_comm t⁻¹ ‖u‖⁻¹, mul_assoc,
    inv_mul_cancel₀ ht.ne', mul_one]

lemma rpow_neg_natCast_eq (x : ℝ) (hx : 0 ≤ x) : x ^ (-(d : ℝ)) = (x ^ d)⁻¹ := by
  rw [Real.rpow_neg hx, Real.rpow_natCast]

/-- **Logarithmic lower bound over a cone**: `∑ |k|^{-d}` over the lattice points `k ∈ aℤ^d` with
`R₁ ≤ |k| ≤ X` and direction within `ρ₀` of `y₀` is at least `c log X` for large `X` (dyadic shells and Riemann
sums of a bump, `riemann_real`). -/
theorem lattice_cone_log_lower {a : ℝ} (ha : 0 < a) (hd : 0 < d) {y₀ : Freq d} (hy₀ : ‖y₀‖ = 1)
    {ρ₀ R₁ : ℝ} (hρ₀ : 0 < ρ₀) (hR₁ : 0 < R₁) :
    ∃ c > 0, ∃ X₀, ∀ X ≥ X₀, ∀ T : Finset (Fin d → ℤ),
      (∀ m, R₁ ≤ ‖latticePt d a m‖ → ‖latticePt d a m‖ ≤ X →
        ‖‖latticePt d a m‖⁻¹ • latticePt d a m - y₀‖ ≤ ρ₀ → m ∈ T) →
      c * Real.log X ≤ ∑ m ∈ T.filter (fun m => R₁ ≤ ‖latticePt d a m‖ ∧ ‖latticePt d a m‖ ≤ X ∧
        ‖‖latticePt d a m‖⁻¹ • latticePt d a m - y₀‖ ≤ ρ₀), ‖latticePt d a m‖ ^ (-(d : ℝ)) := by
  classical
  set ρ₁ := min (R₁ / 2) (ρ₀ * R₁)
  have hρ₁ : 0 < ρ₁ := lt_min (by linarith) (mul_pos hρ₀ hR₁)
  have hρ₁a : ρ₁ ≤ R₁ / 2 := min_le_left _ _
  have hρ₁b : ρ₁ ≤ ρ₀ * R₁ := min_le_right _ _
  set u₀ : Freq d := (2 * R₁) • y₀
  have hu₀ : ‖u₀‖ = 2 * R₁ := by
    simp only [u₀, norm_smul, hy₀, mul_one, Real.norm_of_nonneg (by linarith : (0:ℝ) ≤ 2 * R₁)]
  have hy0ne : y₀ ≠ 0 := fun h => by rw [h, norm_zero] at hy₀; exact zero_ne_one hy₀
  have hu₀ne : u₀ ≠ 0 := fun h => by rw [h, norm_zero] at hu₀; linarith
  set Fb : Freq d → ℝ := fun u => max 0 (1 - ‖u - u₀‖ / ρ₁)
  have hFb0 : ∀ u, 0 ≤ Fb u := fun u => le_max_left _ _
  have hFb1 : ∀ u, Fb u ≤ 1 := fun u => max_le zero_le_one (by
    have : 0 ≤ ‖u - u₀‖ / ρ₁ := by positivity
    linarith)
  have hFbne : ∀ u, Fb u ≠ 0 → ‖u - u₀‖ < ρ₁ := by
    intro u hu
    by_contra h; push Not at h
    apply hu
    have : 1 ≤ ‖u - u₀‖ / ρ₁ := by rw [le_div_iff₀ hρ₁]; linarith
    simp only [Fb]; rw [max_eq_left (by linarith)]
  have hFbsupp : SuppIn Fb (3 * R₁) := by
    intro u hu
    have h1 := hFbne u hu
    have h2 := norm_le_norm_add_norm_sub' u u₀
    rw [hu₀] at h2; linarith
  have hFbLip : ∀ x y, |Fb x - Fb y| ≤ ρ₁⁻¹ * ‖x - y‖ := by
    intro x y
    have h1 := abs_max_sub_max_le_abs (1 - ‖x - u₀‖ / ρ₁) (1 - ‖y - u₀‖ / ρ₁) 0
    simp only [Fb, max_comm (0:ℝ)]
    refine h1.trans ?_
    rw [show 1 - ‖x - u₀‖ / ρ₁ - (1 - ‖y - u₀‖ / ρ₁) = (‖y - u₀‖ - ‖x - u₀‖) / ρ₁ by ring, abs_div,
      abs_of_pos hρ₁, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hρ₁.le)
    have := abs_norm_sub_norm_le (y - u₀) (x - u₀)
    rw [sub_sub_sub_cancel_right] at this
    rwa [norm_sub_rev y x] at this
  have hFbcont : Continuous Fb := by simp only [Fb]; fun_prop
  have hI : 0 < ∫ u, Fb u :=
    Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := u₀) hFbcont
      (hasCompactSupport_of_suppIn hFbsupp) hFb0 (by simp [Fb])
  set Kc := √d / 2 * (2 * (3 * R₁ + 2 * √d + 1) + 3) ^ d * ρ₁⁻¹
  have hKc : 0 ≤ Kc := by positivity
  -- the starting scale `n₀`
  obtain ⟨n₀, hn₀⟩ := exists_pow_lt_of_lt_one
    (show (0 : ℝ) < min (1 / a) ((∫ u, Fb u) / (2 * (Kc + 1) * a)) from lt_min (by positivity) (by positivity))
    (show (1 / 2 : ℝ) < 1 by norm_num)
  set c₂ := ((3 * R₁) ^ d)⁻¹ * (a ^ d)⁻¹ * ((∫ u, Fb u) / 2)
  have hc₂ : 0 < c₂ := by positivity
  -- each dyadic shell contributes at least `c₂`
  set δn : ℕ → ℝ := fun n => a / 2 ^ n
  have hδn : ∀ n, 0 < δn n := fun n => by positivity
  set Sh : ℕ → Finset (Fin d → ℤ) := fun n =>
    (box d ⌈3 * R₁ / δn n⌉₊).filter fun m => Fb (latticePt d (δn n) m) ≠ 0
  have hscale : ∀ n m, latticePt d a m = (2 : ℝ) ^ n • latticePt d (δn n) m := by
    intro n m
    rw [← latticePt_mul_smul]; congr 1; simp only [δn]; field_simp
  have hShnorm : ∀ n, ∀ m ∈ Sh n, (2 : ℝ) ^ n * (3 / 2 * R₁) ≤ ‖latticePt d a m‖ ∧
      ‖latticePt d a m‖ ≤ (2 : ℝ) ^ n * (5 / 2 * R₁) ∧
      ‖‖latticePt d a m‖⁻¹ • latticePt d a m - y₀‖ ≤ ρ₀ := by
    intro n m hm
    have h1 := hFbne _ (Finset.mem_filter.1 hm).2
    set u := latticePt d (δn n) m
    have h2 := norm_le_norm_add_norm_sub' u u₀
    have h3 := norm_sub_norm_le u₀ u
    rw [norm_sub_rev u₀ u] at h3
    rw [hu₀] at h2 h3
    have hpow : (0 : ℝ) < 2 ^ n := by positivity
    rw [hscale n m, norm_smul, Real.norm_of_nonneg hpow.le]
    refine ⟨mul_le_mul_of_nonneg_left (by linarith) hpow.le, mul_le_mul_of_nonneg_left (by linarith) hpow.le, ?_⟩
    have hu0 : u ≠ 0 := by
      intro h; have : ‖u‖ = 0 := by rw [h, norm_zero]
      linarith
    rw [← norm_smul_of_nonneg hpow.le, normalize_smul_pos hpow]
    have hy : y₀ = ‖u₀‖⁻¹ • u₀ := by
      simp only [u₀, normalize_smul_pos (by linarith : (0:ℝ) < 2 * R₁), hy₀, inv_one, one_smul]
    rw [hy]
    refine (norm_normalize_sub_le hu0 hu₀ne).trans ?_
    rw [hu₀, div_le_iff₀ (by linarith)]
    nlinarith
  have hShlow : ∀ n, n₀ ≤ n → c₂ ≤ ∑ m ∈ Sh n, ‖latticePt d a m‖ ^ (-(d : ℝ)) := by
    intro n hn
    have hpow : (0 : ℝ) < 2 ^ n := by positivity
    have hδle : δn n ≤ a * (1 / 2) ^ n₀ := by
      simp only [δn, div_eq_mul_inv, one_mul, inv_pow]
      refine mul_le_mul_of_nonneg_left ?_ ha.le
      exact inv_anti₀ (pow_pos (by norm_num : (0:ℝ) < 2) n₀) (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn)
    have hmin1 := (lt_of_lt_of_le hn₀ (min_le_left _ _))
    have hmin2 := (lt_of_lt_of_le hn₀ (min_le_right _ _))
    have hδ1 : δn n ≤ 1 := by
      refine hδle.trans ?_
      have := (lt_div_iff₀ ha).1 hmin1
      linarith [mul_comm a ((1 / 2 : ℝ) ^ n₀)]
    have hR := riemann_real (by linarith) hFbsupp (inv_nonneg.2 hρ₁.le) hFbLip (hδn n) hδ1
    have hδK : δn n * Kc ≤ (∫ u, Fb u) / 2 := by
      have : a * (1 / 2) ^ n₀ < (∫ u, Fb u) / (2 * (Kc + 1)) := by
        rw [lt_div_iff₀ (by positivity)] at hmin2 ⊢; nlinarith
      have h2 : δn n * Kc ≤ δn n * (Kc + 1) := by nlinarith [hδn n]
      have h3 : δn n * (Kc + 1) ≤ (∫ u, Fb u) / (2 * (Kc + 1)) * (Kc + 1) :=
        mul_le_mul_of_nonneg_right (hδle.trans this.le) (by linarith)
      have h4 : (∫ u, Fb u) / (2 * (Kc + 1)) * (Kc + 1) = (∫ u, Fb u) / 2 := by field_simp
      linarith
    have hRl : (∫ u, Fb u) / 2 ≤ δn n ^ d * ∑ m ∈ box d ⌈3 * R₁ / δn n⌉₊, Fb (latticePt d (δn n) m) := by
      have := (abs_le.1 hR).1
      have e : δn n * (√d / 2 * (2 * (3 * R₁ + 2 * √d + 1) + 3) ^ d * ρ₁⁻¹) = δn n * Kc := rfl
      linarith
    have hsum_eq : ∑ m ∈ box d ⌈3 * R₁ / δn n⌉₊, Fb (latticePt d (δn n) m) =
        ∑ m ∈ Sh n, Fb (latticePt d (δn n) m) := (Finset.sum_filter_ne_zero _).symm
    rw [hsum_eq] at hRl
    have hpt : ∀ m ∈ Sh n, (((2 : ℝ) ^ n) ^ d)⁻¹ * ((3 * R₁) ^ d)⁻¹ * Fb (latticePt d (δn n) m) ≤
        ‖latticePt d a m‖ ^ (-(d : ℝ)) := by
      intro m hm
      have h1 := hFbne _ (Finset.mem_filter.1 hm).2
      set u := latticePt d (δn n) m
      have h2 := norm_le_norm_add_norm_sub' u u₀
      have h3 := norm_sub_norm_le u₀ u
      rw [norm_sub_rev u₀ u] at h3
      rw [hu₀] at h2 h3
      have hu : 0 < ‖u‖ := by linarith
      have e : ‖latticePt d a m‖ ^ (-(d : ℝ)) = (((2 : ℝ) ^ n) ^ d)⁻¹ * (‖u‖ ^ d)⁻¹ := by
        rw [rpow_neg_natCast_eq _ (norm_nonneg _), hscale n m, norm_smul, Real.norm_of_nonneg hpow.le, mul_pow,
          mul_inv]
      rw [e]
      have hud : ‖u‖ ^ d ≤ (3 * R₁) ^ d := pow_le_pow_left₀ hu.le (by linarith) d
      have : ((3 * R₁) ^ d)⁻¹ * Fb u ≤ (‖u‖ ^ d)⁻¹ := by
        calc ((3 * R₁) ^ d)⁻¹ * Fb u ≤ ((3 * R₁) ^ d)⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left (hFb1 u) (by positivity)
          _ ≤ (‖u‖ ^ d)⁻¹ := by rw [mul_one]; exact inv_anti₀ (by positivity) hud
      calc (((2 : ℝ) ^ n) ^ d)⁻¹ * ((3 * R₁) ^ d)⁻¹ * Fb u
          = (((2 : ℝ) ^ n) ^ d)⁻¹ * (((3 * R₁) ^ d)⁻¹ * Fb u) := by ring
        _ ≤ (((2 : ℝ) ^ n) ^ d)⁻¹ * (‖u‖ ^ d)⁻¹ := mul_le_mul_of_nonneg_left this (by positivity)
    have hfac : (((2 : ℝ) ^ n) ^ d)⁻¹ = δn n ^ d * (a ^ d)⁻¹ := by
      simp only [δn, div_pow]; field_simp
    calc c₂ = ((3 * R₁) ^ d)⁻¹ * (a ^ d)⁻¹ * ((∫ u, Fb u) / 2) := rfl
      _ ≤ ((3 * R₁) ^ d)⁻¹ * (a ^ d)⁻¹ * (δn n ^ d * ∑ m ∈ Sh n, Fb (latticePt d (δn n) m)) :=
          mul_le_mul_of_nonneg_left hRl (by positivity)
      _ = ∑ m ∈ Sh n, (((2 : ℝ) ^ n) ^ d)⁻¹ * ((3 * R₁) ^ d)⁻¹ * Fb (latticePt d (δn n) m) := by
          rw [Finset.mul_sum, Finset.mul_sum, hfac]
          refine Finset.sum_congr rfl fun m _ => by ring
      _ ≤ _ := Finset.sum_le_sum hpt
  -- choice of `X₀` and the count of shells
  set c := c₂ / (4 * Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨c, by positivity, max (6 * R₁) (Real.exp (2 * (|Real.log (6 * R₁)| + n₀ * Real.log 2))),
    fun X hX T hT => ?_⟩
  have hX1 : 6 * R₁ ≤ X := (le_max_left _ _).trans hX
  have hX2 : Real.exp (2 * (|Real.log (6 * R₁)| + n₀ * Real.log 2)) ≤ X := (le_max_right _ _).trans hX
  have hXpos : 0 < X := by linarith
  have hlogX : 2 * (|Real.log (6 * R₁)| + n₀ * Real.log 2) ≤ Real.log X := by
    rw [← Real.log_exp (2 * _)]; exact Real.log_le_log (Real.exp_pos _) hX2
  set y := X / (3 * R₁)
  have hy2 : 2 ≤ y := by rw [le_div_iff₀ (by linarith)]; linarith
  have hfl : 1 ≤ ⌊y⌋₊ := Nat.le_floor (by norm_num; linarith)
  set n₁ := Nat.log 2 ⌊y⌋₊
  have hn₁ : (2 : ℝ) ^ n₁ * (3 * R₁) ≤ X := by
    have h1 : 2 ^ n₁ ≤ ⌊y⌋₊ := Nat.pow_log_le_self 2 (by omega)
    have h2 : ((2 ^ n₁ : ℕ) : ℝ) ≤ y := (Nat.cast_le.2 h1).trans (Nat.floor_le (by linarith))
    push_cast at h2
    rw [le_div_iff₀ (by linarith)] at h2; exact h2
  have hn₁' : Real.log (y / 2) < (n₁ + 1) * Real.log 2 := by
    have h1 : ⌊y⌋₊ < 2 ^ (n₁ + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have h2 : y / 2 < ((2 ^ (n₁ + 1) : ℕ) : ℝ) := by
      have := Nat.lt_floor_add_one y
      have h3 : ((⌊y⌋₊ : ℕ) : ℝ) + 1 ≤ ((2 ^ (n₁ + 1) : ℕ) : ℝ) := by exact_mod_cast h1
      have h4 : (1 : ℝ) ≤ ⌊y⌋₊ := by exact_mod_cast hfl
      linarith
    push_cast at h2
    rw [show ((n₁ : ℝ) + 1) * Real.log 2 = Real.log (2 ^ (n₁ + 1)) by rw [Real.log_pow]; push_cast; ring]
    exact Real.log_lt_log (by linarith) h2
  -- disjoint shells inside the cone set
  set I := Finset.Ico n₀ (n₁ + 1)
  have hsub : ∀ n ∈ I, Sh n ⊆ T.filter (fun m => R₁ ≤ ‖latticePt d a m‖ ∧ ‖latticePt d a m‖ ≤ X ∧
      ‖‖latticePt d a m‖⁻¹ • latticePt d a m - y₀‖ ≤ ρ₀) := by
    intro n hn m hm
    obtain ⟨h1, h2, h3⟩ := hShnorm n m hm
    have hn1 : n ≤ n₁ := Nat.lt_succ_iff.1 (Finset.mem_Ico.1 hn).2
    have hp : (2 : ℝ) ^ n ≤ 2 ^ n₁ := pow_le_pow_right₀ (by norm_num) hn1
    have hp1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have hlo : R₁ ≤ ‖latticePt d a m‖ := by nlinarith
    have hhi : ‖latticePt d a m‖ ≤ X := by nlinarith
    exact Finset.mem_filter.2 ⟨hT m hlo hhi h3, hlo, hhi, h3⟩
  have hdisj : Set.PairwiseDisjoint (↑I) Sh := by
    intro n _ n' _ hnn'
    rw [Function.onFun, Finset.disjoint_left]
    intro m hm hm'
    obtain ⟨h1, h2, -⟩ := hShnorm n m hm
    obtain ⟨h1', h2', -⟩ := hShnorm n' m hm'
    rcases lt_or_gt_of_ne hnn' with h | h
    · have : (2 : ℝ) ^ (n + 1) ≤ 2 ^ n' := pow_le_pow_right₀ (by norm_num) h
      rw [pow_succ] at this
      have : (0 : ℝ) < 2 ^ n := by positivity
      nlinarith
    · have : (2 : ℝ) ^ (n' + 1) ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) h
      rw [pow_succ] at this
      have : (0 : ℝ) < 2 ^ n' := by positivity
      nlinarith
  have hnn : ∀ m, 0 ≤ ‖latticePt d a m‖ ^ (-(d : ℝ)) := fun m => Real.rpow_nonneg (norm_nonneg _) _
  have hmain : (I.card : ℝ) * c₂ ≤ ∑ m ∈ T.filter (fun m => R₁ ≤ ‖latticePt d a m‖ ∧ ‖latticePt d a m‖ ≤ X ∧
      ‖‖latticePt d a m‖⁻¹ • latticePt d a m - y₀‖ ≤ ρ₀), ‖latticePt d a m‖ ^ (-(d : ℝ)) := by
    calc (I.card : ℝ) * c₂ = ∑ n ∈ I, c₂ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ I, ∑ m ∈ Sh n, ‖latticePt d a m‖ ^ (-(d : ℝ)) :=
          Finset.sum_le_sum fun n hn => hShlow n (Finset.mem_Ico.1 hn).1
      _ = ∑ m ∈ I.biUnion Sh, ‖latticePt d a m‖ ^ (-(d : ℝ)) := (Finset.sum_biUnion hdisj).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.2 hsub)
          (fun m _ _ => hnn m)
  refine le_trans ?_ hmain
  have hcard : ((n₁ : ℝ) + 1) - n₀ ≤ I.card := by
    rw [Nat.card_Ico]
    rcases le_or_gt n₀ (n₁ + 1) with h | h
    · rw [Nat.cast_sub h]; push_cast; linarith
    · have : ((n₁ : ℝ) + 1) < n₀ := by exact_mod_cast h
      have : (0 : ℝ) ≤ ((n₁ + 1 - n₀ : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
  have hlogy : Real.log (y / 2) = Real.log X - Real.log (6 * R₁) := by
    rw [show y / 2 = X / (6 * R₁) by simp only [y]; field_simp; ring, Real.log_div hXpos.ne' (by positivity)]
  have hab : Real.log (6 * R₁) ≤ |Real.log (6 * R₁)| := le_abs_self _
  have hkey : Real.log X / (4 * Real.log 2) ≤ ((n₁ : ℝ) + 1) - n₀ := by
    rw [div_le_iff₀ (by positivity)]
    have : Real.log X - Real.log (6 * R₁) < ((n₁ : ℝ) + 1) * Real.log 2 := by rw [← hlogy]; exact hn₁'
    have hn0 : (0 : ℝ) ≤ n₀ * Real.log 2 := by positivity
    have e : ((n₁ : ℝ) + 1 - n₀) * (4 * Real.log 2) = 4 * (((n₁ : ℝ) + 1) * Real.log 2) - 4 * (n₀ * Real.log 2) := by
      ring
    rw [e]
    linarith [abs_nonneg (Real.log (6 * R₁))]
  calc c * Real.log X = c₂ * (Real.log X / (4 * Real.log 2)) := by simp only [c]; ring
    _ ≤ c₂ * (I.card : ℝ) := mul_le_mul_of_nonneg_left (hkey.trans hcard) hc₂.le
    _ = (I.card : ℝ) * c₂ := mul_comm _ _

end GaussianLean
