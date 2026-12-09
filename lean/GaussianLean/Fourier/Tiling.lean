import Mathlib

/-!
# Localized Fourier analysis IV: comparison of a lattice sum with an integral by cell tiling
(paper: Lemma `lem:lattice` (Lattice sums), first display and first paragraph of its proof; the rate
part of the lemma is in `GaussianLean/Lattice/RadialRates.lean`)

The paper's statement: with cells `Q_k = k + (2π/L)[-½,½)^d` of half-diagonal `ρ`,
`|∑_{k ∈ 𝒦_N} F(k) - (L/2π)^d ∫_{Ω_N} F| ≤ ρ ∑_{k ∈ 𝒦_N} sup_{Q_k} |∇F| + ∑_{dist(k, ∂Ω_N) ≤ ρ} sup_{Q_k} |F|`.

We prove it in a clean abstract form (`lattice_sum_comparison`), for any measure and any family of cells that
* are measurable, pairwise disjoint, cover the space, have the same finite measure `vol`, and
* satisfy `Q_k ⊆ closedBall (p k) ρ`,
for any measurable region `Ω`, any finite index set `S` (the summation set) such that
* `closedBall (p k) ρ ⊆ Ω → k ∈ S` and `k ∈ S → closedBall (p k) ρ` meets `closure Ω`
  (the two cases of the paper's proof),
and any finite `B` containing every `k` whose ball meets `frontier Ω` (the boundary layer `dist(k, ∂Ω) ≤ ρ`).
The oscillation of `F` on a cell is controlled by `|F ω - F(p k)| ≤ ρ G_k` (which the mean value theorem gives with
`G_k = sup_{Q_k} |∇F|`, see `oscillation_le_of_fderiv`), and `|F| ≤ F_k` on boundary cells. The conclusion is
`|vol ∑_{k ∈ S} F(p k) - ∫_Ω F| ≤ vol (ρ ∑_{k ∈ S} G_k + ∑_{k ∈ B} F_k)`, i.e. the paper's display multiplied by
`vol = (2π/L)^d`.

The concrete lattice cells `latticeCell` of `a ℤ^d` (`a = 2π/L`) are shown to satisfy all cell hypotheses, with
`vol = a^d` and `ρ = a √d / 2` (`latticeCell_*`).
-/

open Real MeasureTheory Set Metric Finset

noncomputable section

set_option linter.unusedSectionVars false

namespace GaussianLean

/-! ### A topological fact: a preconnected set meeting `closure Ω` and `Ωᶜ` meets `frontier Ω` -/

theorem preconnected_inter_frontier_nonempty {X : Type*} [TopologicalSpace X] {K s : Set X}
    (hK : IsPreconnected K) {x y : X} (hx : x ∈ K ∩ closure s) (hy : y ∈ K \ s) :
    (K ∩ frontier s).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have hnot : ∀ z ∈ K, z ∉ frontier s := fun z hz hf => by
    have : z ∈ K ∩ frontier s := ⟨hz, hf⟩
    rw [h] at this; exact this
  have hsub : K ⊆ interior s ∪ interior sᶜ := by
    intro z hz
    by_cases hzc : z ∈ closure s
    · left
      by_contra hzi
      exact hnot z hz ⟨hzc, hzi⟩
    · right
      rw [interior_compl]; exact hzc
  have hxi : x ∈ interior s := by
    by_contra hxi
    exact hnot x hx.1 ⟨hx.2, hxi⟩
  have hyi : y ∈ interior sᶜ := by
    rcases hsub hy.1 with h1 | h1
    · exact absurd (interior_subset h1) hy.2
    · exact h1
  obtain ⟨z, _, hz1, hz2⟩ := hK _ _ isOpen_interior isOpen_interior hsub ⟨x, hx.1, hxi⟩ ⟨y, hy.1, hyi⟩
  exact (interior_subset hz2) (interior_subset hz1)

/-! ### The abstract comparison -/

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {μ : Measure E} {ι : Type*}

/-- One cell: `|vol F(p) - ∫_Q F| ≤ vol ρ G` when `|F ω - F p| ≤ ρ G` on `Q`. -/
lemma cell_error_le {Q : Set E} (hQ : μ Q < ⊤) {F : E → ℝ} (hF : IntegrableOn F Q μ) {p : E}
    {ρ G : ℝ} (hG : ∀ ω ∈ Q, |F ω - F p| ≤ ρ * G) :
    |μ.real Q * F p - ∫ ω in Q, F ω ∂μ| ≤ μ.real Q * (ρ * G) := by
  have h1 : μ.real Q * F p - ∫ ω in Q, F ω ∂μ = ∫ ω in Q, (F p - F ω) ∂μ := by
    rw [integral_sub (integrableOn_const hQ.ne) hF, setIntegral_const, smul_eq_mul]
  rw [h1]
  have := norm_setIntegral_le_of_norm_le_const (μ := μ) (f := fun ω => F p - F ω) (C := ρ * G) hQ
    (fun ω hω => by rw [Real.norm_eq_abs, abs_sub_comm]; exact hG ω hω)
  rw [Real.norm_eq_abs] at this
  linarith

/-- **Lemma `lem:lattice`, cell-tiling comparison** (abstract form). -/
theorem lattice_sum_comparison (Q : ι → Set E) (p : ι → E) {ρ vol : ℝ}
    (hmeas : ∀ k, MeasurableSet (Q k)) (hfin : ∀ k, μ (Q k) < ⊤) (hvol : ∀ k, μ.real (Q k) = vol)
    (hdisj : Pairwise (Function.onFun Disjoint Q)) (hcov : ∀ ω, ∃ k, ω ∈ Q k)
    (hball : ∀ k, Q k ⊆ closedBall (p k) ρ)
    {Ω : Set E} (hΩ : MeasurableSet Ω) (S B : Finset ι)
    (hS_in : ∀ k, closedBall (p k) ρ ⊆ Ω → k ∈ S)
    (hS_out : ∀ k ∈ S, (closedBall (p k) ρ ∩ closure Ω).Nonempty)
    (hB : ∀ k, (closedBall (p k) ρ ∩ frontier Ω).Nonempty → k ∈ B)
    {F : E → ℝ} {W : Set E} (hF : IntegrableOn F W μ) (hΩW : Ω ⊆ W)
    (hSW : ∀ k ∈ S, Q k ⊆ W) (hBW : ∀ k ∈ B, Q k ⊆ W)
    (G Fs : ι → ℝ) (hG : ∀ k ∈ S, ∀ ω ∈ Q k, |F ω - F (p k)| ≤ ρ * G k)
    (hFs : ∀ k ∈ B, ∀ ω ∈ Q k, |F ω| ≤ Fs k) :
    |vol * ∑ k ∈ S, F (p k) - ∫ ω in Ω, F ω ∂μ| ≤ vol * (ρ * ∑ k ∈ S, G k + ∑ k ∈ B, Fs k) := by
  classical
  have hdisj' : ∀ T : Finset ι, Set.Pairwise (↑T) (Function.onFun Disjoint Q) :=
    fun T i _ j _ hij => hdisj hij
  set U := ⋃ k ∈ S, Q k
  have hUm : MeasurableSet U := Finset.measurableSet_biUnion S fun k _ => hmeas k
  have hUW : U ⊆ W := iUnion₂_subset fun k hk => hSW k hk
  -- (1) cells in `S`
  have h1 : |vol * ∑ k ∈ S, F (p k) - ∫ ω in U, F ω ∂μ| ≤ vol * (ρ * ∑ k ∈ S, G k) := by
    rw [integral_biUnion_finset S (fun k _ => hmeas k) (hdisj' S)
      (fun k hk => hF.mono_set (hSW k hk)), mul_sum, ← sum_sub_distrib]
    calc |∑ k ∈ S, (vol * F (p k) - ∫ ω in Q k, F ω ∂μ)|
        ≤ ∑ k ∈ S, |vol * F (p k) - ∫ ω in Q k, F ω ∂μ| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ S, vol * (ρ * G k) := by
          refine sum_le_sum fun k hk => ?_
          have := cell_error_le (hfin k) (hF.mono_set (hSW k hk)) (hG k hk)
          rwa [hvol k] at this
      _ = vol * (ρ * ∑ k ∈ S, G k) := by rw [mul_sum, mul_sum]
  -- (2) the symmetric difference is covered by the boundary cells
  have hsd : (U \ Ω) ∪ (Ω \ U) ⊆ ⋃ k ∈ B, Q k := by
    rintro ω (⟨hωU, hωΩ⟩ | ⟨hωΩ, hωU⟩)
    · obtain ⟨j, hj, hωj⟩ := mem_iUnion₂.1 hωU
      obtain ⟨x, hx⟩ := hS_out j hj
      have := preconnected_inter_frontier_nonempty (convex_closedBall (p j) ρ).isPreconnected hx
        ⟨hball j hωj, hωΩ⟩
      exact mem_iUnion₂.2 ⟨j, hB j this, hωj⟩
    · obtain ⟨k, hk⟩ := hcov ω
      have hkS : k ∉ S := fun hkS => hωU (mem_iUnion₂.2 ⟨k, hkS, hk⟩)
      have hnsub : ¬ closedBall (p k) ρ ⊆ Ω := fun h => hkS (hS_in k h)
      obtain ⟨z, hz, hzΩ⟩ := not_subset.1 hnsub
      have := preconnected_inter_frontier_nonempty (convex_closedBall (p k) ρ).isPreconnected
        ⟨hball k hk, subset_closure hωΩ⟩ ⟨hz, hzΩ⟩
      exact mem_iUnion₂.2 ⟨k, hB k this, hk⟩
  have hVm : MeasurableSet (⋃ k ∈ B, Q k) := Finset.measurableSet_biUnion B fun k _ => hmeas k
  have hVW : (⋃ k ∈ B, Q k) ⊆ W := iUnion₂_subset fun k hk => hBW k hk
  have hFabs : IntegrableOn (fun ω => |F ω|) W μ := hF.abs
  have h2 : |∫ ω in U, F ω ∂μ - ∫ ω in Ω, F ω ∂μ| ≤ vol * ∑ k ∈ B, Fs k := by
    have eU := integral_inter_add_sdiff hΩ (hF.mono_set hUW)
    have eΩ := integral_inter_add_sdiff hUm (hF.mono_set hΩW)
    rw [Set.inter_comm] at eΩ
    have hdiff : ∫ ω in U, F ω ∂μ - ∫ ω in Ω, F ω ∂μ =
        ∫ ω in U \ Ω, F ω ∂μ - ∫ ω in Ω \ U, F ω ∂μ := by linarith
    rw [hdiff]
    have hd : Disjoint (U \ Ω) (Ω \ U) := disjoint_sdiff_sdiff
    have hUΩW : U \ Ω ⊆ W := sdiff_subset.trans hUW
    have hΩUW : Ω \ U ⊆ W := sdiff_subset.trans hΩW
    calc |∫ ω in U \ Ω, F ω ∂μ - ∫ ω in Ω \ U, F ω ∂μ|
        ≤ |∫ ω in U \ Ω, F ω ∂μ| + |∫ ω in Ω \ U, F ω ∂μ| := abs_sub _ _
      _ ≤ ∫ ω in U \ Ω, |F ω| ∂μ + ∫ ω in Ω \ U, |F ω| ∂μ := by
          gcongr
          · exact abs_integral_le_integral_abs
          · exact abs_integral_le_integral_abs
      _ = ∫ ω in (U \ Ω) ∪ (Ω \ U), |F ω| ∂μ :=
          (setIntegral_union hd (hΩ.diff hUm) (hFabs.mono_set hUΩW) (hFabs.mono_set hΩUW)).symm
      _ ≤ ∫ ω in ⋃ k ∈ B, Q k, |F ω| ∂μ :=
          setIntegral_mono_set (hFabs.mono_set hVW)
            (Filter.Eventually.of_forall fun ω => abs_nonneg (F ω)) (Filter.Eventually.of_forall hsd)
      _ = ∑ k ∈ B, ∫ ω in Q k, |F ω| ∂μ :=
          integral_biUnion_finset B (fun k _ => hmeas k) (hdisj' B)
            (fun k hk => hFabs.mono_set (hBW k hk))
      _ ≤ ∑ k ∈ B, vol * Fs k := by
          refine sum_le_sum fun k hk => ?_
          have := norm_setIntegral_le_of_norm_le_const (μ := μ) (f := fun ω => |F ω|) (C := Fs k)
            (hfin k) (fun ω hω => by rw [Real.norm_eq_abs, abs_abs]; exact hFs k hk ω hω)
          rw [Real.norm_eq_abs, hvol k] at this
          linarith [le_abs_self (∫ ω in Q k, |F ω| ∂μ)]
      _ = vol * ∑ k ∈ B, Fs k := by rw [mul_sum]
  calc |vol * ∑ k ∈ S, F (p k) - ∫ ω in Ω, F ω ∂μ|
      = |(vol * ∑ k ∈ S, F (p k) - ∫ ω in U, F ω ∂μ) +
          (∫ ω in U, F ω ∂μ - ∫ ω in Ω, F ω ∂μ)| := by ring_nf
    _ ≤ |vol * ∑ k ∈ S, F (p k) - ∫ ω in U, F ω ∂μ| + |∫ ω in U, F ω ∂μ - ∫ ω in Ω, F ω ∂μ| :=
        abs_add_le _ _
    _ ≤ vol * (ρ * ∑ k ∈ S, G k) + vol * ∑ k ∈ B, Fs k := add_le_add h1 h2
    _ = vol * (ρ * ∑ k ∈ S, G k + ∑ k ∈ B, Fs k) := by ring

end Abstract

/-! ### Oscillation on a cell from a gradient bound (mean value theorem) -/

/-- On a convex cell inside `closedBall p ρ`, `|F ω - F p| ≤ ρ sup ‖∇F‖`
(the first sum of the paper's display): if `F` is differentiable on a convex set `D ⊇ Q ∪ {p}` with
`‖DF‖ ≤ G` on `D`, then `|F ω - F p| ≤ ρ G` for `ω ∈ Q ⊆ closedBall p ρ`. -/
theorem oscillation_le_of_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {D Q : Set E} {p : E} {ρ G : ℝ} (hD : Convex ℝ D) (hpD : p ∈ D) (hQD : Q ⊆ D)
    (hF : ∀ x ∈ D, DifferentiableAt ℝ F x) (hG : ∀ x ∈ D, ‖fderiv ℝ F x‖ ≤ G)
    (hQ : Q ⊆ closedBall p ρ) (hG0 : 0 ≤ G) : ∀ ω ∈ Q, |F ω - F p| ≤ ρ * G := by
  intro ω hω
  have h := hD.norm_image_sub_le_of_norm_fderiv_le hF hG hpD (hQD hω)
  rw [Real.norm_eq_abs] at h
  have hd : ‖ω - p‖ ≤ ρ := by rw [← dist_eq_norm]; exact hQ hω
  calc |F ω - F p| ≤ G * ‖ω - p‖ := h
    _ ≤ G * ρ := mul_le_mul_of_nonneg_left hd hG0
    _ = ρ * G := mul_comm _ _

/-! ### The concrete lattice cells of `a ℤ^d` -/

section Lattice

variable {d : ℕ}

/-- The lattice point `a m ∈ ℝ^d`. -/
def lcPt (d : ℕ) (a : ℝ) (m : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => a * (m i : ℝ))

/-- The cell `Q_m = a m + a [-½, ½)^d`. -/
def latticeCell (d : ℕ) (a : ℝ) (m : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {ω | ∀ i, a * ((m i : ℝ) - 1 / 2) ≤ ω i ∧ ω i < a * ((m i : ℝ) + 1 / 2)}

lemma latticeCell_eq_preimage (a : ℝ) (m : Fin d → ℤ) :
    latticeCell d a m = (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)) ⁻¹'
      Set.pi univ (fun i => Ico (a * ((m i : ℝ) - 1 / 2)) (a * ((m i : ℝ) + 1 / 2))) := by
  ext ω; simp [latticeCell]

lemma latticeCell_measurableSet (a : ℝ) (m : Fin d → ℤ) : MeasurableSet (latticeCell d a m) := by
  rw [latticeCell_eq_preimage]
  exact (MeasurableSet.univ_pi fun i => measurableSet_Ico).preimage (by fun_prop)

lemma latticeCell_volume {a : ℝ} (ha : 0 < a) (m : Fin d → ℤ) :
    volume (latticeCell d a m) = ENNReal.ofReal (a ^ d) := by
  rw [latticeCell_eq_preimage, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun i => measurableSet_Ico).nullMeasurableSet, Real.volume_pi_Ico]
  have : ∀ i : Fin d, a * ((m i : ℝ) + 1 / 2) - a * ((m i : ℝ) - 1 / 2) = a := fun i => by ring
  simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow ha.le]

lemma latticeCell_real_volume {a : ℝ} (ha : 0 < a) (m : Fin d → ℤ) :
    volume.real (latticeCell d a m) = a ^ d := by
  rw [measureReal_def, latticeCell_volume ha, ENNReal.toReal_ofReal (by positivity)]

lemma latticeCell_volume_lt_top {a : ℝ} (ha : 0 < a) (m : Fin d → ℤ) :
    volume (latticeCell d a m) < ⊤ := by
  rw [latticeCell_volume ha]; exact ENNReal.ofReal_lt_top

/-- The integer part `⌊ω_i/a + ½⌋` locates the cell of `ω`. -/
lemma mem_latticeCell_iff {a : ℝ} (ha : 0 < a) (m : Fin d → ℤ) (ω : EuclideanSpace ℝ (Fin d)) :
    ω ∈ latticeCell d a m ↔ ∀ i, m i = ⌊ω i / a + 1 / 2⌋ := by
  simp only [latticeCell, Set.mem_ofPred_eq]
  refine forall_congr' fun i => ?_
  rw [eq_comm, Int.floor_eq_iff]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · have : (m i : ℝ) - 1 / 2 ≤ ω i / a := by
        rw [le_div_iff₀ ha]; linarith [mul_comm a ((m i : ℝ) - 1 / 2)]
      linarith
    · have : ω i / a < (m i : ℝ) + 1 / 2 := by
        rw [div_lt_iff₀ ha]; linarith [mul_comm a ((m i : ℝ) + 1 / 2)]
      linarith
  · rintro ⟨h1, h2⟩
    constructor
    · have : (m i : ℝ) - 1 / 2 ≤ ω i / a := by linarith
      rw [le_div_iff₀ ha] at this; linarith [mul_comm a ((m i : ℝ) - 1 / 2)]
    · have : ω i / a < (m i : ℝ) + 1 / 2 := by linarith
      rw [div_lt_iff₀ ha] at this; linarith [mul_comm a ((m i : ℝ) + 1 / 2)]

lemma latticeCell_disjoint {a : ℝ} (ha : 0 < a) :
    Pairwise (Function.onFun Disjoint (latticeCell d a)) := by
  intro m m' hmm'
  rw [Function.onFun, Set.disjoint_left]
  intro ω h1 h2
  rw [mem_latticeCell_iff ha] at h1 h2
  exact hmm' (funext fun i => (h1 i).trans (h2 i).symm)

lemma latticeCell_cover {a : ℝ} (ha : 0 < a) (ω : EuclideanSpace ℝ (Fin d)) :
    ∃ m, ω ∈ latticeCell d a m :=
  ⟨fun i => ⌊ω i / a + 1 / 2⌋, (mem_latticeCell_iff ha _ ω).2 fun _ => rfl⟩

/-- `Q_m ⊆ closedBall (a m) ρ` with `ρ = a √d / 2`, the half-diagonal. -/
lemma latticeCell_subset_closedBall {a : ℝ} (ha : 0 < a) (m : Fin d → ℤ) :
    latticeCell d a m ⊆ closedBall (lcPt d a m) (a * √d / 2) := by
  intro ω hω
  rw [mem_closedBall, EuclideanSpace.dist_eq]
  have hi : ∀ i, (ω i - lcPt d a m i) ^ 2 ≤ (a / 2) ^ 2 := by
    intro i
    obtain ⟨h1, h2⟩ := hω i
    have e : lcPt d a m i = a * (m i : ℝ) := rfl
    rw [e]
    apply sq_le_sq'
    · have : a * ((m i : ℝ) - 1 / 2) = a * m i - a / 2 := by ring
      linarith
    · have : a * ((m i : ℝ) + 1 / 2) = a * m i + a / 2 := by ring
      linarith
  have hsum : ∑ i, dist (ω i) (lcPt d a m i) ^ 2 ≤ d * (a / 2) ^ 2 := by
    calc ∑ i, dist (ω i) (lcPt d a m i) ^ 2 ≤ ∑ _i : Fin d, (a / 2) ^ 2 := by
          refine sum_le_sum fun i _ => ?_
          rw [Real.dist_eq, sq_abs]; exact hi i
      _ = d * (a / 2) ^ 2 := by simp
  calc √(∑ i, dist (ω i) (lcPt d a m i) ^ 2) ≤ √(d * (a / 2) ^ 2) := sqrt_le_sqrt hsum
    _ = a * √d / 2 := by
        rw [sqrt_mul (by positivity), sqrt_sq (by positivity)]; ring

/-- **Lemma `lem:lattice`, cell-tiling comparison, for the lattice `a ℤ^d`** (`a = 2π/L`, cells
`Q_m = a m + a[-½,½)^d`, half-diagonal `ρ = a√d/2`):
`|∑_{m ∈ S} F(a m) - a^{-d} ∫_Ω F| ≤ ρ ∑_{m ∈ S} G_m + ∑_{m ∈ B} F_m`, under the hypotheses of
`lattice_sum_comparison` (the paper's display, with `(L/2π)^d = a^{-d}`). -/
theorem lattice_sum_comparison_cells {a : ℝ} (ha : 0 < a) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) (S B : Finset (Fin d → ℤ))
    (hS_in : ∀ m, closedBall (lcPt d a m) (a * √d / 2) ⊆ Ω → m ∈ S)
    (hS_out : ∀ m ∈ S, (closedBall (lcPt d a m) (a * √d / 2) ∩ closure Ω).Nonempty)
    (hB : ∀ m, (closedBall (lcPt d a m) (a * √d / 2) ∩ frontier Ω).Nonempty → m ∈ B)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {W : Set (EuclideanSpace ℝ (Fin d))}
    (hF : IntegrableOn F W) (hΩW : Ω ⊆ W)
    (hSW : ∀ m ∈ S, latticeCell d a m ⊆ W) (hBW : ∀ m ∈ B, latticeCell d a m ⊆ W)
    (G Fs : (Fin d → ℤ) → ℝ)
    (hG : ∀ m ∈ S, ∀ ω ∈ latticeCell d a m, |F ω - F (lcPt d a m)| ≤ (a * √d / 2) * G m)
    (hFs : ∀ m ∈ B, ∀ ω ∈ latticeCell d a m, |F ω| ≤ Fs m) :
    |∑ m ∈ S, F (lcPt d a m) - (a ^ d)⁻¹ * ∫ ω in Ω, F ω| ≤
      (a * √d / 2) * ∑ m ∈ S, G m + ∑ m ∈ B, Fs m := by
  have h := lattice_sum_comparison (μ := volume) (latticeCell d a) (lcPt d a)
    (latticeCell_measurableSet a) (latticeCell_volume_lt_top ha) (latticeCell_real_volume ha)
    (latticeCell_disjoint ha) (latticeCell_cover ha) (latticeCell_subset_closedBall ha) hΩ S B hS_in
    hS_out hB hF hΩW hSW hBW G Fs hG hFs
  have hpos : 0 < a ^ d := by positivity
  have e : ∑ m ∈ S, F (lcPt d a m) - (a ^ d)⁻¹ * ∫ ω in Ω, F ω =
      (a ^ d)⁻¹ * (a ^ d * ∑ m ∈ S, F (lcPt d a m) - ∫ ω in Ω, F ω) := by
    field_simp
  rw [e, abs_mul, abs_of_pos (inv_pos.2 hpos)]
  calc (a ^ d)⁻¹ * |a ^ d * ∑ m ∈ S, F (lcPt d a m) - ∫ ω in Ω, F ω|
      ≤ (a ^ d)⁻¹ * (a ^ d * ((a * √d / 2) * ∑ m ∈ S, G m + ∑ m ∈ B, Fs m)) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.2 hpos.le)
    _ = _ := by field_simp

end Lattice

end GaussianLean
