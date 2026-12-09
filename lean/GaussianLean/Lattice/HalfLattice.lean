import Mathlib
import GaussianLean.Lattice.PSeries
import GaussianLean.Lattice.RiemannCells
import GaussianLean.Tapers.AliasedWindows

/-!
# The half lattice, frequency sets and boundary layers

For the lattice `Λ = (2π/L)ℤ^d` (`freqPt L m = latticePt d (2π/L) m`):

* `lexPos m`: lexicographic positivity (the half lattice `Λ⁺`); `not_lexPos_neg`, `lexPos_or_lexPos_neg`;
* `sum_lexPos_half`: for an even summand and a symmetric index set not containing `0`, the sum over the half lattice is
  half the full sum;
* `freqSet d L K₀ N = {m ∈ Λ⁺ : K₀ ≤ |freqPt L m| ≤ N}` (`mem_freqSet`) and the full shell
  `fullSet d L K₀ R = {m : K₀ ≤ |freqPt L m| ≤ R}` (`mem_fullSet`, `fullSet_neg`, `zero_not_mem_fullSet`);
* `tendsto_norm_latticePt_cofinite`, `tendsto_weight_cofinite`: lattice points leave every ball;
* `bdryLayer a K r`: the points of `K` within `r` of the complement (`mem_bdryLayer`, `mem_bdryLayer_of_coord`, …).
-/

open MeasureTheory Filter Finset
open scoped Real Topology

namespace GaussianLean

set_option linter.unusedSectionVars false

variable {d : ℕ}

/-- Lexicographic positivity: the first nonzero coordinate is positive (the half lattice `Λ⁺`). -/
def lexPos (m : Fin d → ℤ) : Prop := ∃ i, 0 < m i ∧ ∀ j, j < i → m j = 0

/-- The frequency `k = (2π/L) m ∈ Λ`. -/
noncomputable abbrev freqPt (L : ℝ) (m : Fin d → ℤ) : Freq d := latticePt d (2 * π / L) m

open Classical in
/-- `𝒦_N = {k ∈ Λ⁺ : K₀ ≤ |k| ≤ N}` (as integer coordinates `m`, `k = (2π/L)m`). -/
noncomputable def freqSet (d : ℕ) (L K₀ N : ℝ) : Finset (Fin d → ℤ) :=
  (box d ⌈N * L / (2 * π)⌉₊).filter fun m => lexPos m ∧ K₀ ≤ ‖freqPt L m‖ ∧ ‖freqPt L m‖ ≤ N

theorem mem_freqSet {L K₀ N : ℝ} (hL : 0 < L) {m : Fin d → ℤ} :
    m ∈ freqSet d L K₀ N ↔ lexPos m ∧ K₀ ≤ ‖freqPt L m‖ ∧ ‖freqPt L m‖ ≤ N := by
  classical
  unfold freqSet
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  simp only [GaussianLean.box, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc, ← abs_le]
  have h1 := abs_apply_le_norm (freqPt L m) i
  simp only [freqPt, latticePt_apply] at h1
  have ha : 0 < 2 * π / L := by positivity
  rw [abs_mul, abs_of_pos ha] at h1
  have h2 : |(m i : ℝ)| ≤ N * L / (2 * π) := by
    rw [le_div_iff₀ (by positivity)]
    have : 2 * π / L * |(m i : ℝ)| ≤ N := h1.trans h.2.2
    calc |(m i : ℝ)| * (2 * π) = 2 * π / L * |(m i : ℝ)| * L := by field_simp
      _ ≤ N * L := by gcongr
  have h3 : ((|m i| : ℤ) : ℝ) ≤ (⌈N * L / (2 * π)⌉₊ : ℝ) := by
    rw [Int.cast_abs]
    exact h2.trans (Nat.le_ceil _)
  exact_mod_cast h3

/-! ### The half lattice -/

lemma not_lexPos_neg {m : Fin d → ℤ} (h : lexPos m) : ¬ lexPos (-m) := by
  rintro ⟨i', hi', hj'⟩
  obtain ⟨i, hi, hj⟩ := h
  rcases lt_trichotomy i i' with hlt | heq | hgt
  · have := hj' i hlt; simp at this; omega
  · subst heq; simp at hi'; omega
  · have := hj i' hgt; simp at hi'; omega

lemma lexPos_or_lexPos_neg {m : Fin d → ℤ} (h : m ≠ 0) : lexPos m ∨ lexPos (-m) := by
  classical
  have hne : (Finset.univ.filter fun i => m i ≠ 0).Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
  set i := (Finset.univ.filter fun i => m i ≠ 0).min' hne
  have hi : m i ≠ 0 := (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2
  have hj : ∀ j, j < i → m j = 0 := by
    intro j hj
    by_contra hm
    have := Finset.min'_le (Finset.univ.filter fun i => m i ≠ 0) j
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hm⟩)
    exact absurd hj (not_lt.2 this)
  rcases lt_or_gt_of_ne hi with h1 | h1
  · right; exact ⟨i, by simp; omega, fun j hj' => by simp [hj j hj']⟩
  · left; exact ⟨i, h1, hj⟩

/-- **Half sums**: for `F` even and `T` symmetric without `0`, `∑_{T ∩ Λ⁺} F = ½ ∑_T F`. -/
theorem sum_lexPos_half {T : Finset (Fin d → ℤ)} (hT : ∀ m ∈ T, -m ∈ T) (h0 : (0 : Fin d → ℤ) ∉ T)
    {F : (Fin d → ℤ) → ℝ} (hF : ∀ m, F (-m) = F m) [DecidablePred (lexPos (d := d))] :
    ∑ m ∈ T.filter lexPos, F m = (∑ m ∈ T, F m) / 2 := by
  have h1 := Finset.sum_filter_add_sum_filter_not T lexPos F
  have h2 : ∑ m ∈ T.filter (fun m => ¬ lexPos m), F m = ∑ m ∈ T.filter lexPos, F m := by
    refine Finset.sum_nbij' (fun m => -m) (fun m => -m) ?_ ?_ ?_ ?_ ?_
    · intro m hm
      obtain ⟨hmT, hmp⟩ := Finset.mem_filter.1 hm
      have hm0 : m ≠ 0 := fun h => h0 (h ▸ hmT)
      exact Finset.mem_filter.2 ⟨hT m hmT, (lexPos_or_lexPos_neg hm0).resolve_left hmp⟩
    · intro m hm
      obtain ⟨hmT, hmp⟩ := Finset.mem_filter.1 hm
      refine Finset.mem_filter.2 ⟨hT m hmT, ?_⟩
      exact not_lexPos_neg hmp
    · intro m _; simp
    · intro m _; simp
    · intro m _; exact (hF m).symm
  rw [h2] at h1; linarith

/-! ### The full shell -/

open Classical in
/-- `{m : K₀ ≤ |(2π/L)m| ≤ R}`. -/
noncomputable def fullSet (d : ℕ) (L K₀ R : ℝ) : Finset (Fin d → ℤ) :=
  (box d ⌈R / (2 * π / L)⌉₊).filter fun m => K₀ ≤ ‖freqPt L m‖ ∧ ‖freqPt L m‖ ≤ R

theorem mem_fullSet {L K₀ R : ℝ} (hL : 0 < L) {m : Fin d → ℤ} :
    m ∈ fullSet d L K₀ R ↔ K₀ ≤ ‖freqPt L m‖ ∧ ‖freqPt L m‖ ≤ R := by
  classical
  unfold fullSet
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_box_of_norm_le (by positivity) h.2, h⟩⟩

lemma freqPt_neg (L : ℝ) (m : Fin d → ℤ) : freqPt L (-m) = -freqPt L m := latticePt_neg' _ _

theorem fullSet_neg {L K₀ R : ℝ} (hL : 0 < L) {m : Fin d → ℤ} (hm : m ∈ fullSet d L K₀ R) :
    -m ∈ fullSet d L K₀ R := by
  rw [mem_fullSet hL] at hm ⊢; rwa [freqPt_neg, norm_neg]

theorem zero_not_mem_fullSet {L K₀ R : ℝ} (hL : 0 < L) (hK : 0 < K₀) : (0 : Fin d → ℤ) ∉ fullSet d L K₀ R := by
  rw [mem_fullSet hL]
  intro h
  have : freqPt L (0 : Fin d → ℤ) = 0 := by ext i; simp
  rw [this, norm_zero] at h; linarith [h.1]

/-! ### Lattice geometry -/

/-- Lattice points leave every ball: `|a₀ m| → ∞` along the cofinite filter. -/
lemma tendsto_norm_latticePt_cofinite {a : ℝ} (ha : 0 < a) :
    Tendsto (fun m : Fin d → ℤ => ‖latticePt d a m‖) cofinite atTop := by
  rw [tendsto_atTop]
  intro R
  rw [eventually_cofinite]
  refine (box d ⌈R / a⌉₊).finite_toSet.subset fun m hm => ?_
  simp only [Set.mem_ofPred_eq, not_le] at hm
  rw [Finset.mem_coe, GaussianLean.box, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc]
  have h1 := abs_apply_le_norm (latticePt d a m) i
  rw [latticePt_apply, abs_mul, abs_of_pos ha] at h1
  have h2 : |(m i : ℝ)| ≤ R / a := by
    rw [le_div_iff₀ ha]; nlinarith
  have h3 : ((|m i| : ℤ) : ℝ) ≤ ((⌈R / a⌉₊ : ℕ) : ℝ) := by
    rw [Int.cast_abs]; exact h2.trans (Nat.le_ceil _)
  have h4 : |m i| ≤ ((⌈R / a⌉₊ : ℕ) : ℤ) := by exact_mod_cast h3
  exact abs_le.1 h4

/-- `(1 + c|a₀m|)^{-q} → 0` along the cofinite filter, `c, q > 0`. -/
lemma tendsto_weight_cofinite {a c q : ℝ} (ha : 0 < a) (hc : 0 < c) (hq : 0 < q) :
    Tendsto (fun m : Fin d → ℤ => (1 + c * ‖latticePt d a m‖) ^ (-q)) cofinite (𝓝 0) := by
  have h1 : Tendsto (fun m : Fin d → ℤ => 1 + c * ‖latticePt d a m‖) cofinite atTop :=
    tendsto_atTop_add_const_left _ _ ((tendsto_norm_latticePt_cofinite ha).const_mul_atTop hc)
  exact (tendsto_rpow_neg_atTop hq).comp h1

/-- The boundary layer `𝒮_r = {k ∈ 𝒦 : ∃ ℓ ∉ 𝒦, |ℓ - k| ≤ r}` (Lemma `lem:noconc`). -/
noncomputable def bdryLayer (a : ℝ) (K : Finset (Fin d → ℤ)) (r : ℝ) : Finset (Fin d → ℤ) := by
  classical
  exact K.filter fun k => ∃ l, l ∉ K ∧ ‖latticePt d a (l - k)‖ ≤ r

lemma mem_bdryLayer {a : ℝ} {K : Finset (Fin d → ℤ)} {r : ℝ} {k : Fin d → ℤ} :
    k ∈ bdryLayer a K r ↔ k ∈ K ∧ ∃ l, l ∉ K ∧ ‖latticePt d a (l - k)‖ ≤ r := by
  classical
  unfold bdryLayer
  rw [Finset.mem_filter]

lemma bdryLayer_subset (a : ℝ) (K : Finset (Fin d → ℤ)) (r : ℝ) : bdryLayer a K r ⊆ K := fun _ hk =>
  (mem_bdryLayer.1 hk).1

/-- Off the boundary layer, all lattice neighbours within distance `r` stay in `𝒦`. -/
lemma add_mem_of_not_mem_bdryLayer {a : ℝ} {K : Finset (Fin d → ℤ)} {r : ℝ} {k : Fin d → ℤ} (hk : k ∈ K)
    (hkl : k ∉ bdryLayer a K r) {m : Fin d → ℤ} (hm : ‖latticePt d a m‖ ≤ r) : k + m ∈ K := by
  by_contra h
  exact hkl (mem_bdryLayer.2 ⟨hk, k + m, h, by simpa using hm⟩)

/-! ### The half lattice -/

lemma lexPos_zero_coord_nonneg (hd : 0 < d) {m : Fin d → ℤ} (h : lexPos m) : 0 ≤ m ⟨0, hd⟩ := by
  obtain ⟨i, hi, hj⟩ := h
  rcases Nat.eq_zero_or_pos i.1 with h0 | h0
  · have : i = ⟨0, hd⟩ := Fin.ext h0
    rw [← this]; exact hi.le
  · exact (hj ⟨0, hd⟩ (by rw [Fin.lt_def]; exact h0)).ge

/-- `|k + ℓ| ≥ a₀ k_1` for `k, ℓ` in the half lattice (proof of `thm:clt`, Step 2, item 4). -/
lemma coord_le_norm_add {a : ℝ} (ha : 0 < a) (hd : 0 < d) {k l : Fin d → ℤ} (hk : lexPos k) (hl : lexPos l) :
    a * (k ⟨0, hd⟩ : ℝ) ≤ ‖latticePt d a (k + l)‖ := by
  have h1 := abs_apply_le_norm (latticePt d a (k + l)) ⟨0, hd⟩
  rw [latticePt_apply] at h1
  have hk0 : (0 : ℝ) ≤ (k ⟨0, hd⟩ : ℝ) := by exact_mod_cast lexPos_zero_coord_nonneg hd hk
  have hl0 : (0 : ℝ) ≤ (l ⟨0, hd⟩ : ℝ) := by exact_mod_cast lexPos_zero_coord_nonneg hd hl
  have e : ((k + l) ⟨0, hd⟩ : ℝ) = (k ⟨0, hd⟩ : ℝ) + (l ⟨0, hd⟩ : ℝ) := by push_cast [Pi.add_apply]; ring
  rw [e, abs_of_nonneg (by positivity)] at h1
  nlinarith

/-- Points of the half lattice with small first coordinate lie in a boundary layer: if `k ∈ 𝒦 ⊆ Λ⁺` has
`k_1 < q a₀`, then `k ∈ 𝒮_{q a₀}` (the point `k - (k_1 + 1)e_1` is not in `Λ⁺`). -/
lemma mem_bdryLayer_of_coord {a : ℝ} (ha : 0 < a) (hd : 0 < d) {K : Finset (Fin d → ℤ)}
    (hK : ∀ k ∈ K, lexPos k) {k : Fin d → ℤ} (hk : k ∈ K) {q : ℕ} (hq : k ⟨0, hd⟩ < q) :
    k ∈ bdryLayer a K (a * q) := by
  classical
  set i0 : Fin d := ⟨0, hd⟩
  set c : ℤ := k i0 + 1
  set e : Fin d → ℤ := fun i => if i = i0 then c else 0
  refine mem_bdryLayer.2 ⟨hk, k - e, fun hmem => ?_, ?_⟩
  · obtain ⟨i, hi, hj⟩ := hK _ hmem
    have hi0 : i = i0 ∨ i0 < i := by
      rcases Nat.eq_zero_or_pos i.1 with h | h
      · left; exact Fin.ext h
      · right; rw [Fin.lt_def]; exact h
    rcases hi0 with rfl | hlt
    · simp [e, c] at hi
    · have := hj i0 hlt
      simp [e, c] at this
  · have hnorm : ‖latticePt d a (k - e - k)‖ = a * (c : ℝ) := by
      have : k - e - k = -e := by abel
      rw [this, EuclideanSpace.norm_eq]
      have hsum : ∑ i, ‖latticePt d a (-e) i‖ ^ 2 = (a * c) ^ 2 := by
        rw [Finset.sum_eq_single i0]
        · simp only [e, latticePt_apply, Real.norm_eq_abs, Pi.neg_apply, Int.cast_neg,
            mul_neg, abs_neg, sq_abs, ite_true]
        · intro b _ hb; simp [e, hb, latticePt_apply]
        · simp
      rw [hsum, Real.sqrt_sq]
      have hc : (0 : ℝ) ≤ c := by
        have := lexPos_zero_coord_nonneg hd (hK k hk)
        simp only [c]; push_cast; linarith [(by exact_mod_cast this : (0 : ℝ) ≤ (k i0 : ℝ))]
      positivity
    rw [hnorm]
    have : (c : ℝ) ≤ q := by
      have : c ≤ q := by simp only [c]; omega
      exact_mod_cast this
    exact mul_le_mul_of_nonneg_left this ha.le

/-- `𝒦_R = {m ∈ fullSet : m ∈ Λ⁺}`. -/
theorem freqSet_eq_filter {L K₀ R : ℝ} (hL : 0 < L) [DecidablePred (lexPos (d := d))] :
    freqSet d L K₀ R = (fullSet d L K₀ R).filter lexPos := by
  ext m
  rw [Finset.mem_filter, mem_fullSet hL, mem_freqSet hL]
  tauto

lemma freqSet_subset_fullSet {L K₀ R : ℝ} (hL : 0 < L) : freqSet d L K₀ R ⊆ fullSet d L K₀ R := by
  classical
  rw [freqSet_eq_filter hL]; exact Finset.filter_subset _ _

theorem sum_freqSet_half {L K₀ R : ℝ} (hL : 0 < L) (hK : 0 < K₀) {F : (Fin d → ℤ) → ℝ}
    (hF : ∀ m, F (-m) = F m) : ∑ m ∈ freqSet d L K₀ R, F m = (∑ m ∈ fullSet d L K₀ R, F m) / 2 := by
  classical
  rw [freqSet_eq_filter hL]
  exact sum_lexPos_half (fun m hm => fullSet_neg hL hm) (zero_not_mem_fullSet hL hK) hF

end GaussianLean
