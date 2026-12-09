import Mathlib

/-!
# Stochastic order symbols `o_P`, `O_P` and convergence in probability on varying spaces

Asymptotic statistics for *triangular arrays*: for every index `i` (typically `n : ℕ` along
`atTop`) we have a probability space `(Ω i, P i)` and a random element `X i : Ω i → E` of a
seminormed group `E`. Mathlib's `TendstoInMeasure` fixes one measure for all `i`; here every `i`
has its own space.

## Main definitions

* `IsLittleOP P l X r` : `X i = o_P(r i)`, i.e. `‖X i‖ / |r i| → 0` in probability:
  `∀ ε > 0, P i {ε |r i| < ‖X i‖} → 0`.
* `IsBigOP P l X r` : `X i = O_P(r i)` (bounded in probability after scaling):
  `∀ δ > 0, ∃ M, eventually P i {M |r i| < ‖X i‖} ≤ δ`.
* `TendstoInProb P l X c` : `X i → c` in probability, `∀ ε > 0, P i {ε ≤ ‖X i - c‖} → 0`
  (same shape as `tendstoInMeasure_iff_norm`; see `tendstoInProb_iff_tendstoInMeasure`).

None of these definitions needs measurability: `P i` is applied as an outer measure.

## Main statements

* algebra: `IsLittleOP.add`, `IsBigOP.add`, `.neg`, `.sub`, `.of_norm_le`, `.clm`, `.const_smul`;
  `IsLittleOP.isBigOP`; rates: `IsLittleOP.trans_isBigO`, `IsBigOP.trans_isBigO`,
  `IsBigOP.trans_isLittleO`; deterministic sequences: `isLittleOP_of_isLittleO`,
  `isBigOP_of_isBigO`.
* products: `IsLittleOP.of_norm_le_mul` (`o_P · O_P = o_P`), `IsBigOP.of_norm_le_mul_isLittleOP`
  (`O_P · o_P = o_P`), `IsBigOP.of_norm_le_mul` (`O_P · O_P = O_P`), and their instances for a
  continuous bilinear map (`IsLittleOP.bilin`, ...) and scalar multiplication (`IsLittleOP.smul`, ...).
* convergence in probability: `tendstoInProb_iff_isLittleOP`, `tendstoInProb_of_tendsto`,
  `TendstoInProb.prodMk`, `TendstoInProb.continuousAt_comp` (continuous mapping), `.add`, `.sub`,
  `.smul`, `.bilin`, `TendstoInProb.isBigOP`, `isLittleOP_iff_tendstoInProb_smul`.
-/

open MeasureTheory Filter Topology Asymptotics
open scoped ENNReal NNReal

namespace GaussianLean

variable {ι : Type*} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)}
  {P : ∀ i, Measure (Ω i)} {l : Filter ι}
  {E F G : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
  [SeminormedAddCommGroup G]

section Defs

variable (P l)

/-- `X i = o_P(r i)`: for every `ε > 0`, `P i {ω | ε |r i| < ‖X i ω‖} → 0`. -/
def IsLittleOP (X : ∀ i, Ω i → E) (r : ι → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun i => P i {ω | ε * ‖r i‖ < ‖X i ω‖}) l (𝓝 0)

/-- `X i = O_P(r i)`: for every `δ > 0` there is `M` with `P i {ω | M |r i| < ‖X i ω‖} ≤ δ`
eventually. -/
def IsBigOP (X : ∀ i, Ω i → E) (r : ι → ℝ) : Prop :=
  ∀ δ : ℝ≥0∞, 0 < δ → ∃ M : ℝ, ∀ᶠ i in l, P i {ω | M * ‖r i‖ < ‖X i ω‖} ≤ δ

/-- Convergence in probability to a constant on varying probability spaces. -/
def TendstoInProb (X : ∀ i, Ω i → E) (c : E) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun i => P i {ω | ε ≤ ‖X i ω - c‖}) l (𝓝 0)

end Defs

/-- A sequence in `ℝ≥0∞` eventually dominated by one tending to `0` tends to `0`. -/
lemma tendsto_zero_of_eventually_le {u v : ι → ℝ≥0∞} (hv : Tendsto v l (𝓝 0))
    (h : ∀ᶠ i in l, u i ≤ v i) : Tendsto u l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv
    (Eventually.of_forall fun _ => zero_le) h

variable {X Y : ∀ i, Ω i → E} {r s : ι → ℝ}

lemma isLittleOP_iff : IsLittleOP P l X r ↔ ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ →
    ∀ᶠ i in l, P i {ω | ε * ‖r i‖ < ‖X i ω‖} ≤ δ := by
  simp only [IsLittleOP, ENNReal.tendsto_nhds_zero, gt_iff_lt]

/-! ### Basic properties -/

theorem IsLittleOP.isBigOP (h : IsLittleOP P l X r) : IsBigOP P l X r := fun δ hδ =>
  ⟨1, isLittleOP_iff.mp h 1 one_pos δ hδ⟩

/-- Domination: if `‖Y i‖ ≤ C ‖X i‖` eventually and `X = o_P(r)`, then `Y = o_P(r)`. -/
theorem IsLittleOP.of_norm_le {Y : ∀ i, Ω i → F} (h : IsLittleOP P l X r) (C : ℝ)
    (hY : ∀ᶠ i in l, ∀ ω, ‖Y i ω‖ ≤ C * ‖X i ω‖) : IsLittleOP P l Y r := by
  intro ε hε
  have hC : 0 < max C 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine tendsto_zero_of_eventually_le (h (ε / max C 1) (by positivity)) ?_
  filter_upwards [hY] with i hi
  refine measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra hcon
  push Not at hcon
  have h1 : ‖Y i ω‖ ≤ max C 1 * ‖X i ω‖ :=
    (hi ω).trans (by gcongr; exact le_max_left _ _)
  have h2 : max C 1 * ‖X i ω‖ ≤ max C 1 * (ε / max C 1 * ‖r i‖) := by gcongr
  have h3 : max C 1 * (ε / max C 1 * ‖r i‖) = ε * ‖r i‖ := by field_simp
  linarith

theorem IsBigOP.of_norm_le {Y : ∀ i, Ω i → F} (h : IsBigOP P l X r) (C : ℝ)
    (hY : ∀ᶠ i in l, ∀ ω, ‖Y i ω‖ ≤ C * ‖X i ω‖) : IsBigOP P l Y r := by
  intro δ hδ
  obtain ⟨M, hM⟩ := h δ hδ
  have hC : 0 < max C 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨max C 1 * max M 0, ?_⟩
  filter_upwards [hM, hY] with i hi hYi
  refine le_trans (measure_mono fun ω hω => ?_) hi
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra hcon
  push Not at hcon
  have h1 : ‖Y i ω‖ ≤ max C 1 * ‖X i ω‖ :=
    (hYi ω).trans (by gcongr; exact le_max_left _ _)
  have h2 : max C 1 * ‖X i ω‖ ≤ max C 1 * (max M 0 * ‖r i‖) := by
    gcongr; exact hcon.trans (by gcongr; exact le_max_left _ _)
  linarith

theorem IsLittleOP.congr_norm {Y : ∀ i, Ω i → F} (h : IsLittleOP P l X r)
    (hY : ∀ᶠ i in l, ∀ ω, ‖Y i ω‖ = ‖X i ω‖) : IsLittleOP P l Y r :=
  h.of_norm_le 1 (hY.mono fun i hi ω => by rw [hi ω, one_mul])

theorem IsBigOP.congr_norm {Y : ∀ i, Ω i → F} (h : IsBigOP P l X r)
    (hY : ∀ᶠ i in l, ∀ ω, ‖Y i ω‖ = ‖X i ω‖) : IsBigOP P l Y r :=
  h.of_norm_le 1 (hY.mono fun i hi ω => by rw [hi ω, one_mul])

theorem IsLittleOP.neg (h : IsLittleOP P l X r) : IsLittleOP P l (fun i ω => -X i ω) r :=
  h.congr_norm (Eventually.of_forall fun _ _ => norm_neg _)

theorem IsBigOP.neg (h : IsBigOP P l X r) : IsBigOP P l (fun i ω => -X i ω) r :=
  h.congr_norm (Eventually.of_forall fun _ _ => norm_neg _)

theorem IsLittleOP.const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    (h : IsLittleOP P l X r) (c : 𝕜) : IsLittleOP P l (fun i ω => c • X i ω) r :=
  h.of_norm_le ‖c‖ (Eventually.of_forall fun _ _ => norm_smul_le _ _)

theorem IsBigOP.const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    (h : IsBigOP P l X r) (c : 𝕜) : IsBigOP P l (fun i ω => c • X i ω) r :=
  h.of_norm_le ‖c‖ (Eventually.of_forall fun _ _ => norm_smul_le _ _)

theorem IsLittleOP.add (hX : IsLittleOP P l X r) (hY : IsLittleOP P l Y r) :
    IsLittleOP P l (fun i ω => X i ω + Y i ω) r := by
  intro ε hε
  have h := (hX (ε / 2) (by positivity)).add (hY (ε / 2) (by positivity))
  rw [add_zero] at h
  refine tendsto_zero_of_eventually_le h (Eventually.of_forall fun i => ?_)
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
  by_contra hcon
  push Not at hcon
  have := norm_add_le (X i ω) (Y i ω)
  linarith [hcon.1, hcon.2]

theorem IsBigOP.add (hX : IsBigOP P l X r) (hY : IsBigOP P l Y r) :
    IsBigOP P l (fun i ω => X i ω + Y i ω) r := by
  intro δ hδ
  obtain ⟨M₁, h₁⟩ := hX (δ / 2) (ENNReal.half_pos hδ.ne')
  obtain ⟨M₂, h₂⟩ := hY (δ / 2) (ENNReal.half_pos hδ.ne')
  refine ⟨max M₁ 0 + max M₂ 0, ?_⟩
  filter_upwards [h₁, h₂] with i hi₁ hi₂
  refine (measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans
    ((add_le_add hi₁ hi₂).trans (ENNReal.add_halves δ).le))
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
  by_contra hcon
  push Not at hcon
  have := norm_add_le (X i ω) (Y i ω)
  have a1 : M₁ * ‖r i‖ ≤ max M₁ 0 * ‖r i‖ := by gcongr; exact le_max_left _ _
  have a2 : M₂ * ‖r i‖ ≤ max M₂ 0 * ‖r i‖ := by gcongr; exact le_max_left _ _
  nlinarith [hcon.1, hcon.2]

theorem IsLittleOP.sub (hX : IsLittleOP P l X r) (hY : IsLittleOP P l Y r) :
    IsLittleOP P l (fun i ω => X i ω - Y i ω) r := by
  simpa only [sub_eq_add_neg] using hX.add hY.neg

theorem IsBigOP.sub (hX : IsBigOP P l X r) (hY : IsBigOP P l Y r) :
    IsBigOP P l (fun i ω => X i ω - Y i ω) r := by
  simpa only [sub_eq_add_neg] using hX.add hY.neg

/-! ### Changing the rate; deterministic sequences -/

theorem IsLittleOP.trans_isBigO (h : IsLittleOP P l X r) (hrs : r =O[l] s) :
    IsLittleOP P l X s := by
  obtain ⟨C, hC, hb⟩ := hrs.exists_pos
  intro ε hε
  refine tendsto_zero_of_eventually_le (h (ε / C) (by positivity)) ?_
  filter_upwards [hb.bound] with i hi
  refine measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  calc ε / C * ‖r i‖ ≤ ε / C * (C * ‖s i‖) := by gcongr
    _ = ε * ‖s i‖ := by field_simp
    _ < ‖X i ω‖ := hω

theorem IsBigOP.trans_isBigO (h : IsBigOP P l X r) (hrs : r =O[l] s) :
    IsBigOP P l X s := by
  obtain ⟨C, hC, hb⟩ := hrs.exists_pos
  intro δ hδ
  obtain ⟨M, hM⟩ := h δ hδ
  refine ⟨max M 0 * C, ?_⟩
  filter_upwards [hM, hb.bound] with i hi hri
  refine le_trans (measure_mono fun ω hω => ?_) hi
  simp only [Set.mem_ofPred_eq] at hω ⊢
  calc M * ‖r i‖ ≤ max M 0 * ‖r i‖ := by gcongr; exact le_max_left _ _
    _ ≤ max M 0 * (C * ‖s i‖) := by gcongr
    _ = max M 0 * C * ‖s i‖ := by ring
    _ < ‖X i ω‖ := hω

/-- `O_P(r)` with `r = o(s)` is `o_P(s)`. -/
theorem IsBigOP.trans_isLittleO (h : IsBigOP P l X r) (hrs : r =o[l] s) :
    IsLittleOP P l X s := by
  rw [isLittleOP_iff]
  intro ε hε δ hδ
  obtain ⟨M, hM⟩ := h δ hδ
  have hM1 : 0 < max M 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  filter_upwards [hM, hrs.def (show 0 < ε / max M 1 by positivity)] with i hi hri
  refine le_trans (measure_mono fun ω hω => ?_) hi
  simp only [Set.mem_ofPred_eq] at hω ⊢
  calc M * ‖r i‖ ≤ max M 1 * ‖r i‖ := by gcongr; exact le_max_left _ _
    _ ≤ max M 1 * (ε / max M 1 * ‖s i‖) := by gcongr
    _ = ε * ‖s i‖ := by field_simp
    _ < ‖X i ω‖ := hω

theorem IsLittleOP.trans_isLittleO (h : IsLittleOP P l X r) (hrs : r =o[l] s) :
    IsLittleOP P l X s :=
  h.isBigOP.trans_isLittleO hrs

/-- A deterministic `o(r)` sequence is `o_P(r)`. -/
theorem isLittleOP_of_isLittleO {f : ι → E} (h : f =o[l] r) :
    IsLittleOP P l (fun i _ => f i) r := by
  intro ε hε
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h.def hε] with i hi
  have he : {ω : Ω i | ε * ‖r i‖ < ‖f i‖} = ∅ :=
    Set.eq_empty_of_forall_notMem fun ω hω => (not_lt.mpr hi) hω
  rw [he, measure_empty]

/-- A deterministic `O(r)` sequence is `O_P(r)`. -/
theorem isBigOP_of_isBigO {f : ι → E} (h : f =O[l] r) :
    IsBigOP P l (fun i _ => f i) r := by
  obtain ⟨C, hC⟩ := h.bound
  intro δ hδ
  refine ⟨C, ?_⟩
  filter_upwards [hC] with i hi
  have he : {ω : Ω i | C * ‖r i‖ < ‖f i‖} = ∅ :=
    Set.eq_empty_of_forall_notMem fun ω hω => (not_lt.mpr hi) hω
  rw [he, measure_empty]
  exact zero_le

theorem isLittleOP_zero : IsLittleOP P l (fun _ _ => (0 : E)) r :=
  isLittleOP_of_isLittleO (f := fun _ => (0 : E)) (isLittleO_zero _ _)

/-! ### Products -/

/-- `o_P(r) · O_P(s) = o_P(r s)`, for any product-like `W` with `‖W‖ ≤ C ‖X‖ ‖Y‖`. -/
theorem IsLittleOP.of_norm_le_mul {Y : ∀ i, Ω i → F} {W : ∀ i, Ω i → G}
    (hX : IsLittleOP P l X r) (hY : IsBigOP P l Y s) (C : ℝ)
    (hW : ∀ᶠ i in l, ∀ ω, ‖W i ω‖ ≤ C * (‖X i ω‖ * ‖Y i ω‖)) :
    IsLittleOP P l W (r * s) := by
  rw [isLittleOP_iff] at hX ⊢
  intro ε hε δ hδ
  obtain ⟨M, hM⟩ := hY (δ / 2) (ENNReal.half_pos hδ.ne')
  have hM' : 0 < max M 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hC' : 0 < max C 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  filter_upwards [hM, hX (ε / (max C 1 * max M 1)) (by positivity) (δ / 2)
    (ENNReal.half_pos hδ.ne'), hW] with i h1 h2 h3
  refine (measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans
    ((add_le_add h1 h2).trans (ENNReal.add_halves δ).le))
  simp only [Set.mem_ofPred_eq, Set.mem_union, Pi.mul_apply, norm_mul] at hω ⊢
  by_contra hcon
  push Not at hcon
  obtain ⟨hy, hx⟩ := hcon
  have : ‖W i ω‖ ≤ ε * (‖r i‖ * ‖s i‖) :=
    calc ‖W i ω‖ ≤ C * (‖X i ω‖ * ‖Y i ω‖) := h3 ω
    _ ≤ max C 1 * (‖X i ω‖ * ‖Y i ω‖) := by gcongr; exact le_max_left _ _
    _ ≤ max C 1 * ((ε / (max C 1 * max M 1) * ‖r i‖) * (max M 1 * ‖s i‖)) := by
        gcongr
        exact hy.trans (by gcongr; exact le_max_left _ _)
    _ = ε * (‖r i‖ * ‖s i‖) := by field_simp
  linarith

/-- `O_P(r) · o_P(s) = o_P(r s)`. -/
theorem IsBigOP.of_norm_le_mul_isLittleOP {Y : ∀ i, Ω i → F} {W : ∀ i, Ω i → G}
    (hX : IsBigOP P l X r) (hY : IsLittleOP P l Y s) (C : ℝ)
    (hW : ∀ᶠ i in l, ∀ ω, ‖W i ω‖ ≤ C * (‖X i ω‖ * ‖Y i ω‖)) :
    IsLittleOP P l W (r * s) := by
  rw [mul_comm]
  exact hY.of_norm_le_mul hX C (hW.mono fun i hi ω => by rw [mul_comm ‖Y i ω‖]; exact hi ω)

/-- `O_P(r) · O_P(s) = O_P(r s)`. -/
theorem IsBigOP.of_norm_le_mul {Y : ∀ i, Ω i → F} {W : ∀ i, Ω i → G}
    (hX : IsBigOP P l X r) (hY : IsBigOP P l Y s) (C : ℝ)
    (hW : ∀ᶠ i in l, ∀ ω, ‖W i ω‖ ≤ C * (‖X i ω‖ * ‖Y i ω‖)) :
    IsBigOP P l W (r * s) := by
  intro δ hδ
  obtain ⟨M₁, h₁⟩ := hX (δ / 2) (ENNReal.half_pos hδ.ne')
  obtain ⟨M₂, h₂⟩ := hY (δ / 2) (ENNReal.half_pos hδ.ne')
  refine ⟨max C 1 * max M₁ 1 * max M₂ 1, ?_⟩
  filter_upwards [h₁, h₂, hW] with i hi₁ hi₂ hWi
  refine (measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans
    ((add_le_add hi₁ hi₂).trans (ENNReal.add_halves δ).le))
  simp only [Set.mem_ofPred_eq, Set.mem_union, Pi.mul_apply, norm_mul] at hω ⊢
  by_contra hcon
  push Not at hcon
  obtain ⟨hx, hy⟩ := hcon
  have : ‖W i ω‖ ≤ max C 1 * max M₁ 1 * max M₂ 1 * (‖r i‖ * ‖s i‖) :=
    calc ‖W i ω‖ ≤ C * (‖X i ω‖ * ‖Y i ω‖) := hWi ω
    _ ≤ max C 1 * (‖X i ω‖ * ‖Y i ω‖) := by gcongr; exact le_max_left _ _
    _ ≤ max C 1 * ((max M₁ 1 * ‖r i‖) * (max M₂ 1 * ‖s i‖)) := by
        gcongr
        · exact hx.trans (by gcongr; exact le_max_left _ _)
        · exact hy.trans (by gcongr; exact le_max_left _ _)
    _ = max C 1 * max M₁ 1 * max M₂ 1 * (‖r i‖ * ‖s i‖) := by ring
  linarith

section Bilin

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]
  [NormedSpace 𝕜 G] {Y : ∀ i, Ω i → F}

lemma norm_bilin_le (B : E →L[𝕜] F →L[𝕜] G) (x : E) (y : F) :
    ‖B x y‖ ≤ ‖B‖ * (‖x‖ * ‖y‖) := by
  rw [← mul_assoc]; exact B.le_opNorm₂ x y

theorem IsLittleOP.bilin (B : E →L[𝕜] F →L[𝕜] G) (hX : IsLittleOP P l X r)
    (hY : IsBigOP P l Y s) : IsLittleOP P l (fun i ω => B (X i ω) (Y i ω)) (r * s) :=
  hX.of_norm_le_mul hY ‖B‖ (Eventually.of_forall fun _ _ => norm_bilin_le B _ _)

theorem IsBigOP.bilin_isLittleOP (B : E →L[𝕜] F →L[𝕜] G) (hX : IsBigOP P l X r)
    (hY : IsLittleOP P l Y s) : IsLittleOP P l (fun i ω => B (X i ω) (Y i ω)) (r * s) :=
  hX.of_norm_le_mul_isLittleOP hY ‖B‖ (Eventually.of_forall fun _ _ => norm_bilin_le B _ _)

theorem IsBigOP.bilin (B : E →L[𝕜] F →L[𝕜] G) (hX : IsBigOP P l X r)
    (hY : IsBigOP P l Y s) : IsBigOP P l (fun i ω => B (X i ω) (Y i ω)) (r * s) :=
  hX.of_norm_le_mul hY ‖B‖ (Eventually.of_forall fun _ _ => norm_bilin_le B _ _)

end Bilin

section Smul

variable {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E] {A : ∀ i, Ω i → 𝕜}

theorem IsLittleOP.smul (hA : IsLittleOP P l A r) (hX : IsBigOP P l X s) :
    IsLittleOP P l (fun i ω => A i ω • X i ω) (r * s) :=
  hA.of_norm_le_mul hX 1 (Eventually.of_forall fun _ _ => by rw [one_mul]; exact norm_smul_le _ _)

theorem IsBigOP.smul_isLittleOP (hA : IsBigOP P l A r) (hX : IsLittleOP P l X s) :
    IsLittleOP P l (fun i ω => A i ω • X i ω) (r * s) :=
  hA.of_norm_le_mul_isLittleOP hX 1
    (Eventually.of_forall fun _ _ => by rw [one_mul]; exact norm_smul_le _ _)

theorem IsBigOP.smul (hA : IsBigOP P l A r) (hX : IsBigOP P l X s) :
    IsBigOP P l (fun i ω => A i ω • X i ω) (r * s) :=
  hA.of_norm_le_mul hX 1 (Eventually.of_forall fun _ _ => by rw [one_mul]; exact norm_smul_le _ _)

end Smul

/-! ### Convergence in probability -/

/-- Monotonicity in the threshold turns `≤` into `<`. -/
lemma tendstoInProb_iff_lt {X : ∀ i, Ω i → E} {c : E} :
    TendstoInProb P l X c ↔
      ∀ ε : ℝ, 0 < ε → Tendsto (fun i => P i {ω | ε < ‖X i ω - c‖}) l (𝓝 0) := by
  constructor
  · intro h ε hε
    exact tendsto_zero_of_eventually_le (h ε hε)
      (Eventually.of_forall fun i => measure_mono fun ω (hω : ε < _) => hω.le)
  · intro h ε hε
    exact tendsto_zero_of_eventually_le (h (ε / 2) (by positivity))
      (Eventually.of_forall fun i => measure_mono fun ω hω => by
        simp only [Set.mem_ofPred_eq] at hω ⊢; linarith)

theorem tendstoInProb_iff_isLittleOP {X : ∀ i, Ω i → E} {c : E} :
    TendstoInProb P l X c ↔ IsLittleOP P l (fun i ω => X i ω - c) 1 := by
  simp only [tendstoInProb_iff_lt, IsLittleOP, Pi.one_apply, norm_one, mul_one]

theorem tendstoInProb_zero_iff {X : ∀ i, Ω i → E} :
    TendstoInProb P l X 0 ↔ IsLittleOP P l X 1 := by
  simp only [tendstoInProb_iff_isLittleOP, sub_zero]

/-- Deterministic convergence implies convergence in probability. -/
theorem tendstoInProb_of_tendsto {f : ι → E} {c : E} (hf : Tendsto f l (𝓝 c)) :
    TendstoInProb P l (fun i _ => f i) c := by
  rw [tendstoInProb_iff_isLittleOP]
  have : (fun i => f i - c) =o[l] (1 : ι → ℝ) :=
    (isLittleO_one_iff ℝ).mpr (tendsto_sub_nhds_zero_iff.mpr hf)
  exact isLittleOP_of_isLittleO this

theorem tendstoInProb_const (c : E) : TendstoInProb P l (fun _ _ => c) c :=
  tendstoInProb_of_tendsto (f := fun _ => c) tendsto_const_nhds

theorem TendstoInProb.prodMk {X : ∀ i, Ω i → E} {Y : ∀ i, Ω i → F} {a : E} {b : F}
    (hX : TendstoInProb P l X a) (hY : TendstoInProb P l Y b) :
    TendstoInProb P l (fun i ω => (X i ω, Y i ω)) (a, b) := by
  intro ε hε
  have h := (hX ε hε).add (hY ε hε)
  rw [add_zero] at h
  refine tendsto_zero_of_eventually_le h (Eventually.of_forall fun i => ?_)
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  simp only [Set.mem_ofPred_eq, Set.mem_union, Prod.mk_sub_mk, Prod.norm_def] at hω ⊢
  exact le_max_iff.mp hω

/-- **Continuous mapping** for convergence in probability to a constant. -/
theorem TendstoInProb.continuousAt_comp {X : ∀ i, Ω i → E} {c : E}
    (hX : TendstoInProb P l X c) {g : E → F} (hg : ContinuousAt g c) :
    TendstoInProb P l (fun i ω => g (X i ω)) (g c) := by
  intro ε hε
  obtain ⟨η, hη, hgη⟩ := Metric.continuousAt_iff.mp hg ε hε
  refine tendsto_zero_of_eventually_le (hX η hη) (Eventually.of_forall fun i => ?_)
  refine measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra hcon
  push Not at hcon
  have := hgη (x := X i ω) (by rwa [dist_eq_norm])
  rw [dist_eq_norm] at this
  linarith

theorem TendstoInProb.add {X Y : ∀ i, Ω i → E} {a b : E}
    (hX : TendstoInProb P l X a) (hY : TendstoInProb P l Y b) :
    TendstoInProb P l (fun i ω => X i ω + Y i ω) (a + b) :=
  (hX.prodMk hY).continuousAt_comp (g := fun p : E × E => p.1 + p.2) (by fun_prop)

theorem TendstoInProb.sub {X Y : ∀ i, Ω i → E} {a b : E}
    (hX : TendstoInProb P l X a) (hY : TendstoInProb P l Y b) :
    TendstoInProb P l (fun i ω => X i ω - Y i ω) (a - b) :=
  (hX.prodMk hY).continuousAt_comp (g := fun p : E × E => p.1 - p.2) (by fun_prop)

theorem TendstoInProb.smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    {A : ∀ i, Ω i → 𝕜} {X : ∀ i, Ω i → E} {a : 𝕜} {c : E}
    (hA : TendstoInProb P l A a) (hX : TendstoInProb P l X c) :
    TendstoInProb P l (fun i ω => A i ω • X i ω) (a • c) :=
  (hA.prodMk hX).continuousAt_comp (g := fun p : 𝕜 × E => p.1 • p.2) (by fun_prop)

theorem TendstoInProb.bilin {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]
    [NormedSpace 𝕜 F] [NormedSpace 𝕜 G] (B : E →L[𝕜] F →L[𝕜] G)
    {X : ∀ i, Ω i → E} {Y : ∀ i, Ω i → F} {a : E} {b : F}
    (hX : TendstoInProb P l X a) (hY : TendstoInProb P l Y b) :
    TendstoInProb P l (fun i ω => B (X i ω) (Y i ω)) (B a b) :=
  (hX.prodMk hY).continuousAt_comp (g := fun p : E × F => B p.1 p.2)
    ((B.continuous₂.comp continuous_id).continuousAt)

/-- Convergence in probability to a constant implies `O_P(1)`. -/
theorem TendstoInProb.isBigOP {X : ∀ i, Ω i → E} {c : E} (hX : TendstoInProb P l X c) :
    IsBigOP P l X 1 := by
  have h1 : IsBigOP P l (fun i ω => X i ω - c) 1 := (tendstoInProb_iff_isLittleOP.mp hX).isBigOP
  have h2 : IsBigOP P l (fun _ _ => c) 1 :=
    isBigOP_of_isBigO (f := fun _ => c) (isBigO_const_const c one_ne_zero l)
  simpa using h1.add h2

end GaussianLean
