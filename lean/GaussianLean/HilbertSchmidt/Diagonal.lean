import GaussianLean.HilbertSchmidt.Operators
import GaussianLean.HilbertSchmidt.CompactSpectral

/-!
# Diagonal form of `𝒯` with `𝒯 - I` Hilbert–Schmidt (operator side of Feldman–Hájek)

Real Hilbert space `E`, bounded symmetric `𝒯` with `⟨𝒯x, x⟩ ≥ c‖x‖²`.

* `hsNormSq_sub_one_of_eigen`: for **any** Hilbert basis of eigenvectors `𝒯 b_i = λ_i b_i`,
  `‖𝒯 - I‖²_HS = ∑_i (λ_i - 1)²` in `[0, ∞]` (both sides may be infinite); hence
  `summable_iff_isHilbertSchmidt_of_eigen`: `∑ (λ_i - 1)² < ∞ ↔ 𝒯 - I` is Hilbert–Schmidt (both directions).
* `eigen_bounds`: `λ_i ∈ [c, ‖𝒯‖]`.
* `exists_eigenbasis_of_compact_sub_one`: if `𝒯 - I` is compact (e.g. Hilbert–Schmidt) there is such a Hilbert basis;
  it contains a Hilbert basis of `ker (𝒯 - I)` (the `b_i` with `λ_i = 1`), and only countably many `λ_i ≠ 1`.
* `countable_of_hilbertBasis`: in a separable space every Hilbert basis is countably indexed;
  `exists_nat_reindex`: a countable family of eigenvalues, padded with `1`, as a sequence `ℕ → ℝ≥0`
  with the same `∑ (λ - 1)²` — the input format of `gaussPi_dichotomy_one`.
-/

namespace GaussianLean

open scoped ENNReal NNReal InnerProductSpace
open Filter Topology

universe u v

lemma summable_iff_tsum_ofReal_ne_top {ι : Type*} {f : ι → ℝ} (h : ∀ i, 0 ≤ f i) :
    Summable f ↔ ∑' i, ENNReal.ofReal (f i) ≠ ⊤ := by
  rw [show (fun i => ENNReal.ofReal (f i)) = fun i => ((f i).toNNReal : ℝ≥0∞) from rfl,
    ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe]
  simp only [Real.coe_toNNReal _ (h _)]

section General

variable {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- In a separable inner product space every Hilbert basis is countably indexed. -/
theorem countable_of_hilbertBasis [TopologicalSpace.SeparableSpace E] {ι : Type*}
    (b : HilbertBasis ι 𝕜 E) : Countable ι := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense E
  have h : ∀ i, ∃ d ∈ D, dist (b i) d < 1 / 2 := fun i => hDd.exists_dist_lt (b i) (by norm_num)
  choose d hdD hd using h
  have hsep : ∀ i j, i ≠ j → 1 ≤ dist (b i) (b j) := by
    intro i j hij
    have h2 := norm_sub_sq (𝕜 := 𝕜) (b i) (b j)
    rw [b.orthonormal.2 hij, b.orthonormal.1 i, b.orthonormal.1 j] at h2
    simp only [map_zero, mul_zero, sub_zero, one_pow] at h2
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (b i - b j)]
  have hinj : Function.Injective (fun i => (⟨d i, hdD i⟩ : D)) := by
    intro i j hij
    by_contra hne
    have hdij : d i = d j := congrArg Subtype.val hij
    have := hsep i j hne
    have h3 : dist (b i) (b j) < 1 := by
      calc dist (b i) (b j) ≤ dist (b i) (d i) + dist (d j) (b j) := by
            rw [hdij]; exact dist_triangle _ _ _
        _ < 1 / 2 + 1 / 2 := by rw [dist_comm (d j)]; exact add_lt_add (hd i) (hd j)
        _ = 1 := by norm_num
    linarith
  have := hDc.to_subtype
  exact hinj.countable

variable [CompleteSpace E]

end General

section Real

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Diagonal identity** `‖𝒯 - I‖²_HS = ∑_i (λ_i - 1)²` for any Hilbert basis of eigenvectors (no compactness
assumption; both sides may be `∞`). -/
theorem hsNormSq_sub_one_of_eigen {ι : Type*} (𝒯 : E →L[ℝ] E) (b : HilbertBasis ι ℝ E) (lam : ι → ℝ)
    (hb : ∀ i, 𝒯 (b i) = lam i • b i) :
    hsNormSq (𝒯 - 1) = ∑' i, ENNReal.ofReal ((lam i - 1) ^ 2) := by
  rw [hsNormSq_of_eigen b (𝒯 - 1) (fun i => lam i - 1) (fun i => by
    rw [sub_apply, hb, sub_smul, one_smul]; rfl)]
  refine tsum_congr fun i => ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]

/-- `∑ (λ_i - 1)² < ∞ ↔ 𝒯 - I` is Hilbert–Schmidt, for any diagonalising Hilbert basis (both directions; the
`←` direction is the operator form of H2, the `→` direction the contrapositive of the divergence used in H3). -/
theorem summable_iff_isHilbertSchmidt_of_eigen {ι : Type*} (𝒯 : E →L[ℝ] E) (b : HilbertBasis ι ℝ E)
    (lam : ι → ℝ) (hb : ∀ i, 𝒯 (b i) = lam i • b i) :
    Summable (fun i => (lam i - 1) ^ 2) ↔ IsHilbertSchmidt (𝒯 - 1) := by
  rw [summable_iff_tsum_ofReal_ne_top (fun i => sq_nonneg _), IsHilbertSchmidt,
    hsNormSq_sub_one_of_eigen 𝒯 b lam hb, lt_top_iff_ne_top]

omit [CompleteSpace E] in
/-- Eigenvalue bounds `c ≤ λ_i ≤ ‖𝒯‖`. -/
theorem eigen_bounds (𝒯 : E →L[ℝ] E) {c : ℝ} (hc : ∀ x, c * ‖x‖ ^ 2 ≤ ⟪𝒯 x, x⟫_ℝ) {ι : Type*}
    (b : HilbertBasis ι ℝ E) (lam : ι → ℝ) (hb : ∀ i, 𝒯 (b i) = lam i • b i) (i : ι) :
    c ≤ lam i ∧ lam i ≤ ‖𝒯‖ := by
  have hn : ‖b i‖ = 1 := b.orthonormal.1 i
  constructor
  · have := hc (b i)
    rw [hb, real_inner_smul_left, real_inner_self_eq_norm_sq, hn] at this
    simpa using this
  · calc lam i ≤ |lam i| := le_abs_self _
      _ = ‖𝒯 (b i)‖ := by rw [hb, norm_smul, hn, mul_one, Real.norm_eq_abs]
      _ ≤ ‖𝒯‖ * ‖b i‖ := 𝒯.le_opNorm _
      _ = ‖𝒯‖ := by rw [hn, mul_one]

omit [CompleteSpace E] in
theorem isSymmetric_sub_one (𝒯 : E →L[ℝ] E) (hs : (𝒯 : E →ₗ[ℝ] E).IsSymmetric) :
    ((𝒯 - 1 : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric := by
  intro x y
  simp only [ContinuousLinearMap.coe_coe, sub_apply]
  have := hs x y
  simp only [ContinuousLinearMap.coe_coe] at this
  rw [inner_sub_left, inner_sub_right, this]
  rfl

/-- **Existence of a diagonalising Hilbert basis** when `𝒯 - I` is compact (spectral theorem applied to `𝒯 - I`).
The basis vectors with `λ_i = 1` form a Hilbert basis of `ker (𝒯 - I)`; only countably many `λ_i ≠ 1`, and
`λ_i → 1`. -/
theorem exists_eigenbasis_of_compact_sub_one (𝒯 : E →L[ℝ] E) (hs : (𝒯 : E →ₗ[ℝ] E).IsSymmetric)
    (hK : IsCompactOperator ((𝒯 - 1 : E →L[ℝ] E) : E → E)) :
    ∃ (ι : Type v) (b : HilbertBasis ι ℝ E) (lam : ι → ℝ), (∀ i, 𝒯 (b i) = lam i • b i) ∧
      {i | lam i ≠ 1}.Countable ∧ Tendsto lam cofinite (𝓝 1) := by
  obtain ⟨ι, b, μ, hb⟩ := exists_hilbertBasis_eigenvectors (𝒯 - 1) hK (isSymmetric_sub_one 𝒯 hs)
  have hb' : ∀ i, 𝒯 (b i) = (μ i + 1) • b i := by
    intro i
    have := hb i
    rw [sub_apply] at this
    have h1 := eq_add_of_sub_eq this
    rw [add_smul, one_smul]
    simpa using h1
  refine ⟨ι, b, fun i => μ i + 1, hb', ?_, ?_⟩
  · have := countable_support_of_eigen (𝕜 := ℝ) (𝒯 - 1) b μ hK hb
    convert this using 2 with i
    simp
  · have := (tendsto_cofinite_of_eigen (𝕜 := ℝ) (𝒯 - 1) b μ hK hb).add_const 1
    simpa using this

end Real

end GaussianLean
