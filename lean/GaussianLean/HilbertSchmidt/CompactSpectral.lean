import Mathlib

/-!
# Spectral theorem for compact self-adjoint operators (Hilbert basis of eigenvectors)

Mathlib proves that the eigenspaces of a compact symmetric operator `T` on a Hilbert space have trivial orthogonal
complement (`ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot`) and that the eigenspaces of nonzero
eigenvalues are finite-dimensional. We package this as the usual diagonal form:

* `exists_hilbertBasis_eigenvectors`: there is a Hilbert basis `(b_i)` of `E` and real numbers `μ_i` with
  `T b_i = μ_i b_i` (each eigenvalue repeated according to multiplicity, the kernel included);
* `finite_setOf_le_abs_of_eigen`, `tendsto_cofinite_of_eigen`, `countable_support_of_eigen`: for compact `T`,
  only finitely many `|μ_i| ≥ ε`, so `μ_i → 0` along the cofinite filter and only countably many `μ_i ≠ 0`.

No separability is needed. Works over `ℝ` and `ℂ` (`RCLike 𝕜`).
-/

namespace GaussianLean

open scoped InnerProductSpace ENNReal
open Module End Filter Topology Submodule

universe u v

variable {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

local notation "⟪" x ", " y "⟫" => @inner 𝕜 _ _ x y

theorem isClosed_eigenspace (T : E →L[𝕜] E) (μ : 𝕜) :
    IsClosed (eigenspace (T : Module.End 𝕜 E) μ : Set E) := by
  have : (eigenspace (T : Module.End 𝕜 E) μ : Set E) = {x | T x = μ • x} := by
    ext x; simp
  rw [this]
  exact isClosed_eq T.continuous (continuous_const_smul μ)

variable [CompleteSpace E]

/-- **Spectral theorem for compact self-adjoint operators**: a Hilbert basis of eigenvectors with real
eigenvalues. -/
theorem exists_hilbertBasis_eigenvectors (T : E →L[𝕜] E) (hT : IsCompactOperator T)
    (hTs : (T : E →ₗ[𝕜] E).IsSymmetric) :
    ∃ (ι : Type (max u v)) (b : HilbertBasis ι 𝕜 E) (μ : ι → ℝ), ∀ i, T (b i) = (μ i : 𝕜) • b i := by
  classical
  set V : 𝕜 → Submodule 𝕜 E := fun μ => eigenspace (T : Module.End 𝕜 E) μ with hV
  have hc : ∀ μ, CompleteSpace (V μ) := fun μ => by
    have : IsClosed (V μ : Set E) := isClosed_eigenspace T μ
    exact IsClosed.completeSpace_coe
  choose w bw _ using fun μ => by haveI := hc μ; exact exists_hilbertBasis 𝕜 (V μ)
  let v : (Σ μ : 𝕜, w μ) → E := fun a => (bw a.1 a.2 : E)
  have hon : Orthonormal 𝕜 v :=
    hTs.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal (fun μ => (bw μ).orthonormal)
  have hsp : (span 𝕜 (Set.range v))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hx' : x ∈ (⨆ μ, V μ)ᗮ := by
      rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf]
      intro μ
      rw [Submodule.mem_orthogonal]
      intro u hu
      have hs := ((bw μ).hasSum_repr ⟨u, hu⟩).mapL ((innerSL 𝕜 x).comp (V μ).subtypeL)
      have hz : ∀ j, ((innerSL 𝕜 x).comp (V μ).subtypeL) ((bw μ).repr ⟨u, hu⟩ j • bw μ j) = 0 := by
        intro j
        have h0 : ⟪(bw μ j : E), x⟫ = 0 :=
          (Submodule.mem_orthogonal _ _).mp hx _ (subset_span ⟨⟨μ, j⟩, rfl⟩)
        simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, innerSL_apply_apply,
          Submodule.coe_smul, inner_smul_right]
        rw [← inner_conj_symm, h0]; simp
      simp only [hz] at hs
      have h1 : ⟪x, u⟫ = 0 := by
        have := hs.unique hasSum_zero
        simpa using this
      rw [← inner_conj_symm, h1]; simp
    have hbot := ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hT hTs
    rw [hbot] at hx'
    simpa using hx'
  refine ⟨_, HilbertBasis.mkOfOrthogonalEqBot hon hsp, fun a => RCLike.re a.1, fun a => ?_⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  have hmem : v a ∈ V a.1 := (bw a.1 a.2).2
  have heig : T (v a) = a.1 • v a := mem_eigenspace_iff.mp hmem
  have hne : v a ≠ 0 := by
    intro h; have := hon.1 a; rw [h, norm_zero] at this; exact zero_ne_one this
  have hreal : (RCLike.re a.1 : 𝕜) = a.1 :=
    RCLike.conj_eq_iff_re.mp (hTs.conj_eigenvalue_eq_self (hasEigenvalue_of_hasEigenvector ⟨hmem, hne⟩))
  rw [hreal]; exact heig

variable {ι : Type*} (T : E →L[𝕜] E) (b : HilbertBasis ι 𝕜 E) (μ : ι → ℝ)

omit [CompleteSpace E] in
private lemma norm_le_norm_sub_of_inner_eq_zero {u v : E} (h : ⟪u, v⟫ = 0) : ‖u‖ ≤ ‖u - v‖ := by
  have := norm_sub_sq (𝕜 := 𝕜) u v
  rw [h, map_zero, mul_zero, sub_zero] at this
  have h2 : ‖u‖ ^ 2 ≤ ‖u - v‖ ^ 2 := by rw [this]; nlinarith [sq_nonneg ‖v‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2

omit [CompleteSpace E] in
/-- For a compact operator diagonal in a Hilbert basis, only finitely many eigenvalues satisfy `|μ_i| ≥ ε`. -/
theorem finite_setOf_le_abs_of_eigen (hT : IsCompactOperator T) (hb : ∀ i, T (b i) = (μ i : 𝕜) • b i)
    {ε : ℝ} (hε : 0 < ε) : {i | ε ≤ |μ i|}.Finite := by
  by_contra hinf
  set S := {i | ε ≤ |μ i|}
  let f : ℕ ↪ S := Set.Infinite.natEmbedding S hinf
  obtain ⟨K, hK, hKsub⟩ := hT.image_closedBall_subset_compact 1
  have hmem : ∀ n, T (b (f n)) ∈ K := fun n =>
    hKsub ⟨b (f n), by simp [b.orthonormal.1], rfl⟩
  obtain ⟨a, -, φ, hφ, hlim⟩ := hK.tendsto_subseq hmem
  have hsep : ∀ i j, i ≠ j → |μ i| ≤ ‖T (b i) - T (b j)‖ := by
    intro i j hij
    have hu : ‖T (b i)‖ = |μ i| := by
      rw [hb, norm_smul, b.orthonormal.1 i, mul_one, RCLike.norm_ofReal]
    rw [← hu]
    refine norm_le_norm_sub_of_inner_eq_zero (𝕜 := 𝕜) ?_
    rw [hb, hb, inner_smul_left, inner_smul_right, b.orthonormal.2 hij]
    simp
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (by linarith)
  have h1 := hN N le_rfl
  have h2 := hN (N + 1) (by omega)
  have hne : ((f (φ N) : S) : ι) ≠ f (φ (N + 1)) := by
    intro h
    have := hφ.injective (f.injective (Subtype.ext h))
    omega
  have h3 := hsep _ _ hne
  have h4 : ε ≤ |μ (f (φ N))| := (f (φ N)).2
  simp only [Function.comp_apply] at h1 h2
  have h5 : ‖T (b (f (φ N))) - T (b (f (φ (N + 1))))‖ < ε := by
    rw [← dist_eq_norm]
    calc _ ≤ dist (T (b (f (φ N)))) a + dist a (T (b (f (φ (N + 1))))) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := by rw [dist_comm a]; exact add_lt_add h1 h2
      _ = ε := by ring
  linarith

omit [CompleteSpace E] in
/-- **Eigenvalues of a compact operator tend to zero** (along the cofinite filter). -/
theorem tendsto_cofinite_of_eigen (hT : IsCompactOperator T) (hb : ∀ i, T (b i) = (μ i : 𝕜) • b i) :
    Tendsto μ cofinite (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [eventually_cofinite]
  refine (finite_setOf_le_abs_of_eigen T b μ hT hb hε).subset fun i hi => ?_
  simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, not_lt] at hi ⊢
  exact hi

omit [CompleteSpace E] in
/-- Only countably many eigenvalues of a compact operator are nonzero. -/
theorem countable_support_of_eigen (hT : IsCompactOperator T) (hb : ∀ i, T (b i) = (μ i : 𝕜) • b i) :
    {i | μ i ≠ 0}.Countable := by
  have : {i | μ i ≠ 0} = ⋃ n : ℕ, {i | 1 / ((n : ℝ) + 1) ≤ |μ i|} := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hi
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.mpr hi)
      exact ⟨n, hn.le⟩
    · rintro ⟨n, hn⟩ h
      rw [h, abs_zero] at hn
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  rw [this]
  exact Set.countable_iUnion fun n =>
    (finite_setOf_le_abs_of_eigen T b μ hT hb (by positivity)).countable

end GaussianLean
