import Mathlib

/-!
# Multiplication operators on `L²(μ; ℂ)` and compressions

`L²(μ; ℂ)` is viewed as a **real** Hilbert space (real inner product `⟪g, h⟫ = ∫ Re(conj(g) h) dμ`), as for the
spectral spaces of `GaussianLean/GaussianFields/SpectralIsometry.lean`.

* `mulOp μ hρ hB`: multiplication `g ↦ ρ g` by an a.e. strongly measurable real function `ρ` with `|ρ| ≤ B` a.e.,
  a bounded real-linear operator with `‖ρ g‖ ≤ B ‖g‖` (`norm_mulOp_apply_le`); `mulOp_ae` (pointwise formula),
  `inner_mulOp_left`: `⟪ρ g, h⟫ = ∫ ρ ⟪g, h⟫ dμ`, `mulOp_sub_one`: `M_ρ - I = M_{ρ - 1}`.
* `compression K A = P_K ∘ A ∘ ι_K : K →L[ℝ] K` for a closed subspace `K` with orthogonal projection `P_K`;
  `inner_compression`: `⟪P_K A g, h⟫ = ⟪A g, h⟫` for `g, h ∈ K`; `compression_one`, `compression_sub`.
-/

namespace GaussianLean

open MeasureTheory
open scoped InnerProductSpace

section MulOp

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) {ρ : α → ℝ} (hρ : AEStronglyMeasurable ρ μ)
  {B : ℝ} (hB : ∀ᵐ ω ∂μ, |ρ ω| ≤ B)

include hρ hB in
lemma memLp_smul_of_bound (g : Lp ℂ 2 μ) : MemLp (fun ω => ρ ω • g ω) 2 μ := by
  refine MemLp.of_le_mul (c := B) (Lp.memLp g) (hρ.smul (Lp.aestronglyMeasurable g)) ?_
  filter_upwards [hB] with ω h
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

/-- The underlying linear map of the multiplication operator. -/
noncomputable def mulOpₗ : Lp ℂ 2 μ →ₗ[ℝ] Lp ℂ 2 μ where
  toFun g := (memLp_smul_of_bound μ hρ hB g).toLp _
  map_add' g h := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_smul_of_bound μ hρ hB (g + h)),
      MemLp.coeFn_toLp (memLp_smul_of_bound μ hρ hB g), MemLp.coeFn_toLp (memLp_smul_of_bound μ hρ hB h),
      Lp.coeFn_add g h, Lp.coeFn_add ((memLp_smul_of_bound μ hρ hB g).toLp _)
        ((memLp_smul_of_bound μ hρ hB h).toLp _)] with ω h1 h2 h3 h4 h5
    rw [h5, Pi.add_apply, h1, h2, h3, h4, Pi.add_apply, smul_add]
  map_smul' c g := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_smul_of_bound μ hρ hB (c • g)),
      MemLp.coeFn_toLp (memLp_smul_of_bound μ hρ hB g), Lp.coeFn_smul c g,
      Lp.coeFn_smul c ((memLp_smul_of_bound μ hρ hB g).toLp _)] with ω h1 h2 h3 h4
    rw [RingHom.id_apply, h4, Pi.smul_apply, h1, h2, h3, Pi.smul_apply, smul_comm]

lemma mulOpₗ_ae (g : Lp ℂ 2 μ) : (mulOpₗ μ hρ hB g : α → ℂ) =ᵐ[μ] fun ω => ρ ω • g ω :=
  MemLp.coeFn_toLp (memLp_smul_of_bound μ hρ hB g)

/-- **Multiplication by `ρ`** on `L²(μ; ℂ)` (real-linear, bounded by `B`). -/
noncomputable def mulOp : Lp ℂ 2 μ →L[ℝ] Lp ℂ 2 μ :=
  (mulOpₗ μ hρ hB).mkContinuous B fun g => Lp.norm_le_mul_norm_of_ae_le_mul (by
    filter_upwards [mulOpₗ_ae μ hρ hB g, hB] with ω h1 h2
    rw [h1, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _))

theorem mulOp_ae (g : Lp ℂ 2 μ) : (mulOp μ hρ hB g : α → ℂ) =ᵐ[μ] fun ω => ρ ω • g ω :=
  mulOpₗ_ae μ hρ hB g

/-- `⟪ρ g, h⟫_{L²(μ)} = ∫ ρ ⟪g, h⟫ dμ = ∫ ρ Re(conj(g) h) dμ`. -/
theorem inner_mulOp_left (g h : Lp ℂ 2 μ) :
    ⟪mulOp μ hρ hB g, h⟫_ℝ = ∫ ω, ρ ω * ⟪g ω, h ω⟫_ℝ ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mulOp_ae μ hρ hB g] with ω h1
  rw [h1, real_inner_smul_left]

/-- `M_ρ - I = M_{ρ - 1}`. -/
theorem mulOp_sub_one {B' : ℝ} (hB' : ∀ᵐ ω ∂μ, |ρ ω - 1| ≤ B') :
    mulOp μ hρ hB - 1 = mulOp μ (hρ.sub aestronglyMeasurable_const) hB' := by
  ext1 g
  refine Lp.ext ?_
  filter_upwards [mulOp_ae μ hρ hB g, mulOp_ae μ (hρ.sub aestronglyMeasurable_const) hB' g,
    Lp.coeFn_sub (mulOp μ hρ hB g) g] with ω h1 h2 h3
  have e : (mulOp μ hρ hB - 1) g = mulOp μ hρ hB g - g := rfl
  rw [e, h3, Pi.sub_apply, h1, h2, Pi.sub_apply, sub_smul, one_smul]

end MulOp

section Compression

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (K : Submodule ℝ F)
  [K.HasOrthogonalProjection]

/-- The **compression** `P_K A|_K` of an operator `A` to a closed subspace `K`. -/
noncomputable def compression (A : F →L[ℝ] F) : K →L[ℝ] K :=
  K.orthogonalProjectionOnto ∘L A ∘L K.subtypeL

theorem compression_apply (A : F →L[ℝ] F) (g : K) :
    compression K A g = K.orthogonalProjectionOnto (A g) := rfl

/-- `⟪P_K A g, h⟫ = ⟪A g, h⟫` for `g, h ∈ K`. -/
theorem inner_compression (A : F →L[ℝ] F) (g h : K) :
    ⟪compression K A g, h⟫_ℝ = ⟪A g, (h : F)⟫_ℝ := by
  rw [compression_apply, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]

theorem compression_one : compression K (1 : F →L[ℝ] F) = 1 := by
  ext1 g
  simp [compression_apply, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

theorem compression_sub (A A' : F →L[ℝ] F) :
    compression K (A - A') = compression K A - compression K A' := by
  ext1 g
  simp [compression_apply]

end Compression

end GaussianLean
