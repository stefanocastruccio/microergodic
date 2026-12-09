import Mathlib
import GaussianLean.Fourier.HilbertSchmidt
import GaussianLean.ComparisonOperator.Compression

/-!
# Fisher information of path observations II: point evaluation on the spectral space
(paper: proof of Theorem `thm:fisher`(b), items 1–2; the bound of
Skorokhod–Yadrenko 1973, Lemma §2)

Let `f` satisfy Assumption `ass:A`, `c(1+|ω|)^{-s} ≤ f ≤ C(1+|ω|)^{-s}`, let `μ = f dω` and let `Z` be continuous and
rapidly decreasing (in the paper `Z = (2π)^{-d} ζ̂` with `ζ ∈ C_c^∞`, `ζ = 1` on `U`). For `G` with `∫ f|G|² < ∞` put
`(G ⋆ Z)(ω) = ∫ G(ξ) Z(ω - ξ) dξ`.

* `fi_conv_bound` (**item 1**, Cauchy–Schwarz + Peetre): `|(G ⋆ Z)(ω)|² f(ω) ≤ C_D ∫ f |G|²` for every `ω`, with `C_D`
  independent of `G` and `ω`;
* `convEval μ Z ω : L²(μ; ℂ) →ₗ[ℝ] ℂ`, `x ↦ (x ⋆ Z)(ω)`, with `‖(x ⋆ Z)(ω)‖² ≤ (C_D/f(ω)) ‖x‖²` (`norm_convEval_sq_le`);
* `ae_eq_conv_of_mem_spectralSpace` (**the reproducing identity on the closure**): if `e_t ⋆ Z = e_t` for `t ∈ U`
  (i.e. `∫ e^{-i⟪η,t⟫} Z(η) dη = 1` on `U`), then every `x` in the spectral space `S = closure span{e_t : t ∈ U}`
  satisfies `x = x ⋆ Z` `μ`-a.e. (the paper: "the bound passes to the closure `𝒲`");
* `sum_norm_sq_le_two_mul` (**item 2**, real form): for a real-linear `φ : E → ℂ` with `‖φ x‖² ≤ K‖x‖²` and an
  orthonormal family `(b_i)` of a *real* inner product space, `∑_{i ∈ F} ‖φ b_i‖² ≤ 2K` (the factor 2 replaces the
  paper's complexification of `L²(D)`).
-/

open Real MeasureTheory Complex Finset Filter Topology
open scoped ComplexConjugate ENNReal InnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false

namespace GaussianLean

/-! ### Item 2, real form -/

section Bessel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Bessel for a real functional: `ψ(x)² ≤ K ‖x‖²` gives `∑_{i ∈ F} ψ(b_i)² ≤ K`. -/
theorem fi_sum_sq_le_of_real_functional {ι : Type*} {b : ι → E} (hb : Orthonormal ℝ b) (ψ : E →ₗ[ℝ] ℝ) {K : ℝ}
    (hK : 0 ≤ K) (hψ : ∀ x, ψ x ^ 2 ≤ K * ‖x‖ ^ 2) (F : Finset ι) : ∑ i ∈ F, ψ (b i) ^ 2 ≤ K := by
  set S := ∑ i ∈ F, ψ (b i) ^ 2
  set x : E := ∑ i ∈ F, ψ (b i) • b i
  have hS0 : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  have hψx : ψ x = S := by
    simp only [x, map_sum, map_smul, smul_eq_mul, S, sq]
  have hxx : ‖x‖ ^ 2 = S := by
    rw [← real_inner_self_eq_norm_sq]
    rw [show ⟪x, x⟫_ℝ = _ from hb.inner_sum (fun i => ψ (b i)) (fun i => ψ (b i)) F]
    simp only [conj_trivial, S, sq]
  have h := hψ x
  rw [hψx, hxx] at h
  rcases hS0.lt_or_eq with hS | hS
  · nlinarith
  · rw [← hS]; exact hK

/-- **Item 2 (real form).** A real-linear `φ : E → ℂ` with `‖φ x‖² ≤ K ‖x‖²` satisfies
`∑_{i ∈ F} ‖φ b_i‖² ≤ 2K` for every orthonormal family `(b_i)` of the real inner product space `E`. -/
theorem sum_norm_sq_le_two_mul {ι : Type*} {b : ι → E} (hb : Orthonormal ℝ b) (φ : E →ₗ[ℝ] ℂ) {K : ℝ}
    (hK : 0 ≤ K) (hφ : ∀ x, ‖φ x‖ ^ 2 ≤ K * ‖x‖ ^ 2) (F : Finset ι) :
    ∑ i ∈ F, ‖φ (b i)‖ ^ 2 ≤ 2 * K := by
  have hre := fi_sum_sq_le_of_real_functional hb (Complex.reLm.comp φ) hK (fun x => by
    refine le_trans ?_ (hφ x)
    simp only [LinearMap.comp_apply, Complex.reLm_coe]
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2) F
  have him := fi_sum_sq_le_of_real_functional hb (Complex.imLm.comp φ) hK (fun x => by
    refine le_trans ?_ (hφ x)
    simp only [LinearMap.comp_apply, Complex.imLm_coe]
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2) F
  simp only [LinearMap.comp_apply, Complex.reLm_coe, Complex.imLm_coe] at hre him
  calc ∑ i ∈ F, ‖φ (b i)‖ ^ 2 = ∑ i ∈ F, ((φ (b i)).re ^ 2 + (φ (b i)).im ^ 2) := by
        refine sum_congr rfl fun i _ => ?_
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
    _ = ∑ i ∈ F, (φ (b i)).re ^ 2 + ∑ i ∈ F, (φ (b i)).im ^ 2 := sum_add_distrib
    _ ≤ K + K := add_le_add hre him
    _ = 2 * K := by ring

end Bessel

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ### Item 1: the smoothing bound -/

/-- `(G ⋆ Z)(ω) = ∫ G(ξ) Z(ω - ξ) dξ`. -/
def convAt (Z G : V → ℂ) (ω : V) : ℂ := ∫ ξ, G ξ * Z (ω - ξ)

/-- **Item 1.** For `f` elliptic and `Z` continuous, rapidly decreasing, there is `C_D ≥ 0` such that for every `G`
with `∫ f|G|² < ∞` and every `ω`, `ξ ↦ G(ξ)Z(ω - ξ)` is integrable and `|(G ⋆ Z)(ω)|² f(ω) ≤ C_D ∫ f |G|²`. -/
theorem fi_conv_bound {f : V → ℝ} {c C s : ℝ} (hc : 0 < c)
    (hlow : ∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ f ω) (hup : ∀ ω, f ω ≤ C * (1 + ‖ω‖) ^ (-s))
    {Z : V → ℂ} (hZ : RapidDecay Z) (hZc : Continuous Z) :
    ∃ CD : ℝ, 0 ≤ CD ∧ ∀ G : V → ℂ, AEStronglyMeasurable G →
      Integrable (fun ξ => f ξ * ‖G ξ‖ ^ 2) → ∀ ω, Integrable (fun ξ => G ξ * Z (ω - ξ)) ∧
        ‖convAt Z G ω‖ ^ 2 * f ω ≤ CD * ∫ ξ, f ξ * ‖G ξ‖ ^ 2 := by
  have hfpos : ∀ x, 0 < f x := fun x =>
    lt_of_lt_of_le (mul_pos hc (rpow_pos_of_pos (by positivity) _)) (hlow x)
  have hC : 0 < C := by
    have h1 := (hlow 0).trans (hup 0)
    have hp : 0 < (1 + ‖(0 : V)‖) ^ (-s) := rpow_pos_of_pos (by positivity) _
    nlinarith
  set J := ∫ η : V, (1 + ‖η‖) ^ |s| * ‖Z η‖ ^ 2
  have hJ : 0 ≤ J := integral_nonneg fun η => by positivity
  have hJint := integrable_weight_normSq hZ hZc |s|
  refine ⟨(C / c) * J, by have := div_pos hC hc; positivity, fun G hGm hGint ω => ?_⟩
  set A := ∫ ξ, f ξ * ‖G ξ‖ ^ 2
  have hA : 0 ≤ A := integral_nonneg fun ξ => mul_nonneg (hfpos ξ).le (sq_nonneg _)
  have hfω := hfpos ω
  set B := (C / c) * J / f ω
  have hB : 0 ≤ B := by have := div_pos hC hc; positivity
  have hJint' : Integrable (fun ξ => (1 + ‖ω - ξ‖) ^ |s| * ‖Z (ω - ξ)‖ ^ 2) :=
    hJint.comp_sub_left ω
  have hJeq : ∫ ξ, (1 + ‖ω - ξ‖) ^ |s| * ‖Z (ω - ξ)‖ ^ 2 = J :=
    integral_sub_left_eq_self (fun η : V => (1 + ‖η‖) ^ |s| * ‖Z η‖ ^ 2) (μ := volume) ω
  have hpt : ∀ t : ℝ, 0 < t → ∀ ξ, ‖G ξ * Z (ω - ξ)‖ ≤ (t / 2) * (f ξ * ‖G ξ‖ ^ 2) +
      (1 / (2 * t)) * ((C / c) / f ω * ((1 + ‖ω - ξ‖) ^ |s| * ‖Z (ω - ξ)‖ ^ 2)) := by
    intro t ht ξ
    rw [norm_mul]
    have hfξ := hfpos ξ
    have hpl := peetre_lower_abs hc hlow hup ξ ω
    rw [norm_sub_rev] at hpl
    have hinv : 1 / f ξ ≤ (C / c) / f ω * (1 + ‖ω - ξ‖) ^ |s| := by
      have hw : 0 < (1 + ‖ω - ξ‖) ^ |s| := rpow_pos_of_pos (by positivity) _
      rw [rpow_neg (by positivity)] at hpl
      rw [div_le_iff₀ hfξ]
      have : c / C * ((1 + ‖ω - ξ‖) ^ |s|)⁻¹ * f ω * ((C / c) / f ω * (1 + ‖ω - ξ‖) ^ |s|) = 1 := by
        field_simp
      nlinarith [mul_le_mul_of_nonneg_right hpl
        (by positivity : (0:ℝ) ≤ (C / c) / f ω * (1 + ‖ω - ξ‖) ^ |s|)]
    set x := ‖G ξ‖
    set y := ‖Z (ω - ξ)‖
    have amgm : x * y ≤ (t / 2) * (f ξ * x ^ 2) + (1 / (2 * t)) * (y ^ 2 * (1 / f ξ)) := by
      have e : (t / 2) * (f ξ * x ^ 2) + (1 / (2 * t)) * (y ^ 2 * (1 / f ξ)) - x * y =
          (t * f ξ * x - y) ^ 2 / (2 * t * f ξ) := by field_simp; ring
      have : 0 ≤ (t * f ξ * x - y) ^ 2 / (2 * t * f ξ) := by positivity
      linarith
    calc x * y ≤ (t / 2) * (f ξ * x ^ 2) + (1 / (2 * t)) * (y ^ 2 * (1 / f ξ)) := amgm
      _ ≤ (t / 2) * (f ξ * x ^ 2) +
          (1 / (2 * t)) * (y ^ 2 * ((C / c) / f ω * (1 + ‖ω - ξ‖) ^ |s|)) := by
          gcongr
      _ = _ := by ring
  have hint : ∀ t : ℝ, Integrable (fun ξ => (t / 2) * (f ξ * ‖G ξ‖ ^ 2) +
      (1 / (2 * t)) * ((C / c) / f ω * ((1 + ‖ω - ξ‖) ^ |s| * ‖Z (ω - ξ)‖ ^ 2))) := fun t =>
    (hGint.const_mul _).add ((hJint'.const_mul _).const_mul _)
  have hmeas : AEStronglyMeasurable (fun ξ => G ξ * Z (ω - ξ)) :=
    hGm.mul (hZc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  refine ⟨(hint 1).mono' hmeas (Eventually.of_forall (hpt 1 one_pos)), ?_⟩
  have key : ∀ t : ℝ, 0 < t → ‖convAt Z G ω‖ ≤ t * A / 2 + B / (2 * t) := by
    intro t ht
    have := norm_integral_le_of_norm_le (hint t) (Eventually.of_forall (hpt t ht))
    rw [integral_add (hGint.const_mul _) ((hJint'.const_mul _).const_mul _), integral_const_mul,
      integral_const_mul, integral_const_mul, hJeq] at this
    calc ‖convAt Z G ω‖ ≤ _ := this
      _ = t * A / 2 + B / (2 * t) := by simp only [A, B]; field_simp
  have := sq_le_mul_of_forall_amgm (norm_nonneg _) hA hB key
  calc ‖convAt Z G ω‖ ^ 2 * f ω ≤ A * B * f ω := mul_le_mul_of_nonneg_right this hfω.le
    _ = (C / c) * J * A := by simp only [B]; field_simp

/-! ### Evaluation on `L²(f dω)` -/

section Eval

variable {f : V → ℝ} {c C s : ℝ} (hc : 0 < c)
  (hlow : ∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ f ω) (hup : ∀ ω, f ω ≤ C * (1 + ‖ω‖) ^ (-s))
  (hfm : Measurable f) [IsFiniteMeasure (spectralMeasure volume f)]

include hc hlow in
lemma fi_pos_of_lower (ω : V) : 0 < f ω :=
  lt_of_lt_of_le (mul_pos hc (rpow_pos_of_pos (by positivity) _)) (hlow ω)

include hc hlow hfm in
/-- Lebesgue measure is absolutely continuous with respect to `μ = f dω` (`f > 0`). -/
lemma fi_volume_ac : (volume : Measure V) ≪ spectralMeasure volume f :=
  withDensity_absolutelyContinuous' hfm.ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun ω => by simpa using fi_pos_of_lower hc hlow ω)

include hc hlow hfm in
lemma fi_aesm_volume (x : Lp ℂ 2 (spectralMeasure volume f)) :
    AEStronglyMeasurable (x : V → ℂ) volume :=
  (Lp.aestronglyMeasurable x).mono_ac (fi_volume_ac hc hlow hfm)

include hc hlow hfm in
/-- For `x ∈ L²(f dω)`, `f|x|²` is Lebesgue integrable with integral `‖x‖²`. -/
lemma fi_integrable_and_integral_eq (x : Lp ℂ 2 (spectralMeasure volume f)) :
    Integrable (fun ξ => f ξ * ‖(x : V → ℂ) ξ‖ ^ 2) ∧ ∫ ξ, f ξ * ‖(x : V → ℂ) ξ‖ ^ 2 = ‖x‖ ^ 2 := by
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω => (fi_pos_of_lower hc hlow ω).le
  have hi : Integrable (fun ξ => ‖(x : V → ℂ) ξ‖ ^ 2) (spectralMeasure volume f) :=
    (Lp.memLp x).integrable_norm_pow two_ne_zero
  have hi' := (integrable_withDensity_iff_integrable_smul₀
    (f := fun ω => (f ω).toNNReal) hfm.real_toNNReal.aemeasurable).1 hi
  refine ⟨hi'.congr (Eventually.of_forall fun ξ => ?_), ?_⟩
  · simp only [NNReal.smul_def, Real.coe_toNNReal _ (hf0 ξ), smul_eq_mul]
  · classical
    have hfi : Integrable f := by
      have : IsFiniteMeasure (volume.withDensity fun x : V => (((f x).toNNReal : NNReal) : ℝ≥0∞)) :=
        ‹IsFiniteMeasure (spectralMeasure volume f)›
      have := (integrable_withDensity_iff_integrable_smul₀ (f := fun ω => (f ω).toNNReal)
        hfm.real_toNNReal.aemeasurable (μ := volume) (g := fun _ : V => (1 : ℝ))).1 (integrable_const _)
      refine this.congr (Eventually.of_forall fun ξ => ?_)
      simp [NNReal.smul_def, Real.coe_toNNReal _ (hf0 ξ)]
    rw [norm_sq_eq_integral, integral_spectralMeasure hfi hf0]
    rfl

include hc hlow hup hfm in
/-- **Item 1 on `L²(f dω)`**: `‖(x ⋆ Z)(ω)‖² f(ω) ≤ C_D ‖x‖²`, and `ξ ↦ x(ξ)Z(ω - ξ)` is integrable. -/
theorem conv_bound_Lp {Z : V → ℂ} (hZ : RapidDecay Z) (hZc : Continuous Z) :
    ∃ CD : ℝ, 0 ≤ CD ∧ ∀ (x : Lp ℂ 2 (spectralMeasure volume f)) ω,
      Integrable (fun ξ => (x : V → ℂ) ξ * Z (ω - ξ)) ∧ ‖convAt Z x ω‖ ^ 2 * f ω ≤ CD * ‖x‖ ^ 2 := by
  obtain ⟨CD, hCD, h⟩ := fi_conv_bound hc hlow hup hZ hZc
  refine ⟨CD, hCD, fun x ω => ?_⟩
  obtain ⟨hi, he⟩ := fi_integrable_and_integral_eq hc hlow hfm x
  rw [← he]
  exact h x (fi_aesm_volume hc hlow hfm x) hi ω

variable (f) in
/-- The smoothing evaluation `x ↦ (x ⋆ Z)(ω)` as a real-linear map on `L²(f dω; ℂ)`
(defined for all `x`; it is additive as soon as the convolution integrals exist, see `convEval`). -/
def convEvalFun (Z : V → ℂ) (ω : V) (x : Lp ℂ 2 (spectralMeasure volume f)) : ℂ := convAt Z x ω

include hc hlow hup hfm in
lemma convEvalFun_add {Z : V → ℂ} (hZ : RapidDecay Z) (hZc : Continuous Z) (ω : V)
    (x y : Lp ℂ 2 (spectralMeasure volume f)) :
    convEvalFun f Z ω (x + y) = convEvalFun f Z ω x + convEvalFun f Z ω y := by
  obtain ⟨CD, -, h⟩ := conv_bound_Lp hc hlow hup hfm hZ hZc
  unfold convEvalFun convAt
  rw [← integral_add (h x ω).1 (h y ω).1]
  refine integral_congr_ae ?_
  filter_upwards [(fi_volume_ac hc hlow hfm).ae_le (Lp.coeFn_add x y)] with ξ hξ
  rw [hξ, Pi.add_apply, add_mul]

include hc hlow hfm in
lemma convEvalFun_smul {Z : V → ℂ} (ω : V) (r : ℝ) (x : Lp ℂ 2 (spectralMeasure volume f)) :
    convEvalFun f Z ω (r • x) = r • convEvalFun f Z ω x := by
  unfold convEvalFun convAt
  rw [← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [(fi_volume_ac hc hlow hfm).ae_le (Lp.coeFn_smul r x)] with ξ hξ
  rw [hξ, Pi.smul_apply, smul_mul_assoc]

/-- The smoothing evaluation `x ↦ (x ⋆ Z)(ω)`, a real-linear map `L²(f dω; ℂ) → ℂ`. -/
def convEval {Z : V → ℂ} (hZ : RapidDecay Z) (hZc : Continuous Z) (ω : V) :
    Lp ℂ 2 (spectralMeasure volume f) →ₗ[ℝ] ℂ where
  toFun := convEvalFun f Z ω
  map_add' := convEvalFun_add hc hlow hup hfm hZ hZc ω
  map_smul' := convEvalFun_smul hc hlow hfm ω

omit [IsFiniteMeasure (spectralMeasure volume f)] in
lemma convEval_apply {Z : V → ℂ} [IsFiniteMeasure (spectralMeasure volume f)] (hZ : RapidDecay Z)
    (hZc : Continuous Z) (ω : V) (x : Lp ℂ 2 (spectralMeasure volume f)) :
    convEval hc hlow hup hfm hZ hZc ω x = convAt Z x ω := rfl

include hc hlow hup hfm in
/-- `‖(x ⋆ Z)(ω)‖² ≤ (C_D / f(ω)) ‖x‖²`, with `C_D` independent of `x` and `ω`. -/
theorem norm_convEval_sq_le {Z : V → ℂ} (hZ : RapidDecay Z) (hZc : Continuous Z) :
    ∃ CD : ℝ, 0 ≤ CD ∧ ∀ ω (x : Lp ℂ 2 (spectralMeasure volume f)),
      ‖convEval hc hlow hup hfm hZ hZc ω x‖ ^ 2 ≤ CD / f ω * ‖x‖ ^ 2 := by
  obtain ⟨CD, hCD, h⟩ := conv_bound_Lp hc hlow hup hfm hZ hZc
  refine ⟨CD, hCD, fun ω x => ?_⟩
  have hfω := fi_pos_of_lower hc hlow ω
  rw [convEval_apply, div_mul_eq_mul_div, le_div_iff₀ hfω]
  exact (h x ω).2

/-! ### The reproducing identity on the spectral space -/

variable [DecidableEq V]

include hc hlow hup hfm in
/-- **The reproducing identity passes to the closure.** If `e_t ⋆ Z = e_t` for every `t ∈ U`, then every `x` in the
spectral space `closure span_ℝ{e_t : t ∈ U} ⊆ L²(f dω)` satisfies `x = x ⋆ Z` `μ`-almost everywhere. -/
theorem ae_eq_conv_of_mem_spectralSpace {Z : V → ℂ} (hZ : RapidDecay Z) (hZc : Continuous Z) {U : Set V}
    (hrep : ∀ t ∈ U, ∀ ω, convAt Z (spectralExp t) ω = spectralExp t ω)
    {x : Lp ℂ 2 (spectralMeasure volume f)} (hx : x ∈ spectralSpace (spectralMeasure volume f) U) :
    (x : V → ℂ) =ᵐ[spectralMeasure volume f] convAt Z x := by
  set μ := spectralMeasure volume f
  set L := convEval hc hlow hup hfm hZ hZc
  have hac := fi_volume_ac hc hlow hfm
  obtain ⟨CD, hCD, hbd⟩ := norm_convEval_sq_le hc hlow hup hfm hZ hZc
  -- the submodule of `x` with `x = x ⋆ Z` a.e.
  let M : Submodule ℝ (Lp ℂ 2 μ) :=
    { carrier := {x | (x : V → ℂ) =ᵐ[μ] fun ω => L ω x}
      add_mem' := by
        intro x y hx hy
        simp only [Set.mem_ofPred_eq] at hx hy ⊢
        filter_upwards [hx, hy, Lp.coeFn_add x y] with ω h1 h2 h3
        rw [h3, Pi.add_apply, h1, h2, map_add]
      zero_mem' := by
        simp only [Set.mem_ofPred_eq]
        filter_upwards [Lp.coeFn_zero ℂ 2 μ] with ω h
        rw [h, map_zero]; rfl
      smul_mem' := by
        intro r x hx
        simp only [Set.mem_ofPred_eq] at hx ⊢
        filter_upwards [hx, Lp.coeFn_smul r x] with ω h1 h2
        rw [h2, Pi.smul_apply, h1, map_smul] }
  -- `M` is closed
  have hclosed : IsClosed (M : Set (Lp ℂ 2 μ)) := by
    refine IsSeqClosed.isClosed fun xs y hxs hlim => ?_
    have hm := tendstoInMeasure_of_tendsto_Lp hlim
    obtain ⟨ns, hns, hae⟩ := hm.exists_seq_tendsto_ae
    have hall : ∀ᵐ ω ∂μ, ∀ n, (xs n : V → ℂ) ω = L ω (xs n) := ae_all_iff.2 fun n => hxs n
    show (y : V → ℂ) =ᵐ[μ] fun ω => L ω y
    filter_upwards [hae, hall] with ω h1 h2
    have hL : Tendsto (fun i => L ω (xs (ns i))) atTop (𝓝 (L ω y)) := by
      have hfω := fi_pos_of_lower hc hlow ω
      have hy : Tendsto (fun i => xs (ns i)) atTop (𝓝 y) :=
        hlim.comp hns.tendsto_atTop
      rw [tendsto_iff_norm_sub_tendsto_zero] at hy ⊢
      have hsq : Tendsto (fun i => Real.sqrt (CD / f ω) * ‖xs (ns i) - y‖) atTop (𝓝 0) := by
        simpa using hy.const_mul (Real.sqrt (CD / f ω))
      refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) hsq
      rw [← map_sub]
      have h := hbd ω (xs (ns i) - y)
      rw [← Real.sqrt_le_sqrt_iff (by positivity), Real.sqrt_sq (norm_nonneg _),
        Real.sqrt_mul (by have := hfω; positivity), Real.sqrt_sq (norm_nonneg _)] at h
      exact h
    refine tendsto_nhds_unique h1 ?_
    simp_rw [h2]
    exact hL
  -- generators
  have hgen : Submodule.span ℝ (Set.range fun t : U => spectralVec μ t) ≤ M := by
    rw [Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    show (spectralVec μ t : V → ℂ) =ᵐ[μ] fun ω => L ω (spectralVec μ t)
    filter_upwards [spectralVec_ae μ t] with ω hω
    rw [hω, convEval_apply, ← hrep t t.2 ω]
    refine integral_congr_ae ?_
    filter_upwards [hac.ae_le (spectralVec_ae μ t)] with ξ hξ
    rw [hξ]
  exact Submodule.topologicalClosure_minimal _ hgen hclosed hx

end Eval

end GaussianLean
