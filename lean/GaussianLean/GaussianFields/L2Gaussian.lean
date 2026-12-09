import Mathlib

/-!
# `L²`-limits of centered Gaussian variables are centered Gaussian (abstract part of B.5)

On a probability space `(Ω, P)`, call `X ∈ L²(P)` *centered Gaussian* if its law is `N(0, ‖X‖²)`
(`IsCenteredGaussianL2`). We prove:
* `isClosed_isCenteredGaussianL2`: this set is closed in `L²(P)` (characteristic functions pass to the limit by
  dominated convergence along an a.e. convergent subsequence; variances converge with the norms);
* `isCenteredGaussianL2_of_hasGaussianLaw`: a Gaussian `X ∈ L²` with mean `0` is centered Gaussian;
* `hasGaussianLaw_pi_of_forall_mem`: if every element of a submodule `S ⊆ L²(P)` is centered Gaussian, then so is
  every element of its closure, and every finite family in the closure is *jointly* Gaussian, with
  `cov[Z_j, Z_k] = ⟪Z_j, Z_k⟫_{L²(P)}` (`covariance_eq_inner_of_mem`).
-/

open MeasureTheory ProbabilityTheory Filter Topology Complex
open scoped InnerProductSpace ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GaussianLean

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- `X ∈ L²(P)` has law `N(0, ‖X‖²)`. -/
def IsCenteredGaussianL2 (X : Lp ℝ 2 P) : Prop := P.map X = gaussianReal 0 (‖X‖ ^ 2).toNNReal

lemma aemeasurable_Lp (X : Lp ℝ 2 P) : AEMeasurable X P := (Lp.aestronglyMeasurable X).aemeasurable

lemma charFun_map_Lp (X : Lp ℝ 2 P) (t : ℝ) :
    charFun (P.map X) t = ∫ ω, cexp (t * X ω * I) ∂P := by
  rw [charFun_apply_real, integral_map (aemeasurable_Lp X) (by fun_prop)]

/-- The centered Gaussian elements form a closed subset of `L²(P)`. -/
theorem isClosed_isCenteredGaussianL2 : IsClosed {X : Lp ℝ 2 P | IsCenteredGaussianL2 X} := by
  refine IsSeqClosed.isClosed fun X Y hX hlim => ?_
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have hmapX : ∀ n, IsProbabilityMeasure (P.map (X n)) := fun n =>
    (Measure.isProbabilityMeasure_map_iff (aemeasurable_Lp _)).2 inferInstance
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff (aemeasurable_Lp _)).2 inferInstance
  show P.map Y = _
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have h1 : Tendsto (fun i => charFun (P.map (X (ns i))) t) atTop (𝓝 (charFun (P.map Y) t)) := by
    simp_rw [charFun_map_Lp]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => ?_) (integrable_const _)
      (fun n => Eventually.of_forall fun ω => ?_) ?_
    · exact (by fun_prop : Continuous fun x : ℝ => cexp (t * x * I)).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable (X (ns n)))
    · rw [show (t : ℂ) * (X (ns n) ω) * I = ((t * X (ns n) ω : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    · filter_upwards [hae] with ω hω
      exact ((Complex.continuous_exp.comp (by fun_prop : Continuous fun x : ℝ => (t : ℂ) * x * I)).tendsto
        _).comp hω
  have h2 : ∀ n, charFun (P.map (X n)) t = cexp (-(((‖X n‖ ^ 2 : ℝ) : ℂ) * t ^ 2 / 2)) := by
    intro n
    rw [hX n, charFun_gaussianReal, Real.coe_toNNReal _ (by positivity)]
    simp
  have hn : Tendsto (fun i => ‖X (ns i)‖) atTop (𝓝 ‖Y‖) :=
    (continuous_norm.tendsto Y).comp (hlim.comp hns.tendsto_atTop)
  have hg : Continuous fun r : ℝ => cexp (-((r : ℂ) * t ^ 2 / 2)) :=
    (((continuous_ofReal.mul continuous_const).div_const _).neg).cexp
  have h3' : Tendsto (fun i => cexp (-(((‖X (ns i)‖ ^ 2 : ℝ) : ℂ) * t ^ 2 / 2))) atTop
      (𝓝 (cexp (-(((‖Y‖ ^ 2 : ℝ) : ℂ) * t ^ 2 / 2)))) :=
    Tendsto.comp (f := fun i => ‖X (ns i)‖ ^ 2) (hg.tendsto (‖Y‖ ^ 2)) (hn.pow 2)
  have h3 := h3'.congr (fun i => (h2 (ns i)).symm)
  rw [tendsto_nhds_unique h1 h3, charFun_gaussianReal, Real.coe_toNNReal _ (by positivity)]
  simp

lemma coeFn_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Lp ℝ 2 P) :
    ⇑(∑ i ∈ s, f i) =ᵐ[P] fun ω => ∑ i ∈ s, f i ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards with ω
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with ω h1 h2
    rw [h1, Pi.add_apply, h2, Finset.sum_insert ha]

/-- `E[X Y] = ⟪X, Y⟫_{L²(P)}`. -/
lemma integral_mul_eq_inner (X Y : Lp ℝ 2 P) : ∫ ω, X ω * Y ω ∂P = ⟪X, Y⟫_ℝ := by
  rw [L2.inner_def]
  simp only [Real.inner_apply]

lemma integral_eq_zero_of_isCenteredGaussianL2 {X : Lp ℝ 2 P} (h : IsCenteredGaussianL2 X) :
    ∫ ω, X ω ∂P = 0 := by
  have := integral_map (f := fun x : ℝ => x) (aemeasurable_Lp X) aestronglyMeasurable_id
  rw [← this, h, integral_id_gaussianReal]

/-- A Gaussian `X ∈ L²(P)` with mean `0` has law `N(0, ‖X‖²)`. -/
theorem isCenteredGaussianL2_of_hasGaussianLaw (X : Lp ℝ 2 P) (hX : HasGaussianLaw X P)
    (h0 : ∫ ω, X ω ∂P = 0) : IsCenteredGaussianL2 X := by
  unfold IsCenteredGaussianL2
  rw [hX.map_eq_gaussianReal, h0, variance_of_integral_eq_zero (aemeasurable_Lp X) h0,
    ← real_inner_self_eq_norm_sq, ← integral_mul_eq_inner]
  simp [sq]

/-- If all elements of a submodule `S ⊆ L²(P)` are centered Gaussian, so are all elements of its closure. -/
theorem isCenteredGaussianL2_of_mem_closure (S : Submodule ℝ (Lp ℝ 2 P))
    (hS : ∀ X ∈ S, IsCenteredGaussianL2 X) {X : Lp ℝ 2 P} (hX : X ∈ S.topologicalClosure) :
    IsCenteredGaussianL2 X := by
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hX
  exact closure_minimal (s := (S : Set (Lp ℝ 2 P))) (fun X hX => hS X hX) isClosed_isCenteredGaussianL2 hX

/-- **Joint Gaussianity.** If all elements of a submodule `S ⊆ L²(P)` are centered Gaussian, every finite family
in `S` is jointly Gaussian. -/
theorem hasGaussianLaw_pi_of_forall_mem {ι : Type*} [Fintype ι] (S : Submodule ℝ (Lp ℝ 2 P))
    (hS : ∀ X ∈ S, IsCenteredGaussianL2 X) (Z : ι → Lp ℝ 2 P) (hZ : ∀ k, Z k ∈ S) :
    HasGaussianLaw (fun ω k => Z k ω) P := by
  classical
  have hm : AEMeasurable (fun ω k => Z k ω) P := AEMeasurable.of_eval fun k => aemeasurable_Lp (Z k)
  refine ⟨hm, isGaussian_of_map_eq_gaussianReal fun L => ?_⟩
  set W : Lp ℝ 2 P := ∑ k, L (fun j => if k = j then 1 else 0) • Z k
  have hW : W ∈ S := Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hZ k)
  refine ⟨0, (‖W‖ ^ 2).toNNReal, ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable hm]
  have hae : (L ∘ fun ω k => Z k ω) =ᵐ[P] W := by
    filter_upwards [coeFn_finset_sum (P := P) Finset.univ
      (fun k => L (fun j => if k = j then 1 else 0) • Z k),
      ae_all_iff.2 fun k => Lp.coeFn_smul (L (fun j => if k = j then 1 else 0)) (Z k)] with ω h1 h2
    rw [Function.comp_apply, h1]
    erw [L.toLinearMap.pi_apply_eq_sum_univ]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [h2 k, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
    rfl
  rw [Measure.map_congr hae]
  exact hS W hW

/-- For centered Gaussian `X, Y ∈ L²(P)`, `cov[X, Y] = ⟪X, Y⟫_{L²(P)}`. -/
theorem covariance_eq_inner {X Y : Lp ℝ 2 P} (hX : IsCenteredGaussianL2 X) (hY : IsCenteredGaussianL2 Y) :
    cov[X, Y; P] = ⟪X, Y⟫_ℝ := by
  rw [covariance_eq_sub (Lp.memLp X) (Lp.memLp Y), integral_eq_zero_of_isCenteredGaussianL2 hX,
    integral_eq_zero_of_isCenteredGaussianL2 hY, ← integral_mul_eq_inner]
  simp

end GaussianLean
