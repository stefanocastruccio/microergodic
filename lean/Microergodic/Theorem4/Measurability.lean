import Mathlib
import Microergodic.Theorem4.OneStepReduction

/-!
# Unknown smoothness: the one-step estimator and the pilots are random variables
(paper: "The estimator" and Lemmas `lem:pilot`, `lem:ratiopilot`; implicit in the paper)

* `aemeasurable_X`: `X_k` is a random variable for `k ∈ 𝒦_N` (a coordinate of the Gaussian data vector).
* `aemeasurable_pilotLP`, `aemeasurable_pilotRatio`: the two pilots are random variables.
* `aemeasurable_oneStep`: the one-step estimator `θ̂` is a random variable, when the pilot is, and the basis integrals
  `β' ↦ B_j(k; β')` are measurable (e.g. continuous, as under Assumption `ass:D`); the derivative `∂_βB_j` is then
  measurable without further hypotheses (`measurable_deriv`). The matrix inverse is measurable
  (`measurable_matrix_inv`, `A⁻¹ = det(A)⁻¹ adj(A)`). This is the field `measurable` of `OneStepFacts`.
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean Finset
open scoped Real Topology

namespace Microergodic

set_option linter.unusedSectionVars false

/-- The matrix inverse is measurable. -/
lemma measurable_matrix_inv {p : ℕ} : Measurable (fun A : Matrix (Fin p) (Fin p) ℝ => A⁻¹) := by
  refine Measurable.of_eval_matrix _ fun i j => ?_
  have e : (fun A : Matrix (Fin p) (Fin p) ℝ => A⁻¹ i j) = fun A => (A.det)⁻¹ * A.adjugate i j := by
    funext A; rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  rw [e]
  exact (continuous_id.matrix_det.measurable.inv).mul
    (continuous_id.matrix_adjugate.measurable.eval_matrix)

section Generic

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {p : ℕ}

lemma aemeasurable_matrix_of {A : Ω → Matrix (Fin p) (Fin p) ℝ}
    (h : ∀ i j, AEMeasurable (fun ω => A ω i j) P) : AEMeasurable A P :=
  AEMeasurable.of_eval fun i => AEMeasurable.of_eval fun j => h i j

lemma aemeasurable_gramOn (K : Finset ι) {g : ι → Ω → Fin p → ℝ}
    (hg : ∀ k ∈ K, ∀ i, AEMeasurable (fun ω => g k ω i) P) :
    AEMeasurable (fun ω => gramOn K fun k => g k ω) P := by
  refine aemeasurable_matrix_of fun i j => ?_
  simp only [gramOn_apply']
  exact Finset.aemeasurable_fun_sum _ fun k hk => (hg k hk i).mul (hg k hk j)

/-- `H⁻¹∑_k r_k g_k` is a random vector. -/
lemma aemeasurable_lsq (K : Finset ι) {g : ι → Ω → Fin p → ℝ} {r : ι → Ω → ℝ}
    (hg : ∀ k ∈ K, ∀ i, AEMeasurable (fun ω => g k ω i) P) (hr : ∀ k ∈ K, AEMeasurable (r k) P) (i : Fin p) :
    AEMeasurable (fun ω => ((gramOn K fun k => g k ω)⁻¹ *ᵥ ∑ k ∈ K, r k ω • g k ω) i) P := by
  have hA := measurable_matrix_inv.comp_aemeasurable (aemeasurable_gramOn K hg)
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.aemeasurable_fun_sum _ fun j _ => ?_
  have hAij : AEMeasurable (fun ω => (gramOn K fun k => g k ω)⁻¹ i j) P :=
    (measurable_pi_apply j).comp_aemeasurable ((measurable_pi_apply i).comp_aemeasurable hA)
  exact hAij.mul (Finset.aemeasurable_fun_sum _ fun k hk => (hr k hk).mul (hg k hk j))

lemma aemeasurable_snoc {p : ℕ} {u : Ω → Fin p → ℝ} {b : Ω → ℝ} (hu : ∀ i, AEMeasurable (fun ω => u ω i) P)
    (hb : AEMeasurable b P) (i : Fin (p + 1)) :
    AEMeasurable (fun ω => Fin.snoc (α := fun _ => ℝ) (u ω) (b ω) i) P := by
  induction i using Fin.lastCases with
  | last => simpa using hb
  | cast j => simpa using hu j

end Generic

variable {d J : ℕ}

namespace ContModelPaper

variable {D : ContDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : ContModelPaper D f μ e β γ γR)
include M

variable [IsFiniteMeasure (spectralMeasure volume f)]

/-- `X_k` is a random variable, `k ∈ 𝒦_N`. -/
lemma aemeasurable_X (N : ℕ) {k : Fin d → ℤ} (hk : k ∈ D.K N) :
    AEMeasurable (D.X (spectralMeasure volume f) k) (gaussianField (spectralMeasure volume f)) := by
  have h := (M.hasLaw_ξ N).aemeasurable
  have hc : Continuous fun x : EuclideanSpace ℝ (Fin (nK (D.K N))) => coefVal (D.w N k) x := by
    unfold coefVal; fun_prop
  refine (hc.measurable.comp_aemeasurable h).congr (Eventually.of_forall fun ω => ?_)
  simp only [Function.comp_apply, ContDesign.w, ContDesign.ξ]
  exact coefVal_dataW _ _ hk ω
lemma aemeasurable_normSq_X (N : ℕ) {k : Fin d → ℤ} (hk : k ∈ D.K N) :
    AEMeasurable (fun ω => ‖D.X (spectralMeasure volume f) k ω‖ ^ 2) (gaussianField (spectralMeasure volume f)) :=
  (continuous_norm.measurable.comp_aemeasurable (M.aemeasurable_X N hk)).pow_const 2
lemma aemeasurable_logX (N : ℕ) {k : Fin d → ℤ} (hk : k ∈ D.K N) :
    AEMeasurable (D.logX (spectralMeasure volume f) k) (gaussianField (spectralMeasure volume f)) :=
  Real.measurable_log.comp_aemeasurable (M.aemeasurable_normSq_X N hk)
/-- The log-periodogram pilot is a random variable. -/
lemma aemeasurable_pilotLP (N : ℕ) :
    AEMeasurable (D.pilotLP (spectralMeasure volume f) N) (gaussianField (spectralMeasure volume f)) := by
  unfold ContDesign.pilotLP
  exact (Finset.aemeasurable_fun_sum _ fun k hk =>
    (M.aemeasurable_logX N (M.pilotSet_subset N hk)).const_mul _).const_mul _
/-- The ratio pilot is a random variable. -/
lemma aemeasurable_pilotRatio (N : ℕ) :
    AEMeasurable (D.pilotRatio (spectralMeasure volume f) N) (gaussianField (spectralMeasure volume f)) := by
  unfold ContDesign.pilotRatio
  exact ((Finset.aemeasurable_fun_sum _ fun k hk =>
    (M.aemeasurable_logX N (M.add_self_mem N hk)).sub
      (M.aemeasurable_logX N (M.ratioSet_subset N hk))).const_mul _).const_mul _
/-- **The one-step estimator is a random variable** (field `measurable` of `OneStepFacts`). -/
theorem aemeasurable_oneStep (bF : ℝ → Fin (J + 1) → Freq d → ℝ)
    (hB : ∀ j k, Measurable fun b => D.Bb bF b j k) {βt : ℕ → (Freq d → ℝ) → ℝ}
    (hβt : ∀ N, AEMeasurable (βt N) (gaussianField (spectralMeasure volume f))) (N : ℕ) :
    AEMeasurable (fun ω => WithLp.toLp 2 (D.oneStep bF (spectralMeasure volume f) βt N ω) :
      (Freq d → ℝ) → EuclideanSpace ℝ (Fin (J + 2))) (gaussianField (spectralMeasure volume f)) := by
  set P := gaussianField (spectralMeasure volume f)
  have hBb : ∀ j k, AEMeasurable (fun ω => D.Bb bF (βt N ω) j k) P := fun j k =>
    (hB j k).comp_aemeasurable (hβt N)
  have hdB : ∀ j k, AEMeasurable (fun ω => D.dBb bF (βt N ω) j k) P := fun j k =>
    (measurable_deriv _).comp_aemeasurable (hβt N)
  have hab : ∀ k i, AEMeasurable (fun ω => D.ab bF (βt N ω) k i) P := fun k i =>
    (hBb i k).div (hBb 0 k)
  have hmu : ∀ i, AEMeasurable (fun ω => D.muAt bF (spectralMeasure volume f) (βt N ω) N ω i) P := by
    intro i
    unfold ContDesign.muAt
    exact aemeasurable_lsq (D.K N) (fun k _ i => hab k i)
      (fun k hk => (M.aemeasurable_normSq_X N hk).div (hBb 0 k)) i
  have hg : ∀ k i, AEMeasurable (fun ω => D.gradM bF (βt N ω)
      (D.muAt bF (spectralMeasure volume f) (βt N ω) N ω) k i) P := by
    intro k i
    unfold ContDesign.gradM
    refine aemeasurable_snoc (fun i => hab k i) ?_ i
    exact Finset.aemeasurable_fun_sum _ fun j _ => ((hmu j).mul (hdB j k)).div (hBb 0 k)
  refine (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (AEMeasurable.of_eval fun i => ?_)
  unfold ContDesign.oneStep
  simp only [Pi.add_apply]
  refine (aemeasurable_snoc hmu (hβt N) i).add ?_
  refine aemeasurable_lsq (D.K N) (fun k _ i => hg k i) (fun k hk => ?_) i
  refine ((M.aemeasurable_normSq_X N hk).div (hBb 0 k)).sub ?_
  simp only [dotProduct]
  exact Finset.aemeasurable_fun_sum _ fun j _ => (hab k j).mul (hmu j)
end ContModelPaper

end Microergodic
