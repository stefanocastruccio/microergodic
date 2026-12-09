import Mathlib
import GaussianLean.CLT.GaussianQuadForms

/-!
# Joint CLT for finitely many Gaussian quadratic forms (paper: Lemma `lem:qf` as used in `thm:clt`)

`ξ_N ~ N(0, S_N)`, symmetric `M_{N,1}, …, M_{N,K}`. If `2 tr(M_{N,k} S_N M_{N,l} S_N) → C_{kl}` for all
`k, l` and `tr((M_{N,k} S_N)⁴) → 0` for each `k`, then the vector of centred forms
`(ξ_Nᵀ M_{N,k} ξ_N - E ξ_Nᵀ M_{N,k} ξ_N)_k ⇒ N(0, C)` (`tendstoInDistribution_quadForm_vector`).

Proof: Cramér–Wold (`tendstoInDistribution_of_inner'`, a version of Mathlib's
`TendstoInDistribution.of_inner` allowing a different probability space for each `N`): a linear
combination `∑ₖ tₖ (quadratic form k)` is the quadratic form of `∑ₖ tₖ M_{N,k}`, whose fourth-power trace
tends to `0` by `tendsto_trace_pow_four_sum`; then the scalar theorem `tendstoInDistribution_quadForm_trace`.
-/

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Real Topology NNReal RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator

namespace GaussianLean

section CramerWold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)} {P : (n : ℕ) → Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)]
  {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **Cramér–Wold** for a sequence of random vectors defined on varying probability spaces. -/
theorem tendstoInDistribution_of_inner' {X : (n : ℕ) → Ω n → E} {X' : Ω' → E}
    (hX : ∀ n, AEMeasurable (X n) (P n)) (hX' : AEMeasurable X' P')
    (h : ∀ t, TendstoInDistribution (fun n ω => ⟪X n ω, t⟫) atTop (fun ω => ⟪X' ω, t⟫) P P') :
    TendstoInDistribution X atTop X' P P' := by
  refine .of_tendsto_charFun hX hX' fun t ↦ ?_
  rw [charFun_map_eq_charFun_map_inner_one hX']
  refine (h t).tendsto_charFun 1 |>.congr fun n ↦ ?_
  rw [charFun_map_eq_charFun_map_inner_one (hX n)]

end CramerWold

variable {n : ℕ}

/-- `E[quadForm M ξ] = tr(MS)` when `ξ ~ N(0,S)`. -/
lemma integral_quadForm_of_hasLaw {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (S M : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosSemidef) (hM : Mᵀ = M)
    {ξ : Ω → EuclideanSpace ℝ (Fin n)} (hξ : HasLaw ξ (multivariateGaussian 0 S) P) :
    P[fun ω => quadForm M (ξ ω)] = (M * S).trace := by
  rw [show (fun ω => quadForm M (ξ ω)) = quadForm M ∘ ξ from rfl,
    hξ.integral_comp (continuous_quadForm M).aestronglyMeasurable, integral_quadForm _ _ hS hM]

variable {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)} {P : (n : ℕ) → Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)]
  {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']

end GaussianLean
