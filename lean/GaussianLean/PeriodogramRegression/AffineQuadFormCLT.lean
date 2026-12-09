import Mathlib
import GaussianLean.CLT.MultivariateQuadForms
import GaussianLean.Asymptotics.Slutsky

/-!
# CLT for a vector of affine Gaussian quadratic forms, in trace form
(paper: proof of `thm:clt`, Step 3 with Step 1 and the Cramér–Wold device; used for `thm:grid`)

Let `ξ_N ~ N(0, S_N)` in `ℝ^{n_N}` and let `T_N` be a random vector in `ℝᵖ` such that every linear combination is an
affine quadratic form, `⟪T_N, t⟫ = ξ_Nᵀ M_N(t) ξ_N - c_N(t)` (for the least-squares estimator,
`T_N = D_N^{1/2}(μ̂_N - μ)`, `M_N(t) = ∑_k u_t(k)/B₀(k) Q_{w_k}` and `c_N(t) = tᵀ D_N^{1/2} μ`). If, for every `t`,

* (bias, Step 1) `tr(M_N(t) S_N) - c_N(t) → 0`, i.e. `tᵀ D_N^{1/2}(E μ̂_N - μ) → 0`;
* (variance, Step 2) `2 tr(M_N(t) S_N M_N(t) S_N) → tᵀ C t`;
* (no dominant eigenvalue, Step 3) `tr((M_N(t) S_N)⁴) → 0`,

then `T_N ⇒ N(0, C)` (`tendstoInDistribution_affine_quadForm`).
-/

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Real Topology NNReal RealInnerProductSpace

namespace GaussianLean

variable {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)} {P : (n : ℕ) → Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)]
  {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **CLT for affine Gaussian quadratic forms (Cramér–Wold, trace form).** -/
theorem tendstoInDistribution_affine_quadForm (d : ℕ → ℕ) {p : ℕ}
    (S : (N : ℕ) → Matrix (Fin (d N)) (Fin (d N)) ℝ) (hS : ∀ N, (S N).PosSemidef)
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (d N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (S N)) (P N))
    (T : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin p)) (hT : ∀ N, AEMeasurable (T N) (P N))
    (M : (N : ℕ) → (Fin p → ℝ) → Matrix (Fin (d N)) (Fin (d N)) ℝ) (hM : ∀ N t, (M N t)ᵀ = M N t)
    (c : ℕ → (Fin p → ℝ) → ℝ)
    (hrep : ∀ N ω t, ⟪T N ω, WithLp.toLp 2 t⟫ = quadForm (M N t) (ξ N ω) - c N t)
    (hbias : ∀ t, Tendsto (fun N => (M N t * S N).trace - c N t) atTop (𝓝 0))
    (C : Matrix (Fin p) (Fin p) ℝ) (hC : C.PosSemidef)
    (hvar : ∀ t, Tendsto (fun N => 2 * (M N t * S N * M N t * S N).trace) atTop (𝓝 (t ⬝ᵥ C *ᵥ t)))
    (h4 : ∀ t, Tendsto (fun N => ((M N t * S N) ^ 4).trace) atTop (𝓝 0))
    {Y : Ω' → EuclideanSpace ℝ (Fin p)} (hY : HasLaw Y (multivariateGaussian 0 C) P') :
    TendstoInDistribution T atTop Y P P' := by
  refine tendstoInDistribution_of_inner' hT hY.aemeasurable fun t' => ?_
  set t : Fin p → ℝ := t'.ofLp
  have ht' : t' = WithLp.toLp 2 t := rfl
  have hY' : HasLaw (fun ω => ⟪Y ω, t'⟫) (gaussianReal 0 (t ⬝ᵥ C *ᵥ t).toNNReal) P' := by
    have := hY.inner_multivariateGaussian hC t'
    simp only [inner_zero_right] at this
    simpa only [real_inner_comm] using this
  have hcen := tendstoInDistribution_quadForm_trace d S (fun N => M N t) hS (fun N => hM N t) ξ hξ
    (σ2 := (t ⬝ᵥ C *ᵥ t).toNNReal)
    (by rw [Real.coe_toNNReal _ (by simpa using hC.dotProduct_mulVec_nonneg t)]; exact hvar t)
    (h4 t) hY'
  have hE : ∀ N, (P N)[fun ω => quadForm (M N t) (ξ N ω)] = (M N t * S N).trace := fun N =>
    integral_quadForm_of_hasLaw _ _ (hS N) (hM N t) (hξ N)
  refine tendstoInDistribution_of_tendstoInProb_sub hcen ?_ ?_
  · have : (fun N (ω : Ω N) => ⟪T N ω, t'⟫ -
        (quadForm (M N t) (ξ N ω) - (P N)[fun ω => quadForm (M N t) (ξ N ω)])) =
        fun N _ => (M N t * S N).trace - c N t := by
      funext N ω
      rw [ht', hrep, hE]; ring
    rw [this]
    exact tendstoInProb_of_tendsto (hbias t)
  · intro N
    exact ((hT N).inner aemeasurable_const)

end GaussianLean
