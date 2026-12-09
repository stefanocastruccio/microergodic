import Mathlib
import GaussianLean.Moments.ArconesPair
import Microergodic.Theorem4.Nondegeneracy
import Microergodic.Theorem4.ReducedPilotFacts

/-!
# Arcones' inequality for the coefficients: the field `arcones` of `PilotCoreL` / `RatioPilotCoreL`
(paper: proof of Lemma `lem:pilot`, "Stochastic part": "In both cases
`|Cov(log E_k, log E_ℓ)| ≤ C(|r_{kℓ}| + |p_{kℓ}|)²`")

For `k, ℓ ∈ 𝒦_N`, the law of `(X_k, X_ℓ)` on `ℂ²` is a `GaussPair` (`ContModelPaper.gaussPair`), with
`E|X_k|² = v_k`, `|E X_k²| = |Π_{kk}|`, `E X_k conj X_ℓ = Σ_{kℓ}`, `E X_kX_ℓ = Π_{kℓ}`. With the uniform
non-degeneracy `v_k - |Π_{kk}| ≥ θv_k` (`exists_theta`):
* if `ρ² = (|Σ_{kℓ}| + |Π_{kℓ}|)²/(v_kv_ℓ) ≤ θ²/4`: `|Cov| ≤ (8/θ²)ρ²` (`abs_cov_log_le_of_small`);
* otherwise `|Cov| ≤ (Var + Var)/2 ≤ V_θ ≤ (4V_θ/θ²)ρ²` (`variance_log_le`).

Main result: `ContModelPaper.arconesBound : ArconesBound D f`.
-/

open MeasureTheory ProbabilityTheory Filter Set GaussianLean
open scoped Topology ComplexConjugate

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d J : ℕ}

namespace ContModelPaper

variable {D : ContDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : ContModelPaper D f μ e β γ γR)
include M

variable [IsFiniteMeasure (spectralMeasure volume f)]

omit M in
/-- The law of `(X_k, X_ℓ)`. -/
noncomputable def pairLaw (D : ContDesign d J) (f : Freq d → ℝ) [IsFiniteMeasure (spectralMeasure volume f)]
    (k l : Fin d → ℤ) : Measure (ℂ × ℂ) :=
  (gaussianField (spectralMeasure volume f)).map
    fun ω => (D.X (spectralMeasure volume f) k ω, D.X (spectralMeasure volume f) l ω)

lemma aemeasurable_X' (k : Fin d → ℤ) :
    AEMeasurable (D.X (spectralMeasure volume f) k) (gaussianField (spectralMeasure volume f)) := by
  have h1 := (M.hasGaussianLaw_reIm_one k true).aemeasurable
  have h2 := (M.hasGaussianLaw_reIm_one k false).aemeasurable
  have : D.X (spectralMeasure volume f) k = fun ω =>
      Complex.equivRealProd.symm (reIm (D.X (spectralMeasure volume f) k ω) true,
        reIm (D.X (spectralMeasure volume f) k ω) false) := by
    funext ω; apply Complex.ext <;> simp [reIm]
  rw [this]
  exact Complex.measurableEquivRealProd.symm.measurable.comp_aemeasurable (h1.prodMk h2)
lemma aemeasurable_pair (k l : Fin d → ℤ) :
    AEMeasurable (fun ω => (D.X (spectralMeasure volume f) k ω, D.X (spectralMeasure volume f) l ω))
      (gaussianField (spectralMeasure volume f)) :=
  (M.aemeasurable_X' k).prodMk (M.aemeasurable_X' l)
lemma isProb_pairLaw (k l : Fin d → ℤ) : IsProbabilityMeasure (pairLaw D f k l) := by
  unfold pairLaw
  exact (Measure.isProbabilityMeasure_map_iff (M.aemeasurable_pair k l)).2 inferInstance
lemma integral_pairLaw (k l : Fin d → ℤ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℂ × ℂ → E} (hg : Continuous g) :
    ∫ z, g z ∂(pairLaw D f k l) = ∫ ω, g (D.X (spectralMeasure volume f) k ω, D.X (spectralMeasure volume f) l ω)
      ∂(gaussianField (spectralMeasure volume f)) :=
  integral_map (M.aemeasurable_pair k l) hg.aestronglyMeasurable
lemma integrable_normSq_X_aq (k : Fin d → ℤ) :
    Integrable (fun ω => ‖D.X (spectralMeasure volume f) k ω‖ ^ 2) (gaussianField (spectralMeasure volume f)) := by
  have h1 := (M.hasGaussianLaw_reIm_one k true).memLp_two.integrable_sq
  have h2 := (M.hasGaussianLaw_reIm_one k false).memLp_two.integrable_sq
  refine (h1.add h2).congr (Eventually.of_forall fun ω => ?_)
  simp only [Pi.add_apply, reIm, ite_true, Bool.false_eq_true, ite_false]
  rw [normSq_eq]
lemma integrable_normSq_X (k : Fin d → ℤ) :
    Integrable (fun ω => ‖D.X (spectralMeasure volume f) k ω‖ ^ 2) (gaussianField (spectralMeasure volume f)) := by
  have h1 := (M.hasGaussianLaw_reIm_one k true).memLp_two.integrable_sq
  have h2 := (M.hasGaussianLaw_reIm_one k false).memLp_two.integrable_sq
  refine (h1.add h2).congr (Eventually.of_forall fun ω => ?_)
  simp only [Pi.add_apply, reIm, ite_true, Bool.false_eq_true, ite_false]
  rw [normSq_eq]

/-- **The pair law is a centered Gaussian pair.** -/
theorem gaussPair {N : ℕ} {k l : Fin d → ℤ} (hk : k ∈ D.K N) (hl : l ∈ D.K N) :
    GaussPair (pairLaw D f k l) := by
  set P := gaussianField (spectralMeasure volume f)
  set Z := fun ω => (D.X (spectralMeasure volume f) k ω, D.X (spectralMeasure volume f) l ω)
  have hZ : AEMeasurable Z P := M.aemeasurable_pair k l
  have hF := M.hasGaussianLaw_reIm (D.K N)
  refine ⟨fun a b => ?_, ?_, ?_⟩
  · -- the linear functional `L` of the data vector
    let L : ((D.K N) × Bool → ℝ) →L[ℝ] ℝ :=
      a.re • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : (D.K N) × Bool => ℝ) (⟨k, hk⟩, true) -
        a.im • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : (D.K N) × Bool => ℝ) (⟨k, hk⟩, false) +
        (b.re • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : (D.K N) × Bool => ℝ) (⟨l, hl⟩, true) -
        b.im • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : (D.K N) × Bool => ℝ) (⟨l, hl⟩, false))
    have hY := hF.map_fun L
    have hYe : (fun ω => L (fun p : (D.K N) × Bool => reIm (D.X (spectralMeasure volume f) p.1 ω) p.2)) =
        linP a b ∘ Z := by
      funext ω
      simp [L, linP, Z, reIm, Complex.mul_re]
    rw [hYe] at hY
    have hmap : (pairLaw D f k l).map (linP a b) = P.map (linP a b ∘ Z) :=
      AEMeasurable.map_map_of_aemeasurable (continuous_linP a b).measurable.aemeasurable hZ
    rw [hmap, hY.map_eq_gaussianReal]
    have hmean : P[linP a b ∘ Z] = 0 := by
      have i1 := (M.hasGaussianLaw_reIm_one k true).integrable
      have i2 := (M.hasGaussianLaw_reIm_one k false).integrable
      have i3 := (M.hasGaussianLaw_reIm_one l true).integrable
      have i4 := (M.hasGaussianLaw_reIm_one l false).integrable
      have e : (linP a b ∘ Z) = fun ω =>
          (a.re * reIm (D.X (spectralMeasure volume f) k ω) true -
            a.im * reIm (D.X (spectralMeasure volume f) k ω) false) +
          (b.re * reIm (D.X (spectralMeasure volume f) l ω) true -
            b.im * reIm (D.X (spectralMeasure volume f) l ω) false) := by
        funext ω; simp [linP, Z, reIm, Complex.mul_re]
      have j1 : Integrable (fun ω => a.re * reIm (D.X (spectralMeasure volume f) k ω) true -
          a.im * reIm (D.X (spectralMeasure volume f) k ω) false) P := (i1.const_mul _).sub (i2.const_mul _)
      have j2 : Integrable (fun ω => b.re * reIm (D.X (spectralMeasure volume f) l ω) true -
          b.im * reIm (D.X (spectralMeasure volume f) l ω) false) P := (i3.const_mul _).sub (i4.const_mul _)
      rw [e, integral_add j1 j2,
        integral_sub (i1.const_mul _) (i2.const_mul _), integral_sub (i3.const_mul _) (i4.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
        M.integral_reIm, M.integral_reIm, M.integral_reIm, M.integral_reIm]
      ring
    rw [hmean, variance_of_integral_eq_zero hY.aemeasurable hmean]
    congr 2
    exact (integral_map hZ ((continuous_linP a b).pow 2).aestronglyMeasurable).symm
  · rw [pairLaw, integrable_map_measure (by fun_prop) hZ]
    exact M.integrable_normSq_X_aq k
  · rw [pairLaw, integrable_map_measure (by fun_prop) hZ]
    exact M.integrable_normSq_X_aq l
/-! ### The moments of the pair law -/

lemma pair_v1 (k l : Fin d → ℤ) : ∫ z, ‖z.1‖ ^ 2 ∂(pairLaw D f k l) = locVar f D.A (freqPt D.L k) := by
  rw [M.integral_pairLaw k l (g := fun z : ℂ × ℂ => ‖z.1‖ ^ 2) (by fun_prop)]
  have h := M.integral_X_mul_conj k
  have e : (fun ω => D.X (spectralMeasure volume f) k ω * conj (D.X (spectralMeasure volume f) k ω)) =
      fun ω => ((‖D.X (spectralMeasure volume f) k ω‖ ^ 2 : ℝ) : ℂ) := by
    funext ω; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [e, integral_complex_ofReal, Complex.ofReal_inj] at h
  exact h
lemma pair_v2 (k l : Fin d → ℤ) : ∫ z, ‖z.2‖ ^ 2 ∂(pairLaw D f k l) = locVar f D.A (freqPt D.L l) := by
  rw [M.integral_pairLaw k l (g := fun z : ℂ × ℂ => ‖z.2‖ ^ 2) (by fun_prop)]
  have h := M.integral_X_mul_conj l
  have e : (fun ω => D.X (spectralMeasure volume f) l ω * conj (D.X (spectralMeasure volume f) l ω)) =
      fun ω => ((‖D.X (spectralMeasure volume f) l ω‖ ^ 2 : ℝ) : ℂ) := by
    funext ω; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [e, integral_complex_ofReal, Complex.ofReal_inj] at h
  exact h
lemma pair_P11 (k l : Fin d → ℤ) :
    ‖∫ z, z.1 * z.1 ∂(pairLaw D f k l)‖ = ‖pseudoCov f D.A (freqPt D.L k) (freqPt D.L k)‖ := by
  rw [M.integral_pairLaw k l (g := fun z : ℂ × ℂ => z.1 * z.1) (by fun_prop), M.integral_X_mul_self,
    Complex.norm_conj]
lemma pair_P22 (k l : Fin d → ℤ) :
    ‖∫ z, z.2 * z.2 ∂(pairLaw D f k l)‖ = ‖pseudoCov f D.A (freqPt D.L l) (freqPt D.L l)‖ := by
  rw [M.integral_pairLaw k l (g := fun z : ℂ × ℂ => z.2 * z.2) (by fun_prop), M.integral_X_mul_self,
    Complex.norm_conj]
lemma pair_S12 {N : ℕ} {k l : Fin d → ℤ} (hk : k ∈ D.K N) (hl : l ∈ D.K N) :
    ∫ z, z.1 * conj z.2 ∂(pairLaw D f k l) =
      coefCov (D.S (spectralMeasure volume f) N) (D.w N k) (D.w N l) := by
  rw [M.integral_pairLaw k l (g := fun z : ℂ × ℂ => z.1 * conj z.2) (by fun_prop)]
  unfold ContDesign.S ContDesign.w ContDesign.ξ
  rw [coefCov_dataW _ _ (M.hasGaussianLaw_reIm _) hk hl]
lemma pair_P12 {N : ℕ} {k l : Fin d → ℤ} (hk : k ∈ D.K N) (hl : l ∈ D.K N) :
    ∫ z, z.1 * z.2 ∂(pairLaw D f k l) =
      coefPCov (D.S (spectralMeasure volume f) N) (D.w N k) (D.w N l) := by
  rw [M.integral_pairLaw k l (g := fun z : ℂ × ℂ => z.1 * z.2) (by fun_prop)]
  unfold ContDesign.S ContDesign.w ContDesign.ξ
  rw [coefPCov_dataW _ _ (M.hasGaussianLaw_reIm _) hk hl]
lemma cov_pair (k l : Fin d → ℤ) :
    cov[D.logX (spectralMeasure volume f) k, D.logX (spectralMeasure volume f) l;
      gaussianField (spectralMeasure volume f)] =
      cov[fun z : ℂ × ℂ => Real.log (‖z.1‖ ^ 2), fun z => Real.log (‖z.2‖ ^ 2); pairLaw D f k l] := by
  have m1 : Measurable fun z : ℂ × ℂ => Real.log (‖z.1‖ ^ 2) := Real.measurable_log.comp (by fun_prop)
  have m2 : Measurable fun z : ℂ × ℂ => Real.log (‖z.2‖ ^ 2) := Real.measurable_log.comp (by fun_prop)
  rw [pairLaw, covariance_map m1.aestronglyMeasurable m2.aestronglyMeasurable (M.aemeasurable_pair k l)]
  rfl
lemma var_pair (k : Fin d → ℤ) :
    Var[D.logX (spectralMeasure volume f) k; gaussianField (spectralMeasure volume f)] =
      Var[fun z : ℂ × ℂ => Real.log (‖z.1‖ ^ 2); pairLaw D f k k] := by
  have m1 : Measurable fun z : ℂ × ℂ => Real.log (‖z.1‖ ^ 2) := Real.measurable_log.comp (by fun_prop)
  rw [pairLaw, variance_map m1.aemeasurable (M.aemeasurable_pair k k)]
  rfl
/-- **Arcones' inequality** (the field `arcones` of `PilotCoreL` and `RatioPilotCoreL`). -/
theorem arconesBound : ArconesBound D f := by
  obtain ⟨θ, hθ, hθ1, hθk⟩ := M.exists_theta
  set Vθ := 2 * Real.log (θ / 2) ^ 2 + 2 * logSqConst + 4
  have hL0 : 0 ≤ logSqConst := integral_nonneg fun x => sq_nonneg _
  have hV0 : 0 ≤ Vθ := by positivity
  refine ⟨8 / θ ^ 2 + 4 * Vθ / θ ^ 2, fun N k hk l hl => ?_⟩
  have hkK : D.K₀ ≤ ‖freqPt D.L k‖ := ((mem_freqSet M.L_pos).1 hk).2.1
  have hlK : D.K₀ ≤ ‖freqPt D.L l‖ := ((mem_freqSet M.L_pos).1 hl).2.1
  have H := M.gaussPair hk hl
  have := M.isProb_pairLaw k l
  have := M.isProb_pairLaw k k
  have := M.isProb_pairLaw l l
  set v₁ := locVar f D.A (freqPt D.L k)
  set v₂ := locVar f D.A (freqPt D.L l)
  have hv₁ : 0 < v₁ := M.locVar_pos _
  have hv₂ : 0 < v₂ := M.locVar_pos _
  set Sg := coefCov (D.S (spectralMeasure volume f) N) (D.w N k) (D.w N l)
  set Pg := coefPCov (D.S (spectralMeasure volume f) N) (D.w N k) (D.w N l)
  have hvar1 : coefVar (D.S (spectralMeasure volume f) N) (D.w N) k = v₁ := M.coefVar_eq N hk
  have hvar2 : coefVar (D.S (spectralMeasure volume f) N) (D.w N) l = v₂ := M.coefVar_eq N hl
  -- `(√r + √p)² = (|Σ| + |Π|)²/(v₁v₂)`
  have hrp : (Real.sqrt (rSq (D.S (spectralMeasure volume f) N) (D.w N) k l) +
      Real.sqrt (pSq (D.S (spectralMeasure volume f) N) (D.w N) k l)) ^ 2 = (‖Sg‖ + ‖Pg‖) ^ 2 / (v₁ * v₂) := by
    have hvv : 0 < v₁ * v₂ := mul_pos hv₁ hv₂
    simp only [rSq, pSq, hvar1, hvar2]
    rw [Real.sqrt_div' _ hvv.le, Real.sqrt_div' _ hvv.le, Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (norm_nonneg _), ← add_div, div_pow, Real.sq_sqrt hvv.le]
  rw [M.cov_pair, hrp]
  have hθ1' := hθk k hkK
  have hθ2' := hθk l hlK
  set ρ2 := (‖Sg‖ + ‖Pg‖) ^ 2 / (v₁ * v₂)
  have hρ0 : 0 ≤ ρ2 := by positivity
  by_cases hsmall : ρ2 ≤ θ ^ 2 / 4
  · have hs : (‖∫ z, z.1 * conj z.2 ∂(pairLaw D f k l)‖ + ‖∫ z, z.1 * z.2 ∂(pairLaw D f k l)‖) ^ 2 ≤
        θ ^ 2 * (∫ z, ‖z.1‖ ^ 2 ∂(pairLaw D f k l)) * (∫ z, ‖z.2‖ ^ 2 ∂(pairLaw D f k l)) / 4 := by
      rw [M.pair_S12 hk hl, M.pair_P12 hk hl, M.pair_v1, M.pair_v2]
      have := (div_le_iff₀ (mul_pos hv₁ hv₂)).1 hsmall
      linarith
    have h := H.abs_cov_log_le_of_small hθ (by rw [M.pair_v1]; exact hv₁) (by rw [M.pair_v2]; exact hv₂)
      (by rw [M.pair_v1, M.pair_P11]; exact hθ1') (by rw [M.pair_v2, M.pair_P22]; exact hθ2') hs
    rw [M.pair_S12 hk hl, M.pair_P12 hk hl, M.pair_v1, M.pair_v2] at h
    refine h.trans ?_
    have : 0 ≤ 4 * Vθ / θ ^ 2 * ρ2 := by positivity
    nlinarith
  · push Not at hsmall
    have hm1 := M.memLp_logX k
    have hm2 := M.memLp_logX l
    have hc := abs_cov_le_half_add hm1 hm2
    rw [M.cov_pair] at hc
    have hV1 : Var[D.logX (spectralMeasure volume f) k; gaussianField (spectralMeasure volume f)] ≤ Vθ := by
      rw [M.var_pair]
      exact (M.gaussPair hk hk).variance_log_le hθ hθ1 (by rw [M.pair_v1]; exact hv₁)
        (by rw [M.pair_v1, M.pair_P11]; exact hθ1')
    have hV2 : Var[D.logX (spectralMeasure volume f) l; gaussianField (spectralMeasure volume f)] ≤ Vθ := by
      rw [M.var_pair]
      exact (M.gaussPair hl hl).variance_log_le hθ hθ1 (by rw [M.pair_v1]; exact hv₂)
        (by rw [M.pair_v1, M.pair_P11]; exact hθ2')
    have hθ2 : 0 < θ ^ 2 := by positivity
    have h1 : Vθ ≤ 4 * Vθ / θ ^ 2 * ρ2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hθ2]
      nlinarith
    have : 0 ≤ 8 / θ ^ 2 * ρ2 := by positivity
    nlinarith
end ContModelPaper

end Microergodic
