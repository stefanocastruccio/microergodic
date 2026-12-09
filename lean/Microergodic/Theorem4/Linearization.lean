import Mathlib
import Microergodic.Theorem4.StepA

/-!
# Proposition `prop:onestep`: the field `linearization` from steps (c)–(d)
(paper: proof of Proposition `prop:onestep`, (a) "Exact expansion", "Centered coordinates",
(c) "Quadratic remainders", (d) "Random regressors")

By `sqrtD_phiC_eq` and `sqrtD_estE_sub_eq` (`Theorem4.StepA`), on `{Ĝ invertible}`,
`D^{e1/2}φ - D^{e1/2}(μ̂^e - (μ,0)) = Ĝ⁻¹(s' - s) + Ĝ⁻¹q + (Ĝ⁻¹G_N - 1)D^{e1/2}(μ̂^e - (μ,0))`
with `s' = D^{e,-1/2}∑_k ∇^c m_k(θ̃)(Z_k - m_k(θ))`, `s = D^{e,-1/2}∑_k a^e(k)(Z⁰_k - a(k)ᵀμ)`,
`q = D^{e,-1/2}∑_k ∇^c m_k(θ̃)q_k`, and `G_N = D^{e,-1/2}H^eD^{e,-1/2}`. The field `linearization` of `OneStepCore`
therefore follows (`OneStepLinFacts.linearization`) from:
* `gram` (end of (d)): `Ĝ → G_e` in probability ("`D^{e1/2}𝓗^c(θ̃)⁻¹D^{e1/2} → G_e⁻¹` in probability");
* `fluct` ((d), the random regressors and `ϱ_k`): `s' - s = o_P(1)`;
* `quad` ((c)): `q = o_P(1)`;
together with step (e) (`G_N → G_e ≻ 0`, `D^{e1/2}(μ̂^e - (μ,0)) = O_P(1)`).

The abstract assembly is `isLittleOP_sub_of_expansion` (random operators, `Ring.inverse`, the open set of units).
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean Finset
open scoped Real Topology ENNReal

namespace Microergodic

set_option linter.unusedSectionVars false

section Abstract

variable {Ω : ℕ → Type*} {m : ∀ N, MeasurableSpace (Ω N)} {P : ∀ N, Measure (Ω N)}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- If `X = Y` off events of probability `→ 0` and `Y = o_P(1)`, then `X = o_P(1)`. -/
theorem isLittleOP_of_eq_on {F : Type*} [NormedAddCommGroup F] {X Y : ∀ N, Ω N → F} (A : ∀ N, Set (Ω N))
    (hA : Tendsto (fun N => P N (A N)ᶜ) atTop (𝓝 0)) (hXY : ∀ᶠ N in atTop, ∀ ω ∈ A N, X N ω = Y N ω)
    (hY : IsLittleOP P atTop Y 1) : IsLittleOP P atTop X 1 := by
  intro ε hε
  have h := (hY ε hε).add hA
  rw [add_zero] at h
  refine tendsto_zero_of_eventually_le h ?_
  filter_upwards [hXY] with N hN
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  by_cases hωA : ω ∈ A N
  · left; simp only [Set.mem_ofPred_eq] at hω ⊢; rwa [← hN ω hωA]
  · right; exact hωA

/-- `P(Ĝ not a unit) → 0` when `Ĝ → G_e` in probability and `G_e` is a unit. -/
theorem tendsto_measure_not_isUnit {Gh : ∀ N, Ω N → (E →L[ℝ] E)} {Ge : E →L[ℝ] E} (hGe : IsUnit Ge)
    (hGh : TendstoInProb P atTop Gh Ge) : Tendsto (fun N => P N {ω | IsUnit (Gh N ω)}ᶜ) atTop (𝓝 0) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (Units.isOpen (R := E →L[ℝ] E)) Ge hGe
  refine tendsto_zero_of_eventually_le (hGh ε hε) (Eventually.of_forall fun N => measure_mono fun ω hω => ?_)
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hω ⊢
  by_contra h
  push Not at h
  exact hω (hball (by rw [Metric.mem_ball, dist_eq_norm]; exact h))

/-- **The assembly of steps (a)–(e)**: if `u = Ĝ⁻¹(s' + q)` on `{Ĝ unit}`, `G_N v = s`, `Ĝ → G_e` in probability,
`G_N → G_e` (a unit), `v = O_P(1)`, `s' - s = o_P(1)`, `q = o_P(1)`, then `u - v = o_P(1)`. -/
theorem isLittleOP_sub_of_expansion {Gh : ∀ N, Ω N → (E →L[ℝ] E)} {G : ℕ → (E →L[ℝ] E)} {Ge : E →L[ℝ] E}
    (hGe : IsUnit Ge) {u v s' s q : ∀ N, Ω N → E}
    (hGh : TendstoInProb P atTop Gh Ge) (hG : Tendsto G atTop (𝓝 Ge))
    (hu : ∀ᶠ N in atTop, ∀ ω, IsUnit (Gh N ω) → u N ω = Ring.inverse (Gh N ω) (s' N ω + q N ω))
    (hv : ∀ᶠ N in atTop, ∀ ω, G N (v N ω) = s N ω)
    (hvO : IsBigOP P atTop v 1) (hs : IsLittleOP P atTop (fun N ω => s' N ω - s N ω) 1)
    (hq : IsLittleOP P atTop q 1) : IsLittleOP P atTop (fun N ω => u N ω - v N ω) 1 := by
  set B : (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E := ContinuousLinearMap.id ℝ (E →L[ℝ] E)
  obtain ⟨U, hU⟩ := hGe
  have hinv : TendstoInProb P atTop (fun N ω => Ring.inverse (Gh N ω)) (Ring.inverse Ge) := by
    rw [← hU] at hGh ⊢; exact hGh.continuousAt_comp (NormedRing.inverse_continuousAt U)
  have hinvO : IsBigOP P atTop (fun N ω => Ring.inverse (Gh N ω)) 1 := hinv.isBigOP
  have h1 : IsLittleOP P atTop (fun N ω => B (Ring.inverse (Gh N ω)) (s' N ω - s N ω)) (1 * 1) :=
    hinvO.bilin_isLittleOP B hs
  have h2 : IsLittleOP P atTop (fun N ω => B (Ring.inverse (Gh N ω)) (q N ω)) (1 * 1) :=
    hinvO.bilin_isLittleOP B hq
  have hprod : TendstoInProb P atTop (fun N ω => Ring.inverse (Gh N ω) * G N - 1) (Ring.inverse Ge * Ge - 1) :=
    (hinv.bilin (ContinuousLinearMap.mul ℝ (E →L[ℝ] E)) (tendstoInProb_of_tendsto hG)).sub
      (tendstoInProb_const 1)
  have hzero : Ring.inverse Ge * Ge - 1 = 0 := by
    rw [← hU, Ring.inverse_unit, Units.inv_mul, sub_self]
  rw [hzero, tendstoInProb_zero_iff] at hprod
  have h3 : IsLittleOP P atTop (fun N ω => B (Ring.inverse (Gh N ω) * G N - 1) (v N ω)) (1 * 1) :=
    hprod.bilin B hvO
  simp only [mul_one] at h1 h2 h3
  refine isLittleOP_of_eq_on (fun N => {ω | IsUnit (Gh N ω)}) (tendsto_measure_not_isUnit ⟨U, hU⟩ hGh) ?_
    ((h1.add h2).add h3)
  filter_upwards [hu, hv] with N hNu hNv ω hω
  obtain ⟨V, hV⟩ := hω
  simp only [B, ContinuousLinearMap.id_apply]
  rw [hNu ω ⟨V, hV⟩, map_add, map_sub]
  have e : (Ring.inverse (Gh N ω) * G N - 1) (v N ω) = Ring.inverse (Gh N ω) (s N ω) - v N ω := by
    rw [← hNv ω]; rfl
  rw [e]; abel

end Abstract

end Microergodic

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d J : ℕ}

/-- `toEuclideanCLM` maps the matrix inverse to `Ring.inverse`. -/
lemma toEuclideanCLM_inv {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ = Ring.inverse (Matrix.toEuclideanCLM (𝕜 := ℝ) A) := by
  rw [Matrix.nonsing_inv_eq_ringInverse]
  exact map_ringInverse (Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ)) A

lemma isUnit_toEuclideanCLM_iff {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) :
    IsUnit (Matrix.toEuclideanCLM (𝕜 := ℝ) A) ↔ IsUnit A.det := by
  rw [← Matrix.isUnit_iff_isUnit_det]
  exact isUnit_map_iff (Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ)) A

/-- `det(D^{-1/2}HD^{-1/2}) ≠ 0` forces every `D_{jj} > 0`. -/
lemma gramDiag_pos_of_normGram {ι : Type*} {p : ℕ} (K : Finset ι) (a : ι → Fin p → ℝ)
    (h : IsUnit (normGram K a).det) (j : Fin p) : 0 < gramDiag K a j := by
  have h0 : 0 ≤ gramDiag K a j := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases h0.lt_or_eq with h1 | h1
  · exact h1
  · exfalso
    rw [normGram, det_mul, det_mul, invSqrtD, det_diagonal] at h
    have hp : (∏ i, (Real.sqrt (gramDiag K a i))⁻¹) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by rw [← h1, Real.sqrt_zero, _root_.inv_zero])
    rw [hp, zero_mul, zero_mul] at h
    exact not_isUnit_zero h

/-- **The facts of steps (c)–(d) of Proposition `prop:onestep`** (given the pilot rate): with `T = D^{e1/2}`,
* `gram`: `Ĝ = T⁻¹𝓗^c(θ̃)T⁻¹ → G_e` in probability;
* `fluct`: `T⁻¹{∑_k ∇^c m_k(θ̃)(Z_k - m_k(θ)) - ∑_k a^e(k)(Z⁰_k - a(k)ᵀμ)} = o_P(1)`;
* `quad`: `T⁻¹∑_k ∇^c m_k(θ̃)q_k = o_P(1)`. -/
structure OneStepLinFacts (D : ContDesign d J) (f : Freq d → ℝ) [IsFiniteMeasure (spectralMeasure volume f)]
    (bF : ℝ → Fin (J + 1) → Freq d → ℝ) (βt : ℕ → (Freq d → ℝ) → ℝ) (β : ℝ) (μ : Fin (J + 1) → ℝ)
    (Ge : Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ) : Prop where
  gram : TendstoInProb (fun _ => gaussianField (spectralMeasure volume f)) atTop
    (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ)
      (D.GhatT bF (spectralMeasure volume f) βt (D.lamC bF β μ) N ω)) (Matrix.toEuclideanCLM (𝕜 := ℝ) Ge)
  fluct : IsLittleOP (fun _ => gaussianField (spectralMeasure volume f)) atTop
    (fun N ω => (WithLp.toLp 2 (invSqrtD (D.K N) (D.aE (D.lamC bF β μ) N) *ᵥ
      (∑ k ∈ D.K N, D.resT bF (spectralMeasure volume f) βt β μ N ω k •
          D.gcT bF (spectralMeasure volume f) βt N ω k -
        ∑ k ∈ D.K N, (‖D.X (spectralMeasure volume f) k ω‖ ^ 2 / D.B0 k - D.a k ⬝ᵥ μ) •
          D.aE (D.lamC bF β μ) N k)) : EuclideanSpace ℝ (Fin (J + 2)))) 1
  quad : IsLittleOP (fun _ => gaussianField (spectralMeasure volume f)) atTop
    (fun N ω => (WithLp.toLp 2 (invSqrtD (D.K N) (D.aE (D.lamC bF β μ) N) *ᵥ
      ∑ k ∈ D.K N, D.qT bF (spectralMeasure volume f) βt β μ N ω k •
        D.gcT bF (spectralMeasure volume f) βt N ω k) : EuclideanSpace ℝ (Fin (J + 2)))) 1

/-- **The field `linearization` of `OneStepCore`** from `OneStepLinFacts` and step (e) (`G_N → G_e ≻ 0`, the oracle
`D^{e1/2}(μ̂^e - (μ,0)) = O_P(1)`). -/
theorem OneStepLinFacts.linearization {D : ContDesign d J} {f : Freq d → ℝ}
    [IsFiniteMeasure (spectralMeasure volume f)] {bF : ℝ → Fin (J + 1) → Freq d → ℝ}
    {βt : ℕ → (Freq d → ℝ) → ℝ} {β : ℝ} {μ : Fin (J + 1) → ℝ} {Ge : Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ}
    (F : OneStepLinFacts D f bF βt β μ Ge)
    (hG : Tendsto (fun N => normGram (D.K N) (D.aE (D.lamC bF β μ) N)) atTop (𝓝 Ge)) (hpos : Ge.PosDef)
    (hvO : IsBigOP (fun _ => gaussianField (spectralMeasure volume f)) atTop
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.aE (D.lamC bF β μ) N))
        (WithLp.toLp 2 (D.estE (spectralMeasure volume f) (D.lamC bF β μ) N ω) -
          WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) μ 0))) 1) :
    IsLittleOP (fun _ => gaussianField (spectralMeasure volume f)) atTop
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.aE (D.lamC bF β μ) N))
        (WithLp.toLp 2 (D.phiC bF (spectralMeasure volume f) βt β μ N ω) -
          (WithLp.toLp 2 (D.estE (spectralMeasure volume f) (D.lamC bF β μ) N ω) -
            WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) μ 0)))) 1 := by
  set T := fun N => sqrtD (D.K N) (D.aE (D.lamC bF β μ) N)
  set Ti := fun N => invSqrtD (D.K N) (D.aE (D.lamC bF β μ) N)
  set E := EuclideanSpace ℝ (Fin (J + 2))
  have hGeU : IsUnit (Matrix.toEuclideanCLM (𝕜 := ℝ) Ge) :=
    (isUnit_toEuclideanCLM_iff Ge).2 (isUnit_iff_ne_zero.2 hpos.det_pos.ne')
  -- eventually `G_N` is invertible
  have hdetG : ∀ᶠ N in atTop, IsUnit (normGram (D.K N) (D.aE (D.lamC bF β μ) N)).det := by
    have h := ((continuous_id.matrix_det).tendsto Ge).comp hG
    filter_upwards [h.eventually (isOpen_ne.mem_nhds hpos.det_pos.ne')] with N hN
    exact isUnit_iff_ne_zero.2 hN
  have hD : ∀ᶠ N in atTop, ∀ j, 0 < gramDiag (D.K N) (D.aE (D.lamC bF β μ) N) j :=
    hdetG.mono fun N hN j => gramDiag_pos_of_normGram _ _ hN j
  set u : ∀ N, (Freq d → ℝ) → E := fun N ω => WithLp.toLp 2 (T N *ᵥ D.phiC bF (spectralMeasure volume f) βt β μ N ω)
  set v : ∀ N, (Freq d → ℝ) → E := fun N ω =>
    WithLp.toLp 2 (T N *ᵥ (D.estE (spectralMeasure volume f) (D.lamC bF β μ) N ω - Fin.snoc (α := fun _ => ℝ) μ 0))
  set s' : ∀ N, (Freq d → ℝ) → E := fun N ω =>
    WithLp.toLp 2 (Ti N *ᵥ ∑ k ∈ D.K N, D.resT bF (spectralMeasure volume f) βt β μ N ω k • D.gcT bF (spectralMeasure volume f) βt N ω k)
  set s : ∀ N, (Freq d → ℝ) → E := fun N ω =>
    WithLp.toLp 2 (Ti N *ᵥ ∑ k ∈ D.K N, (‖D.X (spectralMeasure volume f) k ω‖ ^ 2 / D.B0 k - D.a k ⬝ᵥ μ) • D.aE (D.lamC bF β μ) N k)
  set q : ∀ N, (Freq d → ℝ) → E := fun N ω =>
    WithLp.toLp 2 (Ti N *ᵥ ∑ k ∈ D.K N, D.qT bF (spectralMeasure volume f) βt β μ N ω k • D.gcT bF (spectralMeasure volume f) βt N ω k)
  have hvO' : IsBigOP (fun _ => gaussianField (spectralMeasure volume f)) atTop v 1 := by
    refine hvO.congr_norm (Eventually.of_forall fun N ω => ?_)
    simp only [v, T, ← WithLp.toLp_sub, Matrix.toEuclideanCLM_toLp]
  have hs : IsLittleOP (fun _ => gaussianField (spectralMeasure volume f)) atTop (fun N ω => s' N ω - s N ω) 1 := by
    refine F.fluct.congr_norm (Eventually.of_forall fun N ω => ?_)
    simp only [s', s, Ti, mulVec_sub, WithLp.toLp_sub]
  have key := isLittleOP_sub_of_expansion (P := fun _ => gaussianField (spectralMeasure volume f)) hGeU (u := u) (v := v) (s' := s')
    (s := s) (q := q) F.gram ((continuous_toEuclideanCLM.tendsto Ge).comp hG) ?_ ?_ hvO' hs F.quad
  · refine key.congr_norm (Eventually.of_forall fun N ω => ?_)
    simp only [u, v, T, ← WithLp.toLp_sub, Matrix.toEuclideanCLM_toLp, mulVec_sub]
  · filter_upwards [hD] with N hN ω hω
    rw [isUnit_toEuclideanCLM_iff] at hω
    simp only [u, s', q, T, Ti]
    rw [← toEuclideanCLM_inv, ← WithLp.toLp_add, Matrix.toEuclideanCLM_toLp, ← mulVec_add,
      ← Finset.sum_add_distrib, sqrtD_phiC_eq D bF (spectralMeasure volume f) βt β μ (D.lamC bF β μ) N ω hN hω]
    simp_rw [add_smul]
  · filter_upwards [hD, hdetG] with N hN hG' ω
    simp only [v, s, T, Ti, Function.comp_apply, Matrix.toEuclideanCLM_toLp]
    rw [sqrtD_estE_sub_eq D (spectralMeasure volume f) (D.lamC bF β μ) μ N ω hN hG', mulVec_mulVec, mul_nonsing_inv _ hG', one_mulVec]

end Microergodic
