import Mathlib
import Microergodic.Grid.GridPilot
import Microergodic.Theorem4.Linearization
import Microergodic.Theorem4.Recentering
import Microergodic.Theorem4.Measurability

/-!
# The field `onestep` of `GridBInputs`: steps (a)–(d) of Proposition `prop:onestep` on the grid
(paper: Section `app:gridbeta`, proof of Theorem 5(b): "Follow the proof of Proposition
`prop:onestep` with the gridded coefficients `X^h_k`, the gridded bases `B^h_j(·;β)`, … In steps (a), (c) and (d),
every factor `1 + log|k|` … becomes `1 + log(1/h)` … all orders in those steps are unchanged")

The algebra of steps (a) and "Centered coordinates" (`Theorem4.StepA`) and the assembly with step (e) (`Theorem4.Linearization`) are carried
over to the grid, as functions of the data vector `y`:

* `GridDesign.phiC_eq_expansion`: on `{𝓗(θ̃) invertible}`, `φ = 𝓗^c(θ̃)⁻¹∑_k ∇^c m_k(θ̃){(Z_k - m_k(θ)) + q_k}`;
* `GridDesign.sqrtD_phiC_eq`, `GridDesign.sqrtD_estE_sub_eq`: normalized by `D^{e1/2}`;
* `GridOneStepLinFacts.linearization`: **the field `linearization`** of `GridOneStepFacts` from the hypotheses
  `gram` (`Ĝ → G_{e,c}` in probability), `fluct` (random regressors, step (d)) and `quad` (quadratic remainders,
  step (c)), with step (e) (`thm_grid_clt_ext`);
* `GridModelD.recenter_of_linearization`: **the field `recenter`** from `linearization`, step (e) and the rate
  `log N(μ̃_0 - μ_0) = o_P(1)` of step (b) (`D_{N,00} = #𝒦_N ≍ N^d`, `D^e_{N,ββ} ≥ cN^d`);
* `GridModelD.aemeasurable_oneStep`: **the field `measurable`**, when `β' ↦ B^h_j(k; β')` is measurable.

**Hypotheses remaining** (`GridOneStepCoreM`, given the pilot rate): `lin` (`gram`, `fluct`, `quad`) and `mu0`.
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean Finset Asymptotics
open scoped Real Topology

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d J : ℕ}

namespace GridDesign

variable (D : GridDesign d J) (bF : ℝ → Fin (J + 1) → Freq d → ℝ) (βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ)
  (β : ℝ) (μ : Fin (J + 1) → ℝ)

/-- The pilot `θ̃ = (μ̃, β̃)`. -/
noncomputable def thetaT (N : ℕ) (y : Fin (D.n N) → ℝ) : Fin (J + 2) → ℝ :=
  Fin.snoc (α := fun _ => ℝ) (D.muAt bF (βt N y) N y) (βt N y)

/-- The centering matrix `𝖰 = I + 2μ̃_0 log N e_βe_0ᵀ` at the pilot. -/
noncomputable def Qc (N : ℕ) (y : Fin (D.n N) → ℝ) : Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ :=
  centerMat 0 (Fin.last _) (2 * D.muAt bF (βt N y) N y 0 * Real.log (D.R N))

/-- The gradient `∇m_k(θ̃)`. -/
noncomputable def gT (N : ℕ) (y : Fin (D.n N) → ℝ) (k : Fin d → ℤ) : Fin (J + 2) → ℝ :=
  D.gradM bF (βt N y) N (D.muAt bF (βt N y) N y) k

/-- The centered gradient `∇^c m_k(θ̃) = 𝖰∇m_k(θ̃)`. -/
noncomputable def gcT (N : ℕ) (y : Fin (D.n N) → ℝ) (k : Fin d → ℤ) : Fin (J + 2) → ℝ :=
  D.Qc bF βt N y *ᵥ D.gT bF βt N y k

/-- `Z_k - m_k(θ) = (|X^h_k|² - ∑_j μ_jB^h_j(k; β))/B^h_0(k; β̃)`. -/
noncomputable def resT (N : ℕ) (y : Fin (D.n N) → ℝ) (k : Fin d → ℤ) : ℝ :=
  Complex.normSq (coefVal (D.w N k) y) / D.Bb bF (βt N y) N 0 k -
    ∑ j, μ j * D.Bb bF β N j k / D.Bb bF (βt N y) N 0 k

/-- The Taylor remainder `q_k = m_k(θ) - m_k(θ̃) - ∇m_k(θ̃)ᵀ(θ - θ̃)`. -/
noncomputable def qT (N : ℕ) (y : Fin (D.n N) → ℝ) (k : Fin d → ℤ) : ℝ :=
  ∑ j, μ j * D.Bb bF β N j k / D.Bb bF (βt N y) N 0 k -
    D.ab bF (βt N y) N k ⬝ᵥ D.muAt bF (βt N y) N y -
      D.gT bF βt N y k ⬝ᵥ (Fin.snoc (α := fun _ => ℝ) μ β - D.thetaT bF βt N y)

/-- The normalized random Gram matrix `Ĝ = D^{e,-1/2}𝓗^c(θ̃)D^{e,-1/2}`. -/
noncomputable def GhatT (lam : ℕ → (Fin d → ℤ) → ℝ) (N : ℕ) (y : Fin (D.n N) → ℝ) :
    Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ :=
  invSqrtD (D.K N) (D.aE lam N) * gramOn (D.K N) (D.gcT bF βt N y) * invSqrtD (D.K N) (D.aE lam N)

/-- `φ = 𝖰(-c)ᵀ(θ̂ - θ)`. -/
theorem phiC_eq_centerMat (N : ℕ) (y : Fin (D.n N) → ℝ) :
    D.phiC bF βt β μ N y = (centerMat 0 (Fin.last _) (-(2 * D.muAt bF (βt N y) N y 0 *
      Real.log (D.R N))))ᵀ *ᵥ (D.oneStep bF βt N y - Fin.snoc (α := fun _ => ℝ) μ β) := by
  funext i
  induction i using Fin.lastCases with
  | last =>
    rw [centerMat_transpose_mulVec_apply_ne _ _ (fin_zero_ne_last).symm]
    simp [GridDesign.phiC, GridDesign.betaHat]
  | cast j =>
    by_cases hj : j = 0
    · subst hj
      have h0 : (0 : Fin (J + 1)).castSucc = (0 : Fin (J + 2)) := rfl
      rw [h0, centerMat_transpose_mulVec_apply_zero]
      simp only [GridDesign.phiC, GridDesign.muHat, GridDesign.betaHat, Pi.sub_apply, Fin.snoc_last]
      rw [← h0, Fin.snoc_castSucc, Fin.snoc_castSucc]
      simp only [ite_true]
      ring
    · have hne : j.castSucc ≠ (0 : Fin (J + 2)) := fun h => hj (by
        rw [show (0 : Fin (J + 2)) = (0 : Fin (J + 1)).castSucc from rfl] at h; exact Fin.castSucc_injective _ h)
      rw [centerMat_transpose_mulVec_apply_ne _ _ hne]
      simp [GridDesign.phiC, GridDesign.muHat, hj]

lemma oneStep_resid_decomp (N : ℕ) (y : Fin (D.n N) → ℝ) (k : Fin d → ℤ) :
    Complex.normSq (coefVal (D.w N k) y) / D.Bb bF (βt N y) N 0 k - D.ab bF (βt N y) N k ⬝ᵥ D.muAt bF (βt N y) N y =
      D.resT bF βt β μ N y k + 0 + D.gT bF βt N y k ⬝ᵥ
        (Fin.snoc (α := fun _ => ℝ) μ β - D.thetaT bF βt N y) + D.qT bF βt β μ N y k := by
  simp only [GridDesign.resT, GridDesign.qT]; ring

/-- **Equation `(eq:onestep)` in centered coordinates** on the grid. -/
theorem phiC_eq_expansion (N : ℕ) (y : Fin (D.n N) → ℝ) (hH : IsUnit (gramOn (D.K N) (D.gT bF βt N y)).det) :
    D.phiC bF βt β μ N y = (gramOn (D.K N) (D.gcT bF βt N y))⁻¹ *ᵥ
      ∑ k ∈ D.K N, (D.resT bF βt β μ N y k + D.qT bF βt β μ N y k) • D.gcT bF βt N y k := by
  set c := 2 * D.muAt bF (βt N y) N y 0 * Real.log (D.R N)
  have hexp := onestep_expansion (D.K N) (D.gT bF βt N y)
    (fun k => Complex.normSq (coefVal (D.w N k) y) / D.Bb bF (βt N y) N 0 k)
    (fun k => D.ab bF (βt N y) N k ⬝ᵥ D.muAt bF (βt N y) N y)
    (D.resT bF βt β μ N y) (fun _ => 0) (D.qT bF βt β μ N y)
    (D.thetaT bF βt N y) (Fin.snoc (α := fun _ => ℝ) μ β) hH
    (fun k _ => D.oneStep_resid_decomp bF βt β μ N y k)
  have hos : D.oneStep bF βt N y - Fin.snoc (α := fun _ => ℝ) μ β =
      (gramOn (D.K N) (D.gT bF βt N y))⁻¹ *ᵥ
        ∑ k ∈ D.K N, (D.resT bF βt β μ N y k + D.qT bF βt β μ N y k) • D.gT bF βt N y k := by
    have := hexp
    simp only [add_zero] at this
    rw [← this]; rfl
  have hQ : IsUnit (centerMat (0 : Fin (J + 2)) (Fin.last _) c).det :=
    isUnit_det_centerMat fin_zero_ne_last c
  rw [D.phiC_eq_centerMat, hos, centered_onestep (D.K N) _ hQ, mulVec_mulVec, centerMat_transpose_mul,
    one_mulVec]
  rfl

lemma gramOn_gcT (N : ℕ) (y : Fin (D.n N) → ℝ) :
    gramOn (D.K N) (D.gcT bF βt N y) = D.Qc bF βt N y * gramOn (D.K N) (D.gT bF βt N y) * (D.Qc bF βt N y)ᵀ :=
  gramOn_mulVec_left _ _ _

lemma isUnit_gT_of_GhatT (lam : ℕ → (Fin d → ℤ) → ℝ) (N : ℕ) (y : Fin (D.n N) → ℝ)
    (h : IsUnit (D.GhatT bF βt lam N y).det) : IsUnit (gramOn (D.K N) (D.gT bF βt N y)).det := by
  have h1 := isUnit_det_of_conj _ _ h
  rw [gramOn_gcT, det_mul, det_mul, det_transpose] at h1
  exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left h1)

/-- **Normalized expansion** on the grid. -/
theorem sqrtD_phiC_eq (lam : ℕ → (Fin d → ℤ) → ℝ) (N : ℕ) (y : Fin (D.n N) → ℝ)
    (hD : ∀ j, 0 < gramDiag (D.K N) (D.aE lam N) j) (h : IsUnit (D.GhatT bF βt lam N y).det) :
    sqrtD (D.K N) (D.aE lam N) *ᵥ D.phiC bF βt β μ N y =
      (D.GhatT bF βt lam N y)⁻¹ *ᵥ (invSqrtD (D.K N) (D.aE lam N) *ᵥ
        ∑ k ∈ D.K N, (D.resT bF βt β μ N y k + D.qT bF βt β μ N y k) • D.gcT bF βt N y k) := by
  rw [D.phiC_eq_expansion bF βt β μ N y (D.isUnit_gT_of_GhatT bF βt lam N y h)]
  exact sqrtD_inv_mulVec _ _ _ (sqrtD_mul_invSqrtD _ _ hD) (invSqrtD_mul_sqrtD _ _ hD)
    (isUnit_det_of_conj _ _ h) _

/-- **The oracle of step (e)** on the grid, normalized. -/
theorem sqrtD_estE_sub_eq (lam : ℕ → (Fin d → ℤ) → ℝ) (N : ℕ) (y : Fin (D.n N) → ℝ)
    (hD : ∀ j, 0 < gramDiag (D.K N) (D.aE lam N) j) (h : IsUnit (normGram (D.K N) (D.aE lam N)).det) :
    sqrtD (D.K N) (D.aE lam N) *ᵥ (D.estE lam N y - Fin.snoc (α := fun _ => ℝ) μ 0) =
      (normGram (D.K N) (D.aE lam N))⁻¹ *ᵥ (invSqrtD (D.K N) (D.aE lam N) *ᵥ
        ∑ k ∈ D.K N, (Complex.normSq (coefVal (D.w N k) y) / D.B0 N k - D.a N k ⬝ᵥ μ) • D.aE lam N k) := by
  have hH : IsUnit (gramOn (D.K N) (D.aE lam N)).det := isUnit_det_of_conj _ _ h
  have hθ : ∀ k, D.aE lam N k ⬝ᵥ Fin.snoc (α := fun _ => ℝ) μ 0 = D.a N k ⬝ᵥ μ := fun k => by
    simp only [GridDesign.aE, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, mul_zero,
      add_zero]
  have hsum : D.estE lam N y - Fin.snoc (α := fun _ => ℝ) μ 0 = (gramOn (D.K N) (D.aE lam N))⁻¹ *ᵥ
      ∑ k ∈ D.K N, (Complex.normSq (coefVal (D.w N k) y) / D.B0 N k - D.a N k ⬝ᵥ μ) • D.aE lam N k := by
    have e1 : Fin.snoc (α := fun _ => ℝ) μ 0 = (gramOn (D.K N) (D.aE lam N))⁻¹ *ᵥ
        (gramOn (D.K N) (D.aE lam N) *ᵥ Fin.snoc (α := fun _ => ℝ) μ 0) := by
      rw [mulVec_mulVec, nonsing_inv_mul _ hH, one_mulVec]
    rw [GridDesign.estE, lsPgram, e1, ← mulVec_sub, gramOn_mulVec]
    congr 1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hθ, sub_smul]
  rw [hsum]
  exact sqrtD_inv_mulVec _ _ _ (sqrtD_mul_invSqrtD _ _ hD) (invSqrtD_mul_sqrtD _ _ hD) hH _

end GridDesign

/-- **The facts of steps (c)–(d) of Proposition `prop:onestep` on the grid** (given the pilot rate), `T = D^{e1/2}`:
* `gram`: `Ĝ = T⁻¹𝓗^c(θ̃)T⁻¹ → G_{e,c}` in probability;
* `fluct`: `T⁻¹{∑_k ∇^c m_k(θ̃)(Z_k - m_k(θ)) - ∑_k a^e(k)(Z⁰_k - a(k)ᵀμ)} = o_P(1)`;
* `quad`: `T⁻¹∑_k ∇^c m_k(θ̃)q_k = o_P(1)`. -/
structure GridOneStepLinFacts (D : GridDesign d J) (bF : ℝ → Fin (J + 1) → Freq d → ℝ)
    (βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ) (β : ℝ) (μ : Fin (J + 1) → ℝ)
    (Ge : Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} (P : (N : ℕ) → Measure (Ω N))
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N))) : Prop where
  gram : TendstoInProb P atTop
    (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (D.GhatT bF βt (D.lamC bF β μ) N (ξ N ω).ofLp))
    (Matrix.toEuclideanCLM (𝕜 := ℝ) Ge)
  fluct : IsLittleOP P atTop
    (fun N ω => (WithLp.toLp 2 (invSqrtD (D.K N) (D.aE (D.lamC bF β μ) N) *ᵥ
      (∑ k ∈ D.K N, D.resT bF βt β μ N (ξ N ω).ofLp k • D.gcT bF βt N (ξ N ω).ofLp k -
        ∑ k ∈ D.K N, (Complex.normSq (coefVal (D.w N k) (ξ N ω).ofLp) / D.B0 N k - D.a N k ⬝ᵥ μ) •
          D.aE (D.lamC bF β μ) N k)) : EuclideanSpace ℝ (Fin (J + 2)))) 1
  quad : IsLittleOP P atTop
    (fun N ω => (WithLp.toLp 2 (invSqrtD (D.K N) (D.aE (D.lamC bF β μ) N) *ᵥ
      ∑ k ∈ D.K N, D.qT bF βt β μ N (ξ N ω).ofLp k • D.gcT bF βt N (ξ N ω).ofLp k) :
        EuclideanSpace ℝ (Fin (J + 2)))) 1

/-- **The field `linearization` of `GridOneStepFacts`** from `GridOneStepLinFacts` and step (e). -/
theorem GridOneStepLinFacts.linearization {D : GridDesign d J} {bF : ℝ → Fin (J + 1) → Freq d → ℝ}
    {βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ} {β : ℝ} {μ : Fin (J + 1) → ℝ} {Ge : Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ}
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    {ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N))}
    (F : GridOneStepLinFacts D bF βt β μ Ge P ξ)
    (hG : Tendsto (fun N => normGram (D.K N) (D.aE (D.lamC bF β μ) N)) atTop (𝓝 Ge)) (hpos : Ge.PosDef)
    (hvO : IsBigOP P atTop
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.aE (D.lamC bF β μ) N))
        (WithLp.toLp 2 (D.estE (D.lamC bF β μ) N (ξ N ω).ofLp) -
          WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) μ 0))) 1) :
    IsLittleOP P atTop
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.aE (D.lamC bF β μ) N))
        (WithLp.toLp 2 (D.phiC bF βt β μ N (ξ N ω).ofLp) -
          (WithLp.toLp 2 (D.estE (D.lamC bF β μ) N (ξ N ω).ofLp) -
            WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) μ 0)))) 1 := by
  set T := fun N => sqrtD (D.K N) (D.aE (D.lamC bF β μ) N)
  set Ti := fun N => invSqrtD (D.K N) (D.aE (D.lamC bF β μ) N)
  set E := EuclideanSpace ℝ (Fin (J + 2))
  have hGeU : IsUnit (Matrix.toEuclideanCLM (𝕜 := ℝ) Ge) :=
    (isUnit_toEuclideanCLM_iff Ge).2 (isUnit_iff_ne_zero.2 hpos.det_pos.ne')
  have hdetG : ∀ᶠ N in atTop, IsUnit (normGram (D.K N) (D.aE (D.lamC bF β μ) N)).det := by
    have h := ((continuous_id.matrix_det).tendsto Ge).comp hG
    filter_upwards [h.eventually (isOpen_ne.mem_nhds hpos.det_pos.ne')] with N hN
    exact isUnit_iff_ne_zero.2 hN
  have hD : ∀ᶠ N in atTop, ∀ j, 0 < gramDiag (D.K N) (D.aE (D.lamC bF β μ) N) j :=
    hdetG.mono fun N hN j => gramDiag_pos_of_normGram _ _ hN j
  set u : ∀ N, Ω N → E := fun N ω => WithLp.toLp 2 (T N *ᵥ D.phiC bF βt β μ N (ξ N ω).ofLp)
  set v : ∀ N, Ω N → E := fun N ω =>
    WithLp.toLp 2 (T N *ᵥ (D.estE (D.lamC bF β μ) N (ξ N ω).ofLp - Fin.snoc (α := fun _ => ℝ) μ 0))
  set s' : ∀ N, Ω N → E := fun N ω =>
    WithLp.toLp 2 (Ti N *ᵥ ∑ k ∈ D.K N, D.resT bF βt β μ N (ξ N ω).ofLp k • D.gcT bF βt N (ξ N ω).ofLp k)
  set s : ∀ N, Ω N → E := fun N ω =>
    WithLp.toLp 2 (Ti N *ᵥ ∑ k ∈ D.K N, (Complex.normSq (coefVal (D.w N k) (ξ N ω).ofLp) / D.B0 N k -
      D.a N k ⬝ᵥ μ) • D.aE (D.lamC bF β μ) N k)
  set q : ∀ N, Ω N → E := fun N ω =>
    WithLp.toLp 2 (Ti N *ᵥ ∑ k ∈ D.K N, D.qT bF βt β μ N (ξ N ω).ofLp k • D.gcT bF βt N (ξ N ω).ofLp k)
  have hvO' : IsBigOP P atTop v 1 := by
    refine hvO.congr_norm (Eventually.of_forall fun N ω => ?_)
    simp only [v, T, ← WithLp.toLp_sub, Matrix.toEuclideanCLM_toLp]
  have hs : IsLittleOP P atTop (fun N ω => s' N ω - s N ω) 1 := by
    refine F.fluct.congr_norm (Eventually.of_forall fun N ω => ?_)
    simp only [s', s, Ti, mulVec_sub, WithLp.toLp_sub]
  have key := isLittleOP_sub_of_expansion (P := P) hGeU (u := u) (v := v) (s' := s')
    (s := s) (q := q) F.gram ((continuous_toEuclideanCLM.tendsto Ge).comp hG) ?_ ?_ hvO' hs F.quad
  · refine key.congr_norm (Eventually.of_forall fun N ω => ?_)
    simp only [u, v, T, ← WithLp.toLp_sub, Matrix.toEuclideanCLM_toLp, mulVec_sub]
  · filter_upwards [hD] with N hN ω hω
    rw [isUnit_toEuclideanCLM_iff] at hω
    simp only [u, s', q, T, Ti]
    rw [← toEuclideanCLM_inv, ← WithLp.toLp_add, Matrix.toEuclideanCLM_toLp, ← mulVec_add,
      ← Finset.sum_add_distrib, D.sqrtD_phiC_eq bF βt β μ (D.lamC bF β μ) N (ξ N ω).ofLp hN hω]
    simp_rw [add_smul]
  · filter_upwards [hD, hdetG] with N hN hG' ω
    simp only [v, s, T, Ti, Function.comp_apply, Matrix.toEuclideanCLM_toLp]
    rw [D.sqrtD_estE_sub_eq μ (D.lamC bF β μ) N (ξ N ω).ofLp hN hG', mulVec_mulVec, mul_nonsing_inv _ hG',
      one_mulVec]

namespace GridModelD

variable {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ}
  {𝓑 : Set ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : GridModelD D f μ bF eF ℓ 𝓑 β γ γR)
include M

/-- `D_{N,00} = #𝒦_N` (`a^h_0 ≡ 1`). -/
lemma gramDiag_a_zero (N : ℕ) : gramDiag (D.K N) (D.a N) 0 = ((D.K N).card : ℝ) := by
  have hP := M.P.positivity
  rw [gramDiag, Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : D.a N k 0 = 1 := div_self (hP.B0_pos N k).ne'
  rw [this]; norm_num

/-- `D^e_{00} ≥ cN^d`. -/
lemma D00_lower : ∃ c > 0, ∀ᶠ N in atTop, c * D.R N ^ d ≤ gramDiag (D.K N) (D.aE (D.lamC bF β μ) N) 0 := by
  have W := M.P.gridWindowFacts
  have X := M.P.expansion_of_smoothing W M.P.gridJetSmoothing
  obtain ⟨c, hc, hD⟩ := M.P.diag_rate_of_expansion W X 0
  have hd : (0 : ℝ) < d := by exact_mod_cast M.model.d_pos
  have hγ0 : γ 0 < (d : ℝ) / 2 := by rw [M.model.gamma_zero]; positivity
  simp only [hγ0, ite_true] at hD
  rw [M.model.gamma_zero, mul_zero, zero_sub] at hD
  have hcπ : 0 < D.c * π := mul_pos M.model.design.c_pos Real.pi_pos
  refine ⟨c / (D.c * π) ^ d, by positivity, ?_⟩
  filter_upwards [hD] with N hN
  rw [GridDesign.gramDiag_aE_zero]
  refine le_trans (le_of_eq ?_) hN
  have hh := M.model.design.h_pos N
  rw [M.R_eq, div_pow, Real.rpow_neg hh.le, Real.rpow_natCast]
  field_simp

/-- `√D^e_{00} ≤ C√D^e_{ββ}` eventually. -/
lemma sqrt_D00_le (Λ : GridLambdaFacts D bF (eF β 0) (ℓ β 0) β μ) :
    ∃ C, ∀ᶠ N in atTop, √(gramDiag (D.K N) (D.aE (D.lamC bF β μ) N) 0) ≤
      C * √(gramDiag (D.K N) (D.aE (D.lamC bF β μ) N) (Fin.last _)) := by
  obtain ⟨C, hC0, hC⟩ := M.sum_rpow_le (s := 0) le_rfl (by exact_mod_cast M.model.d_pos)
  obtain ⟨c, hc, hN⟩ := M.diag_lower Λ
  refine ⟨√(C / c), hN.mono fun N h => ?_⟩
  rw [GridDesign.gramDiag_aE_zero, M.gramDiag_a_zero, M.gramDiag_last, ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  have hcard : ((D.K N).card : ℝ) ≤ C * D.R N ^ d := by
    have := hC N
    simp only [neg_zero, Real.rpow_zero, Finset.sum_const, nsmul_eq_mul, mul_one, sub_zero,
      Real.rpow_natCast] at this
    exact this
  have hR := pow_nonneg (M.P.R_pos N).le d
  calc ((D.K N).card : ℝ) ≤ C * D.R N ^ d := hcard
    _ = C / c * (c * D.R N ^ d) := by field_simp
    _ ≤ C / c * ∑ k ∈ D.K N, D.lamC bF β μ N k ^ 2 := by gcongr

/-- **The field `recenter` of `GridOneStepFacts`**, from `linearization`, the oracle bound of step (e), and the rate
`log N(μ̃_0 - μ_0) = o_P(1)` of step (b). -/
theorem recenter_of_linearization (Λ : GridLambdaFacts D bF (eF β 0) (ℓ β 0) β μ)
    {βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ}
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    {ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N))}
    (hlin : IsLittleOP P atTop
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.aE (D.lamC bF β μ) N))
        (WithLp.toLp 2 (D.phiC bF βt β μ N (ξ N ω).ofLp) -
          (WithLp.toLp 2 (D.estE (D.lamC bF β μ) N (ξ N ω).ofLp) -
            WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) μ 0)))) 1)
    (hvO : IsBigOP P atTop
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.aE (D.lamC bF β μ) N))
        (WithLp.toLp 2 (D.estE (D.lamC bF β μ) N (ξ N ω).ofLp) -
          WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) μ 0))) 1)
    (hmu0 : IsLittleOP P atTop
      (fun N ω => Real.log (D.R N) * (D.muAt bF (βt N (ξ N ω).ofLp) N (ξ N ω).ofLp 0 - μ 0)) 1) :
    IsLittleOP P atTop
      (fun N ω => √(gramDiag (D.K N) (D.a N) 0) * (2 * (D.muHat bF βt N (ξ N ω).ofLp 0 -
        D.muAt bF (βt N (ξ N ω).ofLp) N (ξ N ω).ofLp 0) * (D.betaHat bF βt N (ξ N ω).ofLp - β) *
          Real.log (D.R N))) 1 := by
  set lam := D.lamC bF β μ
  set T := fun N => sqrtD (D.K N) (D.aE lam N)
  set D0 := fun N => gramDiag (D.K N) (D.aE lam N) 0
  set Dβ := fun N => gramDiag (D.K N) (D.aE lam N) (Fin.last _)
  set φ := fun N (ω : Ω N) => D.phiC bF βt β μ N (ξ N ω).ofLp
  have huO : IsBigOP P atTop
      (fun N ω => (WithLp.toLp 2 (T N *ᵥ φ N ω) : EuclideanSpace ℝ (Fin (J + 2)))) 1 := by
    have h := hlin.isBigOP.add hvO
    refine h.congr_norm (Eventually.of_forall fun N ω => ?_)
    congr 1
    simp only [T, φ, map_sub, Matrix.toEuclideanCLM_toLp, lam]
    abel
  have hu0 : IsBigOP P atTop (fun N ω => √(D0 N) * φ N ω 0) 1 :=
    huO.of_norm_le 1 (Eventually.of_forall fun N ω => by
      have h := PiLp.norm_apply_le (WithLp.toLp 2 (T N *ᵥ φ N ω) : EuclideanSpace ℝ (Fin (J + 2))) 0
      rw [one_mul]; refine le_trans (le_of_eq ?_) h
      simp [T, sqrtD, mulVec_diagonal, D0])
  have huβ : IsBigOP P atTop (fun N ω => √(Dβ N) * φ N ω (Fin.last _)) 1 :=
    huO.of_norm_le 1 (Eventually.of_forall fun N ω => by
      have h := PiLp.norm_apply_le (WithLp.toLp 2 (T N *ᵥ φ N ω) : EuclideanSpace ℝ (Fin (J + 2))) (Fin.last _)
      rw [one_mul]; refine le_trans (le_of_eq ?_) h
      simp [T, sqrtD, mulVec_diagonal, Dβ])
  have hd : 0 < d := M.model.d_pos
  obtain ⟨c0, hc0, hD0⟩ := M.D00_lower (bF := bF)
  obtain ⟨cβ, hcβ, hDβ⟩ := M.diag_lower Λ
  have hDβ' : ∀ᶠ N in atTop, cβ * D.R N ^ d ≤ Dβ N := hDβ.mono fun N h => by
    simpa [Dβ, M.gramDiag_last, lam] using h
  obtain ⟨C, hC⟩ := M.sqrt_D00_le Λ
  have hr1 := tendsto_log_pow_div_sqrt M.P.R_tendsto 1 hc0 hd hD0
  have hr2 := tendsto_log_pow_div_sqrt M.P.R_tendsto 2 hcβ hd hDβ'
  have hlogpos : ∀ᶠ N in atTop, 0 < Real.log (D.R N) :=
    (Real.tendsto_log_atTop.comp M.P.R_tendsto).eventually_gt_atTop 0
  have hinvlog : IsBigOP P atTop (fun N (_ : Ω N) => (Real.log (D.R N))⁻¹) 1 := by
    have h : Tendsto (fun N => (Real.log (D.R N))⁻¹) atTop (𝓝 0) :=
      (Real.tendsto_log_atTop.comp M.P.R_tendsto).inv_tendsto_atTop
    exact (isLittleOP_of_isLittleO (f := fun N => (Real.log (D.R N))⁻¹) ((isLittleO_one_iff ℝ).2 h)).isBigOP
  have hδ : IsLittleOP P atTop
      (fun N ω => D.muAt bF (βt N (ξ N ω).ofLp) N (ξ N ω).ofLp 0 - μ 0) 1 := by
    have h := hinvlog.smul_isLittleOP hmu0
    simp only [mul_one, smul_eq_mul] at h
    refine h.congr_norm ?_
    filter_upwards [hlogpos] with N hN ω
    rw [← mul_assoc, inv_mul_cancel₀ hN.ne', one_mul]
  have hmuO : IsBigOP P atTop (fun N ω => D.muAt bF (βt N (ξ N ω).ofLp) N (ξ N ω).ofLp 0) 1 := by
    have h := hδ.isBigOP.add (isBigOP_of_isBigO (f := fun _ => μ 0) (isBigO_const_const (μ 0) one_ne_zero atTop)
      (P := P))
    simpa using h
  have hB1 : IsLittleOP P atTop
      (fun N ω => (Real.log (D.R N) ^ 1 / √(D0 N)) * (√(D0 N) * φ N ω 0)) (1 * 1) :=
    (isLittleOP_of_isLittleO (f := fun N => Real.log (D.R N) ^ 1 / √(D0 N))
      ((isLittleO_one_iff ℝ).2 hr1)).smul hu0
  have hB2 : IsLittleOP P atTop
      (fun N ω => D.muAt bF (βt N (ξ N ω).ofLp) N (ξ N ω).ofLp 0 *
        ((Real.log (D.R N) ^ 2 / √(Dβ N)) * (√(Dβ N) * φ N ω (Fin.last _)))) (1 * (1 * 1)) :=
    hmuO.smul_isLittleOP ((isLittleOP_of_isLittleO (f := fun N => Real.log (D.R N) ^ 2 / √(Dβ N))
      ((isLittleO_one_iff ℝ).2 hr2)).smul huβ)
  have hA : IsBigOP P atTop (fun N ω => √(D0 N) * φ N ω (Fin.last _)) 1 := by
    refine huβ.of_norm_le |C| ?_
    filter_upwards [hC] with N hN ω
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [← mul_assoc]
    gcongr
    exact hN.trans (by gcongr; exact le_abs_self C)
  simp only [mul_one] at hB1 hB2
  have hsum := (hB1.add (hB2.const_smul (2 : ℝ))).sub hmu0
  have hfin := hA.smul_isLittleOP hsum
  simp only [mul_one] at hfin
  refine (hfin.const_smul (2 : ℝ)).congr_norm ?_
  filter_upwards [hD0, hDβ', hlogpos] with N h0 hβ hl ω
  have hR := pow_pos (M.P.R_pos N) d
  have hD0p : 0 < √(D0 N) := Real.sqrt_pos.2 (lt_of_lt_of_le (by positivity) h0)
  have hDβp : 0 < √(Dβ N) := Real.sqrt_pos.2 (lt_of_lt_of_le (by positivity) hβ)
  have hφ0 : φ N ω 0 = D.muHat bF βt N (ξ N ω).ofLp 0 - μ 0 -
      2 * D.muAt bF (βt N (ξ N ω).ofLp) N (ξ N ω).ofLp 0 * Real.log (D.R N) *
        (D.betaHat bF βt N (ξ N ω).ofLp - β) := by
    simp only [φ, GridDesign.phiC]
    rw [show (0 : Fin (J + 2)) = (0 : Fin (J + 1)).castSucc from rfl, Fin.snoc_castSucc]
    simp
  have hφβ : φ N ω (Fin.last _) = D.betaHat bF βt N (ξ N ω).ofLp - β := by simp [φ, GridDesign.phiC]
  congr 1
  simp only [smul_eq_mul, hφ0, hφβ, pow_one]
  have e : gramDiag (D.K N) (D.a N) 0 = D0 N := (GridDesign.gramDiag_aE_zero D lam N).symm
  rw [e]
  field_simp
  ring

end GridModelD

/-! ### Measurability -/

lemma measurable_normSq_coefVal {n : ℕ} (w : Fin n → ℂ) :
    Measurable fun y : Fin n → ℝ => Complex.normSq (coefVal w y) :=
  (Complex.continuous_normSq.comp (continuous_finsetSum _ fun i _ => continuous_const.mul
    (Complex.continuous_ofReal.comp (continuous_apply i)))).measurable

/-- The gridded ratio pilot is a measurable function of the data. -/
lemma GridDesign.measurable_pilotRatio (D : GridDesign d J) (η : ℝ) (N : ℕ) : Measurable (D.pilotRatio η N) := by
  unfold GridDesign.pilotRatio GridDesign.logX
  exact measurable_const.mul (measurable_const.mul (Finset.measurable_fun_sum _ fun k _ =>
    (Real.measurable_log.comp (measurable_normSq_coefVal _)).sub
      (Real.measurable_log.comp (measurable_normSq_coefVal _))))

/-- **The gridded one-step estimator is a random variable** (field `measurable` of `GridOneStepFacts`), when the
pilot is measurable and `β' ↦ B^h_j(k; β')` is measurable. -/
theorem GridDesign.aemeasurable_oneStep (D : GridDesign d J) (bF : ℝ → Fin (J + 1) → Freq d → ℝ)
    (hB : ∀ N j k, Measurable fun b => D.Bb bF b N j k) {βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ}
    (hβt : ∀ N, Measurable (βt N))
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    {ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N))} (hξ : ∀ N, AEMeasurable (ξ N) (P N)) (N : ℕ) :
    AEMeasurable (fun ω => WithLp.toLp 2 (D.oneStep bF βt N (ξ N ω).ofLp) :
      Ω N → EuclideanSpace ℝ (Fin (J + 2))) (P N) := by
  have hy : AEMeasurable (fun ω => (ξ N ω).ofLp) (P N) :=
    (PiLp.continuous_ofLp 2 _).measurable.comp_aemeasurable (hξ N)
  have hb : AEMeasurable (fun ω => βt N (ξ N ω).ofLp) (P N) := (hβt N).comp_aemeasurable hy
  have hBb : ∀ j k, AEMeasurable (fun ω => D.Bb bF (βt N (ξ N ω).ofLp) N j k) (P N) := fun j k =>
    (hB N j k).comp_aemeasurable hb
  have hdB : ∀ j k, AEMeasurable (fun ω => D.dBb bF (βt N (ξ N ω).ofLp) N j k) (P N) := fun j k =>
    (measurable_deriv _).comp_aemeasurable hb
  have hab : ∀ k i, AEMeasurable (fun ω => D.ab bF (βt N (ξ N ω).ofLp) N k i) (P N) := fun k i =>
    (hBb i k).div (hBb 0 k)
  have hX : ∀ k, AEMeasurable (fun ω => Complex.normSq (coefVal (D.w N k) (ξ N ω).ofLp)) (P N) := fun k =>
    (measurable_normSq_coefVal _).comp_aemeasurable hy
  have hmu : ∀ i, AEMeasurable (fun ω => D.muAt bF (βt N (ξ N ω).ofLp) N (ξ N ω).ofLp i) (P N) := by
    intro i
    unfold GridDesign.muAt lsPgram
    exact aemeasurable_lsq (D.K N) (fun k _ i => hab k i) (fun k _ => (hX k).div (hBb 0 k)) i
  have hg : ∀ k i, AEMeasurable (fun ω => D.gradM bF (βt N (ξ N ω).ofLp) N
      (D.muAt bF (βt N (ξ N ω).ofLp) N (ξ N ω).ofLp) k i) (P N) := by
    intro k i
    unfold GridDesign.gradM
    refine aemeasurable_snoc (fun i => hab k i) ?_ i
    exact Finset.aemeasurable_fun_sum _ fun j _ => ((hmu j).mul (hdB j k)).div (hBb 0 k)
  refine (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (AEMeasurable.of_eval fun i => ?_)
  unfold GridDesign.oneStep
  simp only [Pi.add_apply]
  refine (aemeasurable_snoc hmu hb i).add ?_
  refine aemeasurable_lsq (D.K N) (fun k _ i => hg k i) (fun k _ => ?_) i
  refine ((hX k).div (hBb 0 k)).sub ?_
  simp only [dotProduct]
  exact Finset.aemeasurable_fun_sum _ fun j _ => (hab k j).mul (hmu j)

/-! ### Assembly: `GridOneStepFacts` from the remaining facts of steps (b)–(d) -/

/-- **The remaining facts of steps (b)–(d) on the grid** (given the pilot rate). -/
structure GridOneStepCoreM (D : GridDesign d J) (bF : ℝ → Fin (J + 1) → Freq d → ℝ)
    (βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ) (β : ℝ) (μ : Fin (J + 1) → ℝ)
    (Ge : Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} (P : (N : ℕ) → Measure (Ω N))
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N))) : Prop where
  /-- steps (c)–(d): `gram`, `fluct`, `quad` -/
  lin : GridOneStepLinFacts D bF βt β μ Ge P ξ
  /-- step (b) for `μ_0`: `log N(μ̃_0 - μ_0) = o_P(1)` -/
  mu0 : IsLittleOP P atTop (fun N ω => Real.log (D.R N) * (D.muAt bF (βt N (ξ N ω).ofLp) N (ξ N ω).ofLp 0 - μ 0)) 1

namespace GridModelD

variable {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ}
  {𝓑 : Set ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : GridModelD D f μ bF eF ℓ 𝓑 β γ γR)
include M

/-- **`GridOneStepFacts` from `GridOneStepCoreM`**, under the model, Lemma `lem:gridlambda` (for step (e)) and the
measurability of `β' ↦ B^h_j(k; β')`. -/
theorem gridOneStepFacts (Λ : GridLambdaFacts D bF (eF β 0) (ℓ β 0) β μ)
    (hB : ∀ N j k, Measurable fun b => D.Bb bF b N j k) {βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ}
    (hβt : ∀ N, Measurable (βt N))
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)] (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N))
    (C : GridOneStepCoreM D bF βt β μ (gridGe (eF β) β γ (ℓ β 0) D.c) P ξ) :
    GridOneStepFacts D bF βt β μ P ξ := by
  have X := M.gridExtRegressorCore Λ
  set Se := (μ 0 ^ 2 * kappaChi D.χ D.L) • (gridGe (eF β) β γ (ℓ β 0) D.c)⁻¹
  obtain ⟨hpos, hclt⟩ := thm_grid_clt_ext D f μ (eF β) β γ γR M.model (D.lamC bF β μ) _ X ξ hξ
    (Y := id) (HasLaw.id (μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin (J + 2))) Se))
  have hvO := GaussianLean.TendstoInDistribution.isBigOP_one hclt
  have hlin := C.lin.linearization X.normGram_tendsto hpos hvO
  exact { linearization := hlin
          recenter := M.recenter_of_linearization Λ hlin hvO C.mu0
          measurable := D.aemeasurable_oneStep bF hB hβt (fun N => (hξ N).aemeasurable) }

end GridModelD

end Microergodic
