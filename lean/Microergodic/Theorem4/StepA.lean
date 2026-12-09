import Mathlib
import Microergodic.Theorem4.OneStepReduction

/-!
# Proposition `prop:onestep`, step (a) and "Centered coordinates", for the actual one-step estimator
(paper: proof of Proposition `prop:onestep`, (a) "Exact expansion", equation `(eq:onestep)`,
"Centered coordinates")

For the one-step estimator `θ̂ = θ̃ + 𝓗(θ̃)⁻¹∑_k ∇m_k(θ̃){Z_k - m_k(θ̃)}` (`ContDesign.oneStep`) with the pilot
`θ̃ = (μ̃, β̃)`:

* `phiC_eq_centerMat`: `φ = 𝖰^{-ᵀ}(θ̂ - θ)` with `𝖰 = I + 2μ̃_0 log N e_βe_0ᵀ` (always);
* `phiC_eq_expansion`: if `𝓗(θ̃)` is invertible, `φ = 𝓗^c(θ̃)⁻¹∑_k ∇^c m_k(θ̃){(Z_k - m_k(θ)) + q_k}` with
  `m_k(θ) = ∑_j μ_jB_j(k; β)/B_0(k; β̃)` and the Taylor remainder `q_k = m_k(θ) - m_k(θ̃) - ∇m_k(θ̃)ᵀ(θ - θ̃)`;
* `sqrtD_phiC_eq`: normalized by `D^{e1/2}` (any positive diagonal), `D^{e1/2}φ = Ĝ⁻¹ D^{e,-1/2}∑_k ∇^c m_k{…}` with the
  normalized random Gram matrix `Ĝ = D^{e,-1/2}𝓗^c(θ̃)D^{e,-1/2}`;
* `sqrtD_estE_sub_eq`: the oracle of step (e), `D^{e1/2}(μ̂^e - (μ, 0)) = G_N⁻¹D^{e,-1/2}∑_k a^e(k)(Z⁰_k - a(k)ᵀμ)`.
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean Finset
open scoped Real Topology

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d J : ℕ}

namespace ContDesign

variable (D : ContDesign d J) (bF : ℝ → Fin (J + 1) → Freq d → ℝ) (μs : Measure (Freq d)) [IsFiniteMeasure μs]
  (βt : ℕ → (Freq d → ℝ) → ℝ) (β : ℝ) (μ : Fin (J + 1) → ℝ)

/-- The pilot `θ̃ = (μ̃, β̃)`. -/
noncomputable def thetaT (N : ℕ) (ω : Freq d → ℝ) : Fin (J + 2) → ℝ :=
  Fin.snoc (α := fun _ => ℝ) (D.muAt bF μs (βt N ω) N ω) (βt N ω)

/-- The centering matrix `𝖰 = I + 2μ̃_0 log N e_βe_0ᵀ` at the pilot. -/
noncomputable def Qc (N : ℕ) (ω : Freq d → ℝ) : Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ :=
  centerMat 0 (Fin.last _) (2 * D.muAt bF μs (βt N ω) N ω 0 * Real.log (D.R N))

/-- The gradient `∇m_k(θ̃)`. -/
noncomputable def gT (N : ℕ) (ω : Freq d → ℝ) (k : Fin d → ℤ) : Fin (J + 2) → ℝ :=
  D.gradM bF (βt N ω) (D.muAt bF μs (βt N ω) N ω) k

/-- The centered gradient `∇^c m_k(θ̃) = 𝖰∇m_k(θ̃)`. -/
noncomputable def gcT (N : ℕ) (ω : Freq d → ℝ) (k : Fin d → ℤ) : Fin (J + 2) → ℝ :=
  D.Qc bF μs βt N ω *ᵥ D.gT bF μs βt N ω k

/-- `Z_k - m_k(θ) = (|X_k|² - ∑_j μ_jB_j(k; β))/B_0(k; β̃)`. -/
noncomputable def resT (N : ℕ) (ω : Freq d → ℝ) (k : Fin d → ℤ) : ℝ :=
  ‖D.X μs k ω‖ ^ 2 / D.Bb bF (βt N ω) 0 k - ∑ j, μ j * D.Bb bF β j k / D.Bb bF (βt N ω) 0 k

/-- The Taylor remainder `q_k = m_k(θ) - m_k(θ̃) - ∇m_k(θ̃)ᵀ(θ - θ̃)`. -/
noncomputable def qT (N : ℕ) (ω : Freq d → ℝ) (k : Fin d → ℤ) : ℝ :=
  ∑ j, μ j * D.Bb bF β j k / D.Bb bF (βt N ω) 0 k -
    D.ab bF (βt N ω) k ⬝ᵥ D.muAt bF μs (βt N ω) N ω -
      D.gT bF μs βt N ω k ⬝ᵥ (Fin.snoc (α := fun _ => ℝ) μ β - D.thetaT bF μs βt N ω)

end ContDesign

lemma fin_zero_ne_last : (0 : Fin (J + 2)) ≠ Fin.last _ := Fin.last_pos.ne

/-- `𝖰(-c)ᵀ𝖰(c)ᵀ = 1`. -/
lemma centerMat_transpose_mul (c : ℝ) :
    (centerMat (0 : Fin (J + 2)) (Fin.last _) (-c))ᵀ * (centerMat 0 (Fin.last _) c)ᵀ = 1 := by
  rw [← Matrix.transpose_mul, centerMat_mul_inv fin_zero_ne_last, Matrix.transpose_one]

/-- `φ = 𝖰(-c)ᵀ(θ̂ - θ)` (no invertibility needed). -/
theorem phiC_eq_centerMat (D : ContDesign d J) (bF : ℝ → Fin (J + 1) → Freq d → ℝ) (μs : Measure (Freq d))
    [IsFiniteMeasure μs] (βt : ℕ → (Freq d → ℝ) → ℝ) (β : ℝ) (μ : Fin (J + 1) → ℝ) (N : ℕ) (ω : Freq d → ℝ) :
    D.phiC bF μs βt β μ N ω = (centerMat 0 (Fin.last _) (-(2 * D.muAt bF μs (βt N ω) N ω 0 *
      Real.log (D.R N))))ᵀ *ᵥ (D.oneStep bF μs βt N ω - Fin.snoc (α := fun _ => ℝ) μ β) := by
  funext i
  induction i using Fin.lastCases with
  | last =>
    rw [centerMat_transpose_mulVec_apply_ne _ _ (fin_zero_ne_last).symm]
    simp [ContDesign.phiC, ContDesign.betaHat]
  | cast j =>
    by_cases hj : j = 0
    · subst hj
      have h0 : (0 : Fin (J + 1)).castSucc = (0 : Fin (J + 2)) := rfl
      rw [h0, centerMat_transpose_mulVec_apply_zero]
      simp only [ContDesign.phiC, ContDesign.muHat, ContDesign.betaHat, Pi.sub_apply, Fin.snoc_last]
      rw [← h0, Fin.snoc_castSucc, Fin.snoc_castSucc]
      simp only [ite_true]
      ring
    · have hne : j.castSucc ≠ (0 : Fin (J + 2)) := fun h => hj (by
        rw [show (0 : Fin (J + 2)) = (0 : Fin (J + 1)).castSucc from rfl] at h; exact Fin.castSucc_injective _ h)
      rw [centerMat_transpose_mulVec_apply_ne _ _ hne]
      simp [ContDesign.phiC, ContDesign.muHat, hj]

/-- `Z_k - m_k(θ̃) = (Z_k - m_k(θ)) + ∇m_k(θ̃)ᵀ(θ - θ̃) + q_k`. -/
lemma oneStep_resid_decomp (D : ContDesign d J) (bF : ℝ → Fin (J + 1) → Freq d → ℝ) (μs : Measure (Freq d))
    [IsFiniteMeasure μs] (βt : ℕ → (Freq d → ℝ) → ℝ) (β : ℝ) (μ : Fin (J + 1) → ℝ) (N : ℕ) (ω : Freq d → ℝ)
    (k : Fin d → ℤ) :
    ‖D.X μs k ω‖ ^ 2 / D.Bb bF (βt N ω) 0 k - D.ab bF (βt N ω) k ⬝ᵥ D.muAt bF μs (βt N ω) N ω =
      D.resT bF μs βt β μ N ω k + 0 + D.gT bF μs βt N ω k ⬝ᵥ
        (Fin.snoc (α := fun _ => ℝ) μ β - D.thetaT bF μs βt N ω) + D.qT bF μs βt β μ N ω k := by
  simp only [ContDesign.resT, ContDesign.qT]; ring

/-- **Equation `(eq:onestep)` in centered coordinates**: if `𝓗(θ̃)` is invertible,
`φ = 𝓗^c(θ̃)⁻¹∑_k ∇^c m_k(θ̃){(Z_k - m_k(θ)) + q_k}`. -/
theorem phiC_eq_expansion (D : ContDesign d J) (bF : ℝ → Fin (J + 1) → Freq d → ℝ) (μs : Measure (Freq d))
    [IsFiniteMeasure μs] (βt : ℕ → (Freq d → ℝ) → ℝ) (β : ℝ) (μ : Fin (J + 1) → ℝ) (N : ℕ) (ω : Freq d → ℝ)
    (hH : IsUnit (gramOn (D.K N) (D.gT bF μs βt N ω)).det) :
    D.phiC bF μs βt β μ N ω = (gramOn (D.K N) (D.gcT bF μs βt N ω))⁻¹ *ᵥ
      ∑ k ∈ D.K N, (D.resT bF μs βt β μ N ω k + D.qT bF μs βt β μ N ω k) • D.gcT bF μs βt N ω k := by
  set c := 2 * D.muAt bF μs (βt N ω) N ω 0 * Real.log (D.R N)
  have hexp := onestep_expansion (D.K N) (D.gT bF μs βt N ω)
    (fun k => ‖D.X μs k ω‖ ^ 2 / D.Bb bF (βt N ω) 0 k)
    (fun k => D.ab bF (βt N ω) k ⬝ᵥ D.muAt bF μs (βt N ω) N ω)
    (D.resT bF μs βt β μ N ω) (fun _ => 0) (D.qT bF μs βt β μ N ω)
    (D.thetaT bF μs βt N ω) (Fin.snoc (α := fun _ => ℝ) μ β) hH
    (fun k _ => oneStep_resid_decomp D bF μs βt β μ N ω k)
  have hos : D.oneStep bF μs βt N ω - Fin.snoc (α := fun _ => ℝ) μ β =
      (gramOn (D.K N) (D.gT bF μs βt N ω))⁻¹ *ᵥ
        ∑ k ∈ D.K N, (D.resT bF μs βt β μ N ω k + D.qT bF μs βt β μ N ω k) • D.gT bF μs βt N ω k := by
    have := hexp
    simp only [add_zero] at this
    rw [← this]; rfl
  have hQ : IsUnit (centerMat (0 : Fin (J + 2)) (Fin.last _) c).det :=
    isUnit_det_centerMat fin_zero_ne_last c
  rw [phiC_eq_centerMat, hos, centered_onestep (D.K N) _ hQ, mulVec_mulVec, centerMat_transpose_mul, one_mulVec]
  rfl

/-! ### Normalization -/

lemma sqrtD_mul_invSqrtD {ι : Type*} {p : ℕ} (K : Finset ι) (a : ι → Fin p → ℝ) (hD : ∀ j, 0 < gramDiag K a j) :
    sqrtD K a * invSqrtD K a = 1 := by
  rw [sqrtD, invSqrtD, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext j; exact mul_inv_cancel₀ (Real.sqrt_pos.2 (hD j)).ne'

lemma invSqrtD_mul_sqrtD {ι : Type*} {p : ℕ} (K : Finset ι) (a : ι → Fin p → ℝ) (hD : ∀ j, 0 < gramDiag K a j) :
    invSqrtD K a * sqrtD K a = 1 := by
  rw [sqrtD, invSqrtD, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext j; exact inv_mul_cancel₀ (Real.sqrt_pos.2 (hD j)).ne'

/-- `T H⁻¹ y = (T⁻¹HT⁻¹)⁻¹ T⁻¹y` for an invertible diagonal normalization `T`. -/
lemma sqrtD_inv_mulVec {p : ℕ} (T Ti H : Matrix (Fin p) (Fin p) ℝ) (hT : T * Ti = 1) (hT' : Ti * T = 1)
    (_hH : IsUnit H.det) (y : Fin p → ℝ) :
    T *ᵥ (H⁻¹ *ᵥ y) = (Ti * H * Ti)⁻¹ *ᵥ (Ti *ᵥ y) := by
  have hTi : IsUnit Ti.det := isUnit_det_of_right_inverse hT'
  have hT0 : IsUnit T.det := isUnit_det_of_right_inverse hT
  have hinvTi : Ti⁻¹ = T := Matrix.inv_eq_left_inv hT
  rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_inv_rev, Matrix.mul_inv_rev, hinvTi]
  simp only [Matrix.mul_assoc, hT, Matrix.mul_one]

/-- `Ti H Ti` invertible iff `H` is (for invertible `Ti`). -/
lemma isUnit_det_of_conj {p : ℕ} (Ti H : Matrix (Fin p) (Fin p) ℝ) (h : IsUnit (Ti * H * Ti).det) :
    IsUnit H.det := by
  rw [det_mul, det_mul] at h
  exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left h)

/-- The normalized random Gram matrix `Ĝ = D^{e,-1/2}𝓗^c(θ̃)D^{e,-1/2}`. -/
noncomputable def ContDesign.GhatT (D : ContDesign d J) (bF : ℝ → Fin (J + 1) → Freq d → ℝ) (μs : Measure (Freq d))
    [IsFiniteMeasure μs] (βt : ℕ → (Freq d → ℝ) → ℝ) (lam : ℕ → (Fin d → ℤ) → ℝ) (N : ℕ) (ω : Freq d → ℝ) :
    Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ :=
  invSqrtD (D.K N) (D.aE lam N) * gramOn (D.K N) (D.gcT bF μs βt N ω) * invSqrtD (D.K N) (D.aE lam N)

lemma gramOn_gcT (D : ContDesign d J) (bF : ℝ → Fin (J + 1) → Freq d → ℝ) (μs : Measure (Freq d))
    [IsFiniteMeasure μs] (βt : ℕ → (Freq d → ℝ) → ℝ) (N : ℕ) (ω : Freq d → ℝ) :
    gramOn (D.K N) (D.gcT bF μs βt N ω) =
      D.Qc bF μs βt N ω * gramOn (D.K N) (D.gT bF μs βt N ω) * (D.Qc bF μs βt N ω)ᵀ :=
  gramOn_mulVec_left _ _ _

/-- If `Ĝ` is invertible then so is `𝓗(θ̃)`. -/
lemma isUnit_gT_of_GhatT (D : ContDesign d J) (bF : ℝ → Fin (J + 1) → Freq d → ℝ) (μs : Measure (Freq d))
    [IsFiniteMeasure μs] (βt : ℕ → (Freq d → ℝ) → ℝ) (lam : ℕ → (Fin d → ℤ) → ℝ) (N : ℕ) (ω : Freq d → ℝ)
    (h : IsUnit (D.GhatT bF μs βt lam N ω).det) : IsUnit (gramOn (D.K N) (D.gT bF μs βt N ω)).det := by
  have h1 := isUnit_det_of_conj _ _ h
  rw [gramOn_gcT, det_mul, det_mul, det_transpose] at h1
  exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left h1)

/-- **Normalized expansion**: on `{Ĝ invertible}`,
`D^{e1/2}φ = Ĝ⁻¹D^{e,-1/2}∑_k ∇^c m_k(θ̃){(Z_k - m_k(θ)) + q_k}`. -/
theorem sqrtD_phiC_eq (D : ContDesign d J) (bF : ℝ → Fin (J + 1) → Freq d → ℝ) (μs : Measure (Freq d))
    [IsFiniteMeasure μs] (βt : ℕ → (Freq d → ℝ) → ℝ) (β : ℝ) (μ : Fin (J + 1) → ℝ)
    (lam : ℕ → (Fin d → ℤ) → ℝ) (N : ℕ) (ω : Freq d → ℝ) (hD : ∀ j, 0 < gramDiag (D.K N) (D.aE lam N) j)
    (h : IsUnit (D.GhatT bF μs βt lam N ω).det) :
    sqrtD (D.K N) (D.aE lam N) *ᵥ D.phiC bF μs βt β μ N ω =
      (D.GhatT bF μs βt lam N ω)⁻¹ *ᵥ (invSqrtD (D.K N) (D.aE lam N) *ᵥ
        ∑ k ∈ D.K N, (D.resT bF μs βt β μ N ω k + D.qT bF μs βt β μ N ω k) • D.gcT bF μs βt N ω k) := by
  rw [phiC_eq_expansion D bF μs βt β μ N ω (isUnit_gT_of_GhatT D bF μs βt lam N ω h)]
  exact sqrtD_inv_mulVec _ _ _ (sqrtD_mul_invSqrtD _ _ hD) (invSqrtD_mul_sqrtD _ _ hD)
    (isUnit_det_of_conj _ _ h) _

/-- **The oracle of step (e)** normalized: `D^{e1/2}(μ̂^e - (μ, 0)) = G_N⁻¹D^{e,-1/2}∑_k a^e(k)(Z⁰_k - a(k)ᵀμ)`. -/
theorem sqrtD_estE_sub_eq (D : ContDesign d J) (μs : Measure (Freq d)) [IsFiniteMeasure μs]
    (lam : ℕ → (Fin d → ℤ) → ℝ) (μ : Fin (J + 1) → ℝ) (N : ℕ) (ω : Freq d → ℝ)
    (hD : ∀ j, 0 < gramDiag (D.K N) (D.aE lam N) j) (h : IsUnit (normGram (D.K N) (D.aE lam N)).det) :
    sqrtD (D.K N) (D.aE lam N) *ᵥ (D.estE μs lam N ω - Fin.snoc (α := fun _ => ℝ) μ 0) =
      (normGram (D.K N) (D.aE lam N))⁻¹ *ᵥ (invSqrtD (D.K N) (D.aE lam N) *ᵥ
        ∑ k ∈ D.K N, (‖D.X μs k ω‖ ^ 2 / D.B0 k - D.a k ⬝ᵥ μ) • D.aE lam N k) := by
  have hH : IsUnit (gramOn (D.K N) (D.aE lam N)).det := isUnit_det_of_conj _ _ h
  have hθ : ∀ k, D.aE lam N k ⬝ᵥ Fin.snoc (α := fun _ => ℝ) μ 0 = D.a k ⬝ᵥ μ := fun k => by
    simp only [ContDesign.aE, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, mul_zero,
      add_zero]
  have hsum : D.estE μs lam N ω - Fin.snoc (α := fun _ => ℝ) μ 0 = (gramOn (D.K N) (D.aE lam N))⁻¹ *ᵥ
      ∑ k ∈ D.K N, (‖D.X μs k ω‖ ^ 2 / D.B0 k - D.a k ⬝ᵥ μ) • D.aE lam N k := by
    have e1 : Fin.snoc (α := fun _ => ℝ) μ 0 = (gramOn (D.K N) (D.aE lam N))⁻¹ *ᵥ
        (gramOn (D.K N) (D.aE lam N) *ᵥ Fin.snoc (α := fun _ => ℝ) μ 0) := by
      rw [mulVec_mulVec, nonsing_inv_mul _ hH, one_mulVec]
    rw [ContDesign.estE, e1, ← mulVec_sub, gramOn_mulVec]
    congr 1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hθ, sub_smul]
  rw [hsum]
  exact sqrtD_inv_mulVec _ _ _ (sqrtD_mul_invSqrtD _ _ hD) (invSqrtD_mul_sqrtD _ _ hD) hH _

end Microergodic
