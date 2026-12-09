import Mathlib
import Microergodic.Theorem4.UnknownSmoothness
import Microergodic.Grid.Theorem5bModel2

/-!
# Theorem `thm:unknownbeta` with the paper's normalization `D^e_N`
(paper: Theorem `thm:unknownbeta` and the display before it)

The final theorems `thm_unknownbeta_complete(_ratio)` (`Theorem4.UnknownSmoothness`) normalize by `D^{e1/2}_N` built from the exact
centered regressor `λ^c_N(k) = ∑_j μ_j∂_βB_j(k;β)/B_0(k;β) + 2μ_0 log R_N` (`ContDesign.lamC`). The paper writes
`D^e_N` with `λ_N(k) = -μ_0{2log(|k|/N) - ℓ_0(k/|k|)}` (`ContDesign.lamP`, `N = R_N`). Here:

* `ContModelD.gramDiag_lamC_div_lamP`: the `ββ` entries satisfy `D^e_{N,ββ}[λ^c] / D^e_{N,ββ}[λ_N] → 1` (both are
  `μ_0²·½(L/2π)^d R_N^d {∫_{|u|≤1} ψ² + o(1)}`, `cross_tendsto`; the other diagonal entries coincide);
* `tendstoInDistribution_sqrtD_last` (Slutsky): replacing the last diagonal entry of the normalization by an
  asymptotically equivalent one does not change the limit;
* `thm_unknownbeta_paper(_ratio)`: Theorem `thm:unknownbeta` with the paper's `D^e_N`;
* `thm_grid_b_paper`: Theorem `thm:grid`(b) (from `thm_grid_b_Y`) with the paper's gridded
  `λ_N(k) = -μ_0{2log(|k|/N) - L_c(hk)}` (`GridDesign.lamP`, `N = R_N = cπ/h`), via
  `GridModelD.gramDiag_lamC_div_lamP` (the same Riemann sums, `GridModelD.cross`).
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean Finset Metric
open scoped Real Topology

namespace Microergodic

variable {d J : ℕ}

/-- **The paper's centered `β`-regressor** `λ_N(k) = -μ_0{2log(|k|/R_N) - ℓ_0(k/|k|)}`. -/
noncomputable def ContDesign.lamP (D : ContDesign d J) (ℓ₀ : Freq d → ℝ) (μ₀ : ℝ) (N : ℕ) (k : Fin d → ℤ) : ℝ :=
  -μ₀ * (2 * Real.log (‖freqPt D.L k‖ / D.R N) - ℓ₀ (‖freqPt D.L k‖⁻¹ • freqPt D.L k))

/-- **Slutsky for the normalization**: if `D_N^{1/2} V_N ⇒ Y` and `D'_N` agrees with `D_N` except in the last
diagonal entry, with `D'_{N,last}/D_{N,last} → 1` and `D_{N,last} > 0` eventually, then `D'^{1/2}_N V_N ⇒ Y`. -/
theorem tendstoInDistribution_sqrtD_last {ι : Type*} {p : ℕ} {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)}
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)] {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {K : ℕ → Finset ι} {a b : ℕ → ι → Fin (p + 1) → ℝ}
    (hab : ∀ N k (i : Fin p), a N k i.castSucc = b N k i.castSucc)
    (hratio : Tendsto (fun N => gramDiag (K N) (b N) (Fin.last p) / gramDiag (K N) (a N) (Fin.last p)) atTop (𝓝 1))
    (hpos : ∀ᶠ N in atTop, 0 < gramDiag (K N) (a N) (Fin.last p))
    {V : ∀ N, Ω N → EuclideanSpace ℝ (Fin (p + 1))} (hV : ∀ N, AEMeasurable (V N) (P N))
    {Y : Ω' → EuclideanSpace ℝ (Fin (p + 1))}
    (h : TendstoInDistribution (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (K N) (a N)) (V N ω)) atTop Y P P') :
    TendstoInDistribution (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (K N) (b N)) (V N ω)) atTop Y P P' := by
  set r : ℕ → Fin (p + 1) → ℝ := fun N i => if i = Fin.last p then
    √(gramDiag (K N) (b N) (Fin.last p) / gramDiag (K N) (a N) (Fin.last p)) else 1
  have hr : Tendsto r atTop (𝓝 fun _ => 1) := by
    refine tendsto_pi_nhds.2 fun i => ?_
    by_cases hi : i = Fin.last p
    · simpa [r, hi] using hratio.sqrt
    · simpa [r, hi] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop _)
  have hA : Tendsto (fun N => diagonal (r N)) atTop (𝓝 (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)) := by
    rw [← diagonal_one]
    exact (continuous_id.matrix_diagonal.tendsto _).comp hr
  have h2 := GaussianLean.TendstoInDistribution.matrix_mulVec_of_tendsto h hA
  simp only [map_one] at h2
  have h1y : ∀ y : EuclideanSpace ℝ (Fin (p + 1)),
      (1 : EuclideanSpace ℝ (Fin (p + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (p + 1))) y = y := fun _ => rfl
  simp only [h1y] at h2
  refine tendstoInDistribution_congr_eventually h2 ?_
    (fun N => (Matrix.toEuclideanCLM (𝕜 := ℝ) _).continuous.measurable.comp_aemeasurable (hV N))
  filter_upwards [hpos] with N hN
  funext ω
  rw [show ∀ (A B : EuclideanSpace ℝ (Fin (p + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (p + 1))) x,
    A (B x) = (A * B) x from fun _ _ _ => rfl, ← map_mul]
  congr 2
  unfold sqrtD
  rw [diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases hi : i = Fin.last p
  · subst hi
    simp only [r, if_true]
    have hb0 : 0 ≤ gramDiag (K N) (b N) (Fin.last p) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [← Real.sqrt_mul (div_nonneg hb0 hN.le), div_mul_cancel₀ _ hN.ne']
  · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hi
    simp only [r, hi, if_false, one_mul]
    congr 1
    unfold gramDiag
    exact Finset.sum_congr rfl fun k _ => by rw [hab]

namespace ContModelD

variable {D : ContDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ}
  {𝓑 : Set ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : ContModelD D f μ bF eF ℓ 𝓑 β γ γR)
include M

/-- `λ_N(k) = μ_0ψ(k/R_N)`. -/
lemma lamP_eq (N : ℕ) {k : Fin d → ℤ} (hk : freqPt D.L k ≠ 0) :
    D.lamP (ℓ β 0) (μ 0) N k = μ 0 * psiE (ℓ β 0) ((D.R N)⁻¹ • freqPt D.L k) := by
  have hR := M.model.R_pos N
  rw [M.psiE_smul N hk, ContDesign.lamP, Real.log_div (norm_ne_zero_iff.2 hk) hR.ne']
  ring

/-- **The `ββ` entries of `D^e_N` are asymptotically equal**: `∑_k λ^c_N(k)² / ∑_k λ_N(k)² → 1`, and
`∑_k λ^c_N(k)² > 0` eventually. -/
theorem gramDiag_lamC_div_lamP :
    Tendsto (fun N => gramDiag (D.K N) (D.aE (D.lamP (ℓ β 0) (μ 0)) N) (Fin.last _) /
      gramDiag (D.K N) (D.aE (D.lamC bF β μ) N) (Fin.last _)) atTop (𝓝 1) ∧
    ∀ᶠ N in atTop, 0 < gramDiag (D.K N) (D.aE (D.lamC bF β μ) N) (Fin.last _) := by
  have H := M.extGramSetup
  obtain ⟨A, η, hA, hη, hc, hb, he, hl⟩ := H.lam_profile
  have hd := M.model.d_pos
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hL := M.model.L_pos
  have hK := M.model.K0_pos
  have hRp := M.model.R_pos
  have hRt := M.model.R_tendsto
  have hlP : ∀ N, ∀ m ∈ fullSet d D.L D.K₀ (D.R N),
      |D.lamP (ℓ β 0) (μ 0) N m - (D.R N)⁻¹ ^ (0 : ℝ) * (μ 0 * psiE (ℓ β 0) ((D.R N)⁻¹ • freqPt D.L m))| ≤
        |(fun _ : Fin d → ℤ => (0 : ℝ)) m| * ‖freqPt D.L m‖ ^ (-((d : ℝ) / 4)) * (D.R N)⁻¹ ^ (0 - (d : ℝ) / 4) := by
    intro N m hm
    obtain ⟨h1, -⟩ := (mem_fullSet hL).1 hm
    have hm0 : freqPt D.L m ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le hK h1)
    rw [M.lamP_eq N hm0, Real.rpow_zero, one_mul, sub_self]
    simp
  have h0 : Tendsto (fun _ : Fin d → ℤ => (0 : ℝ)) cofinite (𝓝 0) := tendsto_const_nhds
  have hCC := cross_tendsto hd hL hK hRp hRt hA hA (by positivity) (by positivity) (by linarith)
    hc hc hb hb he he hη hη hl hl
  have hPP := cross_tendsto hd hL hK hRp hRt hA hA (by positivity) (by positivity) (by linarith)
    hc hc hb hb he he h0 h0 hlP hlP
  set Lim := (D.L / (2 * π)) ^ d * (∫ u in closedBall (0 : Freq d) 1,
    μ 0 * psiE (ℓ β 0) u * (μ 0 * psiE (ℓ β 0) u)) / 2 with hLimdef
  have hI : 0 < ∫ u in closedBall (0 : Freq d) 1, PsiE (eF β) γ (ℓ β 0) (Fin.last _) u ^ 2 :=
    H.diag_pos (bdE_last γ)
  have hLim : 0 < Lim := by
    have e1 : ∫ u in closedBall (0 : Freq d) 1, μ 0 * psiE (ℓ β 0) u * (μ 0 * psiE (ℓ β 0) u) =
        μ 0 ^ 2 * ∫ u in closedBall (0 : Freq d) 1, PsiE (eF β) γ (ℓ β 0) (Fin.last _) u ^ 2 := by
      rw [← integral_const_mul]; congr 1; funext u; simp only [PsiE_last]; ring
    have hμ := M.model.density.mu0_pos
    rw [hLimdef, e1]
    positivity
  have hsC : ∀ N, (D.R N)⁻¹ ^ ((d : ℝ) - (0 + 0)) * ∑ m ∈ freqSet d D.L D.K₀ (D.R N),
      D.lamC bF β μ N m * D.lamC bF β μ N m =
      (D.R N)⁻¹ ^ (d : ℝ) * gramDiag (D.K N) (D.aE (D.lamC bF β μ) N) (Fin.last _) := fun N => by
    rw [gramDiag_aE_last]; simp only [add_zero, sub_zero, sq]; rfl
  have hsP : ∀ N, (D.R N)⁻¹ ^ ((d : ℝ) - (0 + 0)) * ∑ m ∈ freqSet d D.L D.K₀ (D.R N),
      D.lamP (ℓ β 0) (μ 0) N m * D.lamP (ℓ β 0) (μ 0) N m =
      (D.R N)⁻¹ ^ (d : ℝ) * gramDiag (D.K N) (D.aE (D.lamP (ℓ β 0) (μ 0)) N) (Fin.last _) := fun N => by
    rw [gramDiag_aE_last]; simp only [add_zero, sub_zero, sq]; rfl
  simp only [hsC] at hCC
  simp only [hsP] at hPP
  refine ⟨?_, ?_⟩
  · have := hPP.div hCC hLim.ne'
    rw [div_self hLim.ne'] at this
    refine this.congr fun N => ?_
    have hs : (D.R N)⁻¹ ^ (d : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (inv_pos.2 (hRp N)) _).ne'
    simp only [Pi.div_apply]
    rw [mul_div_mul_left _ _ hs]
  · filter_upwards [hCC.eventually (lt_mem_nhds hLim)] with N hN
    have hs : 0 < (D.R N)⁻¹ ^ (d : ℝ) := Real.rpow_pos_of_pos (inv_pos.2 (hRp N)) _
    exact pos_of_mul_pos_right hN hs.le

omit M in
lemma aE_castSucc (lam lam' : ℕ → (Fin d → ℤ) → ℝ) (N : ℕ) (k : Fin d → ℤ) (i : Fin (J + 1)) :
    D.aE lam N k i.castSucc = D.aE lam' N k i.castSucc := by
  simp [ContDesign.aE]

/-- The reported error vector is a random variable (log-periodogram or ratio pilot). -/
lemma aemeasurable_errE [IsFiniteMeasure (spectralMeasure volume f)] (hoff : MeasOffB bF 𝓑)
    {βt : ℕ → (Freq d → ℝ) → ℝ} (hβt : ∀ N, AEMeasurable (βt N) (gaussianField (spectralMeasure volume f)))
    (N : ℕ) : AEMeasurable (fun ω => (WithLp.toLp 2 (D.errE bF (spectralMeasure volume f) βt β μ N ω) :
      EuclideanSpace ℝ (Fin (J + 2)))) (gaussianField (spectralMeasure volume f)) := by
  refine ((continuous_errE_of β μ (Real.log (D.R N))).measurable.comp_aemeasurable
    (M.model.aemeasurable_oneStep bF (fun j k => M.measurable_Bb hoff j k) hβt N)).congr
    (Eventually.of_forall fun ω => ?_)
  simp only [Function.comp_apply, ContDesign.errE, ContDesign.muHatC, ContDesign.muHat, ContDesign.betaHat]

end ContModelD

/-- **Theorem `thm:unknownbeta`, log-periodogram pilot, with the paper's normalization**: `D^e_N` is the diagonal
of the Gram matrix of `(a_0, …, a_J, λ_N)`, `λ_N(k) = -μ_0{2log(|k|/N) - ℓ_0(k/|k|)}` (`N = R_N`), under the
hypotheses of `thm_unknownbeta_complete`: `G_e ≻ 0` and
`D^{e1/2}_N(μ̂^c_0 - μ_0, μ̂_1 - μ_1, …, μ̂_J - μ_J, β̂ - β) ⇒ N(0, μ₀²κ_χG_e⁻¹)`. -/
theorem thm_unknownbeta_paper {d J : ℕ} (D : ContDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ) (𝓑 : Set ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ)
    (M : ContModelD D f μ bF eF ℓ 𝓑 β γ γR) (hoff : MeasOffB bF 𝓑)
    (hiso : ∃ c₀, ∀ y ∈ Metric.sphere (0 : Freq d) 1, eF β 0 y = c₀)
    {m : ℝ} (hm : (d : ℝ) / 4 < m) (hm2 : m ≤ 2) (hmR : m ≤ γR) (hmj : ∀ j, j ≠ 0 → m ≤ γ j)
    [IsFiniteMeasure (spectralMeasure volume f)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 2))}
    (hY : HasLaw Y (multivariateGaussian 0 ((μ 0 ^ 2 * D.kappa) • (extG (eF β) γ (ℓ β 0))⁻¹)) P') :
    (extG (eF β) γ (ℓ β 0)).PosDef ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.aE (D.lamP (ℓ β 0) (μ 0)) N))
        (WithLp.toLp 2 (D.errE bF (spectralMeasure volume f) (D.pilotLP (spectralMeasure volume f)) β μ N ω)))
      atTop Y (fun _ => gaussianField (spectralMeasure volume f)) P' := by
  obtain ⟨hG, h⟩ := thm_unknownbeta_complete D f μ bF eF ℓ 𝓑 β γ γR M hoff hiso hm hm2 hmR hmj hY
  obtain ⟨hr, hp⟩ := M.gramDiag_lamC_div_lamP
  exact ⟨hG, tendstoInDistribution_sqrtD_last (fun N k i => ContModelD.aE_castSucc _ _ N k i) hr hp
    (M.aemeasurable_errE hoff M.model.aemeasurable_pilotLP) h⟩

/-- **Theorem `thm:unknownbeta`, ratio pilot, with the paper's normalization** `D^e_N` (see
`thm_unknownbeta_paper`), under the hypotheses of `thm_unknownbeta_complete_ratio`. -/
theorem thm_unknownbeta_paper_ratio {d J : ℕ} (D : ContDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ) (𝓑 : Set ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ)
    (M : ContModelD D f μ bF eF ℓ 𝓑 β γ γR) (hoff : MeasOffB bF 𝓑)
    {m : ℝ} (hm : (d : ℝ) / 4 < m) (hm2 : m ≤ 2) (hmR : m ≤ γR) (hmj : ∀ j, j ≠ 0 → m ≤ γ j)
    [IsFiniteMeasure (spectralMeasure volume f)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 2))}
    (hY : HasLaw Y (multivariateGaussian 0 ((μ 0 ^ 2 * D.kappa) • (extG (eF β) γ (ℓ β 0))⁻¹)) P') :
    (extG (eF β) γ (ℓ β 0)).PosDef ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.aE (D.lamP (ℓ β 0) (μ 0)) N))
        (WithLp.toLp 2 (D.errE bF (spectralMeasure volume f) (D.pilotRatio (spectralMeasure volume f)) β μ N ω)))
      atTop Y (fun _ => gaussianField (spectralMeasure volume f)) P' := by
  obtain ⟨hG, h⟩ := thm_unknownbeta_complete_ratio D f μ bF eF ℓ 𝓑 β γ γR M hoff hm hm2 hmR hmj hY
  obtain ⟨hr, hp⟩ := M.gramDiag_lamC_div_lamP
  exact ⟨hG, tendstoInDistribution_sqrtD_last (fun N k i => ContModelD.aE_castSucc _ _ N k i) hr hp
    (M.aemeasurable_errE hoff M.model.aemeasurable_pilotRatio) h⟩

/-! ### The gridded version (Theorem `thm:grid`(b)) -/

/-- **The paper's gridded centered `β`-regressor** `λ_N(k) = -μ_0{2log(|k|/R_N) - L_c(hk)}` (`R_N = cπ/h`). -/
noncomputable def GridDesign.lamP (D : GridDesign d J) (e₀ ℓ₀ : Freq d → ℝ) (β μ₀ : ℝ) (N : ℕ) (k : Fin d → ℤ) :
    ℝ :=
  -μ₀ * (2 * Real.log (‖freqPt D.L k‖ / D.R N) - Lc e₀ ℓ₀ β (D.h N • freqPt D.L k))

namespace GridModelD

variable {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ}
  {𝓑 : Set ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : GridModelD D f μ bF eF ℓ 𝓑 β γ γR)
include M

/-- `λ_N(k) = μ_0Φ_β(hk)`, in the profile form of the Riemann sums. -/
lemma lamP_eq_prof (N : ℕ) {k : Fin d → ℤ} (hk : k ∈ D.K N) :
    D.lamP (eF β 0) (ℓ β 0) β (μ 0) N k = (D.R N)⁻¹ ^ alE γ (Fin.last _) *
      profE (eF β) β γ (ℓ β 0) D.c (μ 0) (Fin.last _) ((D.R N)⁻¹ • freqPt D.L k) := by
  rw [profE, profS_of_le (M.norm_R_smul_le hk), M.smul_smul_R]
  simp only [alE, sF, Fin.snoc_last, Real.rpow_zero, one_mul, PsiGc, phiBetaC, GridDesign.lamP]
  have hh := M.model.design.h_pos N
  have hc := M.model.design.c_pos
  have e : ‖D.h N • freqPt D.L k‖ / (D.c * π) = ‖freqPt D.L k‖ / D.R N := by
    rw [norm_smul, Real.norm_of_nonneg hh.le, M.R_eq]
    field_simp
  rw [e]
  ring

/-- **The `ββ` entries of the gridded `D^e_N` are asymptotically equal**: `∑_kλ^h_N(k)²/∑_kλ_N(k)² → 1`, and
`∑_kλ^h_N(k)² > 0` eventually. -/
theorem gramDiag_lamC_div_lamP (Λ : GridLambdaFacts D bF (eF β 0) (ℓ β 0) β μ) :
    Tendsto (fun N => gramDiag (D.K N) (D.aE (D.lamP (eF β 0) (ℓ β 0) β (μ 0)) N) (Fin.last _) /
      gramDiag (D.K N) (D.aE (D.lamC bF β μ) N) (Fin.last _)) atTop (𝓝 1) ∧
    ∀ᶠ N in atTop, 0 < gramDiag (D.K N) (D.aE (D.lamC bF β μ) N) (Fin.last _) := by
  obtain ⟨a, ha, ha4, -⟩ := M.reg_err Λ
  have hl := bdE_last (d := d) γ
  obtain ⟨A, hA, hc, hb, he⟩ := M.prof_props ha (Fin.last _) hl
  obtain ⟨h0', h1'⟩ := M.aEr_bounds ha ha4 (Fin.last _) hl
  have hCC := M.cross Λ (Fin.last _) (Fin.last _) hl hl
  have hz : Tendsto (fun _ : Fin d → ℤ => (0 : ℝ)) cofinite (𝓝 0) := tendsto_const_nhds
  have hg : ∀ᶠ N in atTop, ∀ m ∈ freqSet d D.L D.K₀ (D.R N),
      |D.aE (D.lamP (eF β 0) (ℓ β 0) β (μ 0)) N m (Fin.last _) - (D.R N)⁻¹ ^ alE γ (Fin.last _) *
        profE (eF β) β γ (ℓ β 0) D.c (μ 0) (Fin.last _) ((D.R N)⁻¹ • freqPt D.L m)| ≤
      |(fun _ : Fin d → ℤ => (0 : ℝ)) m| * ‖freqPt D.L m‖ ^ (-aEr γ a (Fin.last _)) *
        (D.R N)⁻¹ ^ (alE γ (Fin.last _) - aEr γ a (Fin.last _)) :=
    Eventually.of_forall fun N m hm => by
      simp only [GridDesign.aE, Fin.snoc_last]
      rw [M.lamP_eq_prof N hm, sub_self]
      simp
  have hPP := cross_tendsto_ev M.model.d_pos M.model.design.L_pos M.model.design.K0_pos M.P.R_pos M.P.R_tendsto
    (g₁ := fun N m => D.aE (D.lamP (eF β 0) (ℓ β 0) β (μ 0)) N m (Fin.last _))
    (g₂ := fun N m => D.aE (D.lamP (eF β 0) (ℓ β 0) β (μ 0)) N m (Fin.last _))
    hA hA h0' h0' (by linarith) hc hc hb hb he he hz hz hg hg
  set s : ℕ → ℝ := fun N => (D.R N)⁻¹ ^ ((d : ℝ) - (alE γ (Fin.last _) + alE γ (Fin.last _)))
  have hs : ∀ N, 0 < s N := fun N => Real.rpow_pos_of_pos (inv_pos.2 (M.P.R_pos N)) _
  set Lim := (D.L / (2 * π)) ^ d * (∫ v in closedBall (0 : Freq d) 1,
    profE (eF β) β γ (ℓ β 0) D.c (μ 0) (Fin.last _) v * profE (eF β) β γ (ℓ β 0) D.c (μ 0) (Fin.last _) v) / 2
    with hLimdef
  have hLim : 0 < Lim := by
    have hI := M.int_sq_pos (Fin.last _) hl
    have hsF := M.sF_pos (Fin.last _)
    have hcπ : 0 < D.c * π := mul_pos M.model.design.c_pos Real.pi_pos
    have hL := M.model.design.L_pos
    have e1 : ∫ u in closedBall (0 : Freq d) (D.c * π),
        PsiGc (eF β) β γ (ℓ β 0) D.c (Fin.last _) u * PsiGc (eF β) β γ (ℓ β 0) D.c (Fin.last _) u =
        ∫ u in closedBall (0 : Freq d) (D.c * π), PsiGc (eF β) β γ (ℓ β 0) D.c (Fin.last _) u ^ 2 := by
      congr 1; funext u; ring
    rw [hLimdef, M.int_profE, e1]
    positivity
  have hC' : Tendsto (fun N => s N * gramDiag (D.K N) (D.aE (D.lamC bF β μ) N) (Fin.last _)) atTop (𝓝 Lim) :=
    hCC.congr fun N => by rw [gramOn_apply_diag]
  have hP' : Tendsto (fun N => s N * gramDiag (D.K N) (D.aE (D.lamP (eF β 0) (ℓ β 0) β (μ 0)) N) (Fin.last _))
      atTop (𝓝 Lim) :=
    hPP.congr fun N => by simp only [s, gramDiag, sq]; rfl
  refine ⟨?_, ?_⟩
  · have := hP'.div hC' hLim.ne'
    rw [div_self hLim.ne'] at this
    exact this.congr fun N => by simp only [Pi.div_apply]; rw [mul_div_mul_left _ _ (hs N).ne']
  · filter_upwards [hC'.eventually (lt_mem_nhds hLim)] with N hN
    exact pos_of_mul_pos_right hN (hs N).le

end GridModelD

/-- **Theorem `thm:grid`(b) with the paper's normalization**: under the hypotheses of `thm_grid_b_Y`, with `D^e_N`
the diagonal of the Gram matrix of `(a^h_0, …, a^h_J, λ_N)`, `λ_N(k) = -μ_0{2log(|k|/N) - L_c(hk)}`:
`G_{e,c} ≻ 0` and `D^{e1/2}_N(μ̂^c_0 - μ_0, μ̂_1 - μ_1, …, μ̂_J - μ_J, β̂ - β) ⇒ N(0, μ₀²κ_χG_{e,c}⁻¹)`. -/
theorem thm_grid_b_paper (D : GridDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ) (𝓑 : Set ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ)
    (M : GridModelD D f μ bF eF ℓ 𝓑 β γ γR) {m η : ℝ} (hm : 0 < m) (hm2 : m ≤ 2) (hmR : m ≤ γR)
    (hmj : ∀ j, j ≠ 0 → m ≤ γ j)
    (hw : (d : ℝ) / (8 * β) < η ∧ η < min (1 / 2) (1 - d / (4 * m)))
    (Λ : GridLambdaFacts D bF (eF β 0) (ℓ β 0) β μ) (hoff : MeasOffB bF 𝓑)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N))
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 2))}
    (hY : HasLaw Y (multivariateGaussian 0
      ((μ 0 ^ 2 * kappaChi D.χ D.L) • (gridGe (eF β) β γ (ℓ β 0) D.c)⁻¹)) P') :
    (gridGe (eF β) β γ (ℓ β 0) D.c).PosDef ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.aE (D.lamP (eF β 0) (ℓ β 0) β (μ 0)) N))
        (WithLp.toLp 2 (D.errE bF (D.pilotRatio η) β μ N (ξ N ω).ofLp)))
      atTop Y P P' := by
  obtain ⟨hG, h⟩ := thm_grid_b_Y D f μ bF eF ℓ 𝓑 β γ γR M hm hm2 hmR hmj hw Λ hoff ξ hξ hY
  obtain ⟨hr, hp⟩ := M.gramDiag_lamC_div_lamP Λ
  have hV : ∀ N, AEMeasurable (fun ω => (WithLp.toLp 2 (D.errE bF (D.pilotRatio η) β μ N (ξ N ω).ofLp) :
      EuclideanSpace ℝ (Fin (J + 2)))) (P N) := fun N =>
    ((continuous_errE_of β μ (Real.log (D.R N))).measurable.comp_aemeasurable
      (GridDesign.aemeasurable_oneStep D bF (M.measurable_Bb hoff) (D.measurable_pilotRatio η)
        (fun N => (hξ N).aemeasurable) N)).congr (Eventually.of_forall fun ω => by
      simp only [Function.comp_apply, GridDesign.errE, GridDesign.muHatC, GridDesign.muHat, GridDesign.betaHat])
  exact ⟨hG, tendstoInDistribution_sqrtD_last (fun N k i => by simp [GridDesign.aE]) hr hp hV h⟩

end Microergodic
