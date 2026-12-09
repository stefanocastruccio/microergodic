import Mathlib
import Microergodic.Theorem3.ContinuousData
import Microergodic.Theorem3.GramLimit
import Microergodic.Grid.Assumptions
import GaussianLean.Fourier.Localization
import GaussianLean.Fourier.LocalStationarity
import Microergodic.Theorem3.AssumptionC2

/-!
# The continuously observed field of Theorem `thm:clt`: model, coefficients, Lemmas `lem:loc` and `lem:locstat`
(paper: Assumptions `ass:A`, `ass:B`; Section `sec:estimator` and Theorem `thm:clt`;
Lemmas `lem:loc`, `lem:locstat`)

* `ContDesign`: the taper `χ`, the lattice constant `L` (`Λ = (2π/L)ℤ^d`), the cutoff `K₀`, the frequency cutoffs
  `R_N → ∞` (the paper's `N`) and the basis `b_0, …, b_J`; `ContModelPaper`: the paper's assumptions on them.
* The data: `X_k = ∫ χ(t)e^{-i⟪k,t⟫}Y(t)dt` (mean-square integral, `ContDesign.X`) for the field
  `Y ~ gaussianField (f dω)`; `B_j(k) = ∫ b_j(ω)|χ̂(ω-k)|²dω`, `a_j(k) = B_j(k)/B_0(k)`, the estimator
  `μ̂_N = H_N⁻¹ ∑_{k ∈ 𝒦_N} a(k)|X_k|²/B_0(k)` (`ContDesign.est`).
* `cov_eq`, `coefVar_eq`, …: the covariances of the finite data vector `(Re X_k, Im X_k)_{k ∈ 𝒦_N}` are the spectral
  integrals `Σ_{kℓ}`, `Π_{kℓ}`, `v_k` of Lemma `lem:loc` (`SamplePaths.Density` and `Theorem3.ContinuousData`).
* `ContModelPaper.loc_r`, `loc_p`, `locstat`, `var_pos`: the Step-2 lattice inputs of `LatticeStep2`, from
  `lem_loc_taper` and `lem_locstat`.
-/

open MeasureTheory ProbabilityTheory Filter Matrix Complex GaussianLean Metric
open scoped Real Topology ComplexConjugate RealInnerProductSpace

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d J : ℕ}

/-! ### Fourier conventions -/

lemma taperFT_eq_paperFT (χ : Freq d → ℝ) (ξ : Freq d) :
    taperFT volume χ ξ = paperFT (fun t => (χ t : ℂ)) ξ := by
  unfold taperFT paperFT
  congr 1; funext t
  rw [mul_comm, real_inner_comm]

/-- `∫ f χ̂(ω-k) conj χ̂(ω-ℓ) = conj Σ_{kℓ}` with `Σ_{kℓ} = ∫ f χ̂(k-ω) conj χ̂(ℓ-ω)`. -/
lemma locCov_eq_conj (f : Freq d → ℝ) (χ : Freq d → ℝ) (k l : Freq d) :
    locCov f (paperFT fun t => (χ t : ℂ)) (paperFT fun t => (χ t : ℂ)) k l =
      conj (∫ ω, (f ω : ℂ) * (taperFT volume χ (k - ω) * conj (taperFT volume χ (l - ω)))) := by
  unfold locCov
  rw [← integral_conj]
  congr 1; funext ω
  have h1 : paperFT (fun t => (χ t : ℂ)) (ω - k) = conj (taperFT volume χ (k - ω)) := by
    rw [← taperFT_eq_paperFT, ← taperFT_neg, neg_sub]
  have h2 : paperFT (fun t => (χ t : ℂ)) (ω - l) = conj (taperFT volume χ (l - ω)) := by
    rw [← taperFT_eq_paperFT, ← taperFT_neg, neg_sub]
  rw [h1, h2]
  simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]
  ring

/-- `∫ f χ̂(ω-k) χ̂(-ω-ℓ) = conj Π_{kℓ}` with `Π_{kℓ} = ∫ f χ̂(k-ω) χ̂(ℓ+ω)`. -/
lemma pseudoCov_eq_conj (f : Freq d → ℝ) (χ : Freq d → ℝ) (k l : Freq d) :
    pseudoCov f (paperFT fun t => (χ t : ℂ)) k l =
      conj (∫ ω, (f ω : ℂ) * (taperFT volume χ (k - ω) * taperFT volume χ (l + ω))) := by
  unfold pseudoCov
  rw [← integral_conj]
  congr 1; funext ω
  have h1 : paperFT (fun t => (χ t : ℂ)) (ω - k) = conj (taperFT volume χ (k - ω)) := by
    rw [← taperFT_eq_paperFT, ← taperFT_neg, neg_sub]
  have h2 : paperFT (fun t => (χ t : ℂ)) (-ω - l) = conj (taperFT volume χ (l + ω)) := by
    rw [← taperFT_eq_paperFT, ← taperFT_neg]; congr 1; abel
  rw [h1, h2]
  simp only [map_mul, Complex.conj_ofReal]
  ring

lemma locCov_self (f : Freq d → ℝ) (A : Freq d → ℂ) (k : Freq d) :
    locCov f A A k k = (locVar f A k : ℂ) := by
  unfold locCov locVar
  rw [← integral_complex_ofReal]
  congr 1; funext ω
  rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring

/-! ### The design and the model -/

/-- The design of the continuously observed experiment. -/
structure ContDesign (d J : ℕ) where
  /-- side of a cube containing `supp χ` (so `Λ = (2π/L) ℤ^d`) -/
  L : ℝ
  /-- lower frequency cutoff `K₀ > 0` -/
  K₀ : ℝ
  /-- the frequency cutoffs `R_N → ∞` (the paper's `N`) -/
  R : ℕ → ℝ
  /-- the taper -/
  χ : Freq d → ℝ
  /-- the basis `b_0, …, b_J` -/
  b : Fin (J + 1) → Freq d → ℝ

namespace ContDesign

variable (D : ContDesign d J)

/-- The window `χ̂`. -/
noncomputable def A : Freq d → ℂ := paperFT fun t => (D.χ t : ℂ)

/-- `B_j(k) = ∫ b_j(ω)|χ̂(ω-k)|² dω`. -/
noncomputable def B (j : Fin (J + 1)) (k : Fin d → ℤ) : ℝ := locVar (D.b j) D.A (freqPt D.L k)

/-- `B_0`. -/
noncomputable def B0 (k : Fin d → ℤ) : ℝ := D.B 0 k

/-- The regressors `a_j(k) = B_j(k)/B_0(k)`. -/
noncomputable def a (k : Fin d → ℤ) (j : Fin (J + 1)) : ℝ := D.B j k / D.B 0 k

/-- `𝒦_N = {k ∈ Λ⁺ : K₀ ≤ |k| ≤ R_N}`. -/
noncomputable def K (N : ℕ) : Finset (Fin d → ℤ) := freqSet d D.L D.K₀ (D.R N)

/-- The coefficients `X_k = ∫ χ(t) e^{-i⟪k,t⟫} Y(t) dt` of the field with spectral measure `μs`. -/
noncomputable def X (μs : Measure (Freq d)) [IsFiniteMeasure μs] (k : Fin d → ℤ) : (Freq d → ℝ) → ℂ :=
  GaussianLean.fourierCoeff μs volume D.χ (freqPt D.L k)

/-- **The estimator** `μ̂_N = H_N⁻¹ ∑_{k ∈ 𝒦_N} a(k) |X_k|²/B_0(k)`. -/
noncomputable def est (μs : Measure (Freq d)) [IsFiniteMeasure μs] (N : ℕ) (ω : Freq d → ℝ) : Fin (J + 1) → ℝ :=
  (gramOn (D.K N) D.a)⁻¹ *ᵥ ∑ k ∈ D.K N, (‖D.X μs k ω‖ ^ 2 / D.B0 k) • D.a k

/-- `κ_χ = ∑_{m ∈ Λ} |ρ_χ(m)|²`, with `|ρ_χ(m)|² = |∫χ̂(η) conj χ̂(η-m)|²/(∫|χ̂|²)²` (`= |∫χ² e^{-im·t}|²/(∫χ²)²`
by Parseval). -/
noncomputable def kappa : ℝ := ∑' m : Fin d → ℤ, rhoSq D.A (freqPt D.L m)

/-! #### The finite data vector -/

/-- The data vector `(Re X_k, Im X_k)_{k ∈ 𝒦_N}`. -/
noncomputable def ξ (μs : Measure (Freq d)) [IsFiniteMeasure μs] (N : ℕ) (ω : Freq d → ℝ) :
    EuclideanSpace ℝ (Fin (nK (D.K N))) := dataVec (D.X μs) (D.K N) ω

/-- Its covariance matrix. -/
noncomputable def S (μs : Measure (Freq d)) [IsFiniteMeasure μs] (N : ℕ) :
    Matrix (Fin (nK (D.K N))) (Fin (nK (D.K N))) ℝ :=
  momentMat (D.ξ μs N) (gaussianField μs)

/-- The weights `X_k = ∑_t w_k(t) ξ_t`. -/
noncomputable def w (N : ℕ) : (Fin d → ℤ) → Fin (nK (D.K N)) → ℂ := dataW (D.K N)

lemma est_eq (μs : Measure (Freq d)) [IsFiniteMeasure μs] (N : ℕ) (ω : Freq d → ℝ) :
    D.est μs N ω = lsPgram (D.K N) (D.w N) D.a D.B0 (D.ξ μs N ω) := by
  unfold est lsPgram
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [w, ξ, coefVal_dataW _ _ hk, Complex.normSq_eq_norm_sq]

end ContDesign

/-- **The paper's model for Theorem `thm:clt`** (continuous observation), with exactly the paper's regularity:
Assumptions `ass:A`–`ass:C` for a compatible basis, `e_i ∈ C²(S^{d-1})`, and `f`, `b_j` twice continuously
differentiable on `{|ω| > 1}` with the bounds of (B2)/`ass:C` there. Nothing is assumed on `f` near `0` beyond
measurability and `ass:A`; the gradient bound of `lem:locstat` on `{|ω| > 2}` is derived (`f_grad_far`, `Theorem3.Localization`). -/
structure ContModelPaper (D : ContDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (e : Fin (J + 1) → Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ) : Prop where
  L_pos : 0 < D.L
  K0_pos : 0 < D.K₀
  R_pos : ∀ N, 0 < D.R N
  R_tendsto : Tendsto D.R atTop atTop
  chi_smooth : ContDiff ℝ (⊤ : ℕ∞) D.χ
  chi_compact : HasCompactSupport D.χ
  /-- `χ ≢ 0`, in the form `χ̂ ≢ 0` -/
  chi_ne : ∃ η, D.A η ≠ 0
  basis : AssC D.b e β γ γR
  density : AssAB f D.b μ β γR
  /-- `f` is even (`Y` real) -/
  f_even : ∀ ω, f (-ω) = f ω
  /-- Assumption `ass:C` with `e_i ∈ C²(S^{d-1})` and `b_j ∈ C²` on `{|ω| > 1}` (the derivatives in `ass:C` exist) -/
  basis_C2 : AssC2 D.b e β γ γR
  /-- (B2): `f` is differentiable on `{|ω| > 1}` (the derivative bounds of (B2) are `density.rem_symbol`) -/
  f_diff : DifferentiableOn ℝ f {ω : Freq d | 1 < ‖ω‖}
  d_pos : 0 < d
  two_beta : (d : ℝ) < 2 * β
  gamma_zero : γ 0 = 0
  gamma_mono : StrictMono γ
  gamma_le : ∀ j, γ j ≤ d / 2
  gammaR : (d : ℝ) / 2 < γR
namespace ContModelPaper

variable {D : ContDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : ContModelPaper D f μ e β γ γR)
include M

lemma gamma_nonneg (j : Fin (J + 1)) : 0 ≤ γ j := by
  rw [← M.gamma_zero]; exact M.gamma_mono.monotone (Fin.zero_le j)
lemma chiC_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (D.χ t : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp M.chi_smooth
lemma chiC_compact : HasCompactSupport (fun t => (D.χ t : ℂ)) :=
  M.chi_compact.comp_left Complex.ofReal_zero
lemma chi_integrable : Integrable D.χ :=
  M.chi_smooth.continuous.integrable_of_hasCompactSupport M.chi_compact
lemma A_rapid : RapidDecay D.A := paperFT_rapidDecay M.chiC_smooth M.chiC_compact
lemma A_cont : Continuous D.A := (contDiff_paperFT M.chiC_smooth M.chiC_compact).continuous
lemma f_int : Integrable f := M.density.integrable M.two_beta
lemma f_nonneg (ω : Freq d) : 0 ≤ f ω := (M.density.pos ω).le
/-! ### The covariances of the data vector -/

variable [IsFiniteMeasure (spectralMeasure volume f)]

lemma hasGaussianLaw_reIm (K : Finset (Fin d → ℤ)) :
    HasGaussianLaw (fun ω (p : K × Bool) => reIm (D.X (spectralMeasure volume f) p.1 ω) p.2)
      (gaussianField (spectralMeasure volume f)) :=
  hasGaussianLaw_re_im_fieldIntegralC (spectralMeasure volume f) volume
    (a := fun k : K => coeffWeight D.χ (freqPt D.L k)) fun k => integrable_coeffWeight M.chi_integrable _
lemma integral_reIm (k : Fin d → ℤ) (b : Bool) :
    ∫ ω, reIm (D.X (spectralMeasure volume f) k ω) b ∂(gaussianField (spectralMeasure volume f)) = 0 := by
  have ha := integrable_coeffWeight M.chi_integrable (freqPt D.L k) (ν := volume)
  cases b
  · have h := integral_congr_ae (im_fieldIntegralC_ae (spectralMeasure volume f) volume ha)
    rw [integral_eq_zero_of_isCenteredGaussianL2 (isCenteredGaussianL2_fieldIntegral _ _ _)] at h
    simpa [reIm, ContDesign.X, GaussianLean.fourierCoeff] using h
  · have h := integral_congr_ae (re_fieldIntegralC_ae (spectralMeasure volume f) volume ha)
    rw [integral_eq_zero_of_isCenteredGaussianL2 (isCenteredGaussianL2_fieldIntegral _ _ _)] at h
    simpa [reIm, ContDesign.X, GaussianLean.fourierCoeff] using h
/-- **The data vector is `N(0, S_N)`.** -/
theorem hasLaw_ξ (N : ℕ) :
    HasLaw (D.ξ (spectralMeasure volume f) N) (multivariateGaussian 0 (D.S (spectralMeasure volume f) N))
      (gaussianField (spectralMeasure volume f)) :=
  hasLaw_dataVec _ _ (M.hasGaussianLaw_reIm _) fun k _ b => M.integral_reIm k b
lemma posSemidef_S (N : ℕ) : (D.S (spectralMeasure volume f) N).PosSemidef :=
  momentMat_posSemidef (hasGaussianLaw_dataVec _ _ (M.hasGaussianLaw_reIm _))
/-- `coefCov S_N w_k w_ℓ = conj (∫ f χ̂(ω-k) conj χ̂(ω-ℓ))`. -/
theorem coefCov_eq (N : ℕ) {k l : Fin d → ℤ} (hk : k ∈ D.K N) (hl : l ∈ D.K N) :
    coefCov (D.S (spectralMeasure volume f) N) (D.w N k) (D.w N l) =
      conj (locCov f D.A D.A (freqPt D.L k) (freqPt D.L l)) := by
  unfold ContDesign.S ContDesign.w ContDesign.ξ
  rw [coefCov_dataW _ _ (M.hasGaussianLaw_reIm _) hk hl,
    ContDesign.A, locCov_eq_conj, Complex.conj_conj]
  exact covCoeff_density M.f_int M.f_nonneg M.f_even M.chi_integrable _ _
theorem coefPCov_eq (N : ℕ) {k l : Fin d → ℤ} (hk : k ∈ D.K N) (hl : l ∈ D.K N) :
    coefPCov (D.S (spectralMeasure volume f) N) (D.w N k) (D.w N l) =
      conj (pseudoCov f D.A (freqPt D.L k) (freqPt D.L l)) := by
  unfold ContDesign.S ContDesign.w ContDesign.ξ
  rw [coefPCov_dataW _ _ (M.hasGaussianLaw_reIm _) hk hl,
    ContDesign.A, pseudoCov_eq_conj, Complex.conj_conj]
  exact pcovCoeff_density M.f_int M.f_nonneg M.f_even M.chi_integrable _ _
/-- `v_k = E|X_k|² = ∫ f |χ̂(ω-k)|²`. -/
theorem coefVar_eq (N : ℕ) {k : Fin d → ℤ} (hk : k ∈ D.K N) :
    coefVar (D.S (spectralMeasure volume f) N) (D.w N) k = locVar f D.A (freqPt D.L k) := by
  rw [coefVar, M.coefCov_eq N hk hk, locCov_self, Complex.conj_ofReal, Complex.ofReal_re]
theorem rSq_eq (N : ℕ) {k l : Fin d → ℤ} (hk : k ∈ D.K N) (hl : l ∈ D.K N) :
    rSq (D.S (spectralMeasure volume f) N) (D.w N) k l =
      ‖locCov f D.A D.A (freqPt D.L k) (freqPt D.L l)‖ ^ 2 /
        (locVar f D.A (freqPt D.L k) * locVar f D.A (freqPt D.L l)) := by
  rw [rSq, M.coefCov_eq N hk hl, M.coefVar_eq N hk, M.coefVar_eq N hl, Complex.norm_conj]
theorem pSq_eq (N : ℕ) {k l : Fin d → ℤ} (hk : k ∈ D.K N) (hl : l ∈ D.K N) :
    pSq (D.S (spectralMeasure volume f) N) (D.w N) k l =
      ‖pseudoCov f D.A (freqPt D.L k) (freqPt D.L l)‖ ^ 2 /
        (locVar f D.A (freqPt D.L k) * locVar f D.A (freqPt D.L l)) := by
  rw [pSq, M.coefPCov_eq N hk hl, M.coefVar_eq N hk, M.coefVar_eq N hl, Complex.norm_conj]
end ContModelPaper

end Microergodic
