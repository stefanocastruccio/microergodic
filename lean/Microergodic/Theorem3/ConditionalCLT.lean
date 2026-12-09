import Mathlib
import Microergodic.Theorem3.Localization
import Microergodic.Grid.C2FromC1C3
import Microergodic.Grid.Theorem5aReduction

/-!
# Theorem `thm:clt` (asymptotic normality, continuous observation) for the paper's model
(paper: Theorem `thm:clt`; proof of Theorem `thm:clt` and Lemmas `lem:loc`,
`lem:locstat`, `lem:noconc`, `lem:G`)

**Theorem** (`thm_clt_paper`). For the path of `Y` observed through the tapered coefficients
`X_k = ∫ χ(t)e^{-i⟪k,t⟫}Y(t)dt`, `Y` the centered Gaussian field with spectral density `f`, under Assumptions
`ass:A`–`ass:C` with a compatible basis (`ContModelPaper`), and the smoothing hypotheses `ContSmoothingFacts`:

`D_N^{1/2}(μ̂_N - μ) ⇒ N(0, μ₀² κ_χ G⁻¹)`, with `G = contG e γ` positive definite.

**Proved here or in the imported files:** the coefficients form a centered Gaussian vector with law
`multivariateGaussian 0 S_N` and covariances `Σ_{kℓ}, Π_{kℓ}, v_k` given by the spectral integrals (`Theorem3.ContinuousData`,
`Theorem3.ContinuousModel`, `GaussianLean/SamplePaths`); Lemma `lem:loc` (`loc_r`, `loc_p`) and Lemma `lem:locstat` (`locstat`) on the
lattice (`Theorem3.Localization`); the exact linear model `v_k = ∑_j μ_j B_j(k) + v_{R̃}(k)`; (C2) from (C1), (C3); (C1) from the
regressor expansion; Lemma `lem:G` (`H̃_N → G`, `G ≻ 0`, `D_{N,jj} ≍ R_N^{d-2γ_j}` or `log R_N`) by Riemann sums
(`Theorem3.GramLimit`); Lemma `lem:noconc` (`GaussianLean/Lattice/Counting`); Step 2 (`Theorem3.LatticeStep2`); Steps 1 and 3 (`GaussianLean/PeriodogramRegression/Normality`).

**Hypotheses (`ContSmoothingFacts`, not proved here)**, the consequences of Lemma `lem:smooth` for the basis and the
remainder ("(C1)–(C3)" of the paper), each a statement about deterministic integrals:
* `expansion`: `a_j(k) = |k|^{-γ_j}ẽ_j(k/|k|) + o(|k|^{-γ_j})`;
* `reg_grad`: `|a_j(k) - a_j(ℓ)| ≤ C|k-ℓ|(1+|k|)^{-1}|k|^{-γ_j}` for `|k-ℓ| ≤ |k|/2` (the gradient bound of (C1));
* `C3`: `|v_{R̃}(k)/B_0(k)| ≤ C|k|^{-γ_{J+1}}`.
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean
open scoped Real Topology

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d J : ℕ}

/-- **The smoothing hypotheses** ((C1)–(C3) of the paper, consequences of Lemma `lem:smooth`). -/
structure ContSmoothingFacts (D : ContDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (e : Fin (J + 1) → Freq d → ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ) : Prop where
  /-- the regressor expansion `a_j(k) = |k|^{-γ_j} ẽ_j(k/|k|) + o(|k|^{-γ_j})` -/
  expansion : ∃ η : (Fin d → ℤ) → ℝ, Tendsto η cofinite (𝓝 0) ∧ ∀ k, D.K₀ ≤ ‖freqPt D.L k‖ → ∀ j,
    |D.a k j - ‖freqPt D.L k‖ ^ (-γ j) * dirC e j (freqPt D.L k)| ≤ |η k| * ‖freqPt D.L k‖ ^ (-γ j)
  /-- (C1), gradient part, integrated along `[k, ℓ]` -/
  reg_grad : ∃ C, ∀ k l, D.K₀ ≤ ‖freqPt D.L k‖ → D.K₀ ≤ ‖freqPt D.L l‖ →
    ‖latticePt d (2 * π / D.L) (k - l)‖ ≤ ‖latticePt d (2 * π / D.L) k‖ / 2 → ∀ j,
    |D.a k j - D.a l j| ≤ C * ‖latticePt d (2 * π / D.L) (k - l)‖ *
      (1 + ‖latticePt d (2 * π / D.L) k‖)⁻¹ * ‖freqPt D.L k‖ ^ (-γ j)
  /-- (C3): `|v_{R̃}(k)/B_0(k)| ≤ C|k|^{-γ_{J+1}}` -/
  C3 : ∃ C, ∀ k, D.K₀ ≤ ‖freqPt D.L k‖ →
    |locVar (f - ∑ j, μ j • D.b j) D.A (freqPt D.L k) / D.B0 k| ≤ C * ‖freqPt D.L k‖ ^ (-γR)

namespace ContModelPaper

variable {D : ContDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : ContModelPaper D f μ e β γ γR)
include M

/-- The setting of Lemma `lem:G`. -/
theorem gramSetup (S : ContSmoothingFacts D f μ e γ γR) : ContGramSetup D.L D.K₀ D.R e γ D.a where
  d_pos := M.d_pos
  L_pos := M.L_pos
  K0_pos := M.K0_pos
  R_pos := M.R_pos
  R_tendsto := M.R_tendsto
  gamma_nonneg := M.gamma_nonneg
  gamma_mono := M.gamma_mono
  gamma_le := M.gamma_le
  e_cont := M.basis.e_cont
  e_even := M.basis.e_even
  e0_pos := M.basis.e0_pos
  e_ne := M.basis.e_ne
  a_even := fun k j => M.a_neg k j
  expansion := S.expansion
lemma mem_K {N : ℕ} {k : Fin d → ℤ} (hk : k ∈ D.K N) : D.K₀ ≤ ‖freqPt D.L k‖ :=
  ((mem_freqSet M.L_pos).1 hk).2.1
/-- (C1) on `𝒦_N`. -/
lemma C1_K (S : ContSmoothingFacts D f μ e γ γR) :
    ∃ C, ∀ N, ∀ k ∈ D.K N, ∀ j, |D.a k j| ≤ C * ‖freqPt D.L k‖ ^ (-γ j) := by
  obtain ⟨C, -, hC⟩ := (M.gramSetup S).C1
  exact ⟨C, fun N k hk j => hC k (M.mem_K hk) j⟩
variable [IsFiniteMeasure (spectralMeasure volume f)]

/-- **`LatticeStep2` for the continuously observed field.** -/
theorem latticeStep2 (S : ContSmoothingFacts D f μ e γ γR) :
    ∃ g : ℕ → Fin (J + 1) → (Fin d → ℤ) → ℝ, LatticeStep2 (2 * π / D.L) (D.S (spectralMeasure volume f)) D.K
      D.w (fun _ => D.a) (contG e γ) (rhoL D) D.kappa g := by
  have G := M.gramSetup S
  have hL := M.L_pos
  have hK := M.K0_pos
  have hd := M.d_pos
  obtain ⟨C1, hC10, hC1⟩ := G.C1
  obtain ⟨Cgr, hCgr⟩ := S.reg_grad
  set Ce := C1 + 1
  have hCe : 0 < Ce := by positivity
  set g : ℕ → Fin (J + 1) → (Fin d → ℤ) → ℝ := fun _ j k => Ce * ‖freqPt D.L k‖ ^ (-γ j)
  have hγd : ∀ j, 2 * γ j ≤ d := fun j => by have := M.gamma_le j; linarith
  obtain ⟨hmass, hfin, hlay⟩ := powerEnvelope_inputs (p := J + 1) hd hL hK M.gamma_nonneg hγd (fun _ => Ce)
    M.R_tendsto (D := fun N j => gramDiag (freqSet d D.L D.K₀ (D.R N)) D.a j) G.diag_envRate
  refine ⟨g, {
    a_pos := by positivity
    posSemidef := M.posSemidef_S
    var_pos := M.var_pos
    K_lexPos := fun N k hk => ((mem_freqSet hL).1 hk).1
    gram_posDef := G.contG_posDef
    diag_tendsto := G.diag_tendsto
    normGram_tendsto := G.normGram_tendsto
    regressor_bdd := ⟨∑ j, C1 * D.K₀ ^ (-γ j), fun N k hk j => by
      have hkK := M.mem_K hk
      refine (hC1 k hkK j).trans ?_
      refine le_trans ?_ (Finset.single_le_sum (f := fun j => C1 * D.K₀ ^ (-γ j))
        (fun j _ => by positivity) (Finset.mem_univ j))
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hK hkK (by linarith [M.gamma_nonneg j])) hC10⟩
    env_nonneg := fun N j k => mul_nonneg hCe.le (Real.rpow_nonneg (norm_nonneg _) _)
    env_bound := fun N k hk j => (hC1 k (M.mem_K hk) j).trans
      (mul_le_mul_of_nonneg_right (by simp only [Ce]; linarith) (Real.rpow_nonneg (norm_nonneg _) _))
    env_grad := ⟨Cgr / Ce, fun N k hk l hl hkl j => (hCgr k l (M.mem_K hk) (M.mem_K hl) hkl j).trans
      (le_of_eq (by simp only [g]; field_simp))⟩
    env_mass := hmass
    env_finite := hfin
    env_layer := hlay
    loc_r := M.loc_r
    loc_p := M.loc_p
    locstat := M.locstat
    rho_nonneg := fun m => rhoL_nonneg m
    rho_summable := rho_summable M.A_rapid hL
    kappa_eq := rfl }⟩
/-- `v_k/B_0(k) - a(k)ᵀμ = v_{R̃}(k)/B_0(k)`. -/
lemma coefVar_div_sub (N : ℕ) {k : Fin d → ℤ} (hk : k ∈ D.K N) :
    coefVar (D.S (spectralMeasure volume f) N) (D.w N) k / D.B0 k - D.a k ⬝ᵥ μ =
      locVar (f - ∑ j, μ j • D.b j) D.A (freqPt D.L k) / D.B0 k := by
  have hB := (M.B0_pos k).ne'
  rw [M.coefVar_eq N hk, M.locVar_decomp]
  have e : D.a k ⬝ᵥ μ = (∑ j, μ j * locVar (D.b j) D.A (freqPt D.L k)) / D.B0 k := by
    rw [dotProduct, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [ContDesign.a, ContDesign.B0, ContDesign.B]; ring
  rw [e, add_div]; ring
/-- (C3) in the form of `PgramInputs.remainder`. -/
lemma remainder (S : ContSmoothingFacts D f μ e γ γR) :
    ∃ η : (Fin d → ℤ) → ℝ, (Summable fun k => η k ^ 2) ∧ ∀ N, ∀ k ∈ D.K N,
      |coefVar (D.S (spectralMeasure volume f) N) (D.w N) k / D.B0 k - D.a k ⬝ᵥ μ| ≤ η k := by
  obtain ⟨C, hC⟩ := S.C3
  refine ⟨fun k => C * ‖freqPt D.L k‖ ^ (-γR), summable_remainder_bound M.L_pos C γR (by linarith [M.gammaR]),
    fun N k hk => ?_⟩
  rw [M.coefVar_div_sub N hk]; exact hC k (M.mem_K hk)
/-- **(C2) from (C1) and (C3)**: `|ε_k| ≤ η₁(k) → 0`. -/
lemma eps_decay (S : ContSmoothingFacts D f μ e γ γR) :
    ∃ η₁ : (Fin d → ℤ) → ℝ, Tendsto η₁ cofinite (𝓝 0) ∧
      ∀ N, ∀ k ∈ D.K N, |epsC (D.S (spectralMeasure volume f) N) (D.w N) D.B0 (μ 0) k| ≤ η₁ k := by
  obtain ⟨C, hC⟩ := M.C1_K S
  obtain ⟨C', hR⟩ := S.C3
  have hγ'0 : 0 < γR := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith [M.gammaR]
  have hγ : ∀ i : Fin J, 0 < γ i.succ := fun i => by
    rw [← M.gamma_zero]; exact M.gamma_mono (Fin.succ_pos i)
  have hμ0 := M.density.mu0_pos
  set η₁ : (Fin d → ℤ) → ℝ := fun k =>
    (∑ i : Fin J, |μ i.succ| * (|C| * ‖freqPt D.L k‖ ^ (-γ i.succ)) + |C'| * ‖freqPt D.L k‖ ^ (-γR)) / μ 0
  refine ⟨η₁, ?_, fun N k hk => ?_⟩
  · have : Tendsto η₁ cofinite (𝓝 ((∑ i : Fin J, |μ i.succ| * (|C| * 0) + |C'| * 0) / μ 0)) :=
      ((tendsto_finsetSum _ fun i _ => ((tendsto_freq_rpow_neg M.L_pos (hγ i)).const_mul _).const_mul _).add
        ((tendsto_freq_rpow_neg M.L_pos hγ'0).const_mul _)).div_const _
    simpa using this
  have hB := M.B0_pos k
  set ρ := locVar (f - ∑ j, μ j • D.b j) D.A (freqPt D.L k) / D.B0 k
  have e' : coefVar (D.S (spectralMeasure volume f) N) (D.w N) k / D.B0 k = D.a k ⬝ᵥ μ + ρ := by
    have := M.coefVar_div_sub N hk; linarith
  have heps : epsC (D.S (spectralMeasure volume f) N) (D.w N) D.B0 (μ 0) k =
      (∑ i : Fin J, D.a k i.succ * μ i.succ + ρ) / μ 0 := by
    unfold epsC
    rw [div_mul_eq_div_div_swap, e', dotProduct, Fin.sum_univ_succ, M.a_zero]
    field_simp
    ring
  rw [heps, abs_div, abs_of_pos hμ0]
  refine div_le_div_of_nonneg_right ?_ hμ0.le
  refine (abs_add_le _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => ?_)) ?_)
  · rw [abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ((hC N k hk i.succ).trans ?_) (abs_nonneg _)
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (norm_nonneg _) _)
  · exact (hR k (M.mem_K hk)).trans (mul_le_mul_of_nonneg_right (le_abs_self _)
      (Real.rpow_nonneg (norm_nonneg _) _))
/-- **`PgramInputs` for the continuously observed field.** -/
theorem pgramInputs (S : ContSmoothingFacts D f μ e γ γR) :
    PgramInputs (D.S (spectralMeasure volume f)) D.K D.w (fun _ => D.a) (fun _ => D.B0) μ (μ 0) D.kappa
      (contG e γ) := by
  obtain ⟨g, H⟩ := M.latticeStep2 S
  obtain ⟨η₁, hη₁, hε⟩ := M.eps_decay S
  exact H.toPgramInputs M.density.mu0_pos.ne' (fun N k _ => (M.B0_pos k).ne') (M.remainder S) hη₁ hε
end ContModelPaper

/-- **Theorem `thm:clt` for the paper's model** (continuous observation, known smoothness):
`G = contG e γ` is positive definite and `D_N^{1/2}(μ̂_N - μ) ⇒ N(0, μ₀² κ_χ G⁻¹)`, where `μ̂_N` (`ContDesign.est`) is
computed from the mean-square coefficients `X_k = ∫ χ(t)e^{-i⟪k,t⟫}Y(t)dt` of the field `Y ~ gaussianField (f dω)`,
`D_N = diag(H_N)`, `κ_χ = ∑_{m ∈ Λ}|ρ_χ(m)|²` (`ContDesign.kappa`). Remaining inputs: `ContSmoothingFacts`. -/
theorem thm_clt_paper (D : ContDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (e : Fin (J + 1) → Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ)
    (M : ContModelPaper D f μ e β γ γR) (S : ContSmoothingFacts D f μ e γ γR)
    [IsFiniteMeasure (spectralMeasure volume f)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 1))}
    (hY : HasLaw Y (multivariateGaussian 0 ((μ 0 ^ 2 * D.kappa) • (contG e γ)⁻¹)) P') :
    (contG e γ).PosDef ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) D.a)
        (WithLp.toLp 2 (D.est (spectralMeasure volume f) N ω) - WithLp.toLp 2 μ))
      atTop Y (fun _ => gaussianField (spectralMeasure volume f)) P' := by
  refine ⟨(M.gramSetup S).contG_posDef, ?_⟩
  have h := periodogram_regression_clt (Ω := fun _ => Freq d → ℝ)
    (P := fun _ => gaussianField (spectralMeasure volume f)) (M.pgramInputs S)
    (fun N => D.ξ (spectralMeasure volume f) N) M.hasLaw_ξ hY
  simp_rw [ContDesign.est_eq]
  exact h
end Microergodic
