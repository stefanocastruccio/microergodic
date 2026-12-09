import Mathlib
import Microergodic.Grid.Theorem5aGram
import Microergodic.Theorem3.LatticeStep2
import GaussianLean.Lattice.Counting

/-!
# Theorem `thm:grid`(a) with Step 2 proved from the uniform lemmas
(paper: Section `app:grid`, "Uniform versions of Lemmas `lem:loc`–`lem:locstat`", "Regressors and
remainder", "Conclusion"; Step 2 and Lemma `lem:noconc`)

`thm_grid_a_paper_K` (GKPaper) takes, besides `GridJetSmoothing`, the Step-2 conclusions `loc_rowSum`,
`loc_eps_decay`, `step2_symm`, `step2_complete`, `step2_conj` as hypotheses. Here these are **proved** from the
general lattice form of Step 2 (`LatticeStep2`, `Microergodic/Theorem3/LatticeStep2.lean`) and the lattice counting of Lemma `lem:noconc`
(`GaussianLean/Lattice/Counting.lean`), so that the remaining inputs are the paper's lemma-level statements (`GridUniformLemmas`):

* `loc_r`, `loc_p`: Lemma `lem:loc`(b), uniformly in `h` ("Uniform versions", items 3–4);
* `locstat`, `rho_*`, `kappa_eq`: Lemma `lem:locstat`, uniformly in `h` (item 3), with
  `κ_χ = ∑_m |ρ_χ(m)|²` (Parseval on the torus, Section `sec:clt`);
* `reg_grad`: the gradient bound `|∇_k a^h_j(k)| ≤ C|k|^{-γ_j-1}`, integrated along `[k, ℓ]` for
  `|k-ℓ| ≤ |k|/2` ("Regressors and remainder").
-/

open MeasureTheory ProbabilityTheory Filter Matrix Finset GaussianLean
open scoped Real Topology

namespace Microergodic

variable {d J : ℕ}

/-- The lemma-level inputs of Step 2 on the grid (paper: `app:grid`, "Uniform versions", items 3–4, and
"Regressors and remainder"). -/
structure GridUniformLemmas (D : GridDesign d J) (f : Freq d → ℝ) (γ : Fin (J + 1) → ℝ)
    (ρsq : (Fin d → ℤ) → ℝ) : Prop where
  loc_r : ∃ M C : ℝ, 2 * (d : ℝ) + 2 < M ∧ ∀ N, ∀ k ∈ D.K N, ∀ l ∈ D.K N,
    rSq (D.S f N) (D.w N) k l ≤ C * (1 + ‖latticePt d (2 * π / D.L) (k - l)‖) ^ (-M)
  loc_p : ∃ M C : ℝ, 2 * (d : ℝ) < M ∧ ∀ N, ∀ k ∈ D.K N, ∀ l ∈ D.K N,
    pSq (D.S f N) (D.w N) k l ≤ C * (1 + ‖latticePt d (2 * π / D.L) (k + l)‖) ^ (-M)
  locstat : ∃ M C : ℝ, (d : ℝ) < M ∧ ∀ N, ∀ k ∈ D.K N, ∀ l ∈ D.K N,
    |rSq (D.S f N) (D.w N) k l - ρsq (l - k)| ≤
      C * (1 + ‖latticePt d (2 * π / D.L) (l - k)‖) ^ (-M) * (1 + ‖latticePt d (2 * π / D.L) k‖)⁻¹
  rho_nonneg : ∀ m, 0 ≤ ρsq m
  rho_summable : Summable ρsq
  kappa_eq : ∑' m, ρsq m = kappaChi D.χ D.L
  reg_grad : ∃ C, ∀ N, ∀ k ∈ D.K N, ∀ l ∈ D.K N,
    ‖latticePt d (2 * π / D.L) (k - l)‖ ≤ ‖latticePt d (2 * π / D.L) k‖ / 2 → ∀ j,
    |D.a N k j - D.a N l j| ≤ C * ‖latticePt d (2 * π / D.L) (k - l)‖ *
      (1 + ‖latticePt d (2 * π / D.L) k‖)⁻¹ * ‖freqPt D.L k‖ ^ (-γ j)

namespace GridModelPaper

variable {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}

/-- The diagonal rates of `Grid.FrequencyShell` in the form `D_{N,jj} ≥ c·rate_j(R_N)`, `R_N = cπ/h_N`. -/
lemma diag_envRate (M : GridModelPaper D f μ e β γ γR) (X : GridRegExpansion D e β γ) (j : Fin (J + 1)) :
    ∃ c > 0, ∀ᶠ N in atTop, c * envRate d (γ j) (D.c * π / D.h N) ≤ gramDiag (D.K N) (D.a N) j := by
  obtain ⟨c, hc, hev⟩ := M.diag_rate_of_expansion M.gridWindowFacts X j
  have hcπ : 0 < D.c * π := mul_pos M.design.c_pos Real.pi_pos
  by_cases hj : γ j < d / 2
  · have h2 : 2 * γ j < d := by linarith
    refine ⟨c * (D.c * π) ^ (-((d : ℝ) - 2 * γ j)), by positivity, ?_⟩
    filter_upwards [hev] with N hN
    simp only [hj, ite_true] at hN
    simp only [envRate, h2, ite_true]
    have hh := M.design.h_pos N
    refine le_trans (le_of_eq ?_) hN
    rw [Real.div_rpow hcπ.le hh.le, Real.rpow_neg hcπ.le, show 2 * γ j - d = -((d : ℝ) - 2 * γ j) by ring,
      Real.rpow_neg hh.le]
    have : 0 < (D.c * π) ^ ((d : ℝ) - 2 * γ j) := Real.rpow_pos_of_pos hcπ _
    field_simp
  · have h2 : ¬ 2 * γ j < d := by intro h; exact hj (by linarith)
    refine ⟨c / 2, by positivity, ?_⟩
    have hlog : Tendsto (fun N => Real.log (D.c * π / D.h N)) atTop atTop :=
      Real.tendsto_log_atTop.comp ((M.inv_h_tendsto).const_mul_atTop hcπ |>.congr fun N => by
        rw [div_eq_mul_inv])
    filter_upwards [hev, hlog.eventually_ge_atTop (2 * |Real.log (D.c * π)|)] with N hN hL
    simp only [hj, ite_false] at hN
    simp only [envRate, h2, ite_false]
    have hh := M.design.h_pos N
    have e1 : Real.log (D.c * π / D.h N) = Real.log (D.c * π) + Real.log (1 / D.h N) := by
      rw [div_eq_mul_one_div, Real.log_mul hcπ.ne' (by positivity)]
    have : Real.log (D.c * π / D.h N) / 2 ≤ Real.log (1 / D.h N) := by
      rw [e1] at hL ⊢; linarith [le_abs_self (Real.log (D.c * π))]
    calc c / 2 * Real.log (D.c * π / D.h N) = c * (Real.log (D.c * π / D.h N) / 2) := by ring
      _ ≤ c * Real.log (1 / D.h N) := mul_le_mul_of_nonneg_left this hc.le
      _ ≤ _ := hN

/-- **`LatticeStep2` holds for the paper's grid model** given the jet smoothing and the uniform lemmas. -/
theorem latticeStep2 (M : GridModelPaper D f μ e β γ γR) (S : GridJetSmoothing D e β γ)
    {ρsq : (Fin d → ℤ) → ℝ} (U : GridUniformLemmas D f γ ρsq) :
    ∃ g : ℕ → Fin (J + 1) → (Fin d → ℤ) → ℝ, LatticeStep2 (2 * π / D.L) (D.S f) D.K D.w D.a
      (gridGc e β γ D.c) ρsq (kappaChi D.χ D.L) g := by
  have hL := M.design.L_pos
  have hK := M.design.K0_pos
  have hd := M.d_pos
  have ha : 0 < 2 * π / D.L := by positivity
  have W := M.gridWindowFacts
  have X : GridRegExpansion D e β γ := M.expansion_of_smoothing W S
  obtain ⟨C1, hC1⟩ := M.C1_of_window W
  obtain ⟨Cgr, hCgr⟩ := U.reg_grad
  set Ce := |C1| + 1
  have hCe : 0 < Ce := by positivity
  set g : ℕ → Fin (J + 1) → (Fin d → ℤ) → ℝ := fun _ j k => Ce * ‖freqPt D.L k‖ ^ (-γ j)
  have hcπ : 0 < D.c * π := mul_pos M.design.c_pos Real.pi_pos
  have hR : Tendsto (fun N => D.c * π / D.h N) atTop atTop :=
    (M.inv_h_tendsto.const_mul_atTop hcπ).congr fun N => by rw [div_eq_mul_inv]
  have hγd : ∀ j, 2 * γ j ≤ d := fun j => by have := M.gamma_le j; linarith
  obtain ⟨hmass, hfin, hlay⟩ := powerEnvelope_inputs (p := J + 1) hd hL hK M.gamma_nonneg hγd (fun _ => Ce) hR
    (D := fun N j => gramDiag (D.K N) (D.a N) j) (M.diag_envRate X)
  have hDt : ∀ j, Tendsto (fun N => gramDiag (D.K N) (D.a N) j) atTop atTop := by
    intro j
    obtain ⟨c, hc, hDc⟩ := M.diag_envRate X j
    have hrate : Tendsto (fun N => envRate d (γ j) (D.c * π / D.h N)) atTop atTop := by
      unfold envRate; split_ifs with h
      · exact (tendsto_rpow_atTop (by linarith)).comp hR
      · exact Real.tendsto_log_atTop.comp hR
    exact tendsto_atTop_mono' _ hDc (hrate.const_mul_atTop hc)
  have hP : ∀ N, (D.S f N).PosSemidef := fun N =>
    gridCov_posSemidef (fun ω => (M.density.pos ω).le) (M.density.integrable M.two_beta) (D.t N)
  refine ⟨g, {
    a_pos := ha
    posSemidef := hP
    var_pos := M.positivity.var_pos
    K_lexPos := fun N k hk => ((mem_freqSet hL).1 hk).1
    gram_posDef := M.gram_posDef
    diag_tendsto := hDt
    normGram_tendsto := M.normGram_tendsto_of_expansion W X
    regressor_bdd := M.positivity.regressor_bdd
    env_nonneg := fun N j k => mul_nonneg hCe.le (Real.rpow_nonneg (norm_nonneg _) _)
    env_bound := fun N k hk j => (hC1 N k hk j).trans
      (mul_le_mul_of_nonneg_right (by simp only [Ce]; linarith [le_abs_self C1])
        (Real.rpow_nonneg (norm_nonneg _) _))
    env_grad := ⟨Cgr / Ce, fun N k hk l hl hkl j => (hCgr N k hk l hl hkl j).trans (le_of_eq (by
      simp only [g]; field_simp))⟩
    env_mass := hmass
    env_finite := hfin
    env_layer := hlay
    loc_r := U.loc_r
    loc_p := U.loc_p
    locstat := U.locstat
    rho_nonneg := U.rho_nonneg
    rho_summable := U.rho_summable
    kappa_eq := U.kappa_eq }⟩

/-- `GridAnalyticInputsK` from the jet smoothing and the uniform lemmas: all Step-2 fields are proved. -/
theorem analyticInputsK_of_uniform (M : GridModelPaper D f μ e β γ γR) (S : GridJetSmoothing D e β γ)
    {ρsq : (Fin d → ℤ) → ℝ} (U : GridUniformLemmas D f γ ρsq) : GridAnalyticInputsK D f μ e β γ γR := by
  obtain ⟨g, H⟩ := M.latticeStep2 S U
  obtain ⟨C, hC⟩ := M.C3_of_window M.gridWindowFacts
  obtain ⟨η₁, hη₁, hε⟩ := eps_decay_of_C1_C3 M.positivity M.design.L_pos (γ := γ)
    (fun i => lt_of_le_of_lt (M.gamma_nonneg 0) (M.gamma_mono (Fin.succ_pos i))) (M.C1_of_window M.gridWindowFacts)
    ⟨C, γR, by linarith [M.gammaR], hC⟩
  exact { jet_smoothing := S
          loc_rowSum := H.loc_rowSum
          loc_eps_decay := LatticeStep2.loc_eps_decay_of H _ hη₁ hε
          step2_symm := H.step2_symm
          step2_complete := H.step2_complete
          step2_conj := H.step2_conj }

end GridModelPaper

/-- **Theorem `thm:grid`(a) for the paper's model, Step 2 proved**: the remaining inputs are the jet smoothing
(`GridJetSmoothing`) and the uniform lemmas (`GridUniformLemmas`). -/
theorem thm_grid_a_paper_TC (D : GridDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (e : Fin (J + 1) → Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ)
    (M : GridModelPaper D f μ e β γ γR) (S : GridJetSmoothing D e β γ)
    {ρsq : (Fin d → ℤ) → ℝ} (U : GridUniformLemmas D f γ ρsq)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N))
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 1))}
    (hY : HasLaw Y (multivariateGaussian 0
      ((μ 0 ^ 2 * kappaChi D.χ D.L) • (gridGc e β γ D.c)⁻¹)) P') :
    (gridGc e β γ D.c).PosDef ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.a N))
        (WithLp.toLp 2 (D.est N (ξ N ω).ofLp) - WithLp.toLp 2 μ))
      atTop Y P P' :=
  thm_grid_a_paper_K D f μ e β γ γR M (M.analyticInputsK_of_uniform S U) ξ hξ hY

end Microergodic
