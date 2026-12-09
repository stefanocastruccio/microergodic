import Mathlib
import Microergodic.Grid.C2FromC1C3
import Microergodic.Grid.GcPositive
import Microergodic.Grid.Assumptions

/-!
# Theorem `thm:grid`(a) for the paper's model (`thm_grid_a_paper`)
(paper: Section `sec:grid` and Theorem `thm:grid`(a); Section `app:grid`)

`GridModelPaper D f μ e β γ γR` constrains the free objects of `GridDesign`/`thm_grid_a`:
* design (`GridDesignPaper`): `L, K₀ > 0`, `c ∈ (0,1)`, `h_N > 0`, `h_N → 0`; `χ` a `C^∞`, compactly supported taper
  whose support lies in a cube of side `L`; the observed grid points are distinct and contain every point of `h_N ℤ^d`
  where `χ ≠ 0` (other observed points carry zero weight);
* basis: Assumption `ass:C` (`AssC`) with the model's direction functions `e`, exponents `β`, `γ`, `γ_{J+1} = γR`;
* density: Assumptions `ass:A`–`ass:B` in the compatible-basis form (`AssAB`), `μ_0 = c_0 > 0`;
* exponents: `γ_0 = 0 < γ_1 < … < γ_J ≤ d/2 < γ_{J+1}`, `2β > d`;
* the limit matrix is `G_c = gridGc e β γ c`, built from these same `e, β, γ, c`.

**Proved from the model:** `mu0_ne`, `B0_ne`, `var_pos`, `regressor_bdd` (`Grid.Positivity`), `gram_posDef` for this
`G_c` (`Grid.GcPositive`), `eps_decay` from (C1) and (C3) (`Grid.C2FromC1C3`), `diag_tendsto` from the lower rate bounds.

**Analytic hypotheses (`GridAnalyticInputs`, not proved here)**, each stated for the model objects:
(C1) `|a^h_j(k)| ≤ C|k|^{-γ_j}`; (C3) `|ϱ^h_k| ≤ C|k|^{-γ_{J+1}}`; lower rates `D_{N,jj} ≥ c h^{2γ_j-d}`
(`γ_j < d/2`) and `D_{N,JJ} ≥ c log(1/h)` (`γ_J = d/2`); `H̃_N → G_c`; the uniform Lemma `lem:loc` row-sum bound
and weight concentration; the three Step-2 limits.
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean Metric
open scoped Real Topology

namespace Microergodic

variable {d J : ℕ}

/-- **The paper's grid design.** -/
structure GridDesignPaper (D : GridDesign d J) : Prop where
  L_pos : 0 < D.L
  K0_pos : 0 < D.K₀
  c_pos : 0 < D.c
  c_lt_one : D.c < 1
  h_pos : ∀ N, 0 < D.h N
  h_tendsto : Tendsto D.h atTop (𝓝 0)
  chi_smooth : ContDiff ℝ (⊤ : ℕ∞) D.χ
  chi_compact : HasCompactSupport D.χ
  chi_cube : ∃ a : Freq d, tsupport D.χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + D.L}
  pts_inj : ∀ N, Function.Injective (D.pts N)
  pts_cover : ∀ N (m : Fin d → ℤ), D.χ (gridPt (D.h N) m) ≠ 0 → ∃ i, D.pts N i = m
  /-- the grid meets `{χ ≠ 0}` (automatic for small `h`; needed for every `N` by `GridInputs`) -/
  chi_hit : ∀ N, ∃ m : Fin d → ℤ, D.χ (gridPt (D.h N) m) ≠ 0

/-- **The paper's model for Theorem `thm:grid`(a).** -/
structure GridModelPaper (D : GridDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (e : Fin (J + 1) → Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ) : Prop where
  design : GridDesignPaper D
  basis : AssC D.b e β γ γR
  density : AssAB f D.b μ β γR
  d_pos : 0 < d
  two_beta : (d : ℝ) < 2 * β
  gamma_zero : γ 0 = 0
  gamma_mono : StrictMono γ
  gamma_le : ∀ j, γ j ≤ d / 2
  gammaR : (d : ℝ) / 2 < γR

/-- **The analytic inputs of `app:grid` not proved here**, stated for the model objects. -/
structure GridAnalyticInputs (D : GridDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (e : Fin (J + 1) → Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ) : Prop where
  /-- (C1), "Regressors and remainder": `|a^h_j(k)| ≤ C|k|^{-γ_j}` uniformly in `h` -/
  C1 : ∃ C, ∀ N, ∀ k ∈ D.K N, ∀ j, |D.a N k j| ≤ C * ‖freqPt D.L k‖ ^ (-γ j)
  /-- (C3), "Regressors and remainder": `|ϱ^h_k| ≤ C|k|^{-γ_{J+1}}` (Lemma `lem:alias` + Peetre) -/
  C3 : ∃ C, ∀ N, ∀ k ∈ D.K N,
    |gridB (f - ∑ j, μ j • D.b j) D.χ (D.h N) (D.t N) (freqPt D.L k) / D.B0 N k| ≤ C * ‖freqPt D.L k‖ ^ (-γR)
  /-- lower halves of the rates of `thm:grid`(a): `D_{N,jj} ≥ c h^{2γ_j-d}` or `≥ c log(1/h)` ("Riemann sums") -/
  diag_rate : ∀ j, ∃ c > 0, ∀ᶠ N in atTop,
    c * (if γ j < d / 2 then D.h N ^ (2 * γ j - d) else Real.log (1 / D.h N)) ≤ gramDiag (D.K N) (D.a N) j
  /-- "Riemann sums": `H̃_N → G_c` for the model's `G_c` -/
  normGram_tendsto : Tendsto (fun N => normGram (D.K N) (D.a N)) atTop (𝓝 (gridGc e β γ D.c))
  loc_rowSum : ∃ ρ, ∀ N, ∀ k ∈ D.K N, locRowSum (D.S f N) (D.w N) (D.K N) k ≤ ρ
  loc_eps_decay : ∃ η₂ : (Fin d → ℤ) → ℝ, Tendsto η₂ cofinite (𝓝 0) ∧ ∀ N, ∀ k ∈ D.K N,
    ∑ l ∈ D.K N, (rSq (D.S f N) (D.w N) k l + pSq (D.S f N) (D.w N) k l) *
      |epsC (D.S f N) (D.w N) (D.B0 N) (μ 0) l| ≤ η₂ k
  step2_symm : ∀ t, Tendsto (fun N => ∑ k ∈ D.K N, ∑ l ∈ D.K N, rSq (D.S f N) (D.w N) k l *
      (uW (D.K N) (D.a N) t k - uW (D.K N) (D.a N) t l) ^ 2) atTop (𝓝 0)
  step2_complete : ∀ t, Tendsto (fun N => ∑ k ∈ D.K N, uW (D.K N) (D.a N) t k ^ 2 *
      |∑ l ∈ D.K N, rSq (D.S f N) (D.w N) k l - kappaChi D.χ D.L|) atTop (𝓝 0)
  step2_conj : ∀ t, Tendsto (fun N => ∑ k ∈ D.K N, ∑ l ∈ D.K N, |uW (D.K N) (D.a N) t k| *
      |uW (D.K N) (D.a N) t l| * pSq (D.S f N) (D.w N) k l) atTop (𝓝 0)

namespace GridModelPaper

variable {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : GridModelPaper D f μ e β γ γR)
include M

lemma beta_nonneg : 0 ≤ β := by have := M.two_beta; have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith

lemma gamma_nonneg (j : Fin (J + 1)) : 0 ≤ γ j := by
  rw [← M.gamma_zero]; exact M.gamma_mono.monotone (Fin.zero_le j)

lemma gammaR_nonneg : 0 ≤ γR := by
  have := M.gammaR; have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith

lemma b_int (j : Fin (J + 1)) : Integrable (D.b j) :=
  M.basis.integrable M.two_beta M.beta_nonneg M.gamma_nonneg M.gammaR_nonneg j

/-- The positivity hypotheses hold for the paper's model. -/
theorem positivity : GridPositivity D f μ where
  h_ne N := (M.design.h_pos N).ne'
  pts_inj := M.design.pts_inj
  chi_hit N := by
    obtain ⟨m, hm⟩ := M.design.chi_hit N
    obtain ⟨i, hi⟩ := M.design.pts_cover N m hm
    exact ⟨i, by simp only [GridDesign.t, hi]; exact hm⟩
  f_int := M.density.integrable M.two_beta
  f_pos := M.density.pos
  b_int := M.b_int
  b0_pos := M.basis.b0_pos
  b_dom := M.basis.dom M.beta_nonneg M.gamma_nonneg M.gammaR_nonneg
  mu0_pos := M.density.mu0_pos

/-- The hypotheses on the limit objects hold for the paper's model. -/
theorem gcHyp : GcHyp e β γ D.c where
  d_pos := M.d_pos
  c_pos := M.design.c_pos
  c_lt_one := M.design.c_lt_one
  two_beta := M.two_beta
  gamma_nonneg := M.gamma_nonneg
  gamma_mono := M.gamma_mono
  gamma_le := M.gamma_le
  e_cont := M.basis.e_cont
  e0_pos := M.basis.e0_pos
  e_ne := M.basis.e_ne

/-- `G_c` of the model is positive definite. -/
theorem gram_posDef : (gridGc e β γ D.c).PosDef := M.gcHyp.gridGc_posDef

lemma h_nhdsGT : Tendsto D.h atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨M.design.h_tendsto, Eventually.of_forall M.design.h_pos⟩

/-- `D_{N,jj} → ∞` from the lower rate bounds. -/
theorem diag_tendsto (A : GridAnalyticInputs D f μ e β γ γR) (j : Fin (J + 1)) :
    Tendsto (fun N => gramDiag (D.K N) (D.a N) j) atTop atTop := by
  obtain ⟨c, hc, hev⟩ := A.diag_rate j
  refine tendsto_atTop_mono' atTop hev (Tendsto.const_mul_atTop hc ?_)
  by_cases hj : γ j < d / 2
  · simp only [hj, ite_true]
    exact (tendsto_rpow_neg_nhdsGT_zero (by linarith)).comp M.h_nhdsGT
  · simp only [hj, ite_false, one_div]
    have : Tendsto (fun N => (D.h N)⁻¹) atTop atTop := tendsto_inv_nhdsGT_zero.comp M.h_nhdsGT
    exact Real.tendsto_log_atTop.comp this

/-- **The model and the analytic inputs give `GridInputs` for `G_c = gridGc e β γ c`.** -/
theorem toGridInputs (A : GridAnalyticInputs D f μ e β γ γR) : GridInputs D f μ (gridGc e β γ D.c) where
  mu0_ne := M.positivity.mu0_ne
  gram_posDef := M.gram_posDef
  diag_tendsto := M.diag_tendsto A
  normGram_tendsto := A.normGram_tendsto
  regressor_bdd := M.positivity.regressor_bdd
  B0_ne := M.positivity.B0_ne
  var_pos := M.positivity.var_pos
  remainder := by
    obtain ⟨C, hC⟩ := A.C3
    exact ⟨C, γR, by linarith [M.gammaR], hC⟩
  eps_decay := by
    obtain ⟨C, hC⟩ := A.C3
    refine eps_decay_of_C1_C3 M.positivity M.design.L_pos (γ := γ)
      (fun i => lt_of_le_of_lt (M.gamma_nonneg 0) (M.gamma_mono (Fin.succ_pos i))) A.C1
      ⟨C, γR, by linarith [M.gammaR], hC⟩
  loc_rowSum := A.loc_rowSum
  loc_eps_decay := A.loc_eps_decay
  step2_symm := A.step2_symm
  step2_complete := A.step2_complete
  step2_conj := A.step2_conj

end GridModelPaper

/-- **Theorem `thm:grid`(a) for the paper's model.** Under the model `GridModelPaper` (design, Assumptions
`ass:A`–`ass:C`, exponents) and the analytic inputs `GridAnalyticInputs` of Section `app:grid`,
`D_N^{1/2}(μ̂^h_N - μ) ⇒ N(0, μ₀² κ_χ G_c⁻¹)` with `G_c = gridGc e β γ c` built from the model's `e, β, γ`;
`G_c` is positive definite. -/
theorem thm_grid_a_paper (D : GridDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (e : Fin (J + 1) → Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ)
    (M : GridModelPaper D f μ e β γ γR) (A : GridAnalyticInputs D f μ e β γ γR)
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
  ⟨M.gram_posDef, thm_grid_a D M.design.L_pos f (fun ω => (M.density.pos ω).le)
    (M.density.integrable M.two_beta) M.b_int μ e β γ (M.toGridInputs A) ξ hξ hY⟩

end Microergodic
