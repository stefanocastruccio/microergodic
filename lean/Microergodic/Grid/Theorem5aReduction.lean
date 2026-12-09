import Mathlib
import Microergodic.Grid.Model
import Microergodic.Grid.LimitObjects
import GaussianLean.PeriodogramRegression.CauchySchwarz
import GaussianLean.PeriodogramRegression.Factors

/-!
# Theorem `thm:grid`(a): asymptotic normality for gridded data, known smoothness

(paper: Theorem `thm:grid`(a); proof in Section `app:grid`)

**Setting.** A grid design (`GridDesign`) fixes the taper `χ`, its cube side `L`, the cutoff `K₀`, the constant
`c ∈ (0,1)`, spacings `h_N → 0`, the observed grid points `t = h_N m` (`m ∈ ℤ^d`), and the basis `b_0, …, b_J`.
For each `N`, the data are the finite centered Gaussian vector `(Y(t_i))_i` with covariance `[K(t_i - t_j)]`,
`K(x) = ∫ f(ω) cos(ω·x) dω` (Mathlib's `multivariateGaussian 0 (gridCov f t)`; this matrix is positive semidefinite,
`gridCov_posSemidef`). The estimator is the paper's `μ̂^h_N` (`gridEstimator`) over
`𝒦_N = {k ∈ Λ⁺ : K₀ ≤ |k| ≤ cπ/h_N}`, normalized by `D_N^{1/2}`, `D_N = diag` of the grid Gram matrix.

**Theorem** (`thm_grid_a`). Under `GridInputs` (the uniform-in-`h` versions of the lemmas behind Theorem `thm:clt`,
which the paper establishes in Section `app:grid`) and the paper's form of (C3),
`D_N^{1/2}(μ̂^h_N - μ) ⇒ N(0, μ₀² κ_χ G_c⁻¹)`, with `μ₀ = μ_0`, `κ_χ = L^d∫χ⁴/(∫χ²)²` and `G_c` as in the paper
(`gridGc`).

What is proved, not assumed: the data are a Gaussian vector with a valid covariance; `|X^h_k|²` are quadratic forms
and the estimator is an affine image of a vector of quadratic forms; the exact linear model
`v^h_k = ∑_j μ_j B^h_j(k) + v^h_{R̃}(k)`; Isserlis' identity for the variance; the bias bound from (C3) with
`2γ_{J+1} > d` (square summability over the lattice); `∑_k u_t(k)² = tᵀH̃⁻¹t → tᵀG_c⁻¹t`; `max_k |u_t(k)| → 0`;
the fourth-power trace bound; the variance limit from the four Step-2 bounds; the CLT for Gaussian quadratic forms;
Cramér–Wold; Slutsky.
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean
open scoped Real Topology

namespace Microergodic

/-- The design of the gridded experiment. -/
structure GridDesign (d J : ℕ) where
  /-- side of a cube containing `supp χ` (so `Λ = (2π/L) ℤ^d`) -/
  L : ℝ
  /-- lower frequency cutoff `K₀ > 0` -/
  K₀ : ℝ
  /-- `N = cπ/h`, `c ∈ (0,1)` -/
  c : ℝ
  /-- grid spacings `h_N → 0` -/
  h : ℕ → ℝ
  /-- number of observed grid points -/
  n : ℕ → ℕ
  /-- the observed grid points `t_i = h_N m_i` (all points of `h_N ℤ^d` in `supp χ` are observed) -/
  pts : (N : ℕ) → Fin (n N) → Fin d → ℤ
  /-- the taper -/
  χ : Freq d → ℝ
  /-- the basis `b_0, …, b_J` -/
  b : Fin (J + 1) → Freq d → ℝ

namespace GridDesign

variable {d J : ℕ} (D : GridDesign d J)

/-- Grid points `t_i = h_N m_i`. -/
noncomputable def t (N : ℕ) : Fin (D.n N) → Freq d := fun i => gridPt (D.h N) (D.pts N i)

/-- Covariance matrix of the data under the spectral density `f`. -/
noncomputable def S (f : Freq d → ℝ) (N : ℕ) : Matrix (Fin (D.n N)) (Fin (D.n N)) ℝ := gridCov f (D.t N)

/-- Weights of `X^h_k`, `k = (2π/L) m`. -/
noncomputable def w (N : ℕ) : (Fin d → ℤ) → Fin (D.n N) → ℂ :=
  fun m => gridWeights D.χ (D.h N) (D.t N) (freqPt D.L m)

/-- `B^h_0(k)`. -/
noncomputable def B0 (N : ℕ) : (Fin d → ℤ) → ℝ := fun m => gridB (D.b 0) D.χ (D.h N) (D.t N) (freqPt D.L m)

/-- Regressors `a^h_j(k) = B^h_j(k)/B^h_0(k)`. -/
noncomputable def a (N : ℕ) : (Fin d → ℤ) → Fin (J + 1) → ℝ :=
  fun m j => gridB (D.b j) D.χ (D.h N) (D.t N) (freqPt D.L m) / D.B0 N m

/-- Frequencies `𝒦_N = {k ∈ Λ⁺ : K₀ ≤ |k| ≤ cπ/h_N}`. -/
noncomputable def K (N : ℕ) : Finset (Fin d → ℤ) := freqSet d D.L D.K₀ (D.c * π / D.h N)

/-- The gridded estimator `μ̂^h_N` applied to data `y`. -/
noncomputable def est (N : ℕ) (y : Fin (D.n N) → ℝ) : Fin (J + 1) → ℝ :=
  gridEstimator D.b D.χ (D.h N) D.L (D.t N) (D.K N) y

lemma est_eq (N : ℕ) (y : Fin (D.n N) → ℝ) : D.est N y = lsPgram (D.K N) (D.w N) (D.a N) (D.B0 N) y := rfl

end GridDesign

/-- **The inputs of the proof of `thm:grid`(a)**, as established (uniformly in `h`) in Section `app:grid` of the
paper. Each field names the paper statement it represents. Here `f` is the spectral density, `μ` the estimand and
`G` the limit Gram matrix (`G_c`). -/
structure GridInputs {d J : ℕ} (D : GridDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (G : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ) : Prop where
  /-- `μ₀ = c₀(θ) > 0` (Assumption `ass:B`) -/
  mu0_ne : μ 0 ≠ 0
  /-- `G_c` is positive definite (after Theorem `thm:grid`; "Riemann sums", last
  paragraph) -/
  gram_posDef : G.PosDef
  /-- `D_{N,jj} → ∞` (`D_{N,jj} ≍ h^{2γ_j - d}`, or `∼ c log(1/h)` at a boundary coordinate) -/
  diag_tendsto : ∀ j, Tendsto (fun N => gramDiag (D.K N) (D.a N) j) atTop atTop
  /-- `H̃_N → G_c` ("Riemann sums") -/
  normGram_tendsto : Tendsto (fun N => normGram (D.K N) (D.a N)) atTop (𝓝 G)
  /-- (C1): `|a^h_j(k)| ≤ C|k|^{-γ_j} ≤ A` uniformly in `h` ("Regressors and remainder") -/
  regressor_bdd : ∃ A, ∀ N, ∀ k ∈ D.K N, ∀ j, |D.a N k j| ≤ A
  /-- `B^h_0(k) > 0` (`B^h_0 ≥ c|k|^{-2β}`) -/
  B0_ne : ∀ N, ∀ k ∈ D.K N, D.B0 N k ≠ 0
  /-- `v^h_k > 0` (item 2 of "Uniform versions": `v^h_k ≥ c|k|^{-2β}`) -/
  var_pos : ∀ N, ∀ k ∈ D.K N, 0 < coefVar (D.S f N) (D.w N) k
  /-- (C3) in the paper's form: `|ϱ^h_k| = |v^h_{R̃}(k)/B^h_0(k)| ≤ C|k|^{-γ_{J+1}}` with `2γ_{J+1} > d` -/
  remainder : ∃ C γ' : ℝ, (d : ℝ) < 2 * γ' ∧ ∀ N, ∀ k ∈ D.K N,
    |gridB (f - ∑ j, μ j • D.b j) D.χ (D.h N) (D.t N) (freqPt D.L k) / D.B0 N k| ≤ C * ‖freqPt D.L k‖ ^ (-γ')
  /-- (C2): `v^h_k/B^h_0(k) = μ₀(1 + ε_k)` with `|ε_k| ≤ η₁(k) → 0` as `|k| → ∞`, uniformly in `h`
  (`ε_k = O(|k|^{-min(γ_1, γ_{J+1})})`, "Regressors and remainder") -/
  eps_decay : ∃ η₁ : (Fin d → ℤ) → ℝ, Tendsto η₁ cofinite (𝓝 0) ∧
    ∀ N, ∀ k ∈ D.K N, |epsC (D.S f N) (D.w N) (D.B0 N) (μ 0) k| ≤ η₁ k
  /-- Lemma `lem:loc` (uniform version) + Schur test: bounded normalized row sums
  `∑_ℓ (|r_{kℓ}| + |p_{kℓ}|) ≤ ρ` -/
  loc_rowSum : ∃ ρ, ∀ N, ∀ k ∈ D.K N, locRowSum (D.S f N) (D.w N) (D.K N) k ≤ ρ
  /-- Step 2, item 1: the localized average of `|ε|` decays, `∑_ℓ (|r_{kℓ}|² + |p_{kℓ}|²)|ε_ℓ| ≤ η₂(k) → 0`
  ("the weights concentrate on `|ℓ ∓ k| = O(1)`", Lemma `lem:loc`) -/
  loc_eps_decay : ∃ η₂ : (Fin d → ℤ) → ℝ, Tendsto η₂ cofinite (𝓝 0) ∧ ∀ N, ∀ k ∈ D.K N,
    ∑ l ∈ D.K N, (rSq (D.S f N) (D.w N) k l + pSq (D.S f N) (D.w N) k l) *
      |epsC (D.S f N) (D.w N) (D.B0 N) (μ 0) l| ≤ η₂ k
  /-- Step 2, item 2 (symmetrization; `(eq:uw)` and Lemma `lem:loc`) -/
  step2_symm : ∀ t, Tendsto (fun N => ∑ k ∈ D.K N, ∑ l ∈ D.K N, rSq (D.S f N) (D.w N) k l *
      (uW (D.K N) (D.a N) t k - uW (D.K N) (D.a N) t l) ^ 2) atTop (𝓝 0)
  /-- Step 2, item 3 (completing the lattice; Lemma `lem:locstat`, uniform version) -/
  step2_complete : ∀ t, Tendsto (fun N => ∑ k ∈ D.K N, uW (D.K N) (D.a N) t k ^ 2 *
      |∑ l ∈ D.K N, rSq (D.S f N) (D.w N) k l - kappaChi D.χ D.L|) atTop (𝓝 0)
  /-- Step 2, item 4 (conjugate terms; Lemma `lem:loc` and the boundary layer of Lemma `lem:noconc`) -/
  step2_conj : ∀ t, Tendsto (fun N => ∑ k ∈ D.K N, ∑ l ∈ D.K N, |uW (D.K N) (D.a N) t k| *
      |uW (D.K N) (D.a N) t l| * pSq (D.S f N) (D.w N) k l) atTop (𝓝 0)

/-- The remainder bound `C|k|^{-γ'}`, `2γ' > d`, is square summable over the lattice. -/
lemma summable_remainder_bound {d : ℕ} {L : ℝ} (hL : 0 < L) (C γ' : ℝ) (hγ : (d : ℝ) < 2 * γ') :
    Summable fun m : Fin d → ℤ => (C * ‖freqPt L m‖ ^ (-γ')) ^ 2 := by
  have hs := summable_lattice_rpow_all (d := d) (a := 2 * π / L) (by positivity) (r := -(2 * γ'))
    (by linarith)
  refine (hs.mul_left (C ^ 2)).congr fun m => ?_
  rw [mul_pow, ← Real.rpow_natCast (‖freqPt L m‖ ^ (-γ')), ← Real.rpow_mul (norm_nonneg _)]
  congr 2
  push_cast; ring

/-- `GridInputs` give the inputs of the general periodogram-regression theorem. -/
theorem GridInputs.toPgramInputs {d J : ℕ} {D : GridDesign d J} (hL : 0 < D.L) {f : Freq d → ℝ}
    (hf0 : ∀ ω, 0 ≤ f ω) (hfi : Integrable f) (hb : ∀ j, Integrable (D.b j)) {μ : Fin (J + 1) → ℝ}
    {G : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ} (H : GridInputs D f μ G) :
    PgramInputs (D.S f) D.K D.w D.a D.B0 μ (μ 0) (kappaChi D.χ D.L) G where
  posSemidef N := gridCov_posSemidef hf0 hfi (D.t N)
  mu0_ne := H.mu0_ne
  kappa_nonneg := kappaChi_nonneg D.χ hL.le
  gram_posDef := H.gram_posDef
  diag_tendsto := H.diag_tendsto
  normGram_tendsto := H.normGram_tendsto
  regressor_bdd := H.regressor_bdd
  B0_ne := H.B0_ne
  var_pos := H.var_pos
  remainder := by
    obtain ⟨C, γ', hγ, hR⟩ := H.remainder
    refine ⟨fun m => C * ‖freqPt D.L m‖ ^ (-γ'), summable_remainder_bound hL C γ' hγ, fun N k hk => ?_⟩
    have hRi : Integrable (f - ∑ j, μ j • D.b j) :=
      hfi.sub (integrable_finsetSum' _ fun j _ => (hb j).smul (μ j))
    have e := gridRemainder_eq D.b hb μ (f - ∑ j, μ j • D.b j) hRi D.χ (D.h N) (D.t N) (freqPt D.L k)
    rw [add_sub_cancel] at e
    have e' : coefVar (D.S f N) (D.w N) k / D.B0 N k - D.a N k ⬝ᵥ μ =
        gridB (f - ∑ j, μ j • D.b j) D.χ (D.h N) (D.t N) (freqPt D.L k) / D.B0 N k := e
    rw [e']
    exact hR N k hk
  eps_bdd := by
    obtain ⟨η₁, hη₁, hε⟩ := H.eps_decay
    obtain ⟨M, hM0, hM⟩ := exists_abs_le_of_tendsto_cofinite hη₁
    exact ⟨M, hM0, fun N k hk => (hε N k hk).trans ((le_abs_self _).trans (hM k))⟩
  loc_rowSum := H.loc_rowSum
  loc_sqRowSum := by
    obtain ⟨ρ, hρ⟩ := H.loc_rowSum
    exact ⟨4 * ρ, fun N k hk => (sqRowSum_le_rowSum (gridCov_posSemidef hf0 hfi (D.t N)) (D.w N) (D.K N)
      (H.var_pos N) k hk).trans (mul_le_mul_of_nonneg_left (hρ N k hk) (by norm_num))⟩
  step2_factors := by
    obtain ⟨A, hA⟩ := H.regressor_bdd
    obtain ⟨η₁, hη₁, hε⟩ := H.eps_decay
    obtain ⟨η₂, hη₂, hloc⟩ := H.loc_eps_decay
    exact step2_factors_of_decay H.gram_posDef H.diag_tendsto H.normGram_tendsto hA
      (fun N => epsC (D.S f N) (D.w N) (D.B0 N) (μ 0))
      (fun N k l => rSq (D.S f N) (D.w N) k l + pSq (D.S f N) (D.w N) k l)
      (fun N k l => add_nonneg (rSq_nonneg (gridCov_posSemidef hf0 hfi (D.t N)) _ k l)
        (pSq_nonneg (gridCov_posSemidef hf0 hfi (D.t N)) _ k l))
      η₁ η₂ hε hloc hη₁ hη₂
  step2_symm := H.step2_symm
  step2_complete := H.step2_complete
  step2_conj := H.step2_conj

/-- **Theorem `thm:grid`(a)** (observations on a grid, known smoothness). For gridded data
`ξ_N ~ N(0, [K(t_i - t_j)])` (`f ≥ 0` integrable, the `b_j` integrable), under `GridInputs`,
`D_N^{1/2}(μ̂^h_N - μ) ⇒ N(0, μ₀² κ_χ G_c⁻¹)`, `μ₀ = μ_0`, `G_c = gridGc e β γ c`. -/
theorem thm_grid_a {d J : ℕ} (D : GridDesign d J) (hL : 0 < D.L)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    (f : Freq d → ℝ) (hf0 : ∀ ω, 0 ≤ f ω) (hfi : Integrable f) (hb : ∀ j, Integrable (D.b j))
    (μ : Fin (J + 1) → ℝ) (e : Fin (J + 1) → Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ)
    (H : GridInputs D f μ (gridGc e β γ D.c))
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N))
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 1))}
    (hY : HasLaw Y (multivariateGaussian 0
      ((μ 0 ^ 2 * kappaChi D.χ D.L) • (gridGc e β γ D.c)⁻¹)) P') :
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.a N))
        (WithLp.toLp 2 (D.est N (ξ N ω).ofLp) - WithLp.toLp 2 μ))
      atTop Y P P' :=
  periodogram_regression_clt (H.toPgramInputs hL hf0 hfi hb) ξ hξ hY

end Microergodic
