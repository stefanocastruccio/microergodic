import Mathlib
import GaussianLean.PeriodogramRegression.Algebra
import GaussianLean.PeriodogramRegression.AffineQuadFormCLT
import GaussianLean.PeriodogramRegression.Variance
import GaussianLean.PeriodogramRegression.Bias

/-!
# Asymptotic normality of the periodogram regression estimator for a finite Gaussian vector
(paper: proof of `thm:clt`, Steps 1–3; Section `app:grid`, "Conclusion")

General form of the argument of the paper, for data that form a finite centered Gaussian vector `ξ_N ~ N(0, S_N)`
(as on a grid) and complex linear coefficients `X_k = ∑_t w_k(t) ξ_t`, `k ∈ 𝒦_N ⊆ ι`.
The estimator is `μ̂_N = H_N⁻¹ ∑_{k ∈ 𝒦_N} a(k) |X_k|²/B₀(k)` (`lsPgram`), normalized by `D_N = diag(H_N)`.

`periodogram_regression_clt`: `D_N^{1/2}(μ̂_N - μ) ⇒ N(0, μ₀² κ G⁻¹)` from the following inputs, which are
exactly the inputs the paper lists in the conclusion of Section `app:grid` ("The proof of Theorem `thm:clt` uses the
following inputs, and nothing else"):

* (Gram, Lemma `lem:G`) `D_{N,jj} → ∞` and `H̃_N → G` with `G` positive definite;
* (C1, boundedness) `|a_j(k)| ≤ A`;
* (C2) `v_k/B₀(k) = μ₀(1 + ε_k)` with `|ε_k| ≤ E` (`ε_k` is defined from `v_k = E|X_k|²`);
* (C3) `|v_k/B₀(k) - a(k)ᵀμ| ≤ η(k)` with `∑_{k ∈ ι} η(k)² < ∞`
  (`η(k) = C|k|^{-γ_{J+1}}`, `2γ_{J+1} > d`);
* (Lemma `lem:loc`, Schur test) `∑_ℓ (|Σ_{kℓ}| + |Π_{kℓ}|)/√(v_k v_ℓ) ≤ ρ` and `∑_ℓ (|r_{kℓ}|² + |p_{kℓ}|²) ≤ C_W`;
* (Step 2, the four items, for each `t`) the bounds of `variance_limit`, with `u = u_t` the paper's weights,
  `R_{kℓ} = |r_{kℓ}|²`, `P_{kℓ} = |p_{kℓ}|²` — consequences of Lemmas `lem:loc`, `lem:locstat`, `lem:noconc`,
  (C1)–(C2) and `(eq:uw)` in the paper.

Everything else (Isserlis' identity, the bias bound, `∑_k u_t(k)² = tᵀH̃⁻¹t`, `max_k |u_t(k)| → 0`, the fourth-power
trace bound, the quadratic-form CLT, Cramér–Wold and Slutsky) is proved here or in the imported files.
-/

open MeasureTheory ProbabilityTheory Filter Matrix Finset
open scoped Topology RealInnerProductSpace

namespace GaussianLean

variable {ι : Type*} {n p : ℕ}

/-- `v_k = E|X_k|² = Re Σ_{kk}`. -/
def coefVar (S : Matrix (Fin n) (Fin n) ℝ) (w : ι → Fin n → ℂ) (k : ι) : ℝ :=
  (coefCov S (w k) (w k)).re

/-- `|r_{kℓ}|² = |Σ_{kℓ}|²/(v_k v_ℓ)`. -/
noncomputable def rSq (S : Matrix (Fin n) (Fin n) ℝ) (w : ι → Fin n → ℂ) (k l : ι) : ℝ :=
  ‖coefCov S (w k) (w l)‖ ^ 2 / (coefVar S w k * coefVar S w l)

/-- `|p_{kℓ}|² = |Π_{kℓ}|²/(v_k v_ℓ)`. -/
noncomputable def pSq (S : Matrix (Fin n) (Fin n) ℝ) (w : ι → Fin n → ℂ) (k l : ι) : ℝ :=
  ‖coefPCov S (w k) (w l)‖ ^ 2 / (coefVar S w k * coefVar S w l)

/-- The normalized row sum `∑_ℓ (|Σ_{kℓ}| + |Π_{kℓ}|)/√(v_k v_ℓ)` (Schur test, Lemma `lem:loc`). -/
noncomputable def locRowSum (S : Matrix (Fin n) (Fin n) ℝ) (w : ι → Fin n → ℂ) (K : Finset ι) (k : ι) : ℝ :=
  ∑ l ∈ K, (‖coefCov S (w k) (w l)‖ + ‖coefPCov S (w k) (w l)‖) /
    Real.sqrt (coefVar S w k * coefVar S w l)

/-- The factor `ε_k` of (C2): `v_k/B₀(k) = μ₀(1 + ε_k)`. -/
noncomputable def epsC (S : Matrix (Fin n) (Fin n) ℝ) (w : ι → Fin n → ℂ) (B0 : ι → ℝ) (μ0 : ℝ) (k : ι) : ℝ :=
  coefVar S w k / (μ0 * B0 k) - 1

lemma rSq_symm {S : Matrix (Fin n) (Fin n) ℝ} (hS : Sᵀ = S) (w : ι → Fin n → ℂ) (k l : ι) :
    rSq S w k l = rSq S w l k := by
  have : ‖coefCov S (w l) (w k)‖ = ‖coefCov S (w k) (w l)‖ := by
    rw [← Complex.norm_conj (coefCov S (w k) (w l))]
    congr 1
    simp only [coefCov, map_sum, map_mul, Complex.conj_conj, Complex.conj_ofReal]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun t _ => sum_congr rfl fun u _ => ?_
    have : S u t = S t u := by rw [← transpose_apply S u t, hS]
    rw [this]; ring
  rw [rSq, rSq, this, mul_comm (coefVar S w k)]

lemma pSq_symm {S : Matrix (Fin n) (Fin n) ℝ} (hS : Sᵀ = S) (w : ι → Fin n → ℂ) (k l : ι) :
    pSq S w k l = pSq S w l k := by
  have : coefPCov S (w l) (w k) = coefPCov S (w k) (w l) := by
    simp only [coefPCov]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun t _ => sum_congr rfl fun u _ => ?_
    have : S u t = S t u := by rw [← transpose_apply S u t, hS]
    rw [this]; ring
  rw [pSq, pSq, this, mul_comm (coefVar S w k)]

/-- Continuity of the matrix inverse at an invertible matrix. -/
lemma tendsto_matrix_inv {A : ℕ → Matrix (Fin p) (Fin p) ℝ} {G : Matrix (Fin p) (Fin p) ℝ}
    (hA : Tendsto A atTop (𝓝 G)) (hG : IsUnit G.det) :
    Tendsto (fun N => (A N)⁻¹) atTop (𝓝 G⁻¹) := by
  simp_rw [Matrix.inv_def, Ring.inverse_eq_inv']
  have hdet : Tendsto (fun N => (A N).det) atTop (𝓝 G.det) :=
    ((continuous_id.matrix_det).tendsto G).comp hA
  have hadj : Tendsto (fun N => (A N).adjugate) atTop (𝓝 G.adjugate) :=
    ((continuous_id.matrix_adjugate).tendsto G).comp hA
  exact (hdet.inv₀ hG.ne_zero).smul hadj

lemma normGram_transpose (K : Finset ι) (a : ι → Fin p → ℝ) : (normGram K a)ᵀ = normGram K a := by
  simp [normGram, invSqrtD, transpose_mul, gramOn_transpose, Matrix.mul_assoc]

lemma continuous_lsPgram (K : Finset ι) (w : ι → Fin n → ℂ) (a : ι → Fin p → ℝ) (B0 : ι → ℝ) :
    Continuous (lsPgram K w a B0) := by
  unfold lsPgram coefVal
  refine Continuous.matrix_mulVec continuous_const ?_
  refine continuous_finsetSum _ fun k _ => ?_
  refine Continuous.smul (f := fun x : Fin n → ℝ => Complex.normSq (∑ t, w k t * ↑(x t)) / B0 k)
    (g := fun _ => a k) ?_ continuous_const
  refine Continuous.div_const (Complex.continuous_normSq.comp ?_) _
  exact continuous_finsetSum _ fun t _ =>
    continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply t))

lemma coefVar_nonneg {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (w : ι → Fin n → ℂ) (k : ι) :
    0 ≤ coefVar S w k := by
  have h : ∀ x : Fin n → ℝ, 0 ≤ bil S x x := fun x => by
    rw [bil_eq_vecMul, ← dotProduct_mulVec]
    simpa using hS.dotProduct_mulVec_nonneg x
  rw [coefVar, coefCov_re]
  exact add_nonneg (h _) (h _)

lemma rSq_nonneg {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (w : ι → Fin n → ℂ) (k l : ι) :
    0 ≤ rSq S w k l :=
  div_nonneg (sq_nonneg _) (mul_nonneg (coefVar_nonneg hS w k) (coefVar_nonneg hS w l))

lemma pSq_nonneg {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (w : ι → Fin n → ℂ) (k l : ι) :
    0 ≤ pSq S w k l :=
  div_nonneg (sq_nonneg _) (mul_nonneg (coefVar_nonneg hS w k) (coefVar_nonneg hS w l))

/-- The inputs of the proof of `thm:clt` (Section `app:grid`, "Conclusion"), for a sequence of finite Gaussian
data vectors with covariances `S N`, frequency sets `K N`, coefficient weights `w N`, regressors `a N` and
normalizations `B0 N`. Each field is named after the paper's statement it represents. -/
structure PgramInputs {d : ℕ → ℕ} (S : (N : ℕ) → Matrix (Fin (d N)) (Fin (d N)) ℝ)
    (K : ℕ → Finset ι) (w : (N : ℕ) → ι → Fin (d N) → ℂ) (a : ℕ → ι → Fin p → ℝ) (B0 : ℕ → ι → ℝ)
    (μ : Fin p → ℝ) (μ0 κ : ℝ) (G : Matrix (Fin p) (Fin p) ℝ) : Prop where
  /-- the data covariance is a covariance matrix -/
  posSemidef : ∀ N, (S N).PosSemidef
  /-- `μ₀ = c₀ > 0` -/
  mu0_ne : μ0 ≠ 0
  /-- `κ_χ ≥ 1 > 0` -/
  kappa_nonneg : 0 ≤ κ
  /-- Lemma `lem:G`: `G` positive definite -/
  gram_posDef : G.PosDef
  /-- Lemma `lem:G`: `D_{N,jj} → ∞` -/
  diag_tendsto : ∀ j, Tendsto (fun N => gramDiag (K N) (a N) j) atTop atTop
  /-- Lemma `lem:G`: `H̃_N → G` -/
  normGram_tendsto : Tendsto (fun N => normGram (K N) (a N)) atTop (𝓝 G)
  /-- (C1): `|a_j(k)| ≤ A` uniformly -/
  regressor_bdd : ∃ A, ∀ N, ∀ k ∈ K N, ∀ j, |a N k j| ≤ A
  /-- `B₀(k) > 0` -/
  B0_ne : ∀ N, ∀ k ∈ K N, B0 N k ≠ 0
  /-- `v_k = E|X_k|² > 0` -/
  var_pos : ∀ N, ∀ k ∈ K N, 0 < coefVar (S N) (w N) k
  /-- (C3): `|ϱ_k| ≤ η(k)` with `η` square summable -/
  remainder : ∃ η : ι → ℝ, (Summable fun k => η k ^ 2) ∧
    ∀ N, ∀ k ∈ K N, |coefVar (S N) (w N) k / B0 N k - a N k ⬝ᵥ μ| ≤ η k
  /-- (C2): `|ε_k| ≤ E` -/
  eps_bdd : ∃ E, 0 ≤ E ∧ ∀ N, ∀ k ∈ K N, |epsC (S N) (w N) (B0 N) μ0 k| ≤ E
  /-- Lemma `lem:loc` + Schur test: bounded normalized row sums -/
  loc_rowSum : ∃ ρ, ∀ N, ∀ k ∈ K N, locRowSum (S N) (w N) (K N) k ≤ ρ
  /-- Lemma `lem:loc`: `sup_k ∑_ℓ (|r_{kℓ}|² + |p_{kℓ}|²) ≤ C` -/
  loc_sqRowSum : ∃ CW, ∀ N, ∀ k ∈ K N, ∑ l ∈ K N, (rSq (S N) (w N) k l + pSq (S N) (w N) k l) ≤ CW
  /-- Step 2, item 1 (factors `1 + ε`) -/
  step2_factors : ∀ t, Tendsto (fun N => ∑ k ∈ K N, uW (K N) (a N) t k ^ 2 *
      (|epsC (S N) (w N) (B0 N) μ0 k| + ∑ l ∈ K N, (rSq (S N) (w N) k l + pSq (S N) (w N) k l) *
        |epsC (S N) (w N) (B0 N) μ0 l|)) atTop (𝓝 0)
  /-- Step 2, item 2 (symmetrization) -/
  step2_symm : ∀ t, Tendsto (fun N => ∑ k ∈ K N, ∑ l ∈ K N, rSq (S N) (w N) k l *
      (uW (K N) (a N) t k - uW (K N) (a N) t l) ^ 2) atTop (𝓝 0)
  /-- Step 2, item 3 (completing the lattice, Lemma `lem:locstat`) -/
  step2_complete : ∀ t, Tendsto (fun N => ∑ k ∈ K N, uW (K N) (a N) t k ^ 2 *
      |∑ l ∈ K N, rSq (S N) (w N) k l - κ|) atTop (𝓝 0)
  /-- Step 2, item 4 (conjugate terms) -/
  step2_conj : ∀ t, Tendsto (fun N => ∑ k ∈ K N, ∑ l ∈ K N, |uW (K N) (a N) t k| *
      |uW (K N) (a N) t l| * pSq (S N) (w N) k l) atTop (𝓝 0)

section Steps

variable {d : ℕ → ℕ} {S : (N : ℕ) → Matrix (Fin (d N)) (Fin (d N)) ℝ}
  {K : ℕ → Finset ι} {w : (N : ℕ) → ι → Fin (d N) → ℂ} {a : ℕ → ι → Fin p → ℝ} {B0 : ℕ → ι → ℝ}
  {μ : Fin p → ℝ} {μ0 κ : ℝ} {G : Matrix (Fin p) (Fin p) ℝ}

lemma PgramInputs.symm (H : PgramInputs S K w a B0 μ μ0 κ G) (N : ℕ) : (S N)ᵀ = S N := by
  simpa [conjTranspose_eq_transpose_of_trivial] using (H.posSemidef N).isHermitian.eq

lemma PgramInputs.isUnit_G (H : PgramInputs S K w a B0 μ μ0 κ G) : IsUnit G.det :=
  isUnit_iff_ne_zero.mpr H.gram_posDef.det_pos.ne'

lemma PgramInputs.eventually_diag_pos (H : PgramInputs S K w a B0 μ μ0 κ G) :
    ∀ᶠ N in atTop, ∀ j, 0 < gramDiag (K N) (a N) j :=
  eventually_all.mpr fun j => (H.diag_tendsto j).eventually_gt_atTop 0

lemma PgramInputs.eventually_isUnit (H : PgramInputs S K w a B0 μ μ0 κ G) :
    ∀ᶠ N in atTop, IsUnit (gramOn (K N) (a N)).det := by
  have hdet : Tendsto (fun N => (normGram (K N) (a N)).det) atTop (𝓝 G.det) :=
    ((continuous_id.matrix_det).tendsto G).comp H.normGram_tendsto
  filter_upwards [hdet.eventually_ne H.isUnit_G.ne_zero] with N hN
  exact isUnit_gramOn_of_normGram _ _ (isUnit_iff_ne_zero.mpr hN)

lemma PgramInputs.tendsto_inv (H : PgramInputs S K w a B0 μ μ0 κ G) :
    Tendsto (fun N => (normGram (K N) (a N))⁻¹) atTop (𝓝 G⁻¹) :=
  tendsto_matrix_inv H.normGram_tendsto H.isUnit_G

/-- End of Step 2: `∑_k u_t(k)² = tᵀ H̃⁻¹ t → tᵀ G⁻¹ t`. -/
lemma PgramInputs.tendsto_sum_uW_sq (H : PgramInputs S K w a B0 μ μ0 κ G) (t : Fin p → ℝ) :
    Tendsto (fun N => ∑ k ∈ K N, uW (K N) (a N) t k ^ 2) atTop (𝓝 (t ⬝ᵥ (G⁻¹ *ᵥ t))) := by
  have hlim : Tendsto (fun N => t ⬝ᵥ ((normGram (K N) (a N))⁻¹ *ᵥ t)) atTop (𝓝 (t ⬝ᵥ (G⁻¹ *ᵥ t))) :=
    ((show Continuous fun B : Matrix (Fin p) (Fin p) ℝ => t ⬝ᵥ (B *ᵥ t) by fun_prop).tendsto _).comp
      H.tendsto_inv
  refine hlim.congr' ?_
  filter_upwards [H.eventually_diag_pos, H.eventually_isUnit] with N hDN hHN
  rw [sum_uW_sq _ _ _ hHN]
  have := normalized_inv (gramOn (K N) (a N)) hHN (gramDiag (K N) (a N)) hDN
  rw [sqrtD, this]
  rfl

/-- **Step 1 (bias)**: `tᵀ D_N^{1/2}(E μ̂_N - μ) → 0`. -/
lemma PgramInputs.step1 (H : PgramInputs S K w a B0 μ μ0 κ G) (t : Fin p → ℝ) :
    Tendsto (fun N => (pgramM (K N) (w N) (a N) (B0 N) t * S N).trace - t ⬝ᵥ (sqrtD (K N) (a N) *ᵥ μ))
      atTop (𝓝 0) := by
  obtain ⟨η, hη, hC3⟩ := H.remainder
  obtain ⟨A, hA⟩ := H.regressor_bdd
  set ϱ : ℕ → ι → ℝ := fun N k => coefVar (S N) (w N) k / B0 N k - a N k ⬝ᵥ μ
  have hb : ∀ j, Tendsto (fun N => (∑ k ∈ K N, a N k j * ϱ N k) /
      Real.sqrt (∑ k ∈ K N, a N k j ^ 2)) atTop (𝓝 0) := fun j =>
    bias_ratio_tendsto_zero K (fun N k => a N k j) ϱ η hC3 hη (fun N k hk => hA N k hk j)
      (H.diag_tendsto j)
  have hbv : Tendsto (fun N => invSqrtD (K N) (a N) *ᵥ ∑ k ∈ K N, ϱ N k • a N k) atTop (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun j => ?_
    refine (hb j).congr fun N => ?_
    simp only [invSqrtD, mulVec_diagonal, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, gramDiag]
    rw [div_eq_inv_mul]
    congr 1
    exact sum_congr rfl fun k _ => mul_comm _ _
  have hcont : Continuous fun q : Matrix (Fin p) (Fin p) ℝ × (Fin p → ℝ) => t ⬝ᵥ (q.1 *ᵥ q.2) :=
    continuous_const.dotProduct (continuous_fst.matrix_mulVec continuous_snd)
  have hlim := (hcont.tendsto (G⁻¹, 0)).comp (H.tendsto_inv.prodMk_nhds hbv)
  simp only [Function.comp_def, mulVec_zero, dotProduct_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [H.eventually_diag_pos, H.eventually_isUnit] with N hDN hHN
  have e := bias_identity (K N) (w N) (a N) (B0 N) μ t (S N) hHN
  rw [sqrtD_mul_inv _ _ hDN hHN, ← mulVec_mulVec] at e
  exact e.symm

/-- **Step 2 (variance)**: `Var(tᵀ D_N^{1/2} μ̂_N) = 2 tr(M_t S M_t S) → μ₀² κ tᵀ G⁻¹ t`. -/
lemma PgramInputs.step2 (H : PgramInputs S K w a B0 μ μ0 κ G) (t : Fin p → ℝ) :
    Tendsto (fun N => 2 * (pgramM (K N) (w N) (a N) (B0 N) t * S N * pgramM (K N) (w N) (a N) (B0 N) t *
      S N).trace) atTop (𝓝 (t ⬝ᵥ (((μ0 ^ 2 * κ) • G⁻¹) *ᵥ t))) := by
  obtain ⟨E, hE0, hC2⟩ := H.eps_bdd
  obtain ⟨CW, hW⟩ := H.loc_sqRowSum
  have hvl := variance_limit K (fun N => uW (K N) (a N) t) (fun N => epsC (S N) (w N) (B0 N) μ0)
    (fun N => rSq (S N) (w N)) (fun N => pSq (S N) (w N))
    (fun N k l => rSq_nonneg (H.posSemidef N) _ k l) (fun N k l => pSq_nonneg (H.posSemidef N) _ k l)
    (fun N k l => rSq_symm (H.symm N) _ k l) (fun N k l => pSq_symm (H.symm N) _ k l)
    hE0 hW hC2 (H.tendsto_sum_uW_sq t) (H.step2_factors t) (H.step2_symm t) (H.step2_complete t)
    (H.step2_conj t)
  have hid : ∀ N, 2 * (pgramM (K N) (w N) (a N) (B0 N) t * S N * pgramM (K N) (w N) (a N) (B0 N) t *
      S N).trace = μ0 ^ 2 * ∑ k ∈ K N, ∑ l ∈ K N, uW (K N) (a N) t k * uW (K N) (a N) t l *
        (1 + epsC (S N) (w N) (B0 N) μ0 k) * (1 + epsC (S N) (w N) (B0 N) μ0 l) *
        (rSq (S N) (w N) k l + pSq (S N) (w N) k l) := by
    intro N
    rw [two_trace_pgramM _ _ _ _ t (H.symm N), Finset.mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun l hl => ?_
    have hvk := (H.var_pos N k hk).ne'
    have hvl := (H.var_pos N l hl).ne'
    have hbk := H.B0_ne N k hk
    have hbl := H.B0_ne N l hl
    have hμ := H.mu0_ne
    simp only [rSq, pSq, epsC, add_sub_cancel]
    unfold coefVar at hvk hvl ⊢
    field_simp
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  have := hvl.const_mul (μ0 ^ 2)
  rw [show μ0 ^ 2 * (κ * t ⬝ᵥ (G⁻¹ *ᵥ t)) = μ0 ^ 2 * κ * t ⬝ᵥ (G⁻¹ *ᵥ t) by ring] at this
  exact this.congr fun N => (hid N).symm

/-- **Step 3 (no dominant eigenvalue)**: `tr((M_t S)⁴) → 0`. -/
lemma PgramInputs.step3 (H : PgramInputs S K w a B0 μ μ0 κ G) (t : Fin p → ℝ) :
    Tendsto (fun N => ((pgramM (K N) (w N) (a N) (B0 N) t * S N) ^ 4).trace) atTop (𝓝 0) := by
  classical
  obtain ⟨A, hA⟩ := H.regressor_bdd
  obtain ⟨E, hE0, hC2⟩ := H.eps_bdd
  obtain ⟨ρ, hloc⟩ := H.loc_rowSum
  set y : ℕ → Fin p → ℝ := fun N => (normGram (K N) (a N))⁻¹ *ᵥ t
  set β : ℕ → ℝ := fun N => ∑ j, |y N j| * ((Real.sqrt (gramDiag (K N) (a N) j))⁻¹ * A)
  have hy : Tendsto y atTop (𝓝 (G⁻¹ *ᵥ t)) :=
    ((continuous_id.matrix_mulVec continuous_const).tendsto _).comp H.tendsto_inv
  have hβ : Tendsto β atTop (𝓝 0) := by
    have : Tendsto β atTop (𝓝 (∑ j : Fin p, |(G⁻¹ *ᵥ t) j| * (0 * A))) := by
      refine tendsto_finsetSum _ fun j _ => ?_
      refine Tendsto.mul ((continuous_abs.tendsto _).comp ((continuous_apply j).tendsto _ |>.comp hy))
        (Tendsto.mul_const A ?_)
      exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (H.diag_tendsto j))
    simpa using this
  set c : ℝ := |μ0| * (1 + E)
  have hrhs : Tendsto (fun N => 2 * (c * β N) ^ 2 * ρ ^ 4 * (c ^ 2 * ∑ k ∈ K N, uW (K N) (a N) t k ^ 2))
      atTop (𝓝 (2 * (c * 0) ^ 2 * ρ ^ 4 * (c ^ 2 * t ⬝ᵥ (G⁻¹ *ᵥ t)))) :=
    (((hβ.const_mul c).pow 2).const_mul 2 |>.mul_const _).mul ((H.tendsto_sum_uW_sq t).const_mul _)
  simp only [mul_zero, zero_pow two_ne_zero, zero_mul] at hrhs
  refine squeeze_zero_norm' ?_ hrhs
  filter_upwards [H.eventually_diag_pos, H.eventually_isUnit] with N hDN hHN
  have hsymm : ((normGram (K N) (a N))⁻¹)ᵀ = (normGram (K N) (a N))⁻¹ := by
    rw [transpose_nonsing_inv, normGram_transpose]
  have hu : ∀ k ∈ K N, |uW (K N) (a N) t k| ≤ β N := by
    intro k hk
    rw [uW_eq_normGram _ _ hDN hHN, dotProduct_mulVec, ← hsymm, vecMul_transpose]
    simp only [invSqrtD, mulVec_diagonal, dotProduct, β, y]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_mul]
    gcongr
    · rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    · exact hA N k hk j
  have hvB : ∀ k ∈ K N, coefVar (S N) (w N) k / B0 N k = μ0 * (1 + epsC (S N) (w N) (B0 N) μ0 k) := by
    intro k hk
    have := H.B0_ne N k hk
    have := H.mu0_ne
    simp only [epsC, add_sub_cancel]
    field_simp
  have hvBle : ∀ k ∈ K N, |coefVar (S N) (w N) k / B0 N k| ≤ c := by
    intro k hk
    rw [hvB k hk, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc |1 + epsC (S N) (w N) (B0 N) μ0 k| ≤ |1| + |epsC (S N) (w N) (B0 N) μ0 k| := abs_add_le _ _
      _ ≤ 1 + E := by rw [abs_one]; linarith [hC2 N k hk]
  have h := abs_trace_quadSum_pow_four_le (H.symm N) (fun k : K N => w N k)
    (fun k : K N => uW (K N) (a N) t k / B0 N k) (fun k => H.var_pos N k k.2) (ρ := ρ) (δ := c * β N)
    (fun k => by
      have := hloc N k k.2
      simp only [locRowSum, coefVar] at this
      rw [← Finset.sum_coe_sort (K N)] at this
      exact this)
    (fun k => by
      have e : uW (K N) (a N) t k / B0 N k * (coefCov (S N) (w N k) (w N k)).re =
          uW (K N) (a N) t k * (coefVar (S N) (w N) k / B0 N k) := by unfold coefVar; ring
      rw [e, abs_mul, mul_comm c]
      exact mul_le_mul (hu k k.2) (hvBle k k.2) (abs_nonneg _) ((abs_nonneg _).trans (hu k k.2)))
  rw [Real.norm_eq_abs]
  refine h.trans ?_
  have hsum : ∑ k : K N, (uW (K N) (a N) t k / B0 N k * (coefCov (S N) (w N k) (w N k)).re) ^ 2 ≤
      c ^ 2 * ∑ k ∈ K N, uW (K N) (a N) t k ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_coe_sort (K N)]
    refine sum_le_sum fun k _ => ?_
    have e : uW (K N) (a N) t k / B0 N k * (coefCov (S N) (w N k) (w N k)).re =
        uW (K N) (a N) t k * (coefVar (S N) (w N) k / B0 N k) := by unfold coefVar; ring
    have hx : (coefVar (S N) (w N) k / B0 N k) ^ 2 ≤ c ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hvBle k k.2) 2
    rw [e, mul_pow, mul_comm (c ^ 2)]
    exact mul_le_mul_of_nonneg_left hx (sq_nonneg _)
  have h2 : 0 ≤ 2 * (c * β N) ^ 2 * ρ ^ 4 := by positivity
  calc 2 * (c * β N) ^ 2 * ρ ^ 4 *
        ∑ k : K N, (uW (K N) (a N) t k / B0 N k * (coefCov (S N) (w N k) (w N k)).re) ^ 2
      ≤ 2 * (c * β N) ^ 2 * ρ ^ 4 * (c ^ 2 * ∑ k ∈ K N, uW (K N) (a N) t k ^ 2) :=
        mul_le_mul_of_nonneg_left hsum h2
    _ = _ := rfl

end Steps

/-- **Asymptotic normality of the periodogram regression estimator** (proof of `thm:clt`, Steps 1–3, for a
finite Gaussian data vector): under `PgramInputs`, `D_N^{1/2}(μ̂_N - μ) ⇒ N(0, μ₀² κ G⁻¹)`. -/
theorem periodogram_regression_clt
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {d : ℕ → ℕ} {S : (N : ℕ) → Matrix (Fin (d N)) (Fin (d N)) ℝ}
    {K : ℕ → Finset ι} {w : (N : ℕ) → ι → Fin (d N) → ℂ} {a : ℕ → ι → Fin p → ℝ} {B0 : ℕ → ι → ℝ}
    {μ : Fin p → ℝ} {μ0 κ : ℝ} {G : Matrix (Fin p) (Fin p) ℝ}
    (H : PgramInputs S K w a B0 μ μ0 κ G)
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (d N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (S N)) (P N))
    {Y : Ω' → EuclideanSpace ℝ (Fin p)} (hY : HasLaw Y (multivariateGaussian 0 ((μ0 ^ 2 * κ) • G⁻¹)) P') :
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (K N) (a N))
        (WithLp.toLp 2 (lsPgram (K N) (w N) (a N) (B0 N) (ξ N ω).ofLp) - WithLp.toLp 2 μ))
      atTop Y P P' := by
  refine tendstoInDistribution_affine_quadForm d S H.posSemidef ξ hξ _ ?_
    (fun N t => pgramM (K N) (w N) (a N) (B0 N) t) (fun N t => pgramM_transpose _ _ _ _ t)
    (fun N t => t ⬝ᵥ (sqrtD (K N) (a N) *ᵥ μ)) ?_ H.step1 ((μ0 ^ 2 * κ) • G⁻¹) ?_ H.step2 H.step3 hY
  · intro N
    have hc : Continuous fun x : EuclideanSpace ℝ (Fin (d N)) => Matrix.toEuclideanCLM (𝕜 := ℝ)
        (sqrtD (K N) (a N)) (WithLp.toLp 2 (lsPgram (K N) (w N) (a N) (B0 N) x.ofLp) - WithLp.toLp 2 μ) := by
      refine (Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (K N) (a N))).continuous.comp ?_
      refine Continuous.sub ?_ continuous_const
      exact (PiLp.continuous_toLp 2 _).comp
        ((continuous_lsPgram _ _ _ _).comp (PiLp.continuous_ofLp 2 _))
    exact hc.measurable.comp_aemeasurable (hξ N).aemeasurable
  · intro N ω t
    rw [quadForm, ← inner_lsPgram (K N) (w N) (a N) (B0 N) μ t]
    simp [PiLp.inner_apply, dotProduct, mulVec_sub]
  · exact H.gram_posDef.inv.posSemidef.smul (by have := H.kappa_nonneg; positivity)

end GaussianLean
