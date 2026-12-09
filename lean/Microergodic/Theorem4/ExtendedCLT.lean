import Mathlib
import Microergodic.Theorem3.AsymptoticNormality
import Microergodic.Theorem4.OneStepAlgebra

/-!
# Unknown smoothness, step (e): the CLT with the extra regressor `λ_N`
(paper: Theorem `thm:unknownbeta`; proof of Proposition `prop:onestep`, step (e)
"Limit", items "Weights", "Gram matrix", "No concentration", "Bias")

Step (e) of the proof of `prop:onestep` reduces Theorem `thm:unknownbeta` to "the linear case of Theorem `thm:clt`
with the extra regressor `λ_N`": the least-squares estimator with regressors `(a_0, …, a_J, λ_N)` at the true
`β`, whose mean has coefficient `0` on `λ_N` (`E Z_k = a(k)ᵀμ + ϱ_k`). Here this oracle estimator is
`ContDesign.estE`, and

`thm_clt_ext`: `D^{e 1/2}_N(μ̂^e_N - (μ, 0)) ⇒ N(0, μ₀²κ_χ G_e⁻¹)`

is proved from the model hypotheses of `thm_clt_full2` (`ContModelPaper`, `AssC2`) and the hypotheses
`ExtRegressorFacts` on `λ_N` below, through the Step-2 machinery (`LatticeStep2`, whose envelopes may depend on
`N`) and Steps 1 and 3 (`periodogram_regression_clt`). The logarithmic growth of `λ_N` near `|k| = K₀` is
removed by rescaling `λ_N` by `s_N = 1 + |log(K₀/R_N)|` (`TJAlg.sqrtD_lsPgram_scaleReg`), which leaves the
normalized error and the normalized Gram matrix unchanged.

**Hypotheses `ExtRegressorFacts`** (each a sentence of step (e); `ℓ_N(k) = 1 + |log(|k|/R_N)|`, so that the
paper's envelope is `λ̄_N = μ₀{2 + ‖ℓ_0‖_∞}ℓ_N`):
* `env`: `|λ_N| ≤ λ̄_N` ("Weights");
* `grad`: `|∇λ_N(k)| ≤ C|k|^{-1}`, integrated along `[k, ℓ]` ("Weights");
* `diag_lower`: `D^e_{N,ββ} ≥ c R_N^d` ("Gram matrix": `∑_k λ_N(k)² = μ₀²½(L/2π)^dN^d{‖φ_β‖² + o(1)}`);
* `mass`, `finite`, `layer`: `∑_k λ̄_N² = O(N^d)`, fixed sets and boundary layers carry `o(N^d)` ("No concentration");
* `normGram_tendsto`, `posDef`: `H̃^e_N → G_e` and `G_e ≻ 0` ("Gram matrix", "`G_e` is positive definite").
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean Finset
open scoped Real Topology

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d J : ℕ}

/-! ### The extended design -/

namespace ContDesign

variable (D : ContDesign d J)

/-- The extended regressors `(a_0(k), …, a_J(k), λ_N(k))`. -/
noncomputable def aE (lam : ℕ → (Fin d → ℤ) → ℝ) (N : ℕ) (k : Fin d → ℤ) : Fin (J + 2) → ℝ :=
  Fin.snoc (α := fun _ => ℝ) (D.a k) (lam N k)

/-- **The oracle estimator of step (e)**: least squares on `(a_0, …, a_J, λ_N)` at the true `β`,
`μ̂^e_N = H^{e,-1}_N ∑_{k ∈ 𝒦_N} (a(k), λ_N(k)) |X_k|²/B_0(k)`. -/
noncomputable def estE (μs : Measure (Freq d)) [IsFiniteMeasure μs] (lam : ℕ → (Fin d → ℤ) → ℝ) (N : ℕ)
    (ω : Freq d → ℝ) : Fin (J + 2) → ℝ :=
  (gramOn (D.K N) (D.aE lam N))⁻¹ *ᵥ ∑ k ∈ D.K N, (‖D.X μs k ω‖ ^ 2 / D.B0 k) • D.aE lam N k

lemma estE_eq (μs : Measure (Freq d)) [IsFiniteMeasure μs] (lam : ℕ → (Fin d → ℤ) → ℝ) (N : ℕ)
    (ω : Freq d → ℝ) : D.estE μs lam N ω = lsPgram (D.K N) (D.w N) (D.aE lam N) D.B0 (D.ξ μs N ω) := by
  unfold estE lsPgram
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [w, ξ, coefVal_dataW _ _ hk, Complex.normSq_eq_norm_sq]

/-- `ℓ_N(k) = 1 + |log(|k|/R_N)|`. -/
noncomputable def logEnv (N : ℕ) (k : Fin d → ℤ) : ℝ := 1 + |Real.log (‖freqPt D.L k‖ / D.R N)|

/-- `s_N = 1 + |log(K₀/R_N)|`, the maximum of `ℓ_N` on `𝒦_N`. -/
noncomputable def logScale (N : ℕ) : ℝ := 1 + |Real.log (D.K₀ / D.R N)|

lemma one_le_logEnv (N : ℕ) (k : Fin d → ℤ) : 1 ≤ D.logEnv N k := le_add_of_nonneg_right (abs_nonneg _)

lemma one_le_logScale (N : ℕ) : 1 ≤ D.logScale N := le_add_of_nonneg_right (abs_nonneg _)

lemma logScale_pos (N : ℕ) : 0 < D.logScale N := lt_of_lt_of_le one_pos (D.one_le_logScale N)

end ContDesign

/-- **The hypotheses of step (e) on the extra regressor `λ_N`** (see the module docstring). -/
structure ExtRegressorFacts (D : ContDesign d J) (lam : ℕ → (Fin d → ℤ) → ℝ)
    (Ge : Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ) : Prop where
  /-- "Weights": `|λ_N| ≤ λ̄_N = μ₀{2 + ‖ℓ_0‖_∞}{1 + |log(|k|/N)|}` -/
  env : ∃ C, ∀ N, ∀ k ∈ D.K N, |lam N k| ≤ C * D.logEnv N k
  /-- "Weights": `|∇λ_N(k)| ≤ C|k|^{-1}`, integrated along `[k, ℓ]` -/
  grad : ∃ C, ∀ N, ∀ k ∈ D.K N, ∀ l ∈ D.K N,
    ‖latticePt d (2 * π / D.L) (k - l)‖ ≤ ‖latticePt d (2 * π / D.L) k‖ / 2 →
    |lam N k - lam N l| ≤ C * ‖latticePt d (2 * π / D.L) (k - l)‖ * (1 + ‖latticePt d (2 * π / D.L) k‖)⁻¹
  /-- "Gram matrix": `D^e_{N,ββ} = ∑_k λ_N(k)² ≥ c R_N^d` -/
  diag_lower : ∃ c > 0, ∀ᶠ N in atTop, c * D.R N ^ d ≤ ∑ k ∈ D.K N, lam N k ^ 2
  /-- "No concentration": `∑_k λ̄_N(k)² = O(N^d)` -/
  mass : ∃ B, ∀ᶠ N in atTop, ∑ k ∈ D.K N, D.logEnv N k ^ 2 ≤ B * D.R N ^ d
  /-- "No concentration": the mass of a fixed finite set is `o(N^d)` -/
  finite : ∀ F : Finset (Fin d → ℤ), Tendsto (fun N => (∑ k ∈ F, D.logEnv N k ^ 2) / D.R N ^ d) atTop (𝓝 0)
  /-- "No concentration": the boundary layers have mass `o(N^d)` -/
  layer : ∀ r : ℝ, Tendsto (fun N => (∑ k ∈ bdryLayer (2 * π / D.L) (D.K N) r, D.logEnv N k ^ 2) /
    D.R N ^ d) atTop (𝓝 0)
  /-- "Gram matrix": `D^{e,-1/2}_N H^e_N D^{e,-1/2}_N → G_e` -/
  normGram_tendsto : Tendsto (fun N => normGram (D.K N) (D.aE lam N)) atTop (𝓝 Ge)
  /-- "`G_e` is positive definite" -/
  posDef : Ge.PosDef

/-! ### Asymptotics of the rescaling -/

/-- `x^d / (1 + |log(K₀/x)|)² → ∞`, `d > 0`. -/
theorem tendsto_pow_div_logScale_sq {K₀ : ℝ} (hK : 0 < K₀) (hd : 0 < d) :
    Tendsto (fun x : ℝ => x ^ d / (1 + |Real.log (K₀ / x)|) ^ 2) atTop atTop := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set ε : ℝ := d / 4
  have hε : 0 < ε := by positivity
  set A : ℝ := 1 + |Real.log K₀| + 1 / ε
  have hA : 0 < A := by positivity
  have hlow : Tendsto (fun x : ℝ => x ^ (d / 2 : ℝ) / A ^ 2) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).atTop_div_const (by positivity)
  refine tendsto_atTop_mono' atTop ?_ hlow
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  have hxe : 1 ≤ x ^ ε := Real.one_le_rpow hx hε.le
  have hlog : Real.log x ≤ x ^ ε / ε := Real.log_le_rpow_div hx0.le hε
  have hlx : 0 ≤ Real.log x := Real.log_nonneg hx
  have hs : 1 + |Real.log (K₀ / x)| ≤ A * x ^ ε := by
    rw [Real.log_div hK.ne' hx0.ne']
    have h1 : |Real.log K₀ - Real.log x| ≤ |Real.log K₀| + Real.log x := by
      refine (abs_sub _ _).trans ?_; rw [abs_of_nonneg hlx]
    have h2 : x ^ ε / ε = (1 / ε) * x ^ ε := by ring
    have h3 : (1 + |Real.log K₀|) ≤ (1 + |Real.log K₀|) * x ^ ε :=
      le_mul_of_one_le_right (by positivity) hxe
    simp only [A]; nlinarith
  have hs0 : 0 < 1 + |Real.log (K₀ / x)| := by positivity
  have hpow : x ^ d = x ^ (d / 2 : ℝ) * (x ^ ε) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul_natCast hx0.le, ← Real.rpow_add hx0]
    congr 1; simp only [ε]; push_cast; ring
  rw [div_le_div_iff₀ (by positivity) (by positivity), hpow]
  have : (1 + |Real.log (K₀ / x)|) ^ 2 ≤ A ^ 2 * (x ^ ε) ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hs0.le hs 2
  have hxd : 0 ≤ x ^ (d / 2 : ℝ) := Real.rpow_nonneg hx0.le _
  nlinarith

/-! ### The rescaled regressors -/

namespace ContModelPaper

variable {D : ContDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : ContModelPaper D f μ e β γ γR)
include M

/-- The scale vector `(1, …, 1, s_N⁻¹)`. -/
noncomputable def scaleVec (D : ContDesign d J) (N : ℕ) : Fin (J + 2) → ℝ :=
  Fin.snoc (α := fun _ => ℝ) (fun _ => 1) (D.logScale N)⁻¹

omit M in
lemma scaleVec_pos (D : ContDesign d J) (N : ℕ) (j : Fin (J + 2)) : 0 < scaleVec D N j := by
  induction j using Fin.lastCases with
  | last => simp [scaleVec, D.logScale_pos N]
  | cast i => simp [scaleVec]
omit M in
lemma scaleReg_castSucc (D : ContDesign d J) (lam : ℕ → (Fin d → ℤ) → ℝ) (N : ℕ) (k : Fin d → ℤ)
    (i : Fin (J + 1)) : scaleReg (scaleVec D N) (D.aE lam N) k i.castSucc = D.a k i := by
  simp [scaleReg, scaleVec, ContDesign.aE]
omit M in
lemma scaleReg_last (D : ContDesign d J) (lam : ℕ → (Fin d → ℤ) → ℝ) (N : ℕ) (k : Fin d → ℤ) :
    scaleReg (scaleVec D N) (D.aE lam N) k (Fin.last _) = lam N k / D.logScale N := by
  simp [scaleReg, scaleVec, ContDesign.aE, div_eq_inv_mul]
omit M in
lemma gramDiag_aE_castSucc (D : ContDesign d J) (lam : ℕ → (Fin d → ℤ) → ℝ) (N : ℕ) (i : Fin (J + 1)) :
    gramDiag (D.K N) (scaleReg (scaleVec D N) (D.aE lam N)) i.castSucc = gramDiag (D.K N) D.a i := by
  simp only [gramDiag, scaleReg_castSucc]
omit M in
lemma gramDiag_aE_last (D : ContDesign d J) (lam : ℕ → (Fin d → ℤ) → ℝ) (N : ℕ) :
    gramDiag (D.K N) (scaleReg (scaleVec D N) (D.aE lam N)) (Fin.last _) =
      (∑ k ∈ D.K N, lam N k ^ 2) / D.logScale N ^ 2 := by
  simp only [gramDiag, scaleReg_last, div_pow, Finset.sum_div]
lemma logEnv_le_logScale {N : ℕ} {k : Fin d → ℤ} (hk : k ∈ D.K N) : D.logEnv N k ≤ D.logScale N := by
  obtain ⟨-, h1, h2⟩ := (mem_freqSet M.L_pos).1 hk
  have hR := M.R_pos N
  have hK := M.K0_pos
  have hx : 0 < ‖freqPt D.L k‖ := lt_of_lt_of_le hK h1
  unfold ContDesign.logEnv ContDesign.logScale
  have hle : Real.log (‖freqPt D.L k‖ / D.R N) ≤ 0 :=
    Real.log_nonpos (by positivity) ((div_le_one hR).2 h2)
  rw [abs_of_nonpos hle]
  have : Real.log (D.K₀ / D.R N) ≤ Real.log (‖freqPt D.L k‖ / D.R N) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right h1 hR.le)
  linarith [neg_le_abs (Real.log (D.K₀ / D.R N))]
variable [IsFiniteMeasure (spectralMeasure volume f)]

/-- **`LatticeStep2` for the rescaled extended regressors** `(a_0, …, a_J, λ_N/s_N)`. -/
theorem latticeStep2_ext (S : ContSmoothingFacts D f μ e γ γR) {lam : ℕ → (Fin d → ℤ) → ℝ}
    {Ge : Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ} (X : ExtRegressorFacts D lam Ge) :
    ∃ g : ℕ → Fin (J + 2) → (Fin d → ℤ) → ℝ, LatticeStep2 (2 * π / D.L) (D.S (spectralMeasure volume f)) D.K
      D.w (fun N => scaleReg (scaleVec D N) (D.aE lam N)) Ge (rhoL D) D.kappa g := by
  obtain ⟨g0, H0⟩ := M.latticeStep2 S
  obtain ⟨Cl, hCl⟩ := X.env
  obtain ⟨Cg, hCg⟩ := X.grad
  obtain ⟨c, hc, hdiag⟩ := X.diag_lower
  obtain ⟨Bm, hBm⟩ := X.mass
  set C' := |Cl| + |Cg| + 1
  have hC' : 0 < C' := by positivity
  set gE : ℕ → Fin (J + 2) → (Fin d → ℤ) → ℝ := fun N j k =>
    Fin.snoc (α := fun _ => ℝ) (fun i => g0 N i k) (C' * D.logEnv N k / D.logScale N) j
  have gE_cs : ∀ N i k, gE N i.castSucc k = g0 N i k := fun N i k => by simp [gE]
  have gE_last : ∀ N k, gE N (Fin.last _) k = C' * D.logEnv N k / D.logScale N := fun N k => by simp [gE]
  have hRd : Tendsto (fun N => D.R N ^ d / D.logScale N ^ 2) atTop atTop :=
    (tendsto_pow_div_logScale_sq M.K0_pos M.d_pos).comp M.R_tendsto
  -- the `β`-diagonal
  have hDβ : ∀ᶠ N in atTop, c * (D.R N ^ d / D.logScale N ^ 2) ≤ gramDiag (D.K N) (scaleReg (scaleVec D N) (D.aE lam N)) (Fin.last _) := by
    filter_upwards [hdiag] with N hN
    rw [gramDiag_aE_last, mul_div_assoc']
    exact div_le_div_of_nonneg_right hN (sq_nonneg _)
  have hDβpos : ∀ᶠ N in atTop, 0 < gramDiag (D.K N) (scaleReg (scaleVec D N) (D.aE lam N)) (Fin.last _) := by
    filter_upwards [hDβ, (hRd.const_mul_atTop hc).eventually_gt_atTop 0] with N h1 h2
    exact lt_of_lt_of_le h2 h1
  -- ratio bound for the `β`-coordinate
  have hratio : ∀ (F : ℕ → Finset (Fin d → ℤ)), ∀ᶠ N in atTop,
      (∑ k ∈ F N, gE N (Fin.last _) k ^ 2) / gramDiag (D.K N) (scaleReg (scaleVec D N) (D.aE lam N)) (Fin.last _) ≤
        C' ^ 2 / c * ((∑ k ∈ F N, D.logEnv N k ^ 2) / D.R N ^ d) := by
    intro F
    filter_upwards [hDβ, hDβpos, M.R_tendsto.eventually_gt_atTop 0] with N h1 h2 hR
    have hs := D.logScale_pos N
    have hsum : ∑ k ∈ F N, gE N (Fin.last _) k ^ 2 = C' ^ 2 / D.logScale N ^ 2 * ∑ k ∈ F N, D.logEnv N k ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_; rw [gE_last]; ring
    rw [hsum, div_le_iff₀ h2]
    have hRd0 : 0 < D.R N ^ d := pow_pos hR d
    have hS0 : 0 ≤ ∑ k ∈ F N, D.logEnv N k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc C' ^ 2 / D.logScale N ^ 2 * ∑ k ∈ F N, D.logEnv N k ^ 2
        = C' ^ 2 / c * ((∑ k ∈ F N, D.logEnv N k ^ 2) / D.R N ^ d) * (c * (D.R N ^ d / D.logScale N ^ 2)) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hratio0 : ∀ (F : ℕ → Finset (Fin d → ℤ)),
      Tendsto (fun N => (∑ k ∈ F N, D.logEnv N k ^ 2) / D.R N ^ d) atTop (𝓝 0) →
      Tendsto (fun N => (∑ k ∈ F N, gE N (Fin.last _) k ^ 2) / gramDiag (D.K N) (scaleReg (scaleVec D N) (D.aE lam N)) (Fin.last _))
        atTop (𝓝 0) := by
    intro F hF
    have h0 : Tendsto (fun N => C' ^ 2 / c * ((∑ k ∈ F N, D.logEnv N k ^ 2) / D.R N ^ d)) atTop (𝓝 0) := by
      simpa using hF.const_mul (C' ^ 2 / c)
    refine squeeze_zero' ?_ (hratio F) h0
    exact Eventually.of_forall fun N => div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine ⟨gE, {
    a_pos := H0.a_pos
    posSemidef := H0.posSemidef
    var_pos := H0.var_pos
    K_lexPos := H0.K_lexPos
    gram_posDef := X.posDef
    diag_tendsto := fun j => by
      induction j using Fin.lastCases with
      | last =>
        exact tendsto_atTop_mono' atTop hDβ (hRd.const_mul_atTop hc)
      | cast i =>
        simp only [gramDiag_aE_castSucc]; exact H0.diag_tendsto i
    normGram_tendsto := by
      refine X.normGram_tendsto.congr fun N => ?_
      exact (normGram_scaleReg _ (scaleVec_pos D N) _).symm
    regressor_bdd := by
      obtain ⟨Ab, hAb⟩ := H0.regressor_bdd
      refine ⟨|Ab| + |Cl|, fun N k hk j => ?_⟩
      induction j using Fin.lastCases with
      | last =>
        rw [scaleReg_last, abs_div, abs_of_pos (D.logScale_pos N), div_le_iff₀ (D.logScale_pos N)]
        refine (hCl N k hk).trans ?_
        have h1 := M.logEnv_le_logScale hk
        have h2 := D.one_le_logEnv N k
        have : Cl * D.logEnv N k ≤ |Cl| * D.logScale N :=
          (mul_le_mul_of_nonneg_right (le_abs_self Cl) (by linarith)).trans
            (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
        nlinarith [abs_nonneg Ab, D.logScale_pos N]
      | cast i =>
        rw [scaleReg_castSucc]; exact (hAb N k hk i).trans (by linarith [le_abs_self Ab, abs_nonneg Cl])
    env_nonneg := fun N j k => by
      induction j using Fin.lastCases with
      | last =>
        rw [gE_last]
        exact div_nonneg (mul_nonneg hC'.le (by linarith [D.one_le_logEnv N k])) (D.logScale_pos N).le
      | cast i => rw [gE_cs]; exact H0.env_nonneg N i k
    env_bound := fun N k hk j => by
      induction j using Fin.lastCases with
      | last =>
        rw [scaleReg_last, gE_last, abs_div, abs_of_pos (D.logScale_pos N)]
        refine div_le_div_of_nonneg_right ((hCl N k hk).trans ?_) (D.logScale_pos N).le
        exact mul_le_mul_of_nonneg_right (by simp only [C']; linarith [le_abs_self Cl, abs_nonneg Cg])
          (by linarith [D.one_le_logEnv N k])
      | cast i => rw [scaleReg_castSucc, gE_cs]; exact H0.env_bound N k hk i
    env_grad := by
      obtain ⟨C0, hC0⟩ := H0.env_grad
      refine ⟨max C0 1, fun N k hk l hl hkl j => ?_⟩
      have hδ : 0 ≤ ‖latticePt d (2 * π / D.L) (k - l)‖ * (1 + ‖latticePt d (2 * π / D.L) k‖)⁻¹ := by
        positivity
      induction j using Fin.lastCases with
      | last =>
        rw [scaleReg_last, scaleReg_last, gE_last, ← sub_div, abs_div, abs_of_pos (D.logScale_pos N)]
        have hs := D.logScale_pos N
        have hE := D.one_le_logEnv N k
        have h1 : |lam N k - lam N l| ≤ |Cg| * (‖latticePt d (2 * π / D.L) (k - l)‖ *
            (1 + ‖latticePt d (2 * π / D.L) k‖)⁻¹) := by
          refine (hCg N k hk l hl hkl).trans ?_
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
            (by positivity)
        have h2 : |Cg| ≤ max C0 1 * (C' * D.logEnv N k) := by
          have e1 : |Cg| ≤ C' := by simp only [C']; linarith [abs_nonneg Cl]
          have e2 : C' ≤ C' * D.logEnv N k := le_mul_of_one_le_right hC'.le hE
          have e3 : C' * D.logEnv N k ≤ max C0 1 * (C' * D.logEnv N k) :=
            le_mul_of_one_le_left (by positivity) (le_max_right _ _)
          linarith
        calc |lam N k - lam N l| / D.logScale N
            ≤ max C0 1 * (C' * D.logEnv N k) * (‖latticePt d (2 * π / D.L) (k - l)‖ *
              (1 + ‖latticePt d (2 * π / D.L) k‖)⁻¹) / D.logScale N :=
              div_le_div_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_right h2 hδ)) hs.le
          _ = _ := by ring
      | cast i =>
        rw [scaleReg_castSucc, scaleReg_castSucc, gE_cs]
        refine (hC0 N k hk l hl hkl i).trans ?_
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)) (by positivity)) (H0.env_nonneg N i k)
    env_mass := by
      obtain ⟨B0, hB0⟩ := H0.env_mass
      refine ⟨max B0 (C' ^ 2 / c * |Bm|), ?_⟩
      filter_upwards [hB0, hratio D.K, hBm, M.R_tendsto.eventually_gt_atTop 0, hDβpos] with N hN hr hm hR hpos j
      induction j using Fin.lastCases with
      | last =>
        rw [← div_le_iff₀ hpos]
        refine hr.trans ?_
        have hRd0 : 0 < D.R N ^ d := pow_pos hR d
        have : (∑ k ∈ D.K N, D.logEnv N k ^ 2) / D.R N ^ d ≤ |Bm| :=
          (div_le_iff₀ hRd0).2 (hm.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hRd0.le))
        exact (mul_le_mul_of_nonneg_left this (by positivity)).trans (le_max_right _ _)
      | cast i =>
        rw [gramDiag_aE_castSucc]
        simp only [gE_cs]
        refine (hN i).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_)
        exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    env_finite := fun F j => by
      induction j using Fin.lastCases with
      | last => simpa only [Finset.sum_div] using hratio0 (fun _ => F) (X.finite F)
      | cast i =>
        simp only [gE_cs, gramDiag_aE_castSucc]; exact H0.env_finite F i
    env_layer := fun r j => by
      induction j using Fin.lastCases with
      | last => exact hratio0 (fun N => bdryLayer (2 * π / D.L) (D.K N) r) (X.layer r)
      | cast i =>
        simp only [gE_cs, gramDiag_aE_castSucc]; exact H0.env_layer r i
    loc_r := H0.loc_r
    loc_p := H0.loc_p
    locstat := H0.locstat
    rho_nonneg := H0.rho_nonneg
    rho_summable := H0.rho_summable
    kappa_eq := H0.kappa_eq }⟩
omit M in
/-- `(a(k), λ_N(k)/s_N)ᵀ(μ, 0) = a(k)ᵀμ`. -/
lemma scaleReg_dot_ext (lam : ℕ → (Fin d → ℤ) → ℝ) (N : ℕ) (k : Fin d → ℤ) :
    scaleReg (scaleVec D N) (D.aE lam N) k ⬝ᵥ Fin.snoc (α := fun _ => ℝ) μ 0 = D.a k ⬝ᵥ μ := by
  rw [dotProduct, Fin.sum_univ_castSucc]
  simp [scaleReg_castSucc, dotProduct]
/-- **`PgramInputs` for the rescaled extended regressors**, with mean coefficients `(μ, 0)`. -/
theorem pgramInputs_ext (S : ContSmoothingFacts D f μ e γ γR) {lam : ℕ → (Fin d → ℤ) → ℝ}
    {Ge : Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ} (X : ExtRegressorFacts D lam Ge) :
    PgramInputs (D.S (spectralMeasure volume f)) D.K D.w (fun N => scaleReg (scaleVec D N) (D.aE lam N))
      (fun _ => D.B0) (Fin.snoc (α := fun _ => ℝ) μ 0) (μ 0) D.kappa Ge := by
  obtain ⟨g, H⟩ := M.latticeStep2_ext S X
  obtain ⟨η₁, hη₁, hε⟩ := M.eps_decay S
  obtain ⟨η, hη, hrem⟩ := M.remainder S
  refine H.toPgramInputs M.density.mu0_pos.ne' (fun N k _ => (M.B0_pos k).ne') ⟨η, hη, fun N k hk => ?_⟩ hη₁ hε
  rw [scaleReg_dot_ext]; exact hrem N k hk
end ContModelPaper

/-- **Step (e) of Proposition `prop:onestep`: the CLT with the extra regressor `λ_N`.** Under the hypotheses of
Theorem `thm:clt` (`ContModelPaper`, Assumption `ass:C` with `C²` direction functions) and the hypotheses
`ExtRegressorFacts` on `λ_N`, the least-squares estimator `μ̂^e_N` on `(a_0, …, a_J, λ_N)` satisfies
`D^{e 1/2}_N(μ̂^e_N - (μ, 0)) ⇒ N(0, μ₀²κ_χ G_e⁻¹)`, with `G_e` positive definite. -/
theorem thm_clt_ext (D : ContDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (e : Fin (J + 1) → Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ)
    (M : ContModelPaper D f μ e β γ γR) (H : AssC2 D.b e β γ γR)
    (lam : ℕ → (Fin d → ℤ) → ℝ) (Ge : Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ) (X : ExtRegressorFacts D lam Ge)
    [IsFiniteMeasure (spectralMeasure volume f)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 2))}
    (hY : HasLaw Y (multivariateGaussian 0 ((μ 0 ^ 2 * D.kappa) • Ge⁻¹)) P') :
    Ge.PosDef ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.aE lam N))
        (WithLp.toLp 2 (D.estE (spectralMeasure volume f) lam N ω) -
          WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) μ 0)))
      atTop Y (fun _ => gaussianField (spectralMeasure volume f)) P' := by
  refine ⟨X.posDef, ?_⟩
  have S := M.smoothingFacts (M.gradFact (M.basisRegular H))
  have HP := M.pgramInputs_ext S X
  have h := periodogram_regression_clt (Ω := fun _ => Freq d → ℝ)
    (P := fun _ => gaussianField (spectralMeasure volume f)) HP
    (fun N => D.ξ (spectralMeasure volume f) N) M.hasLaw_ξ hY
  refine tendstoInDistribution_congr_eventually h ?_ ?_
  · filter_upwards [HP.eventually_isUnit] with N hN
    funext ω
    have hdet : IsUnit (gramOn (D.K N) (D.aE lam N)).det := by
      rw [gramOn_scaleReg, det_mul, det_mul] at hN
      exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hN)
    have key := sqrtD_lsPgram_scaleReg (D.K N) (D.w N) (ContModelPaper.scaleVec_pos D N) (D.aE lam N) D.B0
      (D.ξ (spectralMeasure volume f) N ω).ofLp hdet (Fin.snoc (α := fun _ => ℝ) μ 0)
    have hμ : (fun j => (Fin.snoc (α := fun _ => ℝ) μ 0 : Fin (J + 2) → ℝ) j / ContModelPaper.scaleVec D N j) =
        Fin.snoc (α := fun _ => ℝ) μ 0 := by
      funext j
      induction j using Fin.lastCases with
      | last => simp
      | cast i => simp [ContModelPaper.scaleVec]
    rw [hμ] at key
    simp only [D.estE_eq, ← WithLp.toLp_sub, Matrix.toEuclideanCLM_toLp]
    rw [key]
  · intro N
    have hc : Continuous fun x : EuclideanSpace ℝ (Fin (nK (D.K N))) => Matrix.toEuclideanCLM (𝕜 := ℝ)
        (sqrtD (D.K N) (D.aE lam N)) (WithLp.toLp 2 (lsPgram (D.K N) (D.w N) (D.aE lam N) D.B0 x.ofLp) -
          WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) μ 0)) := by
      refine (Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.aE lam N))).continuous.comp ?_
      refine Continuous.sub ?_ continuous_const
      exact (PiLp.continuous_toLp 2 _).comp ((continuous_lsPgram _ _ _ _).comp (PiLp.continuous_ofLp 2 _))
    have e : (fun ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.aE lam N))
        (WithLp.toLp 2 (D.estE (spectralMeasure volume f) lam N ω) -
          WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) μ 0))) = (fun x : EuclideanSpace ℝ (Fin (nK (D.K N))) =>
        Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.aE lam N)) (WithLp.toLp 2
          (lsPgram (D.K N) (D.w N) (D.aE lam N) D.B0 x.ofLp) - WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) μ 0))) ∘
          D.ξ (spectralMeasure volume f) N := by
      funext ω; simp only [Function.comp_apply, D.estE_eq]
    rw [e]
    exact hc.measurable.comp_aemeasurable (M.hasLaw_ξ N).aemeasurable
end Microergodic
