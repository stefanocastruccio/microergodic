import Mathlib
import Microergodic.Grid.Theorem5a
import Microergodic.Theorem4.LogEnvelope

/-!
# Theorem `thm:grid`(b), step (e) on the grid: the CLT with the extra regressor `λ^h_N`
(paper: Theorem `thm:grid`(b); Section `app:gridbeta`, "Proof of Theorem 5(b)",
items "In step (e)" and "Gram limit", following step (e) of the proof of Proposition `prop:onestep`)

The gridded analogue of `thm_clt_ext` (`Microergodic/Theorem4/ExtendedCLT.lean`): for the paper's grid model of Theorem `thm:grid`(a)
(`GridModelPaperC2`, model hypotheses only) and any extra regressor `λ_N` satisfying the facts of step (e)
(`GridExtRegressorCore`: envelope `|λ_N| ≤ Cℓ_N`, gradient bound, `D^e_{N,ββ} ≥ cR_N^d`, `H̃^e_N → G_e`,
`G_e ≻ 0`; here `R_N = cπ/h_N` and `ℓ_N(k) = 1 + |log(|k|/R_N)|`), the oracle least-squares estimator on
`(a^h_0, …, a^h_J, λ_N)` satisfies

`gridEstE`: `D^{e 1/2}_N(μ̂^e_N - (μ, 0)) ⇒ N(0, μ₀²κ_χ G_e⁻¹)` (`thm_grid_clt_ext`).

The "No concentration" facts are the design facts `logEnv_mass`, `logEnv_finite`, `logEnv_layer` (`Theorem4.LogEnvelope`),
which hold for the grid frequency sets `𝒦_N = freqSet d L K₀ (cπ/h_N)`. The Step-2 machinery for the known-smoothness
regressors is `GridModelPaper.latticeStep2` (`Grid.Theorem5aStep2`), with the uniform lemmas of `thm_grid_a_full`.
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean Finset
open scoped Real Topology

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d J : ℕ}

namespace GridDesign

variable (D : GridDesign d J)

/-- The band radius `R_N = cπ/h_N` (the paper's `N = N_h`). -/
noncomputable def R (N : ℕ) : ℝ := D.c * π / D.h N

lemma K_eq_R (N : ℕ) : D.K N = freqSet d D.L D.K₀ (D.R N) := rfl

/-- The extended regressors `(a^h_0(k), …, a^h_J(k), λ_N(k))`. -/
noncomputable def aE (lam : ℕ → (Fin d → ℤ) → ℝ) (N : ℕ) (k : Fin d → ℤ) : Fin (J + 2) → ℝ :=
  Fin.snoc (α := fun _ => ℝ) (D.a N k) (lam N k)

/-- **The oracle estimator of step (e) on the grid**: least squares on `(a^h_0, …, a^h_J, λ_N)`. -/
noncomputable def estE (lam : ℕ → (Fin d → ℤ) → ℝ) (N : ℕ) (y : Fin (D.n N) → ℝ) : Fin (J + 2) → ℝ :=
  lsPgram (D.K N) (D.w N) (D.aE lam N) (D.B0 N) y

/-- `ℓ_N(k) = 1 + |log(|k|/R_N)|`. -/
noncomputable def logEnv (N : ℕ) (k : Fin d → ℤ) : ℝ := 1 + |Real.log (‖freqPt D.L k‖ / D.R N)|

/-- `s_N = 1 + |log(K₀/R_N)|`. -/
noncomputable def logScale (N : ℕ) : ℝ := 1 + |Real.log (D.K₀ / D.R N)|

lemma one_le_logEnv (N : ℕ) (k : Fin d → ℤ) : 1 ≤ D.logEnv N k := le_add_of_nonneg_right (abs_nonneg _)

lemma one_le_logScale (N : ℕ) : 1 ≤ D.logScale N := le_add_of_nonneg_right (abs_nonneg _)

lemma logScale_pos (N : ℕ) : 0 < D.logScale N := lt_of_lt_of_le one_pos (D.one_le_logScale N)

/-- The scale vector `(1, …, 1, s_N⁻¹)`. -/
noncomputable def scaleVec (N : ℕ) : Fin (J + 2) → ℝ :=
  Fin.snoc (α := fun _ => ℝ) (fun _ => 1) (D.logScale N)⁻¹

lemma scaleVec_pos (N : ℕ) (j : Fin (J + 2)) : 0 < D.scaleVec N j := by
  induction j using Fin.lastCases with
  | last => simp [scaleVec, D.logScale_pos N]
  | cast i => simp [scaleVec]

lemma scaleReg_castSucc (lam : ℕ → (Fin d → ℤ) → ℝ) (N : ℕ) (k : Fin d → ℤ) (i : Fin (J + 1)) :
    scaleReg (D.scaleVec N) (D.aE lam N) k i.castSucc = D.a N k i := by
  simp [scaleReg, scaleVec, aE]

lemma scaleReg_last (lam : ℕ → (Fin d → ℤ) → ℝ) (N : ℕ) (k : Fin d → ℤ) :
    scaleReg (D.scaleVec N) (D.aE lam N) k (Fin.last _) = lam N k / D.logScale N := by
  simp [scaleReg, scaleVec, aE, div_eq_inv_mul]

lemma gramDiag_aE_castSucc (lam : ℕ → (Fin d → ℤ) → ℝ) (N : ℕ) (i : Fin (J + 1)) :
    gramDiag (D.K N) (scaleReg (D.scaleVec N) (D.aE lam N)) i.castSucc = gramDiag (D.K N) (D.a N) i := by
  simp only [gramDiag, scaleReg_castSucc]

lemma gramDiag_aE_last (lam : ℕ → (Fin d → ℤ) → ℝ) (N : ℕ) :
    gramDiag (D.K N) (scaleReg (D.scaleVec N) (D.aE lam N)) (Fin.last _) =
      (∑ k ∈ D.K N, lam N k ^ 2) / D.logScale N ^ 2 := by
  simp only [gramDiag, scaleReg_last, div_pow, Finset.sum_div]

/-- `(a(k), λ_N(k)/s_N)ᵀ(μ, 0) = a(k)ᵀμ`. -/
lemma scaleReg_dot_ext (lam : ℕ → (Fin d → ℤ) → ℝ) (N : ℕ) (k : Fin d → ℤ) (μ : Fin (J + 1) → ℝ) :
    scaleReg (D.scaleVec N) (D.aE lam N) k ⬝ᵥ Fin.snoc (α := fun _ => ℝ) μ 0 = D.a N k ⬝ᵥ μ := by
  rw [dotProduct, Fin.sum_univ_castSucc]
  simp [scaleReg_castSucc, dotProduct]

end GridDesign

/-- **The facts of step (e) on the extra regressor `λ_N`, on the grid** (paper: `app:gridbeta`, items
"In step (e)" and "Gram limit"). -/
structure GridExtRegressorCore (D : GridDesign d J) (lam : ℕ → (Fin d → ℤ) → ℝ)
    (Ge : Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ) : Prop where
  /-- "Weights": `|λ_N| ≤ λ̄_N = C{1 + |log(|k|/N)|}` -/
  env : ∃ C, ∀ N, ∀ k ∈ D.K N, |lam N k| ≤ C * D.logEnv N k
  /-- "Weights": `|∇λ_N(k)| ≤ C|k|^{-1}`, integrated along `[k, ℓ]` -/
  grad : ∃ C, ∀ N, ∀ k ∈ D.K N, ∀ l ∈ D.K N,
    ‖latticePt d (2 * π / D.L) (k - l)‖ ≤ ‖latticePt d (2 * π / D.L) k‖ / 2 →
    |lam N k - lam N l| ≤ C * ‖latticePt d (2 * π / D.L) (k - l)‖ * (1 + ‖latticePt d (2 * π / D.L) k‖)⁻¹
  /-- "Gram limit": `D^e_{N,ββ} ≥ c R_N^d` -/
  diag_lower : ∃ c > 0, ∀ᶠ N in atTop, c * D.R N ^ d ≤ ∑ k ∈ D.K N, lam N k ^ 2
  /-- "Gram limit": `H̃^e_N → G_{e,c}` -/
  normGram_tendsto : Tendsto (fun N => normGram (D.K N) (D.aE lam N)) atTop (𝓝 Ge)
  /-- "`G_{e,c}` is positive definite" -/
  posDef : Ge.PosDef

namespace GridModelPaper

variable {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : GridModelPaper D f μ e β γ γR)
include M

lemma R_pos (N : ℕ) : 0 < D.R N := by
  have := M.design.h_pos N; have := M.design.c_pos; unfold GridDesign.R; positivity

lemma R_tendsto : Tendsto D.R atTop atTop := by
  have hcπ : 0 < D.c * π := mul_pos M.design.c_pos Real.pi_pos
  exact (M.inv_h_tendsto.const_mul_atTop hcπ).congr fun N => by rw [GridDesign.R, div_eq_mul_inv]

lemma logEnv_le_logScale {N : ℕ} {k : Fin d → ℤ} (hk : k ∈ D.K N) : D.logEnv N k ≤ D.logScale N := by
  obtain ⟨-, h1, h2⟩ := (mem_freqSet M.design.L_pos).1 hk
  have hR := M.R_pos N
  have hK := M.design.K0_pos
  have hx : 0 < ‖freqPt D.L k‖ := lt_of_lt_of_le hK h1
  unfold GridDesign.logEnv GridDesign.logScale
  have hle : Real.log (‖freqPt D.L k‖ / D.R N) ≤ 0 :=
    Real.log_nonpos (by positivity) ((div_le_one hR).2 h2)
  rw [abs_of_nonpos hle]
  have : Real.log (D.K₀ / D.R N) ≤ Real.log (‖freqPt D.L k‖ / D.R N) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right h1 hR.le)
  linarith [neg_le_abs (Real.log (D.K₀ / D.R N))]

/-- **`LatticeStep2` for the rescaled extended grid regressors** `(a^h_0, …, a^h_J, λ_N/s_N)`. -/
theorem latticeStep2_ext {ρsq : (Fin d → ℤ) → ℝ} (U : GridUniformLemmas D f γ ρsq)
    {lam : ℕ → (Fin d → ℤ) → ℝ} {Ge : Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ} (X : GridExtRegressorCore D lam Ge) :
    ∃ g : ℕ → Fin (J + 2) → (Fin d → ℤ) → ℝ, LatticeStep2 (2 * π / D.L) (D.S f) D.K
      D.w (fun N => scaleReg (D.scaleVec N) (D.aE lam N)) Ge ρsq (kappaChi D.χ D.L) g := by
  obtain ⟨g0, H0⟩ := M.latticeStep2 M.gridJetSmoothing U
  obtain ⟨Cl, hCl⟩ := X.env
  obtain ⟨Cg, hCg⟩ := X.grad
  obtain ⟨c, hc, hdiag⟩ := X.diag_lower
  obtain ⟨Bm, hBm⟩ := logEnv_mass (L := D.L) (K₀ := D.K₀) M.d_pos M.design.L_pos M.design.K0_pos M.R_tendsto
  have hfin : ∀ F : Finset (Fin d → ℤ),
      Tendsto (fun N => (∑ k ∈ F, D.logEnv N k ^ 2) / D.R N ^ d) atTop (𝓝 0) :=
    fun F => logEnv_finite (L := D.L) M.d_pos M.R_tendsto F
  have hlay : ∀ r : ℝ, Tendsto (fun N => (∑ k ∈ bdryLayer (2 * π / D.L) (D.K N) r, D.logEnv N k ^ 2) /
      D.R N ^ d) atTop (𝓝 0) :=
    fun r => logEnv_layer M.d_pos M.design.L_pos M.design.K0_pos M.R_tendsto M.R_pos r
  set C' := |Cl| + |Cg| + 1
  have hC' : 0 < C' := by positivity
  set gE : ℕ → Fin (J + 2) → (Fin d → ℤ) → ℝ := fun N j k =>
    Fin.snoc (α := fun _ => ℝ) (fun i => g0 N i k) (C' * D.logEnv N k / D.logScale N) j
  have gE_cs : ∀ N i k, gE N i.castSucc k = g0 N i k := fun N i k => by simp [gE]
  have gE_last : ∀ N k, gE N (Fin.last _) k = C' * D.logEnv N k / D.logScale N := fun N k => by simp [gE]
  have hRd : Tendsto (fun N => D.R N ^ d / D.logScale N ^ 2) atTop atTop :=
    (tendsto_pow_div_logScale_sq M.design.K0_pos M.d_pos).comp M.R_tendsto
  have hDβ : ∀ᶠ N in atTop, c * (D.R N ^ d / D.logScale N ^ 2) ≤
      gramDiag (D.K N) (scaleReg (D.scaleVec N) (D.aE lam N)) (Fin.last _) := by
    filter_upwards [hdiag] with N hN
    rw [D.gramDiag_aE_last, mul_div_assoc']
    exact div_le_div_of_nonneg_right hN (sq_nonneg _)
  have hDβpos : ∀ᶠ N in atTop, 0 < gramDiag (D.K N) (scaleReg (D.scaleVec N) (D.aE lam N)) (Fin.last _) := by
    filter_upwards [hDβ, (hRd.const_mul_atTop hc).eventually_gt_atTop 0] with N h1 h2
    exact lt_of_lt_of_le h2 h1
  have hratio : ∀ (F : ℕ → Finset (Fin d → ℤ)), ∀ᶠ N in atTop,
      (∑ k ∈ F N, gE N (Fin.last _) k ^ 2) / gramDiag (D.K N) (scaleReg (D.scaleVec N) (D.aE lam N)) (Fin.last _) ≤
        C' ^ 2 / c * ((∑ k ∈ F N, D.logEnv N k ^ 2) / D.R N ^ d) := by
    intro F
    filter_upwards [hDβ, hDβpos] with N h1 h2
    have hR := M.R_pos N
    have hs := D.logScale_pos N
    have hsum : ∑ k ∈ F N, gE N (Fin.last _) k ^ 2 =
        C' ^ 2 / D.logScale N ^ 2 * ∑ k ∈ F N, D.logEnv N k ^ 2 := by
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
      Tendsto (fun N => (∑ k ∈ F N, gE N (Fin.last _) k ^ 2) /
        gramDiag (D.K N) (scaleReg (D.scaleVec N) (D.aE lam N)) (Fin.last _)) atTop (𝓝 0) := by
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
      | last => exact tendsto_atTop_mono' atTop hDβ (hRd.const_mul_atTop hc)
      | cast i => simp only [D.gramDiag_aE_castSucc]; exact H0.diag_tendsto i
    normGram_tendsto := by
      refine X.normGram_tendsto.congr fun N => ?_
      exact (normGram_scaleReg _ (D.scaleVec_pos N) _).symm
    regressor_bdd := by
      obtain ⟨Ab, hAb⟩ := H0.regressor_bdd
      refine ⟨|Ab| + |Cl|, fun N k hk j => ?_⟩
      induction j using Fin.lastCases with
      | last =>
        rw [D.scaleReg_last, abs_div, abs_of_pos (D.logScale_pos N), div_le_iff₀ (D.logScale_pos N)]
        refine (hCl N k hk).trans ?_
        have h1 := M.logEnv_le_logScale hk
        have h2 := D.one_le_logEnv N k
        have : Cl * D.logEnv N k ≤ |Cl| * D.logScale N :=
          (mul_le_mul_of_nonneg_right (le_abs_self Cl) (by linarith)).trans
            (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
        nlinarith [abs_nonneg Ab, D.logScale_pos N]
      | cast i =>
        rw [D.scaleReg_castSucc]; exact (hAb N k hk i).trans (by linarith [le_abs_self Ab, abs_nonneg Cl])
    env_nonneg := fun N j k => by
      induction j using Fin.lastCases with
      | last =>
        rw [gE_last]
        exact div_nonneg (mul_nonneg hC'.le (by linarith [D.one_le_logEnv N k])) (D.logScale_pos N).le
      | cast i => rw [gE_cs]; exact H0.env_nonneg N i k
    env_bound := fun N k hk j => by
      induction j using Fin.lastCases with
      | last =>
        rw [D.scaleReg_last, gE_last, abs_div, abs_of_pos (D.logScale_pos N)]
        refine div_le_div_of_nonneg_right ((hCl N k hk).trans ?_) (D.logScale_pos N).le
        exact mul_le_mul_of_nonneg_right (by simp only [C']; linarith [le_abs_self Cl, abs_nonneg Cg])
          (by linarith [D.one_le_logEnv N k])
      | cast i => rw [D.scaleReg_castSucc, gE_cs]; exact H0.env_bound N k hk i
    env_grad := by
      obtain ⟨C0, hC0⟩ := H0.env_grad
      refine ⟨max C0 1, fun N k hk l hl hkl j => ?_⟩
      have hδ : 0 ≤ ‖latticePt d (2 * π / D.L) (k - l)‖ * (1 + ‖latticePt d (2 * π / D.L) k‖)⁻¹ := by
        positivity
      induction j using Fin.lastCases with
      | last =>
        rw [D.scaleReg_last, D.scaleReg_last, gE_last, ← sub_div, abs_div, abs_of_pos (D.logScale_pos N)]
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
        rw [D.scaleReg_castSucc, D.scaleReg_castSucc, gE_cs]
        refine (hC0 N k hk l hl hkl i).trans ?_
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)) (by positivity)) (H0.env_nonneg N i k)
    env_mass := by
      obtain ⟨B0, hB0⟩ := H0.env_mass
      refine ⟨max B0 (C' ^ 2 / c * |Bm|), ?_⟩
      filter_upwards [hB0, hratio D.K, hBm, hDβpos] with N hN hr hm hpos j
      induction j using Fin.lastCases with
      | last =>
        rw [← div_le_iff₀ hpos]
        refine hr.trans ?_
        have hRd0 : 0 < D.R N ^ d := pow_pos (M.R_pos N) d
        have : (∑ k ∈ D.K N, D.logEnv N k ^ 2) / D.R N ^ d ≤ |Bm| :=
          (div_le_iff₀ hRd0).2 (hm.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hRd0.le))
        exact (mul_le_mul_of_nonneg_left this (by positivity)).trans (le_max_right _ _)
      | cast i =>
        rw [D.gramDiag_aE_castSucc]
        simp only [gE_cs]
        refine (hN i).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_)
        exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    env_finite := fun F j => by
      induction j using Fin.lastCases with
      | last => simpa only [Finset.sum_div] using hratio0 (fun _ => F) (hfin F)
      | cast i => simp only [gE_cs, D.gramDiag_aE_castSucc]; exact H0.env_finite F i
    env_layer := fun r j => by
      induction j using Fin.lastCases with
      | last => exact hratio0 (fun N => bdryLayer (2 * π / D.L) (D.K N) r) (hlay r)
      | cast i => simp only [gE_cs, D.gramDiag_aE_castSucc]; exact H0.env_layer r i
    loc_r := H0.loc_r
    loc_p := H0.loc_p
    locstat := H0.locstat
    rho_nonneg := H0.rho_nonneg
    rho_summable := H0.rho_summable
    kappa_eq := H0.kappa_eq }⟩

/-- **`PgramInputs` for the rescaled extended grid regressors**, mean coefficients `(μ, 0)`. -/
theorem pgramInputs_ext {ρsq : (Fin d → ℤ) → ℝ} (U : GridUniformLemmas D f γ ρsq)
    {lam : ℕ → (Fin d → ℤ) → ℝ} {Ge : Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ} (X : GridExtRegressorCore D lam Ge) :
    PgramInputs (D.S f) D.K D.w (fun N => scaleReg (D.scaleVec N) (D.aE lam N))
      D.B0 (Fin.snoc (α := fun _ => ℝ) μ 0) (μ 0) (kappaChi D.χ D.L) Ge := by
  obtain ⟨g, H⟩ := M.latticeStep2_ext U X
  have hL := M.design.L_pos
  have W := M.gridWindowFacts
  obtain ⟨C, hC⟩ := M.C3_of_window W
  have hC3 : ∃ C γ' : ℝ, (d : ℝ) < 2 * γ' ∧ ∀ N, ∀ k ∈ D.K N,
      |gridB (f - ∑ j, μ j • D.b j) D.χ (D.h N) (D.t N) (freqPt D.L k) / D.B0 N k| ≤
        C * ‖freqPt D.L k‖ ^ (-γ') := ⟨C, γR, by linarith [M.gammaR], hC⟩
  obtain ⟨η₁, hη₁, hε⟩ := eps_decay_of_C1_C3 M.positivity hL (γ := γ)
    (fun i => lt_of_le_of_lt (M.gamma_nonneg 0) (M.gamma_mono (Fin.succ_pos i))) (M.C1_of_window W) hC3
  have hfi := M.density.integrable M.two_beta
  refine H.toPgramInputs M.positivity.mu0_ne (fun N k _ => (M.positivity.B0_pos N k).ne')
    ⟨fun m => C * ‖freqPt D.L m‖ ^ (-γR), summable_remainder_bound hL C γR (by linarith [M.gammaR]),
      fun N k hk => ?_⟩ hη₁ hε
  rw [D.scaleReg_dot_ext]
  have hRi : Integrable (f - ∑ j, μ j • D.b j) :=
    hfi.sub (integrable_finsetSum' _ fun j _ => (M.b_int j).smul (μ j))
  have e := gridRemainder_eq D.b M.b_int μ (f - ∑ j, μ j • D.b j) hRi D.χ (D.h N) (D.t N) (freqPt D.L k)
  rw [add_sub_cancel] at e
  have e' : coefVar (D.S f N) (D.w N) k / D.B0 N k - D.a N k ⬝ᵥ μ =
      gridB (f - ∑ j, μ j • D.b j) D.χ (D.h N) (D.t N) (freqPt D.L k) / D.B0 N k := e
  rw [e']
  exact hC N k hk

end GridModelPaper

/-- **Step (e) of Theorem `thm:grid`(b): the CLT with the extra regressor `λ_N` on the grid.** Under the
model hypotheses of Theorem `thm:grid`(a) (`GridModelPaperC2`) and the facts `GridExtRegressorCore` on `λ_N`, the
least-squares estimator `μ̂^e_N` on `(a^h_0, …, a^h_J, λ_N)` satisfies
`D^{e 1/2}_N(μ̂^e_N - (μ, 0)) ⇒ N(0, μ₀²κ_χ G_e⁻¹)`, with `G_e` positive definite. -/
theorem thm_grid_clt_ext (D : GridDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (e : Fin (J + 1) → Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ)
    (M : GridModelPaperC2 D f μ e β γ γR)
    (lam : ℕ → (Fin d → ℤ) → ℝ) (Ge : Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ) (X : GridExtRegressorCore D lam Ge)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N))
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 2))}
    (hY : HasLaw Y (multivariateGaussian 0 ((μ 0 ^ 2 * kappaChi D.χ D.L) • Ge⁻¹)) P') :
    Ge.PosDef ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.aE lam N))
        (WithLp.toLp 2 (D.estE lam N (ξ N ω).ofLp) - WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) μ 0)))
      atTop Y P P' := by
  refine ⟨X.posDef, ?_⟩
  have M0 := M.toGridModelPaper
  have U := M0.uniformLemmas (M0.uniformLemmasTG M.gridLocGrad)
  have HP := M0.pgramInputs_ext U X
  have h := periodogram_regression_clt HP ξ hξ hY
  refine tendstoInDistribution_congr_eventually h ?_ ?_
  · filter_upwards [HP.eventually_isUnit] with N hN
    funext ω
    have hdet : IsUnit (gramOn (D.K N) (D.aE lam N)).det := by
      rw [gramOn_scaleReg, det_mul, det_mul] at hN
      exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hN)
    have key := sqrtD_lsPgram_scaleReg (D.K N) (D.w N) (D.scaleVec_pos N) (D.aE lam N) (D.B0 N)
      (ξ N ω).ofLp hdet (Fin.snoc (α := fun _ => ℝ) μ 0)
    have hμ : (fun j => (Fin.snoc (α := fun _ => ℝ) μ 0 : Fin (J + 2) → ℝ) j / D.scaleVec N j) =
        Fin.snoc (α := fun _ => ℝ) μ 0 := by
      funext j
      induction j using Fin.lastCases with
      | last => simp
      | cast i => simp [GridDesign.scaleVec]
    rw [hμ] at key
    simp only [GridDesign.estE, ← WithLp.toLp_sub, Matrix.toEuclideanCLM_toLp]
    rw [key]
  · intro N
    have hc : Continuous fun x : EuclideanSpace ℝ (Fin (D.n N)) => Matrix.toEuclideanCLM (𝕜 := ℝ)
        (sqrtD (D.K N) (D.aE lam N)) (WithLp.toLp 2 (D.estE lam N x.ofLp) -
          WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) μ 0)) := by
      refine (Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.aE lam N))).continuous.comp ?_
      refine Continuous.sub ?_ continuous_const
      exact (PiLp.continuous_toLp 2 _).comp ((continuous_lsPgram _ _ _ _).comp (PiLp.continuous_ofLp 2 _))
    exact hc.measurable.comp_aemeasurable (hξ N).aemeasurable

end Microergodic
