import Mathlib
import Microergodic.Theorem4.ExtendedRegressor
import Microergodic.Theorem4.RegressorGradient
import Microergodic.Theorem4.UnknownSmoothness
import Microergodic.Theorem3.GrowthOfD
import GaussianLean.Asymptotics.CoordinateRates

/-!
# Secondary claims of Theorems `thm:clt` and `thm:unknownbeta` for the models
(paper: Theorem `thm:clt` (the display for `D_{N,jj}`), Theorem `thm:unknownbeta` (the display for
`D^e_{N,ββ}`, the general pilot condition `β̃ - β = o_P(N^{-d/4}(log N)^{-3/2})`, and "Consequently ... rates"))

Under `ContModelPaper` + `AssC2` (Theorem 3) and `ContModelD` (Theorem 4), with the cutoff `R_N` in place of `N`:

* (a) `ContModelPaper.gramDiag_scaled_tendsto`, `.gramDiag_iso_interior`, `.gramDiag_iso_boundary`:
  `D_{N,jj} ∼ ½(L/2π)^d cInt_{jj} R_N^{d-2γ_j}` (`γ_j < d/2`), and in the isotropic case (`ẽ_j ≡ 1`)
  `D_{N,jj} ∼ ½|S^{d-1}|(L/2π)^d R_N^{d-2γ_j}/(d-2γ_j)`, resp. `∼ ½|S^{d-1}|(L/2π)^d log R_N` at `γ_j = d/2`;
* (b) `ContModelD.gramDiag_beta_tendsto`, `.gramDiag_beta_iso`: `D^e_{N,ββ} ∼ μ_0²·½(L/2π)^d R_N^d ∫_{|u|≤1}ψ²`
  (`= μ_0²·4(L/2π)^d|S^{d-1}|R_N^d/d³` for `ℓ_0 = 0`); `ContModelD.Ge_iso_entry`, `.Ge_iso_beta`: the closed form
  of `G_e` (`SCGram.extG_iso_entry`);
* (d) `thm_unknownbeta_pilot`: **Theorem `thm:unknownbeta` for any (a.e.-measurable) pilot `β̃` with
  `β̃ - β = o_P(R_N^{-d/4}(log R_N)^{-3/2})`** (`prop_onestep` + the proved reductions of `TM`/`TO`/`TP`);
* (c) `ContModelD.rates_of_clt`, `thm_unknownbeta_rates`: `β̂ - β = O_P(R_N^{-d/2})`, `μ̂^c_0 - μ_0 = O_P(R_N^{-d/2})`,
  `μ̂_0 - μ_0 = O_P(R_N^{-d/2} log R_N)`, and `μ̂_j - μ_j = O_P(e_j(R_N)^{-1/2})` with `e_j = envRate`
  (`R^{d-2γ_j}` or `log R`), the rate of Theorem `thm:clt`.
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean Finset Metric Asymptotics
open scoped Real Topology

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d J : ℕ}

/-- From `R^{-s}G_N → ℓ > 0`: eventually `G_N ≥ (ℓ/2) R^s`. -/
lemma eventually_ge_of_scaled {R G : ℕ → ℝ} {s ℓ : ℝ} (hR : ∀ N, 0 < R N)
    (h : Tendsto (fun N => (R N)⁻¹ ^ s * G N) atTop (𝓝 ℓ)) (hℓ : 0 < ℓ) :
    ∀ᶠ N in atTop, ℓ / 2 * R N ^ s ≤ G N := by
  filter_upwards [h.eventually (lt_mem_nhds (show ℓ / 2 < ℓ by linarith))] with N hN
  have hp : 0 < R N ^ s := Real.rpow_pos_of_pos (hR N) _
  rw [Real.inv_rpow (hR N).le, inv_mul_eq_div, lt_div_iff₀ hp] at hN
  exact hN.le

namespace ContModelPaper

variable {D : ContDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : ContModelPaper D f μ e β γ γR) (H : AssC2 D.b e β γ γR)
include M H

/-- The regression setting of Lemma `lem:G` for the model. -/
theorem gramSetup' : ContGramSetup D.L D.K₀ D.R e γ D.a :=
  M.gramSetup (M.smoothingFacts (M.gradFact (M.basisRegular H)))

/-- **(a)** `R_N^{-(d-2γ_j)} D_{N,jj} → ½(L/2π)^d ∫_{|u|≤1}|u|^{-2γ_j}ẽ_j²`, `γ_j < d/2`. -/
theorem gramDiag_scaled_tendsto {j : Fin (J + 1)} (hj : γ j < d / 2) :
    Tendsto (fun N => (D.R N)⁻¹ ^ ((d : ℝ) - 2 * γ j) * gramDiag (D.K N) D.a j) atTop
      (𝓝 ((D.L / (2 * π)) ^ d * cInt e γ j j / 2)) :=
  (M.gramSetup' H).diag_scaled_tendsto hj

/-- **(a), isotropic, `γ_j < d/2`**: `D_{N,jj}/R_N^{d-2γ_j} → ½(L/2π)^d|S^{d-1}|/(d-2γ_j)`. -/
theorem gramDiag_iso_interior {j : Fin (J + 1)} (hj : γ j < d / 2)
    (hiso : ∀ y ∈ sphere (0 : Freq d) 1, e j y = e 0 y) :
    Tendsto (fun N => gramDiag (D.K N) D.a j / (D.R N) ^ ((d : ℝ) - 2 * γ j)) atTop
      (𝓝 ((D.L / (2 * π)) ^ d * (d * volume.real (ball (0 : Freq d) 1)) / (d - 2 * γ j) / 2)) :=
  (M.gramSetup' H).diag_iso_interior hj hiso

/-- **(a), isotropic, boundary `γ_j = d/2`**: `D_{N,jj}/log R_N → ½(L/2π)^d|S^{d-1}|`. -/
theorem gramDiag_iso_boundary {j : Fin (J + 1)} (hj : γ j = d / 2)
    (hiso : ∀ y ∈ sphere (0 : Freq d) 1, e j y = e 0 y) :
    Tendsto (fun N => gramDiag (D.K N) D.a j / Real.log (D.R N)) atTop
      (𝓝 ((D.L / (2 * π)) ^ d * (d * volume.real (ball (0 : Freq d) 1)) / 2)) :=
  (M.gramSetup' H).diag_iso_boundary hj hiso

end ContModelPaper

namespace ContModelD

variable {D : ContDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ}
  {𝓑 : Set ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : ContModelD D f μ bF eF ℓ 𝓑 β γ γR)
include M

/-- **(b)** `R_N^{-d} D^e_{N,ββ} → μ_0²·½(L/2π)^d ∫_{|u|≤1}ψ²`, `ψ = -2log|u| + ℓ_0(u/|u|)`. -/
theorem gramDiag_beta_tendsto :
    Tendsto (fun N => (D.R N)⁻¹ ^ (d : ℝ) * gramDiag (D.K N) (D.aE (D.lamC bF β μ) N) (Fin.last _)) atTop
      (𝓝 (μ 0 ^ 2 * ((D.L / (2 * π)) ^ d * (∫ u in closedBall (0 : Freq d) 1, psiE (ℓ β 0) u ^ 2) / 2))) :=
  M.extGramSetup.diag_beta_tendsto

/-- **(b), `ℓ_0 = 0`**: `R_N^{-d} D^e_{N,ββ} → μ_0²·4(L/2π)^d|S^{d-1}|/d³`. -/
theorem gramDiag_beta_iso (h0 : ℓ β 0 = fun _ => 0) :
    Tendsto (fun N => (D.R N)⁻¹ ^ (d : ℝ) * gramDiag (D.K N) (D.aE (D.lamC bF β μ) N) (Fin.last _)) atTop
      (𝓝 (μ 0 ^ 2 * ((D.L / (2 * π)) ^ d * (d * volume.real (ball (0 : Freq d) 1)) * 4 / (d : ℝ) ^ 3))) :=
  M.extGramSetup.diag_beta_iso h0

/-- **(b), the closed form of `G_e`**: `(G_e)_{iβ} = √((d-2γ_i)d³/2)/(d-γ_i)²` (`γ_i < d/2`, `ẽ_i ≡ 1`, `ℓ_0 = 0`). -/
theorem Ge_iso_entry (h0 : ℓ β 0 = fun _ => 0) {i : Fin (J + 1)} (hi : γ i < d / 2)
    (hiso : ∀ y ∈ sphere (0 : Freq d) 1, eF β i y = eF β 0 y) :
    extG (eF β) γ (ℓ β 0) i.castSucc (Fin.last _) =
      √(((d : ℝ) - 2 * γ i) * (d : ℝ) ^ 3 / 2) / ((d : ℝ) - γ i) ^ 2 := by
  rw [h0]
  exact extG_iso_entry M.model.d_pos
    (fun u hu => dirC_eq_one_of_iso hiso M.extGramSetup.e0_pos hu) hi

theorem Ge_iso_beta (h0 : ℓ β 0 = fun _ => 0) : extG (eF β) γ (ℓ β 0) (Fin.last _) (Fin.last _) = 1 := by
  rw [h0]; exact extG_iso_beta_beta M.model.d_pos _ _

/-- The positive limit of `R_N^{-d}D^e_{N,ββ}`. -/
lemma beta_limit_pos :
    0 < μ 0 ^ 2 * ((D.L / (2 * π)) ^ d * (∫ u in closedBall (0 : Freq d) 1, psiE (ℓ β 0) u ^ 2) / 2) := by
  have h := M.extGramSetup.diag_pos (i := Fin.last _) (bdE_last γ)
  rw [PsiE_last] at h
  have := M.model.L_pos
  have := M.extGramSetup.mu0_pos
  positivity

/-! ### (c) Rates of the estimators -/

omit M in
lemma sqrt_rpow_inv {R : ℝ} (hR : 0 < R) : (Real.sqrt (R ^ (d : ℝ)))⁻¹ = R ^ (-((d : ℝ) / 2)) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hR.le, Real.rpow_neg hR.le]; ring_nf

lemma tendsto_log_mul_rpow_neg : Tendsto (fun N => 2 * Real.log (D.R N) * D.R N ^ (-((d : ℝ) / 2))) atTop (𝓝 0) := by
  have hd : (0 : ℝ) < d / 2 := by have := M.model.d_pos; positivity
  have h := ((isLittleO_log_rpow_atTop hd).comp_tendsto M.model.R_tendsto).tendsto_div_nhds_zero
  have h2 := h.const_mul 2
  rw [mul_zero] at h2
  refine h2.congr fun N => ?_
  simp only [Function.comp_apply]
  rw [Real.rpow_neg (M.model.R_pos N).le, div_eq_mul_inv]; ring

/-- **(c) The rates of Theorem `thm:unknownbeta`**, from its normalized limit, for any pilot `β̃`. -/
theorem rates_of_clt [IsFiniteMeasure (spectralMeasure volume f)] {βt : ℕ → (Freq d → ℝ) → ℝ}
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 2))}
    (hclt : TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.aE (D.lamC bF β μ) N))
        (WithLp.toLp 2 (D.errE bF (spectralMeasure volume f) βt β μ N ω)))
      atTop Y (fun _ => gaussianField (spectralMeasure volume f)) P') :
    IsBigOP (fun _ => gaussianField (spectralMeasure volume f)) atTop
      (fun N ω => D.betaHat bF (spectralMeasure volume f) βt N ω - β) (fun N => D.R N ^ (-((d : ℝ) / 2))) ∧
    IsBigOP (fun _ => gaussianField (spectralMeasure volume f)) atTop
      (fun N ω => D.muHatC bF (spectralMeasure volume f) βt β N ω - μ 0) (fun N => D.R N ^ (-((d : ℝ) / 2))) ∧
    IsBigOP (fun _ => gaussianField (spectralMeasure volume f)) atTop
      (fun N ω => D.muHat bF (spectralMeasure volume f) βt N ω 0 - μ 0)
      (fun N => D.R N ^ (-((d : ℝ) / 2)) * Real.log (D.R N)) ∧
    ∀ j : Fin (J + 1), j ≠ 0 → IsBigOP (fun _ => gaussianField (spectralMeasure volume f)) atTop
      (fun N ω => D.muHat bF (spectralMeasure volume f) βt N ω j - μ j)
      (fun N => (Real.sqrt (envRate d (γ j) (D.R N)))⁻¹) := by
  set P := fun _ : ℕ => gaussianField (spectralMeasure volume f)
  have hX := GaussianLean.TendstoInDistribution.isBigOP_one hclt
  have hRp := M.model.R_pos
  have G := M.extGramSetup
  have hRt := M.model.R_tendsto
  -- the β coordinate
  have hβ0 := coord_isBigOP_of_sqrtD (P := P) hX (Fin.last _) (half_pos M.beta_limit_pos)
    (r := fun N => D.R N ^ (d : ℝ)) (Eventually.of_forall fun N => Real.rpow_pos_of_pos (hRp N) _)
    (eventually_ge_of_scaled hRp M.gramDiag_beta_tendsto M.beta_limit_pos)
  have hβ : IsBigOP P atTop (fun N ω => D.betaHat bF (spectralMeasure volume f) βt N ω - β)
      (fun N => D.R N ^ (-((d : ℝ) / 2))) := by
    have e1 : (fun N => (Real.sqrt (D.R N ^ (d : ℝ)))⁻¹) = fun N => D.R N ^ (-((d : ℝ) / 2)) :=
      funext fun N => sqrt_rpow_inv (hRp N)
    rw [e1] at hβ0
    refine hβ0.congr_norm (Eventually.of_forall fun N ω => ?_)
    simp [ContDesign.errE]
  -- the coordinates `j` (castSucc)
  have hcoord : ∀ j : Fin (J + 1), IsBigOP P atTop
      (fun N ω => D.errE bF (spectralMeasure volume f) βt β μ N ω j.castSucc)
      (fun N => (Real.sqrt (envRate d (γ j) (D.R N)))⁻¹) := by
    intro j
    obtain ⟨c, hc, hD⟩ := G.toContGramSetup.diag_envRate j
    refine coord_isBigOP_of_sqrtD (P := P) hX j.castSucc hc ?_ ?_
    · filter_upwards [hRt.eventually_gt_atTop 1] with N hN
      unfold envRate; split_ifs
      · exact Real.rpow_pos_of_pos (by linarith) _
      · exact Real.log_pos hN
    · refine hD.mono fun N hN => ?_
      simpa [gramDiag, ContDesign.aE, ContDesign.K] using hN
  have hc0 : IsBigOP P atTop (fun N ω => D.muHatC bF (spectralMeasure volume f) βt β N ω - μ 0)
      (fun N => D.R N ^ (-((d : ℝ) / 2))) := by
    have h := hcoord 0
    have e1 : (fun N => (Real.sqrt (envRate d (γ 0) (D.R N)))⁻¹) = fun N => D.R N ^ (-((d : ℝ) / 2)) := by
      funext N
      have h2 : 2 * γ 0 < d := by rw [M.model.gamma_zero]; exact_mod_cast (by simpa using M.model.d_pos)
      rw [envRate, if_pos h2, M.model.gamma_zero, mul_zero, sub_zero, sqrt_rpow_inv (hRp N)]
    rw [e1] at h
    refine h.congr_norm (Eventually.of_forall fun N ω => ?_)
    simp [ContDesign.errE]
  refine ⟨hβ, hc0, ?_, fun j hj => (hcoord j).congr_norm (Eventually.of_forall fun N ω => ?_)⟩
  swap
  · simp [ContDesign.errE, hj]
  -- `μ̂_0` from `μ̂^c_0`: `X(1 - W) = Q`
  set r := fun N => D.R N ^ (-((d : ℝ) / 2))
  have hlogO : r =O[atTop] fun N => r N * Real.log (D.R N) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [hRt.eventually_ge_atTop (Real.exp 1)] with N hN
    have hl : 1 ≤ Real.log (D.R N) := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hN
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ Real.log (D.R N))]
    exact le_mul_of_one_le_right (abs_nonneg _) hl
  have hlog2 : IsBigOP P atTop (fun N (_ : Freq d → ℝ) => 2 * μ 0 * Real.log (D.R N))
      (fun N => 2 * μ 0 * Real.log (D.R N)) := isBigOP_of_isBigO (isBigO_refl _ _)
  have hQ2 := (hlog2.smul hβ).trans_isBigO (s := fun N => r N * Real.log (D.R N)) (by
    refine IsBigO.of_bound |2 * μ 0| (Eventually.of_forall fun N => ?_)
    apply le_of_eq
    simp only [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
    ring)
  have hQ := (hc0.trans_isBigO hlogO).add hQ2
  have hlog3 : IsBigOP P atTop (fun N (_ : Freq d → ℝ) => 2 * Real.log (D.R N))
      (fun N => 2 * Real.log (D.R N)) := isBigOP_of_isBigO (isBigO_refl _ _)
  have hW := (hlog3.smul hβ).trans_isLittleO (s := fun _ => (1 : ℝ)) ((isLittleO_one_iff ℝ).2 (by
    exact M.tendsto_log_mul_rpow_neg.congr fun N => by simp only [r, Pi.mul_apply]))
  refine isBigOP_of_mul_one_sub hQ hW fun N ω => ?_
  simp only [smul_eq_mul, ContDesign.muHatC]
  ring

end ContModelD

/-- **(d) Theorem `thm:unknownbeta` for a general pilot**: any a.e.-measurable `β̃` with
`β̃ - β = o_P(R_N^{-d/4}(log R_N)^{-3/2})` (the paper's rate condition, `pilotRate`). -/
theorem thm_unknownbeta_pilot {d J : ℕ} (D : ContDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ) (𝓑 : Set ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ)
    (M : ContModelD D f μ bF eF ℓ 𝓑 β γ γR) (hoff : MeasOffB bF 𝓑)
    [IsFiniteMeasure (spectralMeasure volume f)] (βt : ℕ → (Freq d → ℝ) → ℝ)
    (hβt : ∀ N, AEMeasurable (βt N) (gaussianField (spectralMeasure volume f)))
    (hpilot : IsLittleOP (fun _ => gaussianField (spectralMeasure volume f)) atTop (fun N ω => βt N ω - β)
      (fun N => pilotRate d (D.R N)))
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 2))}
    (hY : HasLaw Y (multivariateGaussian 0 ((μ 0 ^ 2 * D.kappa) • (extG (eF β) γ (ℓ β 0))⁻¹)) P') :
    (extG (eF β) γ (ℓ β 0)).PosDef ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.aE (D.lamC bF β μ) N))
        (WithLp.toLp 2 (D.errE bF (spectralMeasure volume f) βt β μ N ω)))
      atTop Y (fun _ => gaussianField (spectralMeasure volume f)) P' := by
  have X := M.extRegressorCoreD M.grad
  exact prop_onestep D f μ (eF β) β γ γR M.model M.assC2 bF _
    (ExtRegressorCore.toFacts (X := ExtRegressorCoreD.toCore (X := X) M) M.model) βt
    (OneStepCoreReduction.toReduction M.model (fun j k => M.measurable_Bb hoff j k) hβt
      (OneStepReductionM.toCoreReduction M X hY ((M.oneStepLinReduction X βt).toReductionM M))) hpilot hY

/-- **(c)+(d)**: for a general pilot with the paper's rate, `β̂ - β = O_P(R_N^{-d/2})`, `μ̂^c_0 - μ_0 = O_P(R_N^{-d/2})`,
`μ̂_0 - μ_0 = O_P(R_N^{-d/2}log R_N)`, `μ̂_j - μ_j = O_P(e_j(R_N)^{-1/2})` (`j ≥ 1`). -/
theorem thm_unknownbeta_rates {d J : ℕ} (D : ContDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ) (𝓑 : Set ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ)
    (M : ContModelD D f μ bF eF ℓ 𝓑 β γ γR) (hoff : MeasOffB bF 𝓑)
    [IsFiniteMeasure (spectralMeasure volume f)] (βt : ℕ → (Freq d → ℝ) → ℝ)
    (hβt : ∀ N, AEMeasurable (βt N) (gaussianField (spectralMeasure volume f)))
    (hpilot : IsLittleOP (fun _ => gaussianField (spectralMeasure volume f)) atTop (fun N ω => βt N ω - β)
      (fun N => pilotRate d (D.R N))) :
    IsBigOP (fun _ => gaussianField (spectralMeasure volume f)) atTop
      (fun N ω => D.betaHat bF (spectralMeasure volume f) βt N ω - β) (fun N => D.R N ^ (-((d : ℝ) / 2))) ∧
    IsBigOP (fun _ => gaussianField (spectralMeasure volume f)) atTop
      (fun N ω => D.muHatC bF (spectralMeasure volume f) βt β N ω - μ 0) (fun N => D.R N ^ (-((d : ℝ) / 2))) ∧
    IsBigOP (fun _ => gaussianField (spectralMeasure volume f)) atTop
      (fun N ω => D.muHat bF (spectralMeasure volume f) βt N ω 0 - μ 0)
      (fun N => D.R N ^ (-((d : ℝ) / 2)) * Real.log (D.R N)) ∧
    ∀ j : Fin (J + 1), j ≠ 0 → IsBigOP (fun _ => gaussianField (spectralMeasure volume f)) atTop
      (fun N ω => D.muHat bF (spectralMeasure volume f) βt N ω j - μ j)
      (fun N => (Real.sqrt (envRate d (γ j) (D.R N)))⁻¹) := by
  exact M.rates_of_clt (thm_unknownbeta_pilot D f μ bF eF ℓ 𝓑 β γ γR M hoff βt hβt hpilot
    (P' := multivariateGaussian 0 ((μ 0 ^ 2 * D.kappa) • (extG (eF β) γ (ℓ β 0))⁻¹)) HasLaw.id).2

end Microergodic
