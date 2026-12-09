import Mathlib
import Microergodic.Families.MaternCorollaries
import Microergodic.Families.MaternRange
import Microergodic.Families.MaternRangeHighDim
import Microergodic.Families.MixturesEstimation
import Microergodic.Families.AnisotropyD4
import Microergodic.Families.GeneralizedCauchyEstimation
import Microergodic.Theorem4.PilotLemmas

/-!
# Family corollaries for an arbitrary continuous design
(paper: Theorem `thm:clt`, Corollaries `cor:matern`, `cor:materbeta`, `cor:materall`, `cor:families`;
appendix `cor:familiesfull`; Lemmas `lem:pilot`, `lem:ratiopilot`)

The witnesses of `Families.MaternContinuous`/`Families.BracketBasis` use one concrete design (bump taper on the unit ball, `L = 2`, `K₀ = 1`,
`R_N = N + 1`). Every field of `ContModelPaper` other than the design conditions depends only on the basis `D.b`, so:

* `ContDesign.Admissible D`: the paper's conditions on the design (`L, K₀ > 0`, `R_N > 0`, `R_N → ∞`, `χ ∈ C_c^∞`,
  `χ̂ ≢ 0`); `ContModelPaper.ofAdmissible`: the model from the design-independent facts (`AssC2`, `AssAB`, evenness,
  regularity of `f`, exponents) for **any** admissible design; `ContModelPaper.redesign`, `ContModelD.redesign`:
  transport of a model to any admissible design with the same basis.
* `_design` versions (any admissible `D` with the family's basis, `ChiCube D` where the explicit constant needs it):
  `cor_matern_matern_design`, `cor_materbeta_matern_design` (MWCor), `cor_materall_model_design`,
  `cor_materall_clt_design` (FAMMatern), `cor_materall_range_design` (FAMMaternRange), `cor_materall_range2_design`
  (FAM2MaternRange), `cor_families_mixture_clt_design` (FAM2Mixture), `cor_families_aniso_clt_design`,
  `cor_families_aniso_range_design` (FAM2Aniso), `cor_families_aniso_explicit_design` (FAM3Aniso),
  `cor_families_gc_clt_design` (GCFFamily). Rates are in terms of the design's cutoff `R_N`.
* `ContModelPaper.lem_pilot_model`, `ContModelPaper.lem_ratiopilot_model`: Lemmas `lem:pilot` and `lem:ratiopilot`
  with no hypotheses under `ContModelPaper` only (Assumptions `ass:A`–`ass:C` at the true `β`; no family, no
  Assumption `ass:D`). The basis enters through `B₀(k)` in the pilot's mean (`logVarExpansion`/`logVarRatio`).
-/

open MeasureTheory GaussianLean Metric Real Filter ProbabilityTheory Matrix
open scoped Topology

namespace Microergodic

set_option linter.unusedSectionVars false

/-- **The paper's conditions on a continuous design.** -/
structure ContDesign.Admissible {d J : ℕ} (D : ContDesign d J) : Prop where
  L_pos : 0 < D.L
  K0_pos : 0 < D.K₀
  R_pos : ∀ N, 0 < D.R N
  R_tendsto : Tendsto D.R atTop atTop
  chi_smooth : ContDiff ℝ (⊤ : ℕ∞) D.χ
  chi_compact : HasCompactSupport D.χ
  chi_ne : ∃ η, D.A η ≠ 0

section General

variable {d J : ℕ} {D : ContDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ}
  {e : Fin (J + 1) → Freq d → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}

/-- **`ContModelPaper` for any admissible design**, from the design-independent facts. -/
theorem ContModelPaper.ofAdmissible (hD : D.Admissible) (hd : 0 < d) (hC : AssC2 D.b e β γ γR)
    (hAB : AssAB f D.b μ β γR) (heven : ∀ ω, f (-ω) = f ω) (hf : DifferentiableOn ℝ f {ω : Freq d | 1 < ‖ω‖})
    (hβd : (d : ℝ) < 2 * β) (hγ0 : γ 0 = 0) (hγm : StrictMono γ) (hγle : ∀ j, γ j ≤ d / 2)
    (hγR : (d : ℝ) / 2 < γR) : ContModelPaper D f μ e β γ γR where
  L_pos := hD.L_pos
  K0_pos := hD.K0_pos
  R_pos := hD.R_pos
  R_tendsto := hD.R_tendsto
  chi_smooth := hD.chi_smooth
  chi_compact := hD.chi_compact
  chi_ne := hD.chi_ne
  basis := hC.toAssC
  density := hAB
  f_even := heven
  basis_C2 := hC
  f_diff := hf
  d_pos := hd
  two_beta := hβd
  gamma_zero := hγ0
  gamma_mono := hγm
  gamma_le := hγle
  gammaR := hγR

/-- **Change of design**: a model transports to any admissible design with the same basis. -/
theorem ContModelPaper.redesign (M : ContModelPaper D f μ e β γ γR) {D' : ContDesign d J} (hD' : D'.Admissible)
    (hb : D'.b = D.b) : ContModelPaper D' f μ e β γ γR :=
  ContModelPaper.ofAdmissible hD' M.d_pos (by rw [hb]; exact M.basis_C2) (by rw [hb]; exact M.density)
    M.f_even M.f_diff M.two_beta M.gamma_zero M.gamma_mono M.gamma_le M.gammaR

/-- **Change of design** for the model of Theorem `thm:unknownbeta`. -/
theorem ContModelD.redesign {bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {𝓑 : Set ℝ}
    (M : ContModelD D f μ bF eF ℓ 𝓑 β γ γR) {D' : ContDesign d J} (hD' : D'.Admissible) (hb : D'.b = D.b) :
    ContModelD D' f μ bF eF ℓ 𝓑 β γ γR where
  model := M.model.redesign hD' hb
  assD := M.assD
  compat := M.compat.trans hb.symm

/-- **Lemma `lem:pilot` under `ContModelPaper` only** (isotropic `e₀`): `β̃ - β = U_N + V_N`,
`U_N = O_P(R_N^{-d/2})`, `|V_N| ≤ C R_N^{-m}`, for `0 < m ≤ min(2, γ_{J+1}, γ_j (j ≥ 1))`. -/
theorem ContModelPaper.lem_pilot_model (M : ContModelPaper D f μ e β γ γR)
    [IsFiniteMeasure (spectralMeasure volume f)]
    (hiso : ∃ c₀, ∀ y ∈ sphere (0 : Freq d) 1, e 0 y = c₀) {m : ℝ} (hm0 : 0 < m) (hm2 : m ≤ 2) (hmR : m ≤ γR)
    (hmj : ∀ j, j ≠ 0 → m ≤ γ j) :
    ∃ (U : ℕ → (Freq d → ℝ) → ℝ) (V : ℕ → ℝ),
      (∀ N ω, D.pilotLP (spectralMeasure volume f) N ω - β = U N ω + V N) ∧
      IsBigOP (fun _ => gaussianField (spectralMeasure volume f)) atTop U (fun N => D.R N ^ (-((d : ℝ) / 2))) ∧
      ∃ C, ∀ᶠ N in atTop, |V N| ≤ C * D.R N ^ (-m) :=
  M.lem_pilot M.basis_C2 hm0.le (PilotCore.toFacts M (PilotCoreL.toCore M hm0.le
    ⟨M.arconesBound, M.logVarExpansion M.basis_C2 hiso hm0 hm2 hmR hmj⟩))

/-- **Lemma `lem:ratiopilot` under `ContModelPaper` only**: `β̃ - β = U_N + V_N`, `U_N = O_P(R_N^{-d/2})`,
`|V_N| ≤ C R_N^{-m}`, for `0 < m ≤ min(2, γ_{J+1}, γ_j (j ≥ 1))`. -/
theorem ContModelPaper.lem_ratiopilot_model (M : ContModelPaper D f μ e β γ γR)
    [IsFiniteMeasure (spectralMeasure volume f)] {m : ℝ} (hm0 : 0 < m) (hm2 : m ≤ 2) (hmR : m ≤ γR)
    (hmj : ∀ j, j ≠ 0 → m ≤ γ j) :
    ∃ (U : ℕ → (Freq d → ℝ) → ℝ) (V : ℕ → ℝ),
      (∀ N ω, D.pilotRatio (spectralMeasure volume f) N ω - β = U N ω + V N) ∧
      IsBigOP (fun _ => gaussianField (spectralMeasure volume f)) atTop U (fun N => D.R N ^ (-((d : ℝ) / 2))) ∧
      ∃ C, ∀ᶠ N in atTop, |V N| ≤ C * D.R N ^ (-m) :=
  M.lem_ratiopilot M.basis_C2 hm0.le (RatioPilotCore.toFacts M (RatioPilotCoreL.toCore M hm0.le
    ⟨M.arconesBound, M.logVarRatio M.basis_C2 hm0 hm2 hmR hmj⟩))

end General

/-! ### Matérn, `d = 4` (Corollaries `cor:matern`, `cor:materbeta`) -/

/-- **Corollary `cor:matern` for the Matérn field, any admissible design** with `supp χ` in a cube of side `L`. -/
theorem cor_matern_matern_design {A C0 α2 ν : ℝ} (hA : 0 < A) (hC : 0 < C0) (hα : 0 < α2) (hν : 0 < ν)
    (D : ContDesign 4 1) (hD : D.Admissible) (hcube : ChiCube D) (hb : D.b = mBasis A 1 (ν + 2))
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 (16 * π ^ 2 * (∫ x, D.χ x ^ 4) /
      ((ν + 2) ^ 2 * (∫ x, D.χ x ^ 2) ^ 2)).toNNReal) P') :
    haveI := matern_isFinite hA hC hα hν
    contG (mDir (d := 4) 1) (mGamma 1) = 1 ∧ D.kappa = kappaChi D.χ D.L ∧
    Tendsto (fun N => gramDiag (D.K N) D.a 1 / Real.log (D.R N)) atTop (𝓝 (π ^ 2 * (D.L / (2 * π)) ^ 4)) ∧
    TendstoInDistribution
      (fun N ω => √(Real.log (D.R N)) *
        (A - D.est (spectralMeasure volume (mDensity C0 α2 (ν + 2))) N ω 1 /
          ((ν + 2) * D.est (spectralMeasure volume (mDensity C0 α2 (ν + 2))) N ω 0) - α2))
      atTop Z (fun _ => gaussianField (spectralMeasure volume (mDensity C0 α2 (ν + 2)))) P' :=
  haveI := matern_isFinite hA hC hα hν
  cor_matern_explicit ((matern_contModelPaper_d4 hA hC hα hν).redesign hD hb) (by simp [mGamma]) hcube
    (fun _ _ => rfl) (matern_mu1 C0 α2 A (ν + 2)) hZ

/-- **Corollary `cor:materbeta` for the Matérn field, any admissible design** with `supp χ` in a cube of side `L`. -/
theorem cor_materbeta_matern_design {A C0 α2 ν : ℝ} (hA : 0 < A) (hC : 0 < C0) (hα : 0 < α2) (hν : 0 < ν)
    (D : ContDesign 4 1) (hD : D.Admissible) (hcube : ChiCube D) (hb : D.b = mBasis A 1 (ν + 2))
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 (16 * π ^ 2 * (∫ x, D.χ x ^ 4) /
      ((ν + 2) ^ 2 * (∫ x, D.χ x ^ 2) ^ 2)).toNNReal) P') :
    haveI := matern_isFinite hA hC hα hν
    TendstoInDistribution
      (fun N ω => √(Real.log (D.R N)) *
        (A - D.muHat (mFam A 1) (spectralMeasure volume (mDensity C0 α2 (ν + 2)))
            (D.pilotLP (spectralMeasure volume (mDensity C0 α2 (ν + 2)))) N ω 1 /
          (D.betaHat (mFam A 1) (spectralMeasure volume (mDensity C0 α2 (ν + 2)))
              (D.pilotLP (spectralMeasure volume (mDensity C0 α2 (ν + 2)))) N ω *
            D.muHat (mFam A 1) (spectralMeasure volume (mDensity C0 α2 (ν + 2)))
              (D.pilotLP (spectralMeasure volume (mDensity C0 α2 (ν + 2)))) N ω 0)
          - α2))
      atTop Z (fun _ => gaussianField (spectralMeasure volume (mDensity C0 α2 (ν + 2)))) P' :=
  haveI := matern_isFinite hA hC hα hν
  cor_materbeta_explicit
    ((matern_contModelD (d := 4) (J := 1) (by norm_num) (by norm_num) (by norm_num) hA hC hα
      (by push_cast; linarith)).redesign hD hb)
    (mFam_measOffB A) ⟨1, fun _ _ => rfl⟩ (by simp [mGamma]) hcube
    (fun _ _ => rfl) (matern_mu1 C0 α2 A (ν + 2)) hZ

/-! ### Matérn, every dimension (Corollary `cor:materall`) -/

section Materall

variable {d : ℕ} {ν : ℝ}

/-- **Corollary `cor:materall`, model, any admissible design** with the basis `(α_b² + |ω|²)^{-β-j}`. -/
theorem cor_materall_model_design (hd : 0 < d) (hν : 0 < ν) (θ : MatParam) {αb2 : ℝ} (hA : 0 < αb2)
    (D : ContDesign d (d / 4)) (hD : D.Admissible) (hb : D.b = mBasis αb2 (d / 4) (ν + d / 2)) :
    ContModelPaper D ((maternFam d ν).f θ)
      (mMu (maternCnu d ν * θ.φ ν) (θ.α ^ 2) αb2 (ν + d / 2) (d / 4)) (mDir (d / 4)) (ν + d / 2)
      (mGamma (d / 4)) (mGammaR (d / 4)) :=
  (cor_materall_model hd hν θ hA).redesign hD hb

/-- **Corollary `cor:materall`, CLT, any admissible design.** -/
theorem cor_materall_clt_design (hd : 0 < d) (hν : 0 < ν) (θ : MatParam) {αb2 : ℝ} (hA : 0 < αb2)
    (D : ContDesign d (d / 4)) (hD : D.Admissible) (hb : D.b = mBasis αb2 (d / 4) (ν + d / 2))
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → EuclideanSpace ℝ (Fin (d / 4 + 1))}
    (hY : HasLaw Y (multivariateGaussian 0
      (((mMu (maternCnu d ν * θ.φ ν) (θ.α ^ 2) αb2 (ν + d / 2) (d / 4)) 0 ^ 2 * D.kappa) •
        (contG (mDir (d := d) (d / 4)) (mGamma (d / 4)))⁻¹)) P') :
    haveI := maternFam_isFinite (d := d) hν θ
    (contG (mDir (d := d) (d / 4)) (mGamma (d / 4))).PosDef ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) D.a)
        (WithLp.toLp 2 (D.est (spectralMeasure (volume : Measure (Freq d)) ((maternFam d ν).f θ)) N ω) -
          WithLp.toLp 2 (mMu (maternCnu d ν * θ.φ ν) (θ.α ^ 2) αb2 (ν + d / 2) (d / 4))))
      atTop Y (fun _ => gaussianField (spectralMeasure (volume : Measure (Freq d)) ((maternFam d ν).f θ))) P' := by
  have := maternFam_isFinite (d := d) hν θ
  exact thm_clt_full2 _ _ _ _ _ _ _ (cor_materall_model_design hd hν θ hA D hD hb) hY

/-- **Corollary `cor:materall` (2), `5 ≤ d ≤ 7`, any admissible design**: the range estimator, rate
`R_N^{-(d/2-2)}`. -/
theorem cor_materall_range_design (hd5 : 5 ≤ d) (hd7 : d ≤ 7) (hν : 0 < ν) (θ : MatParam) {αb2 : ℝ}
    (hA : 0 < αb2) (D : ContDesign d 1) (hD : D.Admissible) (hb : D.b = mBasis αb2 1 (ν + d / 2))
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 (D.kappa *
      (contG (mDir (d := d) 1) (mGamma 1))⁻¹ 1 1 / (ν + d / 2) ^ 2).toNNReal) P') :
    haveI := maternFam_isFinite (d := d) hν θ
    TendstoInDistribution
      (fun N ω => √(gramDiag (D.K N) D.a 1) *
        (αb2 - D.est (spectralMeasure volume ((maternFam d ν).f θ)) N ω 1 /
          ((ν + d / 2) * D.est (spectralMeasure volume ((maternFam d ν).f θ)) N ω 0) - θ.α ^ 2))
      atTop Z (fun _ => gaussianField (spectralMeasure volume ((maternFam d ν).f θ))) P' ∧
    ∃ c > 0, Tendsto (fun N => (D.R N)⁻¹ ^ ((d : ℝ) - 4) * gramDiag (D.K N) D.a 1) atTop (𝓝 c) := by
  have := maternFam_isFinite (d := d) hν θ
  have hC : 0 < maternCnu d ν * θ.φ ν := mul_pos (maternCnu_pos d hν) (θ.φ_pos ν)
  have hβd : (d : ℝ) < 2 * (ν + d / 2) := by linarith
  have M := (matern_contModelPaper (J := 1) (d := d) (β := ν + d / 2) (by omega) (by omega) (by omega) hA hC
    (pow_pos θ.α_pos 2) hβd).redesign hD hb
  rw [← maternFam_f] at M
  have hd : (4 : ℝ) < d := by exact_mod_cast (show 4 < d by omega)
  obtain ⟨h1, h2, h3⟩ := M.range_interior (by simp [mGamma]) hd (matern_mu1 _ _ _ _) hZ
  exact ⟨h1, _, h3, h2⟩

/-- **Corollary `cor:materall` (2), every `d > 4`, any admissible design**: the range estimator, rate
`R_N^{-(d/2-2)}`. -/
theorem cor_materall_range2_design {J : ℕ} (hJ : 4 * (J + 1) ≤ d) (hJ' : d < 4 * (J + 2)) (hd4 : 4 < d)
    (hν : 0 < ν) (θ : MatParam) {αb2 : ℝ} (hA : 0 < αb2) (D : ContDesign d (J + 1)) (hD : D.Admissible)
    (hb : D.b = mBasis αb2 (J + 1) (ν + d / 2))
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 (D.kappa *
      (contG (mDir (d := d) (J + 1)) (mGamma (J + 1)))⁻¹ 1 1 / (ν + d / 2) ^ 2).toNNReal) P') :
    haveI := maternFam_isFinite (d := d) hν θ
    TendstoInDistribution
      (fun N ω => √(gramDiag (D.K N) D.a 1) *
        (αb2 - D.est (spectralMeasure volume ((maternFam d ν).f θ)) N ω 1 /
          ((ν + d / 2) * D.est (spectralMeasure volume ((maternFam d ν).f θ)) N ω 0) - θ.α ^ 2))
      atTop Z (fun _ => gaussianField (spectralMeasure volume ((maternFam d ν).f θ))) P' ∧
    ∃ c > 0, Tendsto (fun N => (D.R N)⁻¹ ^ ((d : ℝ) - 4) * gramDiag (D.K N) D.a 1) atTop (𝓝 c) := by
  have := maternFam_isFinite (d := d) hν θ
  have hC : 0 < maternCnu d ν * θ.φ ν := mul_pos (maternCnu_pos d hν) (θ.φ_pos ν)
  have hβd : (d : ℝ) < 2 * (ν + d / 2) := by linarith
  have M := (matern_contModelPaper (J := J + 1) (d := d) (β := ν + d / 2) (by omega) hJ hJ' hA hC
    (pow_pos θ.α_pos 2) hβd).redesign hD hb
  rw [← maternFam_f] at M
  have hd : (4 : ℝ) < d := by exact_mod_cast hd4
  obtain ⟨h1, h2, h3⟩ := M.range_interior2 (by simp [mGamma]) hd (matern_mu1' _ _ _ _ J) hZ
  exact ⟨h1, _, h3, h2⟩

end Materall

/-! ### Rates of the isotropic diagonal for a general design -/

lemma vol_ball_pos (d : ℕ) : 0 < volume.real (ball (0 : Freq d) 1) :=
  ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne

/-- The two isotropic rates of `D_{N,jj}` (`R_N^{d-2γ_j}` and `log R_N`) with positive constants, for any model with
`e_j = e_0` on the sphere. -/
theorem ContModelPaper.iso_rates {d J : ℕ} {D : ContDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ}
    {e : Fin (J + 1) → Freq d → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : ContModelPaper D f μ e β γ γR)
    (hiso : ∀ j, ∀ y ∈ sphere (0 : Freq d) 1, e j y = e 0 y) :
    (∀ j, γ j < d / 2 → ∃ c > 0, Tendsto (fun N =>
      gramDiag (D.K N) D.a j / (D.R N) ^ ((d : ℝ) - 2 * γ j)) atTop (𝓝 c)) ∧
    (∀ j, γ j = d / 2 → ∃ c > 0, Tendsto (fun N =>
      gramDiag (D.K N) D.a j / Real.log (D.R N)) atTop (𝓝 c)) := by
  have hv := vol_ball_pos d
  have hd' : (0 : ℝ) < d := by exact_mod_cast M.d_pos
  have hL := M.L_pos
  refine ⟨fun j hj => ⟨_, ?_, M.gramDiag_iso_interior M.basis_C2 hj (hiso j)⟩,
    fun j hj => ⟨_, ?_, M.gramDiag_iso_boundary M.basis_C2 hj (hiso j)⟩⟩
  · have : 0 < (d : ℝ) - 2 * γ j := by linarith
    positivity
  · positivity

/-! ### Other families (`cor:familiesfull`) -/

section Mixture

variable {L d : ℕ} {ν : Fin (L + 1) → ℝ}

/-- **Corollary `cor:familiesfull` (2), estimation, any admissible design** (bracket basis). -/
theorem cor_families_mixture_clt_design (hν : ∀ l, 0 < ν l) (h0 : ∀ l, ν 0 ≤ ν l) (hd : 0 < d)
    (θ : MixParam L) (D : ContDesign d (mixFam d ν).J) (hD : D.Admissible)
    (hb : D.b = brkBasis (mixFam d ν).β (mixGam d ν))
    [IsFiniteMeasure (spectralMeasure volume ((mixFam d ν).f θ))]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → EuclideanSpace ℝ (Fin ((mixFam d ν).J + 1))}
    (hY : HasLaw Y (multivariateGaussian 0 ((mixJet d ν θ 0 ^ 2 * D.kappa) •
        (contG (mDir (d := d) (mixFam d ν).J) (mixGam d ν))⁻¹)) P') :
    (contG (mDir (d := d) (mixFam d ν).J) (mixGam d ν)).PosDef ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) D.a)
        (WithLp.toLp 2 (D.est (spectralMeasure volume ((mixFam d ν).f θ)) N ω) -
          WithLp.toLp 2 (fun j : Fin ((mixFam d ν).J + 1) => mixJet d ν θ j)))
      atTop Y (fun _ => gaussianField (spectralMeasure volume ((mixFam d ν).f θ))) P' ∧
    (∀ j, mixGam d ν j < d / 2 → ∃ c > 0, Tendsto (fun N =>
      gramDiag (D.K N) D.a j / (D.R N) ^ ((d : ℝ) - 2 * mixGam d ν j)) atTop (𝓝 c)) ∧
    (∀ j, mixGam d ν j = d / 2 → ∃ c > 0, Tendsto (fun N =>
      gramDiag (D.K N) D.a j / Real.log (D.R N)) atTop (𝓝 c)) := by
  have M := (mix_contModelPaper hν h0 hd θ).redesign hD hb
  obtain ⟨h1, h2⟩ := thm_clt_full2 _ _ _ _ _ _ _ M hY
  exact ⟨h1, h2, M.iso_rates fun _ _ _ => rfl⟩

end Mixture

section Aniso

variable {d : ℕ} {ν : ℝ}

/-- **Corollary `cor:familiesfull` (3), known shape: Theorem `thm:clt`, any admissible design.** -/
theorem cor_families_aniso_clt_design {J : ℕ} (hd : 0 < d) (hJ : 4 * J ≤ d) (hJ' : d < 4 * (J + 1))
    (hν : 0 < ν) (θ : AnisoParam d) {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) {s : ℝ} (hs : 0 < s)
    (hshape : θ.Aᵀ * θ.A = s • (Bᵀ * B)) {αb2 : ℝ} (hA : 0 < αb2)
    (D : ContDesign d J) (hD : D.Admissible) (hb : D.b = aBasis (bEquiv B hB) αb2 J (ν + d / 2))
    [IsFiniteMeasure (spectralMeasure volume ((anisoFam d ν).f θ))]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 1))}
    (hY : HasLaw Y (multivariateGaussian 0
      ((mMu (maternCnu d ν * θ.φ * s ^ (-(ν + d / 2))) (θ.α ^ 2 / s) αb2 (ν + d / 2) J 0 ^ 2 * D.kappa) •
        (contG (aDir (bEquiv B hB) J (ν + d / 2)) (mGamma J))⁻¹)) P') :
    (contG (aDir (bEquiv B hB) J (ν + d / 2)) (mGamma J)).PosDef ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) D.a)
        (WithLp.toLp 2 (D.est (spectralMeasure volume ((anisoFam d ν).f θ)) N ω) -
          WithLp.toLp 2 (mMu (maternCnu d ν * θ.φ * s ^ (-(ν + d / 2))) (θ.α ^ 2 / s) αb2 (ν + d / 2) J)))
      atTop Y (fun _ => gaussianField (spectralMeasure volume ((anisoFam d ν).f θ))) P' :=
  thm_clt_full2 _ _ _ _ _ _ _ ((aniso_contModelPaper hd hJ hJ' hν θ hB hs hshape hA).redesign hD hb) hY

/-- **Known shape, `d > 4`: the range estimator, any admissible design** (rate `R_N^{-(d/2-2)}`). -/
theorem cor_families_aniso_range_design {J : ℕ} (hJ : 4 * (J + 1) ≤ d) (hJ' : d < 4 * (J + 2)) (hd4 : 4 < d)
    (hν : 0 < ν) (θ : AnisoParam d) {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) {s : ℝ} (hs : 0 < s)
    (hshape : θ.Aᵀ * θ.A = s • (Bᵀ * B)) {αb2 : ℝ} (hA : 0 < αb2)
    (D : ContDesign d (J + 1)) (hD : D.Admissible) (hb : D.b = aBasis (bEquiv B hB) αb2 (J + 1) (ν + d / 2))
    [IsFiniteMeasure (spectralMeasure volume ((anisoFam d ν).f θ))]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 (D.kappa *
      (contG (aDir (bEquiv B hB) (J + 1) (ν + d / 2)) (mGamma (J + 1)))⁻¹ 1 1 / (ν + d / 2) ^ 2).toNNReal) P') :
    TendstoInDistribution
      (fun N ω => √(gramDiag (D.K N) D.a 1) *
        (αb2 - D.est (spectralMeasure volume ((anisoFam d ν).f θ)) N ω 1 /
          ((ν + d / 2) * D.est (spectralMeasure volume ((anisoFam d ν).f θ)) N ω 0) - θ.α ^ 2 / s))
      atTop Z (fun _ => gaussianField (spectralMeasure volume ((anisoFam d ν).f θ))) P' ∧
    ∃ c > 0, Tendsto (fun N : ℕ => (D.R N)⁻¹ ^ ((d : ℝ) - 4) * gramDiag (D.K N) D.a 1) atTop (𝓝 c) := by
  have M := (aniso_contModelPaper (J := J + 1) (by omega) hJ hJ' hν θ hB hs hshape hA).redesign hD hb
  have hd : (4 : ℝ) < d := by exact_mod_cast hd4
  obtain ⟨h1, h2, h3⟩ := M.range_interior2 (by simp [mGamma]) hd (matern_mu1' _ _ _ _ J) hZ
  exact ⟨h1, _, h3, h2⟩

/-- **Known shape, `d = 4`, explicit constants of `cor:matern`, any admissible design** with `supp χ` in a cube of
side `L`. -/
theorem cor_families_aniso_explicit_design (hν : 0 < ν) (θ : AnisoParam 4) {B : Matrix (Fin 4) (Fin 4) ℝ}
    (hB : B.det ≠ 0) (hΩ : (Bᵀ * B).det = 1) {s : ℝ} (hs : 0 < s) (hshape : θ.Aᵀ * θ.A = s • (Bᵀ * B))
    {αb2 : ℝ} (hA : 0 < αb2) (D : ContDesign 4 1) (hD : D.Admissible) (hcube : ChiCube D)
    (hb : D.b = aBasis (bEquiv B hB) αb2 1 (ν + 2))
    [IsFiniteMeasure (spectralMeasure volume ((anisoFam 4 ν).f θ))]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 (16 * π ^ 2 * (∫ x, D.χ x ^ 4) /
      ((ν + 2) ^ 2 * (∫ x, D.χ x ^ 2) ^ 2)).toNNReal) P') :
    contG (aDir (bEquiv B hB) 1 (ν + 2)) (mGamma 1) = 1 ∧ D.kappa = kappaChi D.χ D.L ∧
    Tendsto (fun N => gramDiag (D.K N) D.a 1 / Real.log (D.R N)) atTop (𝓝 (π ^ 2 * (D.L / (2 * π)) ^ 4)) ∧
    TendstoInDistribution
      (fun N ω => √(Real.log (D.R N)) *
        (αb2 - D.est (spectralMeasure volume ((anisoFam 4 ν).f θ)) N ω 1 /
          ((ν + 2) * D.est (spectralMeasure volume ((anisoFam 4 ν).f θ)) N ω 0) - θ.α ^ 2 / s))
      atTop Z (fun _ => gaussianField (spectralMeasure volume ((anisoFam 4 ν).f θ))) P' := by
  have M0 := aniso_contModelPaper (d := 4) (J := 1) (by norm_num) (by norm_num) (by norm_num) hν θ hB hs hshape hA
  have h2 : ν + ((4 : ℕ) : ℝ) / 2 = ν + 2 := by norm_num
  rw [h2] at M0
  have M := M0.redesign hD hb
  set f := (anisoFam 4 ν).f θ
  have H : AssC2 D.b (aDir (bEquiv B hB) 1 (ν + 2)) (ν + 2) (mGamma 1) (mGammaR 1) := by
    rw [hb]; exact aBasis_assC2 (by norm_num) _ hA 1 (by linarith)
  have hγ1 : mGamma 1 1 = 2 := by simp [mGamma]
  have hS : sphInt (fun y => dirC (aDir (bEquiv B hB) 1 (ν + 2)) 1 y * dirC (aDir (bEquiv B hB) 1 (ν + 2)) 1 y) =
      (4 : ℕ) * volume.real (ball (0 : Freq 4) 1) := by
    rw [← sphInt_equiv_rpow (by norm_num) (bEquiv B hB) (bEquiv_abs_det hB hΩ), sphInt, sphInt]
    congr 1; funext y
    rw [aDir_dirC_sq _ _ y.2]
    norm_num
  have hDl := M.gramDiag_div_log_of_sphInt H hγ1 hS
  have S := M.smoothingFacts (M.gradFact (M.basisRegular M.basis_C2))
  refine ⟨M.contG_eq_one S hγ1, M.kappa_eq_kappaChi hcube, hDl, ?_⟩
  set v : NNReal := (D.kappa / (ν + 2) ^ 2).toNNReal
  have h1 := (cor_matern_full2 M hγ1 (matern_mu1 _ _ _ _) (P' := gaussianReal 0 v) (Z := id) HasLaw.id).1
  have hgm : ∀ N, AEMeasurable (fun ω => αb2 - D.est (spectralMeasure volume f) N ω 1 /
      ((ν + 2) * D.est (spectralMeasure volume f) N ω 0) - θ.α ^ 2 / s) (gaussianField (spectralMeasure volume f)) := by
    intro N
    have hc : Continuous fun x : EuclideanSpace ℝ (Fin (nK (D.K N))) =>
        (WithLp.toLp 2 (lsPgram (D.K N) (D.w N) D.a D.B0 x.ofLp) : EuclideanSpace ℝ (Fin 2)) :=
      (PiLp.continuous_toLp 2 _).comp ((continuous_lsPgram _ _ _ _).comp (PiLp.continuous_ofLp 2 _))
    have h := ((measurable_rangeEst (ν + 2) αb2).comp_aemeasurable
      (hc.measurable.comp_aemeasurable (M.hasLaw_ξ N).aemeasurable)).sub_const (θ.α ^ 2 / s)
    refine h.congr (Eventually.of_forall fun ω => ?_)
    simp only [Function.comp_apply, ContDesign.est_eq, rangeEst]
  exact tendsto_explicit_of_gramDiag' M hcube hDl hgm h1 hZ

end Aniso

section GC

variable {d : ℕ} {δ βc : ℝ}

/-- **Corollary `cor:familiesfull` (1), estimation, any admissible design** (bracket basis). -/
theorem cor_families_gc_clt_design (hd : 0 < d) (hδ : 0 < δ) (h2 : δ < 2) (hβd : (d : ℝ) < βc) (θ : GCParam)
    (D : ContDesign d (gcFam d δ βc).J) (hD : D.Admissible) (hb : D.b = brkBasis (gcFam d δ βc).β (gcGam d δ βc))
    [IsFiniteMeasure (spectralMeasure volume (gcF d δ βc θ))]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → EuclideanSpace ℝ (Fin ((gcFam d δ βc).J + 1))}
    (hY : HasLaw Y (multivariateGaussian 0 ((gcJet d δ βc θ 0 ^ 2 * D.kappa) •
        (contG (mDir (d := d) (gcFam d δ βc).J) (gcGam d δ βc))⁻¹)) P') :
    (contG (mDir (d := d) (gcFam d δ βc).J) (gcGam d δ βc)).PosDef ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) D.a)
        (WithLp.toLp 2 (D.est (spectralMeasure volume (gcF d δ βc θ)) N ω) -
          WithLp.toLp 2 (fun j : Fin ((gcFam d δ βc).J + 1) => gcJet d δ βc θ j)))
      atTop Y (fun _ => gaussianField (spectralMeasure volume (gcF d δ βc θ))) P' ∧
    (∀ j, gcGam d δ βc j < d / 2 → ∃ c > 0, Tendsto (fun N =>
      gramDiag (D.K N) D.a j / (D.R N) ^ ((d : ℝ) - 2 * gcGam d δ βc j)) atTop (𝓝 c)) ∧
    (∀ j, gcGam d δ βc j = d / 2 → ∃ c > 0, Tendsto (fun N =>
      gramDiag (D.K N) D.a j / Real.log (D.R N)) atTop (𝓝 c)) := by
  have M := (gc_contModelPaper hd hδ h2 hβd θ).redesign hD hb
  obtain ⟨h1, h2'⟩ := thm_clt_full2 _ _ _ _ _ _ _ M hY
  exact ⟨h1, h2', M.iso_rates fun _ _ _ => rfl⟩

end GC

end Microergodic
