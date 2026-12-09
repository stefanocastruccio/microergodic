import Mathlib
import Microergodic.Theorem4.Linearization
import Microergodic.Theorem4.Envelope
import Microergodic.Theorem4.PilotDesignFacts

/-!
# Proposition `prop:onestep`: the field `recenter` from `linearization` and the rate of `μ̃_0`
(paper: proof of Proposition `prop:onestep`, "Centered coordinates": "By (b) and the rate of `β̂`
proved below, the last term is `O_P((δβ log N + N^{-d/2}log N)N^{-d/2}log N) = o_P(N^{-d/2})`")

With `u = D^{e1/2}φ = O_P(1)` (from `linearization` and step (e)), `φ_β = β̂ - β` and
`μ̂_0 - μ̃_0 = φ_0 + 2μ̃_0 log N φ_β - (μ̃_0 - μ_0)`,
`√D_{00}·2(μ̂_0 - μ̃_0)(β̂ - β)log N = 2·√(D_{00}/D_{ββ})u_β·{(log N/√D_{00})u_0 + 2μ̃_0(log²N/√D_{ββ})u_β
- log N(μ̃_0 - μ_0)}`. Since `D_{00} = #𝒦_N ≍ N^d` and `D_{ββ} ≥ cN^d` (`ContModelD.diag_lower`), this is `o_P(1)` as
soon as `log N(μ̃_0 - μ_0) = o_P(1)` — the part of step (b) used here (`δμ_0 = O_P(δβ log N + N^{-d/2})`).

* `recenter_of_linearization`: **the field `recenter`** from `linearization`, step (e) and that rate.
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean Finset Asymptotics
open scoped Real Topology

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d J : ℕ}

/-- `log(R_N)^n/√D_N → 0` when `D_N ≥ cR_N^d`, `R_N → ∞`. -/
lemma tendsto_log_pow_div_sqrt {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) (n : ℕ) {c : ℝ} (hc : 0 < c)
    (hd : 0 < d) {Dn : ℕ → ℝ} (hD : ∀ᶠ N in atTop, c * R N ^ d ≤ Dn N) :
    Tendsto (fun N => Real.log (R N) ^ n / √(Dn N)) atTop (𝓝 0) := by
  have hs : (0 : ℝ) < (d : ℝ) / 2 := by positivity
  have hlo := (isLittleO_log_rpow_rpow_atTop (n : ℝ) hs).tendsto_div_nhds_zero.comp hR
  have hlo' := hlo.const_mul (√c)⁻¹
  rw [mul_zero] at hlo'
  refine squeeze_zero_norm' ?_ hlo'
  filter_upwards [hD, hR.eventually_ge_atTop 1] with N hN hR1
  have hR0 : 0 < R N := by linarith
  have hlog : 0 ≤ Real.log (R N) := Real.log_nonneg hR1
  have hpow : R N ^ d = (R N ^ ((d : ℝ) / 2)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul_natCast hR0.le]; congr 1; push_cast; ring
  have hsq : √c * R N ^ ((d : ℝ) / 2) ≤ √(Dn N) := by
    rw [← Real.sqrt_sq (Real.rpow_nonneg hR0.le ((d : ℝ) / 2)), ← Real.sqrt_mul hc.le, ← hpow]
    exact Real.sqrt_le_sqrt hN
  have hpos : 0 < √c * R N ^ ((d : ℝ) / 2) := by
    have := Real.sqrt_pos.2 hc; positivity
  simp only [Function.comp_apply, Real.rpow_natCast, Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity)]
  calc Real.log (R N) ^ n / √(Dn N) ≤ Real.log (R N) ^ n / (√c * R N ^ ((d : ℝ) / 2)) :=
        div_le_div_of_nonneg_left (by positivity) hpos hsq
    _ = (√c)⁻¹ * (Real.log (R N) ^ n / R N ^ ((d : ℝ) / 2)) := by
        rw [mul_comm (√c), ← div_div, div_eq_mul_inv _ (√c)]; ring

namespace ContModelD

variable {D : ContDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ}
  {𝓑 : Set ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : ContModelD D f μ bF eF ℓ 𝓑 β γ γR)
include M

/-- `D^e_{00} = #𝒦_N`. -/
lemma gramDiag_aE_zero (lam : ℕ → (Fin d → ℤ) → ℝ) (N : ℕ) :
    gramDiag (D.K N) (D.aE lam N) 0 = ((D.K N).card : ℝ) := by
  rw [sqrtD_aE_zero, gramDiag]
  simp [M.model.a_zero]
/-- `D^e_{00} ≥ cR_N^d`. -/
lemma D00_lower : ∃ c > 0, ∀ᶠ N in atTop, c * D.R N ^ d ≤ gramDiag (D.K N) (D.aE (D.lamC bF β μ) N) 0 := by
  obtain ⟨c, hc, hN⟩ := M.model.annulus_lower (a := 0) (b := 1) le_rfl one_pos le_rfl
  refine ⟨c, hc, hN.mono fun N h => h.trans ?_⟩
  rw [M.gramDiag_aE_zero]
  exact_mod_cast Finset.card_filter_le _ _
/-- `D^e_{00}/D^e_{ββ}` is bounded: `√D^e_{00} ≤ C√D^e_{ββ}` eventually. -/
lemma sqrt_D00_le : ∃ C, ∀ᶠ N in atTop, √(gramDiag (D.K N) (D.aE (D.lamC bF β μ) N) 0) ≤
    C * √(gramDiag (D.K N) (D.aE (D.lamC bF β μ) N) (Fin.last _)) := by
  obtain ⟨C, hC0, hC⟩ := M.model.card_K_le
  obtain ⟨c, hc, hN⟩ := M.diag_lower
  refine ⟨√(C / c), hN.mono fun N h => ?_⟩
  have hlast : gramDiag (D.K N) (D.aE (D.lamC bF β μ) N) (Fin.last _) = ∑ k ∈ D.K N, D.lamC bF β μ N k ^ 2 := by
    simp [gramDiag, ContDesign.aE]
  rw [M.gramDiag_aE_zero, hlast, ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ((hC N).trans ?_)
  have hR := pow_nonneg (M.model.R_pos N).le d
  calc C * D.R N ^ d = C / c * (c * D.R N ^ d) := by field_simp
    _ ≤ C / c * ∑ k ∈ D.K N, D.lamC bF β μ N k ^ 2 := by gcongr
end ContModelD

/-- **The field `recenter` of `OneStepCore`** (`OneStepCore.recenter`), under `ContModelD`, from `linearization`,
the oracle bound of step (e), and the rate `log N(μ̃_0 - μ_0) = o_P(1)` of step (b). -/
theorem recenter_of_linearization {D : ContDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ}
    {bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {𝓑 : Set ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}
    (M : ContModelD D f μ bF eF ℓ 𝓑 β γ γR) [IsFiniteMeasure (spectralMeasure volume f)]
    {βt : ℕ → (Freq d → ℝ) → ℝ}
    (hlin : IsLittleOP (fun _ => gaussianField (spectralMeasure volume f)) atTop
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.aE (D.lamC bF β μ) N))
        (WithLp.toLp 2 (D.phiC bF (spectralMeasure volume f) βt β μ N ω) -
          (WithLp.toLp 2 (D.estE (spectralMeasure volume f) (D.lamC bF β μ) N ω) -
            WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) μ 0)))) 1)
    (hvO : IsBigOP (fun _ => gaussianField (spectralMeasure volume f)) atTop
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.aE (D.lamC bF β μ) N))
        (WithLp.toLp 2 (D.estE (spectralMeasure volume f) (D.lamC bF β μ) N ω) -
          WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) μ 0))) 1)
    (hmu0 : IsLittleOP (fun _ => gaussianField (spectralMeasure volume f)) atTop
      (fun N ω => Real.log (D.R N) * (D.muAt bF (spectralMeasure volume f) (βt N ω) N ω 0 - μ 0)) 1) :
    IsLittleOP (fun _ => gaussianField (spectralMeasure volume f)) atTop
      (fun N ω => √(gramDiag (D.K N) D.a 0) * (2 * (D.muHat bF (spectralMeasure volume f) βt N ω 0 -
        D.muAt bF (spectralMeasure volume f) (βt N ω) N ω 0) *
          (D.betaHat bF (spectralMeasure volume f) βt N ω - β) * Real.log (D.R N))) 1 := by
  set P := gaussianField (spectralMeasure volume f)
  set μs := spectralMeasure volume f
  set lam := D.lamC bF β μ
  set T := fun N => sqrtD (D.K N) (D.aE lam N)
  set D0 := fun N => gramDiag (D.K N) (D.aE lam N) 0
  set Dβ := fun N => gramDiag (D.K N) (D.aE lam N) (Fin.last _)
  set φ := fun N ω => D.phiC bF μs βt β μ N ω
  -- `u = D^{e1/2}φ = O_P(1)`
  have huO : IsBigOP (fun _ => P) atTop
      (fun N ω => (WithLp.toLp 2 (T N *ᵥ φ N ω) : EuclideanSpace ℝ (Fin (J + 2)))) 1 := by
    have h := hlin.isBigOP.add hvO
    refine h.congr_norm (Eventually.of_forall fun N ω => ?_)
    congr 1
    simp only [T, φ, map_sub, Matrix.toEuclideanCLM_toLp, lam, μs]
    abel
  have hu0 : IsBigOP (fun _ => P) atTop (fun N ω => √(D0 N) * φ N ω 0) 1 :=
    huO.of_norm_le 1 (Eventually.of_forall fun N ω => by
      have h := PiLp.norm_apply_le (WithLp.toLp 2 (T N *ᵥ φ N ω) : EuclideanSpace ℝ (Fin (J + 2))) 0
      rw [one_mul]; refine le_trans (le_of_eq ?_) h
      simp [T, sqrtD, mulVec_diagonal, D0])
  have huβ : IsBigOP (fun _ => P) atTop (fun N ω => √(Dβ N) * φ N ω (Fin.last _)) 1 :=
    huO.of_norm_le 1 (Eventually.of_forall fun N ω => by
      have h := PiLp.norm_apply_le (WithLp.toLp 2 (T N *ᵥ φ N ω) : EuclideanSpace ℝ (Fin (J + 2))) (Fin.last _)
      rw [one_mul]; refine le_trans (le_of_eq ?_) h
      simp [T, sqrtD, mulVec_diagonal, Dβ])
  -- deterministic rates
  have hd : 0 < d := M.model.d_pos
  obtain ⟨c0, hc0, hD0⟩ := M.D00_lower (bF := bF)
  obtain ⟨cβ, hcβ, hDβ⟩ := M.diag_lower
  have hDβ' : ∀ᶠ N in atTop, cβ * D.R N ^ d ≤ Dβ N := hDβ.mono fun N h => by
    simpa [Dβ, gramDiag, ContDesign.aE, lam] using h
  obtain ⟨C, hC⟩ := M.sqrt_D00_le (bF := bF)
  have hr1 := tendsto_log_pow_div_sqrt M.model.R_tendsto 1 hc0 hd hD0
  have hr2 := tendsto_log_pow_div_sqrt M.model.R_tendsto 2 hcβ hd hDβ'
  have hr3 := tendsto_log_pow_div_sqrt M.model.R_tendsto 0 hcβ hd hDβ'
  have hlogpos : ∀ᶠ N in atTop, 0 < Real.log (D.R N) :=
    (Real.tendsto_log_atTop.comp M.model.R_tendsto).eventually_gt_atTop 0
  -- `μ̃_0 - μ_0 = o_P(1)`, `μ̃_0 = O_P(1)`
  have hinvlog : IsBigOP (fun _ => P) atTop (fun N (_ : Freq d → ℝ) => (Real.log (D.R N))⁻¹) 1 := by
    have h : Tendsto (fun N => (Real.log (D.R N))⁻¹) atTop (𝓝 0) :=
      (Real.tendsto_log_atTop.comp M.model.R_tendsto).inv_tendsto_atTop
    exact (isLittleOP_of_isLittleO (f := fun N => (Real.log (D.R N))⁻¹) ((isLittleO_one_iff ℝ).2 h)).isBigOP
  have hδ : IsLittleOP (fun _ => P) atTop
      (fun N ω => D.muAt bF μs (βt N ω) N ω 0 - μ 0) 1 := by
    have h := hinvlog.smul_isLittleOP hmu0
    simp only [mul_one, smul_eq_mul] at h
    refine h.congr_norm ?_
    filter_upwards [hlogpos] with N hN ω
    rw [← mul_assoc, inv_mul_cancel₀ hN.ne', one_mul]
  have hmuO : IsBigOP (fun _ => P) atTop (fun N ω => D.muAt bF μs (βt N ω) N ω 0) 1 := by
    have h := hδ.isBigOP.add (isBigOP_of_isBigO (f := fun _ => μ 0) (isBigO_const_const (μ 0) one_ne_zero atTop)
      (P := fun _ => P))
    simpa using h
  -- the pieces
  have hB1 : IsLittleOP (fun _ => P) atTop
      (fun N ω => (Real.log (D.R N) ^ 1 / √(D0 N)) * (√(D0 N) * φ N ω 0)) (1 * 1) :=
    (isLittleOP_of_isLittleO (f := fun N => Real.log (D.R N) ^ 1 / √(D0 N))
      ((isLittleO_one_iff ℝ).2 hr1)).smul hu0
  have hB2 : IsLittleOP (fun _ => P) atTop
      (fun N ω => D.muAt bF μs (βt N ω) N ω 0 *
        ((Real.log (D.R N) ^ 2 / √(Dβ N)) * (√(Dβ N) * φ N ω (Fin.last _)))) (1 * (1 * 1)) :=
    hmuO.smul_isLittleOP ((isLittleOP_of_isLittleO (f := fun N => Real.log (D.R N) ^ 2 / √(Dβ N))
      ((isLittleO_one_iff ℝ).2 hr2)).smul huβ)
  have hA : IsBigOP (fun _ => P) atTop (fun N ω => √(D0 N) * φ N ω (Fin.last _)) 1 := by
    refine huβ.of_norm_le |C| ?_
    filter_upwards [hC] with N hN ω
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [← mul_assoc]
    gcongr
    exact hN.trans (by gcongr; exact le_abs_self C)
  simp only [mul_one] at hB1 hB2
  have hsum := (hB1.add (hB2.const_smul (2 : ℝ))).sub hmu0
  have hfin := hA.smul_isLittleOP hsum
  simp only [mul_one] at hfin
  refine (hfin.const_smul (2 : ℝ)).congr_norm ?_
  filter_upwards [hD0, hDβ', hlogpos] with N h0 hβ hl ω
  have hR := pow_pos (M.model.R_pos N) d
  have hD0p : 0 < √(D0 N) := Real.sqrt_pos.2 (lt_of_lt_of_le (by positivity) h0)
  have hDβp : 0 < √(Dβ N) := Real.sqrt_pos.2 (lt_of_lt_of_le (by positivity) hβ)
  have hφ0 : φ N ω 0 = D.muHat bF μs βt N ω 0 - μ 0 -
      2 * D.muAt bF μs (βt N ω) N ω 0 * Real.log (D.R N) * (D.betaHat bF μs βt N ω - β) := by
    simp only [φ, ContDesign.phiC]
    rw [show (0 : Fin (J + 2)) = (0 : Fin (J + 1)).castSucc from rfl, Fin.snoc_castSucc]
    simp
  have hφβ : φ N ω (Fin.last _) = D.betaHat bF μs βt N ω - β := by simp [φ, ContDesign.phiC]
  congr 1
  simp only [smul_eq_mul, hφ0, hφβ, pow_one]
  have e : gramDiag (D.K N) D.a 0 = D0 N := (sqrtD_aE_zero D lam N).symm
  rw [e]
  field_simp
  ring
end Microergodic
