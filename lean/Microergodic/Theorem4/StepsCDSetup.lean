import Mathlib
import Microergodic.Theorem4.StepsCDProbability
import GaussianLean.Matrices.GramDeviation
import GaussianLean.Asymptotics.StochasticOrderHelpers

/-!
# Steps (c)–(d) of Proposition `prop:onestep`: algebra, helpers and the common setup
(paper: proof of Proposition `prop:onestep`, (a)–(d))

* the coordinates of the centered gradient `∇^c m_k(θ̃) = (a(k;β̃), ∑_jμ̃_j∂_βB_j(k;β̃)/B_0(k;β̃) + 2μ̃_0 log N)`
  (`gcT_castSucc`, `gcT_last`), of the extended regressors and of `D^e`;
* `resT_eq`: `Z_k - m_k(θ) = ψ_k(β̃) e_k` ("`Z_k = Z⁰_kψ_k(β̃)`");
* `qT_eq`: the Taylor remainder `q_k = ∑_jμ_j{B_j(β) - B_j(β̃) + δβ ∂_βB_j(β̃)}/B_0(β̃) + δβ∑_jδμ_j∂_βB_j(β̃)/B_0(β̃)`;
* helpers on `o_P`, `O_P` of real sequences and `ℓ²` norms over `𝒦_N`.

The helpers on `o_P`, `O_P`, `ℓ²` norms and rates are general and live in `GaussianLean/Asymptotics/StochasticOrderHelpers.lean`, `GaussianLean/Matrices/GramDeviation.lean`.
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean Finset Metric Asymptotics
open scoped Real Topology ENNReal

namespace Microergodic

set_option linter.unusedSectionVars false

/-! ### The coordinates -/

variable {d J : ℕ}

namespace ContDesign

variable (D : ContDesign d J) (bF : ℝ → Fin (J + 1) → Freq d → ℝ) (μs : Measure (Freq d)) [IsFiniteMeasure μs]
  (βt : ℕ → (Freq d → ℝ) → ℝ) (β : ℝ) (μ : Fin (J + 1) → ℝ)

lemma centerMat_mulVec_apply (c : ℝ) (v : Fin (J + 2) → ℝ) (m : Fin (J + 2)) :
    (centerMat (0 : Fin (J + 2)) (Fin.last _) c *ᵥ v) m =
      v m + Function.update (0 : Fin (J + 2) → ℝ) (Fin.last _) (c * v 0) m := by
  rw [centerMat, add_mulVec, one_mulVec, single_mulVec, Pi.add_apply]

lemma gcT_castSucc (N : ℕ) (ω : Freq d → ℝ) (k : Fin d → ℤ) (i : Fin (J + 1)) :
    D.gcT bF μs βt N ω k i.castSucc = D.ab bF (βt N ω) k i := by
  rw [gcT, Qc, centerMat_mulVec_apply, Function.update_of_ne (Fin.castSucc_lt_last i).ne]
  simp [gT, gradM]

lemma gcT_last (N : ℕ) (ω : Freq d → ℝ) (k : Fin d → ℤ) :
    D.gcT bF μs βt N ω k (Fin.last _) =
      ∑ j, D.muAt bF μs (βt N ω) N ω j * D.dBb bF (βt N ω) j k / D.Bb bF (βt N ω) 0 k +
        2 * D.muAt bF μs (βt N ω) N ω 0 * Real.log (D.R N) * D.ab bF (βt N ω) k 0 := by
  rw [gcT, Qc, centerMat_mulVec_apply, Function.update_self]
  have h0 : D.gT bF μs βt N ω k 0 = D.ab bF (βt N ω) k 0 := by
    have : (0 : Fin (J + 2)) = (0 : Fin (J + 1)).castSucc := rfl
    rw [this]; simp [gT, gradM]
  rw [h0]
  simp [gT, gradM]

lemma aE_castSucc (lam : ℕ → (Fin d → ℤ) → ℝ) (N : ℕ) (k : Fin d → ℤ) (i : Fin (J + 1)) :
    D.aE lam N k i.castSucc = D.a k i := by simp [aE]

lemma aE_last (lam : ℕ → (Fin d → ℤ) → ℝ) (N : ℕ) (k : Fin d → ℤ) :
    D.aE lam N k (Fin.last _) = lam N k := by simp [aE]

lemma gramDiag_aE_castSucc (lam : ℕ → (Fin d → ℤ) → ℝ) (N : ℕ) (i : Fin (J + 1)) :
    gramDiag (D.K N) (D.aE lam N) i.castSucc = gramDiag (D.K N) D.a i := by
  simp [gramDiag, aE_castSucc]

lemma gramDiag_aE_last (lam : ℕ → (Fin d → ℤ) → ℝ) (N : ℕ) :
    gramDiag (D.K N) (D.aE lam N) (Fin.last _) = ∑ k ∈ D.K N, lam N k ^ 2 := by
  simp [gramDiag, aE_last]

lemma snoc_sub_snoc (u v : Fin (J + 1) → ℝ) (a b : ℝ) :
    (Fin.snoc (α := fun _ => ℝ) u a - Fin.snoc (α := fun _ => ℝ) v b : Fin (J + 2) → ℝ) =
      Fin.snoc (α := fun _ => ℝ) (u - v) (a - b) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

lemma snoc_dot_snoc (u v : Fin (J + 1) → ℝ) (a b : ℝ) :
    Fin.snoc (α := fun _ => ℝ) u a ⬝ᵥ Fin.snoc (α := fun _ => ℝ) v b = u ⬝ᵥ v + a * b := by
  simp [dotProduct, Fin.sum_univ_castSucc]

/-- `q_k` in terms of the Taylor remainders of `B_j` and the pilot error `δμ`. -/
lemma qT_eq (N : ℕ) (ω : Freq d → ℝ) (k : Fin d → ℤ) :
    D.qT bF μs βt β μ N ω k =
      ∑ j, μ j * ((D.Bb bF β j k - D.Bb bF (βt N ω) j k + (βt N ω - β) * D.dBb bF (βt N ω) j k) /
        D.Bb bF (βt N ω) 0 k) +
      (βt N ω - β) * ∑ j, (D.muAt bF μs (βt N ω) N ω j - μ j) *
        (D.dBb bF (βt N ω) j k / D.Bb bF (βt N ω) 0 k) := by
  rw [qT, thetaT, gT, gradM, snoc_sub_snoc, snoc_dot_snoc]
  simp only [dotProduct, Pi.sub_apply, ab]
  rw [mul_sum, sum_mul]
  simp only [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  ring

/-- `ℓ_N = 1 + log(1 + R_N)`. -/
noncomputable def LN (N : ℕ) : ℝ := 1 + Real.log (1 + D.R N)

/-- `T_m = (D^e_{N,mm})^{1/2}`. -/
noncomputable def Td (lam : ℕ → (Fin d → ℤ) → ℝ) (N : ℕ) (m : Fin (J + 2)) : ℝ :=
  √(gramDiag (D.K N) (D.aE lam N) m)

/-- `c_N = (ρ_N √#𝒦_N ℓ_N)⁻¹`, `ρ_N = N^{-d/4}(log N)^{-3/2}`. -/
noncomputable def cN (N : ℕ) : ℝ := (pilotRate d (D.R N) * √((D.K N).card : ℝ) * D.LN N)⁻¹

/-- `U_N = ∑_j D_{N,jj}^{1/2}|μ̃_j - μ_j|`. -/
noncomputable def Uδ (N : ℕ) (ω : Freq d → ℝ) : ℝ :=
  ∑ j, √(gramDiag (D.K N) D.a j) * |D.muAt bF μs (βt N ω) N ω j - μ j|

lemma Uδ_nonneg (N : ℕ) (ω : Freq d → ℝ) : 0 ≤ D.Uδ bF μs βt μ N ω :=
  sum_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)

lemma Td_castSucc (lam : ℕ → (Fin d → ℤ) → ℝ) (N : ℕ) (i : Fin (J + 1)) :
    D.Td lam N i.castSucc = √(gramDiag (D.K N) D.a i) := by
  rw [Td, gramDiag_aE_castSucc]

lemma Td_last (lam : ℕ → (Fin d → ℤ) → ℝ) (N : ℕ) :
    D.Td lam N (Fin.last _) = √(∑ k ∈ D.K N, lam N k ^ 2) := by
  rw [Td, gramDiag_aE_last]

lemma Td_nonneg (lam : ℕ → (Fin d → ℤ) → ℝ) (N : ℕ) (m : Fin (J + 2)) : 0 ≤ D.Td lam N m :=
  Real.sqrt_nonneg _

/-- `δμ_j D^{1/2}_{jj} ≤ U_N`. -/
lemma sqrt_mul_abs_le_Uδ (N : ℕ) (ω : Freq d → ℝ) (j : Fin (J + 1)) :
    √(gramDiag (D.K N) D.a j) * |D.muAt bF μs (βt N ω) N ω j - μ j| ≤ D.Uδ bF μs βt μ N ω :=
  single_le_sum (f := fun j => √(gramDiag (D.K N) D.a j) * |D.muAt bF μs (βt N ω) N ω j - μ j|)
    (fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) (mem_univ j)

end ContDesign

/-! ### Rates -/

/-- `ρ(R)² R^{d/2}(log R)³ = 1`. -/
lemma pilotRate_sq_mul {d R : ℝ} (hR : 1 < R) : pilotRate d R ^ 2 * R ^ (d / 2) * Real.log R ^ 3 = 1 := by
  have hR0 : 0 < R := by linarith
  have hl : 0 < Real.log R := Real.log_pos hR
  unfold pilotRate
  rw [mul_pow, ← Real.rpow_mul_natCast hR0.le, ← Real.rpow_mul_natCast hl.le]
  have e1 : R ^ (-(d / 4) * ((2 : ℕ) : ℝ)) * R ^ (d / 2) = 1 := by
    rw [← Real.rpow_add hR0]; norm_num; ring_nf; simp
  have e2 : Real.log R ^ (-(3 / 2 : ℝ) * ((2 : ℕ) : ℝ)) * Real.log R ^ 3 = 1 := by
    rw [← Real.rpow_natCast (Real.log R) 3, ← Real.rpow_add hl]; norm_num
  calc R ^ (-(d / 4) * ((2 : ℕ) : ℝ)) * Real.log R ^ (-(3 / 2 : ℝ) * ((2 : ℕ) : ℝ)) * R ^ (d / 2) *
        Real.log R ^ 3 = (R ^ (-(d / 4) * ((2 : ℕ) : ℝ)) * R ^ (d / 2)) *
          (Real.log R ^ (-(3 / 2 : ℝ) * ((2 : ℕ) : ℝ)) * Real.log R ^ 3) := by ring
    _ = 1 := by rw [e1, e2, one_mul]

/-- `ρ(R) R^{d/2} = R^{d/4}(log R)^{-3/2}`. -/
lemma pilotRate_mul_rpow {d R : ℝ} (hR : 1 < R) :
    pilotRate d R * R ^ (d / 2) = R ^ (d / 4) * Real.log R ^ (-(3 / 2 : ℝ)) := by
  have hR0 : 0 < R := by linarith
  unfold pilotRate
  have e : R ^ (-(d / 4)) * R ^ (d / 2) = R ^ (d / 4) := by rw [← Real.rpow_add hR0]; ring_nf
  calc R ^ (-(d / 4)) * Real.log R ^ (-(3 / 2 : ℝ)) * R ^ (d / 2) =
      (R ^ (-(d / 4)) * R ^ (d / 2)) * Real.log R ^ (-(3 / 2 : ℝ)) := by ring
    _ = _ := by rw [e]

/-! ### The common setup of steps (c)–(d) -/

/-- **The setup**: the deterministic radius `ε_N` of the pilot step, the constants, the slopes of the coefficient
jets, the rates and the good `N` (see `ContModelD.os_setup`). -/
structure OSSetup (D : ContDesign d J) (f : Freq d → ℝ) [IsFiniteMeasure (spectralMeasure volume f)]
    (bF : ℝ → Fin (J + 1) → Freq d → ℝ) (β : ℝ) (μ : Fin (J + 1) → ℝ) (γ : Fin (J + 1) → ℝ)
    (βt : ℕ → (Freq d → ℝ) → ℝ) where
  ε : ℕ → ℝ
  C : ℝ
  B : ℝ
  Ck : ℝ
  C5 : ℝ
  φ1 : Fin (J + 1) → (Fin d → ℤ) → ℝ
  g1 : Fin (J + 1) → (Fin d → ℤ) → ℝ
  lam1 : (Fin d → ℤ) → ℝ
  ψ1 : (Fin d → ℤ) → ℝ
  hC : 0 ≤ C
  hB : 0 ≤ B
  hCk : 0 ≤ Ck
  hε0 : ∀ N, 0 ≤ ε N
  hA : Tendsto (fun N => gaussianField (spectralMeasure volume f) {ω | |βt N ω - β| ≤ ε N}ᶜ) atTop (𝓝 0)
  hεL : ∀ n : ℕ, Tendsto (fun N => ε N * D.LN N ^ n) atTop (𝓝 0)
  hρL : ∀ n : ℕ, Tendsto (fun N => pilotRate d (D.R N) * D.LN N ^ n) atTop (𝓝 0)
  hερ : Tendsto (fun N => ε N / pilotRate d (D.R N)) atTop (𝓝 0)
  hC5 : ∀ᶠ N in atTop, pilotRate d (D.R N) ^ 2 * √((D.K N).card : ℝ) * D.LN N ^ 3 ≤ C5
  good : ∀ᶠ N in atTop, 1 ≤ D.LN N ∧ 0 ≤ Real.log (D.R N) ∧ Real.log (D.R N) ≤ D.LN N ∧
    0 < pilotRate d (D.R N) ∧ 0 < ((D.K N).card : ℝ) ∧ (∀ m, 0 < D.Td (D.lamC bF β μ) N m) ∧
    ((D.K N).card : ℝ) ≤ Ck * D.Td (D.lamC bF β μ) N (Fin.last _) ^ 2 ∧
    (∀ i, ∑ k ∈ D.K N, ((1 + ‖freqPt D.L k‖) ^ (-γ i)) ^ 2 ≤ B * D.Td (D.lamC bF β μ) N i.castSucc ^ 2) ∧
    ∀ b, |b - β| ≤ ε N → ∀ k ∈ D.K N, CoefBounds D bF β μ γ b k (D.LN N) C φ1 g1 lam1 ψ1
  hU : IsLittleOP (fun _ => gaussianField (spectralMeasure volume f)) atTop
    (fun N ω => D.cN N * D.Uδ bF (spectralMeasure volume f) βt μ N ω) 1

namespace ContModelD

variable {D : ContDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ}
  {𝓑 : Set ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : ContModelD D f μ bF eF ℓ 𝓑 β γ γR)
include M

variable [IsFiniteMeasure (spectralMeasure volume f)]

/-- `Z_k - m_k(θ) = ψ_k(β̃)e_k`, `ψ_k(β') = B_0(k)/B_0(k;β')`. -/
lemma resT_eq (βt : ℕ → (Freq d → ℝ) → ℝ) (N : ℕ) (ω : Freq d → ℝ) (k : Fin d → ℤ) :
    D.resT bF (spectralMeasure volume f) βt β μ N ω k =
      D.B0 k / D.Bb bF (βt N ω) 0 k * D.eZ (spectralMeasure volume f) μ k ω := by
  have hB0 := (M.model.B0_pos k).ne'
  simp only [ContDesign.resT, ContDesign.eZ, dotProduct, ContDesign.a, M.Bb_true]
  have e1 : ∀ j, μ j * D.B j k / D.Bb bF (βt N ω) 0 k = D.B0 k / D.Bb bF (βt N ω) 0 k * (D.B j k / D.B 0 k * μ j) :=
    fun j => by simp only [ContDesign.B0] at hB0 ⊢; field_simp
  rw [sum_congr rfl fun j _ => e1 j, ← mul_sum, mul_sub]
  congr 1
  simp only [ContDesign.B0] at hB0 ⊢
  field_simp
/-- **The setup of steps (c)–(d)** under `ContModelD` and the pilot rate. -/
theorem os_setup {βt : ℕ → (Freq d → ℝ) → ℝ}
    (hpil : IsLittleOP (fun _ => gaussianField (spectralMeasure volume f)) atTop (fun N ω => βt N ω - β)
      (fun N => pilotRate d (D.R N))) : Nonempty (OSSetup D f bF β μ γ βt) := by
  have hd : 0 < d := M.model.d_pos
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hR := M.model.R_tendsto
  have S := M.model.smoothingFacts (M.model.gradFact (M.model.basisRegular M.assC2))
  have G := M.model.gramSetup S
  obtain ⟨ε, hε0, hlog, hε2, hPε, -, hεo⟩ :=
    pilot_eps_le_two (P := fun _ => gaussianField (spectralMeasure volume f)) hdR hR hpil
  obtain ⟨ε₀, hε₀, C, hC0, φ1, g1, lam1, ψ1, hjets⟩ := M.coef_jets
  obtain ⟨B, hB0, hB⟩ := M.envelope S
  obtain ⟨cK, hcK, hcard⟩ := M.card_K_lower
  obtain ⟨CK, hCK0, hcardle⟩ := M.model.card_K_le
  obtain ⟨cβ, hcβ, hdiag⟩ := M.diag_lower
  have hlogR : Tendsto (fun N => Real.log (D.R N)) atTop atTop := Real.tendsto_log_atTop.comp hR
  -- rates
  have hεL : ∀ n : ℕ, Tendsto (fun N => ε N * D.LN N ^ n) atTop (𝓝 0) :=
    tendsto_mul_LN_pow hR (Eventually.of_forall hε0) fun n => by
      have := hlog n; simpa only [Real.rpow_natCast] using this
  have hρ0 : ∀ᶠ N in atTop, 0 < pilotRate d (D.R N) := by
    filter_upwards [hR.eventually_gt_atTop 1] with N hN; exact pilotRate_pos hN
  have hρL : ∀ n : ℕ, Tendsto (fun N => pilotRate d (D.R N) * D.LN N ^ n) atTop (𝓝 0) :=
    tendsto_mul_LN_pow hR (hρ0.mono fun N h => h.le) fun n => by
      have := (pilotRate_mul_log_tendsto hdR n).comp hR
      simpa only [Function.comp_def, Real.rpow_natCast] using this
  have hερ : Tendsto (fun N => ε N / pilotRate d (D.R N)) atTop (𝓝 0) := hεo.tendsto_div_nhds_zero
  have hC5 : ∀ᶠ N in atTop, pilotRate d (D.R N) ^ 2 * √((D.K N).card : ℝ) * D.LN N ^ 3 ≤ 27 * √CK := by
    filter_upwards [hR.eventually_ge_atTop (Real.exp 1), hR.eventually_gt_atTop 1] with N hRe hR1
    have hR0 : 0 ≤ D.R N := by linarith
    have hL := one_add_log_le_three_log hRe
    have hL0 : 0 ≤ D.LN N := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + D.R N by linarith); simp only [ContDesign.LN]; linarith
    have hl0 : 0 ≤ Real.log (D.R N) := Real.log_nonneg hR1.le
    have hK : √((D.K N).card : ℝ) ≤ √CK * D.R N ^ ((d : ℝ) / 2) := by
      rw [← sqrt_pow_eq_rpow hR0, ← Real.sqrt_mul hCK0]; exact Real.sqrt_le_sqrt (hcardle N)
    have hid := pilotRate_sq_mul (d := (d : ℝ)) hR1
    calc pilotRate d (D.R N) ^ 2 * √((D.K N).card : ℝ) * D.LN N ^ 3
        ≤ pilotRate d (D.R N) ^ 2 * (√CK * D.R N ^ ((d : ℝ) / 2)) * (3 * Real.log (D.R N)) ^ 3 := by
          gcongr; exact hL
      _ = 27 * √CK * (pilotRate d (D.R N) ^ 2 * D.R N ^ ((d : ℝ) / 2) * Real.log (D.R N) ^ 3) := by ring
      _ = 27 * √CK := by rw [hid, mul_one]
  -- `c_N → 0`
  have hc0 : ∀ᶠ N in atTop, 0 ≤ D.cN N := by
    filter_upwards [hρ0] with N h
    exact inv_nonneg.2 (mul_nonneg (mul_nonneg h.le (Real.sqrt_nonneg _))
      (by have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + D.R N by linarith [M.model.R_pos N])
          simp only [ContDesign.LN]; linarith))
  have hc : Tendsto D.cN atTop (𝓝 0) := by
    have h1 := ((isLittleO_log_rpow_rpow_atTop (3 / 2 : ℝ) (by positivity : (0 : ℝ) < d / 4)).tendsto_div_nhds_zero).comp hR
    have h2 := h1.const_mul (√cK)⁻¹
    rw [mul_zero] at h2
    refine squeeze_zero' hc0 ?_ h2
    filter_upwards [hR.eventually_gt_atTop 1, hcard] with N hR1 hcN
    have hR0 : 0 < D.R N := by linarith
    have hl : 0 < Real.log (D.R N) := Real.log_pos hR1
    have hρ := pilotRate_pos (d := (d : ℝ)) hR1
    have hL1 : 1 ≤ D.LN N := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + D.R N by linarith); simp only [ContDesign.LN]; linarith
    have hK : √cK * D.R N ^ ((d : ℝ) / 2) ≤ √((D.K N).card : ℝ) := by
      rw [← sqrt_pow_eq_rpow hR0.le, ← Real.sqrt_mul hcK.le]; exact Real.sqrt_le_sqrt hcN
    have hid := pilotRate_mul_rpow (d := (d : ℝ)) hR1
    have hpos : 0 < pilotRate d (D.R N) * (√cK * D.R N ^ ((d : ℝ) / 2)) := by positivity
    simp only [ContDesign.cN, Function.comp_apply]
    calc (pilotRate d (D.R N) * √((D.K N).card : ℝ) * D.LN N)⁻¹
        ≤ (pilotRate d (D.R N) * (√cK * D.R N ^ ((d : ℝ) / 2)))⁻¹ := by
          refine inv_anti₀ hpos ?_
          calc pilotRate d (D.R N) * (√cK * D.R N ^ ((d : ℝ) / 2))
              ≤ pilotRate d (D.R N) * √((D.K N).card : ℝ) := mul_le_mul_of_nonneg_left hK hρ.le
            _ ≤ pilotRate d (D.R N) * √((D.K N).card : ℝ) * D.LN N :=
                le_mul_of_one_le_right (by positivity) hL1
      _ = (√cK)⁻¹ * (Real.log (D.R N) ^ (3 / 2 : ℝ) / D.R N ^ ((d : ℝ) / 4)) := by
          rw [show pilotRate d (D.R N) * (√cK * D.R N ^ ((d : ℝ) / 2)) =
            √cK * (pilotRate d (D.R N) * D.R N ^ ((d : ℝ) / 2)) by ring, hid, Real.rpow_neg hl.le]
          have : 0 < D.R N ^ ((d : ℝ) / 4) := Real.rpow_pos_of_pos hR0 _
          have : 0 < Real.log (D.R N) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hl _
          have : 0 < √cK := Real.sqrt_pos.2 hcK
          field_simp
  have hcp : (fun N => D.cN N * √((D.K N).card : ℝ) * (1 + Real.log (1 + D.R N))) =O[atTop]
      fun N => (pilotRate d (D.R N))⁻¹ := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [hρ0, hcard, hR.eventually_gt_atTop 0] with N hρN hcN hR0
    have hK0 : 0 < ((D.K N).card : ℝ) := lt_of_lt_of_le (mul_pos hcK (pow_pos hR0 d)) hcN
    have hL : 0 < D.LN N := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + D.R N by linarith); simp only [ContDesign.LN]; linarith
    have hs : 0 < √((D.K N).card : ℝ) := Real.sqrt_pos.2 hK0
    have e : D.cN N * √((D.K N).card : ℝ) * (1 + Real.log (1 + D.R N)) = (pilotRate d (D.R N))⁻¹ := by
      simp only [ContDesign.cN, ContDesign.LN] at hL ⊢
      field_simp
    rw [e, one_mul]
  have hvec := M.sqrtD_muAt_sub_isLittleOP hpil hc0 hc hcp
  have hU : IsLittleOP (fun _ => gaussianField (spectralMeasure volume f)) atTop
      (fun N ω => D.cN N * D.Uδ bF (spectralMeasure volume f) βt μ N ω) 1 := by
    refine hvec.of_norm_le (J + 1) ?_
    filter_upwards [hc0] with N hcN ω
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hcN (D.Uδ_nonneg _ _ _ _ _ _)), ContDesign.Uδ, mul_sum]
    calc ∑ j, D.cN N * (√(gramDiag (D.K N) D.a j) *
          |D.muAt bF (spectralMeasure volume f) (βt N ω) N ω j - μ j|) ≤ ∑ _j : Fin (J + 1),
          ‖(WithLp.toLp 2 (D.cN N • (sqrtD (D.K N) D.a *ᵥ (D.muAt bF (spectralMeasure volume f) (βt N ω) N ω - μ)))
            : EuclideanSpace ℝ (Fin (J + 1)))‖ := by
          refine sum_le_sum fun j _ => ?_
          refine le_trans (le_of_eq ?_) (PiLp.norm_apply_le _ j)
          simp only [Pi.smul_apply, smul_eq_mul, sqrtD, mulVec_diagonal, Pi.sub_apply, Real.norm_eq_abs]
          rw [abs_mul, abs_mul, abs_of_nonneg hcN, abs_of_nonneg (Real.sqrt_nonneg _)]
      _ = (J + 1) * _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  -- the good `N`
  have hεL1 : ∀ᶠ N in atTop, ε N * D.LN N ≤ 1 := by
    have := (hεL 1).eventually (Iic_mem_nhds one_pos); simpa using this
  have hε : Tendsto ε atTop (𝓝 0) := by simpa using hεL 0
  refine ⟨⟨ε, C, B, CK / cβ, 27 * √CK, φ1, g1, lam1, ψ1, hC0, hB0, div_nonneg hCK0 hcβ.le, hε0, ?_, hεL, hρL,
    hερ, hC5, ?_, hU⟩⟩
  · refine hPε.congr fun N => ?_
    congr 1; ext ω; simp [not_le]
  filter_upwards [hR.eventually_gt_atTop 1, hρ0, hcard, eventually_all.2 fun i => (G.diag_tendsto i).eventually_gt_atTop 0,
    hdiag, hB, hε.eventually (Iio_mem_nhds hε₀), hε2, hεL1] with N hR1 hρN hcN hDi hdN hBN hεN hε2N hεL1N
  have hR0 : 0 < D.R N := by linarith
  have hlR := Real.log_nonneg hR1.le
  have hlogle : Real.log (D.R N) ≤ Real.log (1 + D.R N) := Real.log_le_log hR0 (by linarith)
  have hL1 : 1 ≤ D.LN N := by simp only [ContDesign.LN]; linarith
  have hK0 : 0 < ((D.K N).card : ℝ) := lt_of_lt_of_le (mul_pos hcK (pow_pos hR0 d)) hcN
  have hlam : 0 < ∑ k ∈ D.K N, D.lamC bF β μ N k ^ 2 := lt_of_lt_of_le (mul_pos hcβ (pow_pos hR0 d)) hdN
  refine ⟨hL1, hlR, by simp only [ContDesign.LN]; linarith, hρN, hK0, fun m => ?_, ?_, fun i => ?_, ?_⟩
  · refine Fin.lastCases ?_ (fun i => ?_) m
    · rw [ContDesign.Td_last]; exact Real.sqrt_pos.2 hlam
    · rw [ContDesign.Td_castSucc]; exact Real.sqrt_pos.2 (hDi i)
  · rw [ContDesign.Td_last, Real.sq_sqrt hlam.le, div_mul_eq_mul_div, le_div_iff₀ hcβ]
    calc ((D.K N).card : ℝ) * cβ ≤ CK * D.R N ^ d * cβ := mul_le_mul_of_nonneg_right (hcardle N) hcβ.le
      _ = CK * (cβ * D.R N ^ d) := by ring
      _ ≤ CK * ∑ k ∈ D.K N, D.lamC bF β μ N k ^ 2 := mul_le_mul_of_nonneg_left hdN hCK0
  · have hg : 0 ≤ gramDiag (D.K N) D.a i := sum_nonneg fun _ _ => sq_nonneg _
    rw [ContDesign.Td_castSucc]
    refine le_trans ?_ (le_of_eq (congrArg (B * ·) (Real.sq_sqrt hg).symm))
    refine le_trans (sum_le_sum fun k hk => ?_) (hBN i)
    have hk0 : 0 < ‖freqPt D.L k‖ := lt_of_lt_of_le M.model.K0_pos (M.model.mem_K hk)
    rw [rpow_neg_sq (by positivity)]
    exact Real.rpow_le_rpow_of_nonpos hk0 (by linarith) (by linarith [M.model.gamma_nonneg i])
  · intro b hb k hk
    obtain ⟨-, -, hkR⟩ := (mem_freqSet M.model.L_pos).1 hk
    have hx : 1 + Real.log (1 + ‖freqPt D.L k‖) ≤ D.LN N := by
      have := Real.log_le_log (by positivity) (show 1 + ‖freqPt D.L k‖ ≤ 1 + D.R N by linarith)
      simp only [ContDesign.LN]; linarith
    refine hjets b (lt_of_le_of_lt hb hεN) k (D.LN N) hx ?_ ?_
    · calc D.LN N * |b - β| ≤ D.LN N * ε N := mul_le_mul_of_nonneg_left hb (by linarith)
        _ = ε N * D.LN N := by ring
        _ ≤ 1 := hεL1N
    · calc (1 + ‖freqPt D.L k‖) ^ (2 * |b - β|) ≤ (1 + D.R N) ^ (2 * |b - β|) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
        _ ≤ (1 + D.R N) ^ (2 * ε N) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ ≤ 2 := hε2N
end ContModelD

end Microergodic
