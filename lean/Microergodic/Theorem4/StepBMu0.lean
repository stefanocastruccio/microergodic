import Mathlib
import Microergodic.Theorem4.StepBDeterministic
import Microergodic.Theorem4.PilotStep
import Microergodic.Theorem4.ReducedSteps
import GaussianLean.Asymptotics.StochasticOrderHelpers
import GaussianLean.Matrices.GramDeviation

/-!
# Step (b) of Proposition `prop:onestep`: the field `mu0` of `OneStepCoreM`
(paper: proof of Proposition `prop:onestep`, (b) "Size of the pilot error in `μ`":
"`δμ_0 = O_P(δβ log N + N^{-d/2})`"; "since `μ̃` uses the random `β̃` … the stochastic part of these bounds needs
uniformity in `β'`")

We prove the crude uniform-in-`β'` bound of (b), `c_N D_N^{1/2}(μ̃(β̃) - μ) = o_P(1)` for deterministic `c_N → 0`
with `c_N√#𝒦_N log N = O(N^{d/4}(log N)^{3/2})` (`ContModelD.sqrtD_muAt_sub_isLittleOP`), and from it
`log N(μ̃_0 - μ_0) = o_P(1)` (`ContModelD.mu0_of_pilot`), from the pilot rate alone, under `ContModelD`.
Consequently `OneStepReductionM` reduces to `OneStepLinReduction` (steps (c)–(d) only;
`OneStepLinReduction.toReductionM`, `thm_unknownbeta_O`, `thm_unknownbeta_O_ratio`).
With `T = D_N^{1/2}` (the diagonal of the Gram matrix of `a(k) = a(k;β)`), `G'(β') = T⁻¹H(β')T⁻¹` with
`H(β') = ∑_k a(k;β')a(k;β')ᵀ`, and `e_k(β') = |X_k|²/B_0(k;β') - a(k;β')ᵀμ`, on `{G'(β̃) invertible}`
`T(μ̃(β̃) - μ) = G'(β̃)⁻¹T⁻¹∑_k e_k(β̃)a(k;β̃)` (`sqrtD_lsq_sub_eq`), and:

* **uniform Gram**: on `{|δβ| ≤ ε_N}` (pilot step, `Theorem4.PilotStep`), `|G'(β̃)_{ij} - G_{N,ij}| ≤ Kε_N(1+log(1+R_N))B`
  (`ab_perturb`, Cauchy–Schwarz and `∑_k|k|^{-2γ_i} ≤ BD_{N,ii}`), so `G'(β̃) → G` in probability, `G ≻ 0` the limit of
  Lemma `lem:G`, and `G'(β̃)⁻¹ = O_P(1)`;
* **the oracle**: `T⁻¹∑_k e_k(β)a(k) = G_N T(μ̂ - μ) = O_P(1)` (Theorem `thm:clt`);
* **uniform fluctuation**: on `{|δβ| ≤ ε_N}`,
  `|a_i(k;β̃)e_k(β̃) - a_i(k)e_k(β)| ≤ Kε_N(1+log(1+R_N))|k|^{-γ_i}(Z⁰_k + ∑_j|μ_j|)`, `Z⁰_k = |X_k|²/B_0(k)`,
  and `W_N = N^{-d/2}∑_i D_{N,ii}^{-1/2}∑_k|k|^{-γ_i}(Z⁰_k + ∑_j|μ_j|) = O_P(1)` by Markov (`E Z⁰_k ≤ C`,
  `integral_normSq_X`), the crude bound of (b) ("these bounds are crude but sufficient");
* hence `c_N T(μ̃ - μ) = G'(β̃)⁻¹{c_N O_P(1) + O_P(c_N ε_N log N √#𝒦_N)} = o_P(1)`; since
  `D_{N,00} = #𝒦_N ≥ cR_N^d`, `c_N = log N/√#𝒦_N` gives `log N(μ̃_0 - μ_0) = (c_N T(μ̃ - μ))_0 = o_P(1)`.

The generic helpers (`isLittleOP_of_le_on`, `isBigOP_of_integral_le`, `norm_toLp_le_sum_abs`, `conjGram_apply`) live in `GaussianLean/Asymptotics/StochasticOrderHelpers.lean`, `GaussianLean/Matrices/GramDeviation.lean`.
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean Finset Metric Asymptotics
open scoped Real Topology ENNReal

namespace Microergodic

set_option linter.unusedSectionVars false

/-- **The normalized least-squares identity**: with `T = D^{1/2}` the diagonal for `a` and `G' = T⁻¹H'T⁻¹`,
`H' = ∑_k a'(k)a'(k)ᵀ`, on `{G' invertible}`, `T(H'⁻¹∑_k y_k a'(k) - μ) = G'⁻¹T⁻¹∑_k (y_k - a'(k)ᵀμ)a'(k)`. -/
theorem sqrtD_lsq_sub_eq {ι : Type*} {p : ℕ} (K : Finset ι) (a a' : ι → Fin p → ℝ) (y : ι → ℝ) (μ : Fin p → ℝ)
    (hD : ∀ j, 0 < gramDiag K a j) (h : IsUnit (invSqrtD K a * gramOn K a' * invSqrtD K a).det) :
    sqrtD K a *ᵥ ((gramOn K a')⁻¹ *ᵥ ∑ k ∈ K, y k • a' k - μ) =
      (invSqrtD K a * gramOn K a' * invSqrtD K a)⁻¹ *ᵥ (invSqrtD K a *ᵥ ∑ k ∈ K, (y k - a' k ⬝ᵥ μ) • a' k) := by
  have hH : IsUnit (gramOn K a').det := isUnit_det_of_conj _ _ h
  have e1 : μ = (gramOn K a')⁻¹ *ᵥ (gramOn K a' *ᵥ μ) := by
    rw [mulVec_mulVec, nonsing_inv_mul _ hH, one_mulVec]
  have e2 : (gramOn K a')⁻¹ *ᵥ ∑ k ∈ K, y k • a' k - μ =
      (gramOn K a')⁻¹ *ᵥ ∑ k ∈ K, (y k - a' k ⬝ᵥ μ) • a' k := by
    conv_lhs => rw [e1]
    rw [← mulVec_sub, gramOn_mulVec, ← Finset.sum_sub_distrib]
    congr 1
    exact sum_congr rfl fun k _ => (sub_smul _ _ _).symm
  rw [e2]
  exact sqrtD_inv_mulVec _ _ _ (sqrtD_mul_invSqrtD _ _ hD) (invSqrtD_mul_sqrtD _ _ hD) hH _

variable {d J : ℕ}

/-! ### The mean of `|X_k|²` -/

namespace ContModelPaper

variable {D : ContDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : ContModelPaper D f μ e β γ γR)
include M

variable [IsFiniteMeasure (spectralMeasure volume f)]

/-- `|X_k|²` is integrable. -/
lemma integrable_normSq_X (k : Fin d → ℤ) :
    Integrable (fun ω => ‖D.X (spectralMeasure volume f) k ω‖ ^ 2) (gaussianField (spectralMeasure volume f)) :=
  (memLp_normSq_fieldIntegralC (spectralMeasure volume f) volume
    (integrable_coeffWeight M.chi_integrable (freqPt D.L k))).integrable one_le_two
/-- **`E|X_k|² = v_k = ∫ f(ω)|χ̂(ω - k)|²dω`**. -/
lemma integral_normSq_X (k : Fin d → ℤ) :
    ∫ ω, ‖D.X (spectralMeasure volume f) k ω‖ ^ 2 ∂(gaussianField (spectralMeasure volume f)) =
      locVar f D.A (freqPt D.L k) := by
  have h := meanSq_fourierCoeff_density M.f_int M.f_nonneg M.f_even M.chi_integrable (freqPt D.L k)
  unfold ContDesign.X
  rw [h, locVar]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [ContDesign.A, taperFT_eq_paperFT]
end ContModelPaper

/-! ### Cauchy–Schwarz with the envelope -/

lemma rpow_neg_sq {x γ : ℝ} (hx : 0 ≤ x) : (x ^ (-γ)) ^ 2 = x ^ (-(2 * γ)) := by
  have := sq_mul_rpow_neg (C := 1) (γ := γ) hx
  simpa using this

/-- `∑_k |k|^{-γ} ≤ √#K √(∑_k |k|^{-2γ})`. -/
lemma sum_rpow_le_sqrt_card {ι : Type*} (s : Finset ι) (x : ι → ℝ) (hx : ∀ k, 0 ≤ x k) (γ : ℝ) :
    ∑ k ∈ s, x k ^ (-γ) ≤ √(s.card : ℝ) * √(∑ k ∈ s, x k ^ (-(2 * γ))) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt s (fun _ => (1 : ℝ)) (fun k => x k ^ (-γ))
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
  refine h.trans (le_of_eq ?_)
  congr 2
  exact sum_congr rfl fun k _ => rpow_neg_sq (hx k)

/-- `∑_k |k|^{-γ_i}|k|^{-γ_j} ≤ √(∑_k|k|^{-2γ_i}) √(∑_k|k|^{-2γ_j})`. -/
lemma sum_rpow_mul_le_sqrt {ι : Type*} (s : Finset ι) (x : ι → ℝ) (hx : ∀ k, 0 ≤ x k) (γ γ' : ℝ) :
    ∑ k ∈ s, x k ^ (-γ) * x k ^ (-γ') ≤
      √(∑ k ∈ s, x k ^ (-(2 * γ))) * √(∑ k ∈ s, x k ^ (-(2 * γ'))) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt s (fun k => x k ^ (-γ)) (fun k => x k ^ (-γ'))
  refine h.trans (le_of_eq ?_)
  congr 2 <;> exact sum_congr rfl fun k _ => rpow_neg_sq (hx k)

namespace ContModelD

variable {D : ContDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ}
  {𝓑 : Set ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : ContModelD D f μ bF eF ℓ 𝓑 β γ γR)
include M

/-- `|a_j(k)| ≤ C` and the mean `E Z⁰_k = v_k/B_0(k) ≤ C_Z` on `𝒦_N`. -/
lemma meanZ_le : ∃ CZ, ∀ N, ∀ k ∈ D.K N, locVar f D.A (freqPt D.L k) / D.B0 k ≤ CZ := by
  obtain ⟨ε₀, hε₀, K, hK0, hpert⟩ := M.ab_perturb
  obtain ⟨C3, hC3⟩ := M.model.C3
  have hγR : 0 < γR := by have := M.model.gammaR; have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  refine ⟨(∑ j, |μ j|) * K + |C3| * D.K₀ ^ (-γR), fun N k hk => ?_⟩
  have hkK : D.K₀ ≤ ‖freqPt D.L k‖ := ((mem_freqSet M.model.L_pos).1 hk).2.1
  have hk0 : 0 < ‖freqPt D.L k‖ := lt_of_lt_of_le M.model.K0_pos hkK
  have hx1 : 1 ≤ 1 + ‖freqPt D.L k‖ := by linarith
  obtain ⟨-, ha, -⟩ := hpert β (mem_ball_self hε₀) k (by simp) (by simp)
  have ha' : ∀ j, |D.a k j| ≤ K := fun j => (ha j).trans (mul_le_of_le_one_right hK0
    (Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith [M.model.gamma_nonneg j])))
  have hB := (M.model.B0_pos k)
  have e : locVar f D.A (freqPt D.L k) / D.B0 k =
      ∑ j, μ j * D.a k j + locVar (f - ∑ j, μ j • D.b j) D.A (freqPt D.L k) / D.B0 k := by
    rw [M.model.locVar_decomp, add_div, Finset.sum_div]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    simp only [ContDesign.a, ContDesign.B0, ContDesign.B]; ring
  rw [e]
  have h1 : ∑ j, μ j * D.a k j ≤ (∑ j, |μ j|) * K := by
    rw [Finset.sum_mul]
    refine sum_le_sum fun j _ => ?_
    calc μ j * D.a k j ≤ |μ j * D.a k j| := le_abs_self _
      _ = |μ j| * |D.a k j| := abs_mul _ _
      _ ≤ |μ j| * K := mul_le_mul_of_nonneg_left (ha' j) (abs_nonneg _)
  have h2 : locVar (f - ∑ j, μ j • D.b j) D.A (freqPt D.L k) / D.B0 k ≤ |C3| * D.K₀ ^ (-γR) := by
    refine (le_abs_self _).trans ((hC3 k hkK).trans ?_)
    exact mul_le_mul (le_abs_self _) (Real.rpow_le_rpow_of_nonpos M.model.K0_pos hkK (by linarith))
      (Real.rpow_nonneg hk0.le _) (abs_nonneg _)
  linarith
/-- **The envelope**: `∑_{k ∈ 𝒦_N}|k|^{-2γ_i} ≤ B D_{N,ii}` eventually (Lemma `lem:noconc`). -/
lemma envelope (S : ContSmoothingFacts D f μ (eF β) γ γR) : ∃ B ≥ 0, ∀ᶠ N in atTop, ∀ i,
    ∑ k ∈ D.K N, ‖freqPt D.L k‖ ^ (-(2 * γ i)) ≤ B * gramDiag (D.K N) D.a i := by
  have G := M.model.gramSetup S
  have h : ∀ i, ∃ B ≥ 0, ∀ᶠ N in atTop,
      ∑ k ∈ D.K N, ‖freqPt D.L k‖ ^ (-(2 * γ i)) ≤ B * gramDiag (D.K N) D.a i := by
    intro i
    obtain ⟨C, hC0, hC⟩ := sum_rpow_freqSet_le M.model.d_pos M.model.L_pos M.model.K0_pos
      (M.model.gamma_nonneg i) (by linarith [M.model.gamma_le i])
    obtain ⟨c, hc, hD⟩ := G.diag_envRate i
    refine ⟨C / c, by positivity, ?_⟩
    filter_upwards [hD, M.model.R_tendsto.eventually_ge_atTop D.K₀,
      M.model.R_tendsto.eventually_ge_atTop (Real.exp 1)] with N hN h1 h2
    refine (hC _ h1 h2).trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    have hKN : D.K N = freqSet d D.L D.K₀ (D.R N) := rfl
    rw [hKN]
    nlinarith [mul_le_mul_of_nonneg_left hN hC0]
  choose B hB0 hB using h
  refine ⟨∑ i, B i, sum_nonneg fun i _ => hB0 i, ?_⟩
  filter_upwards [eventually_all.2 hB] with N hN i
  refine (hN i).trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _))
  exact single_le_sum (f := B) (fun j _ => hB0 j) (mem_univ i)
/-- `#𝒦_N ≥ cR_N^d`. -/
lemma card_K_lower : ∃ c > 0, ∀ᶠ N in atTop, c * D.R N ^ d ≤ ((D.K N).card : ℝ) := by
  obtain ⟨c, hc, hN⟩ := M.model.annulus_lower (a := 0) (b := 1) le_rfl one_pos le_rfl
  exact ⟨c, hc, hN.mono fun N h => h.trans (by exact_mod_cast Finset.card_filter_le _ _)⟩
/-- `D_{N,00} = #𝒦_N`. -/
lemma gramDiag_a_zero (N : ℕ) : gramDiag (D.K N) D.a 0 = ((D.K N).card : ℝ) := by
  simp [gramDiag, M.model.a_zero]
/-- **`ab_perturb` on `𝒦_N`**: for `|b - β| < ε₀`, `(1+R_N)^{2|b-β|} ≤ 2`, `|b - β|ℓ_N ≤ 1`, `ℓ_N = 1+log(1+R_N)`,
and `k ∈ 𝒦_N`, the bounds hold with `|k|^{-γ_i}` and `|b-β|ℓ_N`. -/
lemma perturb_K : ∃ ε₀ > 0, ∃ K ≥ 0, ∀ N, ∀ b, |b - β| < ε₀ → (1 + D.R N) ^ (2 * |b - β|) ≤ 2 →
    |b - β| * (1 + Real.log (1 + D.R N)) ≤ 1 → ∀ k ∈ D.K N,
    0 < D.Bb bF b 0 k ∧ (∀ i, |D.a k i| ≤ K) ∧
    (∀ i, |D.ab bF b k i * (D.B0 k / D.Bb bF b 0 k) - D.a k i| ≤
      K * (|b - β| * (1 + Real.log (1 + D.R N))) * ‖freqPt D.L k‖ ^ (-γ i)) ∧
    (∀ i j, |D.ab bF b k i * D.ab bF b k j - D.a k i * D.a k j| ≤
      K * (|b - β| * (1 + Real.log (1 + D.R N))) * (‖freqPt D.L k‖ ^ (-γ i) * ‖freqPt D.L k‖ ^ (-γ j))) ∧
    (∀ i j, |D.ab bF b k i * D.ab bF b k j - D.a k i * D.a k j| ≤
      K * (|b - β| * (1 + Real.log (1 + D.R N))) * ‖freqPt D.L k‖ ^ (-γ i)) := by
  obtain ⟨ε₀, hε₀, K, hK0, hpert⟩ := M.ab_perturb
  refine ⟨ε₀, hε₀, K, hK0, fun N b hb hx2 hpL k hk => ?_⟩
  obtain ⟨-, hkK, hkR⟩ := (mem_freqSet M.model.L_pos).1 hk
  have hk0 : 0 < ‖freqPt D.L k‖ := lt_of_lt_of_le M.model.K0_pos hkK
  set x := 1 + ‖freqPt D.L k‖
  have hx1 : 1 ≤ x := by simp only [x]; linarith
  have hxR : x ≤ 1 + D.R N := by simp only [x]; linarith
  have hp0 : 0 ≤ |b - β| := abs_nonneg _
  have hLle : 1 + Real.log x ≤ 1 + Real.log (1 + D.R N) := by
    have := Real.log_le_log (by linarith) hxR; linarith
  have hL0 : 0 ≤ 1 + Real.log x := by have := Real.log_nonneg hx1; linarith
  have hx2' : x ^ (2 * |b - β|) ≤ 2 :=
    (Real.rpow_le_rpow (by linarith) hxR (by positivity)).trans hx2
  have hpL' : |b - β| * (1 + Real.log x) ≤ 1 := (mul_le_mul_of_nonneg_left hLle hp0).trans hpL
  have hb : b ∈ ball β ε₀ := by rw [mem_ball, Real.dist_eq]; exact hb
  obtain ⟨hB, ha, -, hg, hprod⟩ := hpert b hb k hx2' hpL'
  have hxk : ∀ i, x ^ (-γ i) ≤ ‖freqPt D.L k‖ ^ (-γ i) := fun i =>
    Real.rpow_le_rpow_of_nonpos hk0 (by simp only [x]; linarith) (by linarith [M.model.gamma_nonneg i])
  have hx0 : ∀ i, 0 ≤ x ^ (-γ i) := fun i => Real.rpow_nonneg (by linarith) _
  have hpp : K * |b - β| * (1 + Real.log x) ≤ K * (|b - β| * (1 + Real.log (1 + D.R N))) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLle hp0) hK0
  have hppn : 0 ≤ K * (|b - β| * (1 + Real.log (1 + D.R N))) :=
    mul_nonneg hK0 (mul_nonneg hp0 (le_trans hL0 hLle))
  refine ⟨hB, fun i => (ha i).trans (mul_le_of_le_one_right hK0
    (Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith [M.model.gamma_nonneg i]))), fun i => ?_,
    fun i j => ?_, fun i j => ?_⟩
  · exact (hg i).trans (mul_le_mul hpp (hxk i) (hx0 i) hppn)
  · exact (hprod i j).trans (mul_le_mul hpp (mul_le_mul (hxk i) (hxk j) (hx0 j)
      (Real.rpow_nonneg hk0.le _)) (mul_nonneg (hx0 i) (hx0 j)) hppn)
  · have h1 : x ^ (-γ i) * x ^ (-γ j) ≤ ‖freqPt D.L k‖ ^ (-γ i) :=
      (mul_le_of_le_one_right (hx0 i) (Real.rpow_le_one_of_one_le_of_nonpos hx1
        (by linarith [M.model.gamma_nonneg j]))).trans (hxk i)
    exact (hprod i j).trans (mul_le_mul hpp h1 (mul_nonneg (hx0 i) (hx0 j)) hppn)
end ContModelD

namespace ContModelD

variable {D : ContDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ}
  {𝓑 : Set ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : ContModelD D f μ bF eF ℓ 𝓑 β γ γR)
include M

variable [IsFiniteMeasure (spectralMeasure volume f)]

set_option synthInstance.maxHeartbeats 200000 in
/-- **Step (b), uniformly in `β'`**: under `ContModelD` and the pilot rate `β̃ - β = o_P(N^{-d/4}(log N)^{-3/2})`,
for every deterministic `c_N ≥ 0`, `c_N → 0`, with `c_N √#𝒦_N (1+log(1+R_N)) = O(N^{d/4}(log N)^{3/2})`,
`c_N D_N^{1/2}(μ̃(β̃) - μ) = o_P(1)`, where `μ̃(β') = H(β')⁻¹∑_k a(k;β')|X_k|²/B_0(k;β')` is the estimator of
Section `sec:estimator` computed with the basis at `β'` (`ContDesign.muAt`). That is, the crude bound of (b):
`D_N^{1/2}(μ̃ - μ) = O_P(1) + o_P(√#𝒦_N N^{-d/4}(log N)^{1/2})`. -/
theorem sqrtD_muAt_sub_isLittleOP {βt : ℕ → (Freq d → ℝ) → ℝ}
    (hpil : IsLittleOP (fun _ => gaussianField (spectralMeasure volume f)) atTop (fun N ω => βt N ω - β)
      (fun N => pilotRate d (D.R N))) {c : ℕ → ℝ} (hc0 : ∀ᶠ N in atTop, 0 ≤ c N)
    (hc : Tendsto c atTop (𝓝 0))
    (hcp : (fun N => c N * √((D.K N).card : ℝ) * (1 + Real.log (1 + D.R N))) =O[atTop]
      fun N => (pilotRate d (D.R N))⁻¹) :
    IsLittleOP (fun _ => gaussianField (spectralMeasure volume f)) atTop
      (fun N ω => (WithLp.toLp 2 (c N • (sqrtD (D.K N) D.a *ᵥ
        (D.muAt bF (spectralMeasure volume f) (βt N ω) N ω - μ))) : EuclideanSpace ℝ (Fin (J + 1)))) 1 := by
  set μs := spectralMeasure volume f with hμs
  set P := gaussianField μs with hP
  have hd : 0 < d := M.model.d_pos
  have hR := M.model.R_tendsto
  have S := M.model.smoothingFacts (M.model.gradFact (M.model.basisRegular M.assC2))
  have G := M.model.gramSetup S
  set Ginf := contG (eF β) γ
  have hGN : Tendsto (fun N => normGram (D.K N) D.a) atTop (𝓝 Ginf) := G.normGram_tendsto
  have hGpos : Ginf.PosDef := G.contG_posDef
  -- the pilot step
  obtain ⟨ε, hε0, hlog, hε2, hPε, -, hεo⟩ :=
    pilot_eps_le_two (P := fun _ => P) (by exact_mod_cast hd : (0 : ℝ) < d) hR hpil
  obtain ⟨ε₀, hε₀, K, hK0, hpert⟩ := M.perturb_K
  obtain ⟨B, hB0, hB⟩ := M.envelope S
  obtain ⟨cK, hcK, hcard⟩ := M.card_K_lower
  obtain ⟨CZ, hCZ⟩ := M.meanZ_le
  set ℓN : ℕ → ℝ := fun N => 1 + Real.log (1 + D.R N) with hℓN
  set nK : ℕ → ℝ := fun N => ((D.K N).card : ℝ) with hnK
  set Dg : ℕ → Fin (J + 1) → ℝ := fun N i => gramDiag (D.K N) D.a i with hDg
  set Mμ : ℝ := ∑ j, |μ j| with hMμ
  have hMμ0 : 0 ≤ Mμ := sum_nonneg fun j _ => abs_nonneg _
  -- deterministic rates
  have hlogR : Tendsto (fun N => Real.log (D.R N)) atTop atTop := Real.tendsto_log_atTop.comp hR
  have hℓ0 : ∀ᶠ N in atTop, 0 ≤ ℓN N := by
    filter_upwards [hR.eventually_ge_atTop 0] with N hN
    have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + D.R N by linarith); simp only [ℓN]; linarith
  have hεlog2 : Tendsto (fun N => ε N * ℓN N * Real.log (D.R N)) atTop (𝓝 0) := by
    have h2 := (hlog 2).const_mul 3
    rw [mul_zero] at h2
    refine squeeze_zero' ?_ ?_ h2
    · filter_upwards [hℓ0, hlogR.eventually_ge_atTop 0] with N hN hl
      have := hε0 N; positivity
    · filter_upwards [hR.eventually_ge_atTop 2, hlogR.eventually_ge_atTop 1] with N hN hl
      have h3 : ℓN N ≤ 3 * Real.log (D.R N) := by
        simp only [ℓN]
        have h2R : 1 + D.R N ≤ D.R N ^ 2 := by nlinarith
        have := Real.log_le_log (by linarith) h2R
        rw [Real.log_pow] at this; push_cast at this; linarith
      rw [Real.rpow_two]
      have he := hε0 N
      calc ε N * ℓN N * Real.log (D.R N) = (ε N * Real.log (D.R N)) * ℓN N := by ring
        _ ≤ (ε N * Real.log (D.R N)) * (3 * Real.log (D.R N)) :=
            mul_le_mul_of_nonneg_left h3 (mul_nonneg he (by linarith))
        _ = 3 * (ε N * Real.log (D.R N) ^ 2) := by ring
  have hεℓ : Tendsto (fun N => ε N * ℓN N) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hεlog2
    · filter_upwards [hℓ0] with N hN; exact mul_nonneg (hε0 N) hN
    · filter_upwards [hℓ0, hlogR.eventually_ge_atTop 1] with N hN hl
      exact le_mul_of_one_le_right (mul_nonneg (hε0 N) hN) hl
  have hε : Tendsto ε atTop (𝓝 0) := by simpa using hlog 0
  -- the good `N`
  have hdet : ∀ᶠ N in atTop, IsUnit (normGram (D.K N) D.a).det := by
    have h := ((continuous_id.matrix_det).tendsto Ginf).comp hGN
    filter_upwards [h.eventually (isOpen_ne.mem_nhds hGpos.det_pos.ne')] with N hN
    exact isUnit_iff_ne_zero.2 hN
  have hDpos : ∀ᶠ N in atTop, ∀ i, 0 < Dg N i :=
    eventually_all.2 fun i => (G.diag_tendsto i).eventually_gt_atTop 0
  have hnKpos : ∀ᶠ N in atTop, 0 < nK N := by
    filter_upwards [hcard] with N hN
    exact lt_of_lt_of_le (mul_pos hcK (pow_pos (M.model.R_pos N) d)) hN
  have hgood : ∀ᶠ N in atTop, ε N < ε₀ ∧ (1 + D.R N) ^ (2 * ε N) ≤ 2 ∧ ε N * ℓN N ≤ 1 ∧
      (∀ i, 0 < Dg N i) ∧ (∀ i, ∑ k ∈ D.K N, ‖freqPt D.L k‖ ^ (-(2 * γ i)) ≤ B * Dg N i) ∧ 0 < nK N ∧
      IsUnit (normGram (D.K N) D.a).det ∧ 0 ≤ Real.log (D.R N) ∧ 0 ≤ ℓN N := by
    filter_upwards [hε.eventually (Iio_mem_nhds hε₀), hε2, hεℓ.eventually (Iic_mem_nhds one_pos), hDpos, hB,
      hnKpos, hdet, hlogR.eventually_ge_atTop 0, hℓ0] with N h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  -- the event `{|δβ| ≤ ε_N}`
  set A : ℕ → Set (Freq d → ℝ) := fun N => {ω | |βt N ω - β| ≤ ε N} with hAdef
  have hA : Tendsto (fun N => P (A N)ᶜ) atTop (𝓝 0) := by
    refine hPε.congr fun N => ?_
    congr 1; ext ω; simp [A, not_le]
  -- the regime of `perturb_K` on the event
  have hreg : ∀ᶠ N in atTop, ∀ ω ∈ A N, |βt N ω - β| < ε₀ ∧ (1 + D.R N) ^ (2 * |βt N ω - β|) ≤ 2 ∧
      |βt N ω - β| * ℓN N ≤ 1 ∧ |βt N ω - β| * ℓN N ≤ ε N * ℓN N := by
    filter_upwards [hgood, hR.eventually_ge_atTop 0] with N hN hR0 ω hω
    obtain ⟨h1, h2, h3, -, -, -, -, -, h9⟩ := hN
    have hω' : |βt N ω - β| ≤ ε N := hω
    have h4 : |βt N ω - β| * ℓN N ≤ ε N * ℓN N := mul_le_mul_of_nonneg_right hω' h9
    refine ⟨lt_of_le_of_lt hω' h1, le_trans (Real.rpow_le_rpow_of_exponent_le (by linarith)
      (by linarith)) h2, h4.trans h3, h4⟩
  -- **the uniform Gram matrix**
  set Gp : ℕ → (Freq d → ℝ) → Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ := fun N ω =>
    invSqrtD (D.K N) D.a * gramOn (D.K N) (D.ab bF (βt N ω)) * invSqrtD (D.K N) D.a with hGp
  have hentry : ∀ᶠ N in atTop, ∀ ω ∈ A N, ∀ i j,
      |Gp N ω i j - normGram (D.K N) D.a i j| ≤ K * (ε N * ℓN N) * B := by
    filter_upwards [hgood, hreg] with N hN hregN ω hω i j
    obtain ⟨-, -, -, hD, hBN, -, -, -, h9⟩ := hN
    obtain ⟨hb1, hb2, hb3, hb4⟩ := hregN ω hω
    have hk := fun k hk => hpert N (βt N ω) hb1 hb2 hb3 k hk
    have hsi := Real.sqrt_pos.2 (hD i)
    have hsj := Real.sqrt_pos.2 (hD j)
    simp only [Gp]
    rw [conjGram_apply, normGram_apply', gramOn_apply', ← sub_div, ← sum_sub_distrib, abs_div,
      abs_of_pos (mul_pos hsi hsj), div_le_iff₀ (mul_pos hsi hsj)]
    have hcs := sum_rpow_mul_le_sqrt (D.K N) (fun k => ‖freqPt D.L k‖) (fun k => norm_nonneg _) (γ i) (γ j)
    have hKe : 0 ≤ K * (ε N * ℓN N) := mul_nonneg hK0 (mul_nonneg (hε0 N) h9)
    calc |∑ k ∈ D.K N, (D.ab bF (βt N ω) k i * D.ab bF (βt N ω) k j - D.a k i * D.a k j)|
        ≤ ∑ k ∈ D.K N, |D.ab bF (βt N ω) k i * D.ab bF (βt N ω) k j - D.a k i * D.a k j| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ D.K N, K * (ε N * ℓN N) * (‖freqPt D.L k‖ ^ (-γ i) * ‖freqPt D.L k‖ ^ (-γ j)) := by
          refine sum_le_sum fun k hkK => ((hk k hkK).2.2.2.1 i j).trans ?_
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb4 hK0)
            (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))
      _ = K * (ε N * ℓN N) * ∑ k ∈ D.K N, ‖freqPt D.L k‖ ^ (-γ i) * ‖freqPt D.L k‖ ^ (-γ j) := by
          rw [mul_sum]
      _ ≤ K * (ε N * ℓN N) * (√(B * Dg N i) * √(B * Dg N j)) := by
          refine mul_le_mul_of_nonneg_left (hcs.trans ?_) hKe
          exact mul_le_mul (Real.sqrt_le_sqrt (hBN i)) (Real.sqrt_le_sqrt (hBN j)) (Real.sqrt_nonneg _)
            (Real.sqrt_nonneg _)
      _ = K * (ε N * ℓN N) * B * (√(gramDiag (D.K N) D.a i) * √(gramDiag (D.K N) D.a j)) := by
          rw [Real.sqrt_mul hB0, Real.sqrt_mul hB0]
          have := Real.mul_self_sqrt hB0
          simp only [Dg]
          linear_combination (K * (ε N * ℓN N) * √(gramDiag (D.K N) D.a i) * √(gramDiag (D.K N) D.a j)) * this
  have hGpP : TendstoInProb (fun _ => P) atTop (fun N ω => Matrix.of.symm (Gp N ω)) (Matrix.of.symm Ginf) := by
    intro η hη
    have hent : ∀ i j, Tendsto (fun N => normGram (D.K N) D.a i j) atTop (𝓝 (Ginf i j)) := fun i j =>
      tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hGN i) j
    have h1 : ∀ᶠ N in atTop, ∀ i j, |normGram (D.K N) D.a i j - Ginf i j| < η / 2 := by
      refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
      exact (Metric.tendsto_nhds.1 (hent i j) (η / 2) (by positivity)).mono fun N hN => by
        rwa [Real.dist_eq] at hN
    have h2 : ∀ᶠ N in atTop, K * (ε N * ℓN N) * B < η / 2 := by
      have : Tendsto (fun N => K * (ε N * ℓN N) * B) atTop (𝓝 0) := by
        simpa using (hεℓ.const_mul K).mul_const B
      exact this.eventually (Iio_mem_nhds (by positivity))
    refine tendsto_zero_of_eventually_le hA ?_
    filter_upwards [hentry, h1, h2] with N hN1 hN2 hN3
    refine measure_mono fun ω hω => ?_
    by_contra hωA
    simp only [Set.mem_compl_iff, not_not] at hωA
    simp only [Set.mem_ofPred_eq] at hω
    have : ‖Matrix.of.symm (Gp N ω) - Matrix.of.symm Ginf‖ < η := by
      refine (pi_norm_lt_iff hη).2 fun i => (pi_norm_lt_iff hη).2 fun j => ?_
      simp only [Pi.sub_apply, Matrix.of_symm_apply, Real.norm_eq_abs]
      calc |Gp N ω i j - Ginf i j| ≤ |Gp N ω i j - normGram (D.K N) D.a i j| +
            |normGram (D.K N) D.a i j - Ginf i j| := abs_sub_le _ _ _
        _ < η := by linarith [hN1 ω hωA i j, hN2 i j]
    linarith
  set E := EuclideanSpace ℝ (Fin (J + 1))
  set Gh : ℕ → (Freq d → ℝ) → (E →L[ℝ] E) := fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (Gp N ω) with hGh
  have hcont : Continuous fun X : Fin (J + 1) → Fin (J + 1) → ℝ =>
      Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of X) :=
    continuous_toEuclideanCLM.comp (continuous_id (X := Fin (J + 1) → Fin (J + 1) → ℝ))
  have hGhP : TendstoInProb (fun _ => P) atTop Gh (Matrix.toEuclideanCLM (𝕜 := ℝ) Ginf) := by
    have := hGpP.continuousAt_comp hcont.continuousAt
    simpa only [Equiv.apply_symm_apply] using this
  have hGeU : IsUnit (Matrix.toEuclideanCLM (𝕜 := ℝ) Ginf) :=
    (isUnit_toEuclideanCLM_iff Ginf).2 (isUnit_iff_ne_zero.2 hGpos.det_pos.ne')
  have hunit := tendsto_measure_not_isUnit hGeU hGhP
  obtain ⟨U, hU⟩ := hGeU
  have hinv : TendstoInProb (fun _ => P) atTop (fun N ω => Ring.inverse (Gh N ω))
      (Ring.inverse (Matrix.toEuclideanCLM (𝕜 := ℝ) Ginf)) := by
    rw [← hU] at hGhP ⊢; exact hGhP.continuousAt_comp (NormedRing.inverse_continuousAt U)
  have hinvO := hinv.isBigOP
  -- **the oracle**: `T⁻¹∑_k e_k(β)a(k) = G_N T(μ̂ - μ) = O_P(1)`
  have hY : HasLaw (id : E → E) (multivariateGaussian 0 ((μ 0 ^ 2 * D.kappa) • Ginf⁻¹))
      (multivariateGaussian 0 ((μ 0 ^ 2 * D.kappa) • Ginf⁻¹)) := HasLaw.id
  obtain ⟨-, hclt⟩ := thm_clt_paper D f μ (eF β) β γ γR M.model S hY
  have hvO := TendstoInDistribution.isBigOP_one hclt
  set sβ : ℕ → (Freq d → ℝ) → E := fun N ω =>
    WithLp.toLp 2 (invSqrtD (D.K N) D.a *ᵥ ∑ k ∈ D.K N, (‖D.X μs k ω‖ ^ 2 / D.B0 k - D.a k ⬝ᵥ μ) • D.a k)
  have hsβ : IsBigOP (fun _ => P) atTop sβ 1 := by
    have hGNO : IsBigOP (fun _ => P) atTop
        (fun N (_ : Freq d → ℝ) => Matrix.toEuclideanCLM (𝕜 := ℝ) (normGram (D.K N) D.a)) 1 :=
      (tendstoInProb_of_tendsto ((continuous_toEuclideanCLM.tendsto Ginf).comp hGN)).isBigOP
    have h := hGNO.bilin (ContinuousLinearMap.id ℝ (E →L[ℝ] E)) hvO
    simp only [mul_one, ContinuousLinearMap.id_apply] at h
    refine h.congr_norm ?_
    filter_upwards [hgood] with N hN ω
    obtain ⟨-, -, -, hD, -, -, hdetN, -, -⟩ := hN
    have key := sqrtD_lsq_sub_eq (D.K N) D.a D.a (fun k => ‖D.X μs k ω‖ ^ 2 / D.B0 k) μ hD hdetN
    have hest : D.est μs N ω = (gramOn (D.K N) D.a)⁻¹ *ᵥ
        ∑ k ∈ D.K N, (‖D.X μs k ω‖ ^ 2 / D.B0 k) • D.a k := rfl
    have hv : Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) D.a)
        (WithLp.toLp 2 (D.est μs N ω) - WithLp.toLp 2 μ) = WithLp.toLp 2 ((normGram (D.K N) D.a)⁻¹ *ᵥ
          (invSqrtD (D.K N) D.a *ᵥ ∑ k ∈ D.K N, (‖D.X μs k ω‖ ^ 2 / D.B0 k - D.a k ⬝ᵥ μ) • D.a k)) := by
      rw [← WithLp.toLp_sub, Matrix.toEuclideanCLM_toLp, hest, key]; rfl
    rw [hv, Matrix.toEuclideanCLM_toLp, mulVec_mulVec, mul_nonsing_inv _ hdetN, one_mulVec]
  -- `r₁ = (log N/√#𝒦_N) s_β = o_P(1)`
  set r1 : ℕ → (Freq d → ℝ) → E := fun N ω => c N • sβ N ω
  have hr1 : IsLittleOP (fun _ => P) atTop r1 1 := by
    have h := (isLittleOP_of_isLittleO (P := fun _ => P) (f := c)
      ((isLittleO_one_iff ℝ).2 hc)).smul hsβ
    rw [mul_one] at h
    exact h
  -- **the crude fluctuation bound**: `W_N = O_P(1)`
  set w : ℕ → Fin (J + 1) → (Fin d → ℤ) → ℝ := fun N i k =>
    (√(nK N))⁻¹ * (√(Dg N i))⁻¹ * ‖freqPt D.L k‖ ^ (-γ i) with hw
  have hw0 : ∀ N i k, 0 ≤ w N i k := fun N i k => by
    have := Real.rpow_nonneg (norm_nonneg (freqPt D.L k)) (-γ i); positivity
  set W : ℕ → (Freq d → ℝ) → ℝ := fun N ω =>
    ∑ i, ∑ k ∈ D.K N, w N i k * (‖D.X μs k ω‖ ^ 2 / D.B0 k + Mμ) with hW
  have hZ0 : ∀ k ω, 0 ≤ ‖D.X μs k ω‖ ^ 2 / D.B0 k := fun k ω =>
    div_nonneg (sq_nonneg _) (M.model.B0_pos k).le
  have hW0 : ∀ N ω, 0 ≤ W N ω := fun N ω =>
    sum_nonneg fun i _ => sum_nonneg fun k _ => mul_nonneg (hw0 N i k) (add_nonneg (hZ0 k ω) hMμ0)
  set CZ' := max CZ 0
  have hWO : IsBigOP (fun _ => P) atTop W 1 := by
    refine isBigOP_of_integral_le (P := fun _ => P) hW0 (Eventually.of_forall fun N => ?_)
      (C := ∑ _i : Fin (J + 1), (CZ' + Mμ) * √B) ?_
    · exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
        (((M.model.integrable_normSq_X k).div_const _).add (integrable_const _)).const_mul _
    · filter_upwards [hgood] with N hN
      obtain ⟨-, -, -, hD, hBN, hnK0, -, -, -⟩ := hN
      have hint : ∀ i k, Integrable (fun ω => w N i k * (‖D.X μs k ω‖ ^ 2 / D.B0 k + Mμ)) P := fun i k =>
        (((M.model.integrable_normSq_X k).div_const _).add (integrable_const Mμ)).const_mul _
      show ∫ ω, ∑ i, ∑ k ∈ D.K N, w N i k * (‖D.X μs k ω‖ ^ 2 / D.B0 k + Mμ) ∂P ≤ _
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hint i k]
      refine sum_le_sum fun i _ => ?_
      rw [integral_finsetSum _ fun k _ => hint i k]
      have hsD := Real.sqrt_pos.2 (hD i)
      have hsK := Real.sqrt_pos.2 hnK0
      have hcs := sum_rpow_le_sqrt_card (D.K N) (fun k => ‖freqPt D.L k‖) (fun k => norm_nonneg _) (γ i)
      calc ∑ k ∈ D.K N, ∫ ω, w N i k * (‖D.X μs k ω‖ ^ 2 / D.B0 k + Mμ) ∂P
          = ∑ k ∈ D.K N, w N i k * (locVar f D.A (freqPt D.L k) / D.B0 k + Mμ) := by
            refine sum_congr rfl fun k _ => ?_
            rw [integral_const_mul, integral_add ((M.model.integrable_normSq_X k).div_const _)
              (integrable_const _), integral_div, M.model.integral_normSq_X, integral_const]
            simp
        _ ≤ ∑ k ∈ D.K N, w N i k * (CZ' + Mμ) := by
            refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (hw0 N i k)
            linarith [hCZ N k hk, le_max_left CZ 0]
        _ = (CZ' + Mμ) * ((√(nK N))⁻¹ * (√(Dg N i))⁻¹ * ∑ k ∈ D.K N, ‖freqPt D.L k‖ ^ (-γ i)) := by
            rw [mul_sum, mul_sum]
            refine sum_congr rfl fun k _ => ?_
            simp only [w]; ring
        _ ≤ (CZ' + Mμ) * √B := by
            refine mul_le_mul_of_nonneg_left ?_ (add_nonneg (le_max_right _ _) hMμ0)
            rw [mul_assoc, inv_mul_le_iff₀ hsK, inv_mul_le_iff₀ hsD]
            refine hcs.trans ?_
            calc √(nK N) * √(∑ k ∈ D.K N, ‖freqPt D.L k‖ ^ (-(2 * γ i)))
                ≤ √(nK N) * √(B * Dg N i) := by gcongr; exact hBN i
              _ = √(Dg N i) * (√(nK N) * √B) := by rw [Real.sqrt_mul hB0]; ring
  -- `rr - r₁`, bounded on the event by `K ε_N ℓ_N log R_N · W_N`
  set c2 : ℕ → ℝ := fun N => K * (ε N * ℓN N) * (c N * √(nK N)) with hc2def
  have hc2 : Tendsto c2 atTop (𝓝 0) := by
    have h1 := hεo.mul_isBigO hcp
    have h2 : (fun N => pilotRate d (D.R N) * (pilotRate d (D.R N))⁻¹) =ᶠ[atTop] fun _ => (1 : ℝ) := by
      filter_upwards [hR.eventually_gt_atTop 1] with N hN
      exact mul_inv_cancel₀ (pilotRate_pos hN).ne'
    have h3 := (isLittleO_one_iff ℝ).1 (h1.congr' EventuallyEq.rfl h2)
    have h4 := h3.const_mul K
    rw [mul_zero] at h4
    refine h4.congr fun N => ?_
    simp only [c2, ℓN, nK]; ring
  set rr : ℕ → (Freq d → ℝ) → E := fun N ω => WithLp.toLp 2 (c N •
    (invSqrtD (D.K N) D.a *ᵥ ∑ k ∈ D.K N, (‖D.X μs k ω‖ ^ 2 / D.Bb bF (βt N ω) 0 k -
      D.ab bF (βt N ω) k ⬝ᵥ μ) • D.ab bF (βt N ω) k)) with hrr
  have hdiff : ∀ᶠ N in atTop, ∀ ω ∈ A N, ‖rr N ω - r1 N ω‖ ≤ ‖c2 N • W N ω‖ := by
    filter_upwards [hgood, hreg, hc0] with N hN hregN hcN ω hω
    obtain ⟨-, -, -, hD, -, hnK0, -, hlog0, h9⟩ := hN
    obtain ⟨hb1, hb2, hb3, hb4⟩ := hregN ω hω
    set b := βt N ω
    have hk := fun k hk => hpert N b hb1 hb2 hb3 k hk
    set cN := c N
    have hsK : √(nK N) ≠ 0 := (Real.sqrt_pos.2 hnK0).ne'
    have hKe : 0 ≤ K * (ε N * ℓN N) := mul_nonneg hK0 (mul_nonneg (hε0 N) h9)
    -- the summands
    have hΔ : ∀ i, ∀ k ∈ D.K N,
        |(‖D.X μs k ω‖ ^ 2 / D.Bb bF b 0 k - D.ab bF b k ⬝ᵥ μ) * D.ab bF b k i -
          (‖D.X μs k ω‖ ^ 2 / D.B0 k - D.a k ⬝ᵥ μ) * D.a k i| ≤
        K * (ε N * ℓN N) * (‖freqPt D.L k‖ ^ (-γ i) * (‖D.X μs k ω‖ ^ 2 / D.B0 k + Mμ)) := by
      intro i k hkK
      obtain ⟨hBb, -, hg, -, hrow⟩ := hk k hkK
      have hB0 := (M.model.B0_pos k).ne'
      set Z := ‖D.X μs k ω‖ ^ 2 / D.B0 k
      have hZ : ‖D.X μs k ω‖ ^ 2 / D.Bb bF b 0 k = Z * (D.B0 k / D.Bb bF b 0 k) := by
        simp only [Z]; field_simp
      have hs : ∑ j, μ j * (D.ab bF b k i * D.ab bF b k j - D.a k i * D.a k j) =
          D.ab bF b k i * (D.ab bF b k ⬝ᵥ μ) - D.a k i * (D.a k ⬝ᵥ μ) := by
        simp only [dotProduct]
        rw [mul_sum, mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun j _ => by ring
      have e : (‖D.X μs k ω‖ ^ 2 / D.Bb bF b 0 k - D.ab bF b k ⬝ᵥ μ) * D.ab bF b k i -
          (Z - D.a k ⬝ᵥ μ) * D.a k i = Z * (D.ab bF b k i * (D.B0 k / D.Bb bF b 0 k) - D.a k i) -
            ∑ j, μ j * (D.ab bF b k i * D.ab bF b k j - D.a k i * D.a k j) := by
        rw [hs, hZ]; ring
      rw [e]
      have hZ0' : 0 ≤ Z := hZ0 k ω
      set q := K * (|b - β| * (1 + Real.log (1 + D.R N)))
      have hq : q ≤ K * (ε N * ℓN N) := mul_le_mul_of_nonneg_left hb4 hK0
      have hx : 0 ≤ ‖freqPt D.L k‖ ^ (-γ i) := Real.rpow_nonneg (norm_nonneg _) _
      have h1 : |Z * (D.ab bF b k i * (D.B0 k / D.Bb bF b 0 k) - D.a k i)| ≤ Z * (q * ‖freqPt D.L k‖ ^ (-γ i)) := by
        rw [abs_mul, abs_of_nonneg hZ0']; exact mul_le_mul_of_nonneg_left (hg i) hZ0'
      have h2 : |∑ j, μ j * (D.ab bF b k i * D.ab bF b k j - D.a k i * D.a k j)| ≤
          Mμ * (q * ‖freqPt D.L k‖ ^ (-γ i)) := by
        refine (abs_sum_le_sum_abs _ _).trans ?_
        rw [sum_mul]
        refine sum_le_sum fun j _ => ?_
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hrow i j) (abs_nonneg _)
      calc _ ≤ |Z * (D.ab bF b k i * (D.B0 k / D.Bb bF b 0 k) - D.a k i)| +
            |∑ j, μ j * (D.ab bF b k i * D.ab bF b k j - D.a k i * D.a k j)| := abs_sub _ _
        _ ≤ Z * (q * ‖freqPt D.L k‖ ^ (-γ i)) + Mμ * (q * ‖freqPt D.L k‖ ^ (-γ i)) := add_le_add h1 h2
        _ = q * (‖freqPt D.L k‖ ^ (-γ i) * (Z + Mμ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hq (mul_nonneg hx (add_nonneg hZ0' hMμ0))
    -- the vector
    have hvec : rr N ω - r1 N ω = WithLp.toLp 2 (fun i => cN * ((√(Dg N i))⁻¹ * ∑ k ∈ D.K N,
        ((‖D.X μs k ω‖ ^ 2 / D.Bb bF b 0 k - D.ab bF b k ⬝ᵥ μ) * D.ab bF b k i -
          (‖D.X μs k ω‖ ^ 2 / D.B0 k - D.a k ⬝ᵥ μ) * D.a k i))) := by
      simp only [rr, r1, sβ]
      rw [← WithLp.toLp_smul, ← WithLp.toLp_sub]
      congr 1
      funext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, invSqrtD, mulVec_diagonal, Finset.sum_apply, Dg, cN]
      rw [sum_sub_distrib]; ring
    rw [hvec]
    refine (norm_toLp_le_sum_abs _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hW0 N ω)]
    have hc2N : |c2 N| = K * (ε N * ℓN N) * (cN * √(nK N)) :=
      abs_of_nonneg (mul_nonneg hKe (mul_nonneg hcN (Real.sqrt_nonneg _)))
    rw [hc2N]
    simp only [W]
    conv_rhs => rw [Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    have hsD := Real.sqrt_nonneg (Dg N i)
    rw [abs_mul, abs_of_nonneg hcN, abs_mul, abs_of_nonneg (inv_nonneg.2 hsD)]
    calc cN * ((√(Dg N i))⁻¹ * |∑ k ∈ D.K N, _|)
        ≤ cN * ((√(Dg N i))⁻¹ * ∑ k ∈ D.K N,
          K * (ε N * ℓN N) * (‖freqPt D.L k‖ ^ (-γ i) * (‖D.X μs k ω‖ ^ 2 / D.B0 k + Mμ))) := by
          gcongr
          exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hkK => hΔ i k hkK)
      _ = _ := by
          rw [mul_sum, mul_sum, mul_sum]
          refine sum_congr rfl fun k _ => ?_
          simp only [w, cN]; field_simp
  have hr : IsLittleOP (fun _ => P) atTop rr 1 := by
    have hcW : IsLittleOP (fun _ => P) atTop (fun N ω => c2 N • W N ω) 1 := by
      have h := (isLittleOP_of_isLittleO (P := fun _ => P) (f := c2) ((isLittleO_one_iff ℝ).2 hc2)).smul hWO
      rw [mul_one] at h; exact h
    have h2 : IsLittleOP (fun _ => P) atTop (fun N ω => rr N ω - r1 N ω) 1 :=
      isLittleOP_of_le_on A hA hdiff hcW
    have h3 := h2.add hr1
    refine h3.congr_norm (Eventually.of_forall fun N ω => ?_)
    simp
  -- `u = (log N/√#𝒦_N) T(μ̃ - μ) = Ĝ⁻¹ rr` on `{Ĝ invertible}`
  set u : ℕ → (Freq d → ℝ) → E := fun N ω => WithLp.toLp 2 (c N •
    (sqrtD (D.K N) D.a *ᵥ (D.muAt bF μs (βt N ω) N ω - μ))) with hu
  have hu : IsLittleOP (fun _ => P) atTop u 1 := by
    have h := hinvO.bilin_isLittleOP (ContinuousLinearMap.id ℝ (E →L[ℝ] E)) hr
    simp only [mul_one, ContinuousLinearMap.id_apply] at h
    refine isLittleOP_of_eq_on (fun N => {ω | IsUnit (Gh N ω)}) hunit ?_ h
    filter_upwards [hgood] with N hN ω hω
    obtain ⟨-, -, -, hD, -, -, -, -, -⟩ := hN
    have hdetω : IsUnit (Gp N ω).det := (isUnit_toEuclideanCLM_iff _).1 hω
    have key := sqrtD_lsq_sub_eq (D.K N) D.a (D.ab bF (βt N ω))
      (fun k => ‖D.X μs k ω‖ ^ 2 / D.Bb bF (βt N ω) 0 k) μ hD hdetω
    have hmu : D.muAt bF μs (βt N ω) N ω = (gramOn (D.K N) (D.ab bF (βt N ω)))⁻¹ *ᵥ
        ∑ k ∈ D.K N, (‖D.X μs k ω‖ ^ 2 / D.Bb bF (βt N ω) 0 k) • D.ab bF (βt N ω) k := rfl
    simp only [u, rr, Gh]
    rw [← toEuclideanCLM_inv, Matrix.toEuclideanCLM_toLp, mulVec_smul, hmu, key]
  exact hu
set_option synthInstance.maxHeartbeats 200000 in
/-- **Step (b) for `μ_0`, the field `mu0` of `OneStepCoreM`**: under `ContModelD` and the pilot rate
`β̃ - β = o_P(N^{-d/4}(log N)^{-3/2})`, `log N(μ̃_0 - μ_0) = o_P(1)` (`sqrtD_muAt_sub_isLittleOP` with
`c_N = log N/√#𝒦_N`, `D_{N,00} = #𝒦_N`). -/
theorem mu0_of_pilot {βt : ℕ → (Freq d → ℝ) → ℝ}
    (hpil : IsLittleOP (fun _ => gaussianField (spectralMeasure volume f)) atTop (fun N ω => βt N ω - β)
      (fun N => pilotRate d (D.R N))) :
    IsLittleOP (fun _ => gaussianField (spectralMeasure volume f)) atTop
      (fun N ω => Real.log (D.R N) * (D.muAt bF (spectralMeasure volume f) (βt N ω) N ω 0 - μ 0)) 1 := by
  have hd : 0 < d := M.model.d_pos
  have hR := M.model.R_tendsto
  obtain ⟨cK, hcK, hcard⟩ := M.card_K_lower
  set nK : ℕ → ℝ := fun N => ((D.K N).card : ℝ) with hnK
  have hnKpos : ∀ᶠ N in atTop, 0 < nK N := by
    filter_upwards [hcard] with N hN
    exact lt_of_lt_of_le (mul_pos hcK (pow_pos (M.model.R_pos N) d)) hN
  have hlogR : Tendsto (fun N => Real.log (D.R N)) atTop atTop := Real.tendsto_log_atTop.comp hR
  have hrate : Tendsto (fun N => Real.log (D.R N) / √(nK N)) atTop (𝓝 0) := by
    have := tendsto_log_pow_div_sqrt hR 1 hcK hd hcard
    simpa using this
  have hc0 : ∀ᶠ N in atTop, 0 ≤ Real.log (D.R N) / √(nK N) := by
    filter_upwards [hlogR.eventually_ge_atTop 0] with N hN
    exact div_nonneg hN (Real.sqrt_nonneg _)
  have hcp : (fun N => Real.log (D.R N) / √(nK N) * √(nK N) * (1 + Real.log (1 + D.R N))) =O[atTop]
      fun N => (pilotRate d (D.R N))⁻¹ := by
    have hp := (pilotRate_mul_log_tendsto (d := (d : ℝ)) (by exact_mod_cast hd) 2).comp hR
    refine Asymptotics.IsBigO.of_bound 3 ?_
    filter_upwards [hp.eventually (Iic_mem_nhds one_pos), hnKpos, hR.eventually_ge_atTop 2,
      hlogR.eventually_ge_atTop 1] with N hp1 hN hR2 hl
    have hpR := pilotRate_pos (d := (d : ℝ)) (show 1 < D.R N by linarith)
    have h3 : 1 + Real.log (1 + D.R N) ≤ 3 * Real.log (D.R N) := by
      have h2R : 1 + D.R N ≤ D.R N ^ 2 := by nlinarith
      have := Real.log_le_log (by linarith) h2R
      rw [Real.log_pow] at this; push_cast at this; linarith
    have hl3 : 0 ≤ 1 + Real.log (1 + D.R N) := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + D.R N by linarith); linarith
    simp only [Function.comp_apply, Real.rpow_two] at hp1
    have e : Real.log (D.R N) / √(nK N) * √(nK N) = Real.log (D.R N) := by
      field_simp [(Real.sqrt_pos.2 hN).ne']
    rw [e, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) hl3),
      abs_of_pos (inv_pos.2 hpR), ← div_eq_mul_inv, le_div_iff₀ hpR]
    calc Real.log (D.R N) * (1 + Real.log (1 + D.R N)) * pilotRate d (D.R N)
        ≤ Real.log (D.R N) * (3 * Real.log (D.R N)) * pilotRate d (D.R N) := by gcongr
      _ = 3 * (pilotRate d (D.R N) * Real.log (D.R N) ^ 2) := by ring
      _ ≤ 3 := by linarith
  have hu := M.sqrtD_muAt_sub_isLittleOP hpil hc0 hrate hcp
  refine hu.of_norm_le 1 ?_
  filter_upwards [hnKpos] with N hnK0 ω
  have hsK : √(nK N) ≠ 0 := (Real.sqrt_pos.2 hnK0).ne'
  have h0 : (WithLp.toLp 2 ((Real.log (D.R N) / √(nK N)) • (sqrtD (D.K N) D.a *ᵥ
      (D.muAt bF (spectralMeasure volume f) (βt N ω) N ω - μ))) : EuclideanSpace ℝ (Fin (J + 1))) 0 =
      Real.log (D.R N) * (D.muAt bF (spectralMeasure volume f) (βt N ω) N ω 0 - μ 0) := by
    simp only [Pi.smul_apply, smul_eq_mul, sqrtD, mulVec_diagonal, Pi.sub_apply]
    rw [M.gramDiag_a_zero N]
    field_simp
    rfl
  rw [one_mul, ← h0]
  exact PiLp.norm_apply_le _ 0
end ContModelD

/-! ### Theorem `thm:unknownbeta` with `mu0` proved -/

/-- **The remaining hypothesis of Proposition `prop:onestep`**: steps (c)–(d) (`OneStepLinFacts`: `gram`, `fluct`,
`quad`), given the pilot rate. -/
def OneStepLinReduction (D : ContDesign d J) (f : Freq d → ℝ) [IsFiniteMeasure (spectralMeasure volume f)]
    (bF : ℝ → Fin (J + 1) → Freq d → ℝ) (βt : ℕ → (Freq d → ℝ) → ℝ) (β : ℝ) (μ : Fin (J + 1) → ℝ)
    (Ge : Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ) : Prop :=
  IsLittleOP (fun _ => gaussianField (spectralMeasure volume f)) atTop (fun N ω => βt N ω - β)
      (fun N => pilotRate d (D.R N)) →
    OneStepLinFacts D f bF βt β μ Ge

/-- **`OneStepReductionM` from `OneStepLinReduction`** under `ContModelD`: the field `mu0` is
`ContModelD.mu0_of_pilot`. -/
theorem OneStepLinReduction.toReductionM {D : ContDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ}
    {bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {𝓑 : Set ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}
    (M : ContModelD D f μ bF eF ℓ 𝓑 β γ γR) [IsFiniteMeasure (spectralMeasure volume f)]
    {βt : ℕ → (Freq d → ℝ) → ℝ} {Ge : Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ}
    (L : OneStepLinReduction D f bF βt β μ Ge) : OneStepReductionM D f bF βt β μ Ge := fun h =>
  ⟨L h, M.mu0_of_pilot h⟩
/-- **Theorem `thm:unknownbeta`, log-periodogram pilot**, under `ContModelD` with the hypotheses
`ExtRegressorCoreD`, `PilotCoreL`, `OneStepLinReduction` (steps (c)–(d) only). -/
theorem thm_unknownbeta_O (D : ContDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ) (𝓑 : Set ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ)
    (M : ContModelD D f μ bF eF ℓ 𝓑 β γ γR) (hB : ∀ j k, Measurable fun b => D.Bb bF b j k)
    (Ge : Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ) (X : ExtRegressorCoreD D (D.lamC bF β μ) Ge)
    [IsFiniteMeasure (spectralMeasure volume f)] {m : ℝ} (hm0 : 0 ≤ m) (hm : (d : ℝ) / 4 < m)
    (Fp : PilotCoreL D f β m)
    (OS : OneStepLinReduction D f bF (D.pilotLP (spectralMeasure volume f)) β μ Ge)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 2))}
    (hY : HasLaw Y (multivariateGaussian 0 ((μ 0 ^ 2 * D.kappa) • Ge⁻¹)) P') :
    Ge.PosDef ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.aE (D.lamC bF β μ) N))
        (WithLp.toLp 2 (D.errE bF (spectralMeasure volume f) (D.pilotLP (spectralMeasure volume f)) β μ N ω)))
      atTop Y (fun _ => gaussianField (spectralMeasure volume f)) P' :=
  thm_unknownbeta_M D f μ bF eF ℓ 𝓑 β γ γR M hB Ge X hm0 hm Fp (OneStepLinReduction.toReductionM (L := OS) M) hY
/-- **Theorem `thm:unknownbeta`, ratio pilot**, under `ContModelD` with `ExtRegressorCoreD`, `RatioPilotCoreL`,
`OneStepLinReduction`. -/
theorem thm_unknownbeta_O_ratio (D : ContDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ) (𝓑 : Set ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ)
    (M : ContModelD D f μ bF eF ℓ 𝓑 β γ γR) (hB : ∀ j k, Measurable fun b => D.Bb bF b j k)
    (Ge : Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ) (X : ExtRegressorCoreD D (D.lamC bF β μ) Ge)
    [IsFiniteMeasure (spectralMeasure volume f)] {m : ℝ} (hm0 : 0 ≤ m) (hm : (d : ℝ) / 4 < m)
    (Fp : RatioPilotCoreL D f β m)
    (OS : OneStepLinReduction D f bF (D.pilotRatio (spectralMeasure volume f)) β μ Ge)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 2))}
    (hY : HasLaw Y (multivariateGaussian 0 ((μ 0 ^ 2 * D.kappa) • Ge⁻¹)) P') :
    Ge.PosDef ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.aE (D.lamC bF β μ) N))
        (WithLp.toLp 2 (D.errE bF (spectralMeasure volume f) (D.pilotRatio (spectralMeasure volume f)) β μ N ω)))
      atTop Y (fun _ => gaussianField (spectralMeasure volume f)) P' :=
  thm_unknownbeta_M_ratio D f μ bF eF ℓ 𝓑 β γ γR M hB Ge X hm0 hm Fp (OneStepLinReduction.toReductionM (L := OS) M) hY
end Microergodic
