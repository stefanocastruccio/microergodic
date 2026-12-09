import Mathlib
import Microergodic.Theorem4.StepsCDTaylor

/-!
# Steps (c)–(d) of Proposition `prop:onestep`: the probabilistic inputs
(paper: proof of Proposition `prop:onestep`, (d): "`S'(β)` is a fixed linear statistic, so Step 2 of
Section `sec:proofs` gives `Var S'(β) ≤ C∑_kΦ'_k(β)²`"; "use the crude bound … whose expectation is …")

With `e_k = Z⁰_k - a(k)ᵀμ`, `Z⁰_k = |X_k|²/B_0(k)`, under `ContModelD`:

* `ContModelD.linStat_isBigOP`: **linear statistics** with deterministic weights, `∑_k c_k e_k = O_P(s_N)` whenever
  `∑_k c_k² ≤ s_N²` (Isserlis, `Cov(Z⁰_k, Z⁰_ℓ) = (|r_{kℓ}|² + |p_{kℓ}|²)E Z⁰_k E Z⁰_ℓ`; the Schur test with the row
  sums of Lemma `lem:loc`; Chebyshev; and the bias `∑_k c_kϱ_k`, `∑_kϱ_k² < ∞` by (C3), `γ_R > d/2`);
* `ContModelD.absStat_isBigOP`: **the crude bound**, `∑_k E_k|e_k| = O_P(∑_k E_k)` for deterministic `E_k ≥ 0`
  (Markov, `E|e_k| ≤ C`).
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean Finset Metric
open scoped Real Topology ENNReal ComplexConjugate

namespace Microergodic

set_option linter.unusedSectionVars false

/-- **Markov with a scale**: nonnegative `X_N` with `E X_N ≤ C s_N`, `s_N > 0`, is `O_P(s_N)`. -/
theorem isBigOP_of_integral_le_mul {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hX0 : ∀ N ω, 0 ≤ X N ω) (hint : ∀ N, Integrable (X N) P) {s : ℕ → ℝ}
    (hs : ∀ᶠ N in atTop, 0 < s N) {C : ℝ} (hE : ∀ᶠ N in atTop, ∫ ω, X N ω ∂P ≤ C * s N) :
    IsBigOP (fun _ => P) atTop X s := by
  set W : ℕ → Ω → ℝ := fun N ω => X N ω / |s N|
  have hW : IsBigOP (fun _ => P) atTop W 1 := by
    refine isBigOP_of_integral_le (P := fun _ => P) (fun N ω => div_nonneg (hX0 N ω) (abs_nonneg _))
      (Eventually.of_forall fun N => (hint N).div_const _) (C := C) ?_
    filter_upwards [hs, hE] with N hsN hEN
    show ∫ ω, X N ω / |s N| ∂P ≤ C
    rw [integral_div, abs_of_pos hsN, div_le_iff₀ hsN]; exact hEN
  have h := (isBigOP_of_isBigO (P := fun _ => P) (Asymptotics.isBigO_refl s atTop)).smul hW
  rw [mul_one] at h
  refine h.of_norm_le 1 ?_
  filter_upwards [hs] with N hsN ω
  simp only [W, smul_eq_mul, Real.norm_eq_abs, one_mul, abs_of_pos hsN]
  rw [abs_mul, abs_of_pos hsN, abs_div, abs_of_pos hsN]
  field_simp
  exact le_rfl

variable {d J : ℕ}

/-- `e_k = |X_k|²/B_0(k) - a(k)ᵀμ`. -/
noncomputable def ContDesign.eZ (D : ContDesign d J) (μs : Measure (Freq d)) [IsFiniteMeasure μs]
    (μ : Fin (J + 1) → ℝ) (k : Fin d → ℤ) (ω : Freq d → ℝ) : ℝ :=
  ‖D.X μs k ω‖ ^ 2 / D.B0 k - D.a k ⬝ᵥ μ

namespace ContModelD

variable {D : ContDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ}
  {𝓑 : Set ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : ContModelD D f μ bF eF ℓ 𝓑 β γ γR)
include M

variable [IsFiniteMeasure (spectralMeasure volume f)]

/-- **Isserlis for the coefficients**: `Cov(|X_k|², |X_ℓ|²) = |Σ_{kℓ}|² + |Π_{kℓ}|²` on `𝒦_N`. -/
lemma cov_normSq_X (N : ℕ) {k l : Fin d → ℤ} (hk : k ∈ D.K N) (hl : l ∈ D.K N) :
    cov[fun ω => ‖D.X (spectralMeasure volume f) k ω‖ ^ 2, fun ω => ‖D.X (spectralMeasure volume f) l ω‖ ^ 2;
      gaussianField (spectralMeasure volume f)] =
      ‖coefCov (D.S (spectralMeasure volume f) N) (D.w N k) (D.w N l)‖ ^ 2 +
        ‖coefPCov (D.S (spectralMeasure volume f) N) (D.w N k) (D.w N l)‖ ^ 2 := by
  have h1 : coefCov (D.S (spectralMeasure volume f) N) (D.w N k) (D.w N l) =
      ∫ ω, (f ω : ℂ) * (taperFT volume D.χ (freqPt D.L k - ω) * conj (taperFT volume D.χ (freqPt D.L l - ω))) := by
    unfold ContDesign.S ContDesign.w ContDesign.ξ
    rw [coefCov_dataW _ _ (M.model.hasGaussianLaw_reIm _) hk hl]
    exact covCoeff_density M.model.f_int M.model.f_nonneg M.model.f_even M.model.chi_integrable _ _
  have h2 : coefPCov (D.S (spectralMeasure volume f) N) (D.w N k) (D.w N l) =
      ∫ ω, (f ω : ℂ) * (taperFT volume D.χ (freqPt D.L k - ω) * taperFT volume D.χ (freqPt D.L l + ω)) := by
    unfold ContDesign.S ContDesign.w ContDesign.ξ
    rw [coefPCov_dataW _ _ (M.model.hasGaussianLaw_reIm _) hk hl]
    exact pcovCoeff_density M.model.f_int M.model.f_nonneg M.model.f_even M.model.chi_integrable _ _
  rw [h1, h2]
  exact covariance_normSq_fourierCoeff_density M.model.f_int M.model.f_nonneg M.model.f_even
    M.model.chi_integrable _ _
/-- `Z⁰_k = |X_k|²/B_0(k)` is in `L²`. -/
lemma memLp_Z0 (k : Fin d → ℤ) :
    MemLp (fun ω => (D.B0 k)⁻¹ * ‖D.X (spectralMeasure volume f) k ω‖ ^ 2) 2
      (gaussianField (spectralMeasure volume f)) :=
  (memLp_normSq_fieldIntegralC (spectralMeasure volume f) volume
    (integrable_coeffWeight M.model.chi_integrable (freqPt D.L k))).const_mul _
/-- **Linear statistics**: `∑_k c_k e_k = O_P(s_N)` whenever `∑_k c_k² ≤ s_N²`. -/
theorem linStat_isBigOP {c : ℕ → (Fin d → ℤ) → ℝ} {s : ℕ → ℝ} (hs : ∀ᶠ N in atTop, 0 < s N)
    (hc : ∀ᶠ N in atTop, ∑ k ∈ D.K N, c N k ^ 2 ≤ s N ^ 2) :
    IsBigOP (fun _ => gaussianField (spectralMeasure volume f)) atTop
      (fun N ω => ∑ k ∈ D.K N, c N k * D.eZ (spectralMeasure volume f) μ k ω) s := by
  have S := M.model.smoothingFacts (M.model.gradFact (M.model.basisRegular M.assC2))
  obtain ⟨CZ, hCZ⟩ := M.meanZ_le
  obtain ⟨CW, hCW⟩ := M.model.loc_kernel S
  obtain ⟨η, hη, hrem⟩ := M.model.remainder S
  set CZ' := max CZ 0
  set CW' := max CW 0
  set Z0 : (Fin d → ℤ) → (Freq d → ℝ) → ℝ := fun k ω => (D.B0 k)⁻¹ * ‖D.X (spectralMeasure volume f) k ω‖ ^ 2
  -- `0 ≤ E Z⁰_k ≤ C_Z`
  have hv : ∀ N, ∀ k ∈ D.K N, 0 < coefVar (D.S (spectralMeasure volume f) N) (D.w N) k := fun N k hk => by
    rw [M.model.coefVar_eq N hk]; exact M.model.locVar_pos _
  have hvB : ∀ N, ∀ k ∈ D.K N, 0 ≤ coefVar (D.S (spectralMeasure volume f) N) (D.w N) k / D.B0 k ∧
      coefVar (D.S (spectralMeasure volume f) N) (D.w N) k / D.B0 k ≤ CZ' := fun N k hk => by
    refine ⟨div_nonneg (hv N k hk).le (M.model.B0_pos k).le, ?_⟩
    rw [M.model.coefVar_eq N hk]; exact (hCZ N k hk).trans (le_max_left _ _)
  -- the covariance bound
  have hcov : ∀ N, ∀ k ∈ D.K N, ∀ l ∈ D.K N, |cov[Z0 k, Z0 l; (gaussianField (spectralMeasure volume f))]| ≤
      CZ' ^ 2 * (rSq (D.S (spectralMeasure volume f) N) (D.w N) k l + pSq (D.S (spectralMeasure volume f) N) (D.w N) k l) := by
    intro N k hk l hl
    have e : cov[Z0 k, Z0 l; (gaussianField (spectralMeasure volume f))] = (rSq (D.S (spectralMeasure volume f) N) (D.w N) k l + pSq (D.S (spectralMeasure volume f) N) (D.w N) k l) *
        (coefVar (D.S (spectralMeasure volume f) N) (D.w N) k / D.B0 k) * (coefVar (D.S (spectralMeasure volume f) N) (D.w N) l / D.B0 l) := by
      simp only [Z0]
      rw [covariance_const_mul_left, covariance_const_mul_right, M.cov_normSq_X N hk hl]
      have hk0 := (hv N k hk).ne'
      have hl0 := (hv N l hl).ne'
      have hBk := (M.model.B0_pos k).ne'
      have hBl := (M.model.B0_pos l).ne'
      simp only [rSq, pSq]
      field_simp
    rw [e]
    obtain ⟨h1, h2⟩ := hvB N k hk
    obtain ⟨h3, h4⟩ := hvB N l hl
    have hK0 : 0 ≤ rSq (D.S (spectralMeasure volume f) N) (D.w N) k l + pSq (D.S (spectralMeasure volume f) N) (D.w N) k l := (hCW N).2.1 k l
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg hK0 h1) h3)]
    calc _ ≤ (rSq (D.S (spectralMeasure volume f) N) (D.w N) k l + pSq (D.S (spectralMeasure volume f) N) (D.w N) k l) * CZ' * CZ' := by gcongr
      _ = _ := by ring
  -- the variance
  set Z : ℕ → (Freq d → ℝ) → ℝ := fun N ω => ∑ k ∈ D.K N, c N k * Z0 k ω
  have hZ : ∀ N, MemLp (Z N) 2 (gaussianField (spectralMeasure volume f)) := fun N => memLp_finsetSum _ fun k _ => (M.memLp_Z0 k).const_mul _
  have hV : ∀ᶠ N in atTop, Var[Z N; (gaussianField (spectralMeasure volume f))] ≤ (CZ' ^ 2 * CW') * s N ^ 2 := by
    filter_upwards [hc] with N hcN
    have h := variance_weighted_sum_le (P := gaussianField (spectralMeasure volume f)) (D.K N) Z0 (fun k _ => M.memLp_Z0 k) (c N)
      (fun k l => rSq (D.S (spectralMeasure volume f) N) (D.w N) k l + pSq (D.S (spectralMeasure volume f) N) (D.w N) k l) (C := CZ' ^ 2) (ρ := CW')
      (sq_nonneg _) (hCW N).2.1 (hCW N).1 (hcov N) (fun k hk => ((hCW N).2.2 k hk).trans (le_max_left _ _))
    refine h.trans ?_
    exact mul_le_mul_of_nonneg_left hcN (mul_nonneg (sq_nonneg _) (le_max_right _ _))
  have h1 := isBigOP_of_variance_le Z hZ s hs hV
  -- the bias
  set bias : ℕ → ℝ := fun N => ∫ ω, Z N ω ∂(gaussianField (spectralMeasure volume f)) - ∑ k ∈ D.K N, c N k * (D.a k ⬝ᵥ μ)
  set Tη := ∑' k, η k ^ 2
  have hTη : 0 ≤ Tη := tsum_nonneg fun k => sq_nonneg _
  have hbias : bias =O[atTop] s := by
    refine Asymptotics.IsBigO.of_bound (√Tη) ?_
    filter_upwards [hs, hc] with N hsN hcN
    have hint : ∫ ω, Z N ω ∂(gaussianField (spectralMeasure volume f)) = ∑ k ∈ D.K N, c N k * (coefVar (D.S (spectralMeasure volume f) N) (D.w N) k / D.B0 k) := by
      simp only [Z, Z0]
      rw [integral_finsetSum _ fun k _ => ((M.memLp_Z0 k).integrable one_le_two).const_mul _]
      refine sum_congr rfl fun k hk => ?_
      rw [integral_const_mul, integral_const_mul, M.model.integral_normSq_X, M.model.coefVar_eq N hk]
      ring
    have e : bias N = ∑ k ∈ D.K N, c N k * (coefVar (D.S (spectralMeasure volume f) N) (D.w N) k / D.B0 k - D.a k ⬝ᵥ μ) := by
      simp only [bias]; rw [hint, ← sum_sub_distrib]; exact sum_congr rfl fun k _ => by ring
    rw [e, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hsN]
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt (D.K N) (fun k => |c N k|) (fun k => η k)
    calc |∑ k ∈ D.K N, c N k * (coefVar (D.S (spectralMeasure volume f) N) (D.w N) k / D.B0 k - D.a k ⬝ᵥ μ)|
        ≤ ∑ k ∈ D.K N, |c N k| * η k := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hrem N k hk) (abs_nonneg _)
      _ ≤ √(∑ k ∈ D.K N, |c N k| ^ 2) * √(∑ k ∈ D.K N, η k ^ 2) := hcs
      _ ≤ s N * √Tη := by
          gcongr
          · rw [Real.sqrt_le_left hsN.le]; simpa only [sq_abs] using hcN
          · exact hη.sum_le_tsum _ (fun k _ => sq_nonneg _)
      _ = √Tη * s N := by ring
  have h2 := isBigOP_of_isBigO (P := fun _ => gaussianField (spectralMeasure volume f)) hbias
  refine (h1.add h2).congr_norm (Eventually.of_forall fun N ω => ?_)
  congr 1
  simp only [Z, Z0, bias, ContDesign.eZ, mul_sub, sum_sub_distrib]
  have : ∀ k ∈ D.K N, c N k * ((D.B0 k)⁻¹ * ‖D.X (spectralMeasure volume f) k ω‖ ^ 2) = c N k * (‖D.X (spectralMeasure volume f) k ω‖ ^ 2 / D.B0 k) :=
    fun k _ => by ring
  rw [sum_congr rfl this]
  ring
/-- **The crude bound**: `∑_k E_k|e_k| = O_P(s_N)` whenever `E_k ≥ 0` and `∑_k E_k ≤ s_N`. -/
theorem absStat_isBigOP {E : ℕ → (Fin d → ℤ) → ℝ} (hE : ∀ N k, 0 ≤ E N k) {s : ℕ → ℝ}
    (hs : ∀ᶠ N in atTop, 0 < s N) (hEs : ∀ᶠ N in atTop, ∑ k ∈ D.K N, E N k ≤ s N) :
    IsBigOP (fun _ => gaussianField (spectralMeasure volume f)) atTop
      (fun N ω => ∑ k ∈ D.K N, E N k * |D.eZ (spectralMeasure volume f) μ k ω|) s := by
  obtain ⟨CZ, hCZ⟩ := M.meanZ_le
  obtain ⟨ε₀, hε₀, K, hK0, hpert⟩ := M.perturb_K
  set Ma := (∑ j, |μ j|) * K
  set CZ' := max CZ 0
  have hint : ∀ k, Integrable (fun ω => |D.eZ (spectralMeasure volume f) μ k ω|) (gaussianField (spectralMeasure volume f)) := fun k =>
    (((M.model.integrable_normSq_X k).div_const _).sub (integrable_const _)).abs
  refine isBigOP_of_integral_le_mul (fun N ω => sum_nonneg fun k _ => mul_nonneg (hE N k) (abs_nonneg _))
    (fun N => integrable_finsetSum _ fun k _ => (hint k).const_mul _) hs (C := CZ' + Ma) ?_
  filter_upwards [hs, hEs] with N hsN hEN
  rw [integral_finsetSum _ fun k _ => (hint k).const_mul _]
  have hk : ∀ k ∈ D.K N, ∫ ω, E N k * |D.eZ (spectralMeasure volume f) μ k ω| ∂(gaussianField (spectralMeasure volume f)) ≤ E N k * (CZ' + Ma) := by
    intro k hk
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (hE N k)
    have ha : |D.a k ⬝ᵥ μ| ≤ Ma := by
      obtain ⟨-, ha, -⟩ := hpert N β (by simpa using hε₀) (by simp) (by simp) k hk
      simp only [dotProduct, Ma]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [sum_mul]
      refine sum_le_sum fun j _ => ?_
      rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_left (ha j) (abs_nonneg _)
    have hpt : ∀ ω, |D.eZ (spectralMeasure volume f) μ k ω| ≤ ‖D.X (spectralMeasure volume f) k ω‖ ^ 2 / D.B0 k + Ma := fun ω => by
      have h0 : 0 ≤ ‖D.X (spectralMeasure volume f) k ω‖ ^ 2 / D.B0 k := div_nonneg (sq_nonneg _) (M.model.B0_pos k).le
      simp only [ContDesign.eZ]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg h0]; linarith
    have hint2 : Integrable (fun ω => ‖D.X (spectralMeasure volume f) k ω‖ ^ 2 / D.B0 k + Ma)
        (gaussianField (spectralMeasure volume f)) := ((M.model.integrable_normSq_X k).div_const _).add (integrable_const _)
    calc ∫ ω, |D.eZ (spectralMeasure volume f) μ k ω| ∂(gaussianField (spectralMeasure volume f)) ≤ ∫ ω, (‖D.X (spectralMeasure volume f) k ω‖ ^ 2 / D.B0 k + Ma) ∂(gaussianField (spectralMeasure volume f)) :=
          integral_mono (hint k) hint2 hpt
      _ = locVar f D.A (freqPt D.L k) / D.B0 k + Ma := by
          rw [integral_add ((M.model.integrable_normSq_X k).div_const _) (integrable_const _), integral_div,
            M.model.integral_normSq_X, integral_const]
          simp
      _ ≤ CZ' + Ma := by linarith [hCZ N k hk, le_max_left CZ 0]
  have hMa : 0 ≤ CZ' + Ma := add_nonneg (le_max_right _ _) (mul_nonneg (sum_nonneg fun j _ => abs_nonneg _) hK0)
  calc ∑ k ∈ D.K N, ∫ ω, E N k * |D.eZ (spectralMeasure volume f) μ k ω| ∂(gaussianField (spectralMeasure volume f)) ≤ ∑ k ∈ D.K N, E N k * (CZ' + Ma) := sum_le_sum hk
    _ = (CZ' + Ma) * ∑ k ∈ D.K N, E N k := by rw [← sum_mul, mul_comm]
    _ ≤ (CZ' + Ma) * s N := mul_le_mul_of_nonneg_left hEN hMa
end ContModelD

end Microergodic
