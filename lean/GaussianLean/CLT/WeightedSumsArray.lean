import Mathlib
import GaussianLean.CLT.CharFunEstimates

/-!
# CLT for weighted sums of i.i.d. variables (triangular arrays; paper: Lemma `lem:qf`)

Let `ν` be a probability law on `ℝ` with mean `0` and finite second moment `v = ∫ x² dν`.
For each `n`, let `Y n 0, …, Y n (m n - 1)` be independent with law `ν`, and let `τ n : Fin (m n) → ℝ`
be weights with `max_i |τ n i| → 0` and `∑ᵢ τ n i² → s`. Then
`∑ᵢ τ n i · Y n i ⇒ N(0, v s)` (`tendstoInDistribution_weighted_sum`).

This is the triangular-array (Lindeberg-type) central limit theorem for weighted sums; the proof
compares characteristic functions term by term (`charFun_sub_cexp_small`, `norm_prod_sub_prod_le`)
and concludes with Lévy's continuity theorem (`TendstoInDistribution.of_tendsto_charFun`).
The condition `max_i |τ n i| → 0` is written `∀ ε > 0, ∀ᶠ n in atTop, ∀ i, |τ n i| ≤ ε`.
-/

open MeasureTheory ProbabilityTheory Complex Filter
open scoped Real Topology NNReal

namespace GaussianLean

/-- Per-term estimate: `‖charFun ν u - exp(-v u²/2)‖ ≤ ε u²` for small `|u|`. -/
theorem charFun_sub_cexp_small (ν : Measure ℝ) [IsProbabilityMeasure ν] (h2 : MemLp id 2 ν)
    (h0 : ∫ x, x ∂ν = 0) {v : ℝ} (hv : ∫ x, x ^ 2 ∂ν = v) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ > 0, ∀ u : ℝ, |u| ≤ κ →
      ‖charFun ν u - cexp (-((v * u ^ 2 / 2 : ℝ) : ℂ))‖ ≤ ε * u ^ 2 := by
  have hv0 : 0 ≤ v := hv ▸ integral_nonneg fun x => sq_nonneg x
  obtain ⟨δ, hδ, hT⟩ := charFun_sub_taylor_small ν h2 h0 hv (ε := ε / 2) (by positivity)
  refine ⟨min δ (min (1 / (v + 1)) (ε / (2 * (v ^ 2 + 1)))), by positivity, fun u hu => ?_⟩
  have hu1 : |u| ≤ δ := hu.trans (min_le_left _ _)
  have hu2 : |u| ≤ 1 / (v + 1) := hu.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hu3 : |u| ≤ ε / (2 * (v ^ 2 + 1)) := hu.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hvu : v * |u| ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hu2; nlinarith [abs_nonneg u]
  have hule1 : |u| ≤ 1 := by
    have : 1 / (v + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have hw : |v * u ^ 2 / 2| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    have : u ^ 2 = |u| * |u| := by rw [sq, abs_mul_abs_self]
    rw [this]; nlinarith [abs_nonneg u]
  have hE := norm_cexp_neg_sub_le hw
  have hsplit : charFun ν u - cexp (-((v * u ^ 2 / 2 : ℝ) : ℂ)) =
      (charFun ν u - (1 - v * u ^ 2 / 2)) -
        (cexp (-((v * u ^ 2 / 2 : ℝ) : ℂ)) - (1 - ((v * u ^ 2 / 2 : ℝ) : ℂ))) := by
    push_cast; ring
  rw [hsplit]
  refine (norm_sub_le _ _).trans ?_
  have h1 := hT u hu1
  have h3 : (v * u ^ 2 / 2) ^ 2 ≤ ε / 2 * u ^ 2 := by
    have hu3' : |u| * (2 * (v ^ 2 + 1)) ≤ ε := by rwa [le_div_iff₀ (by positivity)] at hu3
    have : (v * u ^ 2 / 2) ^ 2 = (v ^ 2 * u ^ 2 / 4) * u ^ 2 := by ring
    rw [this]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg u)
    have hsq : u ^ 2 ≤ |u| := by
      rw [← sq_abs]; nlinarith [abs_nonneg u]
    nlinarith [sq_nonneg v, abs_nonneg u]
  linarith

/-- **Characteristic functions of weighted sums converge.** -/
theorem tendsto_prod_charFun_weighted (ν : Measure ℝ) [IsProbabilityMeasure ν] (h2 : MemLp id 2 ν)
    (h0 : ∫ x, x ∂ν = 0) {v : ℝ} (hv : ∫ x, x ^ 2 ∂ν = v) (m : ℕ → ℕ) (τ : (n : ℕ) → Fin (m n) → ℝ)
    (hmax : ∀ ε > 0, ∀ᶠ n in atTop, ∀ i, |τ n i| ≤ ε) {s : ℝ}
    (hsum : Tendsto (fun n => ∑ i, τ n i ^ 2) atTop (𝓝 s)) (t : ℝ) :
    Tendsto (fun n => ∏ i, charFun ν (τ n i * t)) atTop (𝓝 (cexp (-((v * s * t ^ 2 / 2 : ℝ) : ℂ)))) := by
  have hv0 : 0 ≤ v := hv ▸ integral_nonneg fun x => sq_nonneg x
  -- the Gaussian products
  set b : (n : ℕ) → Fin (m n) → ℂ := fun n i => cexp (-((v * (τ n i * t) ^ 2 / 2 : ℝ) : ℂ))
  have hb : ∀ n, ∏ i, b n i = cexp (-((v * (∑ i, τ n i ^ 2) * t ^ 2 / 2 : ℝ) : ℂ)) := by
    intro n
    simp only [b]
    rw [← Complex.exp_sum]
    congr 1
    rw [Finset.sum_neg_distrib]
    congr 1
    rw [← Complex.ofReal_sum]
    congr 1
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hbl : Tendsto (fun n => ∏ i, b n i) atTop (𝓝 (cexp (-((v * s * t ^ 2 / 2 : ℝ) : ℂ)))) := by
    simp_rw [hb]
    refine (Complex.continuous_exp.tendsto _).comp ?_
    refine Tendsto.neg (Complex.continuous_ofReal.continuousAt.tendsto.comp ?_)
    exact ((hsum.const_mul v).mul_const _).div_const _
  -- the difference tends to zero
  suffices hd : Tendsto (fun n => ‖∏ i, charFun ν (τ n i * t) - ∏ i, b n i‖) atTop (𝓝 0) by
    have := (tendsto_zero_iff_norm_tendsto_zero.mpr hd).add hbl
    simpa using this
  have hbdd : ∀ᶠ n in atTop, ∑ i, τ n i ^ 2 ≤ |s| + 1 :=
    hsum.eventually (ge_mem_nhds (by linarith [le_abs_self s]))
  set K : ℝ := t ^ 2 * (|s| + 1) + 1 with hK
  have hKpos : 0 < K := by positivity
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun n => lt_of_lt_of_le ha (norm_nonneg _), fun a ha => ?_⟩
  obtain ⟨κ, hκ, hest⟩ := charFun_sub_cexp_small ν h2 h0 hv (ε := a / (2 * K)) (by positivity)
  filter_upwards [hbdd, hmax (κ / (|t| + 1)) (by positivity)] with n hn hτ
  have hterm : ∀ i, ‖charFun ν (τ n i * t) - b n i‖ ≤ a / (2 * K) * (t ^ 2 * τ n i ^ 2) := by
    intro i
    have hu : |τ n i * t| ≤ κ := by
      rw [abs_mul]
      have h1 := hτ i
      rw [le_div_iff₀ (by positivity)] at h1
      nlinarith [abs_nonneg (τ n i), abs_nonneg t]
    have := hest _ hu
    simpa [b, mul_pow, mul_comm] using this
  have hprod := norm_prod_sub_prod_le Finset.univ (fun i => charFun ν (τ n i * t)) (b n)
    (fun i _ => norm_charFun_le_one _) (fun i _ => by
      simp only [b, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
      exact Real.exp_le_one_iff.mpr (by
        have : 0 ≤ v * (τ n i * t) ^ 2 / 2 := by positivity
        linarith))
  calc ‖∏ i, charFun ν (τ n i * t) - ∏ i, b n i‖
      ≤ ∑ i, a / (2 * K) * (t ^ 2 * τ n i ^ 2) := hprod.trans (Finset.sum_le_sum fun i _ => hterm i)
    _ = a / (2 * K) * (t ^ 2 * ∑ i, τ n i ^ 2) := by rw [← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ a / (2 * K) * K := by
        gcongr
        rw [hK]; nlinarith [sq_nonneg t]
    _ < a := by field_simp; linarith

variable {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)} {P : (n : ℕ) → Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)]
  {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **CLT for weighted sums of i.i.d. variables (triangular arrays).** For each `n`, let
`Y n i` (`i : Fin (m n)`) be independent real random variables with common law `ν` (mean `0`,
`∫ x² dν = v`), and weights `τ n i` with `max_i |τ n i| → 0` and `∑ᵢ τ n i² → s`. Then
`∑ᵢ τ n i · Y n i` converges in distribution to `Z ~ N(0, σ²)` with `σ² = v s`. -/
theorem tendstoInDistribution_weighted_sum (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (h2 : MemLp id 2 ν) (h0 : ∫ x, x ∂ν = 0) {v : ℝ} (hv : ∫ x, x ^ 2 ∂ν = v)
    (m : ℕ → ℕ) (Y : (n : ℕ) → Fin (m n) → Ω n → ℝ)
    (hind : ∀ n, iIndepFun (Y n) (P n)) (hlaw : ∀ n i, HasLaw (Y n i) ν (P n))
    (τ : (n : ℕ) → Fin (m n) → ℝ) (hmax : ∀ ε > 0, ∀ᶠ n in atTop, ∀ i, |τ n i| ≤ ε) {s : ℝ}
    (hsum : Tendsto (fun n => ∑ i, τ n i ^ 2) atTop (𝓝 s))
    {σ2 : ℝ≥0} (hσ : (σ2 : ℝ) = v * s) {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 σ2) P') :
    TendstoInDistribution (fun n ω => ∑ i, τ n i * Y n i ω) atTop Z P P' := by
  have hmeas : ∀ n i, AEMeasurable (Y n i) (P n) := fun n i => (hlaw n i).aemeasurable
  refine TendstoInDistribution.of_tendsto_charFun
    (fun n => Finset.aemeasurable_fun_sum _ fun i _ => (hmeas n i).const_mul _)
    hZ.aemeasurable fun t => ?_
  have hc : ∀ n, charFun ((P n).map (fun ω => ∑ i, τ n i * Y n i ω)) t =
      ∏ i, charFun ν (τ n i * t) := by
    intro n
    have hind' : iIndepFun (fun i ω => τ n i * Y n i ω) (P n) :=
      (hind n).comp (fun i (x : ℝ) => τ n i * x) (fun i => by fun_prop)
    rw [hind'.charFun_map_fun_sum_eq_prod (fun i => (hmeas n i).const_mul _)]
    rw [Finset.prod_apply]
    apply Finset.prod_congr rfl
    intro i _
    rw [charFun_map_mul_comp (hmeas n i), (hlaw n i).map_eq]
  simp_rw [hc]
  rw [hZ.map_eq, charFun_gaussianReal]
  convert tendsto_prod_charFun_weighted ν h2 h0 hv m τ hmax hsum t using 2
  rw [hσ]; push_cast; ring_nf

end GaussianLean
