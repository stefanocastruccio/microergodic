import GaussianLean.FeldmanHajek.ProductMartingale
import GaussianLean.FeldmanHajek.GaussRatio

/-!
# Feldman–Hájek, equivalence half: `∑ (λᵢ - 1)² < ∞ ⇒` equivalence of the Gaussian product measures

For variances `σ v : ℕ → ℝ≥0` (all nonzero), let `gaussPi v = infinitePi (fun i => N(0, v i))` on `ℕ → ℝ`.
If `∑ (vᵢ/σᵢ - 1)² < ∞` then `gaussPi v ≪ gaussPi σ` and `gaussPi σ ≪ gaussPi v`.

Proof. Split off the finitely many coordinates where `(vᵢ/σᵢ - 1)² > 1/2`: through the intermediate product `τ`
(`τᵢ = vᵢ` on those coordinates, `σᵢ` elsewhere), `gaussPi v ≪ gaussPi τ` because the likelihood-ratio martingale is
bounded in L² (`∫ Lₙ² ≤ exp(2 ∑ (vᵢ/σᵢ - 1)²)`), hence uniformly integrable (Mathlib's L¹ martingale convergence
theorem), and `gaussPi τ = L · gaussPi σ` with an explicit density depending on finitely many coordinates.
The reverse relation is the same statement with the roles of `σ, v` swapped, since `(σᵢ/vᵢ - 1)²` is summable too.
-/

namespace GaussianLean

open MeasureTheory ProbabilityTheory Filter Topology Measure
open scoped ENNReal NNReal

/-- The centred Gaussian product measure on `ℕ → ℝ` with independent coordinates of variances `v i`. -/
noncomputable abbrev gaussPi (v : ℕ → ℝ≥0) : Measure (ℕ → ℝ) := infinitePi (fun i => gaussianReal 0 (v i))

/-- L²-bounded case: if every ratio satisfies `(vᵢ/σᵢ - 1)² ≤ 1/2` and the squares are summable, then the
likelihood-ratio martingale is L²-bounded and `gaussPi v ≪ gaussPi σ`. -/
theorem gaussPi_absolutelyContinuous_of_le_half (σ v : ℕ → ℝ≥0) (hσ : ∀ i, σ i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (hhalf : ∀ i, ((v i : ℝ) / σ i - 1) ^ 2 ≤ 1 / 2)
    (hsum : Summable fun i => ((v i : ℝ) / σ i - 1) ^ 2) :
    gaussPi v ≪ gaussPi σ := by
  set t : ℕ → ℝ := fun i => ((v i : ℝ) / σ i - 1) ^ 2 with ht
  set g : ℕ → ℝ → ℝ := fun i => gaussRatio (σ i) (v i) with hg
  refine infinitePi_absolutelyContinuous_of_uniformIntegrable (g := g)
    (fun i => measurable_gaussRatio _ _) (fun i x => gaussRatio_nonneg _ _ _)
    (fun i => gaussianReal_eq_withDensity_gaussRatio (hσ i) (hv i)) ?_
  refine uniformIntegrable_of_lintegral_sq_le (fun n => measurable_cylDens (fun i => measurable_gaussRatio _ _) n)
    (M := ENNReal.ofReal (Real.exp (2 * ∑' i, t i))) ENNReal.ofReal_ne_top fun n => ?_
  rw [lintegral_cylDens_sq _ (fun i => measurable_gaussRatio _ _) (fun i x => gaussRatio_nonneg _ _ _)]
  calc ∏ i ∈ Finset.Iic n, ∫⁻ y, ENNReal.ofReal (g i y) ^ 2 ∂gaussianReal 0 (σ i)
      ≤ ∏ i ∈ Finset.Iic n, ENNReal.ofReal (Real.exp (2 * t i)) := by
        gcongr with i hi
        exact lintegral_gaussRatio_sq_le (hσ i) (hv i) (hhalf i)
    _ = ENNReal.ofReal (Real.exp (2 * ∑ i ∈ Finset.Iic n, t i)) := by
        rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le), ← Real.exp_sum, Finset.mul_sum]
    _ ≤ ENNReal.ofReal (Real.exp (2 * ∑' i, t i)) := by
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        have := hsum.sum_le_tsum (Finset.Iic n) (fun i _ => sq_nonneg _)
        linarith

/-- If the variances agree beyond `N`, the product measures have an explicit density (cylinder `≤ N`). -/
theorem gaussPi_absolutelyContinuous_of_eventually_eq (σ v : ℕ → ℝ≥0) (hσ : ∀ i, σ i ≠ 0)
    (hv : ∀ i, v i ≠ 0) (N : ℕ) (hN : ∀ i, N < i → v i = σ i) :
    gaussPi v ≪ gaussPi σ := by
  rw [gaussPi, infinitePi_eq_withDensity_of_eventually_one (g := fun i => gaussRatio (σ i) (v i))
    (fun i => measurable_gaussRatio _ _) (fun i x => gaussRatio_nonneg _ _ _)
    (fun i => gaussianReal_eq_withDensity_gaussRatio (hσ i) (hv i)) N
    (fun i hi x => by rw [hN i hi]; exact gaussRatio_self (by exact_mod_cast hσ i) x)]
  exact withDensity_absolutelyContinuous _ _

/-- **Feldman–Hájek, `HS ⇒ ≪`.** If `∑ (vᵢ/σᵢ - 1)² < ∞` then `gaussPi v ≪ gaussPi σ`. -/
theorem gaussPi_absolutelyContinuous (σ v : ℕ → ℝ≥0) (hσ : ∀ i, σ i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (hsum : Summable fun i => ((v i : ℝ) / σ i - 1) ^ 2) :
    gaussPi v ≪ gaussPi σ := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 hsum.tendsto_atTop_zero).2 (1 / 2) (by norm_num))
  set τ : ℕ → ℝ≥0 := fun i => if i < N then v i else σ i with hτ
  have hτ0 : ∀ i, τ i ≠ 0 := fun i => by simp only [hτ]; split_ifs; exacts [hv i, hσ i]
  have hratio : ∀ i, ((v i : ℝ) / τ i - 1) ^ 2 ≤ ((v i : ℝ) / σ i - 1) ^ 2 ∧
      ((v i : ℝ) / τ i - 1) ^ 2 ≤ 1 / 2 := by
    intro i
    simp only [hτ]
    split_ifs with h
    · rw [div_self (by exact_mod_cast hv i)]; norm_num; positivity
    · exact ⟨le_rfl, (hN i (not_lt.1 h)).le⟩
  have h1 : gaussPi v ≪ gaussPi τ :=
    gaussPi_absolutelyContinuous_of_le_half τ v hτ0 hv (fun i => (hratio i).2)
      (hsum.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => (hratio i).1))
  have h2 : gaussPi τ ≪ gaussPi σ :=
    gaussPi_absolutelyContinuous_of_eventually_eq σ τ hσ hτ0 N
      (fun i hi => by simp [hτ, not_lt.2 hi.le])
  exact h1.trans h2

/-- Summability of `(vᵢ/σᵢ - 1)²` is symmetric in `σ, v`. -/
theorem summable_ratio_symm (σ v : ℕ → ℝ≥0) (hσ : ∀ i, σ i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (hsum : Summable fun i => ((v i : ℝ) / σ i - 1) ^ 2) :
    Summable fun i => ((σ i : ℝ) / v i - 1) ^ 2 := by
  have hr : Tendsto (fun i => (v i : ℝ) / σ i) atTop (𝓝 1) := by
    have h0 : Tendsto (fun i => (v i : ℝ) / σ i - 1) atTop (𝓝 0) := by
      have := hsum.tendsto_atTop_zero
      have h' : Tendsto (fun i => |(v i : ℝ) / σ i - 1|) atTop (𝓝 0) := by
        have := this.sqrt
        simpa [Real.sqrt_sq_eq_abs] using this
      exact (tendsto_zero_iff_abs_tendsto_zero _).2 h'
    simpa using h0.add_const 1
  have hev : ∀ᶠ i in atTop, (1 / 2 : ℝ) < (v i : ℝ) / σ i :=
    (tendsto_order.1 hr).1 _ (by norm_num)
  refine Summable.of_norm_bounded_eventually_nat (hsum.mul_left 4) ?_
  filter_upwards [hev] with i hi
  have hσi : (0 : ℝ) < σ i := lt_of_le_of_ne (σ i).2 (by exact_mod_cast (hσ i).symm)
  have hvi : (0 : ℝ) < v i := lt_of_le_of_ne (v i).2 (by exact_mod_cast (hv i).symm)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have e : (σ i : ℝ) / v i - 1 = -((v i : ℝ) / σ i - 1) * ((σ i : ℝ) / v i) := by
    field_simp; ring
  rw [e, mul_pow, neg_sq]
  have hb : ((σ i : ℝ) / v i) ^ 2 ≤ 4 := by
    have : (σ i : ℝ) / v i < 2 := by
      rw [div_lt_iff₀ hvi]; rw [lt_div_iff₀ hσi] at hi; linarith
    have : 0 < (σ i : ℝ) / v i := by positivity
    nlinarith
  nlinarith [sq_nonneg ((v i : ℝ) / σ i - 1)]

/-- **Feldman–Hájek, `HS ⇒ equivalence`**, general reference variances. -/
theorem gaussPi_equivalent (σ v : ℕ → ℝ≥0) (hσ : ∀ i, σ i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (hsum : Summable fun i => ((v i : ℝ) / σ i - 1) ^ 2) :
    gaussPi v ≪ gaussPi σ ∧ gaussPi σ ≪ gaussPi v :=
  ⟨gaussPi_absolutelyContinuous σ v hσ hv hsum,
    gaussPi_absolutelyContinuous v σ hv hσ (summable_ratio_symm σ v hσ hv hsum)⟩

/-- **Feldman–Hájek, `HS ⇒ equivalence`**, standard reference: if `∑ (λᵢ - 1)² < ∞` then
`⊗ N(0, λᵢ)` and `⊗ N(0, 1)` are mutually absolutely continuous. -/
theorem gaussPi_equivalent_one (lam : ℕ → ℝ≥0) (hlam : ∀ i, lam i ≠ 0)
    (hsum : Summable fun i => ((lam i : ℝ) - 1) ^ 2) :
    gaussPi lam ≪ gaussPi (fun _ => 1) ∧ gaussPi (fun _ => 1) ≪ gaussPi lam :=
  gaussPi_equivalent (fun _ => 1) lam (fun _ => one_ne_zero) hlam (by simpa using hsum)

end GaussianLean
