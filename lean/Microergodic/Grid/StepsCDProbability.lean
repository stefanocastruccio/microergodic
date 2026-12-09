import Mathlib
import Microergodic.Grid.StepsCDTaylor
import GaussianLean.PeriodogramRegression.LinearStatistics
import GaussianLean.Asymptotics.StochasticOrderHelpers

/-!
# Steps (c)–(d) on the grid: the probabilistic inputs
(paper: proof of Proposition `prop:onestep`, (d): "`S'(β)` is a fixed linear statistic, so Step 2 of
Section `sec:proofs` gives `Var S'(β) ≤ C∑_kΦ'_k(β)²`"; "use the crude bound …"; Section `app:gridbeta`: "Lemmas
`lem:loc`, `lem:smooth` and `lem:locstat` hold uniformly in `h`")

With `e_k = Z⁰_k - a^h(k)ᵀμ`, `Z⁰_k = |X^h_k|²/B^h_0(k)` (`GridDesign.eZ`), for data `ξ_N ~ N(0, S_N)`:

* `GridModelD.meanZ_le`: `0 ≤ E Z⁰_k = v^h_k/B^h_0(k) ≤ C` on `𝒦_N` (`v^h = ∑_jμ_jB^h_j + v^h_{R̃}`, (C1), (C3));
* `GridModelD.linStat_isBigOP`: **linear statistics**, `∑_k c_k e_k = O_P(s_N)` whenever `∑_k c_k² ≤ s_N²`
  (Isserlis for `∑_k c_k|X^h_k|²` (`variance_sum_normSq_coefVal`), the Schur test with the uniform localization
  kernel `|r_{kℓ}|² + |p_{kℓ}|²` (`loc_kernel`), Chebyshev, and the bias `∑_kc_kϱ_k` with `∑_kϱ_k² < ∞`);
* `GridModelD.absStat_isBigOP`: **the crude bound**, `∑_k E_k|e_k| = O_P(s_N)` when `∑_k E_k ≤ s_N` (Markov).

`isBigOP_of_integral_le_mul'` is general and lives in `GaussianLean/Asymptotics/StochasticOrderHelpers.lean`.
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean Finset Metric
open scoped Real Topology ENNReal

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d J : ℕ}

/-- `e_k = |X^h_k|²/B^h_0(k) - a^h(k)ᵀμ`. -/
noncomputable def GridDesign.eZ (D : GridDesign d J) (μ : Fin (J + 1) → ℝ) (N : ℕ) (k : Fin d → ℤ)
    (y : Fin (D.n N) → ℝ) : ℝ :=
  Complex.normSq (coefVal (D.w N k) y) / D.B0 N k - D.a N k ⬝ᵥ μ

namespace GridModelD

variable {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ}
  {𝓑 : Set ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : GridModelD D f μ bF eF ℓ 𝓑 β γ γR)
include M

lemma S_psd (N : ℕ) : (D.S f N).PosSemidef :=
  gridCov_posSemidef (fun ω => (M.P.positivity.f_pos ω).le) M.P.positivity.f_int _

lemma coefVar_eq_gridB (N : ℕ) (k : Fin d → ℤ) :
    coefVar (D.S f N) (D.w N) k = gridB f D.χ (D.h N) (D.t N) (freqPt D.L k) := rfl

/-- `v^h_k/B^h_0(k) = a^h(k)ᵀμ + ϱ^h_k`. -/
lemma var_div_B0 (N : ℕ) (k : Fin d → ℤ) :
    coefVar (D.S f N) (D.w N) k / D.B0 N k = D.a N k ⬝ᵥ μ +
      gridB (f - ∑ j, μ j • D.b j) D.χ (D.h N) (D.t N) (freqPt D.L k) / D.B0 N k := by
  have hb := M.P.positivity.b_int
  have hR : Integrable (f - ∑ j, μ j • D.b j) :=
    M.P.positivity.f_int.sub (integrable_finsetSum' _ fun j _ => (hb j).smul (μ j))
  have hdec := gridVar_eq D.b hb μ (f - ∑ j, μ j • D.b j) hR D.χ (D.h N) (D.t N) (freqPt D.L k)
  rw [add_sub_cancel] at hdec
  rw [M.coefVar_eq_gridB, hdec, add_div, Finset.sum_div]
  congr 1
  simp only [dotProduct, GridDesign.a, GridDesign.B0]
  exact sum_congr rfl fun j _ => by ring

/-- `0 ≤ E Z⁰_k = v^h_k/B^h_0(k) ≤ C_Z` on `𝒦_N`. -/
lemma meanZ_le : ∃ CZ ≥ 0, ∀ N, ∀ k ∈ D.K N,
    0 ≤ coefVar (D.S f N) (D.w N) k / D.B0 N k ∧ coefVar (D.S f N) (D.w N) k / D.B0 N k ≤ CZ := by
  obtain ⟨A, hA⟩ := M.P.positivity.regressor_bdd
  obtain ⟨C3, hC3⟩ := M.P.C3_of_window M.P.gridWindowFacts
  have hK0 := M.P.design.K0_pos
  have hγR : 0 ≤ γR := M.P.gammaR_nonneg
  set CZ := (∑ j, |μ j|) * |A| + |C3| * D.K₀ ^ (-γR)
  refine ⟨CZ, by positivity, fun N k hk => ⟨div_nonneg (M.P.positivity.var_pos N k hk).le
    (M.P.positivity.B0_pos N k).le, ?_⟩⟩
  rw [M.var_div_B0 N k]
  have hk0 : D.K₀ ≤ ‖freqPt D.L k‖ := (norm_freq_bounds D M.P.design.L_pos hk).1
  have hx : 0 < ‖freqPt D.L k‖ := lt_of_lt_of_le hK0 hk0
  have h1 : D.a N k ⬝ᵥ μ ≤ (∑ j, |μ j|) * |A| := by
    simp only [dotProduct]
    rw [Finset.sum_mul]
    refine sum_le_sum fun j _ => ?_
    calc D.a N k j * μ j ≤ |D.a N k j * μ j| := le_abs_self _
      _ = |μ j| * |D.a N k j| := by rw [abs_mul, mul_comm]
      _ ≤ |μ j| * |A| := mul_le_mul_of_nonneg_left ((hA N k hk j).trans (le_abs_self _)) (abs_nonneg _)
  have h2 := (le_abs_self _).trans ((hC3 N k hk).trans (mul_le_mul (le_abs_self C3)
    (Real.rpow_le_rpow_of_nonpos hK0 hk0 (by linarith)) (Real.rpow_nonneg hx.le _) (abs_nonneg _)))
  linarith

/-- `|a^h(k)ᵀμ| ≤ M_a` on `𝒦_N`. -/
lemma dot_le : ∃ Ma ≥ 0, ∀ N, ∀ k ∈ D.K N, |D.a N k ⬝ᵥ μ| ≤ Ma := by
  obtain ⟨A, hA⟩ := M.P.positivity.regressor_bdd
  refine ⟨(∑ j, |μ j|) * |A|, by positivity, fun N k hk => ?_⟩
  simp only [dotProduct]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left ((hA N k hk j).trans (le_abs_self _)) (abs_nonneg _)

variable {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
  [∀ N, IsProbabilityMeasure (P N)] (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))

omit [∀ N, IsProbabilityMeasure (P N)] in
lemma integrable_normSq (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N)) (N : ℕ)
    (k : Fin d → ℤ) : Integrable (fun ω => Complex.normSq (coefVal (D.w N k) (ξ N ω).ofLp)) (P N) :=
  (hξ N).integrable_comp (f := fun x : EuclideanSpace ℝ (Fin (D.n N)) => Complex.normSq (coefVal (D.w N k) x.ofLp))
    ((memLp_normSq_coefVal _ _).integrable one_le_two)

omit [∀ N, IsProbabilityMeasure (P N)] in
lemma integral_normSq (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N)) (N : ℕ)
    (k : Fin d → ℤ) : ∫ ω, Complex.normSq (coefVal (D.w N k) (ξ N ω).ofLp) ∂(P N) = coefVar (D.S f N) (D.w N) k := by
  have h := (hξ N).integral_comp (f := fun x : EuclideanSpace ℝ (Fin (D.n N)) =>
    Complex.normSq (coefVal (D.w N k) x.ofLp)) (continuous_normSq_coefVal _).aestronglyMeasurable
  rw [integral_normSq_coefVal (M.S_psd N)] at h
  exact h

/-- **Linear statistics on the grid**: `∑_k c_k e_k = O_P(s_N)` whenever `∑_k c_k² ≤ s_N²`. -/
theorem linStat_isBigOP (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N))
    {c : ℕ → (Fin d → ℤ) → ℝ} {s : ℕ → ℝ} (hs : ∀ᶠ N in atTop, 0 < s N)
    (hc : ∀ᶠ N in atTop, ∑ k ∈ D.K N, c N k ^ 2 ≤ s N ^ 2) :
    IsBigOP P atTop (fun N ω => ∑ k ∈ D.K N, c N k * D.eZ μ N k (ξ N ω).ofLp) s := by
  obtain ⟨CZ, hCZ0, hCZ⟩ := M.meanZ_le
  obtain ⟨CW, hCW⟩ := M.loc_kernel
  obtain ⟨C3, hC3⟩ := M.P.C3_of_window M.P.gridWindowFacts
  have hγR : (d : ℝ) < 2 * γR := by linarith [M.P.gammaR]
  have hT := summable_remainder_bound (d := d) M.P.design.L_pos C3 γR hγR
  set T := ∑' m, (C3 * ‖freqPt D.L m‖ ^ (-γR)) ^ 2
  have hT0 : 0 ≤ T := tsum_nonneg fun m => sq_nonneg _
  set CW' := max CW 0
  -- the statistic on the canonical space
  set Zf : (N : ℕ) → EuclideanSpace ℝ (Fin (D.n N)) → ℝ := fun N x =>
    ∑ k ∈ D.K N, c N k / D.B0 N k * Complex.normSq (coefVal (D.w N k) x.ofLp)
  have hZm : ∀ N, MemLp (Zf N) 2 (multivariateGaussian 0 (D.S f N)) := fun N =>
    memLp_sum_normSq_coefVal _ _ _ _
  have hvar : ∀ᶠ N in atTop, Var[Zf N; multivariateGaussian 0 (D.S f N)] ≤ (CZ ^ 2 * CW') * s N ^ 2 := by
    filter_upwards [hc] with N hcN
    rw [variance_sum_normSq_coefVal (M.S_psd N)]
    set v := fun k => coefVar (D.S f N) (D.w N) k
    set W := fun k l => rSq (D.S f N) (D.w N) k l + pSq (D.S f N) (D.w N) k l
    have hpt : ∀ k ∈ D.K N, ∀ l ∈ D.K N, c N k / D.B0 N k * (c N l / D.B0 N l) *
        (‖coefCov (D.S f N) (D.w N k) (D.w N l)‖ ^ 2 + ‖coefPCov (D.S f N) (D.w N k) (D.w N l)‖ ^ 2) ≤
        CZ ^ 2 * (|c N k| * |c N l| * W k l) := by
      intro k hk l hl
      have hvk := M.P.positivity.var_pos N k hk
      have hvl := M.P.positivity.var_pos N l hl
      have hBk := M.P.positivity.B0_pos N k
      have hBl := M.P.positivity.B0_pos N l
      have e : c N k / D.B0 N k * (c N l / D.B0 N l) *
          (‖coefCov (D.S f N) (D.w N k) (D.w N l)‖ ^ 2 + ‖coefPCov (D.S f N) (D.w N k) (D.w N l)‖ ^ 2) =
          c N k * c N l * (v k / D.B0 N k) * (v l / D.B0 N l) * W k l := by
        simp only [W, v, rSq, pSq]
        field_simp
      rw [e]
      obtain ⟨h1, h2⟩ := hCZ N k hk
      obtain ⟨h3, h4⟩ := hCZ N l hl
      have hW0 : 0 ≤ W k l := (hCW N).2.1 k l
      calc c N k * c N l * (v k / D.B0 N k) * (v l / D.B0 N l) * W k l
          ≤ |c N k * c N l * (v k / D.B0 N k) * (v l / D.B0 N l) * W k l| := le_abs_self _
        _ = |c N k| * |c N l| * (v k / D.B0 N k) * (v l / D.B0 N l) * W k l := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h3, abs_of_nonneg hW0]
        _ ≤ |c N k| * |c N l| * CZ * CZ * W k l := by gcongr
        _ = CZ ^ 2 * (|c N k| * |c N l| * W k l) := by ring
    have hschur := sum_mul_mul_le_schur (D.K N) (c N) W (ρ := CW') (hCW N).2.1 (hCW N).1
      (fun k hk => ((hCW N).2.2 k hk).trans (le_max_left _ _))
    calc ∑ k ∈ D.K N, ∑ l ∈ D.K N, c N k / D.B0 N k * (c N l / D.B0 N l) *
          (‖coefCov (D.S f N) (D.w N k) (D.w N l)‖ ^ 2 + ‖coefPCov (D.S f N) (D.w N k) (D.w N l)‖ ^ 2)
        ≤ ∑ k ∈ D.K N, ∑ l ∈ D.K N, CZ ^ 2 * (|c N k| * |c N l| * W k l) :=
          sum_le_sum fun k hk => sum_le_sum fun l hl => hpt k hk l hl
      _ = CZ ^ 2 * ∑ k ∈ D.K N, ∑ l ∈ D.K N, |c N k| * |c N l| * W k l := by
          rw [mul_sum]; exact sum_congr rfl fun k _ => by rw [mul_sum]
      _ ≤ CZ ^ 2 * (CW' * ∑ k ∈ D.K N, c N k ^ 2) := mul_le_mul_of_nonneg_left hschur (sq_nonneg _)
      _ ≤ CZ ^ 2 * (CW' * s N ^ 2) := by gcongr
      _ = (CZ ^ 2 * CW') * s N ^ 2 := by ring
  -- transfer to the data
  have hZ : ∀ N, MemLp (Zf N ∘ ξ N) 2 (P N) := fun N => (hξ N).memLp_comp (hZm N)
  have hVZ : ∀ᶠ N in atTop, Var[Zf N ∘ ξ N; P N] ≤ (CZ ^ 2 * CW') * s N ^ 2 := by
    filter_upwards [hvar] with N hN
    have hm : AEMeasurable (Zf N) (multivariateGaussian 0 (D.S f N)) := (hZm N).aemeasurable
    have h := (hξ N).covariance_comp hm hm
    rw [covariance_self (hZ N).aemeasurable, covariance_self hm] at h
    rw [h]; exact hN
  have h1 := isBigOP_of_variance_le' (fun N => Zf N ∘ ξ N) hZ s hs hVZ
  -- the bias
  set bias : ℕ → ℝ := fun N => ∫ ω, (Zf N ∘ ξ N) ω ∂(P N) - ∑ k ∈ D.K N, c N k * (D.a N k ⬝ᵥ μ)
  have hint : ∀ N, ∫ ω, (Zf N ∘ ξ N) ω ∂(P N) =
      ∑ k ∈ D.K N, c N k * (coefVar (D.S f N) (D.w N) k / D.B0 N k) := by
    intro N
    simp only [Function.comp_apply, Zf]
    rw [integral_finsetSum _ fun k _ => (M.integrable_normSq ξ hξ N k).const_mul _]
    refine sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, M.integral_normSq ξ hξ N k]; ring
  have hbias : bias =O[atTop] s := by
    refine Asymptotics.IsBigO.of_bound (√T) ?_
    filter_upwards [hs, hc] with N hsN hcN
    have e : bias N = ∑ k ∈ D.K N, c N k *
        (gridB (f - ∑ j, μ j • D.b j) D.χ (D.h N) (D.t N) (freqPt D.L k) / D.B0 N k) := by
      simp only [bias]; rw [hint, ← sum_sub_distrib]
      exact sum_congr rfl fun k _ => by rw [M.var_div_B0 N k]; ring
    rw [e, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hsN]
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt (D.K N) (fun k => |c N k|)
      (fun k => |C3 * ‖freqPt D.L k‖ ^ (-γR)|)
    calc |∑ k ∈ D.K N, c N k * (gridB (f - ∑ j, μ j • D.b j) D.χ (D.h N) (D.t N) (freqPt D.L k) / D.B0 N k)|
        ≤ ∑ k ∈ D.K N, |c N k| * |C3 * ‖freqPt D.L k‖ ^ (-γR)| := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left ((hC3 N k hk).trans (le_abs_self _)) (abs_nonneg _)
      _ ≤ √(∑ k ∈ D.K N, |c N k| ^ 2) * √(∑ k ∈ D.K N, |C3 * ‖freqPt D.L k‖ ^ (-γR)| ^ 2) := hcs
      _ ≤ s N * √T := by
          gcongr
          · rw [Real.sqrt_le_left hsN.le]; simpa only [sq_abs] using hcN
          · simp only [sq_abs]
            exact hT.sum_le_tsum _ (fun k _ => sq_nonneg _)
      _ = √T * s N := by ring
  have h2 := isBigOP_of_isBigO (P := P) hbias
  refine (h1.add h2).congr_norm (Eventually.of_forall fun N ω => ?_)
  congr 1
  simp only [Function.comp_apply, Zf, bias, GridDesign.eZ, mul_sub, sum_sub_distrib]
  have : ∀ k ∈ D.K N, c N k / D.B0 N k * Complex.normSq (coefVal (D.w N k) (ξ N ω).ofLp) =
      c N k * (Complex.normSq (coefVal (D.w N k) (ξ N ω).ofLp) / D.B0 N k) := fun k _ => by ring
  rw [sum_congr rfl this]
  ring

/-- **The crude bound on the grid**: `∑_k E_k|e_k| = O_P(s_N)` whenever `E_k ≥ 0` and `∑_k E_k ≤ s_N`. -/
theorem absStat_isBigOP (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N))
    {E : ℕ → (Fin d → ℤ) → ℝ} (hE : ∀ N k, 0 ≤ E N k) {s : ℕ → ℝ}
    (hs : ∀ᶠ N in atTop, 0 < s N) (hEs : ∀ᶠ N in atTop, ∑ k ∈ D.K N, E N k ≤ s N) :
    IsBigOP P atTop (fun N ω => ∑ k ∈ D.K N, E N k * |D.eZ μ N k (ξ N ω).ofLp|) s := by
  obtain ⟨CZ, hCZ0, hCZ⟩ := M.meanZ_le
  obtain ⟨Ma, hMa0, hMa⟩ := M.dot_le
  have hint : ∀ N k, Integrable (fun ω => |D.eZ μ N k (ξ N ω).ofLp|) (P N) := fun N k =>
    (((M.integrable_normSq ξ hξ N k).div_const _).sub (integrable_const _)).abs
  refine isBigOP_of_integral_le_mul' (fun N ω => sum_nonneg fun k _ => mul_nonneg (hE N k) (abs_nonneg _))
    (fun N => integrable_finsetSum _ fun k _ => (hint N k).const_mul _) hs (C := CZ + Ma) ?_
  filter_upwards [hs, hEs] with N hsN hEN
  rw [integral_finsetSum _ fun k _ => (hint N k).const_mul _]
  have hk : ∀ k ∈ D.K N, ∫ ω, E N k * |D.eZ μ N k (ξ N ω).ofLp| ∂(P N) ≤ E N k * (CZ + Ma) := by
    intro k hk
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (hE N k)
    have hB := M.P.positivity.B0_pos N k
    have hpt : ∀ ω, |D.eZ μ N k (ξ N ω).ofLp| ≤
        Complex.normSq (coefVal (D.w N k) (ξ N ω).ofLp) / D.B0 N k + Ma := fun ω => by
      have h0 : 0 ≤ Complex.normSq (coefVal (D.w N k) (ξ N ω).ofLp) / D.B0 N k :=
        div_nonneg (Complex.normSq_nonneg _) hB.le
      simp only [GridDesign.eZ]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg h0]; linarith [hMa N k hk]
    have hint2 : Integrable (fun ω => Complex.normSq (coefVal (D.w N k) (ξ N ω).ofLp) / D.B0 N k + Ma) (P N) :=
      ((M.integrable_normSq ξ hξ N k).div_const _).add (integrable_const _)
    calc ∫ ω, |D.eZ μ N k (ξ N ω).ofLp| ∂(P N)
        ≤ ∫ ω, (Complex.normSq (coefVal (D.w N k) (ξ N ω).ofLp) / D.B0 N k + Ma) ∂(P N) :=
          integral_mono (hint N k) hint2 hpt
      _ = coefVar (D.S f N) (D.w N) k / D.B0 N k + Ma := by
          rw [integral_add ((M.integrable_normSq ξ hξ N k).div_const _) (integrable_const _), integral_div,
            M.integral_normSq ξ hξ N k, integral_const]
          simp
      _ ≤ CZ + Ma := by linarith [(hCZ N k hk).2]
  have hMa' : 0 ≤ CZ + Ma := add_nonneg hCZ0 hMa0
  calc ∑ k ∈ D.K N, ∫ ω, E N k * |D.eZ μ N k (ξ N ω).ofLp| ∂(P N) ≤ ∑ k ∈ D.K N, E N k * (CZ + Ma) :=
        sum_le_sum hk
    _ = (CZ + Ma) * ∑ k ∈ D.K N, E N k := by rw [← sum_mul, mul_comm]
    _ ≤ (CZ + Ma) * s N := mul_le_mul_of_nonneg_left hEN hMa'

end GridModelD

end Microergodic
