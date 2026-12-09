import Mathlib
import Microergodic.Theorem3.AsymptoticNormality
import Microergodic.Common.PilotExponents

/-!
# The pilot estimators of the smoothness: Lemmas `lem:pilot` and `lem:ratiopilot`
(paper: Section `sec:unknownbeta`; Lemma `lem:pilot` (log-periodogram pilot),
Lemma `lem:ratiopilot` (ratio pilot) and their proofs)

For the continuously observed field of Theorem `thm:clt` (`ContDesign`, `ContModelPaper`):

* `ContDesign.pilotLP`: `β̃ = -ŝ/2`, `ŝ` the least-squares slope of `log|X_k|²` on `log|k|` over
  `𝓡_N = {k ∈ 𝒦_N : R_N/2 < |k|}` (`= {k ∈ Λ⁺ : N/2 < |k| ≤ N}` once `K₀ ≤ N/2`);
* `ContDesign.pilotRatio`: `β̃ = -(2log2)⁻¹ (#𝓡'_N)⁻¹ ∑_{k ∈ 𝓡'_N} log(|X_{2k}|²/|X_k|²)` over
  `𝓡'_N = {k ∈ 𝒦_N : R_N/4 < |k| ≤ R_N/2}`;
* `lem_pilot`, `lem_ratiopilot`: `β̃ - β = U_N + V_N` with `U_N = O_P(R_N^{-d/2})` and `|V_N| ≤ C R_N^{-m}`,
  `m = min(γ₁, 2)` ("`β̃ - β = O_P(N^{-d/2}) + O(N^{-min(γ₁,2)})`");
* `pilot_condition_of_bound`: such a pilot satisfies the rate condition `β̃ - β = o_P(N^{-d/4}(log N)^{-3/2})` of
  Theorem `thm:unknownbeta` when `m > d/4` (with `RatesPilot.pilotRate_iff`).

**Proved here:** the least-squares algebra (`∑_k w_k = 0`, `∑_k w_k log|k| = 1`, so the constant and the slope are
reproduced exactly); the deterministic part from the expansion of `E log|X_k|²`; the stochastic part, from the
covariance bound of the proof, by the Schur test with the row sums of Lemma `lem:loc` (`LatticeStep2.loc_sqRowSum`)
and Chebyshev's inequality (`variance_weighted_sum_le`, `isBigOP_of_variance_le`); for the ratio pilot, the
reindexing `k ↦ 2k` (`𝓡'_N` and `2𝓡'_N` are disjoint subsets of `𝒦_N`).

**Hypotheses (`PilotFacts`, `RatioPilotFacts`)**, each a sentence of the proofs:
* `memLp`: `log|X_k|² ∈ L²` ("`sup_k E G_k(ξ_k)² < ∞`");
* `arcones`: `|Cov(log|X_k|², log|X_ℓ|²)| ≤ C(|r_{kℓ}| + |p_{kℓ}|)²` (Arcones' inequality for the Hermite-rank-2
  functions `G_k`: "In both cases `|Cov(log E_k, log E_ℓ)| ≤ C(|r_{kℓ}|+|p_{kℓ}|)²`");
* `mean`: `E log|X_k|² = c - 2β log|k| + O(|k|^{-m})` ("Mean" and "Deterministic part", isotropic case), resp.
  `E log|X_{2k}|² - E log|X_k|² = -2β log 2 + O(|k|^{-m})` (ratio pilot, any direction);
* `design`: `∑_{𝓡_N}|w_k| = O(1)`, `∑_{𝓡_N} w_k² = O(N^{-d})` ("the centered regressor is of order 1 on `𝓡_N`"),
  resp. `#𝓡'_N ≥ cN^d`.
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean Finset
open scoped Real Topology ENNReal

namespace Microergodic

set_option linter.unusedSectionVars false

/-! ### Abstract tools: least squares, the Schur test for variances, Chebyshev -/

section Abstract

variable {ι : Type*}

/-- The least-squares weights `w_k = (x_k - x̄)/∑_ℓ(x_ℓ - x̄)²` of the slope. -/
noncomputable def olsW (R : Finset ι) (x : ι → ℝ) (k : ι) : ℝ :=
  (x k - (∑ l ∈ R, x l) / R.card) / ∑ l ∈ R, (x l - (∑ i ∈ R, x i) / R.card) ^ 2

lemma sum_sub_mean (R : Finset ι) (x : ι → ℝ) : ∑ k ∈ R, (x k - (∑ l ∈ R, x l) / R.card) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos R.card with h | h
  · rw [Finset.card_eq_zero.1 h]; simp
  · field_simp; ring

lemma sum_olsW (R : Finset ι) (x : ι → ℝ) : ∑ k ∈ R, olsW R x k = 0 := by
  simp only [olsW, ← Finset.sum_div, sum_sub_mean, zero_div]

lemma sum_olsW_mul (R : Finset ι) (x : ι → ℝ) (hS : ∑ l ∈ R, (x l - (∑ i ∈ R, x i) / R.card) ^ 2 ≠ 0) :
    ∑ k ∈ R, olsW R x k * x k = 1 := by
  have h1 : ∑ k ∈ R, olsW R x k * x k = ∑ k ∈ R, olsW R x k * (x k - (∑ i ∈ R, x i) / R.card) +
      (∑ i ∈ R, x i) / R.card * ∑ k ∈ R, olsW R x k := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [h1, sum_olsW, mul_zero, add_zero]
  simp only [olsW, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [div_eq_one_iff_eq hS]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- **The least-squares slope reproduces a linear trend**: `∑_k w_k (c + s x_k + ε_k) = s + ∑_k w_k ε_k`. -/
lemma sum_olsW_linear (R : Finset ι) (x ε : ι → ℝ) (c s : ℝ)
    (hS : ∑ l ∈ R, (x l - (∑ i ∈ R, x i) / R.card) ^ 2 ≠ 0) :
    ∑ k ∈ R, olsW R x k * (c + s * x k + ε k) = s + ∑ k ∈ R, olsW R x k * ε k := by
  have : ∑ k ∈ R, olsW R x k * (c + s * x k + ε k) =
      c * ∑ k ∈ R, olsW R x k + s * ∑ k ∈ R, olsW R x k * x k + ∑ k ∈ R, olsW R x k * ε k := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [this, sum_olsW, sum_olsW_mul R x hS]; ring

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Schur test for the variance of a linear statistic**: if `|Cov(X_i, X_j)| ≤ C K_{ij}` with `K ≥ 0` symmetric
and row sums `≤ ρ`, then `Var(∑_i w_i X_i) ≤ Cρ∑_i w_i²`. -/
theorem variance_weighted_sum_le (s : Finset ι) (X : ι → Ω → ℝ) (hX : ∀ i ∈ s, MemLp (X i) 2 P)
    (w : ι → ℝ) (Kc : ι → ι → ℝ) {C ρ : ℝ} (hC : 0 ≤ C) (hK0 : ∀ i j, 0 ≤ Kc i j)
    (hKs : ∀ i j, Kc i j = Kc j i) (hcov : ∀ i ∈ s, ∀ j ∈ s, |cov[X i, X j; P]| ≤ C * Kc i j)
    (hrow : ∀ i ∈ s, ∑ j ∈ s, Kc i j ≤ ρ) :
    Var[fun ω => ∑ i ∈ s, w i * X i ω; P] ≤ C * ρ * ∑ i ∈ s, w i ^ 2 := by
  have hX' : ∀ i ∈ s, MemLp (fun ω => w i * X i ω) 2 P := fun i hi => (hX i hi).const_mul (w i)
  have hY : MemLp (fun ω => ∑ i ∈ s, w i * X i ω) 2 P := memLp_finsetSum s hX'
  rw [← covariance_self hY.aemeasurable, covariance_fun_sum_fun_sum' hX' hX']
  simp_rw [covariance_const_mul_left, covariance_const_mul_right]
  have hpt : ∀ i ∈ s, ∀ j ∈ s, w i * (w j * cov[X i, X j; P]) ≤
      C / 2 * (w i ^ 2 * Kc i j) + C / 2 * (w j ^ 2 * Kc j i) := by
    intro i hi j hj
    have h1 : w i * (w j * cov[X i, X j; P]) ≤ |w i| * |w j| * (C * Kc i j) := by
      calc w i * (w j * cov[X i, X j; P]) ≤ |w i * (w j * cov[X i, X j; P])| := le_abs_self _
        _ = |w i| * |w j| * |cov[X i, X j; P]| := by rw [abs_mul, abs_mul]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hcov i hi j hj) (by positivity)
    have h2 : |w i| * |w j| ≤ (w i ^ 2 + w j ^ 2) / 2 := by
      nlinarith [sq_nonneg (|w i| - |w j|), sq_abs (w i), sq_abs (w j)]
    rw [hKs j i]
    have hCK : 0 ≤ C * Kc i j := mul_nonneg hC (hK0 i j)
    calc w i * (w j * cov[X i, X j; P]) ≤ |w i| * |w j| * (C * Kc i j) := h1
      _ ≤ (w i ^ 2 + w j ^ 2) / 2 * (C * Kc i j) := mul_le_mul_of_nonneg_right h2 hCK
      _ = _ := by ring
  have hA : ∑ i ∈ s, ∑ j ∈ s, C / 2 * (w i ^ 2 * Kc i j) ≤ C / 2 * ρ * ∑ i ∈ s, w i ^ 2 := by
    calc ∑ i ∈ s, ∑ j ∈ s, C / 2 * (w i ^ 2 * Kc i j) = ∑ i ∈ s, C / 2 * w i ^ 2 * ∑ j ∈ s, Kc i j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ i ∈ s, C / 2 * w i ^ 2 * ρ :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hrow i hi) (by positivity)
      _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hB : ∑ i ∈ s, ∑ j ∈ s, C / 2 * (w j ^ 2 * Kc j i) ≤ C / 2 * ρ * ∑ i ∈ s, w i ^ 2 := by
    rw [Finset.sum_comm]; exact hA
  calc ∑ i ∈ s, ∑ j ∈ s, w i * (w j * cov[X i, X j; P])
      ≤ ∑ i ∈ s, ∑ j ∈ s, (C / 2 * (w i ^ 2 * Kc i j) + C / 2 * (w j ^ 2 * Kc j i)) :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hpt i hi j hj
    _ = ∑ i ∈ s, ∑ j ∈ s, C / 2 * (w i ^ 2 * Kc i j) + ∑ i ∈ s, ∑ j ∈ s, C / 2 * (w j ^ 2 * Kc j i) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => Finset.sum_add_distrib
    _ ≤ C / 2 * ρ * ∑ i ∈ s, w i ^ 2 + C / 2 * ρ * ∑ i ∈ s, w i ^ 2 := add_le_add hA hB
    _ = C * ρ * ∑ i ∈ s, w i ^ 2 := by ring

/-- **Chebyshev**: `Var(Z_N) ≤ C r_N²`, `r_N > 0`, gives `Z_N - E Z_N = O_P(r_N)`. -/
theorem isBigOP_of_variance_le (Z : ℕ → Ω → ℝ) (hZ : ∀ N, MemLp (Z N) 2 P) (r : ℕ → ℝ)
    (hr : ∀ᶠ N in atTop, 0 < r N) {C : ℝ} (hV : ∀ᶠ N in atTop, Var[Z N; P] ≤ C * r N ^ 2) :
    IsBigOP (fun _ => P) atTop (fun N ω => Z N ω - ∫ x, Z N x ∂P) r := by
  intro δ hδ
  set δ' : ℝ := (min δ 1).toReal
  have hδ' : 0 < δ' := ENNReal.toReal_pos (lt_min hδ one_pos).ne' (ne_top_of_le_ne_top ENNReal.one_ne_top
    (min_le_right _ _))
  set M : ℝ := Real.sqrt (|C| / δ') + 1
  have hM : 0 < M := by positivity
  refine ⟨M, ?_⟩
  filter_upwards [hr, hV] with N hrN hVN
  have hc : 0 < M * r N := mul_pos hM hrN
  have hsub : {ω | M * ‖r N‖ < ‖Z N ω - ∫ x, Z N x ∂P‖} ⊆ {ω | M * r N ≤ |Z N ω - ∫ x, Z N x ∂P|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, abs_of_pos hrN] at hω ⊢
    exact hω.le
  refine (measure_mono hsub).trans ((meas_ge_le_variance_div_sq (hZ N) hc).trans ?_)
  have hM2 : |C| / δ' ≤ M ^ 2 := by
    have h1 : Real.sqrt (|C| / δ') ^ 2 = |C| / δ' := Real.sq_sqrt (by positivity)
    have h2 : 0 ≤ Real.sqrt (|C| / δ') := Real.sqrt_nonneg _
    nlinarith
  have hq : Var[Z N; P] / (M * r N) ^ 2 ≤ δ' := by
    rw [div_le_iff₀ (by positivity)]
    have : |C| ≤ δ' * M ^ 2 := by rw [div_le_iff₀ hδ'] at hM2; linarith
    calc Var[Z N; P] ≤ C * r N ^ 2 := hVN
      _ ≤ |C| * r N ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
      _ ≤ δ' * M ^ 2 * r N ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
      _ = δ' * (M * r N) ^ 2 := by ring
  refine (ENNReal.ofReal_le_ofReal hq).trans ?_
  rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))]
  exact min_le_left _ _

end Abstract

/-! ### The pilots for the continuously observed field -/

variable {d J : ℕ}

namespace ContDesign

variable (D : ContDesign d J)

/-- `log|X_k|²`. -/
noncomputable def logX (μs : Measure (Freq d)) [IsFiniteMeasure μs] (k : Fin d → ℤ) (ω : Freq d → ℝ) : ℝ :=
  Real.log (‖D.X μs k ω‖ ^ 2)

/-- `log|k|`. -/
noncomputable def logK (k : Fin d → ℤ) : ℝ := Real.log ‖freqPt D.L k‖

/-- `𝓡_N = {k ∈ 𝒦_N : R_N/2 < |k|}`. -/
noncomputable def pilotSet (N : ℕ) : Finset (Fin d → ℤ) := by
  classical exact (D.K N).filter fun k => D.R N / 2 < ‖freqPt D.L k‖

/-- **The log-periodogram pilot** `β̃ = -ŝ/2` of Lemma `lem:pilot`. -/
noncomputable def pilotLP (μs : Measure (Freq d)) [IsFiniteMeasure μs] (N : ℕ) (ω : Freq d → ℝ) : ℝ :=
  -(1 / 2) * ∑ k ∈ D.pilotSet N, olsW (D.pilotSet N) D.logK k * D.logX μs k ω

/-- `𝓡'_N = {k ∈ 𝒦_N : R_N/4 < |k| ≤ R_N/2}`. -/
noncomputable def ratioSet (N : ℕ) : Finset (Fin d → ℤ) := by
  classical exact (D.K N).filter fun k => D.R N / 4 < ‖freqPt D.L k‖ ∧ ‖freqPt D.L k‖ ≤ D.R N / 2

/-- **The ratio pilot** `β̃ = -(2log2)⁻¹ (#𝓡'_N)⁻¹∑_{k ∈ 𝓡'_N} log(|X_{2k}|²/|X_k|²)` of Lemma `lem:ratiopilot`
(`log(|X_{2k}|²/|X_k|²)` written `log|X_{2k}|² - log|X_k|²`, equal when both are nonzero, i.e. almost surely). -/
noncomputable def pilotRatio (μs : Measure (Freq d)) [IsFiniteMeasure μs] (N : ℕ) (ω : Freq d → ℝ) : ℝ :=
  -(2 * Real.log 2)⁻¹ * (((D.ratioSet N).card : ℝ)⁻¹ *
    ∑ k ∈ D.ratioSet N, (D.logX μs (k + k) ω - D.logX μs k ω))

end ContDesign

/-- **Hypotheses of the proof of Lemma `lem:pilot`** (isotropic case), `m = min(γ₁, 2)`. -/
structure PilotFacts (D : ContDesign d J) (f : Freq d → ℝ) (β m : ℝ)
    [IsFiniteMeasure (spectralMeasure volume f)] : Prop where
  /-- `log|X_k|² ∈ L²` -/
  memLp : ∀ k, MemLp (D.logX (spectralMeasure volume f) k) 2 (gaussianField (spectralMeasure volume f))
  /-- Arcones' inequality: `|Cov(log E_k, log E_ℓ)| ≤ C(|r_{kℓ}| + |p_{kℓ}|)²` -/
  arcones : ∃ C, ∀ N, ∀ k ∈ D.K N, ∀ l ∈ D.K N,
    |cov[D.logX (spectralMeasure volume f) k, D.logX (spectralMeasure volume f) l;
      gaussianField (spectralMeasure volume f)]| ≤
      C * (Real.sqrt (rSq (D.S (spectralMeasure volume f) N) (D.w N) k l) +
        Real.sqrt (pSq (D.S (spectralMeasure volume f) N) (D.w N) k l)) ^ 2
  /-- "Mean" and "Deterministic part": `E log|X_k|² = c - 2β log|k| + O(|k|^{-m})` -/
  mean : ∃ c C, ∀ k, D.K₀ ≤ ‖freqPt D.L k‖ →
    |∫ ω, D.logX (spectralMeasure volume f) k ω ∂(gaussianField (spectralMeasure volume f)) -
      (c - 2 * β * D.logK k)| ≤ C * ‖freqPt D.L k‖ ^ (-m)
  /-- "the centered regressor is of order 1 on `𝓡_N`": `∑|w_k| = O(1)`, `∑ w_k² = O(N^{-d})` -/
  design : ∃ C, ∀ᶠ N in atTop, (∑ l ∈ D.pilotSet N, (D.logK l - (∑ i ∈ D.pilotSet N, D.logK i) /
      (D.pilotSet N).card) ^ 2 ≠ 0) ∧
    ∑ k ∈ D.pilotSet N, |olsW (D.pilotSet N) D.logK k| ≤ C ∧
    ∑ k ∈ D.pilotSet N, olsW (D.pilotSet N) D.logK k ^ 2 ≤ C * D.R N ^ (-(d : ℝ))

/-- **Hypotheses of the proof of Lemma `lem:ratiopilot`** (any direction dependence), `m = min(γ₁, 2)`. -/
structure RatioPilotFacts (D : ContDesign d J) (f : Freq d → ℝ) (β m : ℝ)
    [IsFiniteMeasure (spectralMeasure volume f)] : Prop where
  memLp : ∀ k, MemLp (D.logX (spectralMeasure volume f) k) 2 (gaussianField (spectralMeasure volume f))
  arcones : ∃ C, ∀ N, ∀ k ∈ D.K N, ∀ l ∈ D.K N,
    |cov[D.logX (spectralMeasure volume f) k, D.logX (spectralMeasure volume f) l;
      gaussianField (spectralMeasure volume f)]| ≤
      C * (Real.sqrt (rSq (D.S (spectralMeasure volume f) N) (D.w N) k l) +
        Real.sqrt (pSq (D.S (spectralMeasure volume f) N) (D.w N) k l)) ^ 2
  /-- "`E log(|X_{2k}|²/|X_k|²) = -2β log 2 + O(|k|^{-min(γ₁,2)})`" -/
  mean : ∃ C, ∀ k, D.K₀ ≤ ‖freqPt D.L k‖ →
    |∫ ω, D.logX (spectralMeasure volume f) (k + k) ω ∂(gaussianField (spectralMeasure volume f)) -
      ∫ ω, D.logX (spectralMeasure volume f) k ω ∂(gaussianField (spectralMeasure volume f)) +
        2 * β * Real.log 2| ≤ C * ‖freqPt D.L k‖ ^ (-m)
  /-- `#𝓡'_N ≥ c N^d` -/
  card : ∃ c > 0, ∀ᶠ N in atTop, c * D.R N ^ d ≤ (D.ratioSet N).card

namespace ContModelPaper

variable {D : ContDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : ContModelPaper D f μ e β γ γR)
include M

lemma pilotSet_subset (N : ℕ) : D.pilotSet N ⊆ D.K N := by
  classical
  intro k hk; unfold ContDesign.pilotSet at hk; exact (Finset.mem_filter.1 hk).1
lemma ratioSet_subset (N : ℕ) : D.ratioSet N ⊆ D.K N := by
  classical
  intro k hk; unfold ContDesign.ratioSet at hk; exact (Finset.mem_filter.1 hk).1
omit M in
lemma norm_freqPt_add_self (L : ℝ) (k : Fin d → ℤ) : ‖freqPt L (k + k)‖ = 2 * ‖freqPt L k‖ := by
  simp only [freqPt]
  rw [← latticePt_add, ← two_smul ℝ, norm_smul, Real.norm_two]
omit M in
lemma lexPos_add_self {k : Fin d → ℤ} (h : lexPos k) : lexPos (k + k) := by
  obtain ⟨i, hi, hj⟩ := h
  exact ⟨i, by simp only [Pi.add_apply]; omega, fun j hji => by simp [hj j hji]⟩
lemma add_self_mem (N : ℕ) {k : Fin d → ℤ} (hk : k ∈ D.ratioSet N) : k + k ∈ D.K N := by
  classical
  unfold ContDesign.ratioSet at hk
  obtain ⟨hkK, -, h2⟩ := Finset.mem_filter.1 hk
  obtain ⟨hl, h3, -⟩ := (mem_freqSet M.L_pos).1 hkK
  refine (mem_freqSet M.L_pos).2 ⟨lexPos_add_self hl, ?_, ?_⟩ <;> rw [norm_freqPt_add_self]
  · linarith [norm_nonneg (freqPt D.L k)]
  · linarith
variable [IsFiniteMeasure (spectralMeasure volume f)]

/-- The symmetric localization kernel `K_{kℓ} = |r_{kℓ}|² + |p_{kℓ}|²`, its row sums, and the covariance bound. -/
lemma loc_kernel (S : ContSmoothingFacts D f μ e γ γR) :
    ∃ CW, ∀ N, (∀ k l, rSq (D.S (spectralMeasure volume f) N) (D.w N) k l +
        pSq (D.S (spectralMeasure volume f) N) (D.w N) k l =
      rSq (D.S (spectralMeasure volume f) N) (D.w N) l k +
        pSq (D.S (spectralMeasure volume f) N) (D.w N) l k) ∧
      (∀ k l, 0 ≤ rSq (D.S (spectralMeasure volume f) N) (D.w N) k l +
        pSq (D.S (spectralMeasure volume f) N) (D.w N) k l) ∧
      ∀ k ∈ D.K N, ∑ l ∈ D.K N, (rSq (D.S (spectralMeasure volume f) N) (D.w N) k l +
        pSq (D.S (spectralMeasure volume f) N) (D.w N) k l) ≤ CW := by
  have HP := M.pgramInputs S
  obtain ⟨CW, hCW⟩ := HP.loc_sqRowSum
  refine ⟨CW, fun N => ⟨fun k l => ?_, fun k l => add_nonneg (rSq_nonneg (HP.posSemidef N) _ k l)
    (pSq_nonneg (HP.posSemidef N) _ k l), hCW N⟩⟩
  rw [rSq_symm (HP.symm N), pSq_symm (HP.symm N)]
omit M [IsFiniteMeasure (spectralMeasure volume f)] in
lemma sqrt_add_sqrt_sq_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Real.sqrt a + Real.sqrt b) ^ 2 ≤ 2 * (a + b) := by
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, sq_nonneg (Real.sqrt a - Real.sqrt b)]
/-- The covariance bound in kernel form, `|Cov(log|X_k|², log|X_ℓ|²)| ≤ 2C(|r|² + |p|²)`. -/
lemma cov_le_kernel {C : ℝ} (N : ℕ) {k l : Fin d → ℤ}
    (h : |cov[D.logX (spectralMeasure volume f) k, D.logX (spectralMeasure volume f) l;
      gaussianField (spectralMeasure volume f)]| ≤
      C * (Real.sqrt (rSq (D.S (spectralMeasure volume f) N) (D.w N) k l) +
        Real.sqrt (pSq (D.S (spectralMeasure volume f) N) (D.w N) k l)) ^ 2) :
    |cov[D.logX (spectralMeasure volume f) k, D.logX (spectralMeasure volume f) l;
      gaussianField (spectralMeasure volume f)]| ≤
      (2 * |C|) * (rSq (D.S (spectralMeasure volume f) N) (D.w N) k l +
        pSq (D.S (spectralMeasure volume f) N) (D.w N) k l) := by
  have h0 := sqrt_add_sqrt_sq_le (rSq_nonneg (M.posSemidef_S N) (D.w N) k l)
    (pSq_nonneg (M.posSemidef_S N) (D.w N) k l)
  refine h.trans ?_
  calc C * _ ≤ |C| * (Real.sqrt (rSq (D.S (spectralMeasure volume f) N) (D.w N) k l) +
        Real.sqrt (pSq (D.S (spectralMeasure volume f) N) (D.w N) k l)) ^ 2 :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
    _ ≤ |C| * (2 * (rSq (D.S (spectralMeasure volume f) N) (D.w N) k l +
        pSq (D.S (spectralMeasure volume f) N) (D.w N) k l)) := mul_le_mul_of_nonneg_left h0 (abs_nonneg _)
    _ = _ := by ring
/-- **Lemma `lem:pilot`** (log-periodogram pilot, isotropic case): `β̃ - β = U_N + V_N` with
`U_N = O_P(R_N^{-d/2})` and `|V_N| ≤ C R_N^{-m}`, `m = min(γ₁, 2)`. -/
theorem lem_pilot (H : AssC2 D.b e β γ γR) {m : ℝ} (hm : 0 ≤ m) (Fp : PilotFacts D f β m) :
    ∃ (U : ℕ → (Freq d → ℝ) → ℝ) (V : ℕ → ℝ),
      (∀ N ω, D.pilotLP (spectralMeasure volume f) N ω - β = U N ω + V N) ∧
      IsBigOP (fun _ => gaussianField (spectralMeasure volume f)) atTop U (fun N => D.R N ^ (-((d : ℝ) / 2))) ∧
      ∃ C, ∀ᶠ N in atTop, |V N| ≤ C * D.R N ^ (-m) := by
  have S := M.smoothingFacts (M.gradFact (M.basisRegular H))
  set P := gaussianField (spectralMeasure volume f)
  set Z : ℕ → (Freq d → ℝ) → ℝ := fun N ω => D.pilotLP (spectralMeasure volume f) N ω
  refine ⟨fun N ω => Z N ω - ∫ x, Z N x ∂P, fun N => (∫ x, Z N x ∂P) - β, fun N ω => by ring, ?_, ?_⟩
  · -- the stochastic part
    obtain ⟨CW, hCW⟩ := M.loc_kernel S
    obtain ⟨Ca, hCa⟩ := Fp.arcones
    obtain ⟨Cd, hCd⟩ := Fp.design
    have hZ : ∀ N, MemLp (Z N) 2 P := fun N => by
      have : MemLp (fun ω => ∑ k ∈ D.pilotSet N, olsW (D.pilotSet N) D.logK k *
          D.logX (spectralMeasure volume f) k ω) 2 P :=
        memLp_finsetSum (D.pilotSet N) fun k _ => (Fp.memLp k).const_mul (olsW (D.pilotSet N) D.logK k)
      exact this.const_mul _
    refine isBigOP_of_variance_le Z hZ _ (Eventually.of_forall fun N => Real.rpow_pos_of_pos (M.R_pos N) _)
      (C := (1 / 2) ^ 2 * (2 * |Ca|) * |CW| * |Cd|) ?_
    filter_upwards [hCd] with N hN
    obtain ⟨-, -, hw2⟩ := hN
    obtain ⟨hsym, hnn, hrow⟩ := hCW N
    have hV := variance_weighted_sum_le (P := P) (D.pilotSet N) (D.logX (spectralMeasure volume f))
      (fun k _ => Fp.memLp k) (olsW (D.pilotSet N) D.logK)
      (fun k l => rSq (D.S (spectralMeasure volume f) N) (D.w N) k l +
        pSq (D.S (spectralMeasure volume f) N) (D.w N) k l) (C := 2 * |Ca|) (ρ := |CW|) (by positivity) hnn hsym
      (fun k hk l hl => M.cov_le_kernel N (hCa N k (M.pilotSet_subset N hk) l (M.pilotSet_subset N hl)))
      (fun k hk => ((Finset.sum_le_sum_of_subset_of_nonneg (M.pilotSet_subset N) fun l _ _ => hnn k l).trans
        (hrow k (M.pilotSet_subset N hk))).trans (le_abs_self _))
    have e : Z N = fun ω => -(1 / 2) * ∑ k ∈ D.pilotSet N, olsW (D.pilotSet N) D.logK k *
        D.logX (spectralMeasure volume f) k ω := rfl
    rw [e, show (fun ω => -(1 / 2) * ∑ k ∈ D.pilotSet N, olsW (D.pilotSet N) D.logK k *
        D.logX (spectralMeasure volume f) k ω) = (-(1 / 2) : ℝ) • (fun ω => ∑ k ∈ D.pilotSet N,
          olsW (D.pilotSet N) D.logK k * D.logX (spectralMeasure volume f) k ω) from rfl, variance_smul]
    have hR : (D.R N ^ (-((d : ℝ) / 2))) ^ 2 = D.R N ^ (-(d : ℝ)) := by
      rw [sq, ← Real.rpow_add (M.R_pos N)]; congr 1; ring
    rw [hR]
    calc (-(1 / 2) : ℝ) ^ 2 * Var[fun ω => ∑ k ∈ D.pilotSet N, olsW (D.pilotSet N) D.logK k *
          D.logX (spectralMeasure volume f) k ω; P]
        ≤ (1 / 2) ^ 2 * (2 * |Ca| * |CW| * (|Cd| * D.R N ^ (-(d : ℝ)))) := by
          rw [neg_sq]
          refine mul_le_mul_of_nonneg_left (hV.trans (mul_le_mul_of_nonneg_left (hw2.trans ?_) (by positivity)))
            (by positivity)
          exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (M.R_pos N).le _)
      _ = _ := by ring
  · -- the deterministic part
    obtain ⟨c, Cm, hmean⟩ := Fp.mean
    obtain ⟨Cd, hCd⟩ := Fp.design
    refine ⟨|Cm| * |Cd| * 2 ^ m / 2, ?_⟩
    filter_upwards [hCd] with N hN
    obtain ⟨hS, hw1, -⟩ := hN
    set R := D.pilotSet N
    set ε : (Fin d → ℤ) → ℝ := fun k => ∫ ω, D.logX (spectralMeasure volume f) k ω ∂P - (c - 2 * β * D.logK k)
    have hint : ∫ x, Z N x ∂P = -(1 / 2) * ∑ k ∈ R, olsW R D.logK k * (c + (-2 * β) * D.logK k + ε k) := by
      simp only [Z, ContDesign.pilotLP]
      rw [integral_const_mul, integral_finsetSum _ fun k _ => ((Fp.memLp k).integrable one_le_two).const_mul _]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_const_mul]; simp only [ε]; ring
    rw [hint, sum_olsW_linear R D.logK ε c (-2 * β) hS]
    have hε : ∀ k ∈ R, |ε k| ≤ |Cm| * (2 ^ m * D.R N ^ (-m)) := by
      intro k hk
      classical
      have hk' := Finset.mem_filter.1 (show k ∈ (D.K N).filter fun k => D.R N / 2 < ‖freqPt D.L k‖ from hk)
      have hK := M.mem_K hk'.1
      refine (hmean k hK).trans ?_
      have hpos : 0 < D.R N / 2 := by linarith [M.R_pos N]
      have h1 : ‖freqPt D.L k‖ ^ (-m) ≤ (D.R N / 2) ^ (-m) :=
        Real.rpow_le_rpow_of_nonpos hpos hk'.2.le (by linarith)
      have h2 : (D.R N / 2) ^ (-m) = 2 ^ m * D.R N ^ (-m) := by
        rw [Real.div_rpow (M.R_pos N).le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        field_simp
      calc Cm * ‖freqPt D.L k‖ ^ (-m) ≤ |Cm| * ‖freqPt D.L k‖ ^ (-m) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (norm_nonneg _) _)
        _ ≤ _ := mul_le_mul_of_nonneg_left (h1.trans h2.le) (abs_nonneg _)
    have hsum : |∑ k ∈ R, olsW R D.logK k * ε k| ≤ |Cd| * (|Cm| * (2 ^ m * D.R N ^ (-m))) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ k ∈ R, |olsW R D.logK k * ε k| ≤ ∑ k ∈ R, |olsW R D.logK k| * (|Cm| * (2 ^ m * D.R N ^ (-m))) :=
            Finset.sum_le_sum fun k hk => by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hε k hk) (abs_nonneg _)
        _ = (∑ k ∈ R, |olsW R D.logK k|) * (|Cm| * (2 ^ m * D.R N ^ (-m))) := by rw [Finset.sum_mul]
        _ ≤ |Cd| * (|Cm| * (2 ^ m * D.R N ^ (-m))) :=
            mul_le_mul_of_nonneg_right (hw1.trans (le_abs_self _))
              (mul_nonneg (abs_nonneg _) (mul_nonneg (by positivity) (Real.rpow_nonneg (M.R_pos N).le _)))
    have : -(1 / 2) * (-2 * β + ∑ k ∈ R, olsW R D.logK k * ε k) - β =
        -(1 / 2) * ∑ k ∈ R, olsW R D.logK k * ε k := by ring
    rw [this, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    calc 1 / 2 * |∑ k ∈ R, olsW R D.logK k * ε k| ≤ 1 / 2 * (|Cd| * (|Cm| * (2 ^ m * D.R N ^ (-m)))) :=
          mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ = _ := by ring
/-- **Lemma `lem:ratiopilot`** (ratio pilot, isotropic or not): `β̃ - β = U_N + V_N` with
`U_N = O_P(R_N^{-d/2})` and `|V_N| ≤ C R_N^{-m}`, `m = min(γ₁, 2)`. -/
theorem lem_ratiopilot (H : AssC2 D.b e β γ γR) {m : ℝ} (hm : 0 ≤ m) (Fp : RatioPilotFacts D f β m) :
    ∃ (U : ℕ → (Freq d → ℝ) → ℝ) (V : ℕ → ℝ),
      (∀ N ω, D.pilotRatio (spectralMeasure volume f) N ω - β = U N ω + V N) ∧
      IsBigOP (fun _ => gaussianField (spectralMeasure volume f)) atTop U (fun N => D.R N ^ (-((d : ℝ) / 2))) ∧
      ∃ C, ∀ᶠ N in atTop, |V N| ≤ C * D.R N ^ (-m) := by
  classical
  have S := M.smoothingFacts (M.gradFact (M.basisRegular H))
  set P := gaussianField (spectralMeasure volume f)
  set Z : ℕ → (Freq d → ℝ) → ℝ := fun N ω => D.pilotRatio (spectralMeasure volume f) N ω
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨cc, hcc, hcard⟩ := Fp.card
  have hcard' : ∀ᶠ N in atTop, 0 < ((D.ratioSet N).card : ℝ) := by
    filter_upwards [hcard] with N hN
    exact lt_of_lt_of_le (mul_pos hcc (pow_pos (M.R_pos N) d)) hN
  refine ⟨fun N ω => Z N ω - ∫ x, Z N x ∂P, fun N => (∫ x, Z N x ∂P) - β, fun N ω => by ring, ?_, ?_⟩
  · -- the stochastic part: one sum over `𝓡'_N × {k, 2k}`
    obtain ⟨CW, hCW⟩ := M.loc_kernel S
    obtain ⟨Ca, hCa⟩ := Fp.arcones
    set φ : (Fin d → ℤ) × Bool → Fin d → ℤ := fun q => if q.2 then q.1 + q.1 else q.1
    set sg : Bool → ℝ := fun b => if b then 1 else -1
    have hφK : ∀ N, ∀ q ∈ D.ratioSet N ×ˢ (Finset.univ : Finset Bool), φ q ∈ D.K N := by
      intro N q hq
      obtain ⟨hq1, -⟩ := Finset.mem_product.1 hq
      cases hb : q.2
      · simp only [φ, hb]; exact M.ratioSet_subset N hq1
      · simp only [φ, hb, ite_true]; exact M.add_self_mem N hq1
    have hφinj : ∀ N, Set.InjOn φ (D.ratioSet N ×ˢ (Finset.univ : Finset Bool) : Finset _) := by
      intro N q hq q' hq' hqq
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hq hq'
      have n1 := (Finset.mem_filter.1 hq.1).2
      have n2 := (Finset.mem_filter.1 hq'.1).2
      rcases q with ⟨k, b⟩; rcases q' with ⟨k', b'⟩
      simp only at n1 n2
      cases b <;> cases b' <;> simp only [φ, ite_true, Bool.false_eq_true, ite_false] at hqq
      · rw [hqq]
      · have := congrArg (fun x => ‖freqPt D.L x‖) hqq
        simp only [norm_freqPt_add_self] at this
        linarith [n1.2, n2.1]
      · have := congrArg (fun x => ‖freqPt D.L x‖) hqq
        simp only [norm_freqPt_add_self] at this
        linarith [n1.1, n2.2]
      · have := congrArg (fun x => ‖freqPt D.L x‖) hqq
        simp only [norm_freqPt_add_self] at this
        have hk : k = k' := by
          have h2 : (k + k) = (k' + k') := hqq
          funext i; have := congrFun h2 i; simp only [Pi.add_apply] at this; omega
        rw [hk]
    have hZ : ∀ N, Z N = fun ω => ∑ q ∈ D.ratioSet N ×ˢ (Finset.univ : Finset Bool),
        (-(2 * Real.log 2)⁻¹ * ((D.ratioSet N).card : ℝ)⁻¹ * sg q.2) *
          D.logX (spectralMeasure volume f) (φ q) ω := by
      intro N; funext ω
      simp only [Z, ContDesign.pilotRatio, Finset.sum_product, Fintype.sum_bool, φ, sg, ite_true,
        Bool.false_eq_true, ite_false, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hmem : ∀ N, MemLp (Z N) 2 P := fun N => by
      rw [hZ N]
      exact memLp_finsetSum _ fun q _ => (Fp.memLp (φ q)).const_mul _
    refine isBigOP_of_variance_le Z hmem _ (Eventually.of_forall fun N => Real.rpow_pos_of_pos (M.R_pos N) _)
      (C := (2 * |Ca|) * |CW| * (2 * ((2 * Real.log 2)⁻¹ ^ 2 * cc⁻¹))) ?_
    filter_upwards [hcard, hcard'] with N hN hN'
    obtain ⟨hsym, hnn, hrow⟩ := hCW N
    set Kc : (Fin d → ℤ) × Bool → (Fin d → ℤ) × Bool → ℝ := fun q q' =>
      rSq (D.S (spectralMeasure volume f) N) (D.w N) (φ q) (φ q') +
        pSq (D.S (spectralMeasure volume f) N) (D.w N) (φ q) (φ q')
    have hrow' : ∀ q ∈ D.ratioSet N ×ˢ (Finset.univ : Finset Bool),
        ∑ q' ∈ D.ratioSet N ×ˢ (Finset.univ : Finset Bool), Kc q q' ≤ |CW| := by
      intro q hq
      rw [← Finset.sum_image (f := fun l => rSq (D.S (spectralMeasure volume f) N) (D.w N) (φ q) l +
        pSq (D.S (spectralMeasure volume f) N) (D.w N) (φ q) l) (hφinj N)]
      refine ((Finset.sum_le_sum_of_subset_of_nonneg ?_ fun l _ _ => hnn _ l).trans
        (hrow _ (hφK N q hq))).trans (le_abs_self _)
      intro l hl
      obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hl
      exact hφK N q' hq'
    have hV := variance_weighted_sum_le (P := P) (D.ratioSet N ×ˢ (Finset.univ : Finset Bool))
      (fun q => D.logX (spectralMeasure volume f) (φ q)) (fun q _ => Fp.memLp (φ q))
      (fun q => -(2 * Real.log 2)⁻¹ * ((D.ratioSet N).card : ℝ)⁻¹ * sg q.2) Kc (C := 2 * |Ca|) (ρ := |CW|)
      (by positivity) (fun q q' => hnn _ _) (fun q q' => hsym _ _)
      (fun q hq q' hq' => M.cov_le_kernel N (hCa N _ (hφK N q hq) _ (hφK N q' hq'))) hrow'
    rw [hZ N]
    refine hV.trans ?_
    have hw : ∑ q ∈ D.ratioSet N ×ˢ (Finset.univ : Finset Bool),
        (-(2 * Real.log 2)⁻¹ * ((D.ratioSet N).card : ℝ)⁻¹ * sg q.2) ^ 2 =
          2 * ((2 * Real.log 2)⁻¹ ^ 2 * ((D.ratioSet N).card : ℝ)⁻¹) := by
      rw [Finset.sum_product]
      simp only [Fintype.sum_bool, sg, ite_true, Bool.false_eq_true, ite_false, Finset.sum_const, nsmul_eq_mul]
      field_simp; ring
    rw [hw]
    have hR : (D.R N ^ (-((d : ℝ) / 2))) ^ 2 = (D.R N ^ d)⁻¹ := by
      rw [sq, ← Real.rpow_add (M.R_pos N), ← Real.rpow_natCast, ← Real.rpow_neg (M.R_pos N).le]
      congr 1; ring
    rw [hR]
    have hRd := pow_pos (M.R_pos N) d
    have hinv : ((D.ratioSet N).card : ℝ)⁻¹ ≤ cc⁻¹ * (D.R N ^ d)⁻¹ := by
      rw [← mul_inv]; exact inv_anti₀ (by positivity) hN
    have hA : 0 ≤ 2 * |Ca| * |CW| := by positivity
    calc 2 * |Ca| * |CW| * (2 * ((2 * Real.log 2)⁻¹ ^ 2 * ((D.ratioSet N).card : ℝ)⁻¹))
        ≤ 2 * |Ca| * |CW| * (2 * ((2 * Real.log 2)⁻¹ ^ 2 * (cc⁻¹ * (D.R N ^ d)⁻¹))) := by gcongr
      _ = _ := by ring
  · -- the deterministic part
    obtain ⟨Cm, hmean⟩ := Fp.mean
    refine ⟨(2 * Real.log 2)⁻¹ * (|Cm| * 4 ^ m), ?_⟩
    filter_upwards [hcard'] with N hN
    set R := D.ratioSet N
    set ε : (Fin d → ℤ) → ℝ := fun k => ∫ ω, D.logX (spectralMeasure volume f) (k + k) ω ∂P -
      ∫ ω, D.logX (spectralMeasure volume f) k ω ∂P + 2 * β * Real.log 2
    have hint : ∫ x, Z N x ∂P = -(2 * Real.log 2)⁻¹ * ((R.card : ℝ)⁻¹ * ∑ k ∈ R, (ε k - 2 * β * Real.log 2)) := by
      simp only [Z, ContDesign.pilotRatio]
      have hi : ∀ k ∈ D.ratioSet N, Integrable (fun a => D.logX (spectralMeasure volume f) (k + k) a -
          D.logX (spectralMeasure volume f) k a) P := fun k _ =>
        ((Fp.memLp _).integrable one_le_two).sub ((Fp.memLp _).integrable one_le_two)
      rw [integral_const_mul, integral_const_mul, integral_finsetSum _ hi]
      congr 2
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_sub ((Fp.memLp _).integrable one_le_two) ((Fp.memLp _).integrable one_le_two)]
      simp only [ε]; ring
    have hsplit : -(2 * Real.log 2)⁻¹ * ((R.card : ℝ)⁻¹ * ∑ k ∈ R, (ε k - 2 * β * Real.log 2)) - β =
        -(2 * Real.log 2)⁻¹ * ((R.card : ℝ)⁻¹ * ∑ k ∈ R, ε k) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      field_simp; ring
    rw [hint, hsplit]
    have hε : ∀ k ∈ R, |ε k| ≤ |Cm| * 4 ^ m * D.R N ^ (-m) := by
      intro k hk
      have hk' := Finset.mem_filter.1 (show k ∈ (D.K N).filter fun k => D.R N / 4 < ‖freqPt D.L k‖ ∧
        ‖freqPt D.L k‖ ≤ D.R N / 2 from hk)
      refine (hmean k (M.mem_K hk'.1)).trans ?_
      have hpos : 0 < D.R N / 4 := by linarith [M.R_pos N]
      have h1 : ‖freqPt D.L k‖ ^ (-m) ≤ (D.R N / 4) ^ (-m) :=
        Real.rpow_le_rpow_of_nonpos hpos hk'.2.1.le (by linarith)
      have h2 : (D.R N / 4) ^ (-m) = 4 ^ m * D.R N ^ (-m) := by
        rw [Real.div_rpow (M.R_pos N).le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4)]
        field_simp
      calc Cm * ‖freqPt D.L k‖ ^ (-m) ≤ |Cm| * ‖freqPt D.L k‖ ^ (-m) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (norm_nonneg _) _)
        _ ≤ |Cm| * (4 ^ m * D.R N ^ (-m)) := mul_le_mul_of_nonneg_left (h1.trans h2.le) (abs_nonneg _)
        _ = _ := by ring
    have havg : |(R.card : ℝ)⁻¹ * ∑ k ∈ R, ε k| ≤ |Cm| * 4 ^ m * D.R N ^ (-m) := by
      rw [abs_mul, abs_inv, Nat.abs_cast, inv_mul_le_iff₀ hN]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum hε).trans (le_of_eq ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [abs_mul, abs_neg, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.log 2)]
    calc (2 * Real.log 2)⁻¹ * |(R.card : ℝ)⁻¹ * ∑ k ∈ R, ε k| ≤ (2 * Real.log 2)⁻¹ * (|Cm| * 4 ^ m * D.R N ^ (-m)) :=
          mul_le_mul_of_nonneg_left havg (by positivity)
      _ = _ := by ring
end ContModelPaper

/-- **A pilot with the bounds of Lemmas `lem:pilot`/`lem:ratiopilot` meets the rate condition of Theorem
`thm:unknownbeta`** when `m = min(γ₁, 2) > d/4`: `β̃ - β = o_P(R_N^{-d/4}(log R_N)^{-3/2})`. -/
theorem pilot_condition_of_bound {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {R : ℕ → ℝ}
    (hR : Tendsto R atTop atTop) {d m : ℝ} (hd : 0 < d) (hm : d / 4 < m)
    {E : ℕ → Ω → ℝ} {U : ℕ → Ω → ℝ} {V : ℕ → ℝ} (hEUV : ∀ N ω, E N ω = U N ω + V N)
    (hU : IsBigOP (fun _ => P) atTop U (fun N => R N ^ (-(d / 2))))
    (hV : ∃ C, ∀ᶠ N in atTop, |V N| ≤ C * R N ^ (-m)) :
    IsLittleOP (fun _ => P) atTop E (fun N => pilotRate d (R N)) := by
  have h1 : (fun N => R N ^ (-(d / 2))) =o[atTop] fun N => pilotRate d (R N) :=
    ((pilotRate_iff d (d / 2)).2 (by linarith)).comp_tendsto hR
  have h2 : (fun N => R N ^ (-m)) =o[atTop] fun N => pilotRate d (R N) :=
    ((pilotRate_iff d m).2 hm).comp_tendsto hR
  have hU' : IsLittleOP (fun _ => P) atTop U (fun N => pilotRate d (R N)) := hU.trans_isLittleO h1
  obtain ⟨C, hC⟩ := hV
  have hV' : (fun N => V N) =o[atTop] fun N => pilotRate d (R N) := by
    refine Asymptotics.IsBigO.trans_isLittleO ?_ h2
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [hC, hR.eventually_gt_atTop 0] with N hN hRN
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hRN _)]; exact hN
  have hV'' : IsLittleOP (fun _ => P) atTop (fun N (_ : Ω) => V N) (fun N => pilotRate d (R N)) :=
    isLittleOP_of_isLittleO hV'
  have := hU'.add hV''
  exact this.congr_norm (Eventually.of_forall fun N ω => by rw [hEUV])

end Microergodic
