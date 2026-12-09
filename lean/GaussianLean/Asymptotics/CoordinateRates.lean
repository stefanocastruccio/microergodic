import Mathlib
import GaussianLean.Asymptotics.StochasticOrder
import GaussianLean.PeriodogramRegression.Algebra
import GaussianLean.Lattice.PSeries

/-!
# Coordinate rates from a `D_N^{1/2}`-normalized limit
(paper: Theorem `thm:unknownbeta`, "Consequently `β̂ - β = O_P(N^{-d/2})`, `μ̂_0 - μ_0 = O_P(N^{-d/2}log N)`,
the rates of `μ̂_j`, `j ≥ 1`, are those of Theorem `thm:clt`")

* `coord_isBigOP_of_sqrtD`: if `D_N^{1/2} v_N = O_P(1)` and `D_{N,jj} ≥ c r_N` eventually, then `v_{N,j} = O_P(r_N^{-1/2})`;
* `isBigOP_of_mul_one_sub`: if `X(1 - W) = Q` with `Q = O_P(s)` and `W = o_P(1)`, then `X = O_P(s)` (used to pass from the
  re-centered `μ̂^c_0` to `μ̂_0`).
-/

open MeasureTheory Filter Matrix
open scoped ENNReal Topology

namespace GaussianLean

variable {Ω : ℕ → Type*} {m : ∀ N, MeasurableSpace (Ω N)} {P : ∀ N, Measure (Ω N)}

/-- `‖D^{1/2}v‖ ≥ √(D_jj)|v_j|`. -/
lemma abs_coord_le_sqrtD {ι : Type*} {p : ℕ} (K : Finset ι) (a : ι → Fin p → ℝ) (v : Fin p → ℝ) (j : Fin p) :
    Real.sqrt (gramDiag K a j) * |v j| ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD K a) (WithLp.toLp 2 v)‖ := by
  have h := abs_apply_le_norm (d := p) (Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD K a) (WithLp.toLp 2 v)) j
  simp only [toEuclideanCLM_toLp, PiLp.toLp_apply, sqrtD, mulVec_diagonal] at h
  rwa [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at h

/-- **Coordinate rates**: `D_N^{1/2}v_N = O_P(1)` and `D_{N,jj} ≥ c r_N` give `v_{N,j} = O_P(r_N^{-1/2})`. -/
theorem coord_isBigOP_of_sqrtD {ι : Type*} {p : ℕ} {K : ℕ → Finset ι} {a : ℕ → ι → Fin p → ℝ}
    {v : ∀ N, Ω N → Fin p → ℝ}
    (hX : IsBigOP P atTop (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (K N) (a N)) (WithLp.toLp 2 (v N ω))) 1)
    (j : Fin p) {c : ℝ} {r : ℕ → ℝ} (hc : 0 < c) (hr : ∀ᶠ N in atTop, 0 < r N)
    (hD : ∀ᶠ N in atTop, c * r N ≤ gramDiag (K N) (a N) j) :
    IsBigOP P atTop (fun N ω => v N ω j) (fun N => (Real.sqrt (r N))⁻¹) := by
  intro δ hδ
  obtain ⟨M, hM⟩ := hX δ hδ
  refine ⟨M / Real.sqrt c, ?_⟩
  filter_upwards [hM, hD, hr] with N hN hDN hrN
  refine le_trans (measure_mono fun ω hω => ?_) hN
  simp only [Set.mem_ofPred_eq, Pi.one_apply, norm_one, mul_one] at hω ⊢
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  have hsr : 0 < Real.sqrt (r N) := Real.sqrt_pos.2 hrN
  have h1 := abs_coord_le_sqrtD (K N) (a N) (v N ω) j
  have h2 : Real.sqrt c * Real.sqrt (r N) ≤ Real.sqrt (gramDiag (K N) (a N) j) := by
    rw [← Real.sqrt_mul hc.le]; exact Real.sqrt_le_sqrt hDN
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hsr)] at hω
  have h3 : M < Real.sqrt c * Real.sqrt (r N) * |v N ω j| := by
    have := mul_lt_mul_of_pos_left hω (mul_pos hsc hsr)
    calc M = Real.sqrt c * Real.sqrt (r N) * (M / Real.sqrt c * (Real.sqrt (r N))⁻¹) := by
          field_simp
      _ < _ := this
  calc M < Real.sqrt c * Real.sqrt (r N) * |v N ω j| := h3
    _ ≤ Real.sqrt (gramDiag (K N) (a N) j) * |v N ω j| := mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
    _ ≤ _ := h1

/-- **Dividing out a factor `1 - o_P(1)`**: `X(1 - W) = Q`, `Q = O_P(s)`, `W = o_P(1)` give `X = O_P(s)`. -/
theorem isBigOP_of_mul_one_sub {X W Q : ∀ N, Ω N → ℝ} {s : ℕ → ℝ}
    (hQ : IsBigOP P atTop Q s) (hW : IsLittleOP P atTop W 1)
    (heq : ∀ N ω, X N ω * (1 - W N ω) = Q N ω) : IsBigOP P atTop X s := by
  intro δ hδ
  have hδ2 : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  obtain ⟨M, hM⟩ := hQ (δ / 2) hδ2
  have hW' := (hW (1 / 2) (by norm_num)).eventually (gt_mem_nhds hδ2)
  refine ⟨2 * max M 0, ?_⟩
  filter_upwards [hM, hW'] with N hN hWN
  have hsub : {ω | 2 * max M 0 * ‖s N‖ < ‖X N ω‖} ⊆
      {ω | M * ‖s N‖ < ‖Q N ω‖} ∪ {ω | 1 / 2 * ‖(1 : ℕ → ℝ) N‖ < ‖W N ω‖} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Pi.one_apply, norm_one, mul_one] at hω ⊢
    by_contra hcon
    push Not at hcon
    obtain ⟨hq, hw⟩ := hcon
    rw [Real.norm_eq_abs] at hw hq hω
    have hq' := heq N ω
    have h1 : |X N ω| / 2 ≤ |Q N ω| := by
      rw [← hq', abs_mul]
      have : 1 / 2 ≤ |1 - W N ω| := by
        have := abs_sub_abs_le_abs_sub 1 (W N ω); rw [abs_one] at this; linarith
      nlinarith [abs_nonneg (X N ω)]
    have hs : 0 ≤ ‖s N‖ := norm_nonneg _
    have : |X N ω| ≤ 2 * max M 0 * ‖s N‖ := by
      have := mul_le_mul_of_nonneg_right (le_max_left M 0) hs
      linarith
    simp only [Real.norm_eq_abs] at this hω
    linarith
  calc P N {ω | 2 * max M 0 * ‖s N‖ < ‖X N ω‖}
      ≤ P N {ω | M * ‖s N‖ < ‖Q N ω‖} + P N {ω | 1 / 2 * ‖(1 : ℕ → ℝ) N‖ < ‖W N ω‖} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ δ / 2 + δ / 2 := add_le_add hN hWN.le
    _ = δ := ENNReal.add_halves δ

end GaussianLean
