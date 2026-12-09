import Mathlib
import GaussianLean.Asymptotics.StochasticOrder

/-!
# Helpers for `o_P`, `O_P` on varying probability spaces, and rates of real sequences

* `exists_vanishing_of_isLittleOP`: the **diagonal argument**: `X_N = o_P(r_N)` gives deterministic `c_N → 0`, `c_N > 0`,
  with `P(|X_N| > c_N|r_N|) → 0`;
* `IsBigOP.scale_tendsto`, `IsLittleOP.mul_real`, `isLittleOP_finset_sum`, `isLittleOP_toLp_of_coord`,
  `isLittleOP_of_abs_le_on`, `isLittleOP_det_add_mul`: calculus of `o_P`/`O_P`;
* `isBigOP_of_integral_le_mul'`: Markov with a scale, `E X_N ≤ C s_N` gives `X_N = O_P(s_N)`;
* `one_add_rpow_tendsto_one`, `one_add_log_le_three_log`, `tendsto_mul_LN_pow`, `sqrt_pow_eq_rpow`: rates.
-/

open MeasureTheory ProbabilityTheory Filter Finset Asymptotics
open scoped Real Topology ENNReal

namespace GaussianLean

set_option linter.unusedSectionVars false

section Diagonal

variable {Ω : ℕ → Type*} {m : ∀ N, MeasurableSpace (Ω N)} {P : ∀ N, Measure (Ω N)}
  {E : Type*} [SeminormedAddCommGroup E]

/-- **The diagonal argument**: `X_N = o_P(r_N)` gives deterministic `c_N > 0`, `c_N → 0`, with
`P(c_N|r_N| < ‖X_N‖) → 0`. -/
theorem exists_vanishing_of_isLittleOP {X : ∀ N, Ω N → E} {r : ℕ → ℝ} (h : IsLittleOP P atTop X r) :
    ∃ c : ℕ → ℝ, (∀ N, 0 < c N) ∧ Tendsto c atTop (𝓝 0) ∧
      Tendsto (fun N => P N {ω | c N * ‖r N‖ < ‖X N ω‖}) atTop (𝓝 0) := by
  classical
  have hm : ∀ n : ℕ, ∀ᶠ N in atTop,
      P N {ω | (1 / ((n : ℝ) + 1)) * ‖r N‖ < ‖X N ω‖} ≤ (((n + 1 : ℕ) : ℝ≥0∞))⁻¹ := fun n =>
    (h _ (by positivity)).eventually (Iic_mem_nhds (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top _)))
  choose g hg using fun n => eventually_atTop.1 (hm n)
  set M : ℕ → ℕ := fun N => Nat.findGreatest (fun n => ∀ n' ≤ n, g n' ≤ N) N
  have hMtop : Tendsto M atTop atTop := by
    refine tendsto_atTop.2 fun n0 => ?_
    filter_upwards [eventually_ge_atTop n0, eventually_ge_atTop ((Finset.range (n0 + 1)).sup g)] with N h1 h2
    refine Nat.le_findGreatest h1 fun n' hn' => le_trans ?_ h2
    exact Finset.le_sup (f := g) (Finset.mem_range.2 (Nat.lt_succ_of_le hn'))
  refine ⟨fun N => 1 / ((M N : ℝ) + 1), fun N => by positivity,
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hMtop, ?_⟩
  have hlim : Tendsto (fun N => (((M N + 1 : ℕ) : ℝ≥0∞))⁻¹) atTop (𝓝 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp ((tendsto_add_atTop_nat 1).comp hMtop)
  refine tendsto_zero_of_eventually_le hlim ?_
  filter_upwards [eventually_ge_atTop (g 0)] with N hN
  have hspec : ∀ n' ≤ M N, g n' ≤ N :=
    Nat.findGreatest_spec (P := fun n => ∀ n' ≤ n, g n' ≤ N) (Nat.zero_le N)
      (fun n' hn' => by rw [Nat.le_zero.1 hn']; exact hN)
  exact hg (M N) N (hspec (M N) le_rfl)

end Diagonal

/-! ### Generic helpers -/

section Helpers

variable {Ω : ℕ → Type*} {m : ∀ N, MeasurableSpace (Ω N)} {P : ∀ N, Measure (Ω N)}

/-- If `‖X‖ ≤ ‖Y‖` on events of probability `→ 1` and `Y = o_P(1)`, then `X = o_P(1)`. -/
theorem isLittleOP_of_le_on {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    {X : ∀ N, Ω N → E} {Y : ∀ N, Ω N → F} (A : ∀ N, Set (Ω N))
    (hA : Tendsto (fun N => P N (A N)ᶜ) atTop (𝓝 0)) (hXY : ∀ᶠ N in atTop, ∀ ω ∈ A N, ‖X N ω‖ ≤ ‖Y N ω‖)
    (hY : IsLittleOP P atTop Y 1) : IsLittleOP P atTop X 1 := by
  intro ε hε
  have h := (hY ε hε).add hA
  rw [add_zero] at h
  refine tendsto_zero_of_eventually_le h ?_
  filter_upwards [hXY] with N hN
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  by_cases hωA : ω ∈ A N
  · left; simp only [Set.mem_ofPred_eq] at hω ⊢; exact lt_of_lt_of_le hω (hN ω hωA)
  · right; exact hωA

/-- **Markov**: nonnegative `W_N` with `E W_N ≤ C` is `O_P(1)`. -/
theorem isBigOP_of_integral_le [∀ N, IsProbabilityMeasure (P N)] {W : ∀ N, Ω N → ℝ}
    (hW0 : ∀ N ω, 0 ≤ W N ω) (hint : ∀ᶠ N in atTop, Integrable (W N) (P N)) {C : ℝ}
    (hE : ∀ᶠ N in atTop, ∫ ω, W N ω ∂(P N) ≤ C) : IsBigOP P atTop W 1 := by
  intro δ hδ
  obtain ⟨η, hη, hηδ⟩ : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal η ≤ δ := by
    by_cases ht : δ = ⊤
    · exact ⟨1, one_pos, by rw [ht]; exact le_top⟩
    · exact ⟨δ.toReal, ENNReal.toReal_pos hδ.ne' ht, by rw [ENNReal.ofReal_toReal ht]⟩
  set M := (|C| + 1) / η
  have hM : 0 < M := by positivity
  refine ⟨M, ?_⟩
  filter_upwards [hint, hE] with N hN hEN
  have hmk := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall (hW0 N)) hN M
  have hreal : (P N).real {ω | M ≤ W N ω} ≤ η := by
    have : M * (P N).real {ω | M ≤ W N ω} ≤ |C| + 1 := hmk.trans (hEN.trans (by linarith [le_abs_self C]))
    calc (P N).real {ω | M ≤ W N ω} = (M * (P N).real {ω | M ≤ W N ω}) / M := by field_simp
      _ ≤ (|C| + 1) / M := by gcongr
      _ = η := by simp only [M]; field_simp
  calc P N {ω | M * ‖(1 : ℕ → ℝ) N‖ < ‖W N ω‖} ≤ P N {ω | M ≤ W N ω} := measure_mono fun ω hω => by
        simp only [Set.mem_ofPred_eq, Pi.one_apply, norm_one, mul_one, Real.norm_eq_abs,
          abs_of_nonneg (hW0 N ω)] at hω ⊢
        exact hω.le
    _ = ENNReal.ofReal ((P N).real {ω | M ≤ W N ω}) := (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal hreal
    _ ≤ δ := hηδ

end Helpers

/-- `‖v‖₂ ≤ ∑_i |v_i|`. -/
lemma norm_toLp_le_sum_abs {p : ℕ} (v : Fin p → ℝ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin p))‖ ≤ ∑ i, |v i| := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨sum_nonneg fun i _ => abs_nonneg _, ?_⟩
  rw [sq, Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  simp only [Real.norm_eq_abs, sq]
  exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun i => |v i|) (fun j _ => abs_nonneg _)
    (mem_univ i)) (abs_nonneg _)

/-- `(1 + R)^{2ε} → 1` when `ε log R → 0`, `ε ≥ 0`, `R → ∞`. -/
lemma one_add_rpow_tendsto_one {R ε : ℕ → ℝ} (hR : Tendsto R atTop atTop) (hε0 : ∀ N, 0 ≤ ε N)
    (hε : Tendsto (fun N => ε N * Real.log (R N)) atTop (𝓝 0)) :
    Tendsto (fun N => (1 + R N) ^ (2 * ε N)) atTop (𝓝 1) := by
  have hup : Tendsto (fun N => 4 * (ε N * Real.log (R N))) atTop (𝓝 0) := by
    simpa using hε.const_mul 4
  have hexp : Tendsto (fun N => 2 * ε N * Real.log (1 + R N)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hup
    · filter_upwards [hR.eventually_ge_atTop 0] with N hN
      have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + R N by linarith)
      have := hε0 N
      positivity
    · filter_upwards [hR.eventually_ge_atTop 2] with N hN
      have h1 : Real.log (1 + R N) ≤ 2 * Real.log (R N) := by
        rw [← Real.log_rpow (by linarith)]
        refine Real.log_le_log (by linarith) ?_
        norm_num; nlinarith
      have := hε0 N
      nlinarith
  have := (Real.continuous_exp.tendsto 0).comp hexp
  rw [Real.exp_zero] at this
  refine this.congr' ?_
  filter_upwards [hR.eventually_ge_atTop 0] with N hN
  simp only [Function.comp_apply]
  rw [Real.rpow_def_of_pos (by linarith)]; ring_nf

/-! ### Helpers -/

section Helpers

variable {Ω : ℕ → Type*} {m : ∀ N, MeasurableSpace (Ω N)} {P : ∀ N, Measure (Ω N)}

/-- `Y = O_P(r)` and `d r → 0` give `d Y = o_P(1)`. -/
theorem IsBigOP.scale_tendsto {Y : ∀ N, Ω N → ℝ} {r d : ℕ → ℝ} (hY : IsBigOP P atTop Y r)
    (hdr : Tendsto (fun N => d N * r N) atTop (𝓝 0)) :
    IsLittleOP P atTop (fun N ω => d N * Y N ω) 1 := by
  have h := (isBigOP_of_isBigO (P := P) (isBigO_refl d atTop)).smul hY
  have h2 : (fun N => d N * r N) =o[atTop] (fun _ => (1 : ℝ)) := (isLittleO_one_iff ℝ).2 hdr
  exact (h.trans_isLittleO h2).congr_norm (Eventually.of_forall fun N ω => by simp [smul_eq_mul])

/-- The product of two real `o_P(1)` is `o_P(1)`. -/
theorem IsLittleOP.mul_real {U V : ∀ N, Ω N → ℝ} (hU : IsLittleOP P atTop U 1) (hV : IsLittleOP P atTop V 1) :
    IsLittleOP P atTop (fun N ω => U N ω * V N ω) 1 := by
  have h := hU.smul hV.isBigOP
  rw [mul_one] at h
  exact h.congr_norm (Eventually.of_forall fun N ω => by simp [smul_eq_mul])

/-- Finite sums of `o_P(1)`. -/
theorem isLittleOP_finset_sum {ι : Type*} (t : Finset ι) {E : Type*} [SeminormedAddCommGroup E]
    {X : ι → ∀ N, Ω N → E} (h : ∀ i ∈ t, IsLittleOP P atTop (X i) 1) :
    IsLittleOP P atTop (fun N ω => ∑ i ∈ t, X i N ω) 1 := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (isLittleOP_zero (P := P) (l := atTop) (r := (1 : ℕ → ℝ)) (E := E))
  | insert a t ha ih =>
    have h1 := h a (mem_insert_self a t)
    have h2 := ih fun i hi => h i (mem_insert_of_mem hi)
    exact (h1.add h2).congr_norm (Eventually.of_forall fun N ω => by rw [sum_insert ha])

/-- A vector is `o_P(1)` if all its coordinates are. -/
theorem isLittleOP_toLp_of_coord {p : ℕ} {V : ∀ N, Ω N → Fin p → ℝ}
    (h : ∀ i, IsLittleOP P atTop (fun N ω => V N ω i) 1) :
    IsLittleOP P atTop (fun N ω => (WithLp.toLp 2 (V N ω) : EuclideanSpace ℝ (Fin p))) 1 := by
  have hs := isLittleOP_finset_sum (P := P) Finset.univ (X := fun i N ω => |V N ω i|) (fun i _ =>
    (h i).congr_norm (Eventually.of_forall fun N ω => by rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]))
  refine hs.of_norm_le 1 (Eventually.of_forall fun N ω => ?_)
  rw [one_mul]
  refine (norm_toLp_le_sum_abs _).trans ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (sum_nonneg fun i _ => abs_nonneg _)]

/-- If `|X| ≤ Y` on events of probability `→ 1` and `Y = o_P(1)`, then `X = o_P(1)` (real form). -/
theorem isLittleOP_of_abs_le_on {X Y : ∀ N, Ω N → ℝ} (A : ∀ N, Set (Ω N))
    (hA : Tendsto (fun N => P N (A N)ᶜ) atTop (𝓝 0)) (hXY : ∀ᶠ N in atTop, ∀ ω ∈ A N, |X N ω| ≤ Y N ω)
    (hY : IsLittleOP P atTop Y 1) : IsLittleOP P atTop X 1 :=
  isLittleOP_of_le_on A hA (hXY.mono fun N h ω hω => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (h ω hω).trans (le_abs_self _)) hY

end Helpers

section OPHelpers

variable {Ω : ℕ → Type*} {m : ∀ N, MeasurableSpace (Ω N)} {P : ∀ N, Measure (Ω N)}

/-- `a_N + b_N V_N = o_P(1)` for deterministic `a, b → 0` and `V = o_P(1)`. -/
theorem isLittleOP_det_add_mul {a b : ℕ → ℝ} {V : ∀ N, Ω N → ℝ} (ha : Tendsto a atTop (𝓝 0))
    (hb : Tendsto b atTop (𝓝 0)) (hV : IsLittleOP P atTop V 1) :
    IsLittleOP P atTop (fun N ω => a N + b N * V N ω) 1 := by
  have h1 : IsLittleOP P atTop (fun N (_ : Ω N) => a N) 1 :=
    isLittleOP_of_isLittleO ((isLittleO_one_iff ℝ).2 ha)
  have h2 := (isBigOP_of_isBigO (P := P) (hb.isBigO_one ℝ)).smul_isLittleOP hV
  rw [mul_one] at h2
  exact (h1.add h2).congr_norm (Eventually.of_forall fun N ω => by simp [smul_eq_mul])

end OPHelpers

lemma one_add_log_le_three_log {R : ℝ} (hR : Real.exp 1 ≤ R) : 1 + Real.log (1 + R) ≤ 3 * Real.log R := by
  have he : (2 : ℝ) < Real.exp 1 := by have := Real.add_one_lt_exp (x := 1) one_ne_zero; linarith
  have hR2 : 2 ≤ R := by linarith
  have hl : 1 ≤ Real.log R := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hR
  have h2R : 1 + R ≤ R ^ 2 := by nlinarith
  have := Real.log_le_log (by linarith) h2R
  rw [Real.log_pow] at this; push_cast at this; linarith

/-- `x_N (log R_N)^n → 0` for all `n` gives `x_N ℓ_N^n → 0`. -/
lemma tendsto_mul_LN_pow {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) {x : ℕ → ℝ} (hx0 : ∀ᶠ N in atTop, 0 ≤ x N)
    (h : ∀ n : ℕ, Tendsto (fun N => x N * Real.log (R N) ^ n) atTop (𝓝 0)) (n : ℕ) :
    Tendsto (fun N => x N * (1 + Real.log (1 + R N)) ^ n) atTop (𝓝 0) := by
  have h3 := (h n).const_mul (3 ^ n)
  rw [mul_zero] at h3
  refine squeeze_zero' ?_ ?_ h3
  · filter_upwards [hx0, hR.eventually_ge_atTop 0] with N hN hR0
    have : 0 ≤ 1 + Real.log (1 + R N) := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + R N by linarith); linarith
    positivity
  · filter_upwards [hx0, hR.eventually_ge_atTop (Real.exp 1)] with N hN hRe
    have hL := one_add_log_le_three_log hRe
    have hL0 : 0 ≤ 1 + Real.log (1 + R N) := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + R N by linarith [Real.exp_pos 1]); linarith
    calc x N * (1 + Real.log (1 + R N)) ^ n ≤ x N * (3 * Real.log (R N)) ^ n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL0 hL n) hN
      _ = 3 ^ n * (x N * Real.log (R N) ^ n) := by ring

lemma sqrt_pow_eq_rpow {R : ℝ} (hR : 0 ≤ R) (d : ℕ) : √(R ^ d) = R ^ ((d : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hR]; ring_nf

/-- **Markov with a scale** on varying spaces: nonnegative `X_N` with `E X_N ≤ C s_N`, `s_N > 0`, is `O_P(s_N)`. -/
theorem isBigOP_of_integral_le_mul' {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : ∀ N, Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)] {X : ∀ N, Ω N → ℝ} (hX0 : ∀ N ω, 0 ≤ X N ω)
    (hint : ∀ N, Integrable (X N) (P N)) {s : ℕ → ℝ}
    (hs : ∀ᶠ N in atTop, 0 < s N) {C : ℝ} (hE : ∀ᶠ N in atTop, ∫ ω, X N ω ∂(P N) ≤ C * s N) :
    IsBigOP P atTop X s := by
  set W : ∀ N, Ω N → ℝ := fun N ω => X N ω / |s N|
  have hW : IsBigOP P atTop W 1 := by
    refine isBigOP_of_integral_le (P := P) (fun N ω => div_nonneg (hX0 N ω) (abs_nonneg _))
      (Eventually.of_forall fun N => (hint N).div_const _) (C := C) ?_
    filter_upwards [hs, hE] with N hsN hEN
    show ∫ ω, X N ω / |s N| ∂(P N) ≤ C
    rw [integral_div, abs_of_pos hsN, div_le_iff₀ hsN]; exact hEN
  have h := (isBigOP_of_isBigO (P := P) (Asymptotics.isBigO_refl s atTop)).smul hW
  rw [mul_one] at h
  refine h.of_norm_le 1 ?_
  filter_upwards [hs] with N hsN ω
  simp only [W, smul_eq_mul, Real.norm_eq_abs, one_mul, abs_of_pos hsN]
  rw [abs_mul, abs_of_pos hsN, abs_div, abs_of_pos hsN]
  field_simp
  exact le_rfl

end GaussianLean
