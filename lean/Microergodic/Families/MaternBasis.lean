import Mathlib
import Microergodic.Grid.Theorem5bModel
import GaussianLean.PowerTerms.LogPowerSymbols

/-!
# Non-vacuity, part 1: the Matérn basis satisfies Assumption `ass:C` (with `C²` directions)
(paper: "Choice of basis and the estimand", Corollaries `cor:materall`, `cor:matern`)

The Matérn basis `b_j(ω; b) = (α_b² + |ω|²)^{-b-j}`, `j = 0, …, J`, with `A = α_b² > 0`, constant direction functions
`e_j = 1`, exponents `γ_j = 2j`, `γ_{J+1} = 2(J+1)` and the unit upper triangular
`T_{ji} = binom(-b-j, i-j) A^{i-j}` (`i ≥ j`):
* `mBasis_sub_jet`: `b_j - ∑_i T_{ji} |ω|^{-2b-2i} = R_{J+1-j}(b+j; A, |ω|²)` (the jet remainder of `PowerTerms.InversePowerJet`);
* `mBasis_expansion`: the remainder bound of `ass:C`, uniform for `0 < b ≤ S`;
* `mBasis_assC2`: **`AssC2 (mBasis A J b) mDir b (mGamma J) (mGammaR J)`** for every `b > 0` (`d ≥ 1`).
-/

open MeasureTheory GaussianLean Metric Finset Real
open scoped Topology

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d : ℕ}

/-- The Matérn basis `b_j(ω) = (A + |ω|²)^{-(b+j)}`. -/
noncomputable def mBasis (A : ℝ) (J : ℕ) (b : ℝ) : Fin (J + 1) → Freq d → ℝ :=
  fun j ω => (A + ‖ω‖ ^ 2) ^ (-(b + (j : ℕ)))

/-- Constant direction functions `e_j = 1`. -/
def mDir (J : ℕ) : Fin (J + 1) → Freq d → ℝ := fun _ _ => 1

/-- `γ_j = 2j`. -/
def mGamma (J : ℕ) : Fin (J + 1) → ℝ := fun j => 2 * ((j : ℕ) : ℝ)

/-- `γ_{J+1} = 2(J+1)`. -/
def mGammaR (J : ℕ) : ℝ := 2 * ((J : ℝ) + 1)

/-- `T_{ji} = binom(-b-j, i-j) A^{i-j}` for `i ≥ j`. -/
noncomputable def mT (A : ℝ) (J : ℕ) (b : ℝ) : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ :=
  fun j i => if j ≤ i then mwc ((i : ℕ) - (j : ℕ)) (b + (j : ℕ)) * A ^ ((i : ℕ) - (j : ℕ)) else 0

lemma mBasis_contDiff {A : ℝ} (hA : 0 < A) (J : ℕ) (b : ℝ) (j : Fin (J + 1)) {n : WithTop ℕ∞} :
    ContDiff ℝ n (mBasis (d := d) A J b j) :=
  (contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne fun ω => by positivity

lemma mT_diag (A : ℝ) (J : ℕ) (b : ℝ) (j : Fin (J + 1)) : mT A J b j j = 1 := by
  simp [mT, mwc_zero]

lemma mT_lower (A : ℝ) (J : ℕ) (b : ℝ) (i j : Fin (J + 1)) (h : i < j) : mT A J b j i = 0 := by
  simp [mT, not_le.2 h]

/-- **The basis minus its jet is the jet remainder.** -/
theorem mBasis_sub_jet (A : ℝ) (J : ℕ) (b : ℝ) (j : Fin (J + 1)) {ω : Freq d} (hω : ω ≠ 0) :
    mBasis A J b j ω - ∑ i, mT A J b j i * jetTerm (mDir J i) (2 * b + mGamma J i) ω =
      mwR (J + 1 - j) (b + (j : ℕ)) A (0 + ‖ω‖ ^ 2) := by
  have hr : 0 < ‖ω‖ := norm_pos_iff.2 hω
  have hpow : ∀ x : ℝ, (‖ω‖ ^ 2) ^ x = ‖ω‖ ^ (2 * x) := fun x => by
    rw [← rpow_natCast, ← rpow_mul hr.le]; norm_num
  set g : ℕ → ℝ := fun m => mwc m (b + (j : ℕ)) * A ^ m * (‖ω‖ ^ 2) ^ (-(b + (j : ℕ)) - m)
  have hterm : ∀ i : Fin (J + 1), mT A J b j i * jetTerm (mDir J i) (2 * b + mGamma J i) ω =
      if (j : ℕ) ≤ i then g ((i : ℕ) - (j : ℕ)) else 0 := by
    intro i
    simp only [mT, jetTerm, mDir, mGamma, one_mul, Fin.le_iff_val_le_val]
    split_ifs with h
    · simp only [g]
      rw [hpow, Nat.cast_sub h]
      push_cast
      congr 2; ring
    · simp
  rw [Finset.sum_congr rfl fun i _ => hterm i]
  rw [Fin.sum_univ_eq_sum_range (fun i => if (j : ℕ) ≤ i then g (i - j) else 0) (J + 1)]
  have hsplit : J + 1 = (j : ℕ) + (J + 1 - j) := by omega
  have hadd := Finset.sum_range_add (fun i => if (j : ℕ) ≤ i then g (i - j) else 0) (j : ℕ) (J + 1 - j)
  rw [← hsplit] at hadd
  rw [hadd]
  have h0 : ∑ x ∈ range (j : ℕ), (if (j : ℕ) ≤ x then g (x - j) else 0) = 0 :=
    Finset.sum_eq_zero fun x hx => by simp [not_le.2 (Finset.mem_range.1 hx)]
  have h1 : ∑ x ∈ range (J + 1 - j), (if (j : ℕ) ≤ (j : ℕ) + x then g ((j : ℕ) + x - j) else 0) =
      ∑ x ∈ range (J + 1 - j), g x := Finset.sum_congr rfl fun x _ => by simp
  rw [h0, h1, zero_add, mwR, zero_add]
  rfl

/-- `2(b+j) + 2(J+1-j) = 2b + γ_{J+1}`. -/
lemma mExp (J : ℕ) (b : ℝ) (j : Fin (J + 1)) :
    2 * (b + ((j : ℕ) : ℝ)) + 2 * (((J + 1 - j : ℕ)) : ℝ) = 2 * b + mGammaR J := by
  rw [Nat.cast_sub (by omega), mGammaR]; push_cast; ring

/-- The remainder constant of `ass:C`, uniform for `0 ≤ b ≤ S`. -/
noncomputable def mExpC (A : ℝ) (J : ℕ) (S : ℝ) : ℝ := ∑ j : Fin (J + 1), 3 * mwK (J + 1 - j) (S + J) A

/-- **The remainder bound of Assumption `ass:C`**, uniform in `0 ≤ b ≤ S`. -/
theorem mBasis_expansion {A : ℝ} (hA : 0 < A) (J : ℕ) {b S : ℝ} (hb : 0 ≤ b) (hS : b ≤ S) (j : Fin (J + 1)) :
    ∀ k ≤ 2, ∀ ω : Freq d, 1 ≤ ‖ω‖ →
      ‖iteratedFDeriv ℝ k (fun ω => mBasis A J b j ω -
        ∑ i, mT A J b j i * jetTerm (mDir J i) (2 * b + mGamma J i) ω) ω‖ ≤
        mExpC A J S * ‖ω‖ ^ (-(2 * b + mGammaR J) - k) := by
  intro k hk ω hω
  have hj : ((j : ℕ) : ℝ) ≤ J := by exact_mod_cast Nat.lt_succ_iff.1 j.2
  have := mwR_symbol (V := Freq d) (J + 1 - j) (s := b + (j : ℕ)) (S := S + J) (A := A) (B := 0) (R₀ := 1)
    (by positivity) (by linarith) le_rfl (by simpa using hA) le_rfl (by nlinarith)
    (F := fun ω => mBasis A J b j ω - ∑ i, mT A J b j i * jetTerm (mDir J i) (2 * b + mGamma J i) ω)
    (fun y hy => mBasis_sub_jet A J b j hy) k hk ω hω
  rw [mExp] at this
  refine this.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact Finset.single_le_sum (f := fun j : Fin (J + 1) => 3 * mwK (J + 1 - j) (S + J) A)
    (fun i _ => mul_nonneg (by norm_num) (mwK_nonneg _ (by linarith) A)) (Finset.mem_univ j)

/-- `|b_j| ≤ κ^{-(S+J)}`, `κ = min(A,1)/2`, uniform for `0 ≤ b ≤ S`. -/
theorem mBasis_abs_le {A : ℝ} (hA : 0 < A) (J : ℕ) {b S : ℝ} (hb : 0 ≤ b) (hS : b ≤ S) (j : Fin (J + 1))
    (ω : Freq d) : |mBasis A J b j ω| ≤ (min A 1 / 2) ^ (-(S + J)) := by
  have hj : ((j : ℕ) : ℝ) ≤ J := by exact_mod_cast Nat.lt_succ_iff.1 j.2
  have h := (mw_bracket hA (s := b + (j : ℕ)) (S := S + J) (by positivity) (by linarith) (norm_nonneg ω)).2
  rw [mBasis, abs_of_pos (by positivity)]
  refine h.trans ?_
  have : (1 + ‖ω‖) ^ (-(2 * (b + ((j : ℕ) : ℝ)))) ≤ 1 :=
    rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith)
  have hk : 0 ≤ (min A 1 / 2) ^ (-(S + J)) := by positivity
  nlinarith

lemma mBasis_zero (A : ℝ) (J : ℕ) (b : ℝ) (ω : Freq d) : mBasis A J b 0 ω = (A + ‖ω‖ ^ 2) ^ (-b) := by
  simp [mBasis]

/-- Two-sided bound on `b_0`, uniform for `0 ≤ b ≤ S`. -/
theorem mBasis0_bracket {A : ℝ} (hA : 0 < A) (J : ℕ) {b S : ℝ} (hb : 0 ≤ b) (hS : b ≤ S) (ω : Freq d) :
    (A + 1) ^ (-S) * (1 + ‖ω‖) ^ (-(2 * b)) ≤ mBasis A J b 0 ω ∧
      mBasis A J b 0 ω ≤ (min A 1 / 2) ^ (-S) * (1 + ‖ω‖) ^ (-(2 * b)) := by
  rw [mBasis_zero]; exact mw_bracket hA hb hS (norm_nonneg ω)

/-- A unit vector of `ℝ^d`, `d ≥ 1`. -/
lemma exists_unit (hd : 0 < d) : ∃ y ∈ sphere (0 : Freq d) 1, True :=
  ⟨EuclideanSpace.single ⟨0, hd⟩ 1, by simp, trivial⟩

/-- **Assumption `ass:C` with `C²` directions for the Matérn basis**, any `b > 0`. -/
theorem mBasis_assC2 (hd : 0 < d) {A : ℝ} (hA : 0 < A) (J : ℕ) {b : ℝ} (hb : 0 < b) :
    AssC2 (mBasis (d := d) A J b) (mDir J) b (mGamma J) (mGammaR J) where
  meas j := (mBasis_contDiff hA J b j (n := 0)).continuous.measurable
  bdd := ⟨_, fun j ω => mBasis_abs_le hA J hb.le le_rfl j ω⟩
  even j ω := by simp [mBasis]
  b0_asymp := ⟨_, _, by positivity, fun ω => mBasis0_bracket hA J hb.le le_rfl ω⟩
  e_cont j := continuousOn_const
  e_even j y := rfl
  e_ne j := by
    obtain ⟨y, hy, -⟩ := exists_unit hd
    exact ⟨y, hy, one_ne_zero⟩
  e0_pos y _ := one_pos
  expansion := ⟨mT A J b, mExpC A J b, mT_diag A J b, fun i j h => mT_lower A J b i j h,
    fun j k hk ω hω => mBasis_expansion hA J hb.le le_rfl j k hk ω hω⟩
  e_C2 j := contDiffOn_const
  b_C2 j := (mBasis_contDiff hA J b j).contDiffOn

end Microergodic
