import Mathlib
import Microergodic.Families.MaternContinuous
import Microergodic.Theorem3.SecondaryClaims

/-!
# The bracket basis `b_j = ⟨ω⟩^{-2β-γ_j}` (paper: `cor:familiesfull`, items 1–2) and a generic continuous design

* `brkPsi`: a smooth `ψ : ℝ → ℝ` with `ψ(t) = t` for `t ≥ 1/4` and `(1+t)/10 ≤ ψ(t) ≤ 1+t` for `t ≥ 0`;
  `⟨ω⟩² = ψ(|ω|²)` is the paper's smooth positive bracket, equal to `|ω|²` for `|ω| ≥ 1/2`.
* `brkBasis β γ j ω = ψ(|ω|²)^{-(β+γ_j/2)} = ⟨ω⟩^{-2β-γ_j}`, any real exponents `0 = γ_0 ≤ γ_j`.
* `brkBasis_assC2`: **Assumption `ass:C` (with `C²` directions `e_j = 1`) with `T = I`** and remainder `0`.
* `brkBasis_assAB`: Assumptions `ass:A`–`ass:B` in the compatible form `f = ∑ c_j b_j + R̃`, from a symbol bound on
  `f - ∑ c_j|ω|^{-2β-γ_j}` (the jet expansion with direction-free coefficients and its first two derivatives).
* `bDesign`, `bDesign_contModelPaper`: the concrete continuous design of `Families.MaternContinuous` with an arbitrary basis, and
  `ContModelPaper` for it from `AssC2` + `AssAB`.
-/

open MeasureTheory GaussianLean Metric Finset Real Filter
open scoped Topology

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d : ℕ}

/-! ### The smooth bracket -/

/-- `ψ(t) = s(t)t + (1-s(t))/8`, `s(t) = smoothTransition(8t-1)`. -/
noncomputable def brkPsi (t : ℝ) : ℝ :=
  smoothTransition (8 * t - 1) * t + (1 - smoothTransition (8 * t - 1)) / 8

lemma brkPsi_contDiff {n : ℕ∞} : ContDiff ℝ n brkPsi := by
  unfold brkPsi
  have h : ContDiff ℝ n fun t : ℝ => smoothTransition (8 * t - 1) :=
    smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  exact (h.mul contDiff_id).add ((contDiff_const.sub h).div_const _)

lemma brkPsi_of_ge {t : ℝ} (h : 1 / 4 ≤ t) : brkPsi t = t := by
  rw [brkPsi, smoothTransition.one_of_one_le (by linarith)]; ring

lemma brkPsi_ge {t : ℝ} (_ht : 0 ≤ t) : (1 + t) / 10 ≤ brkPsi t := by
  by_cases h4 : 1 / 4 ≤ t
  · rw [brkPsi_of_ge h4]; linarith
  by_cases h8 : 1 / 8 ≤ t
  · have := smoothTransition.nonneg (8 * t - 1); have := smoothTransition.le_one (8 * t - 1)
    unfold brkPsi; nlinarith
  · rw [brkPsi, smoothTransition.zero_of_nonpos (by linarith)]; linarith

lemma brkPsi_le {t : ℝ} (ht : 0 ≤ t) : brkPsi t ≤ 1 + t := by
  have := smoothTransition.nonneg (8 * t - 1); have := smoothTransition.le_one (8 * t - 1)
  unfold brkPsi; nlinarith

lemma brkPsi_pos {t : ℝ} (ht : 0 ≤ t) : 0 < brkPsi t :=
  lt_of_lt_of_le (by linarith) (brkPsi_ge ht)

/-! ### The basis -/

/-- `b_j(ω) = ψ(|ω|²)^{-(β+γ_j/2)} = ⟨ω⟩^{-2β-γ_j}`. -/
noncomputable def brkBasis {J : ℕ} (β : ℝ) (γ : Fin (J + 1) → ℝ) : Fin (J + 1) → Freq d → ℝ :=
  fun j ω => brkPsi (‖ω‖ ^ 2) ^ (-(β + γ j / 2))

lemma brkBasis_contDiff {J : ℕ} (β : ℝ) (γ : Fin (J + 1) → ℝ) (j : Fin (J + 1)) {n : ℕ∞} :
    ContDiff ℝ n (brkBasis (d := d) β γ j) :=
  (brkPsi_contDiff.comp (contDiff_norm_sq ℝ)).rpow_const_of_ne fun ω =>
    (brkPsi_pos (sq_nonneg ‖ω‖)).ne'

lemma brkBasis_far {J : ℕ} (β : ℝ) (γ : Fin (J + 1) → ℝ) (j : Fin (J + 1)) {ω : Freq d} (h : 1 / 2 ≤ ‖ω‖) :
    brkBasis β γ j ω = ‖ω‖ ^ (-(2 * β + γ j)) := by
  have h0 : 0 ≤ ‖ω‖ := norm_nonneg ω
  rw [brkBasis, brkPsi_of_ge (by nlinarith), ← rpow_natCast, ← rpow_mul h0]
  congr 1; push_cast; ring

/-- Near any `ω` with `|ω| ≥ 1`, `b_j = |·|^{-2β-γ_j}`. -/
lemma brkBasis_eventually {J : ℕ} (β : ℝ) (γ : Fin (J + 1) → ℝ) {ω : Freq d} (h : 1 ≤ ‖ω‖) :
    ∀ᶠ ω' in 𝓝 ω, ∀ j, brkBasis β γ j ω' = ‖ω'‖ ^ (-(2 * β + γ j)) := by
  have : ∀ᶠ ω' in 𝓝 ω, 1 / 2 < ‖ω'‖ :=
    continuous_norm.continuousAt.eventually (lt_mem_nhds (by linarith))
  filter_upwards [this] with ω' hω' j
  exact brkBasis_far β γ j hω'.le

lemma brkBasis_le {J : ℕ} {β : ℝ} {γ : Fin (J + 1) → ℝ} (hβ : 0 ≤ β) (hγ : ∀ j, 0 ≤ γ j) (j : Fin (J + 1))
    (ω : Freq d) : |brkBasis β γ j ω| ≤ ∑ i, (1 / 10 : ℝ) ^ (-(β + γ i / 2)) := by
  have hp := brkPsi_pos (sq_nonneg ‖ω‖)
  rw [brkBasis, abs_of_pos (rpow_pos_of_pos hp _)]
  have h1 : (1 / 10 : ℝ) ≤ brkPsi (‖ω‖ ^ 2) := by
    have := brkPsi_ge (sq_nonneg ‖ω‖); nlinarith [sq_nonneg ‖ω‖]
  refine (rpow_le_rpow_of_nonpos (by norm_num) h1 (by linarith [hγ j])).trans ?_
  exact Finset.single_le_sum (f := fun i => (1 / 10 : ℝ) ^ (-(β + γ i / 2)))
    (fun i _ => by positivity) (Finset.mem_univ j)

lemma brkBasis0_bracket {J : ℕ} {β : ℝ} {γ : Fin (J + 1) → ℝ} (hβ : 0 ≤ β) (hγ0 : γ 0 = 0) (ω : Freq d) :
    1 * (1 + ‖ω‖) ^ (-(2 * β)) ≤ brkBasis β γ 0 ω ∧
      brkBasis β γ 0 ω ≤ (1 / 20 : ℝ) ^ (-β) * (1 + ‖ω‖) ^ (-(2 * β)) := by
  have h0 : 0 ≤ ‖ω‖ := norm_nonneg ω
  have hp := brkPsi_pos (sq_nonneg ‖ω‖)
  have hsq : ((1 + ‖ω‖) ^ 2) ^ (-β) = (1 + ‖ω‖) ^ (-(2 * β)) := by
    rw [← rpow_natCast, ← rpow_mul (by positivity)]; congr 1; push_cast; ring
  rw [brkBasis, hγ0, zero_div, add_zero, one_mul, ← hsq]
  constructor
  · refine rpow_le_rpow_of_nonpos hp ?_ (by linarith)
    have := brkPsi_le (sq_nonneg ‖ω‖); nlinarith
  · rw [← mul_rpow (by norm_num) (by positivity)]
    refine rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
    have := brkPsi_ge (sq_nonneg ‖ω‖); nlinarith [sq_nonneg (‖ω‖ - 1)]

/-- **Assumption `ass:C` with `C²` directions for the bracket basis**, `T = I`, remainder `0`. -/
theorem brkBasis_assC2 (hd : 0 < d) {J : ℕ} {β : ℝ} {γ : Fin (J + 1) → ℝ} (γR : ℝ) (hβ : 0 ≤ β)
    (hγ0 : γ 0 = 0) (hγ : ∀ j, 0 ≤ γ j) :
    AssC2 (brkBasis (d := d) β γ) (mDir J) β γ γR where
  meas j := (brkBasis_contDiff β γ j (n := 0)).continuous.measurable
  bdd := ⟨_, fun j ω => brkBasis_le hβ hγ j ω⟩
  even j ω := by simp [brkBasis]
  b0_asymp := ⟨_, _, one_pos, fun ω => brkBasis0_bracket hβ hγ0 ω⟩
  e_cont j := continuousOn_const
  e_even j y := rfl
  e_ne j := by
    obtain ⟨y, hy, -⟩ := exists_unit hd
    exact ⟨y, hy, one_ne_zero⟩
  e0_pos y _ := one_pos
  expansion := by
    refine ⟨1, 0, fun j => Matrix.one_apply_eq j, fun i j h => Matrix.one_apply_ne h.ne', ?_⟩
    intro j k hk ω hω
    have hz : (fun ω => brkBasis β γ j ω - ∑ i, (1 : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ) j i *
        jetTerm (mDir J i) (2 * β + γ i) ω) =ᶠ[𝓝 ω] fun _ => (0 : ℝ) := by
      filter_upwards [brkBasis_eventually β γ hω] with ω' h'
      simp [Matrix.one_apply, jetTerm, mDir, h' j]
    rw [(hz.iteratedFDeriv ℝ k).eq_of_nhds, zero_mul]
    have h := congrFun (iteratedFDeriv_zero (𝕜 := ℝ) (E := Freq d) (F := ℝ) (n := k)) ω
    rw [show (fun _ : Freq d => (0 : ℝ)) = 0 from rfl, h]; simp
  e_C2 j := contDiffOn_const
  b_C2 j := (brkBasis_contDiff β γ j).contDiffOn

/-- **Assumptions `ass:A`–`ass:B` for the bracket basis**, from the symbol bound of the direction-free jet expansion
`f - ∑_j c_j|ω|^{-2β-γ_j}` (on `{|ω| ≥ 1/2}` the basis is exactly the jet, `T = I`). -/
theorem brkBasis_assAB {J : ℕ} {f : Freq d → ℝ} {β γR : ℝ} {γ : Fin (J + 1) → ℝ} {c : Fin (J + 1) → ℝ}
    (hβ : 0 ≤ β) (hγ : ∀ j, 0 ≤ γ j) (hmeas : Measurable f)
    (hasymp : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ ∀ ω, c₁ * (1 + ‖ω‖) ^ (-(2 * β)) ≤ f ω ∧
      f ω ≤ c₂ * (1 + ‖ω‖) ^ (-(2 * β)))
    (hsym : ∃ C, ∀ k ≤ 2, ∀ ω : Freq d, 1 ≤ ‖ω‖ →
      ‖iteratedFDeriv ℝ k (fun ω => f ω - ∑ j, c j * ‖ω‖ ^ (-(2 * β + γ j))) ω‖ ≤
        C * ‖ω‖ ^ (-(2 * β + γR) - k))
    (hc0 : 0 < c 0) : AssAB f (brkBasis β γ) c β γR where
  meas := hmeas
  asymp := hasymp
  rem_bdd := by
    obtain ⟨c₁, c₂, hc₁, h⟩ := hasymp
    refine ⟨|c₂| + ∑ j, |c j| * ∑ i, (1 / 10 : ℝ) ^ (-(β + γ i / 2)), fun ω => ?_⟩
    have hf : |f ω| ≤ |c₂| := by
      have h1 : (1 + ‖ω‖) ^ (-(2 * β)) ≤ 1 :=
        rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith)
      have h0 : 0 ≤ (1 + ‖ω‖) ^ (-(2 * β)) := by positivity
      have hf0 : 0 ≤ f ω := le_trans (by positivity) (h ω).1
      rw [abs_of_nonneg hf0]
      nlinarith [(h ω).2, mul_nonneg (sub_nonneg.2 (le_abs_self c₂)) h0,
        mul_nonneg (abs_nonneg c₂) (sub_nonneg.2 h1)]
    refine (abs_sub _ _).trans (add_le_add hf ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)))
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (brkBasis_le hβ hγ j ω) (abs_nonneg _)
  rem_symbol := by
    obtain ⟨C, hC⟩ := hsym
    refine ⟨C, fun k hk ω hω => ?_⟩
    have hz : (fun ω => f ω - ∑ j, c j * brkBasis β γ j ω) =ᶠ[𝓝 ω]
        (fun ω => f ω - ∑ j, c j * ‖ω‖ ^ (-(2 * β + γ j))) := by
      filter_upwards [brkBasis_eventually β γ hω] with ω' h'
      simp only [h']
    rw [(hz.iteratedFDeriv ℝ k).eq_of_nhds]
    exact hC k hk ω hω
  mu0_pos := hc0

/-! ### A concrete continuous design with an arbitrary basis -/

/-- The design `mCont` (cube side `2`, `K₀ = 1`, `R_N = N + 1`, taper `mChi`) with basis `b`. -/
noncomputable def bDesign (d J : ℕ) (b : Fin (J + 1) → Freq d → ℝ) : ContDesign d J where
  L := 2
  K₀ := 1
  R N := (N : ℝ) + 1
  χ := mChi d
  b := b

/-- **`ContModelPaper` for the concrete design** from Assumptions `ass:A`–`ass:C` (`C²` form). -/
theorem bDesign_contModelPaper {J : ℕ} {b e : Fin (J + 1) → Freq d → ℝ} {f : Freq d → ℝ}
    {μ : Fin (J + 1) → ℝ} {β γR : ℝ} {γ : Fin (J + 1) → ℝ} (hd : 0 < d) (hC : AssC2 b e β γ γR)
    (hAB : AssAB f b μ β γR) (heven : ∀ ω, f (-ω) = f ω) (hf : DifferentiableOn ℝ f {ω : Freq d | 1 < ‖ω‖})
    (hβd : (d : ℝ) < 2 * β) (hγ0 : γ 0 = 0) (hγm : StrictMono γ) (hγle : ∀ j, γ j ≤ d / 2)
    (hγR : (d : ℝ) / 2 < γR) :
    ContModelPaper (bDesign d J b) f μ e β γ γR where
  L_pos := by norm_num [bDesign]
  K0_pos := by norm_num [bDesign]
  R_pos := fun N => by simp only [bDesign]; positivity
  R_tendsto := tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  chi_smooth := (mBump d).contDiff
  chi_compact := (mBump d).hasCompactSupport
  chi_ne := ⟨0, mCont_A_zero (d := d) J 1 1⟩
  basis := hC.toAssC
  density := hAB
  f_even := heven
  basis_C2 := hC
  f_diff := hf
  d_pos := hd
  two_beta := hβd
  gamma_zero := hγ0
  gamma_mono := hγm
  gamma_le := hγle
  gammaR := hγR

end Microergodic
