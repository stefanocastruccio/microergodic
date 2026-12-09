import Mathlib
import Microergodic.Grid.FrequencyShell
import Microergodic.Theorem3.LatticeStep2
import GaussianLean.Lattice.Counting

/-!
# Lemma `lem:G` for the continuously observed field: the Gram limit by Riemann sums
(paper: Lemma `lem:G` and its proof; Theorem `thm:clt`, the formulas for `G` and `D_N`)

For continuous data the regressors do not depend on `N` and have the expansion
`a_j(k) = |k|^{-γ_j} ẽ_j(k/|k|) + o(|k|^{-γ_j})`, `ẽ_j = e_j/e_0` (`ContGramSetup.expansion`). With
`𝒦_N = {k ∈ Λ⁺ : K₀ ≤ |k| ≤ R_N}`, `R_N → ∞` (the paper's `R_N = N`):

* `ContGramSetup.normGram_tendsto`: `H̃_N → G`, where (`contG`) for `γ_i, γ_j < d/2`
  `G_{ij} = ∫_{|u|≤1} |u|^{-γ_i-γ_j} ẽ_i ẽ_j / (∫_{|u|≤1} |u|^{-2γ_i} ẽ_i²  ∫_{|u|≤1} |u|^{-2γ_j} ẽ_j²)^{1/2}`
  (in polar coordinates this is the paper's `Υ_{ij}√((d-2γ_i)(d-2γ_j))/(d-γ_i-γ_j)`), and `G_{iJ} = 1{i = J}` when
  `γ_J = d/2`;
* `ContGramSetup.contG_posDef`: `G` is positive definite (correlation matrix of linearly independent functions);
* `ContGramSetup.diag_envRate`: `D_{N,jj} ≥ c R_N^{d-2γ_j}` (`γ_j < d/2`), `≥ c log R_N` (`γ_j = d/2`);
* `ContGramSetup.C1`: (C1) `|a_j(k)| ≤ C|k|^{-γ_j}` follows from the expansion.

The proofs are those of the grid case (`Grid.FrequencyShell`) with `h_N = 1/R_N` and no aliasing: Riemann sums with the integrable
singularity `|u|^{-γ_i-γ_j}` (`tendsto_main_sum`), error sums (`tendsto_err_sum`), the half lattice, and the dyadic
count over a cone for the boundary coordinate (`lattice_cone_log_lower`).

`freqSet_eq_filter`, `sum_freqSet_half` are general and live in `GaussianLean/Lattice/HalfLattice.lean`.
-/

open MeasureTheory Filter Matrix GaussianLean Metric
open scoped Real Topology

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d J : ℕ}

/-- `ẽ_j(u) = e_j(u/|u|)/e_0(u/|u|)`. -/
noncomputable def dirC (e : Fin (J + 1) → Freq d → ℝ) (j : Fin (J + 1)) (u : Freq d) : ℝ :=
  e j (‖u‖⁻¹ • u) / e 0 (‖u‖⁻¹ • u)

/-- The integrals `∫_{|u| ≤ 1} |u|^{-γ_i-γ_j} ẽ_i ẽ_j`. -/
noncomputable def cInt (e : Fin (J + 1) → Freq d → ℝ) (γ : Fin (J + 1) → ℝ) (i j : Fin (J + 1)) : ℝ :=
  ∫ u in closedBall (0 : Freq d) 1, ‖u‖ ^ (-(γ i + γ j)) * dirC e i u * dirC e j u

/-- **The limit matrix `G` of Theorem `thm:clt`.** -/
noncomputable def contG (e : Fin (J + 1) → Freq d → ℝ) (γ : Fin (J + 1) → ℝ) :
    Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ := fun i j =>
  if γ i = d / 2 ∨ γ j = d / 2 then (if i = j then 1 else 0) else
    cInt e γ i j / Real.sqrt (cInt e γ i i * cInt e γ j j)

/-- `ẽ_j` is scale invariant. -/
lemma dirC_smul (e : Fin (J + 1) → Freq d → ℝ) (j : Fin (J + 1)) {t : ℝ} (ht : 0 < t) (u : Freq d) :
    dirC e j (t • u) = dirC e j u := by
  simp only [dirC, normalize_smul_pos ht]

lemma dirC_neg {e : Fin (J + 1) → Freq d → ℝ} (he : ∀ j y, e j (-y) = e j y) (j : Fin (J + 1)) (u : Freq d) :
    dirC e j (-u) = dirC e j u := by
  simp only [dirC, norm_neg, smul_neg, he]

lemma normGram_symm' {ι : Type*} {p : ℕ} (K : Finset ι) (a : ι → Fin p → ℝ) (i j : Fin p) :
    normGram K a i j = normGram K a j i := by
  have : gramOn K a i j = gramOn K a j i := by
    rw [gramOn_apply', gramOn_apply']; exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [normGram_apply', normGram_apply', this, mul_comm (√(gramDiag K a i))]

/-- The setting of Lemma `lem:G` for continuous data. -/
structure ContGramSetup (L K₀ : ℝ) (R : ℕ → ℝ) (e : Fin (J + 1) → Freq d → ℝ) (γ : Fin (J + 1) → ℝ)
    (a : (Fin d → ℤ) → Fin (J + 1) → ℝ) : Prop where
  d_pos : 0 < d
  L_pos : 0 < L
  K0_pos : 0 < K₀
  R_pos : ∀ N, 0 < R N
  R_tendsto : Tendsto R atTop atTop
  gamma_nonneg : ∀ j, 0 ≤ γ j
  gamma_mono : StrictMono γ
  gamma_le : ∀ j, γ j ≤ d / 2
  e_cont : ∀ j, ContinuousOn (e j) (sphere 0 1)
  e_even : ∀ j y, e j (-y) = e j y
  e0_pos : ∀ y ∈ sphere (0 : Freq d) 1, 0 < e 0 y
  e_ne : ∀ j, ∃ y ∈ sphere (0 : Freq d) 1, e j y ≠ 0
  a_even : ∀ k j, a (-k) j = a k j
  /-- the regressor expansion `a_j(k) = |k|^{-γ_j} ẽ_j(k/|k|) + o(|k|^{-γ_j})` (from Lemma `lem:smooth`) -/
  expansion : ∃ η : (Fin d → ℤ) → ℝ, Tendsto η cofinite (𝓝 0) ∧ ∀ k, K₀ ≤ ‖freqPt L k‖ → ∀ j,
    |a k j - ‖freqPt L k‖ ^ (-γ j) * dirC e j (freqPt L k)| ≤ |η k| * ‖freqPt L k‖ ^ (-γ j)

namespace ContGramSetup

variable {L K₀ : ℝ} {R : ℕ → ℝ} {e : Fin (J + 1) → Freq d → ℝ} {γ : Fin (J + 1) → ℝ}
  {a : (Fin d → ℤ) → Fin (J + 1) → ℝ} (H : ContGramSetup L K₀ R e γ a)
include H

/-! ### The direction functions -/

lemma continuousOn_dirC (j : Fin (J + 1)) : ContinuousOn (dirC e j) {u : Freq d | u ≠ 0} := by
  have hn : ContinuousOn (fun u : Freq d => ‖u‖⁻¹ • u) {u : Freq d | u ≠ 0} :=
    (continuous_norm.continuousOn.inv₀ fun u hu => norm_ne_zero_iff.2 hu).smul continuousOn_id
  have hs : Set.MapsTo (fun u : Freq d => ‖u‖⁻¹ • u) {u : Freq d | u ≠ 0} (sphere 0 1) :=
    fun u hu => normalize_mem_sphere hu
  exact ((H.e_cont j).comp hn hs).div ((H.e_cont 0).comp hn hs) fun u hu => (H.e0_pos _ (hs hu)).ne'

lemma exists_dirC_bound : ∃ C ≥ 0, ∀ j, ∀ u : Freq d, u ≠ 0 → |dirC e j u| ≤ C := by
  obtain ⟨y0, hy0, -⟩ := H.e_ne 0
  obtain ⟨y, hy, hmin⟩ := (isCompact_sphere (0 : Freq d) 1).exists_isMinOn ⟨y0, hy0⟩ (H.e_cont 0)
  have hm := H.e0_pos y hy
  choose E hE using fun i => (isCompact_sphere (0 : Freq d) 1).exists_bound_of_continuousOn (H.e_cont i)
  refine ⟨(∑ i, |E i|) / e 0 y, by positivity, fun j u hu => ?_⟩
  have hs := normalize_mem_sphere hu
  have h1 : e 0 y ≤ e 0 (‖u‖⁻¹ • u) := hmin hs
  have h2 : |e j (‖u‖⁻¹ • u)| ≤ ∑ i, |E i| := by
    have := hE j _ hs
    rw [Real.norm_eq_abs] at this
    exact this.trans ((le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (E i))
      (Finset.mem_univ j)))
  rw [dirC, abs_div, abs_of_pos (hm.trans_le h1)]
  exact div_le_div₀ (by positivity) h2 hm h1

lemma norm_pos_of_full {R' : ℝ} {k : Fin d → ℤ} (hk : k ∈ fullSet d L K₀ R') : 0 < ‖freqPt L k‖ :=
  lt_of_lt_of_le H.K0_pos ((mem_fullSet H.L_pos).1 hk).1

lemma freqPt_ne_zero_of_le {k : Fin d → ℤ} (hk : K₀ ≤ ‖freqPt L k‖) : freqPt L k ≠ 0 :=
  norm_pos_iff.1 (lt_of_lt_of_le H.K0_pos hk)

/-- The main term `|k|^{-γ_j} ẽ_j(k)`. -/
noncomputable def mainC (L : ℝ) (e : Fin (J + 1) → Freq d → ℝ) (γ : Fin (J + 1) → ℝ) (k : Fin d → ℤ)
    (j : Fin (J + 1)) : ℝ :=
  ‖freqPt L k‖ ^ (-γ j) * dirC e j (freqPt L k)

omit H in
lemma mainC_neg (he : ∀ j y, e j (-y) = e j y) (k : Fin d → ℤ) (j : Fin (J + 1)) :
    mainC L e γ (-k) j = mainC L e γ k j := by
  simp only [mainC, freqPt_neg, norm_neg, dirC_neg he]

lemma mainC_bound : ∃ C ≥ 0, ∀ k, K₀ ≤ ‖freqPt L k‖ → ∀ j, |mainC L e γ k j| ≤ C * ‖freqPt L k‖ ^ (-γ j) := by
  obtain ⟨C, hC0, hC⟩ := H.exists_dirC_bound
  refine ⟨C, hC0, fun k hk j => ?_⟩
  simp only [mainC, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (hC j _ (H.freqPt_ne_zero_of_le hk)) (Real.rpow_nonneg (norm_nonneg _) _)

/-- **(C1)** from the expansion: `|a_j(k)| ≤ C|k|^{-γ_j}` for `|k| ≥ K₀`. -/
theorem C1 : ∃ C ≥ 0, ∀ k, K₀ ≤ ‖freqPt L k‖ → ∀ j, |a k j| ≤ C * ‖freqPt L k‖ ^ (-γ j) := by
  obtain ⟨η, hη, hX⟩ := H.expansion
  obtain ⟨Mη, hMη0, hMη⟩ := exists_abs_le_of_tendsto_cofinite hη
  obtain ⟨Cm, hCm0, hCm⟩ := H.mainC_bound
  refine ⟨Mη + Cm, by positivity, fun k hk j => ?_⟩
  have h1 := hX k hk j
  have h2 := hCm k hk j
  have h3 := hMη k
  have hp : 0 ≤ ‖freqPt L k‖ ^ (-γ j) := Real.rpow_nonneg (norm_nonneg _) _
  have : |a k j| ≤ |η k| * ‖freqPt L k‖ ^ (-γ j) + |mainC L e γ k j| := by
    have := abs_sub_abs_le_abs_sub (a k j) (mainC L e γ k j)
    simp only [mainC] at *; linarith
  nlinarith

/-! ### Riemann sums with `h_N = 1/R_N` -/

lemma h_pos (N : ℕ) : 0 < (R N)⁻¹ := inv_pos.2 (H.R_pos N)

lemma h_tendsto : Tendsto (fun N => (R N)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp H.R_tendsto

omit H in
lemma radius_eq (R' : ℝ) (hR : 0 < R') : π⁻¹ * π / R'⁻¹ = R' := by
  field_simp

lemma cInt_eq (i j : Fin (J + 1)) : ∫ u in closedBall (0 : Freq d) (π⁻¹ * π), ‖u‖ ^ (-(γ i + γ j)) *
    (dirC e i u * dirC e j u) = cInt e γ i j := by
  rw [inv_mul_cancel₀ Real.pi_ne_zero, cInt]; congr 1; funext u; ring

/-- **Main sums**: `R^{-(d-γ_i-γ_j)} ∑_{𝒦_N} main_i main_j → ½(L/2π)^d cInt_{ij}`. -/
theorem main_tendsto (i j : Fin (J + 1)) (hij : γ i + γ j < d) :
    Tendsto (fun N => (R N)⁻¹ ^ ((d : ℝ) - (γ i + γ j)) *
      ∑ k ∈ freqSet d L K₀ (R N), mainC L e γ k i * mainC L e γ k j) atTop
      (𝓝 ((L / (2 * π)) ^ d * cInt e γ i j / 2)) := by
  obtain ⟨C, hC0, hC⟩ := H.exists_dirC_bound
  have hs0 : 0 ≤ γ i + γ j := add_nonneg (H.gamma_nonneg i) (H.gamma_nonneg j)
  have hcc : π⁻¹ < 2 * π⁻¹ := by have := Real.pi_pos; nlinarith [inv_pos.2 this]
  have hT := tendsto_main_sum (d := d) H.L_pos H.K0_pos (inv_pos.2 Real.pi_pos) hcc H.d_pos hs0 hij
    (φ := fun u => dirC e i u * dirC e j u) (A := C * C) (by positivity)
    (((H.continuousOn_dirC i).mul (H.continuousOn_dirC j)).mono fun u hu => hu.2)
    (fun u hu => by rw [abs_mul]; exact mul_le_mul (hC i u hu.2) (hC j u hu.2) (abs_nonneg _) hC0)
    H.h_pos H.h_tendsto
  have hT2 := hT.div_const 2
  rw [H.cInt_eq, mul_div_assoc] at hT2
  rw [mul_div_assoc]
  refine hT2.congr fun N => ?_
  rw [sum_freqSet_half H.L_pos H.K0_pos (fun k => by rw [mainC_neg H.e_even, mainC_neg H.e_even]),
    mul_div_assoc, radius_eq _ (H.R_pos N)]
  congr 2
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk0 := H.norm_pos_of_full hk
  simp only [mainC]
  rw [dirC_smul e i (H.h_pos N), dirC_smul e j (H.h_pos N), neg_add, Real.rpow_add hk0]; ring

/-- **Error sums**: `R^{-(d-γ_i-γ_j)}(H_{N,ij} - ∑ main_i main_j) → 0`. -/
theorem err_tendsto (i j : Fin (J + 1)) (hij : γ i + γ j < d) :
    Tendsto (fun N => (R N)⁻¹ ^ ((d : ℝ) - (γ i + γ j)) * (gramOn (freqSet d L K₀ (R N)) a i j -
      ∑ k ∈ freqSet d L K₀ (R N), mainC L e γ k i * mainC L e γ k j)) atTop (𝓝 0) := by
  obtain ⟨η, hη, hX⟩ := H.expansion
  obtain ⟨C₁, hC₁0, hC₁⟩ := H.C1
  obtain ⟨Cg, hCg0, hCg⟩ := H.mainC_bound
  have hs0 : 0 ≤ γ i + γ j := add_nonneg (H.gamma_nonneg i) (H.gamma_nonneg j)
  have hE := (tendsto_err_sum H.L_pos H.K0_pos (inv_pos.2 Real.pi_pos) hs0 hij hη H.h_pos
    H.h_tendsto).const_mul (C₁ + Cg)
  rw [mul_zero] at hE
  refine squeeze_zero_norm' (Eventually.of_forall fun N => ?_) hE
  have hhp : 0 < (R N)⁻¹ ^ ((d : ℝ) - (γ i + γ j)) := Real.rpow_pos_of_pos (H.h_pos N) _
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hhp, gramOn_apply', ← Finset.sum_sub_distrib,
    radius_eq _ (H.R_pos N)]
  have hsub := freqSet_subset_fullSet (d := d) H.L_pos (K₀ := K₀) (R := R N)
  calc (R N)⁻¹ ^ ((d : ℝ) - (γ i + γ j)) * |∑ k ∈ freqSet d L K₀ (R N), (a k i * a k j -
        mainC L e γ k i * mainC L e γ k j)|
      ≤ (R N)⁻¹ ^ ((d : ℝ) - (γ i + γ j)) * ∑ k ∈ freqSet d L K₀ (R N),
          (C₁ + Cg) * (|η k| * ‖freqPt L k‖ ^ (-(γ i + γ j))) := by
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun k hk => ?_)) hhp.le
        have hkf := hsub hk
        have hk0 := H.norm_pos_of_full hkf
        have hkK : K₀ ≤ ‖freqPt L k‖ := ((mem_fullSet H.L_pos).1 hkf).1
        have e1 := hX k hkK i
        have e2 := hX k hkK j
        have b1 := hC₁ k hkK j
        have b2 := hCg k hkK i
        set x := ‖freqPt L k‖
        have hxi : 0 ≤ x ^ (-γ i) := Real.rpow_nonneg hk0.le _
        have hxj : 0 ≤ x ^ (-γ j) := Real.rpow_nonneg hk0.le _
        have hsplit : x ^ (-(γ i + γ j)) = x ^ (-γ i) * x ^ (-γ j) := by
          rw [neg_add, Real.rpow_add hk0]
        rw [hsplit]
        have hdec : a k i * a k j - mainC L e γ k i * mainC L e γ k j =
            (a k i - mainC L e γ k i) * a k j + mainC L e γ k i * (a k j - mainC L e γ k j) := by ring
        rw [hdec]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have t1 : |a k i - mainC L e γ k i| * |a k j| ≤ (|η k| * x ^ (-γ i)) * (C₁ * x ^ (-γ j)) :=
          mul_le_mul e1 b1 (abs_nonneg _) (by positivity)
        have t2 : |mainC L e γ k i| * |a k j - mainC L e γ k j| ≤ (Cg * x ^ (-γ i)) * (|η k| * x ^ (-γ j)) :=
          mul_le_mul b2 e2 (abs_nonneg _) (by positivity)
        nlinarith
    _ ≤ (R N)⁻¹ ^ ((d : ℝ) - (γ i + γ j)) * ∑ k ∈ fullSet d L K₀ (R N),
          (C₁ + Cg) * (|η k| * ‖freqPt L k‖ ^ (-(γ i + γ j))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub
          fun k _ _ => by positivity) hhp.le
    _ = (C₁ + Cg) * ((R N)⁻¹ ^ ((d : ℝ) - (γ i + γ j)) * ∑ k ∈ fullSet d L K₀ (R N),
          |η k| * ‖freqPt L k‖ ^ (-(γ i + γ j))) := by rw [← Finset.mul_sum]; ring

theorem gram_scaled_tendsto (i j : Fin (J + 1)) (hij : γ i + γ j < d) :
    Tendsto (fun N => (R N)⁻¹ ^ ((d : ℝ) - (γ i + γ j)) * gramOn (freqSet d L K₀ (R N)) a i j) atTop
      (𝓝 ((L / (2 * π)) ^ d * cInt e γ i j / 2)) := by
  have h := (H.err_tendsto i j hij).add (H.main_tendsto i j hij)
  rw [zero_add] at h
  refine h.congr fun N => ?_
  ring

/-! ### Positive definiteness of `G` -/

/-- `Φ_j(u) = |u|^{-γ_j} ẽ_j(u)`. -/
noncomputable def PhiC (e : Fin (J + 1) → Freq d → ℝ) (γ : Fin (J + 1) → ℝ) (j : Fin (J + 1)) (u : Freq d) : ℝ :=
  ‖u‖ ^ (-γ j) * dirC e j u

lemma continuousOn_PhiC (l : Fin (J + 1)) : ContinuousOn (PhiC e γ l) {u : Freq d | u ≠ 0} :=
  ((continuous_norm.continuousOn (s := {u : Freq d | u ≠ 0})).rpow_const
    fun u hu => Or.inl (norm_ne_zero_iff.2 hu)).mul (H.continuousOn_dirC l)

lemma integrableOn_Phi_mul (i j : Fin (J + 1)) (hij : γ i + γ j < d) :
    IntegrableOn (fun u => PhiC e γ i u * PhiC e γ j u) (closedBall (0 : Freq d) 1) := by
  obtain ⟨C, hC0, hC⟩ := H.exists_dirC_bound
  have hs := integrableOn_rpow_neg_norm (d := d) H.d_pos hij 1
  refine (hs.const_mul (C * C)).mono' ?_ ?_
  · have hc : ∀ l, ContinuousOn (PhiC e γ l) (closedBall (0 : Freq d) 1 \ {0}) := fun l =>
      (H.continuousOn_PhiC l).mono fun u hu => hu.2
    have h := ((hc i).mul (hc j)).aestronglyMeasurable (μ := volume)
      (measurableSet_closedBall.diff (measurableSet_singleton 0))
    have h0 : volume ({0} : Set (Freq d)) = 0 := by
      have := ae_ne_zero_freq' H.d_pos
      rw [ae_iff] at this; simpa using this
    rwa [Measure.restrict_congr_set (sdiff_null_ae_eq_self h0)] at h
  · filter_upwards [ae_restrict_of_ae (ae_ne_zero_freq' H.d_pos)] with u hu
    have hu0 : 0 < ‖u‖ := norm_pos_iff.2 hu
    simp only [PhiC, Real.norm_eq_abs]
    rw [show ‖u‖ ^ (-γ i) * dirC e i u * (‖u‖ ^ (-γ j) * dirC e j u) =
      ‖u‖ ^ (-(γ i + γ j)) * (dirC e i u * dirC e j u) by rw [neg_add, Real.rpow_add hu0]; ring,
      abs_mul, abs_of_nonneg (Real.rpow_nonneg hu0.le _), abs_mul, mul_comm (C * C)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hC i u hu) (hC j u hu) (abs_nonneg _) hC0)
      (Real.rpow_nonneg hu0.le _)

/-- Linear independence of the `Φ_j` modulo null functions on `{|u| ≤ 1}`. -/
theorem Phi_indep (b : Fin (J + 1) → ℝ)
    (h : ∀ᵐ u ∂(volume.restrict (closedBall (0 : Freq d) 1)), ∑ i, b i * PhiC e γ i u = 0) :
    b = 0 := by
  set U : Set (Freq d) := ball 0 1 \ {0}
  have hUo : IsOpen U := isOpen_ball.sdiff isClosed_singleton
  have hcP : ∀ l, ContinuousOn (PhiC e γ l) U := fun l =>
    (H.continuousOn_PhiC l).mono fun u hu => hu.2
  have hF : ContinuousOn (fun u => ∑ i, b i * PhiC e γ i u) U :=
    continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (hcP i)
  have hae : (fun u => ∑ i, b i * PhiC e γ i u) =ᵐ[volume.restrict U] fun _ => 0 :=
    ae_restrict_of_ae_restrict_of_subset (fun u hu => ball_subset_closedBall hu.1) h
  have hEq := Measure.eqOn_open_of_ae_eq hae hUo hF continuousOn_const
  by_contra hb
  have hS : (Finset.univ.filter fun i => b i ≠ 0).Nonempty := by
    obtain ⟨i, hi⟩ : ∃ i, b i ≠ 0 := by
      by_contra h'; push Not at h'; exact hb (funext h')
    exact ⟨i, by simp [hi]⟩
  set j := (Finset.univ.filter fun i => b i ≠ 0).max' hS
  have hj : b j ≠ 0 := by
    have := Finset.max'_mem _ hS
    simpa using this
  have hle : ∀ i, b i ≠ 0 → i ≤ j := fun i hi => Finset.le_max' _ i (by simp [hi])
  obtain ⟨y, hy, hey⟩ := H.e_ne j
  have hy1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.1 hy
  have hdy : ∀ l, dirC e l y = e l y / e 0 y := fun l => by simp [dirC, hy1]
  set φ : ℝ → ℝ := fun s => ∑ i, b i * (s ^ (γ j - γ i) * dirC e i y)
  have hφ0 : φ =ᶠ[𝓝[>] 0] fun _ => 0 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s hs
    have hn : ‖s • y‖ = s := by rw [norm_smul, hy1, mul_one, Real.norm_of_nonneg hs.1.le]
    have hsU : s • y ∈ U := by
      refine ⟨by rw [mem_ball_zero_iff, hn]; exact hs.2, ?_⟩
      intro h0
      have : ‖s • y‖ = 0 := by rw [show s • y = 0 from h0]; simp
      rw [hn] at this; exact hs.1.ne' this
    have h0 : ∑ i, b i * PhiC e γ i (s • y) = 0 := hEq hsU
    calc φ s = s ^ γ j * ∑ i, b i * PhiC e γ i (s • y) := by
          simp only [φ, PhiC, hn, Finset.mul_sum, dirC_smul e _ hs.1]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [sub_eq_add_neg, Real.rpow_add hs.1]; ring
      _ = 0 := by rw [h0, mul_zero]
  have hlim : Tendsto φ (𝓝[>] 0) (𝓝 (∑ i, if i = j then b j * dirC e j y else 0)) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    by_cases hij : i = j
    · rw [ite_eq_left hij]
      subst hij
      refine tendsto_const_nhds.congr fun s => ?_
      rw [sub_self, Real.rpow_zero, one_mul]
    · rw [ite_eq_right hij]
      by_cases hbi : b i = 0
      · simp only [hbi, zero_mul]; exact tendsto_const_nhds
      · have hlt : i < j := lt_of_le_of_ne (hle i hbi) hij
        have hγ : 0 < γ j - γ i := sub_pos.2 (H.gamma_mono hlt)
        have := ((tendsto_rpow_zero hγ).mul_const (dirC e i y)).const_mul (b i)
        simpa using this
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hlim
  have hlim0 := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hφ0.symm)
  have he0 := H.e0_pos y hy
  rw [hdy] at hlim0
  rcases mul_eq_zero.1 hlim0 with h1 | h1
  · exact hj h1
  · exact hey ((div_eq_zero_iff.1 h1).resolve_right he0.ne')

/-- **`G` is positive definite.** -/
theorem contG_posDef : (contG e γ).PosDef := by
  have hd := H.d_pos
  have hbd : ∀ i, ¬ γ i = (d : ℝ) / 2 → γ i < d / 2 := fun i hi => lt_of_le_of_ne (H.gamma_le i) hi
  have key := corrMatrix_posDef (μ := volume.restrict (closedBall (0 : Freq d) 1)) (PhiC e γ)
    (fun i => γ i = (d : ℝ) / 2)
    (fun i j hi hj => H.integrableOn_Phi_mul i j (by linarith [hbd i hi, hbd j hj]))
    (fun b _ hb => H.Phi_indep b hb)
  have hprod : ∀ i j, cInt e γ i j = ∫ u in closedBall (0 : Freq d) 1, PhiC e γ i u * PhiC e γ j u := by
    intro i j
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (ae_ne_zero_freq' hd)] with u hu
    have hu0 : 0 < ‖u‖ := norm_pos_iff.2 hu
    simp only [PhiC]
    rw [neg_add, Real.rpow_add hu0]; ring
  have hsq : ∀ i, cInt e γ i i = ∫ u in closedBall (0 : Freq d) 1, PhiC e γ i u ^ 2 := by
    intro i; rw [hprod]; congr 1; funext u; ring
  convert key using 1
  ext i j
  simp only [contG, Matrix.of_apply, hprod, sq]

lemma cInt_diag_nonneg (i : Fin (J + 1)) : 0 ≤ cInt e γ i i := by
  refine setIntegral_nonneg measurableSet_closedBall fun u _ => ?_
  rw [mul_assoc]; exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (mul_self_nonneg _)

lemma contG_interior {i j : Fin (J + 1)} (hb : ¬ (γ i = d / 2 ∨ γ j = d / 2)) :
    contG e γ i j = cInt e γ i j / √(cInt e γ i i * cInt e γ j j) := by
  simp only [contG, hb, ite_false]

lemma cInt_diag_pos {i : Fin (J + 1)} (hi : γ i < d / 2) : 0 < cInt e γ i i := by
  have hpd := H.contG_posDef.diag_pos (i := i)
  rw [H.contG_interior (by rintro (h | h) <;> linarith)] at hpd
  rcases (H.cInt_diag_nonneg i).lt_or_eq with h | h
  · exact h
  · rw [← h] at hpd; simp at hpd

/-! ### The normalized Gram matrix -/

theorem normGram_entry_interior {i j : Fin (J + 1)} (hi : γ i < d / 2) (hj : γ j < d / 2) :
    Tendsto (fun N => normGram (freqSet d L K₀ (R N)) a i j) atTop (𝓝 (contG e γ i j)) := by
  have hH := H.gram_scaled_tendsto i j (by linarith)
  have hDi := H.gram_scaled_tendsto i i (by linarith)
  have hDj := H.gram_scaled_tendsto j j (by linarith)
  set Q := (L / (2 * π)) ^ d
  have hQ : 0 < Q := by have := H.L_pos; positivity
  have hPi := H.cInt_diag_pos hi
  have hPj := H.cInt_diag_pos hj
  have hne : √(Q * cInt e γ i i / 2 * (Q * cInt e γ j j / 2)) ≠ 0 :=
    (Real.sqrt_pos.2 (by positivity)).ne'
  have hlim := hH.div (hDi.mul hDj).sqrt hne
  have hval : Q * cInt e γ i j / 2 / √(Q * cInt e γ i i / 2 * (Q * cInt e γ j j / 2)) = contG e γ i j := by
    rw [H.contG_interior (by rintro (h | h) <;> linarith)]
    have e1 : Q * cInt e γ i i / 2 * (Q * cInt e γ j j / 2) =
        (Q / 2) ^ 2 * (cInt e γ i i * cInt e γ j j) := by ring
    rw [e1, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
      show Q * cInt e γ i j / 2 = Q / 2 * cInt e γ i j by ring,
      mul_div_mul_left _ _ (by positivity)]
  rw [hval] at hlim
  refine hlim.congr fun N => ?_
  have hh := H.h_pos N
  set w := (R N)⁻¹ ^ ((d : ℝ) - (γ i + γ j))
  set A := (R N)⁻¹ ^ ((d : ℝ) - (γ i + γ i))
  set B := (R N)⁻¹ ^ ((d : ℝ) - (γ j + γ j))
  have hw : 0 < w := Real.rpow_pos_of_pos hh _
  have hAB : A * B = w ^ 2 := by
    simp only [A, B, w]
    rw [← Real.rpow_add hh, ← Real.rpow_natCast, ← Real.rpow_mul hh.le]; congr 1; push_cast; ring
  set K := freqSet d L K₀ (R N)
  have hDi0 : 0 ≤ gramDiag K a i := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hDj0 : 0 ≤ gramDiag K a j := Finset.sum_nonneg fun k _ => sq_nonneg _
  show w * gramOn K a i j / √(A * gramOn K a i i * (B * gramOn K a j j)) = _
  rw [gramOn_apply_diag, gramOn_apply_diag, normGram_apply']
  have e2 : A * gramDiag K a i * (B * gramDiag K a j) = w ^ 2 * (gramDiag K a i * gramDiag K a j) := by
    rw [← hAB]; ring
  rw [e2, Real.sqrt_mul (by positivity), Real.sqrt_sq hw.le, Real.sqrt_mul hDi0, mul_div_mul_left _ _ hw.ne']

/-- Lower rate for `γ_j < d/2`: `D_{N,jj} ≥ c R_N^{d-2γ_j}`. -/
theorem diag_interior {j : Fin (J + 1)} (hj : γ j < d / 2) :
    ∃ c > 0, ∀ᶠ N in atTop, c * (R N) ^ ((d : ℝ) - 2 * γ j) ≤ gramDiag (freqSet d L K₀ (R N)) a j := by
  have hD := H.gram_scaled_tendsto j j (by linarith)
  set P := (L / (2 * π)) ^ d * cInt e γ j j / 2
  have hP : 0 < P := by
    have := H.L_pos; have := H.cInt_diag_pos hj; positivity
  refine ⟨P / 2, by positivity, ?_⟩
  filter_upwards [hD.eventually (lt_mem_nhds (show P / 2 < P by linarith))] with N hN
  have hR := H.R_pos N
  rw [gramOn_apply_diag] at hN
  have hx : (R N) ^ ((d : ℝ) - 2 * γ j) * (R N)⁻¹ ^ ((d : ℝ) - (γ j + γ j)) = 1 := by
    rw [Real.inv_rpow hR.le, show (d : ℝ) - (γ j + γ j) = (d : ℝ) - 2 * γ j by ring,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hR _).ne']
  have hp : 0 < (R N) ^ ((d : ℝ) - 2 * γ j) := Real.rpow_pos_of_pos hR _
  calc P / 2 * (R N) ^ ((d : ℝ) - 2 * γ j) ≤ (R N)⁻¹ ^ ((d : ℝ) - (γ j + γ j)) *
        gramDiag (freqSet d L K₀ (R N)) a j * (R N) ^ ((d : ℝ) - 2 * γ j) :=
        mul_le_mul_of_nonneg_right hN.le hp.le
    _ = gramDiag (freqSet d L K₀ (R N)) a j := by rw [mul_comm, ← mul_assoc, hx, one_mul]

lemma log_R_tendsto : Tendsto (fun N => Real.log (R N)) atTop atTop :=
  Real.tendsto_log_atTop.comp H.R_tendsto

/-- `|ẽ_j|` is bounded below on a cone around a direction where `e_j ≠ 0`. -/
lemma dirC_lower (j : Fin (J + 1)) {y₀ : Freq d} (hy₀ : y₀ ∈ sphere (0 : Freq d) 1) (hne : e j y₀ ≠ 0) :
    ∃ ρ₀ > 0, ∀ u : Freq d, u ≠ 0 → ‖‖u‖⁻¹ • u - y₀‖ ≤ ρ₀ → |e j y₀ / e 0 y₀| / 2 ≤ |dirC e j u| := by
  have hcont : ContinuousWithinAt (dirC e j) {u : Freq d | u ≠ 0} y₀ :=
    H.continuousOn_dirC j y₀ (ne_zero_of_mem_unit_sphere ⟨y₀, hy₀⟩)
  have hy1 : ‖y₀‖ = 1 := mem_sphere_zero_iff_norm.1 hy₀
  have hdy : dirC e j y₀ = e j y₀ / e 0 y₀ := by simp [dirC, hy1]
  set q := |e j y₀ / e 0 y₀|
  have hq : 0 < q := abs_pos.2 (div_ne_zero hne (H.e0_pos y₀ hy₀).ne')
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.1 hcont (q / 2) (by positivity)
  refine ⟨δ / 2, by positivity, fun u hu hd => ?_⟩
  have hun : ‖u‖⁻¹ • u ≠ 0 := ne_zero_of_mem_unit_sphere ⟨_, normalize_mem_sphere hu⟩
  have h1 := hball (x := ‖u‖⁻¹ • u) hun (by rw [dist_eq_norm]; linarith)
  rw [dirC_smul e j (inv_pos.2 (norm_pos_iff.2 hu)), hdy, Real.dist_eq] at h1
  have := abs_sub_abs_le_abs_sub (e j y₀ / e 0 y₀) (dirC e j u)
  rw [abs_sub_comm] at this
  linarith

/-- Lower rate at the boundary `γ_j = d/2`: `D_{N,jj} ≥ c log R_N`. -/
theorem diag_boundary {j : Fin (J + 1)} (hj : γ j = d / 2) :
    ∃ c > 0, ∀ᶠ N in atTop, c * Real.log (R N) ≤ gramDiag (freqSet d L K₀ (R N)) a j := by
  classical
  obtain ⟨y₀, hy₀, hne⟩ := H.e_ne j
  have hy₀n : ‖y₀‖ = 1 := mem_sphere_zero_iff_norm.1 hy₀
  set q := |e j y₀ / e 0 y₀|
  have hq : 0 < q := abs_pos.2 (div_ne_zero hne (H.e0_pos y₀ hy₀).ne')
  obtain ⟨ρ₀, hρ₀, hlow⟩ := H.dirC_lower j hy₀ hne
  obtain ⟨η, hη, hX⟩ := H.expansion
  have hbad : {m | ¬ |η m| < q / 4}.Finite :=
    Filter.eventually_cofinite.1 (hη.abs.eventually (gt_mem_nhds (by simpa using (by positivity : 0 < q / 4))))
  set R₁ := K₀ + ∑ m ∈ hbad.toFinset, ‖freqPt L m‖ + 1
  have hK0 := H.K0_pos
  have hR₁K : K₀ ≤ R₁ := by
    have : 0 ≤ ∑ m ∈ hbad.toFinset, ‖freqPt L m‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  have hR₁ : 0 < R₁ := by linarith
  have hgood : ∀ m, R₁ ≤ ‖freqPt L m‖ → |η m| < q / 4 := by
    intro m hm
    by_contra hb
    have hmem : m ∈ hbad.toFinset := by rw [Set.Finite.mem_toFinset]; exact hb
    have : ‖freqPt L m‖ ≤ ∑ m ∈ hbad.toFinset, ‖freqPt L m‖ :=
      Finset.single_le_sum (f := fun m => ‖freqPt L m‖) (fun _ _ => norm_nonneg _) hmem
    linarith
  have ha : 0 < 2 * π / L := by have := H.L_pos; positivity
  obtain ⟨cc, hcc, X₀, hcone⟩ := lattice_cone_log_lower ha H.d_pos hy₀n hρ₀ hR₁
  set c₀ := (q / 4) ^ 2 * cc / 2
  have hc₀ : 0 < c₀ := by positivity
  refine ⟨c₀, hc₀, ?_⟩
  filter_upwards [H.R_tendsto.eventually_ge_atTop X₀, H.log_R_tendsto.eventually_ge_atTop 0] with N hN1 hN2
  set T := fullSet d L K₀ (R N)
  set Xr := R N
  set cone : (Fin d → ℤ) → Prop := fun m => R₁ ≤ ‖latticePt d (2 * π / L) m‖ ∧
    ‖latticePt d (2 * π / L) m‖ ≤ Xr ∧
    ‖‖latticePt d (2 * π / L) m‖⁻¹ • latticePt d (2 * π / L) m - y₀‖ ≤ ρ₀
  have hT : ∀ m, R₁ ≤ ‖latticePt d (2 * π / L) m‖ → ‖latticePt d (2 * π / L) m‖ ≤ Xr →
      ‖‖latticePt d (2 * π / L) m‖⁻¹ • latticePt d (2 * π / L) m - y₀‖ ≤ ρ₀ → m ∈ T := by
    intro m h1 h2 _
    rw [mem_fullSet H.L_pos]
    exact ⟨hR₁K.trans h1, h2⟩
  have hlog := hcone Xr hN1 T hT
  have hpt : ∀ k ∈ T.filter cone, (q / 4) ^ 2 * ‖freqPt L k‖ ^ (-(d : ℝ)) ≤ a k j ^ 2 := by
    intro k hk
    obtain ⟨hkT, hc1, hc2, hc3⟩ := Finset.mem_filter.1 hk
    change R₁ ≤ ‖freqPt L k‖ at hc1
    change ‖‖freqPt L k‖⁻¹ • freqPt L k - y₀‖ ≤ ρ₀ at hc3
    have hk0 : 0 < ‖freqPt L k‖ := lt_of_lt_of_le hR₁ hc1
    set x := ‖freqPt L k‖
    have hxp : 0 < x ^ (-γ j) := Real.rpow_pos_of_pos hk0 _
    have herr := hX k (hR₁K.trans hc1) j
    have hηk := hgood k hc1
    have hmain : q / 2 * x ^ (-γ j) ≤ |mainC L e γ k j| := by
      have := hlow _ (norm_pos_iff.1 hk0) hc3
      have hm : |mainC L e γ k j| = |dirC e j (freqPt L k)| * x ^ (-γ j) := by
        simp only [mainC, abs_mul, x]; rw [abs_of_pos hxp, mul_comm]
      rw [hm]; exact mul_le_mul_of_nonneg_right this hxp.le
    have hlo : q / 4 * x ^ (-γ j) ≤ |a k j| := by
      have h1 := abs_sub_abs_le_abs_sub (mainC L e γ k j) (a k j)
      rw [abs_sub_comm] at h1
      have h2 : |η k| * x ^ (-γ j) ≤ q / 4 * x ^ (-γ j) := mul_le_mul_of_nonneg_right hηk.le hxp.le
      simp only [mainC] at h1 hmain
      linarith
    have hsq : (x ^ (-γ j)) ^ 2 = x ^ (-(d : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hk0.le, hj]; congr 1; push_cast; ring
    calc (q / 4) ^ 2 * x ^ (-(d : ℝ)) = (q / 4 * x ^ (-γ j)) ^ 2 := by rw [mul_pow, hsq]
      _ ≤ |a k j| ^ 2 := pow_le_pow_left₀ (by positivity) hlo 2
      _ = a k j ^ 2 := sq_abs _
  have hsum : (q / 4) ^ 2 * (cc * Real.log Xr) ≤ ∑ k ∈ T, a k j ^ 2 := by
    calc (q / 4) ^ 2 * (cc * Real.log Xr) ≤ (q / 4) ^ 2 * ∑ k ∈ T.filter cone, ‖freqPt L k‖ ^ (-(d : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = ∑ k ∈ T.filter cone, (q / 4) ^ 2 * ‖freqPt L k‖ ^ (-(d : ℝ)) := Finset.mul_sum _ _ _
      _ ≤ ∑ k ∈ T.filter cone, a k j ^ 2 := Finset.sum_le_sum hpt
      _ ≤ ∑ k ∈ T, a k j ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
  have hhalf : gramDiag (freqSet d L K₀ (R N)) a j = (∑ k ∈ T, a k j ^ 2) / 2 :=
    sum_freqSet_half H.L_pos hK0 (F := fun k => a k j ^ 2) (fun k => by simp only [H.a_even])
  rw [hhalf]
  calc c₀ * Real.log (R N) = (q / 4) ^ 2 * (cc * Real.log Xr) / 2 := by simp only [c₀, Xr]; ring
    _ ≤ (∑ k ∈ T, a k j ^ 2) / 2 := by gcongr

/-- **Lower rates** in the form used by `powerEnvelope_inputs`. -/
theorem diag_envRate (j : Fin (J + 1)) :
    ∃ c > 0, ∀ᶠ N in atTop, c * envRate d (γ j) (R N) ≤ gramDiag (freqSet d L K₀ (R N)) a j := by
  by_cases hj : γ j < d / 2
  · have h2 : 2 * γ j < d := by linarith
    obtain ⟨c, hc, h⟩ := H.diag_interior hj
    exact ⟨c, hc, h.mono fun N hN => by simpa [envRate, h2] using hN⟩
  · have h2 : ¬ 2 * γ j < d := by intro h; exact hj (by linarith)
    obtain ⟨c, hc, h⟩ := H.diag_boundary (le_antisymm (H.gamma_le j) (not_lt.1 hj))
    exact ⟨c, hc, h.mono fun N hN => by simpa [envRate, h2] using hN⟩

theorem diag_tendsto (j : Fin (J + 1)) :
    Tendsto (fun N => gramDiag (freqSet d L K₀ (R N)) a j) atTop atTop := by
  obtain ⟨c, hc, hDc⟩ := H.diag_envRate j
  have hrate : Tendsto (fun N => envRate d (γ j) (R N)) atTop atTop := by
    unfold envRate; split_ifs with h
    · exact (tendsto_rpow_atTop (by linarith)).comp H.R_tendsto
    · exact H.log_R_tendsto
  exact tendsto_atTop_mono' _ hDc (hrate.const_mul_atTop hc)

/-- `H̃_{N,iJ} → 0` for `γ_i < d/2 = γ_J`. -/
theorem offdiag_boundary {i j : Fin (J + 1)} (hi : γ i < d / 2) (hj : γ j = d / 2) :
    Tendsto (fun N => normGram (freqSet d L K₀ (R N)) a i j) atTop (𝓝 0) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := H.C1
  have hs0 : 0 ≤ γ i + γ j := add_nonneg (H.gamma_nonneg i) (H.gamma_nonneg j)
  have hs : γ i + γ j < d := by rw [hj]; linarith
  obtain ⟨C₃, hC₃0, hC₃⟩ := lattice_rpow_sum_le (d := d) hs0 hs
  obtain ⟨ci, hci, hDi⟩ := H.diag_interior hi
  obtain ⟨cj, hcj, hDj⟩ := H.diag_boundary hj
  set a₀ := 2 * π / L
  have ha : 0 < a₀ := by have := H.L_pos; positivity
  set ε := (d : ℝ) / 2 - γ i
  have hε : 0 < ε := by simp only [ε]; linarith
  have hdε : (d : ℝ) - (γ i + γ j) = ε := by simp only [ε]; rw [hj]; ring
  set B := C₁ ^ 2 * ((a₀ ^ d)⁻¹ * C₃)
  set K := B / (√ci * √cj)
  have hB : 0 ≤ B := by positivity
  have hlim : Tendsto (fun N => K / √(Real.log (R N))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp H.log_R_tendsto)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hDi, hDj, H.log_R_tendsto.eventually_gt_atTop 0] with N hN1 hN2 hL
  have hR := H.R_pos N
  set Kf := freqSet d L K₀ (R N)
  set Di := gramDiag Kf a i
  set Dj := gramDiag Kf a j
  have hsub := freqSet_subset_fullSet (d := d) H.L_pos (K₀ := K₀) (R := R N)
  have hH : |gramOn Kf a i j| ≤ B * (R N) ^ ε := by
    rw [gramOn_apply']
    have h1 : ∑ k ∈ Kf, |a k i * a k j| ≤
        ∑ k ∈ fullSet d L K₀ (R N), C₁ ^ 2 * ‖freqPt L k‖ ^ (-(γ i + γ j)) := by
      refine (Finset.sum_le_sum fun k hk => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
      have hkf := hsub hk
      have hk0 := H.norm_pos_of_full hkf
      have hkK : K₀ ≤ ‖freqPt L k‖ := ((mem_fullSet H.L_pos).1 hkf).1
      rw [abs_mul, neg_add, Real.rpow_add hk0]
      calc |a k i| * |a k j| ≤ (C₁ * ‖freqPt L k‖ ^ (-γ i)) * (C₁ * ‖freqPt L k‖ ^ (-γ j)) :=
            mul_le_mul (hC₁ k hkK i) (hC₁ k hkK j) (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have h2 := hC₃ a₀ ha (R N) hR.le (fullSet d L K₀ (R N))
      fun m hm => ⟨freqPt_ne_zero_of_mem H.L_pos H.K0_pos hm, ((mem_fullSet H.L_pos).1 hm).2⟩
    rw [hdε] at h2
    have hpos : 0 < a₀ ^ d := by positivity
    have h3 : ∑ k ∈ fullSet d L K₀ (R N), ‖freqPt L k‖ ^ (-(γ i + γ j)) ≤ (a₀ ^ d)⁻¹ * C₃ * (R N) ^ ε := by
      rw [mul_assoc, le_inv_mul_iff₀ hpos]; exact h2
    refine (Finset.abs_sum_le_sum_abs _ _).trans (h1.trans ?_)
    rw [← Finset.mul_sum]
    calc C₁ ^ 2 * ∑ k ∈ fullSet d L K₀ (R N), ‖freqPt L k‖ ^ (-(γ i + γ j))
        ≤ C₁ ^ 2 * ((a₀ ^ d)⁻¹ * C₃ * (R N) ^ ε) := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
      _ = B * (R N) ^ ε := by simp only [B]; ring
  have hpow : 0 < (R N) ^ ε := Real.rpow_pos_of_pos hR _
  have hsqi : √ci * (R N) ^ ε ≤ √Di := by
    have e1 : ci * (R N) ^ ((d : ℝ) - 2 * γ i) = (√ci * (R N) ^ ε) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hci.le, ← Real.rpow_natCast, ← Real.rpow_mul hR.le]
      congr 2; simp only [ε]; push_cast; ring
    rw [e1] at hN1
    exact Real.le_sqrt_of_sq_le hN1
  have hsqj : √cj * √(Real.log (R N)) ≤ √Dj := by
    rw [← Real.sqrt_mul hcj.le]; exact Real.sqrt_le_sqrt hN2
  have hden : 0 < √ci * (R N) ^ ε * (√cj * √(Real.log (R N))) := by positivity
  rw [Real.norm_eq_abs, normGram_apply', abs_div, abs_of_nonneg (by positivity : 0 ≤ √Di * √Dj)]
  calc |gramOn Kf a i j| / (√Di * √Dj)
      ≤ B * (R N) ^ ε / (√ci * (R N) ^ ε * (√cj * √(Real.log (R N)))) :=
        div_le_div₀ (by positivity) hH hden (mul_le_mul hsqi hsqj (by positivity) (Real.sqrt_nonneg _))
    _ = K / √(Real.log (R N)) := by
        simp only [K]; field_simp

/-- **Lemma `lem:G`**: `H̃_N → G`. -/
theorem normGram_tendsto :
    Tendsto (fun N => normGram (freqSet d L K₀ (R N)) a) atTop (𝓝 (contG e γ)) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  by_cases hb : γ i = d / 2 ∨ γ j = d / 2
  · have hG : contG e γ i j = if i = j then 1 else 0 := by simp only [contG, hb, ite_true]
    rw [hG]
    split_ifs with hij
    · subst hij
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(H.diag_tendsto i).eventually_gt_atTop 0] with N hpos
      rw [normGram_apply', gramOn_apply_diag, Real.mul_self_sqrt hpos.le, div_self hpos.ne']
    · rcases hb with h | h
      · have hj' : γ j < d / 2 := lt_of_le_of_ne (H.gamma_le j)
          (fun h' => hij (H.gamma_mono.injective (h.trans h'.symm)))
        exact (H.offdiag_boundary hj' h).congr fun N => normGram_symm' _ _ _ _
      · have hi' : γ i < d / 2 := lt_of_le_of_ne (H.gamma_le i)
          (fun h' => hij (H.gamma_mono.injective (h'.trans h.symm)))
        exact H.offdiag_boundary hi' h
  · have hi : γ i < d / 2 := lt_of_le_of_ne (H.gamma_le i) fun h => hb (Or.inl h)
    have hj : γ j < d / 2 := lt_of_le_of_ne (H.gamma_le j) fun h => hb (Or.inr h)
    exact H.normGram_entry_interior hi hj

end ContGramSetup

end Microergodic
