import Mathlib
import Microergodic.Theorem3.GramLimit
import Microergodic.Common.LogIntegralsGe
import Microergodic.Grid.AliasedDirections
import GaussianLean.Lattice.ShellRiemannSums

/-!
# The Gram limit `G_e` with the extra regressor `λ_N` (step (e) of Proposition `prop:onestep`)
(paper: Theorem `thm:unknownbeta`, the definition of `G_e`; proof of
Proposition `prop:onestep`, step (e), "Gram matrix")

Generic Riemann-sum tools with scaling exponents:
* `riemann_ball`: `R^{-d} ∑_{K₀ ≤ |k| ≤ R} F(k/R) → (L/2π)^d ∫_{|u|≤1} F` for `|F(u)| ≤ A|u|^{-s}`, `s < d`;
* `cross_tendsto`: two regressor families `g_i = R^{-α_i}F_i(k/R) + O(|η(k)||k|^{-a_i}R^{a_i-α_i})`, `η → 0`
  (cofinitely), `a_1 + a_2 < d`, have `R^{-(d-α_1-α_2)} ∑_{𝒦_N} g_1g_2 → ½(L/2π)^d ∫_{|u|≤1} F_1F_2`
  (this covers both the power regressors `a_i` and the logarithmic regressor `λ_N`, with log weights);
* `ratio_tendsto`: the normalized entries.

The Riemann sums `riemann_ball`, `cross_tendsto`, `ratio_tendsto` are general and live in `GaussianLean/Lattice/ShellRiemannSums.lean`.
-/

open MeasureTheory Filter Matrix GaussianLean Metric
open scoped Real Topology

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d J : ℕ}

/-! ### The functions `Φ_i`, `ψ` and the matrix `G_e` -/

/-- `ψ(u) = -2log|u| + ℓ₀(u/|u|)`, the profile of `λ_N/μ_0` (`λ_N(k) = μ_0 ψ(k/R_N) + o(1)`). -/
noncomputable def psiE (ℓ₀ : Freq d → ℝ) (u : Freq d) : ℝ := -2 * Real.log ‖u‖ + ℓ₀ (‖u‖⁻¹ • u)

/-- The functions `Φ_0, …, Φ_J, ψ` of `L²(|u| ≤ 1)`. -/
noncomputable def PsiE (e : Fin (J + 1) → Freq d → ℝ) (γ : Fin (J + 1) → ℝ) (ℓ₀ : Freq d → ℝ) :
    Fin (J + 2) → Freq d → ℝ :=
  Fin.snoc (α := fun _ => Freq d → ℝ) (ContGramSetup.PhiC e γ) (psiE ℓ₀)

/-- The boundary coordinates (`γ_j = d/2`); the coordinate `β` is never a boundary coordinate. -/
def bdE (γ : Fin (J + 1) → ℝ) : Fin (J + 2) → Prop :=
  Fin.snoc (α := fun _ => Prop) (fun j => γ j = (d : ℝ) / 2) False

/-- **The matrix `G_e` of Theorem `thm:unknownbeta`**: the normalized Gram matrix in `L²(|u| ≤ 1)` of
`Φ_i(u) = |u|^{-γ_i}ẽ_i(u)` (`γ_i < d/2`) and `ψ(u) = -2log|u| + ℓ_0(u/|u|)`, with a unit block at a boundary
coordinate `γ_J = d/2`. (In polar coordinates, `L²(S^{d-1} × (0,1), dσ ρ^{d-1}dρ)`, the paper's description.) -/
noncomputable def extG (e : Fin (J + 1) → Freq d → ℝ) (γ : Fin (J + 1) → ℝ) (ℓ₀ : Freq d → ℝ) :
    Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ := by
  classical
  exact Matrix.of fun i j => if bdE (d := d) γ i ∨ bdE (d := d) γ j then (if i = j then 1 else 0) else
    (∫ u in closedBall (0 : Freq d) 1, PsiE e γ ℓ₀ i u * PsiE e γ ℓ₀ j u) /
      √((∫ u in closedBall (0 : Freq d) 1, PsiE e γ ℓ₀ i u ^ 2) *
        ∫ u in closedBall (0 : Freq d) 1, PsiE e γ ℓ₀ j u ^ 2)

@[simp] lemma PsiE_castSucc (e : Fin (J + 1) → Freq d → ℝ) (γ : Fin (J + 1) → ℝ) (ℓ₀ : Freq d → ℝ)
    (i : Fin (J + 1)) : PsiE e γ ℓ₀ i.castSucc = ContGramSetup.PhiC e γ i := by
  simp [PsiE]

@[simp] lemma PsiE_last (e : Fin (J + 1) → Freq d → ℝ) (γ : Fin (J + 1) → ℝ) (ℓ₀ : Freq d → ℝ) :
    PsiE e γ ℓ₀ (Fin.last _) = psiE ℓ₀ := by
  simp [PsiE]

@[simp] lemma bdE_castSucc (γ : Fin (J + 1) → ℝ) (i : Fin (J + 1)) :
    bdE (d := d) γ i.castSucc ↔ γ i = (d : ℝ) / 2 := by
  simp [bdE]

@[simp] lemma bdE_last (γ : Fin (J + 1) → ℝ) : ¬ bdE (d := d) γ (Fin.last _) := by
  simp [bdE]

/-- `|log x| ≤ (1/t + 2^t)x^{-t}` for `0 < x ≤ 2`. -/
lemma abs_log_le_rpow_neg {x t : ℝ} (hx : 0 < x) (hx2 : x ≤ 2) (ht : 0 < t) :
    |Real.log x| ≤ (1 / t + 2 ^ t) * x ^ (-t) := by
  have hxt : 0 < x ^ (-t) := Real.rpow_pos_of_pos hx _
  have h2 : 1 ≤ 2 ^ t * x ^ (-t) := by
    rw [Real.rpow_neg hx.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hx _)]
    exact Real.rpow_le_rpow hx.le hx2 ht.le
  rcases le_or_gt x 1 with h | h
  · rw [abs_of_nonpos (Real.log_nonpos hx.le h)]
    have := Real.log_le_rpow_div (inv_pos.2 hx).le ht
    rw [Real.log_inv, Real.inv_rpow hx.le, ← Real.rpow_neg hx.le] at this
    have : 0 ≤ 2 ^ t * x ^ (-t) := by positivity
    rw [add_mul, div_mul_eq_mul_div, one_mul]; linarith
  · rw [abs_of_nonneg (Real.log_nonneg h.le)]
    have : Real.log x ≤ 1 := by linarith [Real.log_le_sub_one_of_pos hx]
    have : 0 ≤ 1 / t * x ^ (-t) := by positivity
    rw [add_mul]; linarith

/-- `F ∈ L¹(|u| ≤ 1)` for `F` continuous on the punctured ball with `|F(u)| ≤ A|u|^{-s}`, `s < d`. -/
lemma integrableOn_of_bound (hd : 0 < d) {F : Freq d → ℝ} {A s : ℝ} (hs : s < d)
    (hFc : ContinuousOn F (closedBall 0 2 \ {0})) (hFb : ∀ u ∈ closedBall (0 : Freq d) 2 \ {0}, |F u| ≤ A * ‖u‖ ^ (-s)) :
    IntegrableOn F (closedBall (0 : Freq d) 1) := by
  have hsub : closedBall (0 : Freq d) 1 \ {0} ⊆ closedBall 0 2 \ {0} :=
    Set.sdiff_subset_sdiff_left (closedBall_subset_closedBall (by norm_num))
  have hint := (integrableOn_rpow_neg_norm (d := d) hd hs 1).const_mul A
  refine hint.mono' ?_ ?_
  · have h := (hFc.mono hsub).aestronglyMeasurable (μ := volume)
      (measurableSet_closedBall.diff (measurableSet_singleton 0))
    have h0 : volume ({0} : Set (Freq d)) = 0 := by
      have := ae_ne_zero_freq' hd
      rw [ae_iff] at this; simpa using this
    rwa [Measure.restrict_congr_set (sdiff_null_ae_eq_self h0)] at h
  · filter_upwards [ae_restrict_mem measurableSet_closedBall, ae_restrict_of_ae (ae_ne_zero_freq' hd)]
      with u hu hu0
    rw [Real.norm_eq_abs]
    exact hFb u ⟨closedBall_subset_closedBall (by norm_num) hu, hu0⟩

/-- **The setting of step (e)**: Lemma `lem:G`'s setting (`ContGramSetup`) and the expansion
`λ_N(k) = μ_0ψ(k/R_N) + r(k)`, `r(k) → 0`, with `ℓ_0` continuous, bounded and even. -/
structure ExtGramSetup (L K₀ : ℝ) (R : ℕ → ℝ) (e : Fin (J + 1) → Freq d → ℝ) (γ : Fin (J + 1) → ℝ)
    (a : (Fin d → ℤ) → Fin (J + 1) → ℝ) (ℓ₀ : Freq d → ℝ) (μ₀ : ℝ) (lam : ℕ → (Fin d → ℤ) → ℝ) : Prop
    extends ContGramSetup L K₀ R e γ a where
  gamma_zero : γ 0 = 0
  ell_cont : ContinuousOn (fun u : Freq d => ℓ₀ (‖u‖⁻¹ • u)) {u | u ≠ 0}
  ell_bdd : ∃ C, ∀ y ∈ sphere (0 : Freq d) 1, |ℓ₀ y| ≤ C
  ell_even : ∀ y, ℓ₀ (-y) = ℓ₀ y
  mu0_pos : 0 < μ₀
  lam_exp : ∃ r : (Fin d → ℤ) → ℝ, Tendsto r cofinite (𝓝 0) ∧ ∀ N k, K₀ ≤ ‖freqPt L k‖ →
    lam N k = μ₀ * psiE ℓ₀ ((R N)⁻¹ • freqPt L k) + r k

namespace ExtGramSetup

variable {L K₀ : ℝ} {R : ℕ → ℝ} {e : Fin (J + 1) → Freq d → ℝ} {γ : Fin (J + 1) → ℝ}
  {a : (Fin d → ℤ) → Fin (J + 1) → ℝ} {ℓ₀ : Freq d → ℝ} {μ₀ : ℝ} {lam : ℕ → (Fin d → ℤ) → ℝ}
  (H : ExtGramSetup L K₀ R e γ a ℓ₀ μ₀ lam)
include H

lemma psi_cont : ContinuousOn (psiE ℓ₀) {u : Freq d | u ≠ 0} := by
  have hl : ContinuousOn (fun u : Freq d => Real.log ‖u‖) {u : Freq d | u ≠ 0} :=
    Real.continuousOn_log.comp continuous_norm.continuousOn fun u hu => norm_ne_zero_iff.2 hu
  exact (hl.const_smul (-2 : ℝ)).add H.ell_cont

lemma psi_even (u : Freq d) : psiE ℓ₀ (-u) = psiE ℓ₀ u := by
  simp only [psiE, norm_neg, smul_neg, H.ell_even]

lemma ell_bdd' : ∃ C ≥ 0, ∀ u : Freq d, u ≠ 0 → |ℓ₀ (‖u‖⁻¹ • u)| ≤ C := by
  obtain ⟨C, hC⟩ := H.ell_bdd
  exact ⟨|C|, abs_nonneg _, fun u hu => (hC _ (normalize_mem_sphere hu)).trans (le_abs_self _)⟩

/-- `|ψ(u)| ≤ A|u|^{-t}` on `{0 < |u| ≤ 2}`. -/
lemma psi_bound {t : ℝ} (ht : 0 < t) : ∃ A ≥ 0, ∀ u ∈ closedBall (0 : Freq d) 2 \ {0},
    |psiE ℓ₀ u| ≤ A * ‖u‖ ^ (-t) := by
  obtain ⟨C, hC0, hC⟩ := H.ell_bdd'
  refine ⟨2 * (1 / t + 2 ^ t) + C * 2 ^ t, by positivity, fun u hu => ?_⟩
  have hu0 : 0 < ‖u‖ := norm_pos_iff.2 hu.2
  have hu2 : ‖u‖ ≤ 2 := mem_closedBall_zero_iff.1 hu.1
  have hl := abs_log_le_rpow_neg hu0 hu2 ht
  have h2 : 1 ≤ 2 ^ t * ‖u‖ ^ (-t) := by
    rw [Real.rpow_neg hu0.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hu0 _)]
    exact Real.rpow_le_rpow hu0.le hu2 ht.le
  have hl2 := hC u hu.2
  simp only [psiE]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
  have : C ≤ C * (2 ^ t * ‖u‖ ^ (-t)) := le_mul_of_one_le_right hC0 h2
  nlinarith

lemma Phi_bound (i : Fin (J + 1)) : ∃ A ≥ 0, ∀ u : Freq d, u ≠ 0 → |ContGramSetup.PhiC e γ i u| ≤ A * ‖u‖ ^ (-γ i) := by
  obtain ⟨C, hC0, hC⟩ := H.toContGramSetup.exists_dirC_bound
  refine ⟨C, hC0, fun u hu => ?_⟩
  simp only [ContGramSetup.PhiC, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg u) _)]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (hC i u hu) (Real.rpow_nonneg (norm_nonneg _) _)

lemma Phi_even (i : Fin (J + 1)) (u : Freq d) : ContGramSetup.PhiC e γ i (-u) = ContGramSetup.PhiC e γ i u := by
  simp only [ContGramSetup.PhiC, norm_neg, dirC_neg H.e_even]

/-- **Profiles**: each non-boundary `Ψ_i` is continuous on `{u ≠ 0}`, even, with `|Ψ_i(u)| ≤ A|u|^{-a_i}` on
`{0 < |u| ≤ 2}`, `0 ≤ a_i < d/2` (`a_i = γ_i`, resp. `a_β = d/4`). -/
lemma profile (i : Fin (J + 2)) (hi : ¬ bdE (d := d) γ i) : ∃ A a : ℝ, 0 ≤ A ∧ 0 ≤ a ∧ a < (d : ℝ) / 2 ∧
    ContinuousOn (PsiE e γ ℓ₀ i) {u : Freq d | u ≠ 0} ∧ (∀ u, PsiE e γ ℓ₀ i (-u) = PsiE e γ ℓ₀ i u) ∧
    ∀ u ∈ closedBall (0 : Freq d) 2 \ {0}, |PsiE e γ ℓ₀ i u| ≤ A * ‖u‖ ^ (-a) := by
  have hd : (0 : ℝ) < d := by exact_mod_cast H.d_pos
  induction i using Fin.lastCases with
  | last =>
    obtain ⟨A, hA0, hA⟩ := H.psi_bound (t := (d : ℝ) / 4) (by positivity)
    refine ⟨A, (d : ℝ) / 4, hA0, by positivity, by linarith, ?_, ?_, ?_⟩
    · rw [PsiE_last]; exact H.psi_cont
    · intro u; rw [PsiE_last]; exact H.psi_even u
    · intro u hu; rw [PsiE_last]; exact hA u hu
  | cast i =>
    rw [bdE_castSucc] at hi
    obtain ⟨A, hA0, hA⟩ := H.Phi_bound i
    refine ⟨A, γ i, hA0, H.gamma_nonneg i, lt_of_le_of_ne (H.gamma_le i) hi, ?_, ?_, ?_⟩
    · rw [PsiE_castSucc]; exact H.toContGramSetup.continuousOn_PhiC i
    · intro u; rw [PsiE_castSucc]; exact H.Phi_even i u
    · intro u hu; rw [PsiE_castSucc]; exact hA u hu.2

lemma integrable_prod (i j : Fin (J + 2)) (hi : ¬ bdE (d := d) γ i) (hj : ¬ bdE (d := d) γ j) :
    Integrable (fun u => PsiE e γ ℓ₀ i u * PsiE e γ ℓ₀ j u) (volume.restrict (closedBall (0 : Freq d) 1)) := by
  obtain ⟨A, a₁, hA, ha₁, ha₁d, hc₁, -, hb₁⟩ := H.profile i hi
  obtain ⟨B, a₂, hB, ha₂, ha₂d, hc₂, -, hb₂⟩ := H.profile j hj
  refine integrableOn_of_bound H.d_pos (A := A * B) (s := a₁ + a₂) (by linarith)
    ((hc₁.mul hc₂).mono fun u hu => hu.2) fun u hu => ?_
  have hu0 : 0 < ‖u‖ := norm_pos_iff.2 hu.2
  rw [abs_mul, neg_add, Real.rpow_add hu0]
  calc |PsiE e γ ℓ₀ i u| * |PsiE e γ ℓ₀ j u| ≤ (A * ‖u‖ ^ (-a₁)) * (B * ‖u‖ ^ (-a₂)) :=
        mul_le_mul (hb₁ u hu) (hb₂ u hu) (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- `Ψ` along a ray: `Φ_i(sy) = s^{-γ_i}ẽ_i(y)`, `ψ(sy) = -2log s + ℓ_0(y)` (`|y| = 1`, `s > 0`). -/
lemma Phi_ray (i : Fin (J + 1)) {y : Freq d} (hy : ‖y‖ = 1) {s : ℝ} (hs : 0 < s) :
    ContGramSetup.PhiC e γ i (s • y) = s ^ (-γ i) * dirC e i y := by
  have hn : ‖s • y‖ = s := by rw [norm_smul, hy, mul_one, Real.norm_of_nonneg hs.le]
  simp only [ContGramSetup.PhiC, hn, dirC_smul e i hs]

lemma psi_ray {y : Freq d} (hy : ‖y‖ = 1) {s : ℝ} (hs : 0 < s) :
    psiE ℓ₀ (s • y) = -2 * Real.log s + ℓ₀ y := by
  have hn : ‖s • y‖ = s := by rw [norm_smul, hy, mul_one, Real.norm_of_nonneg hs.le]
  rw [psiE, normalize_smul_pos hs, hy, inv_one, one_smul, hn]

/-- **Linear independence of `Φ_0, …, Φ_J, ψ`** modulo null functions on `{|u| ≤ 1}` (boundary coordinates
excluded): along a ray `u = sy`, `log s` is independent of the powers `s^{-γ_i}`. -/
theorem indep (c : Fin (J + 2) → ℝ) (_hc0 : ∀ i, bdE (d := d) γ i → c i = 0)
    (h : ∀ᵐ u ∂(volume.restrict (closedBall (0 : Freq d) 1)), ∑ i, c i * PsiE e γ ℓ₀ i u = 0) : c = 0 := by
  set b : Fin (J + 1) → ℝ := fun i => c i.castSucc
  set cβ := c (Fin.last _)
  have hsum : ∀ u, ∑ i, c i * PsiE e γ ℓ₀ i u =
      ∑ i, b i * ContGramSetup.PhiC e γ i u + cβ * psiE ℓ₀ u := by
    intro u; rw [Fin.sum_univ_castSucc]; simp [b, cβ]
  set F : Freq d → ℝ := fun u => ∑ i, b i * ContGramSetup.PhiC e γ i u + cβ * psiE ℓ₀ u
  set U : Set (Freq d) := ball 0 1 \ {0}
  have hUo : IsOpen U := isOpen_ball.sdiff isClosed_singleton
  have hFc : ContinuousOn F U := by
    refine (continuousOn_finsetSum _ fun i _ => continuousOn_const.mul
      ((H.toContGramSetup.continuousOn_PhiC i).mono fun u (hu : u ∈ U) => hu.2)).add
      (continuousOn_const.mul (H.psi_cont.mono fun u (hu : u ∈ U) => hu.2))
  have hae : F =ᵐ[volume.restrict U] fun _ => 0 := by
    refine ae_restrict_of_ae_restrict_of_subset (fun u hu => ball_subset_closedBall hu.1) ?_
    filter_upwards [h] with u hu
    rw [hsum] at hu; exact hu
  have hEq := Measure.eqOn_open_of_ae_eq hae hUo hFc continuousOn_const
  have hray : ∀ y : Freq d, ‖y‖ = 1 → ∀ s : ℝ, 0 < s → s < 1 →
      ∑ i, b i * (s ^ (-γ i) * dirC e i y) + cβ * (-2 * Real.log s + ℓ₀ y) = 0 := by
    intro y hy s hs0 hs1
    have hn : ‖s • y‖ = s := by rw [norm_smul, hy, mul_one, Real.norm_of_nonneg hs0.le]
    have hU : s • y ∈ U := by
      refine ⟨by rw [mem_ball_zero_iff, hn]; exact hs1, fun h0 => ?_⟩
      have : ‖s • y‖ = 0 := by rw [show s • y = 0 from h0, norm_zero]
      rw [hn] at this; linarith
    have := hEq hU
    simp only [F, H.Phi_ray _ hy hs0, H.psi_ray hy hs0] at this
    exact this
  have hcβ : cβ = 0 := by
    by_cases hb : ∀ i : Fin (J + 1), i ≠ 0 → b i = 0
    · obtain ⟨y, hy, -⟩ := H.e_ne 0
      have hy1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.1 hy
      have hD0 : dirC e 0 y = 1 := by
        simp only [dirC, hy1, inv_one, one_smul]; exact div_self (H.e0_pos y hy).ne'
      have hsimp : ∀ s : ℝ, 0 < s → ∑ i, b i * (s ^ (-γ i) * dirC e i y) = b 0 := by
        intro s hs
        rw [Finset.sum_eq_single 0 (fun i _ hi => by rw [hb i hi, zero_mul]) (by simp)]
        rw [H.gamma_zero, neg_zero, Real.rpow_zero, hD0, one_mul, mul_one]
      have h1 := hray y hy1 (1 / 2) (by norm_num) (by norm_num)
      have h2 := hray y hy1 ((1 / 2) ^ 2) (by norm_num) (by norm_num)
      rw [hsimp _ (by norm_num)] at h1 h2
      rw [Real.log_pow] at h2
      have hl : Real.log (1 / 2) < 0 := Real.log_neg (by norm_num) (by norm_num)
      have : cβ * (2 * Real.log (1 / 2)) = 0 := by push_cast at h2; linarith
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exfalso; linarith
    · exfalso
      push Not at hb
      obtain ⟨i₀, hi₀, hbi₀⟩ := hb
      have hS : (Finset.univ.filter fun i => b i ≠ 0).Nonempty := ⟨i₀, by simp [hbi₀]⟩
      set j := (Finset.univ.filter fun i => b i ≠ 0).max' hS
      have hj : b j ≠ 0 := by
        have := Finset.max'_mem _ hS
        simpa using this
      have hle : ∀ i, b i ≠ 0 → i ≤ j := fun i hi => Finset.le_max' _ i (by simp [hi])
      have hj0 : 0 < γ j := by
        rw [← H.gamma_zero]
        exact H.gamma_mono (lt_of_lt_of_le (Fin.pos_iff_ne_zero.2 hi₀) (hle i₀ hbi₀))
      obtain ⟨y, hy, hey⟩ := H.e_ne j
      have hy1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.1 hy
      have hdy : ∀ l, dirC e l y = e l y / e 0 y := fun l => by simp [dirC, hy1]
      set φ : ℝ → ℝ := fun s => ∑ i, b i * (s ^ (γ j - γ i) * dirC e i y) +
        cβ * (-2 * (s ^ γ j * Real.log s) + ℓ₀ y * s ^ γ j)
      have hφ0 : φ =ᶠ[𝓝[>] 0] fun _ => 0 := by
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s hs
        have h0 := hray y hy1 s hs.1 hs.2
        calc φ s = s ^ γ j * (∑ i, b i * (s ^ (-γ i) * dirC e i y) + cβ * (-2 * Real.log s + ℓ₀ y)) := by
              simp only [φ, mul_add, Finset.mul_sum]
              congr 1
              · refine Finset.sum_congr rfl fun i _ => ?_
                rw [sub_eq_add_neg, Real.rpow_add hs.1]; ring
              · ring
          _ = 0 := by rw [h0, mul_zero]
      have hlim : Tendsto φ (𝓝[>] 0) (𝓝 ((∑ i, if i = j then b j * dirC e j y else 0) + cβ * (-2 * 0 + ℓ₀ y * 0))) := by
        refine Tendsto.add (tendsto_finsetSum _ fun i _ => ?_) (Tendsto.const_mul _ (Tendsto.add
          ((tendsto_rpow_mul_log hj0).const_mul _) ((tendsto_rpow_zero hj0).const_mul _)))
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
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_zero, add_zero] at hlim
      have hlim0 := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hφ0.symm)
      rw [hdy] at hlim0
      rcases mul_eq_zero.1 hlim0 with h1 | h1
      · exact hj h1
      · exact hey ((div_eq_zero_iff.1 h1).resolve_right (H.e0_pos y hy).ne')
  have hPhi : ∀ᵐ u ∂(volume.restrict (closedBall (0 : Freq d) 1)),
      ∑ i, b i * ContGramSetup.PhiC e γ i u = 0 := by
    filter_upwards [h] with u hu
    rw [hsum, hcβ, zero_mul, add_zero] at hu; exact hu
  have hb0 := H.toContGramSetup.Phi_indep b hPhi
  funext i
  induction i using Fin.lastCases with
  | last => exact hcβ
  | cast i => exact congr_fun hb0 i

/-- **`G_e` is positive definite.** -/
theorem extG_posDef : (extG e γ ℓ₀).PosDef := by
  classical
  have key := corrMatrix_posDef (μ := volume.restrict (closedBall (0 : Freq d) 1)) (PsiE e γ ℓ₀)
    (bdE (d := d) γ) (fun i j hi hj => H.integrable_prod i j hi hj) (fun c hc h => H.indep c hc h)
  unfold extG
  convert key using 1

lemma extG_interior {i j : Fin (J + 2)} (hi : ¬ bdE (d := d) γ i) (hj : ¬ bdE (d := d) γ j) :
    extG e γ ℓ₀ i j = (∫ u in closedBall (0 : Freq d) 1, PsiE e γ ℓ₀ i u * PsiE e γ ℓ₀ j u) /
      √((∫ u in closedBall (0 : Freq d) 1, PsiE e γ ℓ₀ i u ^ 2) *
        ∫ u in closedBall (0 : Freq d) 1, PsiE e γ ℓ₀ j u ^ 2) := by
  classical
  unfold extG
  simp only [Matrix.of_apply, hi, hj, or_self, if_false]

lemma extG_boundary {i j : Fin (J + 2)} (h : bdE (d := d) γ i ∨ bdE (d := d) γ j) :
    extG e γ ℓ₀ i j = if i = j then 1 else 0 := by
  classical
  unfold extG
  simp only [Matrix.of_apply, h, if_true]

/-- The norms of the non-boundary `Ψ_i` are positive. -/
lemma diag_pos {i : Fin (J + 2)} (hi : ¬ bdE (d := d) γ i) :
    0 < ∫ u in closedBall (0 : Freq d) 1, PsiE e γ ℓ₀ i u ^ 2 := by
  have hpd := H.extG_posDef.diag_pos (i := i)
  rw [H.extG_interior hi hi] at hpd
  have h0 : 0 ≤ ∫ u in closedBall (0 : Freq d) 1, PsiE e γ ℓ₀ i u ^ 2 :=
    setIntegral_nonneg measurableSet_closedBall fun u _ => sq_nonneg _
  rcases h0.lt_or_eq with h | h
  · exact h
  · exfalso
    have e2 : (fun u => PsiE e γ ℓ₀ i u * PsiE e γ ℓ₀ i u) = fun u => PsiE e γ ℓ₀ i u ^ 2 := by
      funext u; ring
    rw [e2, ← h] at hpd; simp at hpd

/-! ### The Gram limit `H̃^e_N → G_e` -/

omit H in
lemma one_le_scaled {X x t : ℝ} (hX : 0 < X) (hx : 0 < x) (hxX : x ≤ X) (ht : 0 ≤ t) :
    1 ≤ x ^ (-t) * X⁻¹ ^ (-t) := by
  rw [← Real.mul_rpow hx.le (inv_pos.2 hX).le]
  refine Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by positivity) ?_ (by linarith)
  rw [mul_inv_le_iff₀ hX, one_mul]; exact hxX

/-- **The profile of `λ_N`**: `λ_N(k) = μ_0ψ(k/R_N) + r(k)` in the form of `cross_tendsto` (`α = 0`, `a = d/4`). -/
lemma lam_profile : ∃ A : ℝ, ∃ η : (Fin d → ℤ) → ℝ, 0 ≤ A ∧ Tendsto η cofinite (𝓝 0) ∧
    ContinuousOn (fun u => μ₀ * psiE ℓ₀ u) (closedBall 0 2 \ {0}) ∧
    (∀ u ∈ closedBall (0 : Freq d) 2 \ {0}, |μ₀ * psiE ℓ₀ u| ≤ A * ‖u‖ ^ (-((d : ℝ) / 4))) ∧
    (∀ u, μ₀ * psiE ℓ₀ (-u) = μ₀ * psiE ℓ₀ u) ∧
    ∀ N, ∀ m ∈ fullSet d L K₀ (R N), |lam N m - (R N)⁻¹ ^ (0 : ℝ) * (μ₀ * psiE ℓ₀ ((R N)⁻¹ • freqPt L m))| ≤
      |η m| * ‖freqPt L m‖ ^ (-((d : ℝ) / 4)) * (R N)⁻¹ ^ (0 - (d : ℝ) / 4) := by
  have hd : (0 : ℝ) < d := by exact_mod_cast H.d_pos
  obtain ⟨A, hA0, hA⟩ := H.psi_bound (t := (d : ℝ) / 4) (by positivity)
  obtain ⟨r, hr, hlam⟩ := H.lam_exp
  have hμ := H.mu0_pos
  refine ⟨μ₀ * A, r, by positivity, hr, continuousOn_const.mul (H.psi_cont.mono fun u hu => hu.2), ?_, ?_, ?_⟩
  · intro u hu
    rw [abs_mul, abs_of_pos hμ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hA u hu) hμ.le
  · intro u; rw [H.psi_even]
  · intro N m hm
    obtain ⟨h1, h2⟩ := (mem_fullSet H.L_pos).1 hm
    rw [hlam N m h1, Real.rpow_zero, one_mul, add_sub_cancel_left, zero_sub, mul_assoc]
    exact le_mul_of_one_le_right (abs_nonneg _)
      (one_le_scaled (H.R_pos N) (lt_of_lt_of_le H.K0_pos h1) h2 (by positivity))

/-- The extended regressors `(a_0(k), …, a_J(k), λ_N(k))`. -/
noncomputable def extReg (a : (Fin d → ℤ) → Fin (J + 1) → ℝ) (lam : ℕ → (Fin d → ℤ) → ℝ) (N : ℕ)
    (k : Fin d → ℤ) : Fin (J + 2) → ℝ :=
  Fin.snoc (α := fun _ => ℝ) (a k) (lam N k)

/-- **Profiles of the regressors** (non-boundary coordinates). -/
lemma reg_profile (i : Fin (J + 2)) (hi : ¬ bdE (d := d) γ i) : ∃ α aa A sc : ℝ, ∃ η : (Fin d → ℤ) → ℝ,
    0 < sc ∧ 0 ≤ A ∧ 0 ≤ aa ∧ aa < (d : ℝ) / 2 ∧ Tendsto η cofinite (𝓝 0) ∧
    ContinuousOn (fun u => sc * PsiE e γ ℓ₀ i u) (closedBall 0 2 \ {0}) ∧
    (∀ u ∈ closedBall (0 : Freq d) 2 \ {0}, |sc * PsiE e γ ℓ₀ i u| ≤ A * ‖u‖ ^ (-aa)) ∧
    (∀ u, sc * PsiE e γ ℓ₀ i (-u) = sc * PsiE e γ ℓ₀ i u) ∧
    ∀ N, ∀ m ∈ fullSet d L K₀ (R N), |extReg a lam N m i -
      (R N)⁻¹ ^ α * (sc * PsiE e γ ℓ₀ i ((R N)⁻¹ • freqPt L m))| ≤
      |η m| * ‖freqPt L m‖ ^ (-aa) * (R N)⁻¹ ^ (α - aa) := by
  have hd : (0 : ℝ) < d := by exact_mod_cast H.d_pos
  induction i using Fin.lastCases with
  | last =>
    obtain ⟨A, η, hA, hη, hc, hb, he, hl⟩ := H.lam_profile
    refine ⟨0, (d : ℝ) / 4, A, μ₀, η, H.mu0_pos, hA, by positivity, by linarith, hη, ?_, ?_, ?_, ?_⟩
    · simpa only [PsiE_last] using hc
    · simpa only [PsiE_last] using hb
    · simpa only [PsiE_last] using he
    · intro N m hm
      simpa only [PsiE_last, extReg, Fin.snoc_last] using hl N m hm
  | cast i =>
    rw [bdE_castSucc] at hi
    obtain ⟨A, hA0, hA⟩ := H.Phi_bound i
    obtain ⟨η, hη, hX⟩ := H.expansion
    refine ⟨γ i, γ i, A, 1, η, one_pos, hA0, H.gamma_nonneg i, lt_of_le_of_ne (H.gamma_le i) hi, hη,
      ?_, ?_, ?_, ?_⟩
    · simpa only [PsiE_castSucc, one_mul] using
        (H.toContGramSetup.continuousOn_PhiC i).mono fun u (hu : u ∈ closedBall (0 : Freq d) 2 \ {0}) => hu.2
    · intro u hu; simpa only [PsiE_castSucc, one_mul] using hA u hu.2
    · intro u; simp only [PsiE_castSucc, one_mul, H.Phi_even]
    · intro N m hm
      obtain ⟨h1, -⟩ := (mem_fullSet H.L_pos).1 hm
      have hm0 : 0 < ‖freqPt L m‖ := lt_of_lt_of_le H.K0_pos h1
      have hN := inv_pos.2 (H.R_pos N)
      have hmain : (R N)⁻¹ ^ γ i * (1 * ContGramSetup.PhiC e γ i ((R N)⁻¹ • freqPt L m)) =
          ‖freqPt L m‖ ^ (-γ i) * dirC e i (freqPt L m) := by
        simp only [ContGramSetup.PhiC, one_mul, dirC_smul e i hN, norm_smul, Real.norm_of_nonneg hN.le]
        rw [Real.mul_rpow hN.le hm0.le, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hN, add_neg_cancel,
          Real.rpow_zero, one_mul]
      simp only [extReg, Fin.snoc_castSucc, PsiE_castSucc]
      rw [hmain, sub_self, Real.rpow_zero, mul_one]
      exact hX m h1 i

omit H in
lemma gramOn_extReg (N : ℕ) (K : Finset (Fin d → ℤ)) (i j : Fin (J + 2)) :
    gramOn K (extReg a lam N) i j = ∑ k ∈ K, extReg a lam N k i * extReg a lam N k j := gramOn_apply' _ _ _ _

omit H in
lemma normGram_extReg_castSucc (N : ℕ) (K : Finset (Fin d → ℤ)) (i j : Fin (J + 1)) :
    normGram K (extReg a lam N) i.castSucc j.castSucc = normGram K a i j := by
  rw [normGram_apply', normGram_apply', gramOn_apply', gramOn_apply']
  simp [gramDiag, extReg]

/-- **Interior entries** (both coordinates non-boundary). -/
theorem entry_interior {i j : Fin (J + 2)} (hi : ¬ bdE (d := d) γ i) (hj : ¬ bdE (d := d) γ j) :
    Tendsto (fun N => normGram (freqSet d L K₀ (R N)) (extReg a lam N) i j) atTop (𝓝 (extG e γ ℓ₀ i j)) := by
  obtain ⟨α₁, a₁, A₁, s₁, η₁, hs₁, hA₁, ha₁, ha₁d, hη₁, hc₁, hb₁, he₁, hg₁⟩ := H.reg_profile i hi
  obtain ⟨α₂, a₂, A₂, s₂, η₂, hs₂, hA₂, ha₂, ha₂d, hη₂, hc₂, hb₂, he₂, hg₂⟩ := H.reg_profile j hj
  have hd := H.d_pos
  have hL := H.L_pos
  have hK := H.K0_pos
  have hRp := H.R_pos
  have hRt := H.R_tendsto
  have h12 := cross_tendsto hd hL hK hRp hRt hA₁ hA₂ ha₁ ha₂ (by linarith) hc₁ hc₂ hb₁ hb₂ he₁ he₂ hη₁ hη₂ hg₁ hg₂
  have h11 := cross_tendsto hd hL hK hRp hRt hA₁ hA₁ ha₁ ha₁ (by linarith) hc₁ hc₁ hb₁ hb₁ he₁ he₁ hη₁ hη₁ hg₁ hg₁
  have h22 := cross_tendsto hd hL hK hRp hRt hA₂ hA₂ ha₂ ha₂ (by linarith) hc₂ hc₂ hb₂ hb₂ he₂ he₂ hη₂ hη₂ hg₂ hg₂
  set Q := (L / (2 * π)) ^ d
  have hQ : 0 < Q := by positivity
  set I₁₂ := ∫ u in closedBall (0 : Freq d) 1, PsiE e γ ℓ₀ i u * PsiE e γ ℓ₀ j u
  set I₁ := ∫ u in closedBall (0 : Freq d) 1, PsiE e γ ℓ₀ i u ^ 2
  set I₂ := ∫ u in closedBall (0 : Freq d) 1, PsiE e γ ℓ₀ j u ^ 2
  have hI₁ : 0 < I₁ := H.diag_pos hi
  have hI₂ : 0 < I₂ := H.diag_pos hj
  have eint : ∀ (p q : Fin (J + 2)) (sp sq : ℝ), ∫ u in closedBall (0 : Freq d) 1,
      sp * PsiE e γ ℓ₀ p u * (sq * PsiE e γ ℓ₀ q u) =
      sp * sq * ∫ u in closedBall (0 : Freq d) 1, PsiE e γ ℓ₀ p u * PsiE e γ ℓ₀ q u := by
    intro p q sp sq
    rw [← integral_const_mul]; congr 1; funext u; ring
  have esq : ∀ p : Fin (J + 2), ∫ u in closedBall (0 : Freq d) 1, PsiE e γ ℓ₀ p u * PsiE e γ ℓ₀ p u =
      ∫ u in closedBall (0 : Freq d) 1, PsiE e γ ℓ₀ p u ^ 2 := fun p => by congr 1; funext u; ring
  rw [eint, esq] at h11 h22
  rw [eint] at h12
  have hlim := ratio_tendsto (fun N => inv_pos.2 (hRp N))
    (G₁₂ := fun N => gramOn (freqSet d L K₀ (R N)) (extReg a lam N) i j)
    (G₁₁ := fun N => gramOn (freqSet d L K₀ (R N)) (extReg a lam N) i i)
    (G₂₂ := fun N => gramOn (freqSet d L K₀ (R N)) (extReg a lam N) j j)
    (h12.congr fun N => by rw [gramOn_extReg]) (h11.congr fun N => by rw [gramOn_extReg])
    (h22.congr fun N => by rw [gramOn_extReg]) (by positivity) (by positivity)
    (fun N => by rw [gramOn_apply_diag]; exact Finset.sum_nonneg fun k _ => sq_nonneg _)
  have hval : Q * (s₁ * s₂ * I₁₂) / 2 / √(Q * (s₁ * s₁ * I₁) / 2 * (Q * (s₂ * s₂ * I₂) / 2)) =
      extG e γ ℓ₀ i j := by
    rw [H.extG_interior hi hj]
    have e1 : Q * (s₁ * s₁ * I₁) / 2 * (Q * (s₂ * s₂ * I₂) / 2) = (Q / 2 * s₁ * s₂) ^ 2 * (I₁ * I₂) := by ring
    rw [e1, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
      show Q * (s₁ * s₂ * I₁₂) / 2 = Q / 2 * s₁ * s₂ * I₁₂ by ring, mul_div_mul_left _ _ (by positivity)]
  rw [hval] at hlim
  refine hlim.congr fun N => ?_
  rw [normGram_apply', gramOn_apply_diag, gramOn_apply_diag]

/-- **The boundary coordinate decouples from `β`**: `H̃^e_{N,Jβ} → 0` when `γ_J = d/2`
(`|H_{Jβ}| = O(R_N^{d/2})`, `D_{JJ} ≳ log R_N`, `D_{ββ} ≳ R_N^d`). -/
theorem offdiag_bd_last {i : Fin (J + 1)} (hi : γ i = (d : ℝ) / 2) :
    Tendsto (fun N => normGram (freqSet d L K₀ (R N)) (extReg a lam N) i.castSucc (Fin.last _)) atTop (𝓝 0) := by
  have hd := H.d_pos
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hL := H.L_pos
  have hK := H.K0_pos
  have hRp := H.R_pos
  have hRt := H.R_tendsto
  obtain ⟨C₁, hC₁0, hC₁⟩ := H.toContGramSetup.C1
  obtain ⟨A, η, hA, hη, hc, hb, he, hl⟩ := H.lam_profile
  obtain ⟨Mη, hMη0, hMη⟩ := exists_abs_le_of_tendsto_cofinite hη
  set t : ℝ := (d : ℝ) / 4
  have ht : 0 < t := by positivity
  have hinv : ∀ N, (R N)⁻¹ ^ (-t) = R N ^ t := fun N => by
    rw [Real.inv_rpow (hRp N).le, Real.rpow_neg (hRp N).le, inv_inv]
  -- `|λ_N(k)| ≤ (A + M)|k|^{-t}R_N^t`
  have hlamb : ∀ N, ∀ m ∈ fullSet d L K₀ (R N), |lam N m| ≤ (A + Mη) * (‖freqPt L m‖ ^ (-t) * R N ^ t) := by
    intro N m hm
    have h1 := hl N m hm
    have h2 := abs_F_smul_le hL hK (hRp N) hm hb
    rw [Real.rpow_zero, one_mul, zero_sub] at h1
    rw [hinv] at h1 h2
    have h3 := abs_sub_abs_le_abs_sub (lam N m) (μ₀ * psiE ℓ₀ ((R N)⁻¹ • freqPt L m))
    have h4 : |η m| * ‖freqPt L m‖ ^ (-t) * R N ^ t ≤ Mη * (‖freqPt L m‖ ^ (-t) * R N ^ t) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (hMη m) (by have := hRp N; positivity)
    nlinarith
  -- the lattice sum
  obtain ⟨C₃, hC₃0, hC₃⟩ := lattice_rpow_sum_le (d := d) (s := (d : ℝ) / 2 + t) (by positivity)
    (by simp only [t]; linarith)
  set a₀ := 2 * π / L
  have ha₀ : 0 < a₀ := by positivity
  set B := C₁ * (A + Mη) * ((a₀ ^ d)⁻¹ * C₃)
  have hB : 0 ≤ B := by positivity
  -- `D_{ββ} ≥ (P/2)R^d`
  have hββ := cross_tendsto hd hL hK hRp hRt hA hA ht.le ht.le (by simp only [t]; linarith) hc hc hb hb he he
    hη hη hl hl
  set P := (L / (2 * π)) ^ d * (∫ u in closedBall (0 : Freq d) 1, μ₀ * psiE ℓ₀ u * (μ₀ * psiE ℓ₀ u)) / 2
  have hP : 0 < P := by
    have hpos := H.diag_pos (e := e) (γ := γ) (i := Fin.last _) (bdE_last γ)
    rw [PsiE_last] at hpos
    have e1 : ∫ u in closedBall (0 : Freq d) 1, μ₀ * psiE ℓ₀ u * (μ₀ * psiE ℓ₀ u) =
        μ₀ ^ 2 * ∫ u in closedBall (0 : Freq d) 1, psiE ℓ₀ u ^ 2 := by
      rw [← integral_const_mul]; congr 1; funext u; ring
    have := H.mu0_pos
    simp only [P, e1]; positivity
  obtain ⟨ci, hci, hDi⟩ := H.toContGramSetup.diag_boundary hi
  set K := B / (√ci * √(P / 2))
  have hlim : Tendsto (fun N => K / √(Real.log (R N))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp H.toContGramSetup.log_R_tendsto)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hDi, hββ.eventually (lt_mem_nhds (show P / 2 < P by linarith)),
    H.toContGramSetup.log_R_tendsto.eventually_gt_atTop 0] with N hN1 hN2 hlog
  have hR := hRp N
  set Kf := freqSet d L K₀ (R N)
  have hsub := freqSet_subset_fullSet (d := d) hL (K₀ := K₀) (R := R N)
  -- the three ingredients
  have hDi' : gramDiag Kf (extReg a lam N) i.castSucc = gramDiag Kf a i := by simp [gramDiag, extReg]
  have hDβ' : gramDiag Kf (extReg a lam N) (Fin.last _) = ∑ k ∈ Kf, lam N k * lam N k := by
    simp [gramDiag, extReg, sq]
  have hH : |gramOn Kf (extReg a lam N) i.castSucc (Fin.last _)| ≤ B * R N ^ ((d : ℝ) / 2) := by
    rw [gramOn_apply']
    simp only [extReg, Fin.snoc_castSucc, Fin.snoc_last]
    have h1 : ∑ k ∈ Kf, |a k i * lam N k| ≤ ∑ k ∈ fullSet d L K₀ (R N),
        C₁ * (A + Mη) * R N ^ t * ‖freqPt L k‖ ^ (-((d : ℝ) / 2 + t)) := by
      refine (Finset.sum_le_sum fun k hk => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
      have hkf := hsub hk
      have hkK : K₀ ≤ ‖freqPt L k‖ := ((mem_fullSet hL).1 hkf).1
      have hk0 : 0 < ‖freqPt L k‖ := lt_of_lt_of_le hK hkK
      rw [abs_mul, neg_add, Real.rpow_add hk0, ← hi]
      calc |a k i| * |lam N k| ≤ (C₁ * ‖freqPt L k‖ ^ (-γ i)) * ((A + Mη) * (‖freqPt L k‖ ^ (-t) * R N ^ t)) :=
            mul_le_mul (hC₁ k hkK i) (hlamb N k hkf) (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have h2 := hC₃ a₀ ha₀ (R N) hR.le (fullSet d L K₀ (R N))
      fun m hm => ⟨freqPt_ne_zero_of_mem hL hK hm, ((mem_fullSet hL).1 hm).2⟩
    have hpos : 0 < a₀ ^ d := by positivity
    have h3 : ∑ k ∈ fullSet d L K₀ (R N), ‖freqPt L k‖ ^ (-((d : ℝ) / 2 + t)) ≤
        (a₀ ^ d)⁻¹ * C₃ * R N ^ ((d : ℝ) - ((d : ℝ) / 2 + t)) := by
      rw [mul_assoc, le_inv_mul_iff₀ hpos]; exact h2
    refine (Finset.abs_sum_le_sum_abs _ _).trans (h1.trans ?_)
    rw [← Finset.mul_sum]
    have e : R N ^ t * R N ^ ((d : ℝ) - ((d : ℝ) / 2 + t)) = R N ^ ((d : ℝ) / 2) := by
      rw [← Real.rpow_add hR]; congr 1; ring
    calc C₁ * (A + Mη) * R N ^ t * ∑ k ∈ fullSet d L K₀ (R N), ‖freqPt L k‖ ^ (-((d : ℝ) / 2 + t))
        ≤ C₁ * (A + Mη) * R N ^ t * ((a₀ ^ d)⁻¹ * C₃ * R N ^ ((d : ℝ) - ((d : ℝ) / 2 + t))) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = B * (R N ^ t * R N ^ ((d : ℝ) - ((d : ℝ) / 2 + t))) := by simp only [B]; ring
      _ = _ := by rw [e]
  have hsqi : √ci * √(Real.log (R N)) ≤ √(gramDiag Kf (extReg a lam N) i.castSucc) := by
    rw [hDi', ← Real.sqrt_mul hci.le]; exact Real.sqrt_le_sqrt hN1
  have hsqβ : √(P / 2) * R N ^ ((d : ℝ) / 2) ≤ √(gramDiag Kf (extReg a lam N) (Fin.last _)) := by
    rw [hDβ']
    have hRd : (R N)⁻¹ ^ ((d : ℝ) - (0 + 0)) * R N ^ (d : ℝ) = 1 := by
      rw [Real.inv_rpow hR.le, show (d : ℝ) - (0 + 0) = d by ring, inv_mul_cancel₀ (Real.rpow_pos_of_pos hR _).ne']
    have hlow : P / 2 * R N ^ (d : ℝ) ≤ ∑ k ∈ Kf, lam N k * lam N k := by
      have := mul_le_mul_of_nonneg_right hN2.le (Real.rpow_pos_of_pos hR (d : ℝ)).le
      calc P / 2 * R N ^ (d : ℝ) ≤ (R N)⁻¹ ^ ((d : ℝ) - (0 + 0)) * (∑ k ∈ Kf, lam N k * lam N k) *
            R N ^ (d : ℝ) := this
        _ = (∑ k ∈ Kf, lam N k * lam N k) * ((R N)⁻¹ ^ ((d : ℝ) - (0 + 0)) * R N ^ (d : ℝ)) := by ring
        _ = _ := by rw [hRd, mul_one]
    have e : √(P / 2 * R N ^ (d : ℝ)) = √(P / 2) * R N ^ ((d : ℝ) / 2) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow (R N ^ (d : ℝ)),
        ← Real.rpow_mul hR.le]; congr 2; ring
    rw [← e]; exact Real.sqrt_le_sqrt hlow
  have hden : 0 < √ci * √(Real.log (R N)) * (√(P / 2) * R N ^ ((d : ℝ) / 2)) := by
    have := Real.rpow_pos_of_pos hR ((d : ℝ) / 2)
    have := Real.sqrt_pos.2 hlog
    have := Real.sqrt_pos.2 hci
    have := Real.sqrt_pos.2 (half_pos hP)
    positivity
  rw [Real.norm_eq_abs, normGram_apply', abs_div, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  calc |gramOn Kf (extReg a lam N) i.castSucc (Fin.last _)| /
        (√(gramDiag Kf (extReg a lam N) i.castSucc) * √(gramDiag Kf (extReg a lam N) (Fin.last _)))
      ≤ B * R N ^ ((d : ℝ) / 2) / (√ci * √(Real.log (R N)) * (√(P / 2) * R N ^ ((d : ℝ) / 2))) :=
        div_le_div₀ (by positivity) hH hden (mul_le_mul hsqi hsqβ (by positivity) (Real.sqrt_nonneg _))
    _ = K / √(Real.log (R N)) := by
        have := Real.rpow_pos_of_pos hR ((d : ℝ) / 2)
        have := Real.sqrt_pos.2 hlog
        have := Real.sqrt_pos.2 hci
        have := Real.sqrt_pos.2 (half_pos hP)
        simp only [K]; field_simp

/-- **Step (e), "Gram matrix"**: `H̃^e_N → G_e`. -/
theorem normGram_tendsto :
    Tendsto (fun N => normGram (freqSet d L K₀ (R N)) (extReg a lam N)) atTop (𝓝 (extG e γ ℓ₀)) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  by_cases hb : bdE (d := d) γ i ∨ bdE (d := d) γ j
  swap
  · push Not at hb; exact H.entry_interior hb.1 hb.2
  rw [H.extG_boundary hb]
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => exact absurd hb (by simp)
    | cast j =>
      have hj : γ j = (d : ℝ) / 2 := by simpa using hb
      rw [if_neg (Fin.castSucc_lt_last j).ne']
      exact (H.offdiag_bd_last hj).congr fun N => normGram_symm' _ _ _ _
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      have hi : γ i = (d : ℝ) / 2 := by simpa using hb
      rw [if_neg (Fin.castSucc_lt_last i).ne]
      exact H.offdiag_bd_last hi
    | cast j =>
      have hb' : γ i = (d : ℝ) / 2 ∨ γ j = (d : ℝ) / 2 := by simpa using hb
      have h : Tendsto (fun N => normGram (freqSet d L K₀ (R N)) a i j) atTop (𝓝 (contG e γ i j)) :=
        tendsto_pi_nhds.1 (tendsto_pi_nhds.1 H.toContGramSetup.normGram_tendsto i) j
      have hG : contG e γ i j = if i = j then 1 else 0 := by simp only [contG, hb', if_true]
      rw [hG] at h
      simp only [Fin.castSucc_inj]
      exact h.congr fun N => (normGram_extReg_castSucc N _ i j).symm

end ExtGramSetup

end Microergodic
