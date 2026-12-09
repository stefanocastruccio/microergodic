import Mathlib
import Microergodic.Theorem3.PaperModelCLT

/-!
# The gradient bound of (C1) from Lemma `lem:smooth`
(paper: Lemma `lem:smooth` ("`|∇_k v_g(k)| ≤ C|k|^{-s-1}`") and the proof of Theorem `thm:clt`, (C1),
`(eq:uw)`)

`BasisRegular`: each basis function splits as `b_j = g₁ + g₂` with `g₁ ∈ C²`, bounded, `|∇g₁| ≲ (1+|ω|)^{-2β-γ_j-1}`,
`|∇²g₁| ≲ (1+|ω|)^{-2β-γ_j-2}`, and `g₂` bounded, measurable, compactly supported (the paper's symbol bounds
`|∂^a b_j| ≤ C|ω|^{-2β-γ_j-|a|}`, `|ω| ≥ 1`, `|a| ≤ 2`, after the smooth cutoff of the proof of Lemma `lem:smooth`;
they follow from Assumption `ass:C` with `e_i ∈ C²`, while `AssC` as formalized only asks `e_i` continuous).

* `ContModelPaper.B_grad`: `B_j` is differentiable with `|∇B_j(κ)| ≤ K(1+|κ|)^{-2β-γ_j-1}` (`lem_smooth`);
* `ContModelPaper.B_bracket`: `|B_j(κ)| ≤ K(1+|κ|)^{-2β-γ_j}`;
* `ContModelPaper.gradFact`: the gradient bound of (C1) on the lattice (`ContGradFact`), by the mean value theorem on
  `B_j` and `B_0` and `a_j = B_j/B_0`;
* `thm_clt_full`, `cor_matern_full`: Theorem `thm:clt` and Corollary `cor:matern` with no analytic hypotheses.
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean Metric
open scoped Real Topology

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d J : ℕ}

/-- **Regularity of the basis** (symbol bounds of order `2β + γ_j`, in the cutoff form of `lem_smooth`). -/
def BasisRegular (D : ContDesign d J) (β : ℝ) (γ : Fin (J + 1) → ℝ) : Prop :=
  ∀ j, ∃ g₁ g₂ : Freq d → ℝ, ∃ C₀ C₁ C₂ B R : ℝ, D.b j = g₁ + g₂ ∧ ContDiff ℝ 2 g₁ ∧
    (∀ ω, |g₁ ω| ≤ C₀) ∧ (∀ ω, ‖fderiv ℝ g₁ ω‖ ≤ C₁ * (1 + ‖ω‖) ^ (-(2 * β + γ j + 1))) ∧
    (∀ ω, ‖fderiv ℝ (fderiv ℝ g₁) ω‖ ≤ C₂ * (1 + ‖ω‖) ^ (-(2 * β + γ j + 2))) ∧
    AEStronglyMeasurable g₂ ∧ (∀ ω, |g₂ ω| ≤ B) ∧ (∀ ω, R < ‖ω‖ → g₂ ω = 0)

/-- **Mean value theorem with a decaying gradient bound**: if `|∇F(κ)| ≤ K(1+|κ|)^{-s}`, then
`|F(k) - F(ℓ)| ≤ K 2^s (1+|k|)^{-s}|k-ℓ|` for `|k-ℓ| ≤ |k|/2`. -/
lemma abs_sub_le_of_grad {F : Freq d → ℝ} {K s : ℝ} (hs : 0 ≤ s)
    (hF : ∀ κ, ∃ D : Freq d →L[ℝ] ℝ, HasFDerivAt F D κ ∧ ‖D‖ ≤ K * (1 + ‖κ‖) ^ (-s))
    {k l : Freq d} (hkl : ‖k - l‖ ≤ ‖k‖ / 2) :
    |F k - F l| ≤ K * 2 ^ s * (1 + ‖k‖) ^ (-s) * ‖k - l‖ := by
  choose D hD hDb using hF
  set S := closedBall k (‖k‖ / 2)
  have hbound : ∀ z ∈ S, ‖D z‖ ≤ K * 2 ^ s * (1 + ‖k‖) ^ (-s) := by
    intro z hz
    have hz' : ‖z - k‖ ≤ ‖k‖ / 2 := by rw [← dist_eq_norm]; exact hz
    have hzk : ‖k‖ / 2 ≤ ‖z‖ := by
      have := norm_sub_norm_le k z
      rw [← norm_neg, neg_sub] at hz'
      linarith [norm_sub_rev k z]
    have hK : 0 ≤ K := by
      have h := (norm_nonneg _).trans (hDb z)
      exact nonneg_of_mul_nonneg_left h (Real.rpow_pos_of_pos (by positivity) _)
    have h1 : (1 + ‖z‖) ^ (-s) ≤ ((1 + ‖k‖) / 2) ^ (-s) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    have h2 : ((1 + ‖k‖) / 2) ^ (-s) = 2 ^ s * (1 + ‖k‖) ^ (-s) := by
      rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      field_simp
    calc ‖D z‖ ≤ K * (1 + ‖z‖) ^ (-s) := hDb z
      _ ≤ K * (2 ^ s * (1 + ‖k‖) ^ (-s)) := mul_le_mul_of_nonneg_left (h1.trans h2.le) hK
      _ = _ := by ring
  have hmvt := (convex_closedBall k (‖k‖ / 2)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := F) (f' := D) (fun z _ => (hD z).hasFDerivWithinAt) hbound
    (mem_closedBall.2 (by rw [dist_comm, dist_eq_norm]; exact hkl))
    (mem_closedBall_self (by positivity))
  rw [← Real.norm_eq_abs]
  simpa [norm_sub_rev] using hmvt

namespace ContModelPaper

variable {D : ContDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : ContModelPaper D f μ e β γ γR)
include M

/-- `|∇B_j(κ)| ≤ K(1+|κ|)^{-2β-γ_j-1}` (Lemma `lem:smooth`, gradient part). -/
theorem B_grad (H : BasisRegular D β γ) (j : Fin (J + 1)) :
    ∃ K, ∀ κ, ∃ Dκ : Freq d →L[ℝ] ℝ, HasFDerivAt (fun κ => locVar (D.b j) D.A κ) Dκ κ ∧
      ‖Dκ‖ ≤ K * (1 + ‖κ‖) ^ (-(2 * β + γ j + 1)) := by
  obtain ⟨g₁, g₂, C₀, C₁, C₂, B, R, hb, hg₁, h0, h1, h2, hg₂m, hB, hR⟩ := H j
  obtain ⟨hW1, hWd, hWd', hWe⟩ := taperWindow_props M.chiC_smooth M.chiC_compact
  have hs : 0 ≤ (2 * β + γ j) + 1 := by linarith [M.beta_pos, M.gamma_nonneg j]
  obtain ⟨-, K, hK⟩ := lem_smooth (s := 2 * β + γ j) hs hg₁ h0 (by simpa [add_assoc] using h1)
    (by simpa [add_assoc] using h2) hg₂m hB hR hW1 hWd hWd' hWe
  have heq : (fun κ => locVar (D.b j) D.A κ) =
      smoothed (fun ω => g₁ ω + g₂ ω) (fun η => ‖paperFT (fun t => (D.χ t : ℂ)) η‖ ^ 2) := by
    funext κ
    rw [smoothed_eq_shift, locVar, hb]; rfl
  refine ⟨K, fun κ => ?_⟩
  obtain ⟨Dκ, hDκ, hn⟩ := hK κ
  exact ⟨Dκ, heq ▸ hDκ, by simpa [add_assoc] using hn⟩
/-- `|B_j(κ)| ≤ K(1+|κ|)^{-2β-γ_j}`. -/
theorem B_bracket (j : Fin (J + 1)) : ∃ K, ∀ κ : Freq d,
    |locVar (D.b j) D.A κ| ≤ K * (1 + ‖κ‖) ^ (-(2 * β + γ j)) := by
  obtain ⟨T, hT1, hT0, K, hK⟩ := M.B_decomp
  obtain ⟨Me, hMe0, hMe⟩ := M.e_bound
  have hs : ∀ i, 0 ≤ 2 * β + γ i := fun i => by linarith [M.beta_pos, M.gamma_nonneg i]
  choose Kp hKp using fun i => locVar_abs_le_bracket M.A_rapid M.A_cont (M.jetCut_meas i (2 * β + γ i))
    (hs i) (fun ω => (abs_jetCut_le (hs i) hMe0 (hMe i) ω).1)
  refine ⟨|K| + ∑ i, |T j i| * |Kp i|, fun κ => ?_⟩
  have hx : 1 ≤ 1 + ‖κ‖ := by linarith [norm_nonneg κ]
  have hp : 0 ≤ (1 + ‖κ‖) ^ (-(2 * β + γ j)) := Real.rpow_nonneg (by positivity) _
  have hrem : |K| * (1 + ‖κ‖) ^ (-(2 * β + γR)) ≤ |K| * (1 + ‖κ‖) ^ (-(2 * β + γ j)) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx
      (by linarith [M.gamma_le j, M.gammaR])) (abs_nonneg _)
  have hterm : ∀ i, |T j i * locVar (jetCut (e i) (2 * β + γ i)) D.A κ| ≤
      |T j i| * |Kp i| * (1 + ‖κ‖) ^ (-(2 * β + γ j)) := by
    intro i
    by_cases hij : i < j
    · rw [hT0 i j hij, zero_mul, abs_zero]; positivity
    · have hle : γ j ≤ γ i := M.gamma_mono.monotone (not_lt.1 hij)
      rw [abs_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((hKp i κ).trans ?_) (abs_nonneg _)
      exact mul_le_mul (le_abs_self _) (Real.rpow_le_rpow_of_exponent_le hx (by linarith))
        (Real.rpow_nonneg (by positivity) _) (abs_nonneg _)
  have h1 := hK j κ
  have h2 : |∑ i, T j i * locVar (jetCut (e i) (2 * β + γ i)) D.A κ| ≤
      (∑ i, |T j i| * |Kp i|) * (1 + ‖κ‖) ^ (-(2 * β + γ j)) := by
    rw [Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hterm i)
  have h3 := abs_sub_abs_le_abs_sub (locVar (D.b j) D.A κ) (∑ i, T j i * locVar (jetCut (e i) (2 * β + γ i)) D.A κ)
  have h4 : K * (1 + ‖κ‖) ^ (-(2 * β + γR)) ≤ |K| * (1 + ‖κ‖) ^ (-(2 * β + γR)) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (by positivity) _)
  nlinarith
/-- **The gradient bound of (C1)** on the lattice. -/
theorem gradFact (H : BasisRegular D β γ) : ContGradFact D γ := by
  obtain ⟨c, hc, hB0⟩ := M.B0_lower
  set a₀ := 2 * π / D.L
  choose Kg hKg using fun j => M.B_grad H j
  choose Kb hKb using M.B_bracket
  -- the constant
  set Cj : Fin (J + 1) → ℝ := fun j =>
    |Kg j| * 2 ^ (2 * β + γ j + 1) / c +
      |Kb j| * 2 ^ (2 * β + γ j) * (|Kg 0| * 2 ^ (2 * β + γ 0 + 1)) * 2 ^ (2 * β) / c ^ 2
  refine ⟨(∑ j, Cj j) * (1 + 1 / D.K₀), fun k l hk hl hkl j => ?_⟩
  set κ := freqPt D.L k
  set lv := freqPt D.L l
  have hkl' : ‖κ - lv‖ ≤ ‖κ‖ / 2 := by
    simp only [κ, lv, freqPt_sub']; exact hkl
  have hκ0 : 0 < ‖κ‖ := lt_of_lt_of_le M.K0_pos hk
  set x := 1 + ‖κ‖
  have hx : 1 ≤ x := by simp only [x]; linarith
  have hx0 : 0 < x := by linarith
  set r := ‖κ - lv‖
  have hr0 : 0 ≤ r := norm_nonneg _
  set s := 2 * β + γ j
  have hs0 : 0 ≤ s := by linarith [M.beta_pos, M.gamma_nonneg j]
  have hγ0 : γ 0 = 0 := M.gamma_zero
  -- bounds
  have hdj := abs_sub_le_of_grad (by linarith : 0 ≤ s + 1) (by simpa [s] using hKg j) hkl'
  have hd0 := abs_sub_le_of_grad (by linarith [M.beta_pos] : 0 ≤ 2 * β + γ 0 + 1) (hKg 0) hkl'
  rw [hγ0, add_zero] at hd0
  have hBk : c * x ^ (-(2 * β)) ≤ D.B0 k := hB0 κ
  have hlx : (1 + ‖lv‖) ≤ 2 * x := by
    have := norm_sub_norm_le lv κ; rw [norm_sub_rev] at this; simp only [x]; linarith
  have hlx' : x / 2 ≤ 1 + ‖lv‖ := by
    have := norm_sub_norm_le κ lv; simp only [x]; linarith
  have hBl : c * (2 ^ (2 * β))⁻¹ * x ^ (-(2 * β)) ≤ D.B0 l := by
    refine le_trans ?_ (hB0 lv)
    have : (2 * x) ^ (-(2 * β)) ≤ (1 + ‖lv‖) ^ (-(2 * β)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hlx (by linarith [M.beta_pos])
    rw [Real.mul_rpow (by norm_num) hx0.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at this
    calc c * (2 ^ (2 * β))⁻¹ * x ^ (-(2 * β)) = c * ((2 ^ (2 * β))⁻¹ * x ^ (-(2 * β))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this hc.le
  have hBjl : |D.B j l| ≤ |Kb j| * 2 ^ s * x ^ (-s) := by
    refine (hKb j lv).trans ?_
    have : (1 + ‖lv‖) ^ (-s) ≤ (x / 2) ^ (-s) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hlx' (by linarith)
    rw [Real.div_rpow hx0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at this
    calc Kb j * (1 + ‖lv‖) ^ (-s) ≤ |Kb j| * (x ^ (-s) / (2 ^ s)⁻¹) :=
          mul_le_mul (le_abs_self _) this (Real.rpow_nonneg (by positivity) _) (abs_nonneg _)
      _ = _ := by field_simp
  have hB0k := M.B0_pos k
  have hB0l := M.B0_pos l
  -- the quotient
  have hsplit : D.a k j - D.a l j = (D.B j k - D.B j l) / D.B0 k +
      D.B j l * (D.B0 l - D.B0 k) / (D.B0 k * D.B0 l) := by
    have h1 : D.B 0 k ≠ 0 := hB0k.ne'
    have h2 : D.B 0 l ≠ 0 := hB0l.ne'
    simp only [ContDesign.a, ContDesign.B0]; field_simp; ring
  have hpow : ∀ a b : ℝ, x ^ a * x ^ b = x ^ (a + b) := fun a b => (Real.rpow_add hx0 a b).symm
  have t1 : |D.B j k - D.B j l| / D.B0 k ≤ |Kg j| * 2 ^ (s + 1) / c * (x ^ (-(γ j + 1)) * r) := by
    rw [div_le_iff₀ hB0k]
    have hd : |D.B j k - D.B j l| ≤ |Kg j| * 2 ^ (s + 1) * x ^ (-(s + 1)) * r := by
      refine hdj.trans ?_
      gcongr; exact le_abs_self _
    refine hd.trans ?_
    calc |Kg j| * 2 ^ (s + 1) * x ^ (-(s + 1)) * r
        = |Kg j| * 2 ^ (s + 1) / c * (x ^ (-(γ j + 1)) * r) * (c * x ^ (-(2 * β))) := by
          have : x ^ (-(s + 1)) = x ^ (-(γ j + 1)) * x ^ (-(2 * β)) := by rw [hpow]; congr 1; simp only [s]; ring
          rw [this]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hBk (by positivity)
  have t2 : |D.B j l * (D.B0 l - D.B0 k) / (D.B0 k * D.B0 l)| ≤
      |Kb j| * 2 ^ s * (|Kg 0| * 2 ^ (2 * β + γ 0 + 1)) * 2 ^ (2 * β) / c ^ 2 * (x ^ (-(γ j + 1)) * r) := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos hB0k hB0l), div_le_iff₀ (mul_pos hB0k hB0l)]
    have hd : |D.B0 l - D.B0 k| ≤ |Kg 0| * 2 ^ (2 * β + γ 0 + 1) * x ^ (-(2 * β + 1)) * r := by
      rw [abs_sub_comm]; refine hd0.trans ?_
      simp only [ContDesign.B0, ContDesign.B, hγ0, add_zero]
      gcongr; exact le_abs_self _
    have hprod : (c * x ^ (-(2 * β))) * (c * (2 ^ (2 * β))⁻¹ * x ^ (-(2 * β))) ≤ D.B0 k * D.B0 l :=
      mul_le_mul hBk hBl (by positivity) hB0k.le
    calc |D.B j l| * |D.B0 l - D.B0 k|
        ≤ (|Kb j| * 2 ^ s * x ^ (-s)) * (|Kg 0| * 2 ^ (2 * β + γ 0 + 1) * x ^ (-(2 * β + 1)) * r) :=
          mul_le_mul hBjl hd (abs_nonneg _) (by positivity)
      _ = |Kb j| * 2 ^ s * (|Kg 0| * 2 ^ (2 * β + γ 0 + 1)) * 2 ^ (2 * β) / c ^ 2 * (x ^ (-(γ j + 1)) * r) *
            ((c * x ^ (-(2 * β))) * (c * (2 ^ (2 * β))⁻¹ * x ^ (-(2 * β)))) := by
          have e1 : x ^ (-s) * x ^ (-(2 * β + 1)) = x ^ (-(γ j + 1)) * (x ^ (-(2 * β)) * x ^ (-(2 * β))) := by
            rw [hpow, hpow, hpow]; congr 1; simp only [s]; ring
          have h2 : (0 : ℝ) < 2 ^ (2 * β) := by positivity
          rw [show |Kb j| * 2 ^ s * x ^ (-s) * (|Kg 0| * 2 ^ (2 * β + γ 0 + 1) * x ^ (-(2 * β + 1)) * r) =
            |Kb j| * 2 ^ s * (|Kg 0| * 2 ^ (2 * β + γ 0 + 1)) * r * (x ^ (-s) * x ^ (-(2 * β + 1))) by ring, e1]
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hprod (by positivity)
  -- assemble
  have hfin : x ^ (-(γ j + 1)) ≤ (1 + 1 / D.K₀) * ((1 + ‖κ‖)⁻¹ * ‖κ‖ ^ (-γ j)) := by
    have e1 : x ^ (-(γ j + 1)) = x⁻¹ * x ^ (-γ j) := by
      rw [show -(γ j + 1) = -1 + -γ j by ring, Real.rpow_add hx0, Real.rpow_neg_one]
    rw [e1]
    have h1 : x ^ (-γ j) ≤ ‖κ‖ ^ (-γ j) :=
      Real.rpow_le_rpow_of_nonpos hκ0 (by simp only [x]; linarith) (by linarith [M.gamma_nonneg j])
    have h2 : 1 ≤ 1 + 1 / D.K₀ := by
      have : 0 < 1 / D.K₀ := by have := M.K0_pos; positivity
      linarith
    calc x⁻¹ * x ^ (-γ j) ≤ x⁻¹ * ‖κ‖ ^ (-γ j) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hx0.le)
      _ ≤ (1 + 1 / D.K₀) * (x⁻¹ * ‖κ‖ ^ (-γ j)) :=
          le_mul_of_one_le_left (by positivity) h2
  have hCj : Cj j ≤ ∑ j, Cj j := Finset.single_le_sum (f := Cj) (fun i _ => by positivity) (Finset.mem_univ j)
  have hrr : r = ‖latticePt d a₀ (k - l)‖ := by simp only [r, κ, lv, freqPt_sub']; rfl
  have hkk : ‖κ‖ = ‖latticePt d a₀ k‖ := rfl
  rw [hsplit, ← hrr, ← hkk]
  calc |(D.B j k - D.B j l) / D.B0 k + D.B j l * (D.B0 l - D.B0 k) / (D.B0 k * D.B0 l)|
      ≤ |D.B j k - D.B j l| / D.B0 k + |D.B j l * (D.B0 l - D.B0 k) / (D.B0 k * D.B0 l)| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_div, abs_of_pos hB0k]
    _ ≤ Cj j * (x ^ (-(γ j + 1)) * r) := by
        have := add_le_add t1 t2
        simp only [Cj, s] at this ⊢
        rw [add_mul]
        have e2 : (2 : ℝ) ^ (2 * β + γ j + 1) = 2 ^ (2 * β + γ j + 1) := rfl
        linarith
    _ ≤ (∑ j, Cj j) * ((1 + 1 / D.K₀) * ((1 + ‖κ‖)⁻¹ * ‖κ‖ ^ (-γ j)) * r) :=
        mul_le_mul hCj (mul_le_mul_of_nonneg_right hfin hr0) (by positivity) (by positivity)
    _ = _ := by simp only [x]; ring
end ContModelPaper

/-- **Theorem `thm:clt`** for the paper's model with a regular basis (`BasisRegular`), with no analytic hypotheses:
`G` is positive definite and `D_N^{1/2}(μ̂_N - μ) ⇒ N(0, μ₀² κ_χ G⁻¹)`. -/
theorem thm_clt_full (D : ContDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (e : Fin (J + 1) → Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ)
    (M : ContModelPaper D f μ e β γ γR) (H : BasisRegular D β γ)
    [IsFiniteMeasure (spectralMeasure volume f)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 1))}
    (hY : HasLaw Y (multivariateGaussian 0 ((μ 0 ^ 2 * D.kappa) • (contG e γ)⁻¹)) P') :
    (contG e γ).PosDef ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) D.a)
        (WithLp.toLp 2 (D.est (spectralMeasure volume f) N ω) - WithLp.toLp 2 μ))
      atTop Y (fun _ => gaussianField (spectralMeasure volume f)) P' :=
  thm_clt D f μ e β γ γR M (M.gradFact H) hY
/-- **Corollary `cor:matern`** for the paper's model with a regular basis, with no analytic hypotheses:
`√D_{N,11}(α̂² - α²) ⇒ N(0, κ_χ/β²)` and `D_{N,11} ≍ log R_N`. -/
theorem cor_matern_full {D : ContDesign 4 1} {f : Freq 4 → ℝ} {μ : Fin 2 → ℝ} {e : Fin 2 → Freq 4 → ℝ}
    {β : ℝ} {γ : Fin 2 → ℝ} {γR : ℝ} (M : ContModelPaper D f μ e β γ γR) (H : BasisRegular D β γ)
    [IsFiniteMeasure (spectralMeasure volume f)] (hγ1 : γ 1 = 2) {αb2 α2 : ℝ}
    (hμ1 : μ 1 = -μ 0 * β * (α2 - αb2))
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 (D.kappa / β ^ 2).toNNReal) P') :
    TendstoInDistribution
      (fun N ω => √(gramDiag (D.K N) D.a 1) *
        (αb2 - D.est (spectralMeasure volume f) N ω 1 / (β * D.est (spectralMeasure volume f) N ω 0) - α2))
      atTop Z (fun _ => gaussianField (spectralMeasure volume f)) P' ∧
    ∃ c > 0, ∃ C, ∀ᶠ N in atTop, c * Real.log (D.R N) ≤ gramDiag (D.K N) D.a 1 ∧
      gramDiag (D.K N) D.a 1 ≤ C * Real.log (D.R N) :=
  cor_matern M (M.gradFact H) hγ1 hμ1 hZ
end Microergodic
