import Mathlib
import Microergodic.Grid.Theorem5b
import Microergodic.Grid.LogRatioLipschitz

/-!
# The gradient bound `GridLamGrad` of Lemma `lem:gridlambda` from the model

Per `j`, with `X = |x_k|` and `c = 2log X`: `∂_βB^h_j + cB^h_j = B^h_{S_X} + B^h_{E⁰} + cB^h_{g₂}`, where
`b_j = g₁ + g₂` (`AssC2.exists_split`), `ℓ̃ = (1-η₀)ℓ_j(ω/|ω|)`, `S_X = g₁(ℓ̃ - 2logQ + 2log X)` (a symbol with a
logarithmic ratio weight, `grid_smoothed_lip_log`), and `E⁰ = ∂_βb_j - g₁(ℓ̃ - 2logQ) = O((1+|ω|)^{-2β-1})`.
The quotient rule with `B^h_0 ≍ |k|^{-2β}` and `reg_grad_one` for `c·a_j` give `GridLamGrad`.
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean Metric Set
open scoped Real Topology

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d J : ℕ}

/-- `0 ≤ log(1+r) - logQ(ω) ≤ 1/2`. -/
lemma logQ_near (ω : Freq d) : 0 ≤ Real.log (1 + ‖ω‖) - logQ ω ∧ Real.log (1 + ‖ω‖) - logQ ω ≤ 1 / 2 := by
  have hr := norm_nonneg ω
  set r := ‖ω‖
  have ha : 0 < 1 + r ^ 2 := by positivity
  have e : Real.log ((1 + r) ^ 2) = 2 * Real.log (1 + r) := by rw [Real.log_pow]; norm_num
  have h1 : Real.log (1 + r ^ 2) ≤ Real.log ((1 + r) ^ 2) := Real.log_le_log ha (by nlinarith)
  have h2 : Real.log ((1 + r) ^ 2) ≤ Real.log (2 * (1 + r ^ 2)) :=
    Real.log_le_log (by positivity) (by nlinarith [sq_nonneg (r - 1)])
  rw [Real.log_mul (by norm_num) ha.ne'] at h2
  have := Real.log_two_lt_d9
  simp only [logQ]
  constructor <;> linarith

/-- `0 ≤ logQ(ω) - log|ω| ≤ |ω|^{-2}/2` for `ω ≠ 0`. -/
lemma logQ_sub_log (ω : Freq d) (hω : 0 < ‖ω‖) :
    0 ≤ logQ ω - Real.log ‖ω‖ ∧ logQ ω - Real.log ‖ω‖ ≤ (‖ω‖ ^ 2)⁻¹ / 2 := by
  set r := ‖ω‖
  have hr2 : 0 < r ^ 2 := by positivity
  have e : Real.log (r ^ 2) = 2 * Real.log r := by rw [Real.log_pow]; norm_num
  have h1 : Real.log (r ^ 2) ≤ Real.log (1 + r ^ 2) := Real.log_le_log hr2 (by linarith)
  have h2 := Real.log_le_sub_one_of_pos (show 0 < (1 + r ^ 2) / r ^ 2 by positivity)
  rw [Real.log_div (by positivity) hr2.ne'] at h2
  have e2 : (1 + r ^ 2) / r ^ 2 - 1 = (r ^ 2)⁻¹ := by field_simp; ring
  simp only [logQ]
  constructor <;> linarith

/-- `0 ≤ logQ(ω) ≤ |ω|²/2`. -/
lemma logQ_le (ω : Freq d) : 0 ≤ logQ ω ∧ logQ ω ≤ ‖ω‖ ^ 2 / 2 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < 1 + ‖ω‖ ^ 2 by positivity)
  have h0 : 0 ≤ Real.log (1 + ‖ω‖ ^ 2) := Real.log_nonneg (by nlinarith [sq_nonneg ‖ω‖])
  simp only [logQ]; constructor <;> linarith

/-- `|ℓ̃ - 2logQ + 2log X| ≤ (C+2)(1 + |log((1+|ω|)/X)|)` for `|ℓ̃| ≤ C`. -/
lemma abs_V_le {v C X : ℝ} (hC : 0 ≤ C) (hv : |v| ≤ C) (hX : 0 < X) (ω : Freq d) :
    |v - 2 * logQ ω + 2 * Real.log X| ≤ (C + 2) * (1 + |Real.log ((1 + ‖ω‖) / X)|) := by
  obtain ⟨h1, h2⟩ := logQ_near ω
  have e : v - 2 * logQ ω + 2 * Real.log X =
      v - 2 * Real.log ((1 + ‖ω‖) / X) + 2 * (Real.log (1 + ‖ω‖) - logQ ω) := by
    rw [Real.log_div (by positivity) hX.ne']; ring
  rw [e]
  have hL := abs_nonneg (Real.log ((1 + ‖ω‖) / X))
  have a1 := abs_add_le (v - 2 * Real.log ((1 + ‖ω‖) / X)) (2 * (Real.log (1 + ‖ω‖) - logQ ω))
  have a2 := abs_sub v (2 * Real.log ((1 + ‖ω‖) / X))
  rw [abs_mul, abs_two] at a2
  rw [abs_of_nonneg (by linarith : 0 ≤ 2 * (Real.log (1 + ‖ω‖) - logQ ω))] at a1
  nlinarith

/-- **The log-weighted symbol** `S_X = g₁(ℓ̃ - 2logQ + 2log X)`: `C¹` with the bounds of `grid_smoothed_lip_log`. -/
lemma S_bounds {g l : Freq d → ℝ} (hg : ContDiff ℝ 2 g) (hl : ContDiff ℝ 2 l) {s C₀ C₁ Cℓ X : ℝ}
    (h0 : ∀ ω, |g ω| ≤ C₀ * (1 + ‖ω‖) ^ (-s)) (h1 : ∀ ω, ‖fderiv ℝ g ω‖ ≤ C₁ * (1 + ‖ω‖) ^ (-(s + 1)))
    (hCℓ : 0 ≤ Cℓ) (hl0 : ∀ ω, |l ω| ≤ Cℓ) (hl1 : ∀ ω, ‖fderiv ℝ l ω‖ ≤ Cℓ * (1 + ‖ω‖)⁻¹) (hX : 0 < X) :
    ContDiff ℝ 1 (fun ω => g ω * (l ω - 2 * logQ ω + 2 * Real.log X)) ∧
    (∀ ω, |g ω * (l ω - 2 * logQ ω + 2 * Real.log X)| ≤
      ((|C₀| + |C₁|) * (Cℓ + 4)) * (1 + ‖ω‖) ^ (-s) * (1 + |Real.log ((1 + ‖ω‖) / X)|)) ∧
    (∀ ω, ‖fderiv ℝ (fun ω => g ω * (l ω - 2 * logQ ω + 2 * Real.log X)) ω‖ ≤
      ((|C₀| + |C₁|) * (Cℓ + 4)) * (1 + ‖ω‖) ^ (-(s + 1)) * (1 + |Real.log ((1 + ‖ω‖) / X)|)) := by
  have hQ := contDiff_logQ (d := d)
  have hV : ContDiff ℝ 2 (fun ω => l ω - 2 * logQ ω + 2 * Real.log X) :=
    (hl.sub (contDiff_const.mul hQ)).add contDiff_const
  refine ⟨(hg.mul hV).of_le (by norm_num), fun ω => ?_, fun ω => ?_⟩
  · have hp : 0 < (1 + ‖ω‖) ^ (-s) := Real.rpow_pos_of_pos (by positivity) _
    have a := abs_V_le hCℓ (hl0 ω) hX ω
    have b : |g ω| ≤ |C₀| * (1 + ‖ω‖) ^ (-s) :=
      (h0 ω).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hp.le)
    have hL := abs_nonneg (Real.log ((1 + ‖ω‖) / X))
    rw [abs_mul]
    calc |g ω| * |l ω - 2 * logQ ω + 2 * Real.log X| ≤
        (|C₀| * (1 + ‖ω‖) ^ (-s)) * ((Cℓ + 2) * (1 + |Real.log ((1 + ‖ω‖) / X)|)) :=
          mul_le_mul b a (abs_nonneg _) (by positivity)
      _ ≤ _ := by
          have : |C₀| * (Cℓ + 2) ≤ (|C₀| + |C₁|) * (Cℓ + 4) := by
            nlinarith [abs_nonneg C₀, abs_nonneg C₁]
          have hq : 0 ≤ (1 + ‖ω‖) ^ (-s) * (1 + |Real.log ((1 + ‖ω‖) / X)|) := by positivity
          nlinarith
  · have dg : HasFDerivAt g (fderiv ℝ g ω) ω :=
      (hg.differentiable (by norm_num) ω).hasFDerivAt
    have dl : HasFDerivAt l (fderiv ℝ l ω) ω := (hl.differentiable (by norm_num) ω).hasFDerivAt
    have dQ : HasFDerivAt (logQ (d := d)) (fderiv ℝ logQ ω) ω :=
      (hQ.differentiable (by norm_num) ω).hasFDerivAt
    have dV : HasFDerivAt (fun ω => l ω - 2 * logQ ω + 2 * Real.log X)
        (fderiv ℝ l ω - (2 : ℝ) • fderiv ℝ logQ ω) ω :=
      (dl.sub (dQ.const_mul 2)).add_const _
    have dS : HasFDerivAt (fun ω => g ω * (l ω - 2 * logQ ω + 2 * Real.log X))
        (g ω • (fderiv ℝ l ω - (2 : ℝ) • fderiv ℝ logQ ω) +
          (l ω - 2 * logQ ω + 2 * Real.log X) • fderiv ℝ g ω) ω := dg.mul dV
    rw [dS.fderiv]
    set p := 1 + ‖ω‖ with hpdef
    have hp0 : 0 < p := by positivity
    have hps : 0 < p ^ (-s) := Real.rpow_pos_of_pos hp0 _
    have hps1 : p ^ (-(s + 1)) = p ^ (-s) * p⁻¹ := by
      rw [show -(s + 1) = -s + -1 by ring, Real.rpow_add hp0, Real.rpow_neg_one]
    set L := |Real.log (p / X)|
    have hL : 0 ≤ L := abs_nonneg _
    have a := abs_V_le hCℓ (hl0 ω) hX ω
    have b : |g ω| ≤ |C₀| * p ^ (-s) :=
      (h0 ω).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hps.le)
    have c1 : ‖fderiv ℝ g ω‖ ≤ |C₁| * (p ^ (-s) * p⁻¹) := by
      rw [← hps1]; exact (h1 ω).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    have c2 : ‖fderiv ℝ l ω - (2 : ℝ) • fderiv ℝ logQ ω‖ ≤ (Cℓ + 4) * p⁻¹ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_two]
      have := norm_fderiv_logQ_le ω
      have := hl1 ω
      linarith
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hps1]
    have hpi : 0 < p⁻¹ := inv_pos.2 hp0
    have t1 : |g ω| * ‖fderiv ℝ l ω - (2 : ℝ) • fderiv ℝ logQ ω‖ ≤ (|C₀| * p ^ (-s)) * ((Cℓ + 4) * p⁻¹) :=
      mul_le_mul b c2 (norm_nonneg _) (by positivity)
    have t2 : |l ω - 2 * logQ ω + 2 * Real.log X| * ‖fderiv ℝ g ω‖ ≤
        ((Cℓ + 2) * (1 + L)) * (|C₁| * (p ^ (-s) * p⁻¹)) :=
      mul_le_mul a c1 (norm_nonneg _) (by positivity)
    have hq : 0 ≤ p ^ (-s) * p⁻¹ := by positivity
    have u1 : (|C₀| * p ^ (-s)) * ((Cℓ + 4) * p⁻¹) ≤ (|C₀| * (Cℓ + 4)) * (p ^ (-s) * p⁻¹) * (1 + L) := by
      have : 0 ≤ |C₀| * (Cℓ + 4) * (p ^ (-s) * p⁻¹) := by positivity
      nlinarith
    have u2 : ((Cℓ + 2) * (1 + L)) * (|C₁| * (p ^ (-s) * p⁻¹)) ≤
        (|C₁| * (Cℓ + 4)) * (p ^ (-s) * p⁻¹) * (1 + L) := by
      have : 0 ≤ |C₁| * (p ^ (-s) * p⁻¹) * (1 + L) := by positivity
      nlinarith
    nlinarith

/-- `Z^{-r} ≤ 2^r X^{-r}` for `X/2 ≤ Z`. -/
lemma rpow_half_le {X Z r : ℝ} (hX : 0 < X) (hZ : X / 2 ≤ Z) (hr : 0 ≤ r) : Z ^ (-r) ≤ 2 ^ r * X ^ (-r) := by
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) hZ (by linarith)).trans (le_of_eq ?_)
  rw [Real.div_rpow hX.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), div_eq_mul_inv, inv_inv,
    mul_comm]

namespace GridModelD

variable {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ}
  {𝓑 : Set ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : GridModelD D f μ bF eF ℓ 𝓑 β γ γR)
include M

/-- The cut-off direction function `ℓ̃ = (1-η₀)ℓ_j(ω/|ω|)`. -/
lemma ellT (j : Fin (J + 1)) : ∃ Cℓ, 0 ≤ Cℓ ∧ ContDiff ℝ 2 (cutoffTerm (eHom (ℓ β j)) 0) ∧
    (∀ ω, |cutoffTerm (eHom (ℓ β j)) 0 ω| ≤ Cℓ) ∧
    (∀ ω, ‖fderiv ℝ (cutoffTerm (eHom (ℓ β j)) 0) ω‖ ≤ Cℓ * (1 + ‖ω‖)⁻¹) ∧
    ∀ ω : Freq d, 1 / 2 < ‖ω‖ → cutoffTerm (eHom (ℓ β j)) 0 ω = ℓ β j (‖ω‖⁻¹ • ω) := by
  obtain ⟨h1, h2, h3⟩ := symbolBounds_cutoffTerm (g := eHom (ℓ β j)) (a := 0)
    (fun t ht x => eHom_smul _ ht x) (M.assD.ell_C2 β M.assD.mem j) le_rfl
  have hS := SymbK.of_symbolBounds h1 h2
  obtain ⟨A, hA⟩ := hS.bdd le_rfl
  obtain ⟨B, hB⟩ := hS.fderiv_bound
  refine ⟨|A| + |B|, by positivity, hS.1, fun ω => (hA ω).trans (by linarith [le_abs_self A, abs_nonneg B]),
    fun ω => ?_, fun ω hω => ?_⟩
  · have := hB ω
    rw [zero_add, Real.rpow_neg_one] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self B, abs_nonneg A]) (by positivity))
  · rw [h3 ω hω]; simp [eHom]

/-- **`E⁰ = ∂_βb_j - g₁(ℓ̃ - 2logQ) = O((1+|ω|)^{-2β-1})`.** -/
lemma E_decay (j : Fin (J + 1)) {g₁ g₂ l : Freq d → ℝ} (hb : D.b j = g₁ + g₂) (hg₁ : SymbK g₁ (2 * β + γ j))
    (h2 : ∀ ω, 2 < ‖ω‖ → g₂ ω = 0) {Cℓ : ℝ} (_hCℓ : 0 ≤ Cℓ) (hl0 : ∀ ω, |l ω| ≤ Cℓ)
    (hl : ∀ ω : Freq d, 1 / 2 < ‖ω‖ → l ω = ℓ β j (‖ω‖⁻¹ • ω)) :
    ∃ A, ∀ ω, |dbF bF 1 β j ω - g₁ ω * (l ω - 2 * logQ ω)| ≤ A * (1 + ‖ω‖) ^ (-(2 * β + 1)) := by
  have hβ := M.P.two_beta
  have hγ := M.P.gamma_nonneg j
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  set s := 2 * β + γ j with hs
  obtain ⟨Cd, hCd⟩ := M.assD.deriv_bdd {β} (Set.singleton_subset_iff.2 M.assD.mem) isCompact_singleton
  obtain ⟨Ce, hCe⟩ := M.assD.log_deriv {β} (Set.singleton_subset_iff.2 M.assD.mem) isCompact_singleton
  obtain ⟨C₀, hC₀⟩ := hg₁.2 0 (by norm_num)
  have h0 : ∀ ω, |g₁ ω| ≤ |C₀| * (1 + ‖ω‖) ^ (-s) := fun ω => by
    have := hC₀ ω
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Nat.cast_zero, add_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have h0' : ∀ ω, |g₁ ω| ≤ |C₀| := fun ω => (h0 ω).trans (by
    have : (1 + ‖ω‖) ^ (-s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω])
      (by linarith)
    nlinarith [abs_nonneg C₀])
  have hD : ∀ ω, |dbF bF 1 β j ω| ≤ Cd := fun ω => hCd 1 (by norm_num) β rfl j ω
  set Ms := Cd + |C₀| * (Cℓ + 4)
  set Ct := |Ce| + |C₀|
  -- small frequencies
  have hsmall : ∀ ω : Freq d, ‖ω‖ ≤ 2 → |dbF bF 1 β j ω - g₁ ω * (l ω - 2 * logQ ω)| ≤ Ms := by
    intro ω hω
    obtain ⟨q0, q1⟩ := logQ_le ω
    have hn := norm_nonneg ω
    have hv : |l ω - 2 * logQ ω| ≤ Cℓ + 4 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_two, abs_of_nonneg q0]
      nlinarith [hl0 ω]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have := mul_le_mul (h0' ω) hv (abs_nonneg _) (abs_nonneg _)
    linarith [hD ω]
  -- the tail
  have htail : ∀ ω : Freq d, 2 < ‖ω‖ →
      |dbF bF 1 β j ω - g₁ ω * (l ω - 2 * logQ ω)| ≤ Ct * ‖ω‖ ^ (-(2 * β + 1)) := by
    intro ω hω
    set r := ‖ω‖
    have hr1 : 1 ≤ r := by linarith
    have hr0 : 0 < r := by linarith
    have hbj : bF β j ω = g₁ ω := by rw [M.compat, hb, Pi.add_apply, h2 ω hω, add_zero]
    have hlω := hl ω (by linarith)
    have hE : dbF bF 1 β j ω - g₁ ω * (l ω - 2 * logQ ω) =
        ejOne bF ℓ β j ω + 2 * (logQ ω - Real.log r) * g₁ ω := by
      simp only [ejOne, dbF, iteratedDeriv_one, hbj, hlω]; ring
    rw [hE]
    have e1 := hCe β rfl j 0 (by norm_num) ω hr1
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Nat.cast_zero, sub_zero] at e1
    have hlog : 1 + Real.log r ≤ r := by linarith [Real.log_le_sub_one_of_pos hr0]
    have p1 : r ^ (-s - 2) ≤ r ^ (-(2 * β + 2)) := Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
    have p2 : r ^ (-(2 * β + 2)) * r = r ^ (-(2 * β + 1)) := by
      rw [← Real.rpow_add_one hr0.ne']; ring_nf
    have p3 : (r ^ 2)⁻¹ * r ^ (-(2 * β)) ≤ r ^ (-(2 * β + 1)) := by
      have : (r ^ 2)⁻¹ * r ^ (-(2 * β)) = r ^ (-(2 * β + 2)) := by
        rw [show -(2 * β + 2) = -(2 * β) + -2 by ring, Real.rpow_add hr0, Real.rpow_neg hr0.le (2 : ℝ),
          Real.rpow_two]; ring
      rw [this]; exact Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
    have p4 : (1 + r) ^ (-s) ≤ r ^ (-(2 * β)) :=
      (Real.rpow_le_rpow_of_nonpos hr0 (by linarith) (by linarith)).trans
        (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith))
    have t1 : |ejOne bF ℓ β j ω| ≤ |Ce| * r ^ (-(2 * β + 1)) := by
      refine e1.trans ?_
      rw [← p2]
      have hP : 0 ≤ r ^ (-s - 2) := by positivity
      have hl0' : 0 ≤ 1 + Real.log r := by linarith [Real.log_nonneg hr1]
      calc Ce * r ^ (-s - 2) * (1 + Real.log r) ≤ |Ce| * r ^ (-s - 2) * (1 + Real.log r) := by
            gcongr; exact le_abs_self _
        _ ≤ |Ce| * r ^ (-(2 * β + 2)) * r := by gcongr
        _ = _ := by ring
    obtain ⟨q0, q1⟩ := logQ_sub_log ω hr0
    have t2 : |2 * (logQ ω - Real.log r) * g₁ ω| ≤ |C₀| * r ^ (-(2 * β + 1)) := by
      rw [abs_mul, abs_mul, abs_two, abs_of_nonneg q0]
      calc 2 * (logQ ω - Real.log r) * |g₁ ω| ≤ 2 * ((r ^ 2)⁻¹ / 2) * (|C₀| * r ^ (-(2 * β))) := by
            gcongr; exact (h0 ω).trans (mul_le_mul_of_nonneg_left p4 (abs_nonneg _))
        _ = |C₀| * ((r ^ 2)⁻¹ * r ^ (-(2 * β))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left p3 (abs_nonneg _)
    refine (abs_add_le _ _).trans ?_
    simp only [Ct]; linarith
  have ht0 : 0 ≤ 2 * β + 1 := by linarith
  refine abs_le_bracket_of_tail ht0 (M := Ms + Ct) (C := Ct + |Ms| * 2 ^ (2 * β + 1)) (fun ω => ?_)
    (fun ω hω => ?_)
  · rcases le_or_gt ‖ω‖ 2 with h | h
    · have : 0 ≤ Ct := by positivity
      linarith [hsmall ω h]
    · refine (htail ω h).trans ?_
      have : ‖ω‖ ^ (-(2 * β + 1)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
      have hMs : 0 ≤ Ms := le_trans (abs_nonneg _) (hsmall 0 (by simp))
      have : 0 ≤ Ct := by positivity
      nlinarith
  · have hr0 : 0 < ‖ω‖ := by linarith
    have hP : 0 ≤ ‖ω‖ ^ (-(2 * β + 1)) := by positivity
    rcases le_or_gt ‖ω‖ 2 with h | h
    · have h1 : 1 ≤ 2 ^ (2 * β + 1) * ‖ω‖ ^ (-(2 * β + 1)) := by
        rw [Real.rpow_neg hr0.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
        exact Real.rpow_le_rpow hr0.le h ht0
      have hs := hsmall ω h
      have : Ms ≤ |Ms| * (2 ^ (2 * β + 1) * ‖ω‖ ^ (-(2 * β + 1))) :=
        (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) h1)
      have : 0 ≤ Ct * ‖ω‖ ^ (-(2 * β + 1)) := by positivity
      nlinarith
    · refine (htail ω h).trans ?_
      have : 0 ≤ |Ms| * 2 ^ (2 * β + 1) * ‖ω‖ ^ (-(2 * β + 1)) := by positivity
      nlinarith

/-- **The split** `∂_βB^h_j + cB^h_j = B^h_{S} + B^h_{E⁰} + cB^h_{g₂}`, `S = g₁(l - 2logQ) + cg₁`. -/
lemma A_eq {ε : ℝ} (hε : 0 < ε) (hεβ : ε ≤ β / 2) (hεd : (d : ℝ) < 2 * (β - ε)) (hεB : closedBall β ε ⊆ 𝓑)
    (j : Fin (J + 1)) {g₁ g₂ S E : Freq d → ℝ} (hb : D.b j = g₁ + g₂) (c : ℝ)
    (hS : Integrable S) (hE : Integrable E) (hg₂ : Integrable g₂)
    (hSE : ∀ ω, S ω + E ω = dbF bF 1 β j ω + c * g₁ ω) (N : ℕ) (m : Fin d → ℤ) :
    D.dBb bF β N j m + c * D.Bb bF β N j m =
      gridB S D.χ (D.h N) (D.t N) (freqPt D.L m) + gridB E D.χ (D.h N) (D.t N) (freqPt D.L m) +
        c * gridB g₂ D.χ (D.h N) (D.t N) (freqPt D.L m) := by
  have iD : Integrable (fun ω => dbF bF 1 β j ω) :=
    M.integrable_dbF hεβ hεd hεB (r := 1) (by norm_num) (mem_closedBall_self hε.le) j
  have iB := M.P.b_int j
  set x := freqPt D.L m
  rw [M.dBb_eq hε hεβ hεd hεB N j m, M.Bb_true, D.gridB_eq_Wx iB, D.gridB_eq_Wx hS, D.gridB_eq_Wx hE,
    D.gridB_eq_Wx hg₂]
  have j1 := D.integrable_mul_Wx iD N x
  have j2 := D.integrable_mul_Wx iB N x
  have j3 := D.integrable_mul_Wx hS N x
  have j4 := D.integrable_mul_Wx hE N x
  have j5 := D.integrable_mul_Wx hg₂ N x
  set W := D.Wx N x
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add j1 (j2.const_mul c),
    ← integral_add j3 j4]
  rw [← integral_add (f := fun a => S a * W a + E a * W a) (g := fun a => c * (g₂ a * W a))
    (j3.add j4) (j5.const_mul c)]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  have := hSE ω
  simp only [hb, Pi.add_apply] at *
  linear_combination (-W ω) * this

/-- **Bounds for `A_j = ∂_βB^h_j + 2log|x|·B^h_j`** at `x = x_k`, `y = x_l`. -/
theorem A_bounds (j : Fin (J + 1)) : ∃ K, ∀ᶠ N in atTop, ∀ k ∈ D.K N, ∀ l ∈ D.K N, k ≠ l →
    ‖freqPt D.L l - freqPt D.L k‖ ≤ ‖freqPt D.L k‖ / 2 →
    |(D.dBb bF β N j l + 2 * Real.log ‖freqPt D.L k‖ * D.Bb bF β N j l) -
        (D.dBb bF β N j k + 2 * Real.log ‖freqPt D.L k‖ * D.Bb bF β N j k)| ≤
      K * ‖freqPt D.L l - freqPt D.L k‖ * ‖freqPt D.L k‖ ^ (-(2 * β + 1)) ∧
    |D.dBb bF β N j l + 2 * Real.log ‖freqPt D.L k‖ * D.Bb bF β N j l| ≤ K * ‖freqPt D.L k‖ ^ (-(2 * β)) := by
  obtain ⟨ε, hε, hεβ, hεd, hεB⟩ := M.exists_radius
  have hβ := M.P.two_beta
  have hγ := M.P.gamma_nonneg j
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hK0 := M.P.design.K0_pos
  have hL := M.P.design.L_pos
  have iD : Integrable (fun ω => dbF bF 1 β j ω) :=
    M.integrable_dbF hεβ hεd hεB (r := 1) (by norm_num) (mem_closedBall_self hε.le) j
  obtain ⟨g₁, g₂, hb, hg₁, -, ⟨B, hB⟩, h2⟩ := M.P.split M.model.basis_C2 j
  have hg₁' : SymbK g₁ (2 * β) := hg₁.mono (by linarith)
  obtain ⟨C₀, hC₀⟩ := hg₁'.2 0 (by norm_num)
  have h0 : ∀ ω, |g₁ ω| ≤ C₀ * (1 + ‖ω‖) ^ (-(2 * β)) := fun ω => by
    have := hC₀ ω
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Nat.cast_zero, add_zero] at this
  obtain ⟨C₁, h1⟩ := hg₁'.fderiv_bound
  obtain ⟨Cℓ, hCℓ, hlC, hl0, hl1, hl⟩ := M.ellT j
  set l := cutoffTerm (eHom (ℓ β j)) 0
  obtain ⟨AE, hAE⟩ := M.E_decay j hb hg₁ h2 hCℓ hl0 hl
  have hg1i : Integrable g₁ := by
    refine ((integrable_bracket (d := d) hβ).const_mul C₀).mono' hg₁.1.continuous.aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]; exact h0 ω
  have hg2i : Integrable g₂ := by
    have : g₂ = D.b j - g₁ := by rw [hb]; abel
    rw [this]; exact (M.P.b_int j).sub hg1i
  set E : Freq d → ℝ := fun ω => dbF bF 1 β j ω - g₁ ω * (l ω - 2 * logQ ω)
  have hEc : Continuous fun ω => g₁ ω * (l ω - 2 * logQ ω) :=
    hg₁.1.continuous.mul (hlC.continuous.sub (continuous_const.mul (contDiff_logQ (d := d)).continuous))
  have iE : Integrable E := by
    refine ((integrable_bracket (d := d) (r := 2 * β + 1) (by linarith)).const_mul AE).mono'
      (iD.aestronglyMeasurable.sub hEc.aestronglyMeasurable) (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]; exact hAE ω
  have iS : ∀ X : ℝ, Integrable (fun ω => g₁ ω * (l ω - 2 * logQ ω + 2 * Real.log X)) := fun X => by
    have : (fun ω => g₁ ω * (l ω - 2 * logQ ω + 2 * Real.log X)) =
        fun ω => dbF bF 1 β j ω + 2 * Real.log X * g₁ ω - E ω := by
      funext ω; simp only [E]; ring
    rw [this]; exact (iD.add (hg1i.const_mul _)).sub iE
  obtain ⟨KE, hKE⟩ := gridB_abs_le_of_decay M.P.design M.P.gridWindowFacts iE
    (s := 2 * β + 1) (by linarith) hAE
  obtain ⟨K2, hK2⟩ := gridB_abs_le_of_decay M.P.design M.P.gridWindowFacts hg2i (s := 2 * β + 2)
    (by linarith) (abs_le_bracket_of_compact (by linarith) hB h2)
  obtain ⟨KS, hKS0, hKS⟩ := grid_smoothed_lip_log M.P.design hβ
  set Gs := (|C₀| + |C₁|) * (Cℓ + 4)
  set a₀ := 2 * π / D.L
  have ha₀ : 0 < a₀ := by positivity
  set Λ := |Real.log D.K₀| * D.K₀ ^ (-(1 : ℝ)) + 1 / 1
  set KR := |KE| * 2 ^ (2 * β + 1) + 2 * (|K2| * 2 ^ (2 * β + 2)) * Λ
  have hΛ : 0 ≤ Λ := by positivity
  have hKR : 0 ≤ KR := by positivity
  refine ⟨KS * Gs + 2 * KR / a₀ + KR / D.K₀, ?_⟩
  filter_upwards [hKE, hK2, hKS] with N hNE hN2 hNS k hk l' hl' hkl hlk
  set x := freqPt D.L k
  set y := freqPt D.L l'
  obtain ⟨hx0, hx1⟩ := norm_freq_bounds D hL hk
  have hX : 0 < ‖x‖ := lt_of_lt_of_le hK0 hx0
  set X := ‖x‖
  have hy2 : X / 2 ≤ ‖y‖ := by
    have := norm_sub_norm_le x (x - y); rw [sub_sub_cancel, norm_sub_rev] at this; linarith
  have hm : a₀ ≤ ‖y - x‖ := by
    rw [show y - x = latticePt d a₀ (l' - k) from latticePt_sub _ _ _]
    exact le_norm_latticePt_of_ne ha₀ (sub_ne_zero.2 (Ne.symm hkl))
  set m := ‖y - x‖
  set S : Freq d → ℝ := fun ω => g₁ ω * (l ω - 2 * logQ ω + 2 * Real.log X)
  have hSE : ∀ ω, S ω + E ω = dbF bF 1 β j ω + 2 * Real.log X * g₁ ω := fun ω => by
    simp only [S, E]; ring
  have eq := fun m' => M.A_eq hε hεβ hεd hεB j hb (2 * Real.log X) (iS X) iE hg2i hSE N m'
  rw [eq k, eq l']
  -- the smooth part
  obtain ⟨sC, s0, s1⟩ := S_bounds hg₁'.1 hlC h0 h1 hCℓ hl0 hl1 hX
  have a1 := hNS x y S Gs hx0 hx1 hlk sC s0 s1
  have a2 := hNS (-x) (-y) S Gs (by rwa [norm_neg]) (by rwa [norm_neg])
    (by rw [show -y - -x = -(y - x) by abel, norm_neg, norm_neg]; exact hlk) sC
    (fun ω => by rw [norm_neg]; exact s0 ω) (fun ω => by rw [norm_neg]; exact s1 ω)
  rw [show -y - -x = -(y - x) by abel, norm_neg, norm_neg] at a2
  rw [gridB_eq_smoothed D (iS X), gridB_eq_smoothed D (iS X)]
  set W : Freq d → ℝ := fun η => ‖D.T N η‖ ^ 2
  have hP0 : 0 ≤ X ^ (-(2 * β)) := by positivity
  have hP1 : 0 ≤ X ^ (-(2 * β + 1)) := by positivity
  have hSlip : |(smoothed S W y + smoothed S W (-y)) / 2 - (smoothed S W x + smoothed S W (-x)) / 2| ≤
      KS * Gs * m * X ^ (-(2 * β + 1)) := by
    have e : (smoothed S W y + smoothed S W (-y)) / 2 - (smoothed S W x + smoothed S W (-x)) / 2 =
        ((smoothed S W y - smoothed S W x) + (smoothed S W (-y) - smoothed S W (-x))) / 2 := by ring
    rw [e, abs_div, abs_two]
    have := abs_add_le (smoothed S W y - smoothed S W x) (smoothed S W (-y) - smoothed S W (-x))
    linarith [a1.1, a2.1]
  have hSsz : |(smoothed S W y + smoothed S W (-y)) / 2| ≤ KS * Gs * X ^ (-(2 * β)) := by
    rw [abs_div, abs_two]
    have := abs_add_le (smoothed S W y) (smoothed S W (-y))
    linarith [a1.2, a2.2]
  -- the remainder part
  have hlog : |Real.log X| * X ^ (-(1 : ℝ)) ≤ Λ := abs_log_mul_rpow_le hK0 hx0 one_pos
  have hR : ∀ m' ∈ D.K N, X / 2 ≤ ‖freqPt D.L m'‖ →
      |gridB E D.χ (D.h N) (D.t N) (freqPt D.L m') +
        2 * Real.log X * gridB g₂ D.χ (D.h N) (D.t N) (freqPt D.L m')| ≤ KR * X ^ (-(2 * β + 1)) := by
    intro m' hm' hZ
    have e1 := (hNE m' hm').trans (mul_le_mul_of_nonneg_right (le_abs_self KE) (by positivity))
    have e2 := (hN2 m' hm').trans (mul_le_mul_of_nonneg_right (le_abs_self K2) (by positivity))
    have z1 := rpow_half_le hX hZ (r := 2 * β + 1) (by linarith)
    have z2 := rpow_half_le hX hZ (r := 2 * β + 2) (by linarith)
    have eX : X ^ (-(2 * β + 2)) = X ^ (-(2 * β + 1)) * X ^ (-(1 : ℝ)) := by
      rw [← Real.rpow_add hX]; ring_nf
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_two]
    have f1 : |gridB E D.χ (D.h N) (D.t N) (freqPt D.L m')| ≤ |KE| * 2 ^ (2 * β + 1) * X ^ (-(2 * β + 1)) := by
      refine e1.trans ?_; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left z1 (abs_nonneg _)
    have f2 : |gridB g₂ D.χ (D.h N) (D.t N) (freqPt D.L m')| ≤
        |K2| * 2 ^ (2 * β + 2) * (X ^ (-(2 * β + 1)) * X ^ (-(1 : ℝ))) := by
      refine e2.trans ?_; rw [mul_assoc, ← eX]; exact mul_le_mul_of_nonneg_left z2 (abs_nonneg _)
    have f3 : 2 * |Real.log X| * |gridB g₂ D.χ (D.h N) (D.t N) (freqPt D.L m')| ≤
        2 * (|K2| * 2 ^ (2 * β + 2)) * Λ * X ^ (-(2 * β + 1)) := by
      calc 2 * |Real.log X| * |gridB g₂ D.χ (D.h N) (D.t N) (freqPt D.L m')| ≤
          2 * |Real.log X| * (|K2| * 2 ^ (2 * β + 2) * (X ^ (-(2 * β + 1)) * X ^ (-(1 : ℝ)))) := by gcongr
        _ = 2 * (|K2| * 2 ^ (2 * β + 2)) * (|Real.log X| * X ^ (-(1 : ℝ))) * X ^ (-(2 * β + 1)) := by ring
        _ ≤ _ := by gcongr
    simp only [KR]; nlinarith
  have hRx := hR k hk (by linarith)
  have hRy := hR l' hl' hy2
  rw [show freqPt D.L k = x from rfl] at hRx
  rw [show freqPt D.L l' = y from rfl] at hRy
  have hX1 : X ^ (-(2 * β + 1)) ≤ X ^ (-(2 * β)) / D.K₀ := by
    rw [show -(2 * β + 1) = -(2 * β) + -1 by ring, Real.rpow_add hX, Real.rpow_neg_one, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hP0 hK0 hx0
  have hK0' : 0 < D.K₀ := hK0
  constructor
  · have e : (smoothed S W y + smoothed S W (-y)) / 2 + gridB E D.χ (D.h N) (D.t N) y +
        2 * Real.log X * gridB g₂ D.χ (D.h N) (D.t N) y -
        ((smoothed S W x + smoothed S W (-x)) / 2 + gridB E D.χ (D.h N) (D.t N) x +
        2 * Real.log X * gridB g₂ D.χ (D.h N) (D.t N) x) =
        ((smoothed S W y + smoothed S W (-y)) / 2 - (smoothed S W x + smoothed S W (-x)) / 2) +
        (gridB E D.χ (D.h N) (D.t N) y + 2 * Real.log X * gridB g₂ D.χ (D.h N) (D.t N) y) -
        (gridB E D.χ (D.h N) (D.t N) x + 2 * Real.log X * gridB g₂ D.χ (D.h N) (D.t N) x) := by ring
    rw [e]
    have t1 := abs_sub ((smoothed S W y + smoothed S W (-y)) / 2 - (smoothed S W x + smoothed S W (-x)) / 2 +
      (gridB E D.χ (D.h N) (D.t N) y + 2 * Real.log X * gridB g₂ D.χ (D.h N) (D.t N) y))
      (gridB E D.χ (D.h N) (D.t N) x + 2 * Real.log X * gridB g₂ D.χ (D.h N) (D.t N) x)
    have t2 := abs_add_le ((smoothed S W y + smoothed S W (-y)) / 2 - (smoothed S W x + smoothed S W (-x)) / 2)
      (gridB E D.χ (D.h N) (D.t N) y + 2 * Real.log X * gridB g₂ D.χ (D.h N) (D.t N) y)
    have hma : 2 * KR * X ^ (-(2 * β + 1)) ≤ 2 * KR / a₀ * m * X ^ (-(2 * β + 1)) := by
      have : 2 * KR ≤ 2 * KR / a₀ * m := by
        rw [div_mul_eq_mul_div, le_div_iff₀ ha₀]; nlinarith
      exact mul_le_mul_of_nonneg_right this hP1
    have : 0 ≤ KR / D.K₀ * m * X ^ (-(2 * β + 1)) := by positivity
    have e2 : (KS * Gs + 2 * KR / a₀ + KR / D.K₀) * m * X ^ (-(2 * β + 1)) = KS * Gs * m * X ^ (-(2 * β + 1)) +
      2 * KR / a₀ * m * X ^ (-(2 * β + 1)) + KR / D.K₀ * m * X ^ (-(2 * β + 1)) := by ring
    rw [e2]
    linarith [hSlip, hRx, hRy, hma, t1, t2]
  · have e : (smoothed S W y + smoothed S W (-y)) / 2 + gridB E D.χ (D.h N) (D.t N) y +
        2 * Real.log X * gridB g₂ D.χ (D.h N) (D.t N) y =
        (smoothed S W y + smoothed S W (-y)) / 2 +
        (gridB E D.χ (D.h N) (D.t N) y + 2 * Real.log X * gridB g₂ D.χ (D.h N) (D.t N) y) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have : KR * X ^ (-(2 * β + 1)) ≤ KR / D.K₀ * X ^ (-(2 * β)) := by
      calc KR * X ^ (-(2 * β + 1)) ≤ KR * (X ^ (-(2 * β)) / D.K₀) := mul_le_mul_of_nonneg_left hX1 hKR
        _ = _ := by ring
    have : 0 ≤ 2 * KR / a₀ * X ^ (-(2 * β)) := by positivity
    have e2 : (KS * Gs + 2 * KR / a₀ + KR / D.K₀) * X ^ (-(2 * β)) = KS * Gs * X ^ (-(2 * β)) +
      2 * KR / a₀ * X ^ (-(2 * β)) + KR / D.K₀ * X ^ (-(2 * β)) := by ring
    rw [e2]
    linarith [hSsz, hRy]

/-- **The gradient bound for one ratio** `∂_βB^h_j/B^h_0`, eventually in `N`. -/
theorem ratio_lip (j : Fin (J + 1)) : ∃ K, ∀ᶠ N in atTop, ∀ k ∈ D.K N, ∀ l ∈ D.K N, k ≠ l →
    ‖latticePt d (2 * π / D.L) (k - l)‖ ≤ ‖latticePt d (2 * π / D.L) k‖ / 2 →
    |D.dBb bF β N j k / D.Bb bF β N 0 k - D.dBb bF β N j l / D.Bb bF β N 0 l| ≤
      K * ‖latticePt d (2 * π / D.L) (k - l)‖ * (1 + ‖latticePt d (2 * π / D.L) k‖)⁻¹ := by
  obtain ⟨KA, hKA⟩ := M.A_bounds j
  obtain ⟨cB, hcB, hB0⟩ := M.P.gridWindowFacts.B0_lower
  obtain ⟨L0, hL0⟩ := M.P.B_lip M.model.basis_C2 0
  obtain ⟨Kg, hKg⟩ := M.P.reg_grad_one M.model.basis_C2 j
  have hβ := M.P.two_beta
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hK0 := M.P.design.K0_pos
  set Q := 1 + 1 / D.K₀
  set cB2 := cB * 2 ^ (-(2 * β))
  have hcB2 : 0 < cB2 := by positivity
  set Λ := |Real.log D.K₀| * D.K₀ ^ (-γ j) + 1 / γ j
  have hΛ : 0 ≤ Λ := by
    have := M.P.gamma_nonneg j; positivity
  refine ⟨(|KA| / cB + |KA| * |L0| / (cB * cB2)) * Q + 2 * |Kg| * Λ, ?_⟩
  filter_upwards [hKA, hB0, hL0, hKg] with N hNA hNB hN0 hNg k hk l hl hkl hlk
  have hxy : latticePt d (2 * π / D.L) (k - l) = freqPt D.L k - freqPt D.L l := (latticePt_sub _ _ _).symm
  have hlk' := hlk
  rw [hxy] at hlk ⊢
  change ‖freqPt D.L k - freqPt D.L l‖ ≤ ‖freqPt D.L k‖ / 2 at hlk
  change _ ≤ _ * ‖freqPt D.L k - freqPt D.L l‖ * (1 + ‖freqPt D.L k‖)⁻¹
  set x := freqPt D.L k
  set y := freqPt D.L l
  have hyx : ‖y - x‖ ≤ ‖x‖ / 2 := by rwa [norm_sub_rev]
  obtain ⟨hx0, -⟩ := norm_freq_bounds D M.P.design.L_pos hk
  obtain ⟨hy0, -⟩ := norm_freq_bounds D M.P.design.L_pos hl
  have hX : 0 < ‖x‖ := lt_of_lt_of_le hK0 hx0
  have hY : 0 < ‖y‖ := lt_of_lt_of_le hK0 hy0
  have hy2 : ‖y‖ ≤ 2 * ‖x‖ := by
    have := norm_sub_norm_le y x; linarith
  set X := ‖x‖
  set Y := ‖y‖
  set m := ‖x - y‖
  have hm0 : 0 ≤ m := norm_nonneg _
  have hmyx : ‖y - x‖ = m := norm_sub_rev _ _
  obtain ⟨hA1, hA2⟩ := hNA k hk l hl hkl hyx
  rw [hmyx] at hA1
  rw [M.Bb0_true]
  set c := 2 * Real.log X
  set Ax := D.dBb bF β N j k + c * D.Bb bF β N j k
  set Ay := D.dBb bF β N j l + c * D.Bb bF β N j l
  set ax := D.B0 N k
  set ay := D.B0 N l
  have hax : cB * X ^ (-(2 * β)) ≤ ax := hNB k hk
  have hay' : cB * Y ^ (-(2 * β)) ≤ ay := hNB l hl
  have hpX : 0 < X ^ (-(2 * β)) := Real.rpow_pos_of_pos hX _
  have hay : cB2 * X ^ (-(2 * β)) ≤ ay := by
    refine le_trans ?_ hay'
    have : (2 * X) ^ (-(2 * β)) ≤ Y ^ (-(2 * β)) :=
      Real.rpow_le_rpow_of_nonpos hY hy2 (by linarith)
    rw [Real.mul_rpow (by norm_num) hX.le] at this
    simp only [cB2]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left this hcB.le
  have hax0 : 0 < ax := lt_of_lt_of_le (by positivity) hax
  have hay0 : 0 < ay := lt_of_lt_of_le (by positivity) hay
  have ha : |ay - ax| ≤ |L0| * m * X ^ (-(2 * β + 1)) := by
    have := hN0 k hk l hl hkl hyx
    rw [M.P.gamma_zero, add_zero, hmyx] at this
    refine this.trans ?_
    gcongr; exact le_abs_self _
  have eX1 : X ^ (-(2 * β + 1)) = X ^ (-(2 * β)) * X ^ (-(1 : ℝ)) := by
    rw [← Real.rpow_add hX]; ring_nf
  have hX1 : X ^ (-(1 : ℝ)) ≤ Q * (1 + X)⁻¹ := by
    have h1 : 1 + X ≤ X * Q := by
      have : 1 ≤ X / D.K₀ := (one_le_div hK0).2 hx0
      have e : X * Q = X + X / D.K₀ := by simp only [Q]; ring
      linarith
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, le_div_iff₀ (by positivity : (0:ℝ) < 1 + X),
      inv_mul_le_iff₀ hX]
    exact h1
  have hX1' : 0 ≤ X ^ (-(1 : ℝ)) := by positivity
  -- the quotient
  have hq := abs_div_sub_div_le' (bx := Ax) (by_ := Ay) hax0 hay0
  have t1 : |Ax - Ay| / ax ≤ |KA| / cB * m * X ^ (-(1 : ℝ)) := by
    rw [div_le_iff₀ hax0, abs_sub_comm]
    calc |Ay - Ax| ≤ KA * m * X ^ (-(2 * β + 1)) := hA1
      _ ≤ |KA| * m * X ^ (-(2 * β + 1)) := by gcongr; exact le_abs_self _
      _ = |KA| / cB * m * X ^ (-(1 : ℝ)) * (cB * X ^ (-(2 * β))) := by rw [eX1]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hax (by positivity)
  have t2 : |Ay| * |ay - ax| / (ax * ay) ≤ |KA| * |L0| / (cB * cB2) * m * X ^ (-(1 : ℝ)) := by
    rw [div_le_iff₀ (mul_pos hax0 hay0)]
    have hAy : |Ay| ≤ |KA| * X ^ (-(2 * β)) :=
      hA2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hpX.le)
    calc |Ay| * |ay - ax| ≤ (|KA| * X ^ (-(2 * β))) * (|L0| * m * X ^ (-(2 * β + 1))) :=
          mul_le_mul hAy ha (abs_nonneg _) (by positivity)
      _ = |KA| * |L0| / (cB * cB2) * m * X ^ (-(1 : ℝ)) * ((cB * X ^ (-(2 * β))) * (cB2 * X ^ (-(2 * β)))) := by
          rw [eX1]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul hax hay (by positivity) hax0.le) (by positivity)
  -- the regressor term
  have t3 : |c * (D.Bb bF β N j k / ax - D.Bb bF β N j l / ay)| ≤ 2 * |Kg| * Λ * m * (1 + X)⁻¹ := by
    by_cases hj : j = 0
    · subst hj
      have e1 : D.Bb bF β N 0 k / ax = 1 := by rw [M.Bb0_true]; exact div_self hax0.ne'
      have e2 : D.Bb bF β N 0 l / ay = 1 := by rw [M.Bb0_true]; exact div_self hay0.ne'
      rw [e1, e2, sub_self, mul_zero, abs_zero]; positivity
    · have hγ : 0 < γ j := by
        rw [← M.P.gamma_zero]; exact M.P.gamma_mono (Fin.pos_iff_ne_zero.2 hj)
      have hg := hNg k hk l hl hkl hlk'
      rw [hxy] at hg
      have e : D.Bb bF β N j k / ax - D.Bb bF β N j l / ay = D.a N k j - D.a N l j := by
        rw [M.Bb_true, M.Bb_true]; rfl
      rw [e, abs_mul]
      have hlg := abs_log_mul_rpow_le hK0 hx0 hγ
      have hc : |c| = 2 * |Real.log X| := by simp only [c]; rw [abs_mul, abs_two]
      rw [hc]
      calc 2 * |Real.log X| * |D.a N k j - D.a N l j| ≤
          2 * |Real.log X| * (|Kg| * m * (1 + X)⁻¹ * X ^ (-γ j)) := by
            gcongr; exact hg.trans (by gcongr; exact le_abs_self _)
        _ = 2 * |Kg| * (|Real.log X| * X ^ (-γ j)) * m * (1 + X)⁻¹ := by ring
        _ ≤ _ := by gcongr
  have e : D.dBb bF β N j k / ax - D.dBb bF β N j l / ay =
      (Ax / ax - Ay / ay) - c * (D.Bb bF β N j k / ax - D.Bb bF β N j l / ay) := by
    simp only [Ax, Ay]; field_simp; ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  have u1 : |KA| / cB * m * X ^ (-(1 : ℝ)) ≤ |KA| / cB * m * (Q * (1 + X)⁻¹) := by gcongr
  have u2 : |KA| * |L0| / (cB * cB2) * m * X ^ (-(1 : ℝ)) ≤
      |KA| * |L0| / (cB * cB2) * m * (Q * (1 + X)⁻¹) := by gcongr
  have e3 : ((|KA| / cB + |KA| * |L0| / (cB * cB2)) * Q + 2 * |Kg| * Λ) * m * (1 + X)⁻¹ =
      |KA| / cB * m * (Q * (1 + X)⁻¹) + |KA| * |L0| / (cB * cB2) * m * (Q * (1 + X)⁻¹) +
        2 * |Kg| * Λ * m * (1 + X)⁻¹ := by ring
  rw [e3]
  linarith [hq, t1, t2, t3]

/-- **`GridLamGrad` from the model.** -/
theorem gridLamGrad : GridLamGrad D bF β μ := by
  classical
  choose K hK using fun j => M.ratio_lip j
  have hev := Filter.eventually_all.2 hK
  set w : (Fin d → ℤ) × (Fin d → ℤ) → ℝ := fun p =>
    ‖latticePt d (2 * π / D.L) (p.1 - p.2)‖ * (1 + ‖latticePt d (2 * π / D.L) p.1‖)⁻¹
  set S : ℕ → Finset ((Fin d → ℤ) × (Fin d → ℤ)) := fun N =>
    (D.K N ×ˢ D.K N).filter fun p => p.1 ≠ p.2 ∧
      ‖latticePt d (2 * π / D.L) (p.1 - p.2)‖ ≤ ‖latticePt d (2 * π / D.L) p.1‖ / 2
  have hw : ∀ N, ∀ p ∈ S N, 0 < w p := by
    intro N p hp
    simp only [S, Finset.mem_filter] at hp
    obtain ⟨-, hne, -⟩ := hp
    have hm : 0 < ‖latticePt d (2 * π / D.L) (p.1 - p.2)‖ := by
      have ha : 0 < 2 * π / D.L := by have := M.P.design.L_pos; positivity
      exact lt_of_lt_of_le ha (le_norm_latticePt_of_ne ha (sub_ne_zero.2 hne))
    simp only [w]; positivity
  have hev' : ∀ᶠ N in atTop, ∀ p ∈ S N, |D.lamH bF β μ N p.1 - D.lamH bF β μ N p.2| ≤
      (∑ j, |μ j| * |K j|) * w p := by
    filter_upwards [hev] with N hN p hp
    simp only [S, Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨hk, hl⟩, hne, hc⟩ := hp
    have e : D.lamH bF β μ N p.1 - D.lamH bF β μ N p.2 = ∑ j, μ j *
        (D.dBb bF β N j p.1 / D.Bb bF β N 0 p.1 - D.dBb bF β N j p.2 / D.Bb bF β N 0 p.2) := by
      simp only [GridDesign.lamH, ← Finset.sum_sub_distrib, mul_sub, mul_div_assoc]
    rw [e, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hN j p.1 hk p.2 hl hne hc).trans (le_of_eq_of_le (by rw [mul_assoc])
      ?_)) (abs_nonneg _)
    have : 0 ≤ w p := by simp only [w]; positivity
    exact mul_le_mul_of_nonneg_right (le_abs_self _) this
  obtain ⟨C, hC⟩ := forall_of_eventually_bound S (fun N p => D.lamH bF β μ N p.1 - D.lamH bF β μ N p.2)
    w hw hev'
  refine ⟨max C 0, fun N k hk l hl hkl => ?_⟩
  by_cases hne : k = l
  · subst hne; simp only [sub_self, abs_zero]; positivity
  · have hp : (k, l) ∈ S N := by
      simp only [S, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hk, hl⟩, hne, hkl⟩
    refine (hC N _ hp).trans ?_
    have hw0 := (hw N _ hp).le
    simp only [w] at hw0 ⊢
    rw [mul_assoc (max C 0)]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hw0

end GridModelD

/-- **Theorem `thm:grid`(b)** from the model (`GridModelD`) and `MeasOffB` alone. -/
theorem thm_grid_b_Z (D : GridDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ) (𝓑 : Set ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ)
    (M : GridModelD D f μ bF eF ℓ 𝓑 β γ γR) {m η : ℝ} (hm : 0 < m) (hm2 : m ≤ 2) (hmR : m ≤ γR)
    (hmj : ∀ j, j ≠ 0 → m ≤ γ j)
    (hw : (d : ℝ) / (8 * β) < η ∧ η < min (1 / 2) (1 - d / (4 * m)))
    (hoff : MeasOffB bF 𝓑)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N))
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 2))}
    (hY : HasLaw Y (multivariateGaussian 0
      ((μ 0 ^ 2 * kappaChi D.χ D.L) • (gridGe (eF β) β γ (ℓ β 0) D.c)⁻¹)) P') :
    (gridGe (eF β) β γ (ℓ β 0) D.c).PosDef ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.aE (D.lamC bF β μ) N))
        (WithLp.toLp 2 (D.errE bF (D.pilotRatio η) β μ N (ξ N ω).ofLp)))
      atTop Y P P' :=
  thm_grid_b_Z' D f μ bF eF ℓ 𝓑 β γ γR M hm hm2 hmR hmj hw M.gridLamGrad hoff ξ hξ hY

/-- **Theorem `thm:grid`(b), paper normalization**, from `GridModelD` and `MeasOffB` alone. -/
theorem thm_grid_b_paper_Z (D : GridDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ) (𝓑 : Set ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ)
    (M : GridModelD D f μ bF eF ℓ 𝓑 β γ γR) {m η : ℝ} (hm : 0 < m) (hm2 : m ≤ 2) (hmR : m ≤ γR)
    (hmj : ∀ j, j ≠ 0 → m ≤ γ j)
    (hw : (d : ℝ) / (8 * β) < η ∧ η < min (1 / 2) (1 - d / (4 * m)))
    (hoff : MeasOffB bF 𝓑)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N))
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 2))}
    (hY : HasLaw Y (multivariateGaussian 0
      ((μ 0 ^ 2 * kappaChi D.χ D.L) • (gridGe (eF β) β γ (ℓ β 0) D.c)⁻¹)) P') :
    (gridGe (eF β) β γ (ℓ β 0) D.c).PosDef ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.aE (D.lamP (eF β 0) (ℓ β 0) β (μ 0)) N))
        (WithLp.toLp 2 (D.errE bF (D.pilotRatio η) β μ N (ξ N ω).ofLp)))
      atTop Y P P' :=
  thm_grid_b_paper_Z' D f μ bF eF ℓ 𝓑 β γ γR M hm hm2 hmR hmj hw M.gridLamGrad hoff ξ hξ hY

end Microergodic
