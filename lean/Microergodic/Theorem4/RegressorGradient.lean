import Mathlib
import Microergodic.Theorem4.ReducedPilotFacts
import Microergodic.Grid.RegressorGradient

/-!
# The field `grad` of `ExtRegressorCoreD` (Theorem `thm:unknownbeta`, `|∇λ(k)| ≤ C/|k|`)
(paper: proof of Proposition `prop:onestep`, step (e): the gradient version of the commutator
estimate for `∂_βb_j = {-2log|ω| + ℓ_j(ω/|ω|)}b_j + e_{j,1}`)
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean Finset Metric
open scoped Real Topology

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d J : ℕ}

/-- The quotient rule for Fréchet derivatives of real functions. -/
lemma tr_hasFDerivAt_div {N B : Freq d → ℝ} {DN DB : Freq d →L[ℝ] ℝ} {x : Freq d}
    (hN : HasFDerivAt N DN x) (hB : HasFDerivAt B DB x) (hx : B x ≠ 0) :
    HasFDerivAt (fun y => N y / B y) ((B x)⁻¹ • DN - (N x / B x ^ 2) • DB) x := by
  have hi := (hasDerivAt_inv hx).comp_hasFDerivAt x hB
  have h := hN.mul hi
  have e : (fun y => N y / B y) = fun y => N y * ((fun t : ℝ => t⁻¹) ∘ B) y := by
    funext y; simp [div_eq_mul_inv]
  rw [e]
  refine h.congr_fderiv ?_
  ext v
  simp
  ring

/-- **Differentiation through the window** of `v_g = ∫ g(ω)W(ω-k)dω` for a bounded measurable `g`. -/
theorem tr_smoothed_hasFDerivAt {g : Freq d → ℝ} (hgm : Measurable g) {B : ℝ} (hB : ∀ ω, |g ω| ≤ B)
    {W : Freq d → ℝ} (hW1 : ContDiff ℝ 1 W) (hWd : RapidDecay W) (hWd' : RapidDecay (fderiv ℝ W))
    (k : Freq d) :
    HasFDerivAt (smoothed g W) (-∫ ω, g ω • fderiv ℝ W (ω - k)) k := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  obtain ⟨C, hC0, hC⟩ := hWd'.nonneg_const ((d : ℝ) + 1)
  have hWc : Continuous W := hW1.continuous
  have hDW : Continuous (fderiv ℝ W) := hW1.continuous_fderiv (by norm_num)
  have hWdf : Differentiable ℝ W := hW1.differentiable (by norm_num)
  have hfun : smoothed g W = fun x => ∫ ω, g ω * W (ω - x) := funext (smoothed_eq_shift g W)
  rw [hfun, ← integral_neg]
  have hWint : Integrable (fun ω => W (ω - k)) :=
    ((integrable_weight_mul hWc hWd 0).congr (Filter.Eventually.of_forall fun η => by simp)).comp_sub_right k
  have hbr : Integrable (fun ω : Freq d => (1 + ‖ω - k‖) ^ (-((d : ℝ) + 1))) :=
    (integrable_bracket (d := d) (r := (d : ℝ) + 1) (by linarith)).comp_sub_right k
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume) (s := ball k 1)
    (F := fun x ω => g ω * W (ω - x)) (F' := fun x ω => -(g ω • fderiv ℝ W (ω - x)))
    (bound := fun ω => B * C * 2 ^ ((d : ℝ) + 1) * (1 + ‖ω - k‖) ^ (-((d : ℝ) + 1))) (x₀ := k)
    (ball_mem_nhds k one_pos) ?_ ?_ ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun x =>
      hgm.aestronglyMeasurable.mul (hWc.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
  · exact hWint.bdd_mul (c := B) hgm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact hB ω)
  · exact (hgm.aestronglyMeasurable.smul
      (hDW.comp (continuous_id.sub continuous_const)).aestronglyMeasurable).neg
  · refine Filter.Eventually.of_forall fun ω x hx => ?_
    rw [norm_neg, norm_smul, Real.norm_eq_abs]
    have hxk : ‖k - x‖ < 1 := by rw [← dist_eq_norm, dist_comm]; exact mem_ball.1 hx
    have hp := GaussianLean.peetre_rpow (ω - x) (ω - k) (s := (d : ℝ) + 1) (by positivity)
    rw [show ω - x - (ω - k) = k - x by abel] at hp
    have h2 : (1 + ‖k - x‖) ^ ((d : ℝ) + 1) ≤ 2 ^ ((d : ℝ) + 1) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
    calc |g ω| * ‖fderiv ℝ W (ω - x)‖ ≤ B * (C * (1 + ‖ω - x‖) ^ (-((d : ℝ) + 1))) :=
          mul_le_mul (hB ω) (hC _) (norm_nonneg _) hB0
      _ ≤ B * (C * ((1 + ‖k - x‖) ^ ((d : ℝ) + 1) * (1 + ‖ω - k‖) ^ (-((d : ℝ) + 1)))) := by gcongr
      _ ≤ B * (C * (2 ^ ((d : ℝ) + 1) * (1 + ‖ω - k‖) ^ (-((d : ℝ) + 1)))) := by gcongr
      _ = _ := by ring
  · exact hbr.const_mul _
  · refine Filter.Eventually.of_forall fun ω x _ => ?_
    have hsub : HasFDerivAt (fun y : Freq d => ω - y) (-ContinuousLinearMap.id ℝ (Freq d)) x :=
      (hasFDerivAt_id x).const_sub ω
    have hcomp := (hWdf (ω - x)).hasFDerivAt.comp x hsub
    have hmul := hcomp.const_mul (g ω)
    have e : -(g ω • fderiv ℝ W (ω - x)) =
        g ω • (fderiv ℝ W (ω - x)).comp (-ContinuousLinearMap.id ℝ (Freq d)) := by
      ext v; simp
    rw [e]
    exact hmul

/-- **Peetre bound against a rapidly decreasing kernel**: if `|g(ω)| ≤ G(1+|ω|)^{-s}(1+|ω-k|)^p` then
`‖∫ g(ω) F(ω-k)dω‖ ≤ K G (1+|k|)^{-s}`, with `K` depending only on `F`, `s`, `p`. -/
theorem tr_norm_integral_kernel_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Freq d → E}
    (hF : RapidDecay F) {s p : ℝ} (hs : 0 ≤ s) (_hp : 0 ≤ p) :
    ∃ K, 0 ≤ K ∧ ∀ (g : Freq d → ℝ) (G : ℝ) (k : Freq d),
      (∀ ω, |g ω| ≤ G * (1 + ‖ω‖) ^ (-s) * (1 + ‖ω - k‖) ^ p) →
      ‖∫ ω, g ω • F (ω - k)‖ ≤ K * G * (1 + ‖k‖) ^ (-s) := by
  obtain ⟨C, hC0, hC⟩ := hF.nonneg_const (s + p + d + 1)
  set I := bracketInt d ((d : ℝ) + 1)
  have hI : 0 ≤ I := bracketInt_nonneg _
  refine ⟨C * I, mul_nonneg hC0 hI, fun g G k hg => ?_⟩
  have hG : 0 ≤ G := by
    have h := (abs_nonneg _).trans (hg 0)
    have h1 : 0 < (1 + ‖(0 : Freq d)‖) ^ (-s) * (1 + ‖(0 : Freq d) - k‖) ^ p := by positivity
    have : 0 ≤ G * ((1 + ‖(0 : Freq d)‖) ^ (-s) * (1 + ‖(0 : Freq d) - k‖) ^ p) := by
      rw [← mul_assoc]; exact h
    exact nonneg_of_mul_nonneg_left this h1
  have hbr : Integrable (fun ω : Freq d => (1 + ‖ω - k‖) ^ (-((d : ℝ) + 1))) :=
    (integrable_bracket (d := d) (r := (d : ℝ) + 1) (by linarith)).comp_sub_right k
  have hpt : ∀ ω, ‖g ω • F (ω - k)‖ ≤ G * C * (1 + ‖k‖) ^ (-s) * (1 + ‖ω - k‖) ^ (-((d : ℝ) + 1)) := by
    intro ω
    rw [norm_smul, Real.norm_eq_abs]
    have hP := GaussianLean.peetre_rpow ω k hs
    have h1 : 0 < 1 + ‖ω - k‖ := by positivity
    have e : (1 + ‖ω - k‖) ^ s * (1 + ‖ω - k‖) ^ p * (1 + ‖ω - k‖) ^ (-(s + p + d + 1)) =
        (1 + ‖ω - k‖) ^ (-((d : ℝ) + 1)) := by
      rw [← Real.rpow_add h1, ← Real.rpow_add h1]; congr 1; ring
    calc |g ω| * ‖F (ω - k)‖ ≤ (G * (1 + ‖ω‖) ^ (-s) * (1 + ‖ω - k‖) ^ p) *
          (C * (1 + ‖ω - k‖) ^ (-(s + p + d + 1))) := mul_le_mul (hg ω) (hC _) (norm_nonneg _) (by positivity)
      _ ≤ (G * ((1 + ‖ω - k‖) ^ s * (1 + ‖k‖) ^ (-s)) * (1 + ‖ω - k‖) ^ p) *
          (C * (1 + ‖ω - k‖) ^ (-(s + p + d + 1))) := by gcongr
      _ = G * C * (1 + ‖k‖) ^ (-s) *
          ((1 + ‖ω - k‖) ^ s * (1 + ‖ω - k‖) ^ p * (1 + ‖ω - k‖) ^ (-(s + p + d + 1))) := by ring
      _ = _ := by rw [e]
  refine (norm_integral_le_of_norm_le (hbr.const_mul _) (Eventually.of_forall hpt)).trans (le_of_eq ?_)
  rw [integral_const_mul]
  have : ∫ ω : Freq d, (1 + ‖ω - k‖) ^ (-((d : ℝ) + 1)) = I :=
    integral_sub_right_eq_self (fun η : Freq d => (1 + ‖η‖) ^ (-((d : ℝ) + 1))) k
  rw [this]; ring

/-- `|log a - log b| ≤ |a - b|/a + |a - b|/b` for `a, b > 0`. -/
lemma tr_abs_log_sub_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |Real.log a - Real.log b| ≤ |a - b| / a + |a - b| / b := by
  rcases le_total a b with h | h
  · have := abs_log_sub_log_le ha le_rfl h
    have : 0 ≤ |a - b| / b := by positivity
    linarith
  · have := abs_log_sub_log_le hb h le_rfl
    have : 0 ≤ |a - b| / a := by positivity
    linarith

/-- **Mean value theorem away from the origin**: if `F` is differentiable on `{|κ| ≥ m}` with
`|∇F(κ)| ≤ K(1+|κ|)^{-1}`, then `|F(k) - F(ℓ)| ≤ 2K(1+|k|)^{-1}|k-ℓ|` for `|k| ≥ 2m`, `|k-ℓ| ≤ |k|/2`. -/
lemma tr_abs_sub_le_of_grad {F : Freq d → ℝ} {K m : ℝ}
    (hF : ∀ κ : Freq d, m ≤ ‖κ‖ → ∃ D : Freq d →L[ℝ] ℝ, HasFDerivAt F D κ ∧ ‖D‖ ≤ K * (1 + ‖κ‖)⁻¹)
    {k l : Freq d} (hk : 2 * m ≤ ‖k‖) (hkl : ‖k - l‖ ≤ ‖k‖ / 2) :
    |F k - F l| ≤ 2 * K * (1 + ‖k‖)⁻¹ * ‖k - l‖ := by
  set S := closedBall k (‖k‖ / 2)
  have hS : ∀ z ∈ S, ‖k‖ / 2 ≤ ‖z‖ := by
    intro z hz
    have hz' : ‖z - k‖ ≤ ‖k‖ / 2 := by rw [← dist_eq_norm]; exact hz
    have := norm_sub_norm_le k z
    rw [norm_sub_rev] at this
    linarith
  have hF' : ∀ z ∈ S, ∃ D : Freq d →L[ℝ] ℝ, HasFDerivAt F D z ∧ ‖D‖ ≤ K * (1 + ‖z‖)⁻¹ :=
    fun z hz => hF z (by linarith [hS z hz])
  choose! D hD hDb using hF'
  have hkS : k ∈ S := mem_closedBall_self (by positivity)
  have hK : 0 ≤ K := by
    have h := (norm_nonneg _).trans (hDb k hkS)
    exact nonneg_of_mul_nonneg_left h (inv_pos.2 (by positivity))
  have hbound : ∀ z ∈ S, ‖D z‖ ≤ 2 * K * (1 + ‖k‖)⁻¹ := by
    intro z hz
    have h1 : (1 + ‖z‖)⁻¹ ≤ 2 * (1 + ‖k‖)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), ← div_eq_inv_mul, div_le_iff₀ (by positivity)]
      linarith [hS z hz]
    calc ‖D z‖ ≤ K * (1 + ‖z‖)⁻¹ := hDb z hz
      _ ≤ K * (2 * (1 + ‖k‖)⁻¹) := mul_le_mul_of_nonneg_left h1 hK
      _ = _ := by ring
  have hmvt := (convex_closedBall k (‖k‖ / 2)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := F) (f' := D) (fun z hz => (hD z hz).hasFDerivWithinAt) hbound
    (mem_closedBall.2 (by rw [dist_comm, dist_eq_norm]; exact hkl)) hkS
  rw [← Real.norm_eq_abs]
  simpa [norm_sub_rev] using hmvt

namespace ContModelD

variable {D : ContDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ}
  {𝓑 : Set ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : ContModelD D f μ bF eF ℓ 𝓑 β γ γR)
include M

/-- The window `W = |χ̂|²`: `C¹`, `W` and `DW` rapidly decreasing. -/
lemma window_props : ContDiff ℝ 1 (fun η : Freq d => ‖D.A η‖ ^ 2) ∧ RapidDecay (fun η : Freq d => ‖D.A η‖ ^ 2) ∧
    RapidDecay (fderiv ℝ (fun η : Freq d => ‖D.A η‖ ^ 2)) := by
  obtain ⟨h1, h2, h3, -⟩ := taperWindow_props M.model.chiC_smooth M.model.chiC_compact
  exact ⟨h1, h2, h3⟩
/-- `v_g` is differentiable for bounded measurable `g`, with derivative `-∫ g(ω) DW(ω-k)`. -/
lemma locVar_hasFDerivAt {g : Freq d → ℝ} (hgm : Measurable g) {B : ℝ} (hB : ∀ ω, |g ω| ≤ B) (k : Freq d) :
    HasFDerivAt (fun κ => locVar g D.A κ)
      (-∫ ω, g ω • fderiv ℝ (fun η : Freq d => ‖D.A η‖ ^ 2) (ω - k)) k := by
  obtain ⟨h1, h2, h3⟩ := M.window_props
  have e : (fun κ => locVar g D.A κ) = smoothed g (fun η : Freq d => ‖D.A η‖ ^ 2) :=
    funext fun κ => locVar_eq_smoothed g D.A κ
  rw [e]
  exact tr_smoothed_hasFDerivAt hgm hB h1 h2 h3 k
/-- Linearity of `v`: `v_{g₁ + g₂ - c g₃} = v_{g₁} + v_{g₂} - c v_{g₃}` (bounded measurable `g_i`). -/
lemma locVar_add_sub {g₁ g₂ g₃ : Freq d → ℝ} (h₁ : Measurable g₁) (h₂ : Measurable g₂) (h₃ : Measurable g₃)
    {B₁ B₂ B₃ : ℝ} (hB₁ : ∀ ω, |g₁ ω| ≤ B₁) (hB₂ : ∀ ω, |g₂ ω| ≤ B₂) (hB₃ : ∀ ω, |g₃ ω| ≤ B₃) (c : ℝ)
    (κ : Freq d) :
    locVar (fun ω => g₁ ω + g₂ ω - c * g₃ ω) D.A κ = locVar g₁ D.A κ + locVar g₂ D.A κ - c * locVar g₃ D.A κ := by
  have hW := M.integrable_W κ
  have i : ∀ {g : Freq d → ℝ} {B : ℝ}, Measurable g → (∀ ω, |g ω| ≤ B) →
      Integrable fun ω => g ω * ‖D.A (ω - κ)‖ ^ 2 := fun hm hB =>
    hW.bdd_mul hm.aestronglyMeasurable (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hB ω)
  unfold locVar
  have e : (fun ω => (g₁ ω + g₂ ω - c * g₃ ω) * ‖D.A (ω - κ)‖ ^ 2) = fun ω =>
      g₁ ω * ‖D.A (ω - κ)‖ ^ 2 + g₂ ω * ‖D.A (ω - κ)‖ ^ 2 - c * (g₃ ω * ‖D.A (ω - κ)‖ ^ 2) := by
    funext ω; ring
  have ia : Integrable fun ω => g₁ ω * ‖D.A (ω - κ)‖ ^ 2 + g₂ ω * ‖D.A (ω - κ)‖ ^ 2 :=
    (i h₁ hB₁).add (i h₂ hB₂)
  rw [e, integral_sub ia ((i h₃ hB₃).const_mul c), integral_const_mul, integral_add (i h₁ hB₁) (i h₂ hB₂)]
/-- **The `C²` part `ℓ_j(ω̂) g₁`** of `ℓ_j(ω̂) b_j` (split `b_j = g₁ + g₂` of `AssC2.exists_split`, cutoff of
`ℓ_j(ω̂)` near `0`): a `C²` symbol `Q` of order `2β`, equal to `ℓ_j(ω̂)(b_j - g₂)` for `|ω| ≥ 1`, whose localized
variance has `|∇v_Q(k)| ≤ K(1+|k|)^{-2β-1}` (gradient part of Lemma `lem:smooth`). -/
theorem exists_Q (j : Fin (J + 1)) :
    ∃ Q g₂ : Freq d → ℝ, ∃ CQ B KQ : ℝ, Continuous Q ∧ (∀ ω, |Q ω| ≤ CQ * (1 + ‖ω‖) ^ (-(2 * β))) ∧
      (∀ ω : Freq d, 1 ≤ ‖ω‖ → Q ω = ℓ β j (‖ω‖⁻¹ • ω) * (D.b j ω - g₂ ω)) ∧
      (∀ ω, |g₂ ω| ≤ B) ∧ (∀ ω, 2 < ‖ω‖ → g₂ ω = 0) ∧
      ∀ k, ∃ DQ : Freq d →L[ℝ] ℝ, HasFDerivAt (fun κ => locVar Q D.A κ) DQ k ∧
        ‖DQ‖ ≤ KQ * (1 + ‖k‖) ^ (-(2 * β + 1)) := by
  have M0 := M.model
  have hβ := M0.beta_pos
  have hs : ∀ i, 0 ≤ 2 * β + γ i := fun i => by linarith [M0.gamma_nonneg i]
  have hγR : ∀ i, γ i ≤ γR := fun i => by linarith [M0.gamma_le i, M0.gammaR]
  obtain ⟨g₁, g₂, hb, hg₁, -, ⟨B, hB⟩, hR⟩ := M.assC2.exists_split M0.gamma_mono.monotone hγR hs j
  have hg₁' : SymbK g₁ (2 * β) := hg₁.mono (by linarith [M0.gamma_nonneg j])
  obtain ⟨K0, hK0⟩ := hg₁'.2 0 (by norm_num)
  obtain ⟨K1, hK1⟩ := hg₁'.fderiv_bound
  obtain ⟨⟨hpC, ⟨Cp0, hp0⟩, ⟨Cp1, hp1⟩, -⟩, -, hpeq⟩ :=
    symbolBounds_cutoffTerm (g := eHom (ℓ β j)) (a := 0) (fun t ht x => eHom_smul (ℓ β j) ht x)
      (M.assD.ell_C2 β M.assD.mem j) le_rfl
  set p := cutoffTerm (eHom (ℓ β j)) 0
  have h0 : ∀ ω, |g₁ ω| ≤ |K0| * (1 + ‖ω‖) ^ (-(2 * β)) := fun ω => by
    have := hK0 ω
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Nat.cast_zero, add_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have hQC : ContDiff ℝ 2 (fun ω => p ω * g₁ ω) := hpC.mul hg₁.1
  have hQ0 : ∀ ω, |p ω * g₁ ω| ≤ |Cp0| * |K0| * (1 + ‖ω‖) ^ (-(2 * β)) := fun ω => by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul ((hp0 ω).trans (le_abs_self _)) (h0 ω) (abs_nonneg _) (abs_nonneg _)
  have hbr1 : ∀ ω : Freq d, (1 + ‖ω‖) ^ (-(2 * β)) ≤ 1 := fun ω =>
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith)
  have hQ1 : ∀ ω, ‖fderiv ℝ (fun ω => p ω * g₁ ω) ω‖ ≤
      (|Cp0| * |K1| + |K0| * |Cp1|) * (1 + ‖ω‖) ^ (-(2 * β + 1)) := by
    intro ω
    have hp' : DifferentiableAt ℝ p ω := (hpC.differentiable (by norm_num)) ω
    have hg' : DifferentiableAt ℝ g₁ ω := (hg₁.1.differentiable (by norm_num)) ω
    rw [fderiv_fun_mul hp' hg']
    have hx : 0 < 1 + ‖ω‖ := by positivity
    have e : (1 + ‖ω‖) ^ (-(2 * β)) * (1 + ‖ω‖) ^ (-((0 : ℝ) + 1)) = (1 + ‖ω‖) ^ (-(2 * β + 1)) := by
      rw [← Real.rpow_add hx]; congr 1; ring
    have a1 : ‖p ω • fderiv ℝ g₁ ω‖ ≤ |Cp0| * (|K1| * (1 + ‖ω‖) ^ (-(2 * β + 1))) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul ((hp0 ω).trans (le_abs_self _))
        ((hK1 ω).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))) (norm_nonneg _)
        (abs_nonneg _)
    have a2 : ‖g₁ ω • fderiv ℝ p ω‖ ≤ |K0| * |Cp1| * (1 + ‖ω‖) ^ (-(2 * β + 1)) := by
      rw [norm_smul, Real.norm_eq_abs, ← e]
      calc |g₁ ω| * ‖fderiv ℝ p ω‖ ≤ (|K0| * (1 + ‖ω‖) ^ (-(2 * β))) *
            (|Cp1| * (1 + ‖ω‖) ^ (-((0 : ℝ) + 1))) :=
            mul_le_mul (h0 ω) ((hp1 ω).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))
              (norm_nonneg _) (by positivity)
        _ = _ := by ring
    calc ‖p ω • fderiv ℝ g₁ ω + g₁ ω • fderiv ℝ p ω‖ ≤ ‖p ω • fderiv ℝ g₁ ω‖ + ‖g₁ ω • fderiv ℝ p ω‖ :=
          norm_add_le _ _
      _ ≤ _ := by nlinarith [a1, a2]
  obtain ⟨-, hWd, -⟩ := M.window_props
  obtain ⟨KQ, hKQ⟩ := smoothing_grad hQC (s := 2 * β) (by linarith)
    (C₀ := |Cp0| * |K0|) (fun ω => (hQ0 ω).trans
      (mul_le_of_le_one_right (by positivity) (hbr1 ω))) hQ1
    (W := fun η : Freq d => ‖D.A η‖ ^ 2) (M.model.A_cont.norm.pow 2) hWd
  refine ⟨fun ω => p ω * g₁ ω, g₂, |Cp0| * |K0|, B, KQ, hQC.continuous, hQ0, fun ω hω => ?_, hB, hR,
    fun k => ?_⟩
  · have hb' : D.b j ω = g₁ ω + g₂ ω := by rw [hb]; rfl
    show p ω * g₁ ω = _
    rw [hpeq ω (by linarith), hb']
    simp [eHom]
  · obtain ⟨hd, hn⟩ := hKQ k
    refine ⟨_, ?_, by simpa [add_assoc] using hn⟩
    have e : (fun κ => locVar (fun ω => p ω * g₁ ω) D.A κ) =
        smoothed (fun ω => p ω * g₁ ω) (fun η : Freq d => ‖D.A η‖ ^ 2) :=
      funext fun κ => locVar_eq_smoothed _ D.A κ
    rw [e]; exact hd
set_option maxHeartbeats 1000000 in
/-- **The pointwise commutator bound, gradient version**: with `c = 2log|ξ|`, `|ξ| ≥ K₀/2`,
`|∂_βb_j(ω) + c b_j(ω) - Q(ω)| ≤ K(1+|ω|)^{-2β-1}(1+|ω-ξ|)²` (`Q` the `C²` part of `ℓ_j(ω̂)b_j`): by
`∂_βb_j + c b_j - ℓ_j b_j + ℓ_j g₂ = e_{j,1} + 2(log|ξ| - log|ω|) b_j + ℓ_j g₂` for `|ω| ≥ 1`. -/
theorem P_bound (j : Fin (J + 1)) {Q g₂ : Freq d → ℝ} {CQ B : ℝ}
    (hQ : ∀ ω, |Q ω| ≤ CQ * (1 + ‖ω‖) ^ (-(2 * β)))
    (hQe : ∀ ω : Freq d, 1 ≤ ‖ω‖ → Q ω = ℓ β j (‖ω‖⁻¹ • ω) * (D.b j ω - g₂ ω))
    (hB : ∀ ω, |g₂ ω| ≤ B) (hR : ∀ ω, 2 < ‖ω‖ → g₂ ω = 0) :
    ∃ KP, ∀ ξ : Freq d, D.K₀ / 2 ≤ ‖ξ‖ → ∀ ω,
      |deriv (fun b => bF b j ω) β + 2 * Real.log ‖ξ‖ * D.b j ω - Q ω| ≤
        KP * (1 + ‖ω‖) ^ (-(2 * β + 1)) * (1 + ‖ω - ξ‖) ^ 2 := by
  have M0 := M.model
  have hβ0 : 0 ≤ β := M0.beta_pos.le
  have hK0 := M0.K0_pos
  set m₁ := D.K₀ / 2 with hm₁
  have hm₁0 : 0 < m₁ := by positivity
  obtain ⟨Kb, hKb⟩ := M0.basis.abs_b_le hβ0 M0.gamma_nonneg M0.gammaR_pos.le
  obtain ⟨Mb, hMb⟩ := M0.basis.bdd
  have hsing : ({β} : Set ℝ) ⊆ 𝓑 := Set.singleton_subset_iff.2 M.assD.mem
  obtain ⟨Cd, hCd⟩ := M.assD.deriv_bdd {β} hsing isCompact_singleton
  obtain ⟨Cl, hCl⟩ := M.assD.ell_unif {β} hsing isCompact_singleton
  obtain ⟨Ce, hCe⟩ := M.assD.log_deriv {β} hsing isCompact_singleton
  set s1 := 2 * β + 1 with hs1
  have hβ' : 0 ≤ β + 1 / 2 := by linarith
  have es1 : 2 * (β + 1 / 2) = s1 := by rw [hs1]; ring
  set c1 : ℝ := 2 ^ s1
  set K1 := |Ce| * c1 + 2 * (3 + 1 / m₁) * |Kb| + |Cl| * |B| * 3 ^ s1
  set K2 := (|Cd| + 2 * (|Real.log m₁| + 2) * |Mb| + |CQ|) * c1
  refine ⟨K1 + K2, fun ξ hξ ω => ?_⟩
  set x := ‖ω‖ with hxdef
  set δ := ‖ω - ξ‖ with hδdef
  have hδ : 0 ≤ δ := norm_nonneg _
  set u := (1 + x) ^ (-s1) with hudef
  have hu : 0 < u := Real.rpow_pos_of_pos (by positivity) _
  set r := (1 + δ) ^ 2 with hrdef
  have hr1 : 1 + δ ≤ r := by simp only [r]; nlinarith
  have hr : 1 ≤ r := by linarith
  have hK1 : 0 ≤ K1 := by positivity
  have hK2 : 0 ≤ K2 := by positivity
  have hξ0 : 0 < ‖ξ‖ := lt_of_lt_of_le hm₁0 hξ
  have hd : |deriv (fun b => bF b j ω) β| ≤ |Cd| := by
    have := hCd 1 (by norm_num) β rfl j ω
    rw [iteratedDeriv_one] at this; exact this.trans (le_abs_self _)
  have hbM : |D.b j ω| ≤ |Mb| := (hMb j ω).trans (le_abs_self _)
  have hξx : ‖ξ‖ ≤ x + δ := by
    have := norm_sub_le ω (ω - ξ); simp only [sub_sub_cancel] at this; simpa [x, δ] using this
  have hxξ : x ≤ ‖ξ‖ + δ := by
    have := norm_add_le ξ (ω - ξ); simp only [add_sub_cancel] at this; simpa [x, δ, add_comm] using this
  rcases le_or_gt 1 x with hx | hx
  · -- `|ω| ≥ 1`
    have hω0 : ω ≠ 0 := fun h => by simp [x, h] at hx; linarith
    have hx0 : 0 < x := by linarith
    have hy : ‖ω‖⁻¹ • ω ∈ sphere (0 : Freq d) 1 := by
      rw [mem_sphere_zero_iff_norm]; exact norm_smul_inv_norm hω0
    have hl : |ℓ β j (‖ω‖⁻¹ • ω)| ≤ |Cl| := by
      have := hCl β rfl j 0 (by norm_num) _ hy
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
      have hy1 : ‖‖ω‖⁻¹ • ω‖ = 1 := by simpa using hy
      rw [hy1, inv_one, one_smul] at this
      exact this.trans (le_abs_self _)
    have he : |ejOne bF ℓ β j ω| ≤ |Ce| * c1 * u := by
      have h1 := hCe β rfl j 0 (by norm_num) ω hx
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
      have e1 : x ^ (-(2 * β + γ j) - 2 - ((0 : ℕ) : ℝ)) =
          x ^ (-s1) * x ^ (-γ j) * x ^ (-(1 : ℝ)) := by
        rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; congr 1; push_cast; rw [hs1]; ring
      have h2 : x ^ (-γ j) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith [M0.gamma_nonneg j])
      have h3 : (1 + Real.log x) * x ^ (-(1 : ℝ)) ≤ 1 := by
        rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_one hx0]
        linarith [Real.log_le_sub_one_of_pos hx0]
      have h4 := rpow_norm_le_bracket (ω := ω) hβ' hx
      rw [es1] at h4
      have hl0 : 0 ≤ 1 + Real.log x := by linarith [Real.log_nonneg hx]
      have hQ' : 0 ≤ x ^ (-(2 * β + γ j) - 2 - ((0 : ℕ) : ℝ)) * (1 + Real.log x) :=
        mul_nonneg (Real.rpow_nonneg hx0.le _) hl0
      calc |ejOne bF ℓ β j ω| ≤ Ce * x ^ (-(2 * β + γ j) - 2 - ((0 : ℕ) : ℝ)) * (1 + Real.log x) := h1
        _ = Ce * (x ^ (-(2 * β + γ j) - 2 - ((0 : ℕ) : ℝ)) * (1 + Real.log x)) := by ring
        _ ≤ |Ce| * (x ^ (-(2 * β + γ j) - 2 - ((0 : ℕ) : ℝ)) * (1 + Real.log x)) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) hQ'
        _ = |Ce| * (x ^ (-s1) * x ^ (-γ j) * ((1 + Real.log x) * x ^ (-(1 : ℝ)))) := by
            rw [e1]; ring
        _ ≤ |Ce| * (x ^ (-s1) * 1 * 1) := by
            have : 0 ≤ x ^ (-s1) := Real.rpow_nonneg hx0.le _
            have : 0 ≤ x ^ (-γ j) := Real.rpow_nonneg hx0.le _
            gcongr
        _ ≤ |Ce| * (c1 * u) := by rw [mul_one, mul_one]; gcongr
        _ = _ := by ring
    have hlog : |Real.log ‖ξ‖ - Real.log x| * (1 + x) ≤ (3 + 1 / m₁) * r := by
      have h0 := tr_abs_log_sub_le hξ0 hx0
      have had : |‖ξ‖ - x| ≤ δ := by
        rw [abs_le]; constructor <;> linarith
      have a1 : |‖ξ‖ - x| / x * (1 + x) ≤ 2 * δ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hx0]
        have : |‖ξ‖ - x| * (1 + x) ≤ δ * (1 + x) := mul_le_mul_of_nonneg_right had (by linarith)
        nlinarith
      have a2 : |‖ξ‖ - x| / ‖ξ‖ * (1 + x) ≤ (1 + 1 / m₁) * r := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hξ0]
        have hm : 1 ≤ ‖ξ‖ / m₁ := (one_le_div hm₁0).2 hξ
        have e2 : ‖ξ‖ * (1 + 1 / m₁) = ‖ξ‖ + ‖ξ‖ / m₁ := by ring
        have h5 : |‖ξ‖ - x| * (1 + x) ≤ δ * (1 + ‖ξ‖ + δ) :=
          mul_le_mul had (by linarith) (by linarith) hδ
        have h6 : δ * (1 + ‖ξ‖ + δ) ≤ (1 + 1 / m₁) * r * ‖ξ‖ := by
          simp only [r]
          have : 0 ≤ ‖ξ‖ / m₁ := by positivity
          nlinarith
        linarith
      calc |Real.log ‖ξ‖ - Real.log x| * (1 + x) ≤ (|‖ξ‖ - x| / ‖ξ‖ + |‖ξ‖ - x| / x) * (1 + x) :=
            mul_le_mul_of_nonneg_right h0 (by linarith)
        _ = |‖ξ‖ - x| / x * (1 + x) + |‖ξ‖ - x| / ‖ξ‖ * (1 + x) := by ring
        _ ≤ 2 * δ + (1 + 1 / m₁) * r := add_le_add a1 a2
        _ ≤ _ := by nlinarith
    have hbK : |D.b j ω| ≤ |Kb| * (1 + x) ^ (-(2 * β)) :=
      (hKb j ω).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    have hg2 : |g₂ ω| ≤ |B| * 3 ^ s1 * u :=
      abs_le_bracket_of_compact (r := s1) (by linarith) (fun ω => (hB ω).trans (le_abs_self _)) hR ω
    have eP : deriv (fun b => bF b j ω) β + 2 * Real.log ‖ξ‖ * D.b j ω - Q ω = ejOne bF ℓ β j ω +
        2 * (Real.log ‖ξ‖ - Real.log x) * D.b j ω + ℓ β j (‖ω‖⁻¹ • ω) * g₂ ω := by
      rw [hQe ω hx]; simp only [ejOne, x]; rw [M.b_true]; ring
    have eu : (1 + x) ^ (-(2 * β)) * (1 + x)⁻¹ = u := by
      rw [hudef, ← Real.rpow_neg_one, ← Real.rpow_add (by positivity)]; congr 1; rw [hs1]; ring
    have t2 : 2 * |Real.log ‖ξ‖ - Real.log x| * |D.b j ω| ≤ 2 * (3 + 1 / m₁) * |Kb| * u * r := by
      have hx1 : 0 < 1 + x := by positivity
      have hl' : |Real.log ‖ξ‖ - Real.log x| ≤ (3 + 1 / m₁) * r * (1 + x)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hx1]; exact hlog
      calc 2 * |Real.log ‖ξ‖ - Real.log x| * |D.b j ω| ≤
            2 * ((3 + 1 / m₁) * r * (1 + x)⁻¹) * (|Kb| * (1 + x) ^ (-(2 * β))) := by gcongr
        _ = 2 * (3 + 1 / m₁) * |Kb| * ((1 + x) ^ (-(2 * β)) * (1 + x)⁻¹) * r := by ring
        _ = _ := by rw [eu]
    have hur : u ≤ u * r := le_mul_of_one_le_right hu.le hr
    calc |deriv (fun b => bF b j ω) β + 2 * Real.log ‖ξ‖ * D.b j ω - Q ω|
        = |ejOne bF ℓ β j ω + 2 * (Real.log ‖ξ‖ - Real.log x) * D.b j ω + ℓ β j (‖ω‖⁻¹ • ω) * g₂ ω| := by
          rw [eP]
      _ ≤ |ejOne bF ℓ β j ω| + 2 * |Real.log ‖ξ‖ - Real.log x| * |D.b j ω| +
          |ℓ β j (‖ω‖⁻¹ • ω)| * |g₂ ω| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul (ℓ β j _)]
          gcongr
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          rw [abs_mul, abs_mul, abs_two]
      _ ≤ |Ce| * c1 * u + 2 * (3 + 1 / m₁) * |Kb| * u * r + |Cl| * (|B| * 3 ^ s1 * u) := by
          gcongr
      _ ≤ |Ce| * c1 * (u * r) + 2 * (3 + 1 / m₁) * |Kb| * u * r + |Cl| * (|B| * 3 ^ s1 * (u * r)) := by
          gcongr
      _ = K1 * u * r := by simp only [K1]; ring
      _ ≤ (K1 + K2) * u * r := by
          have : 0 ≤ K2 * u * r := by positivity
          nlinarith
  · -- `|ω| < 1`
    have hlk : |Real.log ‖ξ‖| ≤ |Real.log m₁| + 1 + δ := by
      rcases le_or_gt 1 ‖ξ‖ with h1 | h1
      · rw [abs_of_nonneg (Real.log_nonneg h1)]
        linarith [Real.log_le_sub_one_of_pos hξ0, abs_nonneg (Real.log m₁)]
      · rw [abs_of_neg (Real.log_neg hξ0 h1)]
        linarith [Real.log_le_log hm₁0 hξ, neg_abs_le (Real.log m₁)]
    have h1 := one_le_bracket (ω := ω) hβ' hx.le
    rw [es1] at h1
    have hQ1 : |Q ω| ≤ |CQ| := by
      refine (hQ ω).trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans ?_)
      exact mul_le_of_le_one_right (abs_nonneg _)
        (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith))
    have hP1 : (1 + δ) ≤ c1 * u * r := by
      calc 1 + δ ≤ 1 * r := by linarith
        _ ≤ c1 * u * r := by gcongr
    calc |deriv (fun b => bF b j ω) β + 2 * Real.log ‖ξ‖ * D.b j ω - Q ω|
        ≤ |Cd| + 2 * (|Real.log m₁| + 1 + δ) * |Mb| + |CQ| := by
          refine (abs_sub _ _).trans ?_
          refine add_le_add ((abs_add_le _ _).trans ?_) hQ1
          rw [abs_mul, abs_mul, abs_two]
          gcongr
      _ ≤ (|Cd| + 2 * (|Real.log m₁| + 2) * |Mb| + |CQ|) * (1 + δ) := by
          have : 0 ≤ (|Cd| + 2 * (|Real.log m₁| + 1) * |Mb| + |CQ|) * δ + 2 * |Mb| := by positivity
          nlinarith
      _ ≤ (|Cd| + 2 * (|Real.log m₁| + 2) * |Mb| + |CQ|) * (c1 * u * r) :=
          mul_le_mul_of_nonneg_left hP1 (by positivity)
      _ = K2 * u * r := by rw [show K2 = (|Cd| + 2 * (|Real.log m₁| + 2) * |Mb| + |CQ|) * c1 from rfl]; ring
      _ ≤ (K1 + K2) * u * r := by
          have : 0 ≤ K1 * u * r := by positivity
          nlinarith
set_option maxHeartbeats 2000000 in
/-- **The gradient of `v_{∂_βb_j}/B_0`**: for `|ξ| ≥ K₀/2`, `|∇(v_{∂_βb_j}/B_0)(ξ)| ≤ K(1+|ξ|)^{-1}` (gradient
version of the commutator estimate: with `c = 2log|ξ|`, `v_{∂_βb_j} = v_P + v_Q - c B_j`, where `|∇v_P|, |∇v_Q| ≲
(1+|ξ|)^{-2β-1}`, `|v_P + v_Q| ≲ (1+|ξ|)^{-2β}`, and `c ∇(B_j/B_0) = O(log|ξ| |ξ|^{-γ_j-1})`, `= 0` for `j = 0`). -/
theorem dF_bound (j : Fin (J + 1)) : ∃ K, ∀ ξ : Freq d, D.K₀ / 2 ≤ ‖ξ‖ → ∃ Dξ : Freq d →L[ℝ] ℝ,
    HasFDerivAt (fun κ => locVar (fun ω => deriv (fun b => bF b j ω) β) D.A κ / locVar (D.b 0) D.A κ) Dξ ξ ∧
      ‖Dξ‖ ≤ K * (1 + ‖ξ‖)⁻¹ := by
  have M0 := M.model
  have hβ := M0.beta_pos
  have hK0 := M0.K0_pos
  set m₁ := D.K₀ / 2 with hm₁
  have hm₁0 : 0 < m₁ := by positivity
  obtain ⟨Q, g₂, CQ, B, KQ, hQc, hQ, hQe, hB, hR, hDQ⟩ := M.exists_Q j
  obtain ⟨KP, hKP⟩ := M.P_bound j hQ hQe hB hR
  obtain ⟨hW1, hWd, hWd'⟩ := M.window_props
  set W := fun η : Freq d => ‖D.A η‖ ^ 2 with hWdef
  obtain ⟨KG, hKG0, hKG⟩ := tr_norm_integral_kernel_le hWd' (s := 2 * β + 1) (p := 2) (by linarith) (by norm_num)
  obtain ⟨KV, hKV0, hKV⟩ := tr_norm_integral_kernel_le hWd (s := 2 * β) (p := 2) (by linarith) (by norm_num)
  simp_rw [Real.rpow_two] at hKG hKV
  choose Kg Dg hDg hKg using fun i => M0.B_grad (M0.basisRegular M.assC2) i
  choose Kb hKb using M0.B_bracket
  obtain ⟨c0, hc0, hB0⟩ := M0.B0_lower
  obtain ⟨Mb, hMb⟩ := M0.basis.bdd
  have hsing : ({β} : Set ℝ) ⊆ 𝓑 := Set.singleton_subset_iff.2 M.assD.mem
  obtain ⟨Cd, hCd⟩ := M.assD.deriv_bdd {β} hsing isCompact_singleton
  have hd : ∀ ω, |deriv (fun b => bF b j ω) β| ≤ |Cd| := fun ω => by
    have := hCd 1 (by norm_num) β rfl j ω
    rw [iteratedDeriv_one] at this; exact this.trans (le_abs_self _)
  have hγ0 := M0.gamma_zero
  have hγj := M0.gamma_nonneg j
  set Lj := 2 * (|Real.log m₁| * m₁ ^ (-γ j) + 1 / γ j)
  have hLj : 0 ≤ Lj := by positivity
  set K := (KG * |KP| + |KQ|) / c0 + KV * (|KP| + |CQ|) * |Kg 0| / c0 ^ 2 +
    Lj * (|Kg j| / c0 + |Kb j| * |Kg 0| / c0 ^ 2)
  refine ⟨K, fun ξ hξ => ?_⟩
  have hξ0 : 0 < ‖ξ‖ := lt_of_lt_of_le hm₁0 hξ
  set c := 2 * Real.log ‖ξ‖ with hc
  set dB := fun ω => deriv (fun b => bF b j ω) β with hdB
  set P := fun ω => dB ω + c * D.b j ω - Q ω with hPdef
  have hdBm : Measurable dB := M.measurable_deriv_b j
  have hbm : Measurable (D.b j) := M0.basis.meas j
  have hPm : Measurable P := (hdBm.add (hbm.const_mul c)).sub hQc.measurable
  have hQ1 : ∀ ω, |Q ω| ≤ |CQ| := fun ω => (hQ ω).trans
    ((mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans (mul_le_of_le_one_right (abs_nonneg _)
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith))))
  have hbM : ∀ ω, |D.b j ω| ≤ |Mb| := fun ω => (hMb j ω).trans (le_abs_self _)
  have hPB : ∀ ω, |P ω| ≤ |Cd| + |c| * |Mb| + |CQ| := fun ω => by
    simp only [P]
    refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (hd ω) ?_)) (hQ1 ω))
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hbM ω) (abs_nonneg _)
  -- the derivatives
  have hP := M.locVar_hasFDerivAt hPm hPB ξ
  obtain ⟨DQ, hQd, hQn⟩ := hDQ ξ
  have hN : HasFDerivAt (fun κ => locVar dB D.A κ)
      ((-∫ ω, P ω • fderiv ℝ W (ω - ξ)) + DQ - c • Dg j ξ) ξ := by
    have h := (hP.add hQd).sub ((hDg j ξ).const_mul c)
    have e : (fun κ => locVar dB D.A κ) =
        fun κ => locVar P D.A κ + locVar Q D.A κ - c * locVar (D.b j) D.A κ := by
      funext κ
      rw [← M.locVar_add_sub hPm hQc.measurable hbm hPB hQ1 hbM c κ]
      congr 1; funext ω; simp only [P]; ring
    rw [e]; exact h
  have hB0pos : 0 < locVar (D.b 0) D.A ξ := lt_of_lt_of_le (by positivity) (hB0 ξ)
  have hF := tr_hasFDerivAt_div hN (hDg 0 ξ) hB0pos.ne'
  refine ⟨_, hF, ?_⟩
  -- notation
  set b := locVar (D.b 0) D.A ξ
  set vP := locVar P D.A ξ
  set vQ := locVar Q D.A ξ
  set Bj := locVar (D.b j) D.A ξ
  set DP := -∫ ω, P ω • fderiv ℝ W (ω - ξ)
  set D0 := Dg 0 ξ
  set Dj := Dg j ξ
  have hNξ : locVar dB D.A ξ = vP + vQ - c * Bj := by
    rw [← M.locVar_add_sub hPm hQc.measurable hbm hPB hQ1 hbM c ξ]
    congr 1; funext ω; simp only [P]; ring
  set T := b⁻¹ • Dj - (Bj / b ^ 2) • D0
  have eD : b⁻¹ • (DP + DQ - c • Dj) - (locVar dB D.A ξ / b ^ 2) • D0 =
      b⁻¹ • (DP + DQ) - ((vP + vQ) / b ^ 2) • D0 - c • T := by
    rw [hNξ]; ext v; simp only [T]; simp; ring
  rw [eD]
  -- the scales
  set X := 1 + ‖ξ‖
  have hX : 0 < X := by positivity
  set e := X ^ (-(2 * β))
  have he : 0 < e := Real.rpow_pos_of_pos hX _
  set ι := X⁻¹
  have hι : 0 < ι := inv_pos.2 hX
  have hb : c0 * e ≤ b := hB0 ξ
  have hce : 0 < c0 * e := by positivity
  have hbinv : b⁻¹ ≤ (c0 * e)⁻¹ := inv_anti₀ hce hb
  have hb2 : (b ^ 2)⁻¹ ≤ ((c0 * e) ^ 2)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ hce.le hb 2)
  have r1 : X ^ (-(2 * β + 1)) = e * ι := by
    simp only [e, ι]; rw [← Real.rpow_neg_one, ← Real.rpow_add hX]; congr 1; ring
  have rj1 : X ^ (-(2 * β + γ j + 1)) = e * X ^ (-γ j) * ι := by
    simp only [e, ι]; rw [← Real.rpow_neg_one, ← Real.rpow_add hX, ← Real.rpow_add hX]; congr 1; ring
  have rj : X ^ (-(2 * β + γ j)) = e * X ^ (-γ j) := by
    simp only [e]; rw [← Real.rpow_add hX]; congr 1; ring
  have hY : 0 < X ^ (-γ j) := Real.rpow_pos_of_pos hX _
  -- the pieces
  have hPk : ∀ ω, |P ω| ≤ |KP| * (1 + ‖ω‖) ^ (-(2 * β + 1)) * (1 + ‖ω - ξ‖) ^ 2 := fun ω =>
    (hKP ξ hξ ω).trans (by gcongr; exact le_abs_self _)
  have hDP : ‖DP‖ ≤ KG * |KP| * (e * ι) := by
    simp only [DP, norm_neg]; rw [← r1]; exact hKG P |KP| ξ hPk
  have hDQ' : ‖DQ‖ ≤ |KQ| * (e * ι) := by
    rw [← r1]; exact hQn.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have hD0 : ‖D0‖ ≤ |Kg 0| * (e * ι) := by
    have := hKg 0 ξ; rw [hγ0, add_zero, r1] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have hloc : ∀ g : Freq d → ℝ, locVar g D.A ξ = ∫ ω, g ω • W (ω - ξ) := fun g => by
    simp only [locVar, smul_eq_mul, W]
  have hbr : ∀ ω : Freq d, (1 + ‖ω‖) ^ (-(2 * β + 1)) ≤ (1 + ‖ω‖) ^ (-(2 * β)) := fun ω =>
    Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg ω]) (by linarith)
  have hvP : |vP| ≤ KV * |KP| * e := by
    rw [← Real.norm_eq_abs]; simp only [vP]; rw [hloc]
    exact hKV P |KP| ξ fun ω => (hPk ω).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hbr ω) (abs_nonneg _)) (by positivity))
  have hvQ : |vQ| ≤ KV * |CQ| * e := by
    rw [← Real.norm_eq_abs]; simp only [vQ]; rw [hloc]
    refine hKV Q |CQ| ξ fun ω => (hQ ω).trans ?_
    have h1 : 1 ≤ (1 + ‖ω - ξ‖) ^ 2 := one_le_pow₀ (by linarith [norm_nonneg (ω - ξ)])
    calc CQ * (1 + ‖ω‖) ^ (-(2 * β)) ≤ |CQ| * (1 + ‖ω‖) ^ (-(2 * β)) * 1 := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  -- the term `c T`
  have hT : |c| * ‖T‖ ≤ Lj * (|Kg j| / c0 + |Kb j| * |Kg 0| / c0 ^ 2) * ι := by
    by_cases hj : j = 0
    · subst hj
      have hDD : Dj = D0 := HasFDerivAt.unique (hDg 0 ξ) (hDg 0 ξ)
      have hT0 : T = 0 := by
        simp only [T, hDD, Bj, b]
        rw [show locVar (D.b 0) D.A ξ / locVar (D.b 0) D.A ξ ^ 2 = (locVar (D.b 0) D.A ξ)⁻¹ by
          field_simp]
        simp
      rw [hT0, norm_zero, mul_zero]; positivity
    · have hγpos : 0 < γ j := by
        rw [← hγ0]; exact M0.gamma_mono (Fin.pos_iff_ne_zero.2 hj)
      have hcY : |c| * X ^ (-γ j) ≤ Lj := by
        have h1 := abs_log_mul_rpow_le hm₁0 hξ hγpos
        have h2 : X ^ (-γ j) ≤ ‖ξ‖ ^ (-γ j) :=
          Real.rpow_le_rpow_of_nonpos hξ0 (by simp only [X]; linarith) (by linarith)
        simp only [c, Lj]
        rw [abs_mul, abs_two, mul_assoc]
        gcongr
        exact (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)).trans h1
      have hDj : ‖Dj‖ ≤ |Kg j| * (e * X ^ (-γ j) * ι) := by
        have := hKg j ξ; rw [rj1] at this
        exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
      have hBj : |Bj| ≤ |Kb j| * (e * X ^ (-γ j)) := by
        have := hKb j ξ; rw [rj] at this
        exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
      have hTn : ‖T‖ ≤ (|Kg j| / c0 + |Kb j| * |Kg 0| / c0 ^ 2) * (X ^ (-γ j) * ι) := by
        simp only [T]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos hB0pos, abs_div,
          abs_of_pos (by positivity : 0 < b ^ 2), div_eq_mul_inv |Bj|]
        calc b⁻¹ * ‖Dj‖ + |Bj| * (b ^ 2)⁻¹ * ‖D0‖ ≤ (c0 * e)⁻¹ * (|Kg j| * (e * X ^ (-γ j) * ι)) +
              (|Kb j| * (e * X ^ (-γ j))) * ((c0 * e) ^ 2)⁻¹ * (|Kg 0| * (e * ι)) := by
              gcongr
          _ = _ := by field_simp
      calc |c| * ‖T‖ ≤ |c| * ((|Kg j| / c0 + |Kb j| * |Kg 0| / c0 ^ 2) * (X ^ (-γ j) * ι)) :=
            mul_le_mul_of_nonneg_left hTn (abs_nonneg _)
        _ = (|c| * X ^ (-γ j)) * (|Kg j| / c0 + |Kb j| * |Kg 0| / c0 ^ 2) * ι := by ring
        _ ≤ Lj * (|Kg j| / c0 + |Kb j| * |Kg 0| / c0 ^ 2) * ι := by gcongr
  -- assembly
  have t1 : ‖b⁻¹ • (DP + DQ)‖ ≤ (KG * |KP| + |KQ|) / c0 * ι := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hB0pos]
    calc b⁻¹ * ‖DP + DQ‖ ≤ (c0 * e)⁻¹ * (KG * |KP| * (e * ι) + |KQ| * (e * ι)) := by
          gcongr; exact (norm_add_le _ _).trans (add_le_add hDP hDQ')
      _ = _ := by field_simp
  have t2 : ‖((vP + vQ) / b ^ 2) • D0‖ ≤ KV * (|KP| + |CQ|) * |Kg 0| / c0 ^ 2 * ι := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < b ^ 2), div_eq_mul_inv]
    calc |vP + vQ| * (b ^ 2)⁻¹ * ‖D0‖ ≤ (KV * |KP| * e + KV * |CQ| * e) * ((c0 * e) ^ 2)⁻¹ *
          (|Kg 0| * (e * ι)) := by
          gcongr; exact (abs_add_le _ _).trans (add_le_add hvP hvQ)
      _ = _ := by field_simp
  calc ‖b⁻¹ • (DP + DQ) - ((vP + vQ) / b ^ 2) • D0 - c • T‖
      ≤ ‖b⁻¹ • (DP + DQ)‖ + ‖((vP + vQ) / b ^ 2) • D0‖ + |c| * ‖T‖ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul c T, Real.norm_eq_abs]
        gcongr; exact norm_sub_le _ _
    _ ≤ (KG * |KP| + |KQ|) / c0 * ι + KV * (|KP| + |CQ|) * |Kg 0| / c0 ^ 2 * ι +
        Lj * (|Kg j| / c0 + |Kb j| * |Kg 0| / c0 ^ 2) * ι := by gcongr
    _ = K * ι := by simp only [K]; ring
/-- **The field `grad` of `ExtRegressorCoreD`** (Theorem `thm:unknownbeta`, `|∇λ(k)| ≤ C/|k|`):
`|λ^c_N(k) - λ^c_N(ℓ)| ≤ C|k-ℓ|(1+|k|)^{-1}` on `𝒦_N` for `|k-ℓ| ≤ |k|/2`. -/
theorem grad : ∃ C, ∀ N, ∀ k ∈ D.K N, ∀ l ∈ D.K N,
    ‖latticePt d (2 * π / D.L) (k - l)‖ ≤ ‖latticePt d (2 * π / D.L) k‖ / 2 →
    |D.lamC bF β μ N k - D.lamC bF β μ N l| ≤
      C * ‖latticePt d (2 * π / D.L) (k - l)‖ * (1 + ‖latticePt d (2 * π / D.L) k‖)⁻¹ := by
  choose K hK using M.dF_bound
  set Λ : Freq d → ℝ := fun κ => ∑ j, μ j *
    (locVar (fun ω => deriv (fun b => bF b j ω) β) D.A κ / locVar (D.b 0) D.A κ)
  have hΛ : ∀ κ : Freq d, D.K₀ / 2 ≤ ‖κ‖ → ∃ Dκ : Freq d →L[ℝ] ℝ, HasFDerivAt Λ Dκ κ ∧
      ‖Dκ‖ ≤ (∑ j, |μ j| * K j) * (1 + ‖κ‖)⁻¹ := by
    intro κ hκ
    choose Dj hDj hDjn using fun j => hK j κ hκ
    refine ⟨∑ j, μ j • Dj j, ?_, ?_⟩
    · have := HasFDerivAt.sum (u := Finset.univ) (fun j _ => (hDj j).const_mul (μ j))
      convert this using 1
      funext y; simp [Λ]
    · refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_smul, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hDjn j) (abs_nonneg _)
  refine ⟨2 * (∑ j, |μ j| * K j), fun N k hk l hl hkl => ?_⟩
  have hx := M.model.mem_K hk
  have e : ∀ m : Fin d → ℤ, D.lamC bF β μ N m = Λ (freqPt D.L m) + 2 * μ 0 * Real.log (D.R N) := by
    intro m
    simp only [ContDesign.lamC, Λ]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [M.dBb_eq j m, M.Bb_true 0 m, mul_div_assoc]; rfl
  have hsub : latticePt d (2 * π / D.L) (k - l) = freqPt D.L k - freqPt D.L l := (freqPt_sub' D.L k l).symm
  rw [hsub] at hkl ⊢
  change ‖freqPt D.L k - freqPt D.L l‖ ≤ ‖freqPt D.L k‖ / 2 at hkl
  change _ ≤ _ * _ * (1 + ‖freqPt D.L k‖)⁻¹
  rw [e k, e l, add_sub_add_right_eq_sub]
  have := tr_abs_sub_le_of_grad hΛ (k := freqPt D.L k) (l := freqPt D.L l) (by linarith) hkl
  refine this.trans (le_of_eq ?_)
  ring

end ContModelD

end Microergodic
