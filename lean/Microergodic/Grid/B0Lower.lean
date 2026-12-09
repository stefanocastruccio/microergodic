import Mathlib
import Microergodic.Grid.WindowDecay
import Microergodic.Grid.C1C3

/-!
# `B^h_0(k) ≥ c|k|^{-2β}` from a lower bound on the mass of the grid window
(paper: Section `app:grid`, item 2 of "Uniform versions": "`v_k^h ≥ c|k|^{-2β}`: by `f_h ≥ f`,
item 1 and Lemma `lem:peetre`, `v^h_k ≥ c f(k)∫_{|η|≤1}(1+|η|)^{-2β}|χ̂(η)|²dη - O(h^M)`, and the integral is
positive because `χ̂ ≢ 0` on any open set"; the same argument for `b_0`, Assumption `ass:C`)

`B0_lower_of_mass`: if the weighted mass of the window `m_N = ∫(1+|η|)^{-2β}|T_N(η)|² dη` is eventually `≥ c > 0`
(the paper's "the integral is positive", uniformly in `h`; this is the Riemann-sum statement `T_N → χ̂`), then
`B^h_0(k) ≥ c'|k|^{-2β}` on `𝒦_N`, eventually. Proof: `B^h_0(k) ≥ ½∫ b_0(ω)|T_N(ω-k)|²`, `b_0 ≥ c₁(1+|ω|)^{-2β}`,
Peetre `(1+|ω|)^{-2β} ≥ (1+|k|)^{-2β}(1+|ω-k|)^{-2β}`, translation invariance, `1+|k| ≤ (1+1/K₀)|k|`.

`GridModelPaper.windowFacts`: the model and the mass bound give `GridWindowFacts`.
-/

open MeasureTheory Filter GaussianLean
open scoped Real Topology

namespace Microergodic

variable {d J : ℕ}

/-- The weighted mass of the grid window, `∫(1+|η|)^{-2β}|T_N(η)|² dη`. -/
noncomputable def GridDesign.windowMass (D : GridDesign d J) (β : ℝ) (N : ℕ) : ℝ :=
  ∫ η, (1 + ‖η‖) ^ (-(2 * β)) * ‖D.T N η‖ ^ 2

lemma integrable_bdd_cont (D : GridDesign d J) {g : Freq d → ℝ} (hg : Integrable g) (N : ℕ) (k : Freq d) :
    Integrable fun ω => g ω * ‖D.T N (ω - k)‖ ^ 2 :=
  integrable_mul_of_continuous_bdd hg
    (((continuous_trigSum _ _).comp (continuous_id.sub continuous_const)).norm.pow 2)
    (fun ω => by rw [abs_of_nonneg (by positivity)]; exact norm_T_sq_le D N _)

namespace GridModelPaper

variable {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : GridModelPaper D f μ e β γ γR)
include M

/-- **`B^h_0(k) ≥ c|k|^{-2β}`** from the window mass. -/
theorem B0_lower_of_mass (hmass : ∃ c > 0, ∀ᶠ N in atTop, c ≤ D.windowMass β N) :
    ∃ c > 0, ∀ᶠ N in atTop, ∀ k ∈ D.K N, c * ‖freqPt D.L k‖ ^ (-(2 * β)) ≤ D.B0 N k := by
  obtain ⟨c, hc, hev⟩ := hmass
  obtain ⟨c₁, c₂, hc₁, hb0⟩ := M.basis.b0_asymp
  have hβ := M.beta_nonneg
  have hK0 := M.design.K0_pos
  set q := (1 + 1 / D.K₀) ^ (-(2 * β))
  have hq : 0 < q := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨c₁ / 2 * c * q, by positivity, ?_⟩
  filter_upwards [hev] with N hN k hk
  set x := freqPt D.L k
  have hx := M.freq_pos hk
  have hxK := (norm_freq_bounds D M.design.L_pos hk).1
  have hw : Integrable fun η : Freq d => (1 + ‖η‖) ^ (-(2 * β)) :=
    integrable_bracket M.two_beta
  have hb0i := M.b_int 0
  -- `B_0 ≥ ½ ∫ b_0 |T(ω-k)|²`
  have h1 : (∫ ω, D.b 0 ω * ‖D.T N (ω - x)‖ ^ 2) / 2 ≤ D.B0 N k := by
    have := gridB_eq_window D hb0i N x
    simp only [GridDesign.B0]; rw [this, ← integral_div]
    refine integral_mono (integrable_bdd_cont D hb0i N x |>.div_const _) ?_ fun ω => ?_
    · have i2 := integrable_bdd_cont D hb0i N (-x)
      refine ((integrable_bdd_cont D hb0i N x).add i2).div_const 2 |>.congr
        (Eventually.of_forall fun ω => ?_)
      simp only [sub_neg_eq_add, Pi.add_apply]; ring
    · have hb := (M.basis.b0_pos ω).le
      simp only
      have : 0 ≤ D.b 0 ω * ‖D.T N (ω + x)‖ ^ 2 := by positivity
      nlinarith
  -- `b_0 ≥ c₁(1+|ω|)^{-2β} ≥ c₁(1+|k|)^{-2β}(1+|ω-k|)^{-2β}`
  have h2 : c₁ * (1 + ‖x‖) ^ (-(2 * β)) * D.windowMass β N ≤ ∫ ω, D.b 0 ω * ‖D.T N (ω - x)‖ ^ 2 := by
    have e : D.windowMass β N = ∫ ω, (1 + ‖ω - x‖) ^ (-(2 * β)) * ‖D.T N (ω - x)‖ ^ 2 :=
      (integral_sub_right_eq_self (fun η => (1 + ‖η‖) ^ (-(2 * β)) * ‖D.T N η‖ ^ 2) x).symm
    rw [e, ← integral_const_mul]
    refine integral_mono ((integrable_bdd_cont D (hw.comp_sub_right x) N x).const_mul _)
      (integrable_bdd_cont D hb0i N x) fun ω => ?_
    have hp := peetre_rpow_abs x ω (2 * β)
    rw [abs_of_nonneg (by linarith), norm_sub_rev] at hp
    have hlow := (hb0 ω).1
    have hT : 0 ≤ ‖D.T N (ω - x)‖ ^ 2 := by positivity
    have hpos : 0 < (1 + ‖ω - x‖) ^ (2 * β) := Real.rpow_pos_of_pos (by positivity) _
    have hinv : (1 + ‖ω - x‖) ^ (-(2 * β)) = ((1 + ‖ω - x‖) ^ (2 * β))⁻¹ :=
      Real.rpow_neg (by positivity) _
    have key : (1 + ‖x‖) ^ (-(2 * β)) * (1 + ‖ω - x‖) ^ (-(2 * β)) ≤ (1 + ‖ω‖) ^ (-(2 * β)) := by
      rw [hinv, ← div_eq_mul_inv, div_le_iff₀ hpos]; linarith [mul_comm ((1 + ‖ω - x‖) ^ (2 * β)) ((1 + ‖ω‖) ^ (-(2 * β)))]
    simp only
    calc c₁ * (1 + ‖x‖) ^ (-(2 * β)) * ((1 + ‖ω - x‖) ^ (-(2 * β)) * ‖D.T N (ω - x)‖ ^ 2)
        = c₁ * ((1 + ‖x‖) ^ (-(2 * β)) * (1 + ‖ω - x‖) ^ (-(2 * β))) * ‖D.T N (ω - x)‖ ^ 2 := by ring
      _ ≤ c₁ * (1 + ‖ω‖) ^ (-(2 * β)) * ‖D.T N (ω - x)‖ ^ 2 := by gcongr
      _ ≤ D.b 0 ω * ‖D.T N (ω - x)‖ ^ 2 := mul_le_mul_of_nonneg_right hlow hT
  -- `(1+|k|)^{-2β} ≥ q |k|^{-2β}`
  have h3 : q * ‖x‖ ^ (-(2 * β)) ≤ (1 + ‖x‖) ^ (-(2 * β)) := by
    have e : 1 + ‖x‖ ≤ (1 + 1 / D.K₀) * ‖x‖ := by
      rw [add_mul, one_mul, one_div, inv_mul_eq_div, add_comm]
      have : 1 ≤ ‖x‖ / D.K₀ := by rw [le_div_iff₀ hK0]; linarith
      linarith
    calc q * ‖x‖ ^ (-(2 * β)) = ((1 + 1 / D.K₀) * ‖x‖) ^ (-(2 * β)) := by
          rw [Real.mul_rpow (by positivity) hx.le]
      _ ≤ (1 + ‖x‖) ^ (-(2 * β)) := Real.rpow_le_rpow_of_nonpos (by positivity) e (by linarith)
  have hp1 : 0 ≤ (1 + ‖x‖) ^ (-(2 * β)) := (Real.rpow_pos_of_pos (by positivity) _).le
  calc c₁ / 2 * c * q * ‖x‖ ^ (-(2 * β)) = c₁ / 2 * c * (q * ‖x‖ ^ (-(2 * β))) := by ring
    _ ≤ c₁ / 2 * c * (1 + ‖x‖) ^ (-(2 * β)) := by gcongr
    _ ≤ c₁ / 2 * D.windowMass β N * (1 + ‖x‖) ^ (-(2 * β)) := by gcongr
    _ = (c₁ * (1 + ‖x‖) ^ (-(2 * β)) * D.windowMass β N) / 2 := by ring
    _ ≤ (∫ ω, D.b 0 ω * ‖D.T N (ω - x)‖ ^ 2) / 2 := by gcongr
    _ ≤ D.B0 N k := h1

/-- The model and the window-mass bound give `GridWindowFacts`. -/
theorem windowFacts (hmass : ∃ c > 0, ∀ᶠ N in atTop, c ≤ D.windowMass β N) : GridWindowFacts D β where
  window_decay := M.design.window_decay
  B0_lower := M.B0_lower_of_mass hmass

end GridModelPaper

end Microergodic
