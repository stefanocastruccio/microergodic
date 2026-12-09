import Mathlib
import Microergodic.Theorem4.PilotMean
import Microergodic.Theorem3.AsymptoticNormality
import Microergodic.Theorem4.LogMean

/-!
# The deterministic expansion of `log v_k` (`LogVarRatio`, `LogVarExpansion`)
(paper: proof of Lemma `lem:pilot`, "Deterministic part", and of Lemma `lem:ratiopilot`:
"`v_k = ‖χ̂‖²c₀(θ, k/|k|)|k|^{-2β}{1 + O(|k|^{-min(γ₁,2)})}`")

With `I_W = ∫|χ̂|²` and the main term `G(κ) = μ₀ I_W e₀(κ/|κ|)|κ|^{-2β}`, for `0 < m ≤ min(2, γ_{J+1}, γ_j (j ≥ 1))`:

* `ContModelPaper.locVar_main`: `|v(κ) - G(κ)| ≤ C|κ|^{-2β-m}` for `|κ| ≥ R₁`, from `v = μ₀B₀ + ∑_{j≥1}μ_jB_j + v_{R̃}`,
  Lemma `lem:smooth` with rate for `B₀` (`|B₀(κ) - I_W b₀(κ)| ≤ K(1+|κ|)^{-2β-2}`, `lem_smooth` with the `C²` split of
  `b₀`), the jet expansion of `b₀` (Assumption `ass:C`), and Peetre for `B_j`, `j ≥ 1`, and `v_{R̃}`;
* `ContModelPaper.logVar_main`: `|log v(κ) - log G(κ)| ≤ C|κ|^{-m}` for `|κ| ≥ R₂`;
* `ContModelPaper.logVarRatio`: **`LogVarRatio D f β m`** (any direction dependence: `G(2κ)/G(κ) = 2^{-2β}`);
* `ContModelPaper.logVarExpansion`: **`LogVarExpansion D f β m`** when `e₀` is constant on the sphere (isotropic case).
-/

open MeasureTheory Filter Set GaussianLean Metric
open scoped Topology

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d J : ℕ}

lemma one_add_rpow_neg_le {x a : ℝ} (hx : 0 < x) (ha : 0 ≤ a) : (1 + x) ^ (-a) ≤ x ^ (-a) :=
  Real.rpow_le_rpow_of_nonpos hx (by linarith) (by linarith)

lemma rpow_neg_mono {x a b : ℝ} (hx : 1 ≤ x) (hab : a ≤ b) : x ^ (-b) ≤ x ^ (-a) :=
  Real.rpow_le_rpow_of_exponent_le hx (by linarith)

namespace ContModelPaper

variable {D : ContDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : ContModelPaper D f μ e β γ γR)
include M

/-- `I_W = ∫|χ̂|² > 0`. -/
lemma window_pos : 0 < ∫ η, ‖D.A η‖ ^ 2 := by
  have hint : Integrable fun η : Freq d => ‖D.A η‖ ^ 2 := by
    have := integrable_weight_normSq M.A_rapid M.A_cont 0; simpa using this
  have hc : Continuous fun η : Freq d => ‖D.A η‖ ^ 2 := M.A_cont.norm.pow 2
  rw [integral_pos_iff_support_of_nonneg (fun η => sq_nonneg _) hint]
  obtain ⟨η, hη⟩ := M.chi_ne
  have hopen : IsOpen (Function.support fun η : Freq d => ‖D.A η‖ ^ 2) := hc.isOpen_support
  refine hopen.measure_pos volume ⟨η, ?_⟩
  simp only [Function.mem_support]; positivity
/-- `e₀ ≥ c > 0` on the sphere. -/
lemma e0_lower : ∃ c > 0, ∀ y ∈ sphere (0 : Freq d) 1, c ≤ e 0 y := by
  obtain ⟨y0, hy0, -⟩ := M.basis.e_ne 0
  obtain ⟨y, hy, hmin⟩ := (isCompact_sphere (0 : Freq d) 1).exists_isMinOn ⟨y0, hy0⟩ (M.basis.e_cont 0)
  exact ⟨e 0 y, M.basis.e0_pos y hy, fun z hz => hmin hz⟩
/-- **Lemma `lem:smooth` with rate for `B₀`**: `|B₀(κ) - I_W b₀(κ)| ≤ K(1+|κ|)^{-2β-2}`, `|κ| > R`. -/
lemma B0_value (H : AssC2 D.b e β γ γR) : ∃ K R, ∀ κ : Freq d, R < ‖κ‖ →
    |locVar (D.b 0) D.A κ - (∫ η, ‖D.A η‖ ^ 2) * D.b 0 κ| ≤ K * (1 + ‖κ‖) ^ (-(2 * β + 2)) := by
  obtain ⟨g₁, g₂, C₀, C₁, C₂, B, R, hb, hg₁, h0, h1, h2, hg₂m, hB, hR⟩ := M.basisRegular H 0
  obtain ⟨hW1, hWd, hWd', hWe⟩ := taperWindow_props M.chiC_smooth M.chiC_compact
  have hs : 0 ≤ (2 * β + γ 0) + 1 := by linarith [M.beta_pos, M.gamma_nonneg 0]
  obtain ⟨⟨K, hK⟩, -⟩ := lem_smooth (s := 2 * β + γ 0) hs hg₁ h0 (by simpa [add_assoc] using h1)
    (by simpa [add_assoc] using h2) hg₂m hB hR hW1 hWd hWd' hWe
  refine ⟨K, R, fun κ hκ => ?_⟩
  have heq : locVar (D.b 0) D.A κ =
      smoothed (fun ω => g₁ ω + g₂ ω) (fun η => ‖paperFT (fun t => (D.χ t : ℂ)) η‖ ^ 2) κ := by
    rw [smoothed_eq_shift, locVar, hb]; rfl
  have hb0 : D.b 0 κ = g₁ κ + g₂ κ := by rw [hb]; rfl
  have := hK κ hκ
  rw [M.gamma_zero, add_zero] at this
  rw [heq, hb0]
  simpa [ContDesign.A, add_assoc] using this
omit M in
lemma abs_jetTerm_le {i : Fin (J + 1)} {Me s : ℝ} (hMe : ∀ y ∈ sphere (0 : Freq d) 1, |e i y| ≤ Me)
    {κ : Freq d} (hκ : κ ≠ 0) : |jetTerm (e i) s κ| ≤ Me * ‖κ‖ ^ (-s) := by
  unfold jetTerm
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (norm_pos_iff.2 hκ) _)]
  exact mul_le_mul_of_nonneg_right (hMe _ (normalize_mem_sphere hκ)) (Real.rpow_nonneg (norm_nonneg _) _)
/-- **`|v(κ) - μ₀I_W e₀(κ/|κ|)|κ|^{-2β}| ≤ C|κ|^{-2β-m}`** for `|κ| ≥ R₁`. -/
theorem locVar_main (H : AssC2 D.b e β γ γR) {m : ℝ} (hm0 : 0 ≤ m) (hm2 : m ≤ 2) (hmR : m ≤ γR)
    (hmj : ∀ j, j ≠ 0 → m ≤ γ j) : ∃ C R₁, 1 ≤ R₁ ∧ ∀ κ : Freq d, R₁ ≤ ‖κ‖ →
      |locVar f D.A κ - μ 0 * (∫ η, ‖D.A η‖ ^ 2) * jetTerm (e 0) (2 * β) κ| ≤ C * ‖κ‖ ^ (-(2 * β + m)) := by
  obtain ⟨K0, R0, hK0⟩ := M.B0_value H
  obtain ⟨T, Cx, hT1, hT0, hexp⟩ := M.basis.expansion
  obtain ⟨Me, hMe0, hMe⟩ := M.e_bound
  choose KB hKB using fun j => M.B_bracket j
  obtain ⟨KR, hKR⟩ := M.rem_bracket
  have hRm : AEStronglyMeasurable (f - ∑ j, μ j • D.b j) := by
    refine (M.density.meas.sub ?_).aestronglyMeasurable
    have e : (∑ j, μ j • D.b j) = fun ω => ∑ j, μ j * D.b j ω := by
      funext ω; simp [Finset.sum_apply]
    rw [e]
    exact Finset.measurable_sum _ fun j _ => (M.basis.meas j).const_mul (μ j)
  obtain ⟨KR', hKR'⟩ := locVar_abs_le_bracket M.A_rapid M.A_cont hRm
    (by linarith [M.beta_pos, M.gammaR_pos]) hKR
  set Iw := ∫ η, ‖D.A η‖ ^ 2
  have hIw : 0 < Iw := M.window_pos
  have hβ := M.beta_pos
  refine ⟨|μ 0| * |K0| + |μ 0| * Iw * (|Cx| + ∑ i : Fin J, |T 0 i.succ| * Me) +
      ∑ j : Fin J, |μ j.succ| * |KB j.succ| + |KR'|, max 1 (R0 + 1), le_max_left _ _, fun κ hκ => ?_⟩
  set x := ‖κ‖
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hκ
  have hxR : R0 < x := by linarith [(le_max_right 1 (R0 + 1)).trans hκ]
  have hx0 : 0 < x := by linarith
  have hκ0 : κ ≠ 0 := norm_pos_iff.1 hx0
  set P := x ^ (-(2 * β + m))
  have hP : 0 ≤ P := Real.rpow_nonneg hx0.le _
  -- comparisons of powers
  have cmp : ∀ a : ℝ, 2 * β + m ≤ a → (1 + x) ^ (-a) ≤ P := fun a ha =>
    (one_add_rpow_neg_le hx0 (by linarith)).trans (rpow_neg_mono hx1 ha)
  have cmp' : ∀ a : ℝ, 2 * β + m ≤ a → x ^ (-a) ≤ P := fun a ha => rpow_neg_mono hx1 ha
  -- E1: `B₀ - I_W b₀`
  have E1 : |μ 0 * (locVar (D.b 0) D.A κ - Iw * D.b 0 κ)| ≤ |μ 0| * |K0| * P := by
    rw [abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hK0 κ hxR).trans ?_) (abs_nonneg _)
    exact mul_le_mul (le_abs_self _) (cmp _ (by linarith)) (Real.rpow_nonneg (by positivity) _)
      (abs_nonneg _)
  -- E2: `b₀ - jet₀`
  have hb := hexp 0 0 (by norm_num) κ hx1
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Fin.sum_univ_succ, hT1 0, one_mul] at hb
  have hjet : |∑ i : Fin J, T 0 i.succ * jetTerm (e i.succ) (2 * β + γ i.succ) κ| ≤
      (∑ i : Fin J, |T 0 i.succ| * Me) * P := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((abs_jetTerm_le (hMe _) hκ0).trans ?_) (abs_nonneg _)
    exact mul_le_mul_of_nonneg_left (cmp' _ (by linarith [hmj i.succ (Fin.succ_ne_zero i)])) hMe0
  have E2 : |μ 0 * Iw * (D.b 0 κ - jetTerm (e 0) (2 * β) κ)| ≤
      |μ 0| * Iw * (|Cx| + ∑ i : Fin J, |T 0 i.succ| * Me) * P := by
    rw [abs_mul, abs_mul, abs_of_pos hIw]
    have hg0 : γ 0 = 0 := M.gamma_zero
    rw [hg0, add_zero] at hb
    have h1 : |D.b 0 κ - jetTerm (e 0) (2 * β) κ| ≤ (|Cx| + ∑ i : Fin J, |T 0 i.succ| * Me) * P := by
      have h2 : Cx * x ^ (-(2 * β + γR) - ((0 : ℕ) : ℝ)) ≤ |Cx| * P := by
        simp only [Nat.cast_zero, sub_zero]
        exact mul_le_mul (le_abs_self _) (cmp' _ (by linarith)) (Real.rpow_nonneg hx0.le _) (abs_nonneg _)
      have := abs_sub_abs_le_abs_sub (D.b 0 κ - jetTerm (e 0) (2 * β) κ)
        (∑ i : Fin J, T 0 i.succ * jetTerm (e i.succ) (2 * β + γ i.succ) κ)
      have h3 : D.b 0 κ - jetTerm (e 0) (2 * β) κ =
          (D.b 0 κ - (jetTerm (e 0) (2 * β) κ + ∑ i : Fin J, T 0 i.succ * jetTerm (e i.succ) (2 * β + γ i.succ) κ)) +
            ∑ i : Fin J, T 0 i.succ * jetTerm (e i.succ) (2 * β + γ i.succ) κ := by ring
      rw [h3]
      refine (abs_add_le _ _).trans ?_
      rw [add_mul]
      exact add_le_add (hb.trans h2) hjet
    calc |μ 0| * Iw * |D.b 0 κ - jetTerm (e 0) (2 * β) κ|
        ≤ |μ 0| * Iw * ((|Cx| + ∑ i : Fin J, |T 0 i.succ| * Me) * P) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  -- E3: `∑_{j ≥ 1} μ_j B_j`
  have E3 : |∑ j : Fin J, μ j.succ * locVar (D.b j.succ) D.A κ| ≤ (∑ j : Fin J, |μ j.succ| * |KB j.succ|) * P := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hKB j.succ κ).trans ?_) (abs_nonneg _)
    exact mul_le_mul (le_abs_self _) (cmp _ (by linarith [hmj j.succ (Fin.succ_ne_zero j)]))
      (Real.rpow_nonneg (by positivity) _) (abs_nonneg _)
  -- E4: `v_{R̃}`
  have E4 : |locVar (f - ∑ j, μ j • D.b j) D.A κ| ≤ |KR'| * P :=
    (hKR' κ).trans (mul_le_mul (le_abs_self _) (cmp _ (by linarith)) (Real.rpow_nonneg (by positivity) _)
      (abs_nonneg _))
  -- assembly
  have hdec := M.locVar_decomp κ
  rw [Fin.sum_univ_succ] at hdec
  have key : locVar f D.A κ - μ 0 * Iw * jetTerm (e 0) (2 * β) κ =
      μ 0 * (locVar (D.b 0) D.A κ - Iw * D.b 0 κ) + μ 0 * Iw * (D.b 0 κ - jetTerm (e 0) (2 * β) κ) +
        ∑ j : Fin J, μ j.succ * locVar (D.b j.succ) D.A κ + locVar (f - ∑ j, μ j • D.b j) D.A κ := by
    rw [hdec]; ring
  rw [key]
  have t1 := abs_add_le (μ 0 * (locVar (D.b 0) D.A κ - Iw * D.b 0 κ) +
    μ 0 * Iw * (D.b 0 κ - jetTerm (e 0) (2 * β) κ) + ∑ j : Fin J, μ j.succ * locVar (D.b j.succ) D.A κ)
    (locVar (f - ∑ j, μ j • D.b j) D.A κ)
  have t2 := abs_add_le (μ 0 * (locVar (D.b 0) D.A κ - Iw * D.b 0 κ) +
    μ 0 * Iw * (D.b 0 κ - jetTerm (e 0) (2 * β) κ)) (∑ j : Fin J, μ j.succ * locVar (D.b j.succ) D.A κ)
  have t3 := abs_add_le (μ 0 * (locVar (D.b 0) D.A κ - Iw * D.b 0 κ))
    (μ 0 * Iw * (D.b 0 κ - jetTerm (e 0) (2 * β) κ))
  calc _ ≤ |μ 0 * (locVar (D.b 0) D.A κ - Iw * D.b 0 κ)| + |μ 0 * Iw * (D.b 0 κ - jetTerm (e 0) (2 * β) κ)| +
        |∑ j : Fin J, μ j.succ * locVar (D.b j.succ) D.A κ| + |locVar (f - ∑ j, μ j • D.b j) D.A κ| := by
        linarith
    _ ≤ _ := by nlinarith [E1, E2, E3, E4]
/-- `G(κ) = μ₀ I_W e₀(κ/|κ|)|κ|^{-2β}`. -/
noncomputable def mainG (D : ContDesign d J) (μ : Fin (J + 1) → ℝ) (e : Fin (J + 1) → Freq d → ℝ) (β : ℝ)
    (κ : Freq d) : ℝ :=
  μ 0 * (∫ η, ‖D.A η‖ ^ 2) * jetTerm (e 0) (2 * β) κ

lemma mainG_lower : ∃ c > 0, ∀ κ : Freq d, κ ≠ 0 → c * ‖κ‖ ^ (-(2 * β)) ≤ mainG D μ e β κ := by
  obtain ⟨ce, hce, hce'⟩ := M.e0_lower
  have hμ := M.density.mu0_pos
  refine ⟨μ 0 * (∫ η, ‖D.A η‖ ^ 2) * ce, by have := M.window_pos; positivity, fun κ hκ => ?_⟩
  unfold mainG jetTerm
  have := hce' _ (normalize_mem_sphere hκ)
  have hp : 0 ≤ ‖κ‖ ^ (-(2 * β)) := Real.rpow_nonneg (norm_nonneg _) _
  have hw := M.window_pos
  calc μ 0 * (∫ η, ‖D.A η‖ ^ 2) * ce * ‖κ‖ ^ (-(2 * β))
      = μ 0 * (∫ η, ‖D.A η‖ ^ 2) * (ce * ‖κ‖ ^ (-(2 * β))) := by ring
    _ ≤ μ 0 * (∫ η, ‖D.A η‖ ^ 2) * (e 0 (‖κ‖⁻¹ • κ) * ‖κ‖ ^ (-(2 * β))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this hp) (by positivity)
/-- **`|log v(κ) - log G(κ)| ≤ C|κ|^{-m}`** for `|κ| ≥ R₂`. -/
theorem logVar_main (H : AssC2 D.b e β γ γR) {m : ℝ} (hm0 : 0 < m) (hm2 : m ≤ 2) (hmR : m ≤ γR)
    (hmj : ∀ j, j ≠ 0 → m ≤ γ j) : ∃ C R₂, 1 ≤ R₂ ∧ ∀ κ : Freq d, R₂ ≤ ‖κ‖ →
      0 < mainG D μ e β κ ∧ |Real.log (locVar f D.A κ) - Real.log (mainG D μ e β κ)| ≤ C * ‖κ‖ ^ (-m) := by
  obtain ⟨C, R₁, hR₁, hC⟩ := M.locVar_main H hm0.le hm2 hmR hmj
  obtain ⟨cG, hcG, hG⟩ := M.mainG_lower
  set C' := |C| / cG
  set R₂ := max R₁ ((2 * C' + 1) ^ (1 / m))
  refine ⟨2 * C', R₂, hR₁.trans (le_max_left _ _), fun κ hκ => ?_⟩
  set x := ‖κ‖
  have hx1 : 1 ≤ x := hR₁.trans ((le_max_left _ _).trans hκ)
  have hx0 : 0 < x := by linarith
  have hκ0 : κ ≠ 0 := norm_pos_iff.1 hx0
  have hGl := hG κ hκ0
  have hpb : 0 < x ^ (-(2 * β)) := Real.rpow_pos_of_pos hx0 _
  have hGp : 0 < mainG D μ e β κ := lt_of_lt_of_le (by positivity) hGl
  refine ⟨hGp, ?_⟩
  have hv := M.locVar_pos κ
  set ε := (locVar f D.A κ - mainG D μ e β κ) / mainG D μ e β κ
  have hsplit : x ^ (-(2 * β + m)) = x ^ (-(2 * β)) * x ^ (-m) := by
    rw [← Real.rpow_add hx0]; ring_nf
  have hε : |ε| ≤ C' * x ^ (-m) := by
    simp only [ε]
    rw [abs_div, abs_of_pos hGp, div_le_iff₀ hGp]
    have h1 := hC κ ((le_max_left _ _).trans hκ)
    rw [hsplit] at h1
    have hxm : 0 ≤ x ^ (-m) := Real.rpow_nonneg hx0.le _
    calc |locVar f D.A κ - mainG D μ e β κ| ≤ C * (x ^ (-(2 * β)) * x ^ (-m)) := h1
      _ ≤ |C| * (x ^ (-(2 * β)) * x ^ (-m)) := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ = C' * x ^ (-m) * (cG * x ^ (-(2 * β))) := by simp only [C']; field_simp
      _ ≤ C' * x ^ (-m) * mainG D μ e β κ := mul_le_mul_of_nonneg_left hGl (by positivity)
  have hsmall : C' * x ^ (-m) ≤ 1 / 2 := by
    have hR : (2 * C' + 1) ^ (1 / m) ≤ x := (le_max_right _ _).trans hκ
    have h1 : 2 * C' + 1 ≤ x ^ m := by
      have := Real.rpow_le_rpow (by positivity) hR hm0.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hm0.ne', Real.rpow_one] at this
    have hxm : 0 < x ^ m := Real.rpow_pos_of_pos hx0 _
    rw [Real.rpow_neg hx0.le, ← div_eq_mul_inv, div_le_iff₀ hxm]
    have : 0 ≤ C' := by positivity
    linarith
  have hlog : Real.log (locVar f D.A κ) = Real.log (mainG D μ e β κ) + Real.log (1 + ε) := by
    have h1pos : 0 < 1 + ε := by have := neg_abs_le ε; linarith [hε, hsmall]
    have : locVar f D.A κ = mainG D μ e β κ * (1 + ε) := by simp only [ε]; field_simp; ring
    calc Real.log (locVar f D.A κ) = Real.log (mainG D μ e β κ * (1 + ε)) := by rw [← this]
      _ = _ := Real.log_mul hGp.ne' h1pos.ne'
  rw [hlog, add_sub_cancel_left]
  refine (abs_log_one_add_le (hε.trans hsmall)).trans ?_
  linarith
lemma mainG_two {κ : Freq d} (hκ : κ ≠ 0) : mainG D μ e β (κ + κ) = 2 ^ (-(2 * β)) * mainG D μ e β κ := by
  unfold mainG jetTerm
  have hx : 0 < ‖κ‖ := norm_pos_iff.2 hκ
  have h2 : κ + κ = (2 : ℝ) • κ := (two_smul ℝ κ).symm
  have hn : ‖κ + κ‖ = 2 * ‖κ‖ := by rw [h2, norm_smul, Real.norm_two]
  have hdir : ‖κ + κ‖⁻¹ • (κ + κ) = ‖κ‖⁻¹ • κ := by
    rw [hn, h2, smul_smul]; congr 1; field_simp
  rw [hdir, hn, Real.mul_rpow (by norm_num) hx.le]
  ring
/-- **`LogVarRatio`**: `log v_{2k} - log v_k = -2β log 2 + O(|k|^{-m})`. -/
theorem logVarRatio (H : AssC2 D.b e β γ γR) {m : ℝ} (hm0 : 0 < m) (hm2 : m ≤ 2) (hmR : m ≤ γR)
    (hmj : ∀ j, j ≠ 0 → m ≤ γ j) : LogVarRatio D f β m := by
  obtain ⟨C, R₂, hR₂, hC⟩ := M.logVar_main H hm0 hm2 hmR hmj
  refine bound_of_far M.L_pos M.K0_pos hm0.le _ (R₀ := max D.K₀ R₂) (C₁ := 2 * |C|) (le_max_left _ _)
    fun k hk => ?_
  set κ := freqPt D.L k
  set x := ‖κ‖
  have hxR : R₂ ≤ x := (le_max_right _ _).trans hk
  have hx0 : 0 < x := by linarith
  have hκ0 : κ ≠ 0 := norm_pos_iff.1 hx0
  have hkk : freqPt D.L (k + k) = κ + κ := (freqPt_add' D.L k k).symm
  have hn : ‖κ + κ‖ = 2 * x := by rw [← two_smul ℝ κ, norm_smul, Real.norm_two]
  obtain ⟨hG1, h1⟩ := hC κ hxR
  obtain ⟨hG2, h2⟩ := hC (κ + κ) (by rw [hn]; linarith)
  rw [hkk]
  have hlogG : Real.log (mainG D μ e β (κ + κ)) = -(2 * β) * Real.log 2 + Real.log (mainG D μ e β κ) := by
    rw [M.mainG_two hκ0, Real.log_mul (by positivity) hG1.ne', Real.log_rpow (by norm_num)]
  have hE : Real.log (locVar f D.A (κ + κ)) - Real.log (locVar f D.A κ) + 2 * β * Real.log 2 =
      (Real.log (locVar f D.A (κ + κ)) - Real.log (mainG D μ e β (κ + κ))) -
        (Real.log (locVar f D.A κ) - Real.log (mainG D μ e β κ)) := by rw [hlogG]; ring
  rw [hE]
  have h2' : C * ‖κ + κ‖ ^ (-m) ≤ |C| * x ^ (-m) := by
    rw [hn]
    refine mul_le_mul (le_abs_self _) (Real.rpow_le_rpow_of_nonpos hx0 (by linarith) (by linarith))
      (Real.rpow_nonneg (by positivity) _) (abs_nonneg _)
  have h1' : C * x ^ (-m) ≤ |C| * x ^ (-m) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hx0.le _)
  have := abs_sub (Real.log (locVar f D.A (κ + κ)) - Real.log (mainG D μ e β (κ + κ)))
    (Real.log (locVar f D.A κ) - Real.log (mainG D μ e β κ))
  linarith
/-- **`LogVarExpansion`** (isotropic case, `e₀` constant on the sphere):
`log v_k = c - 2β log|k| + O(|k|^{-m})`. -/
theorem logVarExpansion (H : AssC2 D.b e β γ γR) (hiso : ∃ c₀, ∀ y ∈ sphere (0 : Freq d) 1, e 0 y = c₀)
    {m : ℝ} (hm0 : 0 < m) (hm2 : m ≤ 2) (hmR : m ≤ γR) (hmj : ∀ j, j ≠ 0 → m ≤ γ j) :
    LogVarExpansion D f β m := by
  obtain ⟨c₀, hc₀⟩ := hiso
  obtain ⟨C, R₂, hR₂, hC⟩ := M.logVar_main H hm0 hm2 hmR hmj
  refine ⟨Real.log (μ 0 * (∫ η, ‖D.A η‖ ^ 2) * c₀), ?_⟩
  refine bound_of_far M.L_pos M.K0_pos hm0.le _ (R₀ := max D.K₀ R₂) (C₁ := C) (le_max_left _ _)
    fun k hk => ?_
  set κ := freqPt D.L k
  set x := ‖κ‖
  have hxR : R₂ ≤ x := (le_max_right _ _).trans hk
  have hx0 : 0 < x := by linarith
  have hκ0 : κ ≠ 0 := norm_pos_iff.1 hx0
  obtain ⟨hG, h1⟩ := hC κ hxR
  have hc0 : 0 < c₀ := by
    have hy := normalize_mem_sphere hκ0
    rw [← hc₀ _ hy]; exact M.basis.e0_pos _ hy
  have hw := M.window_pos
  have hμ := M.density.mu0_pos
  have hGe : Real.log (mainG D μ e β κ) = Real.log (μ 0 * (∫ η, ‖D.A η‖ ^ 2) * c₀) - 2 * β * D.logK k := by
    unfold mainG jetTerm
    rw [hc₀ _ (normalize_mem_sphere hκ0), ← mul_assoc, Real.log_mul (by positivity) (by positivity),
      Real.log_rpow hx0]
    simp only [ContDesign.logK]; ring
  rw [← hGe]
  exact h1
end ContModelPaper

end Microergodic
