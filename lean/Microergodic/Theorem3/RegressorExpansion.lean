import Mathlib
import Microergodic.Theorem3.ConditionalCLT
import Microergodic.Grid.RegressorExpansion

/-!
# (C3) and the regressor expansion for continuous data, from Assumptions `ass:A`–`ass:C`
(paper: Lemma `lem:smooth` and the proof of Theorem `thm:clt`, (C1)–(C3))

With the window `W = |χ̂|²` (continuous, rapidly decreasing) and `v_g(κ) = ∫ g(ω) W(ω-κ) dω`:

* `locVar_abs_le_bracket`: `|g| ≤ K(1+|ω|)^{-s}` gives `|v_g(κ)| ≤ K'(1+|κ|)^{-s}` (Peetre);
* `ContModelPaper.C3`: (C3) `|v_{R̃}(k)/B_0(k)| ≤ C|k|^{-γ_{J+1}}`;
* `locVar_jetCut_asymp`: the smoothing of a cut-off homogeneous term `p(ω) = 1_{|ω|≥1} e(ω/|ω|)|ω|^{-s}`
  (`e` only continuous on the sphere): `v_p(κ) = (∫W) e(κ/|κ|)|κ|^{-s} + o(|κ|^{-s})` uniformly in the direction
  (Lemma `lem:smooth` in `o`-form, which needs no derivatives);
* `ContModelPaper.expansion`: the regressor expansion `a_j(k) = |k|^{-γ_j}ẽ_j(k/|k|) + o(|k|^{-γ_j})`.
-/

open MeasureTheory Filter Matrix GaussianLean Metric
open scoped Real Topology

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d J : ℕ}

/-! ### Bracket bounds -/

/-- `|v_g(κ)| ≤ K'(1+|κ|)^{-s}` when `|g| ≤ K(1+|ω|)^{-s}`. -/
theorem locVar_abs_le_bracket {A : Freq d → ℂ} (hA : RapidDecay A) (hAc : Continuous A)
    {g : Freq d → ℝ} (hgm : AEStronglyMeasurable g) {K s : ℝ} (hs : 0 ≤ s)
    (hg : ∀ ω, |g ω| ≤ K * (1 + ‖ω‖) ^ (-s)) :
    ∃ K', ∀ κ, |locVar g A κ| ≤ K' * (1 + ‖κ‖) ^ (-s) := by
  have hK : 0 ≤ K := by
    have h := (abs_nonneg _).trans (hg 0)
    exact nonneg_of_mul_nonneg_left h (Real.rpow_pos_of_pos (by positivity) _)
  set w : Freq d → ℝ := fun ω => (1 + ‖ω‖) ^ (-s)
  set I := ∫ η : Freq d, (1 + ‖η‖) ^ |s| * ‖A η‖ ^ 2
  refine ⟨K * ((1 / 1) * I), fun κ => ?_⟩
  have hwle := locVar_le (f := w) (c := 1) (C := 1) (s := s) one_pos (fun ω => by simp [w])
    (fun ω => by simp [w]) hA hAc κ
  have hw1 : ∀ ω, |w ω| ≤ 1 := fun ω => by
    rw [abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith)
  have hint : Integrable fun ω => w ω * ‖A (ω - κ)‖ ^ 2 := by
    have hW : Integrable fun ω : Freq d => ‖A (ω - κ)‖ ^ 2 := by
      have := (integrable_weight_normSq hA hAc 0).comp_sub_right κ
      simpa using this
    refine hW.bdd_mul ?_ (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hw1 ω)
    exact ((continuous_const.add continuous_norm).rpow_const
      fun ω => Or.inl (one_add_norm_pos ω).ne').aestronglyMeasurable
  unfold locVar at hwle ⊢
  calc |∫ ω, g ω * ‖A (ω - κ)‖ ^ 2| ≤ ∫ ω, |g ω * ‖A (ω - κ)‖ ^ 2| := abs_integral_le_integral_abs
    _ ≤ ∫ ω, K * (w ω * ‖A (ω - κ)‖ ^ 2) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun ω => abs_nonneg _)
          (hint.const_mul K) (Eventually.of_forall fun ω => ?_)
        dsimp only
        rw [abs_mul, abs_of_nonneg (sq_nonneg (‖A (ω - κ)‖)), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hg ω) (sq_nonneg _)
    _ = K * ∫ ω, w ω * ‖A (ω - κ)‖ ^ 2 := integral_const_mul _ _
    _ ≤ K * ((1 / 1) * I * w κ) := mul_le_mul_of_nonneg_left hwle hK
    _ = K * ((1 / 1) * I) * (1 + ‖κ‖) ^ (-s) := by simp only [w]; ring

/-- A bounded function with `|g(ω)| ≤ C|ω|^{-s}` for `|ω| ≥ 1` is `≤ K(1+|ω|)^{-s}`. -/
lemma bracket_of_bdd_decay {g : Freq d → ℝ} {M C s : ℝ} (hs : 0 ≤ s) (hM : ∀ ω, |g ω| ≤ M)
    (hC : ∀ ω : Freq d, 1 ≤ ‖ω‖ → |g ω| ≤ C * ‖ω‖ ^ (-s)) :
    ∃ K, ∀ ω, |g ω| ≤ K * (1 + ‖ω‖) ^ (-s) := by
  obtain h := abs_le_bracket_of_expansion (β := s / 2) (γR := 0) (A := 0) (C := C) (P := fun _ => 0)
    (by linarith) le_rfl hM (fun ω _ => by simp) (fun ω hω => by
      rw [sub_zero, show 2 * (s / 2) + 0 = s by ring]; exact hC ω hω)
  exact ⟨_, fun ω => by have := h ω; rwa [show 2 * (s / 2) = s by ring] at this⟩

/-! ### Smoothing of a cut-off homogeneous term (Lemma `lem:smooth` in `o`-form) -/

lemma jetCut_bound {e : Freq d → ℝ} {s Me : ℝ} (hs : 0 ≤ s) (hMe0 : 0 ≤ Me)
    (hMe : ∀ y ∈ sphere (0 : Freq d) 1, |e y| ≤ Me) (κ η : Freq d) :
    |jetCut e s (κ + η)| * ‖κ‖ ^ s ≤ Me * (1 + ‖η‖) ^ s := by
  unfold jetCut
  by_cases h1 : 1 ≤ ‖κ + η‖
  · rw [Set.indicator_of_mem (show κ + η ∈ {ω : Freq d | 1 ≤ ‖ω‖} from h1), jetTerm]
    have h0 : 0 < ‖κ + η‖ := by linarith
    have he := hMe _ (normalize_mem_sphere (norm_pos_iff.1 h0))
    have hk : ‖κ‖ ≤ ‖κ + η‖ * (1 + ‖η‖) := by
      have : ‖κ‖ ≤ ‖κ + η‖ + ‖η‖ := by
        have := norm_sub_le (κ + η) η; simpa using this
      nlinarith [norm_nonneg η]
    have hr : (‖κ‖ / ‖κ + η‖) ^ s ≤ (1 + ‖η‖) ^ s :=
      Real.rpow_le_rpow (by positivity) (by rw [div_le_iff₀ h0]; linarith) hs
    rw [Real.div_rpow (norm_nonneg _) h0.le] at hr
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg h0.le _), Real.rpow_neg h0.le]
    calc |e (‖κ + η‖⁻¹ • (κ + η))| * (‖κ + η‖ ^ s)⁻¹ * ‖κ‖ ^ s
        = |e (‖κ + η‖⁻¹ • (κ + η))| * (‖κ‖ ^ s / ‖κ + η‖ ^ s) := by ring
      _ ≤ Me * (1 + ‖η‖) ^ s := mul_le_mul he hr (by positivity) hMe0
  · rw [Set.indicator_of_notMem (show κ + η ∉ {ω : Freq d | 1 ≤ ‖ω‖} from h1), abs_zero, zero_mul]
    positivity

/-- **Smoothing of `p = 1_{|ω|≥1} e(ω/|ω|)|ω|^{-s}`**: `v_p(κ) = (∫W) e(κ/|κ|)|κ|^{-s} + o(|κ|^{-s})`,
uniformly in the direction, for `e` continuous on the sphere. -/
theorem locVar_jetCut_asymp {A : Freq d → ℂ} (hA : RapidDecay A) (hAc : Continuous A)
    {e : Freq d → ℝ} (he : ContinuousOn e (sphere 0 1)) {s : ℝ} (hs : 0 ≤ s) :
    ∀ ε > 0, ∃ R > 0, ∀ κ : Freq d, R ≤ ‖κ‖ →
      |locVar (jetCut e s) A κ - (∫ η, ‖A η‖ ^ 2) * (e (‖κ‖⁻¹ • κ) * ‖κ‖ ^ (-s))| ≤ ε * ‖κ‖ ^ (-s) := by
  intro ε hε
  obtain ⟨Me', hMe'⟩ := (isCompact_sphere (0 : Freq d) 1).exists_bound_of_continuousOn he
  set Me := |Me'|
  have hMe0 : 0 ≤ Me := abs_nonneg _
  have hMe : ∀ y ∈ sphere (0 : Freq d) 1, |e y| ≤ Me := fun y hy => by
    have := hMe' y hy; rw [Real.norm_eq_abs] at this; exact this.trans (le_abs_self _)
  set W : Freq d → ℝ := fun η => ‖A η‖ ^ 2
  set I0 := ∫ η, W η
  set I1 := ∫ η : Freq d, (1 + ‖η‖) ^ (s + 1) * ‖A η‖ ^ 2
  have hW0 : ∀ η, 0 ≤ W η := fun η => sq_nonneg _
  have hI0 : 0 ≤ I0 := integral_nonneg hW0
  have hI1 : 0 ≤ I1 := integral_nonneg fun η => by positivity
  have hWi : Integrable W := by
    have := integrable_weight_normSq hA hAc 0; simpa [W] using this
  have hW1i := integrable_weight_normSq hA hAc (s + 1)
  set ε' := ε / (2 * (I0 + 1))
  have hε' : 0 < ε' := by positivity
  set ρ := 4 * (Me + 1) * (I1 + 1) / ε
  have hρ : 0 < ρ := by positivity
  -- uniform continuity of `e` on the sphere
  obtain ⟨δ, hδ, hδe⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_sphere (0 : Freq d) 1).uniformContinuousOn_of_continuous he) (ε' / 2) (by positivity)
  -- continuity of `t ↦ t^s` at `1`
  obtain ⟨δ', hδ', hδ't⟩ := Metric.continuousAt_iff.1
    (Real.continuousAt_rpow_const 1 s (Or.inl one_ne_zero)) (ε' / (2 * (Me + 1))) (by positivity)
  set R := 1 + ρ + 2 * ρ / δ + ρ / δ'
  have hR : 0 < R := by positivity
  refine ⟨R, hR, fun κ hκ => ?_⟩
  have hκ0 : 0 < ‖κ‖ := lt_of_lt_of_le hR hκ
  have hκne : κ ≠ 0 := norm_pos_iff.1 hκ0
  set c := e (‖κ‖⁻¹ • κ)
  have hc : |c| ≤ Me := hMe _ (normalize_mem_sphere hκne)
  set Dk : Freq d → ℝ := fun η => |jetCut e s (κ + η) * ‖κ‖ ^ s - c|
  -- the pointwise bound
  have hpt : ∀ η, Dk η * W η ≤ ε' * W η + 2 * Me * (1 + ρ)⁻¹ * ((1 + ‖η‖) ^ (s + 1) * ‖A η‖ ^ 2) := by
    intro η
    have hη1 : 1 ≤ (1 + ‖η‖) ^ s := Real.one_le_rpow (by linarith [norm_nonneg η]) hs
    by_cases hηρ : ‖η‖ ≤ ρ
    · -- near: `Dk η ≤ ε'`
      have hkη : 1 ≤ ‖κ + η‖ := by
        have := norm_sub_norm_le κ (-η)
        rw [norm_neg, sub_neg_eq_add] at this
        have : ‖κ‖ - ‖η‖ ≤ ‖κ + η‖ := by
          have h2 := norm_add_le (κ + η) (-η); rw [add_neg_cancel_right, norm_neg] at h2; linarith
        have : 1 + ρ ≤ R := by
          simp only [R]; have : 0 ≤ 2 * ρ / δ := by positivity
          have : 0 ≤ ρ / δ' := by positivity
          linarith
        linarith
      have h0 : 0 < ‖κ + η‖ := by linarith
      have hne : κ + η ≠ 0 := norm_pos_iff.1 h0
      set u := ‖κ + η‖⁻¹ • (κ + η)
      have hu : u ∈ sphere (0 : Freq d) 1 := normalize_mem_sphere hne
      have hj : jetCut e s (κ + η) * ‖κ‖ ^ s = e u * (‖κ‖ / ‖κ + η‖) ^ s := by
        unfold jetCut
        rw [Set.indicator_of_mem (show κ + η ∈ {ω : Freq d | 1 ≤ ‖ω‖} from hkη), jetTerm,
          Real.div_rpow hκ0.le h0.le, Real.rpow_neg h0.le]
        ring
      -- the direction
      have hdir : dist u (‖κ‖⁻¹ • κ) < δ := by
        rw [dist_eq_norm]
        refine (norm_normalize_sub_le hne hκne).trans_lt ?_
        rw [add_sub_cancel_left, div_lt_iff₀ hκ0]
        have : 2 * ρ / δ < ‖κ‖ := by
          have : 2 * ρ / δ < R := by
            simp only [R]; have : 0 ≤ ρ / δ' := by positivity
            linarith
          linarith
        rw [div_lt_iff₀ hδ] at this
        nlinarith
      have he1 : |e u - c| < ε' / 2 := by
        have := hδe u hu _ (normalize_mem_sphere hκne) hdir
        rwa [Real.dist_eq] at this
      -- the ratio
      set t := ‖κ‖ / ‖κ + η‖
      have ht : |t - 1| < δ' := by
        have hdiff : |‖κ‖ - ‖κ + η‖| ≤ ‖η‖ := by
          have := abs_norm_sub_norm_le κ (κ + η)
          rwa [show κ - (κ + η) = -η by abel, norm_neg] at this
        have hlow : ρ / δ' < ‖κ + η‖ := by
          have h2 := norm_add_le (κ + η) (-η); rw [add_neg_cancel_right, norm_neg] at h2
          have : ρ + ρ / δ' < R := by
            simp only [R]; have : 0 ≤ 2 * ρ / δ := by positivity
            linarith
          linarith
        rw [show t - 1 = (‖κ‖ - ‖κ + η‖) / ‖κ + η‖ by simp only [t]; field_simp, abs_div,
          abs_of_pos h0, div_lt_iff₀ h0]
        rw [div_lt_iff₀ hδ'] at hlow
        nlinarith
      have hts : |t ^ s - 1| < ε' / (2 * (Me + 1)) := by
        have := hδ't (x := t) (by rwa [Real.dist_eq])
        rwa [Real.dist_eq, Real.one_rpow] at this
      have hD : Dk η ≤ ε' := by
        simp only [Dk]; rw [hj]
        have e1 : e u * t ^ s - c = e u * (t ^ s - 1) + (e u - c) := by ring
        rw [e1]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul]
        have h1 : |e u| * |t ^ s - 1| ≤ Me * (ε' / (2 * (Me + 1))) :=
          mul_le_mul (hMe u hu) hts.le (abs_nonneg _) hMe0
        have h2 : Me * (ε' / (2 * (Me + 1))) ≤ ε' / 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        linarith
      have : 0 ≤ 2 * Me * (1 + ρ)⁻¹ * ((1 + ‖η‖) ^ (s + 1) * ‖A η‖ ^ 2) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hD (hW0 η)]
    · -- far: `Dk η ≤ 2 Me (1+|η|)^s ≤ 2 Me (1+ρ)⁻¹ (1+|η|)^{s+1}`
      push Not at hηρ
      have hD : Dk η ≤ 2 * Me * (1 + ‖η‖) ^ s := by
        simp only [Dk]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hκ0.le _)]
        have := jetCut_bound hs hMe0 hMe κ η
        nlinarith
      have hfar : (1 + ‖η‖) ^ s ≤ (1 + ρ)⁻¹ * (1 + ‖η‖) ^ (s + 1) := by
        rw [Real.rpow_add (by positivity), Real.rpow_one, le_inv_mul_iff₀ (by positivity)]
        have : 0 ≤ (1 + ‖η‖) ^ s := by positivity
        nlinarith
      have hW := hW0 η
      calc Dk η * W η ≤ (2 * Me * ((1 + ρ)⁻¹ * (1 + ‖η‖) ^ (s + 1))) * W η := by
            refine mul_le_mul_of_nonneg_right (hD.trans ?_) hW
            exact mul_le_mul_of_nonneg_left hfar (by positivity)
        _ = 2 * Me * (1 + ρ)⁻¹ * ((1 + ‖η‖) ^ (s + 1) * ‖A η‖ ^ 2) := by simp only [W]; ring
        _ ≤ _ := le_add_of_nonneg_left (mul_nonneg hε'.le hW)
  -- integrate
  have hpm : AEStronglyMeasurable (jetCut e s) := by
    unfold jetCut
    exact (aestronglyMeasurable_indicator_iff measurableSet_ge_one).2
      ((continuousOn_jetTerm he s).aestronglyMeasurable measurableSet_ge_one)
  have hpb : ∀ ω, |jetCut e s ω| ≤ Me := fun ω => (abs_jetCut_le hs hMe0 hMe ω).2
  have hshift : locVar (jetCut e s) A κ = ∫ η, jetCut e s (κ + η) * W η := by
    unfold locVar
    rw [← integral_add_right_eq_self (μ := volume) (fun ω => jetCut e s ω * ‖A (ω - κ)‖ ^ 2) κ]
    refine integral_congr_ae (Eventually.of_forall fun η => ?_)
    simp only [W, add_comm η κ, add_sub_cancel_left]
  have hFi : Integrable fun η => jetCut e s (κ + η) * W η :=
    hWi.bdd_mul (hpm.comp_measurePreserving (measurePreserving_add_left volume κ))
      (Eventually.of_forall fun η => by rw [Real.norm_eq_abs]; exact hpb _)
  have hdiff : (locVar (jetCut e s) A κ - I0 * (c * ‖κ‖ ^ (-s))) * ‖κ‖ ^ s =
      ∫ η, (jetCut e s (κ + η) * ‖κ‖ ^ s - c) * W η := by
    rw [hshift]
    have e1 : ∀ η, (jetCut e s (κ + η) * ‖κ‖ ^ s - c) * W η =
        ‖κ‖ ^ s * (jetCut e s (κ + η) * W η) - c * W η := fun η => by ring
    simp_rw [e1]
    rw [integral_sub (hFi.const_mul _) (hWi.const_mul _), integral_const_mul, integral_const_mul]
    have hp : ‖κ‖ ^ (-s) * ‖κ‖ ^ s = 1 := by
      rw [← Real.rpow_add hκ0]; simp
    calc ((∫ η, jetCut e s (κ + η) * W η) - I0 * (c * ‖κ‖ ^ (-s))) * ‖κ‖ ^ s
        = ‖κ‖ ^ s * (∫ η, jetCut e s (κ + η) * W η) - I0 * c * (‖κ‖ ^ (-s) * ‖κ‖ ^ s) := by ring
      _ = _ := by rw [hp]; simp only [I0]; ring
  have hbound : |∫ η, (jetCut e s (κ + η) * ‖κ‖ ^ s - c) * W η| ≤ ε := by
    refine (abs_integral_le_integral_abs).trans ?_
    have hgi : Integrable fun η => ε' * W η + 2 * Me * (1 + ρ)⁻¹ * ((1 + ‖η‖) ^ (s + 1) * ‖A η‖ ^ 2) :=
      (hWi.const_mul _).add (hW1i.const_mul _)
    calc ∫ η, |(jetCut e s (κ + η) * ‖κ‖ ^ s - c) * W η|
        ≤ ∫ η, (ε' * W η + 2 * Me * (1 + ρ)⁻¹ * ((1 + ‖η‖) ^ (s + 1) * ‖A η‖ ^ 2)) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun η => abs_nonneg _) hgi
            (Eventually.of_forall fun η => ?_)
          dsimp only
          rw [abs_mul, abs_of_nonneg (hW0 η)]; exact hpt η
      _ = ε' * I0 + 2 * Me * (1 + ρ)⁻¹ * I1 := by
          rw [integral_add (hWi.const_mul _) (hW1i.const_mul _), integral_const_mul, integral_const_mul]
      _ ≤ ε / 2 + ε / 2 := by
          refine add_le_add ?_ ?_
          · simp only [ε']
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
          · have h1 : (1 + ρ)⁻¹ ≤ ε / (4 * (Me + 1) * (I1 + 1)) := by
              rw [inv_le_comm₀ (by positivity) (by positivity), inv_div]
              simp only [ρ]; linarith
            calc 2 * Me * (1 + ρ)⁻¹ * I1 ≤ 2 * Me * (ε / (4 * (Me + 1) * (I1 + 1))) * I1 := by gcongr
              _ ≤ ε / 2 := by
                rw [mul_div_assoc', div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
                nlinarith [mul_nonneg hMe0 hI1]
      _ = ε := by ring
  have hpos : 0 < ‖κ‖ ^ s := Real.rpow_pos_of_pos hκ0 _
  have h2 : |locVar (jetCut e s) A κ - I0 * (c * ‖κ‖ ^ (-s))| * ‖κ‖ ^ s ≤ ε := by
    rw [← abs_of_pos hpos, ← abs_mul, hdiff]; exact hbound
  have hp1 : ‖κ‖ ^ s * ‖κ‖ ^ (-s) = 1 := by rw [← Real.rpow_add hκ0]; simp
  calc |locVar (jetCut e s) A κ - I0 * (c * ‖κ‖ ^ (-s))|
      = |locVar (jetCut e s) A κ - I0 * (c * ‖κ‖ ^ (-s))| * ‖κ‖ ^ s * ‖κ‖ ^ (-s) := by
        rw [mul_assoc, hp1, mul_one]
    _ ≤ ε * ‖κ‖ ^ (-s) := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hκ0.le _)

namespace ContModelPaper

variable {D : ContDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : ContModelPaper D f μ e β γ γR)
include M

lemma beta_pos : 0 < β := by
  have := M.two_beta; have : (0 : ℝ) < d := by exact_mod_cast M.d_pos
  linarith
lemma gammaR_pos : 0 < γR := by
  have : (0 : ℝ) < d := by exact_mod_cast M.d_pos
  linarith [M.gammaR]
/-- `B_0(κ) ≥ c(1+|κ|)^{-2β}`. -/
lemma B0_lower : ∃ c > 0, ∀ κ : Freq d, c * (1 + ‖κ‖) ^ (-(2 * β)) ≤ locVar (D.b 0) D.A κ := by
  obtain ⟨c₁, c₂, hc, h⟩ := M.basis.b0_asymp
  obtain ⟨a, b, ha, hb, hab⟩ := locVar_asymp hc (fun ω => (h ω).1) (fun ω => (h ω).2)
    (M.basis.meas 0).aestronglyMeasurable M.A_rapid M.A_cont M.chi_ne
  refine ⟨a * c₁, mul_pos ha hc, fun κ => ?_⟩
  calc a * c₁ * (1 + ‖κ‖) ^ (-(2 * β)) = a * (c₁ * (1 + ‖κ‖) ^ (-(2 * β))) := by ring
    _ ≤ a * D.b 0 κ := mul_le_mul_of_nonneg_left (h κ).1 ha.le
    _ ≤ _ := (hab κ).1
/-- `|R̃(ω)| ≤ K(1+|ω|)^{-2β-γ_{J+1}}`. -/
lemma rem_bracket : ∃ K, ∀ ω, |(f - ∑ j, μ j • D.b j) ω| ≤ K * (1 + ‖ω‖) ^ (-(2 * β + γR)) := by
  obtain ⟨Mr, hMr⟩ := M.density.rem_bdd
  obtain ⟨C, hC⟩ := M.density.rem_symbol
  have e : ∀ ω, (f - ∑ j, μ j • D.b j) ω = f ω - ∑ j, μ j * D.b j ω := fun ω => by
    simp [Finset.sum_apply]
  refine bracket_of_bdd_decay (C := C) (by linarith [M.beta_pos, M.gammaR_pos])
    (fun ω => by rw [e]; exact hMr ω) fun ω hω => ?_
  have := hC 0 (by norm_num) ω hω
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
  rw [e]; simpa using this
/-- **(C3)**: `|v_{R̃}(k)/B_0(k)| ≤ C|k|^{-γ_{J+1}}`. -/
theorem C3 : ∃ C, ∀ k, D.K₀ ≤ ‖freqPt D.L k‖ →
    |locVar (f - ∑ j, μ j • D.b j) D.A (freqPt D.L k) / D.B0 k| ≤ C * ‖freqPt D.L k‖ ^ (-γR) := by
  obtain ⟨K, hK⟩ := M.rem_bracket
  have hRm : AEStronglyMeasurable (f - ∑ j, μ j • D.b j) := by
    refine (M.density.meas.sub ?_).aestronglyMeasurable
    have e : (∑ j, μ j • D.b j) = fun ω => ∑ j, μ j * D.b j ω := by
      funext ω; simp [Finset.sum_apply]
    rw [e]
    exact Finset.measurable_sum _ fun j _ => (M.basis.meas j).const_mul (μ j)
  obtain ⟨K', hK'⟩ := locVar_abs_le_bracket M.A_rapid M.A_cont hRm
    (by linarith [M.beta_pos, M.gammaR_pos]) hK
  obtain ⟨c, hc, hB⟩ := M.B0_lower
  refine ⟨|K'| / c, fun k hk => ?_⟩
  set x := ‖freqPt D.L k‖
  have hx : 0 < x := lt_of_lt_of_le M.K0_pos hk
  have hB0 := hB (freqPt D.L k)
  have hp : 0 < (1 + x) ^ (-(2 * β)) := Real.rpow_pos_of_pos (by positivity) _
  have hBpos : 0 < D.B0 k := M.B0_pos k
  rw [abs_div, abs_of_pos hBpos, div_le_iff₀ hBpos]
  have h1 := hK' (freqPt D.L k)
  have hsplit : (1 + x) ^ (-(2 * β + γR)) = (1 + x) ^ (-γR) * (1 + x) ^ (-(2 * β)) := by
    rw [← Real.rpow_add (by positivity)]; ring_nf
  have hmono : (1 + x) ^ (-γR) ≤ x ^ (-γR) :=
    Real.rpow_le_rpow_of_nonpos hx (by linarith) (by linarith [M.gammaR_pos])
  calc |locVar (f - ∑ j, μ j • D.b j) D.A (freqPt D.L k)| ≤ K' * (1 + x) ^ (-(2 * β + γR)) := h1
    _ ≤ |K'| * ((1 + x) ^ (-γR) * (1 + x) ^ (-(2 * β))) := by
        rw [hsplit]; exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    _ ≤ |K'| * (x ^ (-γR) * (1 + x) ^ (-(2 * β))) := by gcongr
    _ = |K'| / c * x ^ (-γR) * (c * (1 + x) ^ (-(2 * β))) := by field_simp
    _ ≤ |K'| / c * x ^ (-γR) * D.B0 k := by
        refine mul_le_mul_of_nonneg_left hB0 (by positivity)
/-! ### The regressor expansion -/

lemma e_bound : ∃ Me, 0 ≤ Me ∧ ∀ i, ∀ y ∈ sphere (0 : Freq d) 1, |e i y| ≤ Me := by
  choose E hE using fun i => (isCompact_sphere (0 : Freq d) 1).exists_bound_of_continuousOn (M.basis.e_cont i)
  refine ⟨∑ i, |E i|, by positivity, fun i y hy => ?_⟩
  have := hE i y hy
  rw [Real.norm_eq_abs] at this
  exact this.trans ((le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (E i))
    (Finset.mem_univ i)))
lemma jetCut_meas (i : Fin (J + 1)) (s : ℝ) : AEStronglyMeasurable (jetCut (e i) s) := by
  unfold jetCut
  exact (aestronglyMeasurable_indicator_iff measurableSet_ge_one).2
    ((continuousOn_jetTerm (M.basis.e_cont i) s).aestronglyMeasurable measurableSet_ge_one)
/-- `B_j = ∑_i T_{ji} v_{p_i} + v_{r_j}` with `|v_{r_j}(κ)| ≤ K(1+|κ|)^{-2β-γ_{J+1}}`. -/
lemma B_decomp : ∃ T : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ, (∀ j, T j j = 1) ∧ (∀ i j, i < j → T j i = 0) ∧
    ∃ K, ∀ j (κ : Freq d), |locVar (D.b j) D.A κ -
      ∑ i, T j i * locVar (jetCut (e i) (2 * β + γ i)) D.A κ| ≤ K * (1 + ‖κ‖) ^ (-(2 * β + γR)) := by
  obtain ⟨T, C, hT1, hT0, hexp⟩ := M.basis.expansion
  obtain ⟨Me, hMe0, hMe⟩ := M.e_bound
  obtain ⟨Mb, hMb⟩ := M.basis.bdd
  have hs : ∀ i, 0 ≤ 2 * β + γ i := fun i => by linarith [M.beta_pos, M.gamma_nonneg i]
  refine ⟨T, hT1, hT0, ?_⟩
  -- the remainders `r_j = b_j - ∑_i T_{ji} p_i`
  set r : Fin (J + 1) → Freq d → ℝ := fun j ω => D.b j ω - ∑ i, T j i * jetCut (e i) (2 * β + γ i) ω
  have hrb : ∀ j, ∃ K, ∀ ω, |r j ω| ≤ K * (1 + ‖ω‖) ^ (-(2 * β + γR)) := by
    intro j
    refine bracket_of_bdd_decay (M := Mb + ∑ i, |T j i| * Me) (C := C)
      (by linarith [M.beta_pos, M.gammaR_pos]) (fun ω => ?_) (fun ω hω => ?_)
    · refine (abs_sub _ _).trans (add_le_add (hMb j ω) ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_jetCut_le (hs i) hMe0 (hMe i) ω).2 (abs_nonneg _)
    · have := hexp j 0 (by norm_num) ω hω
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
      have e1 : ∀ i, jetCut (e i) (2 * β + γ i) ω = jetTerm (e i) (2 * β + γ i) ω := fun i => by
        unfold jetCut; rw [Set.indicator_of_mem (show ω ∈ {ω : Freq d | 1 ≤ ‖ω‖} from hω)]
      simp only [r, e1]
      simpa using this
  choose K hK using hrb
  have hrm : ∀ j, AEStronglyMeasurable (r j) := fun j =>
    (M.basis.meas j).aestronglyMeasurable.sub (Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
      aestronglyMeasurable_const.mul (M.jetCut_meas i _))
  choose K' hK' using fun j => locVar_abs_le_bracket M.A_rapid M.A_cont (hrm j)
    (by linarith [M.beta_pos, M.gammaR_pos] : 0 ≤ 2 * β + γR) (hK j)
  refine ⟨∑ j, |K' j|, fun j κ => ?_⟩
  -- linearity of `v`
  have hpi : ∀ i, Integrable fun ω => jetCut (e i) (2 * β + γ i) ω * ‖D.A (ω - κ)‖ ^ 2 := fun i =>
    integrable_mul_window M.A_rapid M.A_cont (M.jetCut_meas i _)
      (fun ω => (abs_jetCut_le (hs i) hMe0 (hMe i) ω).2) κ
  have hri : Integrable fun ω => r j ω * ‖D.A (ω - κ)‖ ^ 2 :=
    integrable_mul_window M.A_rapid M.A_cont (hrm j) (C := Mb + ∑ i, |T j i| * Me) (fun ω => by
      refine (abs_sub _ _).trans (add_le_add (hMb j ω) ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_jetCut_le (hs i) hMe0 (hMe i) ω).2 (abs_nonneg _)) κ
  have hlin : locVar (D.b j) D.A κ - ∑ i, T j i * locVar (jetCut (e i) (2 * β + γ i)) D.A κ =
      locVar (r j) D.A κ := by
    unfold locVar
    have hsum : Integrable fun ω => ∑ i, T j i * (jetCut (e i) (2 * β + γ i) ω * ‖D.A (ω - κ)‖ ^ 2) :=
      integrable_finsetSum _ fun i _ => (hpi i).const_mul _
    have e1 : (fun ω => D.b j ω * ‖D.A (ω - κ)‖ ^ 2) = fun ω =>
        (∑ i, T j i * (jetCut (e i) (2 * β + γ i) ω * ‖D.A (ω - κ)‖ ^ 2)) + r j ω * ‖D.A (ω - κ)‖ ^ 2 := by
      funext ω; simp only [r]; rw [sub_mul, Finset.sum_mul]
      have : ∀ i, T j i * (jetCut (e i) (2 * β + γ i) ω * ‖D.A (ω - κ)‖ ^ 2) =
          T j i * jetCut (e i) (2 * β + γ i) ω * ‖D.A (ω - κ)‖ ^ 2 := fun i => by ring
      simp_rw [this]; ring
    rw [e1, integral_add hsum hri, integral_finsetSum _ fun i _ => (hpi i).const_mul _]
    simp_rw [integral_const_mul]; ring
  rw [hlin]
  refine (hK' j κ).trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _))
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |K' j|) (fun j _ => abs_nonneg _)
    (Finset.mem_univ j))
/-- `|κ|^{2β+γ_j} B_j(κ) → (∫W) e_j(κ/|κ|)`, uniformly in the direction. -/
lemma B_asymp (j : Fin (J + 1)) : ∀ ε > 0, ∃ R > 0, ∀ κ : Freq d, R ≤ ‖κ‖ →
    |‖κ‖ ^ (2 * β + γ j) * locVar (D.b j) D.A κ - (∫ η, ‖D.A η‖ ^ 2) * e j (‖κ‖⁻¹ • κ)| ≤ ε := by
  intro ε hε
  obtain ⟨T, hT1, hT0, K, hK⟩ := M.B_decomp
  obtain ⟨Me, hMe0, hMe⟩ := M.e_bound
  have hs : ∀ i, 0 ≤ 2 * β + γ i := fun i => by linarith [M.beta_pos, M.gamma_nonneg i]
  set I0 := ∫ η, ‖D.A η‖ ^ 2
  have hI0 : 0 ≤ I0 := integral_nonneg fun η => sq_nonneg _
  -- the number of terms
  set n : ℝ := (J : ℝ) + 3
  have hn : 0 < n := by positivity
  set ε₁ := ε / (n * (∑ i, |T j i| + 1))
  have hε₁ : 0 < ε₁ := by positivity
  -- each smoothed jet term
  choose Ri hRi0 hRi using fun i => locVar_jetCut_asymp M.A_rapid M.A_cont (M.basis.e_cont i) (hs i) ε₁ hε₁
  -- vanishing of the relative powers
  have hpow : ∀ q : ℝ, 0 < q → Tendsto (fun x : ℝ => x ^ (-q)) atTop (𝓝 0) := fun q hq => tendsto_rpow_neg_atTop hq
  have hγR : 0 < γR - γ j := by linarith [M.gamma_le j, M.gammaR]
  obtain ⟨R1, hR1⟩ := (hpow _ hγR).eventually (gt_mem_nhds (show (0 : ℝ) < ε₁ / (|K| + 1) by positivity))
    |> eventually_atTop.1
  have hgap : ∀ i, j < i → 0 < γ i - γ j := fun i h => sub_pos.2 (M.gamma_mono h)
  have hR2 : ∀ i, ∃ R2 : ℝ, ∀ x ≥ R2, j < i → x ^ (-(γ i - γ j)) < ε₁ / (I0 * Me + ε₁ + 1) := by
    intro i
    by_cases h : j < i
    · obtain ⟨R2, hR2⟩ := eventually_atTop.1 ((hpow _ (hgap i h)).eventually
        (gt_mem_nhds (show (0 : ℝ) < ε₁ / (I0 * Me + ε₁ + 1) by positivity)))
      exact ⟨R2, fun x hx _ => hR2 x hx⟩
    · exact ⟨0, fun x _ h' => absurd h' h⟩
  choose R2 hR2 using hR2
  set R := 1 + |R1| + ∑ i, (Ri i + |R2 i|)
  have hR : 0 < R := by
    have : 0 ≤ ∑ i, (Ri i + |R2 i|) := Finset.sum_nonneg fun i _ => by have := hRi0 i; positivity
    positivity
  have hRi_le : ∀ i, Ri i ≤ R := fun i => by
    have h1 : Ri i + |R2 i| ≤ ∑ i, (Ri i + |R2 i|) :=
      Finset.single_le_sum (f := fun i => Ri i + |R2 i|) (fun i _ => by have := hRi0 i; positivity)
        (Finset.mem_univ i)
    have := abs_nonneg (R2 i); have := abs_nonneg R1
    simp only [R]; linarith
  have hR2_le : ∀ i, R2 i ≤ R := fun i => by
    have h1 : Ri i + |R2 i| ≤ ∑ i, (Ri i + |R2 i|) :=
      Finset.single_le_sum (f := fun i => Ri i + |R2 i|) (fun i _ => by have := hRi0 i; positivity)
        (Finset.mem_univ i)
    have := le_abs_self (R2 i); have := abs_nonneg R1; have := hRi0 i
    simp only [R]; linarith
  have hR1_le : R1 ≤ R := by
    have : 0 ≤ ∑ i, (Ri i + |R2 i|) := Finset.sum_nonneg fun i _ => by have := hRi0 i; positivity
    have := le_abs_self R1
    simp only [R]; linarith
  refine ⟨R, hR, fun κ hκ => ?_⟩
  have hκ0 : 0 < ‖κ‖ := lt_of_lt_of_le hR hκ
  set x := ‖κ‖
  set sj := 2 * β + γ j
  have hBj := hK j κ
  -- split
  set Vp : Fin (J + 1) → ℝ := fun i => locVar (jetCut (e i) (2 * β + γ i)) D.A κ
  have hsplit : x ^ sj * locVar (D.b j) D.A κ - I0 * e j (‖κ‖⁻¹ • κ) =
      (x ^ sj * Vp j - I0 * e j (‖κ‖⁻¹ • κ)) + ∑ i ∈ Finset.univ.filter (fun i => j < i), T j i * (x ^ sj * Vp i)
        + x ^ sj * (locVar (D.b j) D.A κ - ∑ i, T j i * Vp i) := by
    have hsum : ∑ i, T j i * Vp i = Vp j + ∑ i ∈ Finset.univ.filter (fun i => j < i), T j i * Vp i := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => j < i)]
      have : ∑ i ∈ Finset.univ.filter (fun i => ¬ j < i), T j i * Vp i = Vp j := by
        rw [Finset.sum_eq_single j]
        · rw [hT1, one_mul]
        · intro i hi hij
          have : i < j := lt_of_le_of_ne (not_lt.1 (Finset.mem_filter.1 hi).2) hij
          rw [hT0 i j this, zero_mul]
        · intro h; exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ j, lt_irrefl j⟩) h
      rw [this]; ring
    have hm : ∑ i ∈ Finset.univ.filter (fun i => j < i), T j i * (x ^ sj * Vp i) =
        x ^ sj * ∑ i ∈ Finset.univ.filter (fun i => j < i), T j i * Vp i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsum, hm]; ring
  rw [hsplit]
  -- the main term
  have hmain : |x ^ sj * Vp j - I0 * e j (‖κ‖⁻¹ • κ)| ≤ ε₁ := by
    have h := hRi j κ ((hRi_le j).trans hκ)
    have hp1 : x ^ sj * x ^ (-sj) = 1 := by rw [← Real.rpow_add hκ0]; simp
    have e1 : x ^ sj * Vp j - I0 * e j (‖κ‖⁻¹ • κ) =
        x ^ sj * (Vp j - I0 * (e j (‖κ‖⁻¹ • κ) * x ^ (-sj))) := by
      have h : x ^ sj * (I0 * (e j (‖κ‖⁻¹ • κ) * x ^ (-sj))) = I0 * e j (‖κ‖⁻¹ • κ) := by
        calc _ = I0 * e j (‖κ‖⁻¹ • κ) * (x ^ sj * x ^ (-sj)) := by ring
          _ = _ := by rw [hp1, mul_one]
      rw [mul_sub, h]
    rw [e1, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hκ0 _)]
    calc x ^ sj * |Vp j - I0 * (e j (‖κ‖⁻¹ • κ) * x ^ (-sj))| ≤ x ^ sj * (ε₁ * x ^ (-sj)) :=
          mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hκ0.le _)
      _ = ε₁ := by rw [mul_comm ε₁, ← mul_assoc, hp1, one_mul]
  -- the higher jet terms
  have hhigh : ∀ i, j < i → |x ^ sj * Vp i| ≤ ε₁ := by
    intro i hij
    have h := hRi i κ ((hRi_le i).trans hκ)
    have hb : |Vp i| ≤ (I0 * Me + ε₁) * x ^ (-(2 * β + γ i)) := by
      have h2 : |I0 * (e i (‖κ‖⁻¹ • κ) * x ^ (-(2 * β + γ i)))| ≤ I0 * Me * x ^ (-(2 * β + γ i)) := by
        rw [abs_mul, abs_of_nonneg hI0, abs_mul, abs_of_nonneg (Real.rpow_nonneg hκ0.le _), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (hMe i _ (normalize_mem_sphere (norm_pos_iff.1 hκ0))) hI0) (Real.rpow_nonneg hκ0.le _)
      have := abs_sub_abs_le_abs_sub (Vp i) (I0 * (e i (‖κ‖⁻¹ • κ) * x ^ (-(2 * β + γ i))))
      nlinarith
    have hq := hR2 i x ((hR2_le i).trans hκ) hij
    have e1 : x ^ sj * x ^ (-(2 * β + γ i)) = x ^ (-(γ i - γ j)) := by
      rw [← Real.rpow_add hκ0]; congr 1; simp only [sj]; ring
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hκ0 _)]
    calc x ^ sj * |Vp i| ≤ x ^ sj * ((I0 * Me + ε₁) * x ^ (-(2 * β + γ i))) :=
          mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hκ0.le _)
      _ = (I0 * Me + ε₁) * x ^ (-(γ i - γ j)) := by rw [← e1]; ring
      _ ≤ (I0 * Me + ε₁ + 1) * (ε₁ / (I0 * Me + ε₁ + 1)) := by
          refine mul_le_mul (by linarith) hq.le (Real.rpow_nonneg hκ0.le _) (by positivity)
      _ = ε₁ := by field_simp
  -- the remainder
  have hrem : |x ^ sj * (locVar (D.b j) D.A κ - ∑ i, T j i * Vp i)| ≤ ε₁ := by
    have hq := hR1 x (hR1_le.trans hκ)
    have hle : (1 + x) ^ (-(2 * β + γR)) ≤ x ^ (-(2 * β + γR)) :=
      Real.rpow_le_rpow_of_nonpos hκ0 (by linarith) (by linarith [M.beta_pos, M.gammaR_pos])
    have e1 : x ^ sj * x ^ (-(2 * β + γR)) = x ^ (-(γR - γ j)) := by
      rw [← Real.rpow_add hκ0]; congr 1; simp only [sj]; ring
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hκ0 _)]
    calc x ^ sj * |locVar (D.b j) D.A κ - ∑ i, T j i * Vp i| ≤ x ^ sj * (|K| * x ^ (-(2 * β + γR))) := by
          refine mul_le_mul_of_nonneg_left (hBj.trans ?_) (Real.rpow_nonneg hκ0.le _)
          exact mul_le_mul (le_abs_self _) hle (Real.rpow_nonneg (by positivity) _) (abs_nonneg _)
      _ = |K| * x ^ (-(γR - γ j)) := by rw [← e1]; ring
      _ ≤ (|K| + 1) * (ε₁ / (|K| + 1)) := mul_le_mul (by linarith) hq.le (Real.rpow_nonneg hκ0.le _)
          (by positivity)
      _ = ε₁ := by field_simp
  -- total
  have hT : |∑ i ∈ Finset.univ.filter (fun i => j < i), T j i * (x ^ sj * Vp i)| ≤ (∑ i, |T j i|) * ε₁ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine (Finset.sum_le_sum fun i hi => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) fun i _ _ => by positivity)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hhigh i (Finset.mem_filter.1 hi).2) (abs_nonneg _)
  have htot : ε₁ + (∑ i, |T j i|) * ε₁ + ε₁ ≤ ε := by
    have : ε₁ * (∑ i, |T j i| + 2) ≤ ε := by
      simp only [ε₁]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have hT0' : 0 ≤ ∑ i, |T j i| := by positivity
      have hJ : (3 : ℝ) ≤ n := by simp only [n]; linarith [(Nat.cast_nonneg J : (0 : ℝ) ≤ J)]
      have h3 : ∑ i, |T j i| + 2 ≤ n * (∑ i, |T j i| + 1) := by nlinarith
      exact mul_le_mul_of_nonneg_left h3 hε.le
    linarith
  refine (abs_add_le _ _).trans ?_
  refine le_trans (add_le_add ((abs_add_le _ _).trans (add_le_add hmain hT)) hrem) htot
/-- **The regressor expansion** `a_j(k) = |k|^{-γ_j}ẽ_j(k/|k|) + o(|k|^{-γ_j})`. -/
theorem expansion : ∃ η : (Fin d → ℤ) → ℝ, Tendsto η cofinite (𝓝 0) ∧ ∀ k, D.K₀ ≤ ‖freqPt D.L k‖ → ∀ j,
    |D.a k j - ‖freqPt D.L k‖ ^ (-γ j) * dirC e j (freqPt D.L k)| ≤ |η k| * ‖freqPt D.L k‖ ^ (-γ j) := by
  obtain ⟨y0, hy0, -⟩ := M.basis.e_ne 0
  obtain ⟨y, hy, hmin⟩ := (isCompact_sphere (0 : Freq d) 1).exists_isMinOn ⟨y0, hy0⟩ (M.basis.e_cont 0)
  set m := e 0 y
  have hm : 0 < m := M.basis.e0_pos y hy
  obtain ⟨Me, hMe0, hMe⟩ := M.e_bound
  set I0 := ∫ η, ‖D.A η‖ ^ 2
  have hI0 : 0 < I0 := by
    obtain ⟨η₀, hη₀⟩ := M.chi_ne
    have := integral_weight_normSq_pos M.A_rapid M.A_cont hη₀ 0
    simpa using this
  -- the error function
  set η : (Fin d → ℤ) → ℝ := fun k => ∑ j, |D.a k j * ‖freqPt D.L k‖ ^ γ j - dirC e j (freqPt D.L k)|
  refine ⟨η, ?_, fun k hk j => ?_⟩
  · -- `η → 0`: from `B_asymp` and the ratio bound
    rw [Metric.tendsto_nhds]
    intro ε hε
    set μ₀ := I0 * m
    have hμ₀ : 0 < μ₀ := mul_pos hI0 hm
    set CG := I0 * Me
    set C' := (1 + CG / μ₀) * (2 / μ₀)
    have hC' : 0 < C' := by positivity
    set θ := min (μ₀ / 2) (ε / (2 * ((J : ℝ) + 1) * C'))
    have hθ : 0 < θ := lt_min (by positivity) (by positivity)
    choose R hR0 hR using fun j => M.B_asymp j θ hθ
    set R' := ∑ j, R j
    have hfin : {k : Fin d → ℤ | ‖freqPt D.L k‖ < R'}.Finite := by
      have := (tendsto_norm_latticePt_cofinite (d := d) (a := 2 * π / D.L) (by have := M.L_pos; positivity))
        |>.eventually (eventually_ge_atTop R')
      rw [Filter.eventually_cofinite] at this
      simpa using this
    refine hfin.subset fun k hk => ?_
    simp only [Set.mem_setOf_eq] at hk ⊢
    by_contra hlt
    push Not at hlt
    apply hk
    have hR'pos : 0 < R' := Finset.sum_pos (fun j _ => hR0 j) Finset.univ_nonempty
    have hκ0 : 0 < ‖freqPt D.L k‖ := lt_of_lt_of_le hR'pos hlt
    set κ := freqPt D.L k
    have hRj : ∀ j, R j ≤ ‖κ‖ := fun j => le_trans (Finset.single_le_sum (fun j _ => (hR0 j).le)
      (Finset.mem_univ j)) hlt
    have hsph := normalize_mem_sphere (norm_pos_iff.1 hκ0)
    have he0 : m ≤ e 0 (‖κ‖⁻¹ • κ) := hmin hsph
    have hterm : ∀ j, |D.a k j * ‖κ‖ ^ γ j - dirC e j κ| ≤ θ * C' := by
      intro j
      have h1 := hR j κ (hRj j)
      have h0 := hR 0 κ (hRj 0)
      rw [M.gamma_zero, add_zero] at h0
      have hB0 : 0 < locVar (D.b 0) D.A κ := M.B0_pos k
      have hr := ratio_close (P := 1) (Q := 1) one_pos one_pos hμ₀
        (show μ₀ ≤ I0 * e 0 (‖κ‖⁻¹ • κ) from mul_le_mul_of_nonneg_left he0 hI0.le)
        (show |I0 * e j (‖κ‖⁻¹ • κ)| ≤ CG by
          rw [abs_mul, abs_of_pos hI0]; exact mul_le_mul_of_nonneg_left (hMe j _ hsph) hI0.le)
        hθ.le (min_le_left _ _) (by rw [one_mul, mul_one]; exact h1) (by rw [one_mul, mul_one]; exact h0)
      have e1 : ‖κ‖ ^ (2 * β + γ j) * locVar (D.b j) D.A κ / (‖κ‖ ^ (2 * β) * locVar (D.b 0) D.A κ) =
          D.a k j * ‖κ‖ ^ γ j := by
        simp only [ContDesign.a, ContDesign.B]
        change ‖κ‖ ^ (2 * β + γ j) * locVar (D.b j) D.A κ / (‖κ‖ ^ (2 * β) * locVar (D.b 0) D.A κ) =
          locVar (D.b j) D.A κ / locVar (D.b 0) D.A κ * ‖κ‖ ^ γ j
        rw [Real.rpow_add hκ0]; field_simp
      have e2 : 1 / 1 * (I0 * e j (‖κ‖⁻¹ • κ) / (I0 * e 0 (‖κ‖⁻¹ • κ))) = dirC e j κ := by
        simp only [dirC]; field_simp
      rw [e1, e2] at hr
      simpa [C', mul_assoc] using hr
    calc dist (η k) 0 = η k := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun j _ => abs_nonneg _)]
      _ ≤ ∑ _j : Fin (J + 1), θ * C' := Finset.sum_le_sum fun j _ => hterm j
      _ = ((J : ℝ) + 1) * (θ * C') := by simp
      _ ≤ ((J : ℝ) + 1) * (ε / (2 * ((J : ℝ) + 1) * C') * C') := by
          gcongr; exact min_le_right _ _
      _ = ε / 2 := by field_simp
      _ < ε := by linarith
  · have hκ0 : 0 < ‖freqPt D.L k‖ := lt_of_lt_of_le M.K0_pos hk
    set x := ‖freqPt D.L k‖
    have hp : 0 < x ^ (-γ j) := Real.rpow_pos_of_pos hκ0 _
    have hx : x ^ (-γ j) * x ^ γ j = 1 := by rw [← Real.rpow_add hκ0]; simp
    have e1 : D.a k j - x ^ (-γ j) * dirC e j (freqPt D.L k) =
        x ^ (-γ j) * (D.a k j * x ^ γ j - dirC e j (freqPt D.L k)) := by
      calc D.a k j - x ^ (-γ j) * dirC e j (freqPt D.L k)
          = x ^ (-γ j) * (D.a k j * x ^ γ j) - x ^ (-γ j) * dirC e j (freqPt D.L k) := by
            rw [mul_comm (D.a k j), ← mul_assoc, hx, one_mul]
        _ = _ := by ring
    have hη0 : 0 ≤ η k := Finset.sum_nonneg fun j _ => abs_nonneg _
    rw [e1, abs_mul, abs_of_pos hp, mul_comm, abs_of_nonneg hη0]
    exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun j =>
      |D.a k j * x ^ γ j - dirC e j (freqPt D.L k)|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)) hp.le
end ContModelPaper

end Microergodic
