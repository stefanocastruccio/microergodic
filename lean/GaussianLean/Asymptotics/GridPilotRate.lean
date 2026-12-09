import Mathlib
import GaussianLean.Asymptotics.StochasticOrder

/-!
# Rates `h^{d/4}(log(1/h))^{-3/2}` as `h → 0⁺`, and a pilot condition from an error bound
(the paper's Lemma `lem:gridpilot`, exponent arithmetic)

* `pilotRateG d N = N^(-d/4)(log N)^(-3/2)`, `gridRate d h = pilotRateG d h⁻¹`;
* `gridRate_iff`: `h^e = o(gridRate d h)` iff `e > d/4`; `gridPilot_window_iff`, `gridPilot_meets_condition`: the three
  error terms `M^{-d/2}`, `M^{-m}`, `(hM)^{2β}` with `M = ⌊h^{-(1-η)}⌋` are `o(gridRate d h)` iff `η` is in the window
  `d/(8β) < η < min{1/2, 1 - d/(4m)}`;
* `gridPilot_condition_of_bound`: if `E_N = U_N + V_N` with `U_N = O_P(M^{-d/2})` and `|V_N| ≤ C(M^{-m} + (hM)^{2β})`,
  `η` in the window, then `E_N = o_P(gridRate d h_N)`.
-/

open Real Filter Asymptotics Topology MeasureTheory

namespace GaussianLean

set_option linter.unusedSectionVars false

/-- `N^(-d/4)(log N)^(-3/2)` (local copy, so this file is standalone). -/
noncomputable def pilotRateG (d N : ℝ) : ℝ := N ^ (-(d / 4)) * Real.log N ^ (-(3 / 2 : ℝ))

/-- The grid pilot rate `h^(d/4) (log(1/h))^(-3/2)`, written as `pilotRateG d (1/h)`. -/
noncomputable def gridRate (d h : ℝ) : ℝ := pilotRateG d h⁻¹

theorem pilotRateG_pos {d N : ℝ} (hN : 1 < N) : 0 < pilotRateG d N :=
  mul_pos (rpow_pos_of_pos (by linarith) _) (rpow_pos_of_pos (Real.log_pos hN) _)

theorem rpow_neg_eq_ratio_mul' {d m N : ℝ} (hN : 1 < N) :
    N ^ (-m) = (Real.log N ^ (3 / 2 : ℝ) / N ^ (m - d / 4)) * pilotRateG d N := by
  have hN0 : 0 < N := by linarith
  have hl : 0 < Real.log N := Real.log_pos hN
  unfold pilotRateG
  rw [rpow_neg hN0.le, rpow_neg hN0.le, rpow_neg hl.le, rpow_sub hN0]
  have h1 : 0 < N ^ m := rpow_pos_of_pos hN0 _
  have h2 : 0 < N ^ (d / 4) := rpow_pos_of_pos hN0 _
  have h3 : 0 < Real.log N ^ (3 / 2 : ℝ) := rpow_pos_of_pos hl _
  field_simp

theorem pilotRateG_iff (d m : ℝ) :
    (fun N : ℝ => N ^ (-m)) =o[atTop] pilotRateG d ↔ d / 4 < m := by
  constructor
  · intro h
    by_contra hm
    push Not at hm
    have ht := h.tendsto_div_nhds_zero
    have hge : ∀ᶠ N in atTop, 1 ≤ N ^ (-m) / pilotRateG d N := by
      filter_upwards [eventually_ge_atTop (Real.exp 1)] with N hN
      have hN1 : 1 < N := lt_of_lt_of_le (Real.one_lt_exp_iff.2 one_pos) hN
      have hl : 1 ≤ Real.log N := by
        rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hN
      rw [rpow_neg_eq_ratio_mul' (d := d) hN1, mul_div_assoc, div_self (pilotRateG_pos hN1).ne', mul_one,
        div_eq_mul_inv, ← rpow_neg (by linarith), neg_sub]
      exact one_le_mul_of_one_le_of_one_le (one_le_rpow hl (by norm_num))
        (one_le_rpow hN1.le (by linarith))
    have := ge_of_tendsto ht hge
    norm_num at this
  · intro hm
    have h0 : Tendsto (fun N : ℝ => Real.log N ^ (3 / 2 : ℝ) / N ^ (m - d / 4)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_rpow_atTop (3 / 2) (by linarith)).tendsto_div_nhds_zero
    have h1 := (isLittleO_one_iff ℝ).2 h0 |>.mul_isBigO (isBigO_refl (pilotRateG d) atTop)
    simp only [one_mul] at h1
    refine h1.congr' ?_ (EventuallyEq.refl _ _)
    filter_upwards [eventually_gt_atTop 1] with N hN
    exact (rpow_neg_eq_ratio_mul' hN).symm

/-- `h^e = o(h^(d/4)(log(1/h))^(-3/2))` as `h → 0⁺` iff `e > d/4`. -/
theorem gridRate_iff (d e : ℝ) :
    (fun h : ℝ => h ^ e) =o[𝓝[>] 0] gridRate d ↔ d / 4 < e := by
  rw [← pilotRateG_iff d e]
  have hinv : ∀ h : ℝ, 0 < h → h ^ e = (h⁻¹) ^ (-e) := by
    intro h hh; rw [rpow_neg (inv_nonneg.2 hh.le), inv_rpow hh.le, inv_inv]
  constructor
  · intro H
    have := H.comp_tendsto tendsto_inv_atTop_nhdsGT_zero
    refine this.congr' ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with N hN
      simp only [Function.comp]; rw [hinv _ (inv_pos.2 hN), inv_inv]
    · filter_upwards [eventually_gt_atTop 0] with N hN
      simp only [Function.comp, gridRate, inv_inv]
  · intro H
    have := H.comp_tendsto tendsto_inv_nhdsGT_zero
    refine this.congr' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with h hh
      simp only [Function.comp]; rw [hinv _ hh]
    · exact EventuallyEq.refl _ _

/-- `lem:gridpilot` / `thm:grid`(b): the three error exponents are all large enough iff `η` lies in the window
`d/(8β) < η < min(1/2, 1 - d/(4m))` (`d, β, m > 0`). -/
theorem gridPilot_window_iff {d β m η : ℝ} (hd : 0 < d) (hβ : 0 < β) (hm : 0 < m) :
    ((fun h : ℝ => h ^ ((1 - η) * (d / 2))) =o[𝓝[>] 0] gridRate d ∧
      (fun h : ℝ => h ^ ((1 - η) * m)) =o[𝓝[>] 0] gridRate d ∧
      (fun h : ℝ => h ^ (2 * β * η)) =o[𝓝[>] 0] gridRate d) ↔
    (d / (8 * β) < η ∧ η < min (1 / 2) (1 - d / (4 * m))) := by
  rw [gridRate_iff, gridRate_iff, gridRate_iff, lt_min_iff]
  have p1 : d / 4 < (1 - η) * (d / 2) ↔ η < 1 / 2 := by
    constructor <;> intro h <;> nlinarith
  have q2 : d / (4 * m) < 1 - η ↔ d < (1 - η) * (4 * m) := div_lt_iff₀ (by positivity)
  have p2 : d / 4 < (1 - η) * m ↔ η < 1 - d / (4 * m) := by
    rw [lt_sub_comm, q2]; constructor <;> intro h <;> linarith
  have q3 : d / (8 * β) < η ↔ d < η * (8 * β) := div_lt_iff₀ (by positivity)
  have p3 : d / 4 < 2 * β * η ↔ d / (8 * β) < η := by
    rw [q3]; constructor <;> intro h <;> linarith
  rw [p1, p2, p3]
  tauto

/-- `⌊x⌋₊ ≥ x/2` for `x ≥ 1`. -/
theorem floor_ge_half {x : ℝ} (hx : 1 ≤ x) : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  have h1 := Nat.lt_floor_add_one x
  have h2 : (1:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast Nat.one_le_floor_iff x |>.2 hx
  linarith

/-- With `M = ⌊h^(-(1-η))⌋`, `M^(-a) ≤ 2^a h^((1-η)a)` for small `h` (`a ≥ 0`, `η < 1`). -/
theorem floorM_rpow_neg_le {η a : ℝ} (hη : η < 1) (ha : 0 ≤ a) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ((⌊h ^ (-(1 - η))⌋₊ : ℝ)) ^ (-a) ≤ 2 ^ a * h ^ ((1 - η) * a) := by
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with h hh
  have hh0 : 0 < h := hh.1
  have hx : 1 ≤ h ^ (-(1 - η)) := one_le_rpow_of_pos_of_le_one_of_nonpos hh0 hh.2.le (by linarith)
  have hM := floor_ge_half hx
  have hxpos : 0 < h ^ (-(1 - η)) / 2 := by positivity
  calc ((⌊h ^ (-(1 - η))⌋₊ : ℝ)) ^ (-a) ≤ (h ^ (-(1 - η)) / 2) ^ (-a) :=
        rpow_le_rpow_of_nonpos hxpos hM (by linarith)
    _ = 2 ^ a * h ^ ((1 - η) * a) := by
        rw [div_rpow (rpow_nonneg hh0.le _) (by norm_num), ← rpow_mul hh0.le, rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
        rw [show -(1 - η) * -a = (1 - η) * a by ring]
        field_simp

/-- `(hM)^(2β) ≤ h^(2βη)` with `M = ⌊h^(-(1-η))⌋`. -/
theorem floorM_alias_le {η β : ℝ} (hβ : 0 < β) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), (h * (⌊h ^ (-(1 - η))⌋₊ : ℝ)) ^ (2 * β) ≤ h ^ (2 * β * η) := by
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh0 : 0 < h := hh
  have hM : (⌊h ^ (-(1 - η))⌋₊ : ℝ) ≤ h ^ (-(1 - η)) := Nat.floor_le (rpow_nonneg hh0.le _)
  have e : h * h ^ (-(1 - η)) = h ^ η := by
    have := rpow_add hh0 1 (-(1 - η))
    rw [rpow_one] at this
    rw [← this]; ring_nf
  calc (h * (⌊h ^ (-(1 - η))⌋₊ : ℝ)) ^ (2 * β) ≤ (h * h ^ (-(1 - η))) ^ (2 * β) :=
        rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hM hh0.le) (by linarith)
    _ = h ^ (2 * β * η) := by rw [e, ← rpow_mul hh0.le]; ring_nf

/-- `lem:gridpilot`, last claim, with the floor: if `η` is in the window then
`O(M^(-d/2)) + O(M^(-m)) + O((hM)^(2β)) = o(h^(d/4)(log(1/h))^(-3/2))`. -/
theorem gridPilot_meets_condition {E₁ E₂ E₃ : ℝ → ℝ} {d β m η : ℝ} (hd : 0 < d) (hβ : 0 < β)
    (hm : 0 < m) (hw : d / (8 * β) < η ∧ η < min (1 / 2) (1 - d / (4 * m)))
    (h₁ : E₁ =O[𝓝[>] 0] fun h => ((⌊h ^ (-(1 - η))⌋₊ : ℝ)) ^ (-(d / 2)))
    (h₂ : E₂ =O[𝓝[>] 0] fun h => ((⌊h ^ (-(1 - η))⌋₊ : ℝ)) ^ (-m))
    (h₃ : E₃ =O[𝓝[>] 0] fun h => (h * (⌊h ^ (-(1 - η))⌋₊ : ℝ)) ^ (2 * β)) :
    (fun h => E₁ h + E₂ h + E₃ h) =o[𝓝[>] 0] gridRate d := by
  obtain ⟨o1, o2, o3⟩ := (gridPilot_window_iff hd hβ hm).2 hw
  have hη1 : η < 1 := lt_of_lt_of_le hw.2 (min_le_left _ _) |>.trans (by norm_num)
  have b1 : (fun h : ℝ => ((⌊h ^ (-(1 - η))⌋₊ : ℝ)) ^ (-(d / 2))) =O[𝓝[>] 0]
      fun h => h ^ ((1 - η) * (d / 2)) := by
    apply IsBigO.of_bound (2 ^ (d / 2))
    filter_upwards [floorM_rpow_neg_le hη1 (by linarith : (0:ℝ) ≤ d / 2), self_mem_nhdsWithin]
      with h hle hh
    rw [Real.norm_of_nonneg (rpow_nonneg (Nat.cast_nonneg _) _),
      Real.norm_of_nonneg (rpow_nonneg (le_of_lt hh) _)]
    exact hle
  have b2 : (fun h : ℝ => ((⌊h ^ (-(1 - η))⌋₊ : ℝ)) ^ (-m)) =O[𝓝[>] 0]
      fun h => h ^ ((1 - η) * m) := by
    apply IsBigO.of_bound (2 ^ m)
    filter_upwards [floorM_rpow_neg_le hη1 hm.le, self_mem_nhdsWithin] with h hle hh
    rw [Real.norm_of_nonneg (rpow_nonneg (Nat.cast_nonneg _) _),
      Real.norm_of_nonneg (rpow_nonneg (le_of_lt hh) _)]
    exact hle
  have b3 : (fun h : ℝ => (h * (⌊h ^ (-(1 - η))⌋₊ : ℝ)) ^ (2 * β)) =O[𝓝[>] 0]
      fun h => h ^ (2 * β * η) := by
    apply IsBigO.of_bound 1
    filter_upwards [floorM_alias_le (η := η) hβ, self_mem_nhdsWithin] with h hle hh
    have hh0 : (0:ℝ) < h := hh
    rw [Real.norm_of_nonneg (rpow_nonneg (by positivity) _),
      Real.norm_of_nonneg (rpow_nonneg hh0.le _), one_mul]
    exact hle
  exact ((h₁.trans b1).trans_isLittleO o1).add ((h₂.trans b2).trans_isLittleO o2)
    |>.add ((h₃.trans b3).trans_isLittleO o3)

/-! ### Lemma `lem:gridpilot`, last claim: the bound gives the pilot condition -/

/-- **Lemma `lem:gridpilot`, last claim.** If `β̃ - β = U_N + V_N` with `U_N = O_P(M^{-d/2})` and
`|V_N| ≤ C(M^{-m} + (hM)^{2β})`, `M = ⌊h^{-(1-η)}⌋`, `m = min(γ₁, 2)`, and `d/(8β) < η < min{1/2, 1 - d/(4m)}`,
then `β̃ - β = o_P(h^{d/4}{log(1/h)}^{-3/2})`. -/
theorem gridPilot_condition_of_bound {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)}
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)] {h : ℕ → ℝ}
    (hpos : ∀ N, 0 < h N) (h0 : Tendsto h atTop (𝓝 0)) {d β m η : ℝ} (hd : 0 < d) (hβ : 0 < β) (hm : 0 < m)
    (hw : d / (8 * β) < η ∧ η < min (1 / 2) (1 - d / (4 * m)))
    {E U : ∀ N, Ω N → ℝ} {V : ℕ → ℝ} (hEUV : ∀ N ω, E N ω = U N ω + V N)
    (hU : IsBigOP P atTop U (fun N => ((⌊h N ^ (-(1 - η))⌋₊ : ℕ) : ℝ) ^ (-(d / 2))))
    (hV : ∃ C, ∀ᶠ N in atTop, |V N| ≤ C * ((((⌊h N ^ (-(1 - η))⌋₊ : ℕ) : ℝ) ^ (-m)) +
      (h N * ((⌊h N ^ (-(1 - η))⌋₊ : ℕ) : ℝ)) ^ (2 * β))) :
    IsLittleOP P atTop E (fun N => gridRate d (h N)) := by
  have hh : Tendsto h atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨h0, Eventually.of_forall fun N => hpos N⟩
  set F1 : ℝ → ℝ := fun x => ((⌊x ^ (-(1 - η))⌋₊ : ℕ) : ℝ) ^ (-(d / 2))
  set F2 : ℝ → ℝ := fun x => ((⌊x ^ (-(1 - η))⌋₊ : ℕ) : ℝ) ^ (-m)
  set F3 : ℝ → ℝ := fun x => (x * ((⌊x ^ (-(1 - η))⌋₊ : ℕ) : ℝ)) ^ (2 * β)
  have hsum := gridPilot_meets_condition (E₁ := F1) (E₂ := F2) (E₃ := F3) hd hβ hm hw
    (isBigO_refl _ _) (isBigO_refl _ _) (isBigO_refl _ _)
  -- each of the three pieces is `o(gridRate)`
  have hnn : ∀ x, 0 ≤ F1 x ∧ 0 ≤ F2 x ∧ 0 < x → 0 ≤ F3 x := fun x hx =>
    Real.rpow_nonneg (mul_nonneg hx.2.2.le (Nat.cast_nonneg _)) _
  have h1 : F1 =o[𝓝[>] 0] gridRate d := by
    refine IsBigO.trans_isLittleO ?_ hsum
    refine IsBigO.of_bound 1 ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : (0 : ℝ) < x := hx
    have a1 : 0 ≤ F1 x := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have a2 : 0 ≤ F2 x := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have a3 : 0 ≤ F3 x := Real.rpow_nonneg (mul_nonneg hx0.le (Nat.cast_nonneg _)) _
    rw [Real.norm_of_nonneg a1, Real.norm_of_nonneg (by positivity), one_mul]; linarith
  have h23 : (fun x => F2 x + F3 x) =o[𝓝[>] 0] gridRate d := by
    refine IsBigO.trans_isLittleO ?_ hsum
    refine IsBigO.of_bound 1 ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : (0 : ℝ) < x := hx
    have a1 : 0 ≤ F1 x := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have a2 : 0 ≤ F2 x := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have a3 : 0 ≤ F3 x := Real.rpow_nonneg (mul_nonneg hx0.le (Nat.cast_nonneg _)) _
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]; linarith
  have hU' : IsLittleOP P atTop U (fun N => gridRate d (h N)) := hU.trans_isLittleO (h1.comp_tendsto hh)
  obtain ⟨C, hC⟩ := hV
  have hV' : (fun N => V N) =o[atTop] fun N => gridRate d (h N) := by
    refine IsBigO.trans_isLittleO ?_ (h23.comp_tendsto hh)
    refine IsBigO.of_bound C ?_
    filter_upwards [hC] with N hN
    have a2 : 0 ≤ F2 (h N) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have a3 : 0 ≤ F3 (h N) := Real.rpow_nonneg (mul_nonneg (hpos N).le (Nat.cast_nonneg _)) _
    rw [Real.norm_eq_abs, Function.comp_apply, Real.norm_of_nonneg (by positivity)]
    exact hN
  have hV'' : IsLittleOP P atTop (fun N (_ : Ω N) => V N) (fun N => gridRate d (h N)) :=
    isLittleOP_of_isLittleO hV'
  exact (hU'.add hV'').congr_norm (Eventually.of_forall fun N ω => by rw [hEUV])

end GaussianLean
