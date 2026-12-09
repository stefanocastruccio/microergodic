import Mathlib
import Microergodic.Grid.LogVarSecondOrder
import Microergodic.Grid.Arcones

/-!
# `GridPilotFacts` from the model, for `0 < m ≤ min(2, γ_{J+1}, γ_j (j ≥ 1))`
(paper: Section `app:gridbeta`, Lemma `lem:gridpilot`)

* `GridModelPaper.loc_p3`: the uniform localization `|p_{kℓ}|² ≤ C(1+|k+ℓ|)^{-(2d+3)}` with its exponent;
* `GridModelD.gridPilotMean2`: the field `mean` of `GridPilotFacts` from `GridLogVarRatio`, for `m ≤ d + 1`
  (`Grid.PilotMean` had `m ≤ d`, which for `d = 1` excluded the paper's `m = min(γ₁, 2) = 2`);
* `GridModelD.gridPilotFactsY`: **`GridPilotFacts D f β m η`** from the model alone, for
  `0 < m ≤ min(2, γ_{J+1}, γ_j (j ≥ 1))` (`arcones` by `Grid.Arcones`, `mean` by `Grid.LogVarSecondOrder`).
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean Finset Metric Asymptotics
open scoped Real Topology ENNReal

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d J : ℕ}

namespace GridModelPaper

variable {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : GridModelPaper D f μ e β γ γR)
include M

/-- `|p_{kℓ}|² ≤ C(1+|k+ℓ|)^{-(2d+3)}` on `𝒦_N`, for all `N`. -/
theorem loc_p3 : ∃ C : ℝ, ∀ N, ∀ k ∈ D.K N, ∀ l ∈ D.K N,
    pSq (D.S f N) (D.w N) k l ≤ C * (1 + ‖latticePt d (2 * π / D.L) (k + l)‖) ^ (-(2 * (d : ℝ) + 3)) := by
  obtain ⟨C, hC⟩ := M.sq_bound_eventually (S := fun N k l => ‖coefPCov (D.S f N) (D.w N k) (D.w N l)‖)
    (W := fun k l => ‖freqPt D.L k + freqPt D.L l‖) (fun k l => Or.inr rfl) (fun N k l => Or.inr ⟨rfl, rfl⟩)
  refine ⟨C, fun N k hk l hl => ?_⟩
  rw [← latticePt_add]
  exact hC N k hk l hl

end GridModelPaper

namespace GridModelD

variable {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ}
  {𝓑 : Set ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : GridModelD D f μ bF eF ℓ 𝓑 β γ γR)
include M

/-- **The field `mean` of `GridPilotFacts`** from the deterministic expansion `GridLogVarRatio`, for
`0 < η < 1` and `m ≤ d + 1` (the exponent `2d+3` of the uniform localization, made explicit). -/
theorem gridPilotMean2 {m η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hm : m ≤ (d : ℝ) + 1) (H : GridLogVarRatio D f β m η) :
    ∃ C, ∀ᶠ N in atTop, ∀ k ∈ D.ratioSet η N,
      |∫ y, D.logXE N (k + k) y ∂(multivariateGaussian 0 (D.S f N)) -
        ∫ y, D.logXE N k y ∂(multivariateGaussian 0 (D.S f N)) + 2 * β * Real.log 2| ≤
        C * (‖freqPt D.L k‖ ^ (-m) + (D.h N * ‖freqPt D.L k‖) ^ (2 * β)) := by
  obtain ⟨C, hC⟩ := H
  obtain ⟨Cp, hp⟩ := M.P.loc_p3
  set Mx : ℝ := 2 * (d : ℝ) + 3
  have hMx : 2 * (d : ℝ) + 2 < Mx := by simp only [Mx]; linarith
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  set Cp' := max Cp 0
  -- the pseudo-correlation is small for large `|k|`
  have hR0 : ∃ R0 : ℝ, 1 ≤ R0 ∧ ∀ x : ℝ, R0 ≤ x → 4 * √(Cp' * (1 + x) ^ (-Mx)) ≤ 1 := by
    have ht : Tendsto (fun x : ℝ => 4 * √(Cp' * (1 + x) ^ (-Mx))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => (1 + x) ^ (-Mx)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by linarith)).comp (tendsto_atTop_add_const_left _ 1 tendsto_id)
      have h2 := ((h1.const_mul Cp').sqrt).const_mul 4
      simpa using h2
    obtain ⟨R0, hR0⟩ := eventually_atTop.1 (ht.eventually (Iic_mem_nhds one_pos))
    exact ⟨max R0 1, le_max_right _ _, fun x hx => hR0 x (le_trans (le_max_left _ _) hx)⟩
  obtain ⟨R0, hR01, hR0⟩ := hR0
  have hpk : ∀ N, ∀ k ∈ D.K N, ∀ l ∈ D.K N, √(pSq (D.S f N) (D.w N) l l) ≤
      √Cp' * (1 + ‖latticePt d (2 * π / D.L) (l + l)‖) ^ (-(Mx / 2)) := by
    intro N k _ l hl
    have h1 := (hp N l hl l hl).trans (mul_le_mul_of_nonneg_right (le_max_left Cp 0)
      (Real.rpow_nonneg (by positivity) _))
    calc √(pSq (D.S f N) (D.w N) l l) ≤ √(Cp' * (1 + ‖latticePt d (2 * π / D.L) (l + l)‖) ^ (-Mx)) :=
          Real.sqrt_le_sqrt h1
      _ = √Cp' * (1 + ‖latticePt d (2 * π / D.L) (l + l)‖) ^ (-(Mx / 2)) := by
          rw [Real.sqrt_mul (le_max_right _ _), sqrt_rpow_neg' (by positivity)]
  refine ⟨|C| + 8 * √Cp' * 2 ^ Mx, ?_⟩
  have hMt := M.P.Mη_tendsto hη1
  filter_upwards [hC, M.P.Mη_le_R hη0, hMt.eventually_ge_atTop (4 * R0)] with N hN hMR hMR0 k hk
  obtain ⟨hkK, hkkK⟩ := M.P.ratioSet_sub_K hMR hk
  have hk4 : ((D.Mη η N : ℕ) : ℝ) / 4 < ‖freqPt D.L k‖ := by
    unfold GridDesign.ratioSet at hk
    exact (Finset.mem_filter.1 hk).2
  have hxR0 : R0 ≤ ‖freqPt D.L k‖ := by linarith
  set x := ‖freqPt D.L k‖
  have hx1 : 1 ≤ x := le_trans hR01 hxR0
  have hx0 : 0 < x := by linarith
  have hlat : ∀ l : Fin d → ℤ, latticePt d (2 * π / D.L) (l + l) = freqPt D.L (l + l) := fun l => rfl
  -- the pseudo-correlations at `k` and `2k`
  have hp1 : √(pSq (D.S f N) (D.w N) k k) ≤ √Cp' * (1 + 2 * x) ^ (-(Mx / 2)) := by
    have := hpk N k hkK k hkK
    rwa [hlat, GridModelPaper.norm_freqPt_add_self'] at this
  have hp2 : √(pSq (D.S f N) (D.w N) (k + k) (k + k)) ≤ √Cp' * (1 + 4 * x) ^ (-(Mx / 2)) := by
    have := hpk N k hkK (k + k) hkkK
    rwa [hlat, GridModelPaper.norm_freqPt_add_self', GridModelPaper.norm_freqPt_add_self', ← mul_assoc,
      show (2 : ℝ) * 2 = 4 by norm_num] at this
  have hsmall : ∀ y : ℝ, 2 * x ≤ y → √Cp' * (1 + y) ^ (-(Mx / 2)) ≤ √Cp' * 2 ^ Mx * x ^ (-m) ∧
      4 * (√Cp' * (1 + y) ^ (-(Mx / 2))) ≤ 1 := by
    intro y hy
    have hy0 : 0 < 1 + y := by linarith
    constructor
    · have hh : (1 + y) ^ (-(Mx / 2)) ≤ 2 ^ Mx * x ^ (-m) :=
        calc (1 + y) ^ (-(Mx / 2)) ≤ x ^ (-(Mx / 2)) :=
              Real.rpow_le_rpow_of_nonpos hx0 (by linarith) (by linarith)
          _ ≤ x ^ (-m) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
          _ ≤ 2 ^ Mx * x ^ (-m) := le_mul_of_one_le_left (Real.rpow_nonneg hx0.le _)
              (Real.one_le_rpow (by norm_num) (by linarith))
      calc √Cp' * (1 + y) ^ (-(Mx / 2)) ≤ √Cp' * (2 ^ Mx * x ^ (-m)) :=
            mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg _)
        _ = √Cp' * 2 ^ Mx * x ^ (-m) := by ring
    · have h := hR0 y (by linarith)
      have e : √(Cp' * (1 + y) ^ (-Mx)) = √Cp' * (1 + y) ^ (-(Mx / 2)) := by
        rw [Real.sqrt_mul (le_max_right _ _), sqrt_rpow_neg' hy0.le]
      rwa [e] at h
  obtain ⟨hs1, hs1'⟩ := hsmall (2 * x) le_rfl
  obtain ⟨hs2, hs2'⟩ := hsmall (4 * x) (by linarith)
  have e1 := M.integral_logXE_sub N hkK (hp1.trans' le_rfl |> fun h => (mul_le_mul_of_nonneg_left h
    (by norm_num)).trans hs1')
  have e2 := M.integral_logXE_sub N hkkK ((mul_le_mul_of_nonneg_left hp2 (by norm_num)).trans hs2')
  have hlv := hN k hk
  have hq0 : 0 ≤ x ^ (-m) + (D.h N * x) ^ (2 * β) :=
    add_nonneg (Real.rpow_nonneg hx0.le _) (Real.rpow_nonneg (mul_nonneg (M.P.design.h_pos N).le hx0.le) _)
  have hxm : 0 ≤ x ^ (-m) := Real.rpow_nonneg hx0.le _
  have t1 : 4 * √(pSq (D.S f N) (D.w N) k k) ≤ 4 * (√Cp' * 2 ^ Mx * x ^ (-m)) :=
    mul_le_mul_of_nonneg_left (hp1.trans hs1) (by norm_num)
  have t2 : 4 * √(pSq (D.S f N) (D.w N) (k + k) (k + k)) ≤ 4 * (√Cp' * 2 ^ Mx * x ^ (-m)) :=
    mul_le_mul_of_nonneg_left (hp2.trans hs2) (by norm_num)
  have hC' : C * (x ^ (-m) + (D.h N * x) ^ (2 * β)) ≤ |C| * (x ^ (-m) + (D.h N * x) ^ (2 * β)) :=
    mul_le_mul_of_nonneg_right (le_abs_self C) hq0
  set a := ∫ y, D.logXE N (k + k) y ∂(multivariateGaussian 0 (D.S f N))
  set b := ∫ y, D.logXE N k y ∂(multivariateGaussian 0 (D.S f N))
  set la := Real.log (coefVar (D.S f N) (D.w N) (k + k))
  set lb := Real.log (coefVar (D.S f N) (D.w N) k)
  have e : a - b + 2 * β * Real.log 2 = (la - lb + 2 * β * Real.log 2) + (a - la - logConstE) -
      (b - lb - logConstE) := by ring
  rw [e]
  have hfin : 8 * √Cp' * 2 ^ Mx * (x ^ (-m) + (D.h N * x) ^ (2 * β)) ≥ 8 * (√Cp' * 2 ^ Mx * x ^ (-m)) := by
    have : 0 ≤ 8 * √Cp' * 2 ^ Mx * (D.h N * x) ^ (2 * β) := by
      have := Real.rpow_nonneg (mul_nonneg (M.P.design.h_pos N).le hx0.le) (2 * β); positivity
    nlinarith
  calc |(la - lb + 2 * β * Real.log 2) + (a - la - logConstE) - (b - lb - logConstE)|
      ≤ |la - lb + 2 * β * Real.log 2| + |a - la - logConstE| + |b - lb - logConstE| := by
        have := abs_sub (la - lb + 2 * β * Real.log 2 + (a - la - logConstE)) (b - lb - logConstE)
        linarith [abs_add_le (la - lb + 2 * β * Real.log 2) (a - la - logConstE)]
    _ ≤ |C| * (x ^ (-m) + (D.h N * x) ^ (2 * β)) + 4 * (√Cp' * 2 ^ Mx * x ^ (-m)) +
        4 * (√Cp' * 2 ^ Mx * x ^ (-m)) := by
        gcongr
        · exact hlv.trans hC'
        · exact e2.trans t2
        · exact e1.trans t1
    _ ≤ (|C| + 8 * √Cp' * 2 ^ Mx) * (x ^ (-m) + (D.h N * x) ^ (2 * β)) := by nlinarith

/-- **`GridPilotFacts` from the model**, for `0 < m ≤ min(2, γ_{J+1}, γ_j (j ≥ 1))` and `0 < η < 1`. -/
theorem gridPilotFactsY {m η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hm0 : 0 < m) (hm2 : m ≤ 2) (hmR : m ≤ γR)
    (hmj : ∀ j, j ≠ 0 → m ≤ γ j) : GridPilotFacts D f β m η where
  arcones := M.gridArcones
  mean := M.gridPilotMean2 hη0 hη1 (by
      have : (1 : ℝ) ≤ d := by exact_mod_cast M.model.d_pos
      linarith)
    (M.gridLogVarRatio2 hm0 hm2 hmR hmj hη0 hη1)

end GridModelD

end Microergodic
