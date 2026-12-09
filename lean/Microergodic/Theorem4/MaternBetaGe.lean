import Mathlib
import Microergodic.Theorem4.LogEnvelope
import Microergodic.Theorem4.MaternBetaReduction

/-!
# Corollary `cor:materbeta`: `(G_e)_{1β} = 0`
(paper: proof of Proposition `prop:onestep`, step (e), "Gram matrix": "For a boundary coordinate,
`∑_k |k|^{-d/2}|λ_N(k)| = O(N^{d/2}) = o((N^d log N)^{1/2})`, so `(G_e)_{Jβ} = 0`"; Corollary
`cor:materbeta`)

* `Ge_one_last_eq_zero`: for `d = 4`, `J = 1`, `γ_1 = 2`, `(G_e)_{1β} = 0`, from `ExtRegressorFacts` (`env`,
  `diag_lower`, `normGram_tendsto`), (C1) and the boundary rate `D_{N,11} ≥ c log R_N` of Lemma `lem:G`:
  `|∑_k a_1(k)λ_N(k)| ≤ C∑_k |k|^{-2}ℓ_N(k) ≤ C'R_N^2`, while `√(D_{N,11}D^e_{N,ββ}) ≥ c'R_N^2(log R_N)^{1/2}`.
* `cor_materbeta_full`: Corollary `cor:materbeta` without the hypothesis `(G_e)_{1β} = 0`.
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean Finset
open scoped Real Topology

namespace Microergodic

set_option linter.unusedSectionVars false

/-- `1 + |log(x/R)| ≤ (1 + 1/t) R^t x^{-t}` for `0 < x ≤ R`. -/
lemma logEnv_le_rpow {x R t : ℝ} (hx : 0 < x) (hxR : x ≤ R) (ht : 0 < t) :
    1 + |Real.log (x / R)| ≤ (1 + 1 / t) * (R ^ t * x ^ (-t)) := by
  have hR : 0 < R := lt_of_lt_of_le hx hxR
  have hy : 1 ≤ R / x := (one_le_div hx).2 hxR
  rw [abs_of_nonpos (Real.log_nonpos (by positivity) ((div_le_one hR).2 hxR))]
  have : -Real.log (x / R) = Real.log (R / x) := by
    rw [Real.log_div hR.ne' hx.ne', Real.log_div hx.ne' hR.ne']; ring
  rw [this]
  have h := one_add_log_le_rpow hy ht
  rw [Real.div_rpow hR.le hx.le] at h
  rwa [Real.rpow_neg hx.le, ← div_eq_mul_inv]

namespace ContModelPaper

variable {D : ContDesign 4 1} {f : Freq 4 → ℝ} {μ : Fin 2 → ℝ} {e : Fin 2 → Freq 4 → ℝ}
  {β : ℝ} {γ : Fin 2 → ℝ} {γR : ℝ} (M : ContModelPaper D f μ e β γ γR)
include M

/-- `∑_{𝒦_N} |a_1(k)λ_N(k)| = O(R_N²)` (`d = 4`, `γ_1 = 2`). -/
lemma sum_a1_lam_le (S : ContSmoothingFacts D f μ e γ γR) (hγ1 : γ 1 = 2) {lam : ℕ → (Fin 4 → ℤ) → ℝ}
    {Ge : Matrix (Fin 3) (Fin 3) ℝ} (X : ExtRegressorFacts D lam Ge) :
    ∃ C, ∀ᶠ N in atTop, ∑ k ∈ D.K N, |D.a k 1 * lam N k| ≤ C * D.R N ^ 2 := by
  obtain ⟨C1, hC1⟩ := M.C1_K S
  obtain ⟨Cl, hCl⟩ := X.env
  obtain ⟨C, hC0, hC⟩ := sum_rpow_freqSet_le (d := 4) (by norm_num) M.L_pos M.K0_pos (γ := 5 / 4) (by norm_num)
    (by norm_num)
  refine ⟨|C1| * |Cl| * 3 * C, ?_⟩
  filter_upwards [M.R_tendsto.eventually_ge_atTop D.K₀, M.R_tendsto.eventually_ge_atTop (Real.exp 1)]
    with N h1 h2
  have hRp := M.R_pos N
  have hs := hC _ h1 h2
  simp only [envRate, show (2 : ℝ) * (5 / 4) < ((4 : ℕ) : ℝ) by norm_num, ite_true] at hs
  have hpt : ∀ k ∈ D.K N, |D.a k 1 * lam N k| ≤
      (|C1| * |Cl| * 3 * D.R N ^ (1 / 2 : ℝ)) * ‖freqPt D.L k‖ ^ (-(2 * (5 / 4 : ℝ))) := by
    intro k hk
    obtain ⟨-, hk1, hk2⟩ := (mem_freqSet M.L_pos).1 hk
    have hx : 0 < ‖freqPt D.L k‖ := lt_of_lt_of_le M.K0_pos hk1
    have ha := hC1 N k hk 1
    rw [hγ1] at ha
    have hl := hCl N k hk
    have hle := logEnv_le_rpow hx hk2 (t := 1 / 2) (by norm_num)
    unfold ContDesign.logEnv at hl
    have hxa : 0 ≤ ‖freqPt D.L k‖ ^ (-(2 : ℝ)) := Real.rpow_nonneg hx.le _
    have hxb : 0 ≤ ‖freqPt D.L k‖ ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hx.le _
    have hR2 : 0 ≤ D.R N ^ (1 / 2 : ℝ) := Real.rpow_nonneg hRp.le _
    rw [abs_mul]
    have hA : |D.a k 1| ≤ |C1| * ‖freqPt D.L k‖ ^ (-(2 : ℝ)) :=
      ha.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hxa)
    have hB : |lam N k| ≤ |Cl| * (3 * (D.R N ^ (1 / 2 : ℝ) * ‖freqPt D.L k‖ ^ (-(1 / 2 : ℝ)))) := by
      refine hl.trans ?_
      have h0 : 0 ≤ 1 + |Real.log (‖freqPt D.L k‖ / D.R N)| := by positivity
      calc Cl * (1 + |Real.log (‖freqPt D.L k‖ / D.R N)|) ≤ |Cl| * (1 + |Real.log (‖freqPt D.L k‖ / D.R N)|) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) h0
        _ ≤ |Cl| * (3 * (D.R N ^ (1 / 2 : ℝ) * ‖freqPt D.L k‖ ^ (-(1 / 2 : ℝ)))) := by
            refine mul_le_mul_of_nonneg_left (hle.trans (le_of_eq ?_)) (abs_nonneg _); norm_num
    calc |D.a k 1| * |lam N k| ≤ (|C1| * ‖freqPt D.L k‖ ^ (-(2 : ℝ))) *
          (|Cl| * (3 * (D.R N ^ (1 / 2 : ℝ) * ‖freqPt D.L k‖ ^ (-(1 / 2 : ℝ))))) :=
          mul_le_mul hA hB (abs_nonneg _) (by positivity)
      _ = (|C1| * |Cl| * 3 * D.R N ^ (1 / 2 : ℝ)) * (‖freqPt D.L k‖ ^ (-(2 : ℝ)) *
          ‖freqPt D.L k‖ ^ (-(1 / 2 : ℝ))) := by ring
      _ = _ := by rw [← Real.rpow_add hx]; norm_num
  calc ∑ k ∈ D.K N, |D.a k 1 * lam N k| ≤ ∑ k ∈ D.K N,
        (|C1| * |Cl| * 3 * D.R N ^ (1 / 2 : ℝ)) * ‖freqPt D.L k‖ ^ (-(2 * (5 / 4 : ℝ))) :=
        Finset.sum_le_sum hpt
    _ = (|C1| * |Cl| * 3 * D.R N ^ (1 / 2 : ℝ)) * ∑ k ∈ D.K N, ‖freqPt D.L k‖ ^ (-(2 * (5 / 4 : ℝ))) := by
        rw [Finset.mul_sum]
    _ ≤ (|C1| * |Cl| * 3 * D.R N ^ (1 / 2 : ℝ)) * (C * D.R N ^ (((4 : ℕ) : ℝ) - 2 * (5 / 4))) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = |C1| * |Cl| * 3 * C * (D.R N ^ (1 / 2 : ℝ) * D.R N ^ (((4 : ℕ) : ℝ) - 2 * (5 / 4))) := by ring
    _ = |C1| * |Cl| * 3 * C * D.R N ^ 2 := by
        rw [← Real.rpow_add hRp, ← Real.rpow_natCast]; norm_num

/-- **`(G_e)_{1β} = 0`** ("`(G_e)_{Jβ} = 0` if `γ_J = d/2`"), `d = 4`, `J = 1`. -/
theorem Ge_one_last_eq_zero (S : ContSmoothingFacts D f μ e γ γR) (hγ1 : γ 1 = 2)
    {lam : ℕ → (Fin 4 → ℤ) → ℝ} {Ge : Matrix (Fin 3) (Fin 3) ℝ} (X : ExtRegressorFacts D lam Ge) :
    Ge 1 2 = 0 := by
  have G := M.gramSetup S
  obtain ⟨C, hC⟩ := M.sum_a1_lam_le S hγ1 X
  obtain ⟨cb, hcb, hDb⟩ := X.diag_lower
  obtain ⟨c1, hc1, hD1⟩ := G.diag_boundary (j := 1) (by rw [hγ1]; norm_num)
  have h1 : Tendsto (fun N => normGram (D.K N) (D.aE lam N) 1 2) atTop (𝓝 (Ge 1 2)) :=
    ((continuous_apply_apply 1 2).tendsto Ge).comp X.normGram_tendsto
  have hR := M.R_tendsto
  have hlog : Tendsto (fun N => Real.log (D.R N)) atTop atTop := Real.tendsto_log_atTop.comp hR
  have hbound : Tendsto (fun N => |C| / (√(c1 * cb) * √(Real.log (D.R N)))) atTop (𝓝 0) := by
    have : Tendsto (fun N => √(c1 * cb) * √(Real.log (D.R N))) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp hlog).const_mul_atTop (by positivity)
    exact this.inv_tendsto_atTop.const_mul |C| |>.congr (fun N => by simp [div_eq_mul_inv]) |>.trans
      (by simp)
  have h0 : Tendsto (fun N => normGram (D.K N) (D.aE lam N) 1 2) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [hC, hDb, hD1, hR.eventually_gt_atTop 0, hlog.eventually_gt_atTop 0] with N hN hb h1' hRp hl
    rw [normGram_apply, Real.norm_eq_abs]
    have e1 : (1 : Fin 3) = (1 : Fin 2).castSucc := rfl
    have e2 : (2 : Fin 3) = Fin.last 2 := rfl
    rw [e1, e2, gramDiag_aE_castSucc', Microergodic.gramDiag_aE_last, gramOn_apply']
    simp only [ContDesign.aE, Fin.snoc_castSucc, Fin.snoc_last]
    set D1 := gramDiag (D.K N) D.a 1
    set Db := ∑ k ∈ D.K N, lam N k ^ 2
    set g := ∑ k ∈ D.K N, D.a k 1 * lam N k
    have hR2 : 0 < D.R N ^ 2 := by positivity
    have hD1p : 0 < D1 := lt_of_lt_of_le (by positivity) h1'
    have hDbp : 0 < Db := lt_of_lt_of_le (by positivity) hb
    have hg : |g| ≤ C * D.R N ^ 2 := (Finset.abs_sum_le_sum_abs _ _).trans hN
    have hs1 : √(c1 * Real.log (D.R N)) ≤ √D1 := Real.sqrt_le_sqrt h1'
    have hsb : √(cb * D.R N ^ 4) ≤ √Db := Real.sqrt_le_sqrt hb
    have esb : √(cb * D.R N ^ 4) = √cb * D.R N ^ 2 := by
      rw [Real.sqrt_mul hcb.le, show D.R N ^ 4 = (D.R N ^ 2) ^ 2 by ring, Real.sqrt_sq hR2.le]
    have es1 : √(c1 * Real.log (D.R N)) = √c1 * √(Real.log (D.R N)) := Real.sqrt_mul hc1.le _
    rw [esb] at hsb; rw [es1] at hs1
    have hpos1 : 0 < √c1 * √(Real.log (D.R N)) := by positivity
    have hposb : 0 < √cb * D.R N ^ 2 := by positivity
    rw [abs_mul, abs_mul, abs_inv, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_mul hc1.le cb]
    have hgC : |g| ≤ |C| * D.R N ^ 2 := hg.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hR2.le)
    calc (√D1)⁻¹ * |g| * (√Db)⁻¹ ≤ (√c1 * √(Real.log (D.R N)))⁻¹ * (|C| * D.R N ^ 2) * (√cb * D.R N ^ 2)⁻¹ := by
          gcongr
      _ = |C| / (√c1 * √cb * √(Real.log (D.R N))) := by field_simp
  exact tendsto_nhds_unique h1 h0

end ContModelPaper

end Microergodic
