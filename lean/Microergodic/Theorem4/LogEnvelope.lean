import Mathlib
import Microergodic.Theorem4.ExtendedCLT

/-!
# Unknown smoothness: the logarithmic envelope `ℓ_N(k) = 1 + |log(|k|/R_N)|`
(paper: proof of Proposition `prop:onestep`, step (e), item "No concentration":
"We have `∑_k λ̄_N²/D^e_{N,ββ} = O(1)`. The mass of `{|k| ≤ R}` is `O(R^d log²N/N^d) → 0`. The boundary layers have
mass `O(r log²N/N) → 0`.")

The three design facts `mass`, `finite`, `layer` of `ExtRegressorFacts` concern only the envelope `ℓ_N` and the
frequency sets; they are proved here (`logEnv_mass`, `logEnv_finite`, `logEnv_layer`) from the pointwise bound
`ℓ_N(k)² ≤ (1 + 1/t)²(R_N/|k|)^{2t}` (`|k| ≤ R_N`, any `t > 0`) and the power-envelope lattice sums of `GaussianLean/Lattice/Counting`.

`ExtRegressorCore` collects the remaining facts of step (e) on `λ_N` (`env`, `grad`, `diag_lower`,
`normGram_tendsto`, `posDef`), and `ExtRegressorCore.toFacts` gives `ExtRegressorFacts`.
-/

open MeasureTheory Filter Matrix GaussianLean Finset
open scoped Real Topology

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d J : ℕ}

/-- `1 + log y ≤ (1 + 1/t) y^t` for `y ≥ 1`, `t > 0`. -/
lemma one_add_log_le_rpow {y t : ℝ} (hy : 1 ≤ y) (ht : 0 < t) :
    1 + Real.log y ≤ (1 + 1 / t) * y ^ t := by
  have h1 : 1 ≤ y ^ t := Real.one_le_rpow hy ht.le
  have h2 : Real.log y ≤ y ^ t / t := Real.log_le_rpow_div (by linarith) ht
  have : y ^ t / t = (1 / t) * y ^ t := by ring
  nlinarith

/-- **Pointwise envelope bound**: for `0 < x ≤ R`, `(1 + |log(x/R)|)² ≤ (1 + 1/t)² R^{2t} x^{-2t}`. -/
lemma logEnv_sq_le_rpow {x R t : ℝ} (hx : 0 < x) (hxR : x ≤ R) (ht : 0 < t) :
    (1 + |Real.log (x / R)|) ^ 2 ≤ (1 + 1 / t) ^ 2 * (R ^ (2 * t) * x ^ (-(2 * t))) := by
  have hR : 0 < R := lt_of_lt_of_le hx hxR
  have hy : 1 ≤ R / x := (one_le_div hx).2 hxR
  have habs : |Real.log (x / R)| = Real.log (R / x) := by
    rw [abs_of_nonpos (Real.log_nonpos (by positivity) ((div_le_one hR).2 hxR)),
      Real.log_div hR.ne' hx.ne', Real.log_div hx.ne' hR.ne']; ring
  rw [habs]
  have h0 : 0 ≤ 1 + Real.log (R / x) := by linarith [Real.log_nonneg hy]
  have hb := one_add_log_le_rpow hy ht
  have hsq : (1 + Real.log (R / x)) ^ 2 ≤ ((1 + 1 / t) * (R / x) ^ t) ^ 2 := pow_le_pow_left₀ h0 hb 2
  refine hsq.trans (le_of_eq ?_)
  rw [mul_pow, ← Real.rpow_natCast ((R / x) ^ t), ← Real.rpow_mul (by positivity), Real.div_rpow hR.le hx.le,
    Real.rpow_neg hx.le]
  push_cast
  rw [mul_comm t 2]; ring

/-- `(c + log x)²/x^d → 0`, `d > 0`. -/
lemma tendsto_log_sq_div_pow {c : ℝ} (hd : 0 < d) :
    Tendsto (fun x : ℝ => (c + Real.log x) ^ 2 / x ^ d) atTop (𝓝 0) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set t : ℝ := (d : ℝ) / 4
  have ht : 0 < t := by positivity
  have h1 : Tendsto (fun x : ℝ => 2 * c ^ 2 * x ^ (-(d : ℝ)) + 2 * (1 / t) ^ 2 * x ^ (-((d : ℝ) / 2))) atTop
      (𝓝 0) := by
    have a := (tendsto_rpow_neg_atTop (y := (d : ℝ)) hd').const_mul (2 * c ^ 2)
    have b := (tendsto_rpow_neg_atTop (y := (d : ℝ) / 2) (by positivity)).const_mul (2 * (1 / t) ^ 2)
    simpa using a.add b
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [eventually_gt_atTop 0] with x hx; positivity
  · filter_upwards [eventually_ge_atTop 1] with x hx
    have hx0 : 0 < x := by linarith
    have hl0 : 0 ≤ Real.log x := Real.log_nonneg hx
    have hl : Real.log x ≤ x ^ t / t := Real.log_le_rpow_div hx0.le ht
    have hxd : (0 : ℝ) < x ^ d := by positivity
    have hsq : (c + Real.log x) ^ 2 ≤ 2 * c ^ 2 + 2 * ((1 / t) * x ^ t) ^ 2 := by
      have : Real.log x ≤ (1 / t) * x ^ t := by rw [one_div_mul_eq_div]; exact hl
      nlinarith [sq_nonneg (c - Real.log x)]
    rw [div_le_iff₀ hxd]
    refine hsq.trans (le_of_eq ?_)
    have e1 : x ^ (-(d : ℝ)) * x ^ d = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hx0]; simp
    have e2 : ((1 / t) * x ^ t) ^ 2 = (1 / t) ^ 2 * x ^ (-((d : ℝ) / 2)) * x ^ d := by
      rw [mul_pow, ← Real.rpow_natCast (x ^ t), ← Real.rpow_mul hx0.le, ← Real.rpow_natCast x d, mul_assoc,
        ← Real.rpow_add hx0]
      congr 2; simp only [t]; push_cast; ring
    rw [e2, add_mul, mul_assoc (2 * c ^ 2), e1]; ring

section Generic

variable {L K₀ : ℝ} {R : ℕ → ℝ}

/-- `ℓ_R(k)² ≤ C_t R^{2t}|k|^{-2t}` on `𝒦_R`. -/
lemma logEnv_sq_le_of_mem (hL : 0 < L) (hK : 0 < K₀) {t : ℝ} (ht : 0 < t) {R' : ℝ} {k : Fin d → ℤ}
    (hk : k ∈ freqSet d L K₀ R') :
    (1 + |Real.log (‖freqPt L k‖ / R')|) ^ 2 ≤
      (1 + 1 / t) ^ 2 * (R' ^ (2 * t) * ‖freqPt L k‖ ^ (-(2 * t))) := by
  obtain ⟨-, h1, h2⟩ := (mem_freqSet hL).1 hk
  exact logEnv_sq_le_rpow (lt_of_lt_of_le hK h1) h2 ht

/-- **Mass**: `∑_{𝒦_{R_N}} ℓ_N² = O(R_N^d)`. -/
theorem logEnv_mass (hd : 0 < d) (hL : 0 < L) (hK : 0 < K₀) (hR : Tendsto R atTop atTop) :
    ∃ B, ∀ᶠ N in atTop, ∑ k ∈ freqSet d L K₀ (R N), (1 + |Real.log (‖freqPt L k‖ / R N)|) ^ 2 ≤
      B * R N ^ d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set t : ℝ := (d : ℝ) / 8
  have ht : 0 < t := by positivity
  have h2t : 2 * t < d := by simp only [t]; linarith
  obtain ⟨C, hC0, hC⟩ := sum_rpow_freqSet_le hd hL hK ht.le h2t.le (L := L)
  refine ⟨(1 + 1 / t) ^ 2 * C, ?_⟩
  filter_upwards [hR.eventually_ge_atTop K₀, hR.eventually_ge_atTop (Real.exp 1)] with N h1 h2
  have hRp : 0 < R N := lt_of_lt_of_le hK h1
  calc ∑ k ∈ freqSet d L K₀ (R N), (1 + |Real.log (‖freqPt L k‖ / R N)|) ^ 2
      ≤ ∑ k ∈ freqSet d L K₀ (R N), (1 + 1 / t) ^ 2 * (R N ^ (2 * t) * ‖freqPt L k‖ ^ (-(2 * t))) :=
        Finset.sum_le_sum fun k hk => logEnv_sq_le_of_mem hL hK ht hk
    _ = (1 + 1 / t) ^ 2 * R N ^ (2 * t) * ∑ k ∈ freqSet d L K₀ (R N), ‖freqPt L k‖ ^ (-(2 * t)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ (1 + 1 / t) ^ 2 * R N ^ (2 * t) * (C * envRate d t (R N)) :=
        mul_le_mul_of_nonneg_left (hC _ h1 h2) (by positivity)
    _ = (1 + 1 / t) ^ 2 * C * R N ^ d := by
        simp only [envRate, h2t, ite_true]
        rw [← Real.rpow_natCast (R N) d]
        have : R N ^ (2 * t) * R N ^ ((d : ℝ) - 2 * t) = R N ^ (d : ℝ) := by
          rw [← Real.rpow_add hRp]; congr 1; ring
        rw [← this]; ring

/-- **Fixed finite sets** carry vanishing envelope mass. -/
theorem logEnv_finite (hd : 0 < d) (hR : Tendsto R atTop atTop) (F : Finset (Fin d → ℤ)) :
    Tendsto (fun N => (∑ k ∈ F, (1 + |Real.log (‖freqPt L k‖ / R N)|) ^ 2) / R N ^ d) atTop (𝓝 0) := by
  simp_rw [Finset.sum_div]
  rw [show (0 : ℝ) = ∑ k ∈ F, (0 : ℝ) by simp]
  refine tendsto_finsetSum _ fun k _ => ?_
  set c := 1 + |Real.log ‖freqPt L k‖|
  have h := (tendsto_log_sq_div_pow (c := c) hd).comp hR
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [hR.eventually_gt_atTop 0] with N hN; positivity
  · filter_upwards [hR.eventually_ge_atTop 1] with N hN
    have hN0 : 0 < R N := by linarith
    simp only [Function.comp_apply]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hl : |Real.log (‖freqPt L k‖ / R N)| ≤ |Real.log ‖freqPt L k‖| + Real.log (R N) := by
      by_cases hx : ‖freqPt L k‖ = 0
      · rw [hx, zero_div, Real.log_zero, abs_zero]; linarith [Real.log_nonneg hN]
      · rw [Real.log_div hx hN0.ne']
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (Real.log_nonneg hN)]
    have h0 : 0 ≤ 1 + |Real.log (‖freqPt L k‖ / R N)| := by positivity
    exact pow_le_pow_left₀ h0 (by simp only [c]; linarith) 2

/-- **Boundary layers** carry vanishing envelope mass. -/
theorem logEnv_layer (hd : 0 < d) (hL : 0 < L) (hK : 0 < K₀) (hR : Tendsto R atTop atTop)
    (hRp : ∀ N, 0 < R N) (r : ℝ) :
    Tendsto (fun N => (∑ k ∈ bdryLayer (2 * π / L) (freqSet d L K₀ (R N)) r,
      (1 + |Real.log (‖freqPt L k‖ / R N)|) ^ 2) / R N ^ d) atTop (𝓝 0) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set t : ℝ := (d : ℝ) / 8
  have ht : 0 < t := by positivity
  have h2t : 2 * t < d := by simp only [t]; linarith
  have hD : ∃ c > 0, ∀ᶠ N in atTop, c * envRate d t (R N) ≤ R N ^ ((d : ℝ) - 2 * t) :=
    ⟨1, one_pos, Eventually.of_forall fun N => by simp [envRate, h2t]⟩
  have h := (layer_ratio_tendsto hd hL hK ht.le h2t.le hR hD r).const_mul ((1 + 1 / t) ^ 2)
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun N => ?_) (Eventually.of_forall fun N => ?_) h
  · have := hRp N; positivity
  · have hRN := hRp N
    have hRd : 0 < R N ^ d := by positivity
    have hsum : ∑ k ∈ bdryLayer (2 * π / L) (freqSet d L K₀ (R N)) r,
        (1 + |Real.log (‖freqPt L k‖ / R N)|) ^ 2 ≤ (1 + 1 / t) ^ 2 * R N ^ (2 * t) *
          ∑ k ∈ bdryLayer (2 * π / L) (freqSet d L K₀ (R N)) r, ‖freqPt L k‖ ^ (-(2 * t)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      have := logEnv_sq_le_of_mem hL hK ht (bdryLayer_subset _ _ _ hk)
      linarith
    have e : R N ^ d = R N ^ (2 * t) * R N ^ ((d : ℝ) - 2 * t) := by
      rw [← Real.rpow_add hRN, ← Real.rpow_natCast]; congr 1; ring
    calc (∑ k ∈ bdryLayer (2 * π / L) (freqSet d L K₀ (R N)) r, (1 + |Real.log (‖freqPt L k‖ / R N)|) ^ 2) /
          R N ^ d ≤ (1 + 1 / t) ^ 2 * R N ^ (2 * t) *
          (∑ k ∈ bdryLayer (2 * π / L) (freqSet d L K₀ (R N)) r, ‖freqPt L k‖ ^ (-(2 * t))) / R N ^ d :=
          div_le_div_of_nonneg_right hsum hRd.le
      _ = _ := by
          rw [e]
          have : 0 < R N ^ (2 * t) := Real.rpow_pos_of_pos hRN _
          field_simp

end Generic

/-- **The facts of step (e) on `λ_N` that are not design facts** (see the module docstring). -/
structure ExtRegressorCore (D : ContDesign d J) (lam : ℕ → (Fin d → ℤ) → ℝ)
    (Ge : Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ) : Prop where
  /-- "Weights": `|λ_N| ≤ λ̄_N` -/
  env : ∃ C, ∀ N, ∀ k ∈ D.K N, |lam N k| ≤ C * D.logEnv N k
  /-- "Weights": `|∇λ_N(k)| ≤ C|k|^{-1}`, integrated along `[k, ℓ]` -/
  grad : ∃ C, ∀ N, ∀ k ∈ D.K N, ∀ l ∈ D.K N,
    ‖latticePt d (2 * π / D.L) (k - l)‖ ≤ ‖latticePt d (2 * π / D.L) k‖ / 2 →
    |lam N k - lam N l| ≤ C * ‖latticePt d (2 * π / D.L) (k - l)‖ * (1 + ‖latticePt d (2 * π / D.L) k‖)⁻¹
  /-- "Gram matrix": `D^e_{N,ββ} ≥ c R_N^d` -/
  diag_lower : ∃ c > 0, ∀ᶠ N in atTop, c * D.R N ^ d ≤ ∑ k ∈ D.K N, lam N k ^ 2
  /-- "Gram matrix": `H̃^e_N → G_e` -/
  normGram_tendsto : Tendsto (fun N => normGram (D.K N) (D.aE lam N)) atTop (𝓝 Ge)
  /-- "`G_e` is positive definite" -/
  posDef : Ge.PosDef

/-- **`ExtRegressorFacts` from the core facts**: the "No concentration" items are proved. -/
theorem ExtRegressorCore.toFacts {D : ContDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ}
    {e : Fin (J + 1) → Freq d → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : ContModelPaper D f μ e β γ γR)
    {lam : ℕ → (Fin d → ℤ) → ℝ} {Ge : Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ} (X : ExtRegressorCore D lam Ge) :
    ExtRegressorFacts D lam Ge where
  env := X.env
  grad := X.grad
  diag_lower := X.diag_lower
  mass := logEnv_mass M.d_pos M.L_pos M.K0_pos M.R_tendsto
  finite := fun F => logEnv_finite M.d_pos M.R_tendsto F
  layer := fun r => logEnv_layer M.d_pos M.L_pos M.K0_pos M.R_tendsto M.R_pos r
  normGram_tendsto := X.normGram_tendsto
  posDef := X.posDef
end Microergodic
