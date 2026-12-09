import Mathlib
import GaussianLean.Elementary.BinomialRemainder

/-!
# Generalized Cauchy expansion II: symbol-type derivative bounds

* `norm_iteratedFDeriv_comp_scaled`: a homogeneous form of Faà di Bruno's bound: if
  `|h^{(k)}(u(x))| u(x)^k ≤ A` and `‖D^j u(x)‖ ≤ u(x) B^j` (`1 ≤ j ≤ n`), then `‖D^n (h ∘ u)(x)‖ ≤ n! A B^n`.
* `norm_iteratedFDeriv_normSq_le`: derivatives of `‖x‖²`.
* `norm_iteratedFDeriv_rpow_norm`: `‖D^n ‖x‖^m‖ ≤ C ‖x‖^{m-n}` on `x ≠ 0`, uniformly in `n ≤ L`.
* `SymbBd g m L S`: `‖D^i g(x)‖ ≤ C ‖x‖^{m-i}` for `i ≤ L`, `x ∈ S`; closed under products (`SymbBd.mul`).
-/

open Real Set Finset Metric
open scoped Nat ContDiff

noncomputable section

set_option linter.unusedSectionVars false

namespace GaussianLean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Homogeneous Faà di Bruno bound.** -/
theorem norm_iteratedFDeriv_comp_scaled {n : ℕ} {h : ℝ → ℝ} {u : V → ℝ} {U : Set V} (hU : IsOpen U)
    (hh : ContDiffOn ℝ n h (Ioi 0)) (hu : ContDiffOn ℝ n u U) (hpos : ∀ x ∈ U, 0 < u x)
    {x : V} (hx : x ∈ U) {A B : ℝ}
    (hA : ∀ k ≤ n, |deriv^[k] h (u x)| * u x ^ k ≤ A)
    (hB : ∀ j, 1 ≤ j → j ≤ n → ‖iteratedFDeriv ℝ j u x‖ ≤ u x * B ^ j) :
    ‖iteratedFDeriv ℝ n (fun y => h (u y)) x‖ ≤ n ! * A * B ^ n := by
  set y0 := u x with hy0def
  have hy0 : 0 < y0 := hpos x hx
  set g : ℝ → ℝ := fun v => h (y0 * v) with hgdef
  set f : V → ℝ := fun y => y0⁻¹ * u y with hfdef
  have hgf : (fun y => h (u y)) = g ∘ f := by
    funext y; simp only [g, f, Function.comp]; rw [← mul_assoc, mul_inv_cancel₀ hy0.ne', one_mul]
  have hg : ContDiffOn ℝ n g (Ioi 0) :=
    hh.comp (contDiffOn_const.mul contDiffOn_id) (fun v hv => mul_pos hy0 hv)
  have hf : ContDiffOn ℝ n f U := contDiffOn_const.mul hu
  have hfx : f x = 1 := by simp only [f]; rw [← hy0def, inv_mul_cancel₀ hy0.ne']
  have key := norm_iteratedFDerivWithin_comp_le (n := n) (N := n) hg hf le_rfl
    isOpen_Ioi.uniqueDiffOn hU.uniqueDiffOn (fun y hy => mul_pos (inv_pos.2 hy0) (hpos y hy)) hx
    (C := A) (D := B) ?_ ?_
  · rwa [← hgf, iteratedFDerivWithin_of_isOpen _ hU hx] at key
  · intro i hi
    rw [iteratedFDerivWithin_of_isOpen _ isOpen_Ioi (show f x ∈ Ioi (0:ℝ) by rw [hfx]; norm_num),
      norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, hfx, hgdef,
      iterate_deriv_comp_mul]
    simp only [mul_one, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hy0]
    linarith [hA i hi]
  · intro i _ hin
    rw [iteratedFDerivWithin_of_isOpen _ hU hx]
    have hfe : f = y0⁻¹ • u := rfl
    rw [hfe, iteratedFDeriv_const_smul_apply ((hu.contDiffAt (hU.mem_nhds hx)).of_le
      (by exact_mod_cast hin)), norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hy0)]
    calc y0⁻¹ * ‖iteratedFDeriv ℝ i u x‖ ≤ y0⁻¹ * (y0 * B ^ i) :=
          mul_le_mul_of_nonneg_left (hB i (by omega) hin) (inv_pos.2 hy0).le
      _ = B ^ i := by field_simp

/-- Derivatives of `‖x‖²`: `‖D^j ‖x‖²‖ ≤ ‖x‖² (2/‖x‖)^j` for `j ≥ 1`, `x ≠ 0`. -/
lemma norm_iteratedFDeriv_normSq_le {x : V} (hx : x ≠ 0) {j : ℕ} (hj : 1 ≤ j) :
    ‖iteratedFDeriv ℝ j (fun y : V => ‖y‖ ^ 2) x‖ ≤ ‖x‖ ^ 2 * (2 / ‖x‖) ^ j := by
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  obtain ⟨L, hfd, hL⟩ : ∃ L : V →L[ℝ] V →L[ℝ] ℝ, fderiv ℝ (fun y : V => ‖y‖ ^ 2) = ⇑L ∧ ‖L‖ ≤ 2 :=
    ⟨2 • innerSL ℝ, fderiv_norm_sq, ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => by
      show ‖(2 : ℕ) • (innerSL ℝ v)‖ ≤ 2 * ‖v‖
      rw [two_smul]
      exact (norm_add_le _ _).trans (by rw [innerSL_apply_norm]; linarith)⟩
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  rw [← norm_iteratedFDeriv_fderiv, hfd]
  have hb : ∀ k : ℕ, 0 ≤ ‖x‖ ^ 2 * (2 / ‖x‖) ^ k := fun k => by positivity
  rcases m with _ | _ | m
  · rw [norm_iteratedFDeriv_zero]
    calc ‖L x‖ ≤ ‖L‖ * ‖x‖ := L.le_opNorm x
      _ ≤ 2 * ‖x‖ := mul_le_mul_of_nonneg_right hL hxn.le
      _ = _ := by rw [zero_add, pow_one]; field_simp
  · rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero, L.fderiv]
    calc ‖L‖ ≤ 2 := hL
      _ ≤ _ := by
        have e : ‖x‖ ^ 2 * (2 / ‖x‖) ^ (0 + 1 + 1) = 4 := by
          have := hxn.ne'; rw [div_pow]; field_simp; norm_num
        rw [e]; norm_num
  · rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ (⇑L) = fun _ => L from funext fun _ => L.fderiv,
      iteratedFDeriv_const_of_ne (by omega)]
    simpa using hb _

/-- **Power symbols**: for every `m` and `L` there is `C` with `‖D^n ‖x‖^m‖ ≤ C ‖x‖^{m-n}` for `n ≤ L`, `x ≠ 0`. -/
theorem norm_iteratedFDeriv_rpow_norm (m : ℝ) (L : ℕ) : ∃ C, 0 ≤ C ∧ ∀ n ≤ L, ∀ x : V, x ≠ 0 →
    ‖iteratedFDeriv ℝ n (fun y : V => ‖y‖ ^ m) x‖ ≤ C * ‖x‖ ^ (m - n) := by
  set P := ∑ k ∈ range (L + 1), |(descPochhammer ℝ k).eval (m / 2)|
  have hP : 0 ≤ P := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨L ! * P * 2 ^ L, by positivity, fun n hn x hx => ?_⟩
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have he : (fun y : V => ‖y‖ ^ m) = fun y => (fun v : ℝ => v ^ (m / 2)) (‖y‖ ^ 2) := by
    funext y
    show ‖y‖ ^ m = (‖y‖ ^ 2) ^ (m / 2)
    rw [show (‖y‖ ^ 2 : ℝ) = ‖y‖ ^ (2:ℝ) by norm_cast, ← rpow_mul (norm_nonneg y)]; congr 1; ring
  rw [he]
  have hU : IsOpen {y : V | y ≠ 0} := isOpen_ne
  have key := norm_iteratedFDeriv_comp_scaled (n := n) (h := fun v : ℝ => v ^ (m / 2)) hU
    (fun v hv => (contDiffAt_rpow_const_of_ne (p := m / 2) (ne_of_gt hv)).contDiffWithinAt)
    ((contDiff_norm_sq ℝ).contDiffOn) (fun y hy => by have : y ≠ 0 := hy; positivity) hx
    (A := P * ‖x‖ ^ m) (B := 2 / ‖x‖) ?_ ?_
  · refine key.trans ?_
    have h1 : (n ! : ℝ) ≤ L ! := by exact_mod_cast Nat.factorial_le hn
    have h2 : (2 : ℝ) ^ n ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) hn
    have hxe : ‖x‖ ^ (m - n) = ‖x‖ ^ m * (‖x‖ ^ n)⁻¹ := by
      rw [rpow_sub hxn, rpow_natCast, div_eq_mul_inv]
    rw [hxe, div_pow]
    have : (n ! : ℝ) * (P * ‖x‖ ^ m) * (2 ^ n / ‖x‖ ^ n) =
        (n ! * P * 2 ^ n) * (‖x‖ ^ m * (‖x‖ ^ n)⁻¹) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right h1 hP) h2 (by positivity)
      (by positivity)) (by positivity)
  · intro k hk
    have e : ((‖x‖ ^ 2 : ℝ)) ^ (m / 2 - k) * (‖x‖ ^ 2) ^ k = ‖x‖ ^ m := by
      rw [← rpow_natCast (‖x‖ ^ 2) k, ← rpow_add (by positivity), sub_add_cancel,
        show (‖x‖ ^ 2 : ℝ) = ‖x‖ ^ (2 : ℝ) by norm_cast, ← rpow_mul (norm_nonneg _)]
      congr 1; ring
    rw [iter_deriv_rpow_const, abs_mul, abs_of_nonneg (rpow_nonneg (by positivity) _), mul_assoc, e]
    exact mul_le_mul_of_nonneg_right (single_le_sum (f := fun k => |(descPochhammer ℝ k).eval (m / 2)|)
      (fun _ _ => abs_nonneg _) (mem_range.2 (by omega))) (by positivity)
  · intro j hj _
    exact norm_iteratedFDeriv_normSq_le hx hj

/-- Symbol-type bounds of order `m` on `S`, for derivatives of order `≤ L`. -/
def SymbBd (g : V → ℝ) (m : ℝ) (L : ℕ) (S : Set V) : Prop :=
  ∃ C, 0 ≤ C ∧ ∀ i ≤ L, ∀ x ∈ S, ‖iteratedFDeriv ℝ i g x‖ ≤ C * ‖x‖ ^ (m - i)

lemma symbBd_rpow_norm (m : ℝ) (L : ℕ) : SymbBd (fun y : V => ‖y‖ ^ m) m L {x | x ≠ 0} :=
  norm_iteratedFDeriv_rpow_norm m L |>.imp fun _ h => ⟨h.1, fun n hn x hx => h.2 n hn x hx⟩

lemma SymbBd.mono {g : V → ℝ} {m : ℝ} {L : ℕ} {S T : Set V} (h : SymbBd g m L S) (hT : T ⊆ S) :
    SymbBd g m L T := h.imp fun _ h => ⟨h.1, fun i hi x hx => h.2 i hi x (hT hx)⟩

/-- **Leibniz**: products of symbols. -/
theorem SymbBd.mul {f g : V → ℝ} {m₁ m₂ : ℝ} {L : ℕ} {S U : Set V} (hU : IsOpen U) (hSU : S ⊆ U)
    (h0 : ∀ x ∈ S, x ≠ 0) (hf : ContDiffOn ℝ L f U) (hg : ContDiffOn ℝ L g U)
    (h₁ : SymbBd f m₁ L S) (h₂ : SymbBd g m₂ L S) : SymbBd (fun x => f x * g x) (m₁ + m₂) L S := by
  obtain ⟨C₁, hC₁, h₁⟩ := h₁
  obtain ⟨C₂, hC₂, h₂⟩ := h₂
  refine ⟨2 ^ L * C₁ * C₂, by positivity, fun n hn x hx => ?_⟩
  have hxU := hSU hx
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 (h0 x hx)
  have key := norm_iteratedFDerivWithin_mul_le hf hg hU.uniqueDiffOn hxU (n := n) (by exact_mod_cast hn)
  rw [iteratedFDerivWithin_of_isOpen _ hU hxU] at key
  refine key.trans ?_
  have hterm : ∀ i ∈ range (n + 1), (n.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i f U x‖ *
      ‖iteratedFDerivWithin ℝ (n - i) g U x‖ ≤ (n.choose i : ℝ) * (C₁ * C₂ * ‖x‖ ^ (m₁ + m₂ - n)) := by
    intro i hi
    have hi' : i ≤ n := by simp at hi; omega
    rw [iteratedFDerivWithin_of_isOpen _ hU hxU, iteratedFDerivWithin_of_isOpen _ hU hxU, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (n - i) g x‖
        ≤ (C₁ * ‖x‖ ^ (m₁ - i)) * (C₂ * ‖x‖ ^ (m₂ - (n - i : ℕ))) :=
          mul_le_mul (h₁ i (by omega) x hx) (h₂ (n - i) (by omega) x hx) (norm_nonneg _) (by positivity)
      _ = C₁ * C₂ * ‖x‖ ^ (m₁ + m₂ - n) := by
          rw [mul_mul_mul_comm, ← rpow_add hxn]; congr 2; push_cast [hi']; ring
  refine (sum_le_sum hterm).trans ?_
  have hs : (∑ i ∈ range (n + 1), (n.choose i : ℝ)) = 2 ^ n := by exact_mod_cast Nat.sum_range_choose n
  rw [← sum_mul, hs]
  rw [← mul_assoc, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) (by positivity)

/-- Constant multiples. -/
theorem SymbBd.const_mul {f : V → ℝ} {m : ℝ} {L : ℕ} {S U : Set V} (hU : IsOpen U) (hSU : S ⊆ U)
    (hf : ContDiffOn ℝ L f U) (h : SymbBd f m L S) (c : ℝ) : SymbBd (fun x => c * f x) m L S := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨|c| * C, by positivity, fun n hn x hx => ?_⟩
  have : (fun x => c * f x) = c • f := rfl
  rw [this, iteratedFDeriv_const_smul_apply ((hf.contDiffAt (hU.mem_nhds (hSU hx))).of_le
    (by exact_mod_cast hn)), norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h n hn x hx) (abs_nonneg _)

/-- A smooth function with compact support is a symbol of order `0` on `{0 < ‖x‖ ≤ 1}`. -/
theorem symbBd_of_compact {g : V → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (L : ℕ) :
    SymbBd g 0 L {x | x ≠ 0 ∧ ‖x‖ ≤ 1} := by
  have hb : ∀ i : ℕ, ∃ M, ∀ x, ‖iteratedFDeriv ℝ i g x‖ ≤ M := fun i =>
    (hg.continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (hc.iteratedFDeriv i)
  choose M hM using hb
  set C := ∑ i ∈ range (L + 1), max (M i) 0
  refine ⟨C, sum_nonneg fun _ _ => le_max_right _ _, fun i hi x hx => ?_⟩
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx.1
  have h1 : 1 ≤ ‖x‖ ^ ((0 : ℝ) - i) := one_le_rpow_of_pos_of_le_one_of_nonpos hxn hx.2 (by simp)
  calc ‖iteratedFDeriv ℝ i g x‖ ≤ max (M i) 0 := (hM i x).trans (le_max_left _ _)
    _ ≤ C := single_le_sum (f := fun i => max (M i) 0) (fun _ _ => le_max_right _ _)
        (mem_range.2 (by omega))
    _ ≤ C * ‖x‖ ^ ((0 : ℝ) - i) := le_mul_of_one_le_right
        (sum_nonneg fun _ _ => le_max_right _ _) h1

end GaussianLean
