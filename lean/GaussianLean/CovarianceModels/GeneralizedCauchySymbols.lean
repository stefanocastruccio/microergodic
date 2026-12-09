import Mathlib
import GaussianLean.Elementary.FaaDiBrunoSymbols
import GaussianLean.PowerTerms.CutoffPower

/-!
# Generalized Cauchy expansion III: the cutoff and the symbol bounds of the pieces

* `gceCut r`: a smooth radial cutoff, `= 1` on `‖x‖ ≤ r/2`, `= 0` on `‖x‖ ≥ r` (`gceCut_isCutoff`).
* `symbBd_comp_pow`: `x ↦ h(c‖x‖^m)` is a symbol of order `e` given `|h^{(k)}(y)| y^k ≤ A ‖x‖^e`.
* `symbBd_gceR`: the binomial remainder `R_N((‖x‖/a)^δ)` is a symbol of order `(N+1)δ` on `0 < ‖x‖ ≤ a`.
* `gce_far_bound`: `‖D^n (1+(‖x‖/a)^δ)^{-β_c/δ}‖ ≤ C ‖x‖^{-β_c}` on `‖x‖ ≥ 1`.
-/

open Real Set Finset Metric
open scoped Nat ContDiff

noncomputable section

set_option linter.unusedSectionVars false

namespace GaussianLean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Smooth radial cutoff: `1` on `‖x‖ ≤ r/2`, `0` on `‖x‖ ≥ r`. -/
def gceCut (r : ℝ) (x : V) : ℝ := Real.smoothTransition ((r ^ 2 - ‖x‖ ^ 2) / (3 * r ^ 2 / 4))

lemma gceCut_contDiff (r : ℝ) : ContDiff ℝ ∞ (gceCut (V := V) r) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)

lemma gceCut_zero {r : ℝ} (hr : 0 < r) {x : V} (hx : r ≤ ‖x‖) : gceCut r x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (by nlinarith [norm_nonneg x]) (by positivity))

lemma gceCut_one {r : ℝ} (hr : 0 < r) {x : V} (hx : ‖x‖ ≤ r / 2) : gceCut r x = 1 :=
  Real.smoothTransition.one_of_one_le (by
    rw [le_div_iff₀ (by positivity)]; nlinarith [norm_nonneg x])

lemma gceCut_isCutoff {r : ℝ} (hr : 0 < r) : IsCutoff (gceCut (V := V) r) where
  smooth := gceCut_contDiff r
  compact := HasCompactSupport.intro (isCompact_closedBall 0 r) fun x hx =>
    gceCut_zero hr (by simp only [mem_closedBall, dist_zero_right, not_le] at hx; exact hx.le)
  one_near := ⟨r / 2, by positivity, fun x hx => gceCut_one hr hx.le⟩
  radial := fun x y h => by simp only [gceCut, h]

lemma tsupport_gceCut {r : ℝ} (hr : 0 < r) : tsupport (gceCut (V := V) r) ⊆ closedBall 0 r := by
  refine closure_minimal (fun x hx => ?_) isClosed_closedBall
  by_contra h
  simp only [mem_closedBall, dist_zero_right, not_le] at h
  exact hx (gceCut_zero hr h.le)

lemma contDiffAt_const_mul_rpow_norm (c m : ℝ) {n : WithTop ℕ∞} {x : V} (hx : x ≠ 0) :
    ContDiffAt ℝ n (fun y : V => c * ‖y‖ ^ m) x :=
  contDiffAt_const.mul ((contDiffAt_norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.2 hx))

/-- Derivatives of `c ‖x‖^m` in the form required by `norm_iteratedFDeriv_comp_scaled`. -/
lemma pow_deriv_scaled {c : ℝ} (hc : 0 < c) (m : ℝ) (L : ℕ) : ∃ B, 1 ≤ B ∧ ∀ x : V, x ≠ 0 →
    ∀ j, 1 ≤ j → j ≤ L → ‖iteratedFDeriv ℝ j (fun y : V => c * ‖y‖ ^ m) x‖ ≤
      (c * ‖x‖ ^ m) * (B / ‖x‖) ^ j := by
  obtain ⟨C, hC0, hC⟩ := norm_iteratedFDeriv_rpow_norm (V := V) m L
  refine ⟨max C 1, le_max_right _ _, fun x hx j hj hjL => ?_⟩
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have e : (fun y : V => c * ‖y‖ ^ m) = c • fun y : V => ‖y‖ ^ m := rfl
  rw [e, iteratedFDeriv_const_smul_apply ((contDiffAt_norm ℝ hx).rpow_const_of_ne
    (norm_ne_zero_iff.2 hx)), norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  have hCB : C ≤ max C 1 ^ j := (le_max_left C 1).trans (le_self_pow₀ (le_max_right _ _) (by omega))
  calc c * ‖iteratedFDeriv ℝ j (fun y : V => ‖y‖ ^ m) x‖ ≤ c * (C * ‖x‖ ^ (m - j)) :=
        mul_le_mul_of_nonneg_left (hC j hjL x hx) hc.le
    _ ≤ c * (max C 1 ^ j * ‖x‖ ^ (m - j)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCB (by positivity)) hc.le
    _ = (c * ‖x‖ ^ m) * (max C 1 / ‖x‖) ^ j := by
        rw [rpow_sub hxn, rpow_natCast, div_pow]; ring

/-- **Composition with a power**: `x ↦ h(c‖x‖^m)` is a symbol of order `e`. -/
theorem symbBd_comp_pow {L : ℕ} {h : ℝ → ℝ} (hh : ContDiffOn ℝ L h (Ioi 0)) {c : ℝ} (hc : 0 < c)
    (m e : ℝ) {S : Set V} (hS : ∀ x ∈ S, x ≠ 0) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ x ∈ S, ∀ k ≤ L, |deriv^[k] h (c * ‖x‖ ^ m)| * (c * ‖x‖ ^ m) ^ k ≤ A * ‖x‖ ^ e) :
    SymbBd (fun x => h (c * ‖x‖ ^ m)) e L S := by
  obtain ⟨B, hB1, hB⟩ := pow_deriv_scaled (V := V) hc m L
  refine ⟨L ! * A * B ^ L, by positivity, fun n hn x hx => ?_⟩
  have hx0 := hS x hx
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have key := norm_iteratedFDeriv_comp_scaled (n := n) (h := h) (u := fun y : V => c * ‖y‖ ^ m)
    (isOpen_ne : IsOpen {y : V | y ≠ 0}) (hh.of_le (by exact_mod_cast hn))
    (fun y hy => (contDiffAt_const_mul_rpow_norm c m hy).contDiffWithinAt)
    (fun y hy => by have : y ≠ 0 := hy; positivity) hx0 (A := A * ‖x‖ ^ e) (B := B / ‖x‖)
    (fun k hk => hA x hx k (hk.trans hn)) (fun j hj hjn => hB x hx0 j hj (hjn.trans hn))
  refine key.trans ?_
  have h1 : (n ! : ℝ) ≤ L ! := by exact_mod_cast Nat.factorial_le hn
  have h2 : B ^ n ≤ B ^ L := pow_le_pow_right₀ hB1 hn
  rw [div_pow, rpow_sub hxn, rpow_natCast]
  calc (n ! : ℝ) * (A * ‖x‖ ^ e) * (B ^ n / ‖x‖ ^ n) = (n ! * A * B ^ n) * (‖x‖ ^ e / ‖x‖ ^ n) := by ring
    _ ≤ (L ! * A * B ^ L) * (‖x‖ ^ e / ‖x‖ ^ n) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_right h1 hA0) h2 (by positivity) (by positivity)

lemma contDiffOn_gceR (p : ℝ) (N : ℕ) {n : WithTop ℕ∞} : ContDiffOn ℝ n (gceR p N) (Ioi 0) := by
  intro y hy
  have hy' : (0 : ℝ) < 1 + y := by simp only [Set.mem_Ioi] at hy; linarith
  refine ContDiffAt.contDiffWithinAt ?_
  have hP : ContDiffAt ℝ n (fun y : ℝ => (gceP p N).eval y) y := by
    simpa [Polynomial.coe_aeval_eq_eval] using (Polynomial.contDiff_aeval (𝕜 := ℝ) (gceP p N) n).contDiffAt (x := y)
  exact (((contDiffAt_const.add contDiffAt_id).rpow_const_of_ne hy'.ne').sub hP)

lemma contDiffOn_one_add_rpow (p : ℝ) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (fun y : ℝ => (1 + y) ^ p) (Ioi 0) := by
  intro y hy
  have hy' : (0 : ℝ) < 1 + y := by simp only [Set.mem_Ioi] at hy; linarith
  exact ((contDiffAt_const.add contDiffAt_id).rpow_const_of_ne hy'.ne').contDiffWithinAt

lemma div_rpow_eq {a δ : ℝ} (ha : 0 < a) (t : ℝ) (ht : 0 ≤ t) : (t / a) ^ δ = a ^ (-δ) * t ^ δ := by
  rw [div_rpow ht ha.le, rpow_neg ha.le]; ring

/-- **Near field**: `R_N((‖x‖/a)^δ)` is a symbol of order `(N+1)δ` on `0 < ‖x‖ ≤ a`. -/
theorem symbBd_gceR (p : ℝ) (N L : ℕ) {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    SymbBd (fun x : V => gceR p N ((‖x‖ / a) ^ δ)) ((N + 1) * δ) L {x | x ≠ 0 ∧ ‖x‖ ≤ a} := by
  have hfun : (fun x : V => gceR p N ((‖x‖ / a) ^ δ)) =
      fun x => gceR p N (a ^ (-δ) * ‖x‖ ^ δ) := by
    funext x; rw [div_rpow_eq ha _ (norm_nonneg x)]
  rw [hfun]
  have hb := fun k => gceR_deriv_bound p N k
  choose A hA0 hA using hb
  set A' := (∑ k ∈ range (L + 1), A k) * (a ^ (-δ)) ^ ((N : ℝ) + 1)
  refine symbBd_comp_pow (contDiffOn_gceR p N) (by positivity) δ ((N + 1) * δ)
    (fun x hx => hx.1) (A := A') (mul_nonneg (sum_nonneg fun k _ => hA0 k) (by positivity))
    fun x hx k hk => ?_
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx.1
  set y := a ^ (-δ) * ‖x‖ ^ δ
  have hy0 : 0 < y := by positivity
  have hy1 : y ≤ 1 := by
    show a ^ (-δ) * ‖x‖ ^ δ ≤ 1
    rw [← div_rpow_eq ha _ (norm_nonneg x)]
    exact rpow_le_one (by positivity) ((div_le_one ha).2 hx.2) hδ.le
  have hk' := hA k y ⟨hy0, hy1⟩
  have e1 : y ^ ((N + 1 : ℝ) - k) * y ^ k = y ^ ((N : ℝ) + 1) := by
    rw [← rpow_natCast y k, ← rpow_add hy0]; ring_nf
  have e2 : y ^ ((N : ℝ) + 1) = (a ^ (-δ)) ^ ((N : ℝ) + 1) * ‖x‖ ^ ((N + 1) * δ) := by
    rw [mul_rpow (by positivity) (by positivity), ← rpow_mul (norm_nonneg x)]; ring_nf
  calc |deriv^[k] (gceR p N) y| * y ^ k ≤ A k * y ^ ((N + 1 : ℝ) - k) * y ^ k :=
        mul_le_mul_of_nonneg_right hk' (by positivity)
    _ = A k * ((a ^ (-δ)) ^ ((N : ℝ) + 1) * ‖x‖ ^ ((N + 1) * δ)) := by rw [mul_assoc, e1, e2]
    _ ≤ A' * ‖x‖ ^ ((N + 1) * δ) := by
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact single_le_sum (f := A) (fun k _ => hA0 k) (mem_range.2 (by omega))

/-- The far-field factorization `(1+(‖x‖/a)^δ)^{-b} = a^{bδ}‖x‖^{-bδ}(1 + a^δ‖x‖^{-δ})^{-b}`. -/
lemma gcK_far_eq {a δ b : ℝ} (ha : 0 < a) (hδ : 0 < δ) {x : V} (hx : x ≠ 0) :
    (1 + (‖x‖ / a) ^ δ) ^ (-b) =
      a ^ (b * δ) * ‖x‖ ^ (-(b * δ)) * (1 + a ^ δ * ‖x‖ ^ (-δ)) ^ (-b) := by
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hq : 0 < (‖x‖ / a) ^ δ := by positivity
  have h1 : 1 + (‖x‖ / a) ^ δ = (‖x‖ / a) ^ δ * (1 + a ^ δ * ‖x‖ ^ (-δ)) := by
    rw [mul_add, mul_one, div_rpow hxn.le ha.le, rpow_neg hxn.le]
    field_simp
    ring
  have h2 : ((‖x‖ / a) ^ δ) ^ (-b) = a ^ (b * δ) * ‖x‖ ^ (-(b * δ)) := by
    rw [← rpow_mul (by positivity), div_rpow hxn.le ha.le, show δ * -b = -(b * δ) by ring,
      rpow_neg ha.le, div_eq_mul_inv, inv_inv]; ring
  rw [h1, mul_rpow hq.le (by positivity), h2]

/-- **Far field**: `‖D^n (1+(‖x‖/a)^δ)^{-b}‖ ≤ C ‖x‖^{-bδ - n}` on `‖x‖ ≥ 1`. -/
theorem symbBd_gcK_far (L : ℕ) {a δ b : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    SymbBd (fun x : V => (1 + (‖x‖ / a) ^ δ) ^ (-b)) (-(b * δ)) L {x | 1 ≤ ‖x‖} := by
  set S : Set V := {x | 1 ≤ ‖x‖}
  have hS : ∀ x ∈ S, x ≠ 0 := fun x hx h => by simp [S, h] at hx; linarith
  set U : Set V := {x | x ≠ 0}
  -- the factor `(1 + a^δ‖x‖^{-δ})^{-b}` is a symbol of order `0`
  have hb := fun k => one_add_rpow_deriv_bound (-b) k (W := a ^ δ)
  choose A hA0 hA using hb
  set A' := (∑ k ∈ range (L + 1), A k) * max 1 (a ^ δ) ^ L
  have hT : SymbBd (fun x : V => (1 + a ^ δ * ‖x‖ ^ (-δ)) ^ (-b)) 0 L S := by
    refine symbBd_comp_pow (h := fun y => (1 + y) ^ (-b)) (contDiffOn_one_add_rpow (-b))
      (by positivity) (-δ) 0 hS (A := A') (mul_nonneg (sum_nonneg fun k _ => hA0 k) (by positivity))
      fun x hx k hk => ?_
    have hxn : 0 < ‖x‖ := norm_pos_iff.2 (hS x hx)
    set y := a ^ δ * ‖x‖ ^ (-δ)
    have hy0 : 0 < y := by positivity
    have hyW : y ≤ a ^ δ := mul_le_of_le_one_right (by positivity)
      (rpow_le_one_of_one_le_of_nonpos hx (by linarith))
    rw [rpow_zero, mul_one]
    calc |deriv^[k] (fun y : ℝ => (1 + y) ^ (-b)) y| * y ^ k ≤ A k * max 1 (a ^ δ) ^ L := by
          refine mul_le_mul (hA k y ⟨hy0.le, hyW⟩) ?_ (by positivity) (hA0 k)
          calc y ^ k ≤ max 1 (a ^ δ) ^ k := pow_le_pow_left₀ hy0.le (hyW.trans (le_max_right _ _)) k
            _ ≤ _ := pow_le_pow_right₀ (le_max_left _ _) hk
      _ ≤ A' := mul_le_mul_of_nonneg_right
          (single_le_sum (f := A) (fun k _ => hA0 k) (mem_range.2 (by omega))) (by positivity)
  have hP : SymbBd (fun x : V => a ^ (b * δ) * ‖x‖ ^ (-(b * δ))) (-(b * δ)) L S :=
    ((symbBd_rpow_norm (V := V) (-(b * δ)) L).const_mul isOpen_ne subset_rfl
      (fun y hy => ((contDiffAt_norm ℝ hy).rpow_const_of_ne
        (norm_ne_zero_iff.2 hy)).contDiffWithinAt) _).mono fun x hx => hS x hx
  have hprod := hP.mul (U := U) isOpen_ne (fun x hx => hS x hx) hS
    (fun y hy => (contDiffAt_const_mul_rpow_norm _ _ hy).contDiffWithinAt)
    (fun y hy => by
      have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
      have : (0 : ℝ) < 1 + a ^ δ * ‖y‖ ^ (-δ) := by positivity
      exact ((contDiffAt_const.add (contDiffAt_const_mul_rpow_norm _ _ hy)).rpow_const_of_ne
        this.ne').contDiffWithinAt) hT
  rw [add_zero] at hprod
  obtain ⟨C, hC0, hC⟩ := hprod
  refine ⟨C, hC0, fun n hn x hx => ?_⟩
  have hx0 := hS x hx
  have hev : (fun x : V => (1 + (‖x‖ / a) ^ δ) ^ (-b)) =ᶠ[nhds x]
      fun x => a ^ (b * δ) * ‖x‖ ^ (-(b * δ)) * (1 + a ^ δ * ‖x‖ ^ (-δ)) ^ (-b) :=
    Filter.eventually_of_mem (isOpen_ne.mem_nhds hx0) fun y hy => gcK_far_eq ha hδ hy
  rw [(hev.iteratedFDeriv ℝ n).eq_of_nhds]
  exact hC n hn x hx

end GaussianLean
