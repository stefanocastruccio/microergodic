import Mathlib
import Microergodic.Grid.Theorem5bModel
import GaussianLean.Lattice.AliasedPowerSums

/-!
# The logarithmic aliased profile `L_c` of Theorem `thm:grid`(b)
(paper: Section `app:gridbeta`, proof of Theorem 5(b), items "Gram limit" and
"`G_{e,c}` is positive definite": "`L_c` is bounded", "`L_c` is a direction function plus terms with bounded
gradient on `{|u| ≤ c'π}`")

For `|u| ≤ π`, `u ≠ 0`, with `v_p = u + 2πp`:
`Ψ^L_0(u) = Ψ_{ℓ_0e_0}(u) - 2Ψ^{log}(u) + 2log|u|Ψ_0(u)`, where `Ψ^{log}(u) = ∑_{p≠0} log|v_p|e_0(y_p)|v_p|^{-2β}`
(`aliasSumL_eq`). All three sums are continuous on `{|u| ≤ π}` (Weierstrass), and `|u|^{2β}log|u|` is bounded,
so:
* `continuousOn_Lc`, `Lc_bdd`: `L_c` is continuous and bounded on `{0 < |u| ≤ cπ}` (`e_0 > 0`, `Ψ_0 ≥ 0`);
* `Lc_neg`: `L_c` is even (`e_0`, `ℓ_0` even);
* `continuousOn_phiBetaC`, `phiBetaC_bound`: `Φ_β = -2log(|u|/cπ) + L_c` is continuous on the punctured ball with
  `|Φ_β(u)| ≤ A|u|^{-t}` for every `t > 0`.

`aliasLog` and its continuity are general and live in `GaussianLean/Lattice/AliasedPowerSums.lean`.
-/

open MeasureTheory Filter Metric Set GaussianLean
open scoped Real Topology

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d : ℕ}

/-- **Decomposition of `Ψ^L_0`**: `Ψ^L_0 = Ψ_{ℓ_0e_0} - 2Ψ^{log} + 2log|u|Ψ_0` on `{0 < |u| ≤ π}`. -/
theorem aliasSumL_eq {e₀ ℓ₀ : Freq d → ℝ} (he : ContinuousOn e₀ (sphere 0 1))
    (hl : ContinuousOn ℓ₀ (sphere 0 1)) {β : ℝ} (hβ : (d : ℝ) < 2 * β) {u : Freq d} (hu0 : u ≠ 0)
    (hu : ‖u‖ ≤ π) :
    aliasSumL e₀ ℓ₀ β u = aliasSum (fun y => ℓ₀ y * e₀ y) (2 * β) u - 2 * aliasLog e₀ (2 * β) u +
      2 * Real.log ‖u‖ * aliasSum e₀ (2 * β) u := by
  have hle : ContinuousOn (fun y => ℓ₀ y * e₀ y) (sphere (0 : Freq d) 1) := hl.mul he
  have s1 := summable_aliasTerm hle hβ hu
  have s2 := summable_aliasLogTerm he hβ hu
  have s3 := summable_aliasTerm he hβ hu
  rw [aliasSum_eq, aliasSum_eq, aliasLog, ← tsum_mul_left, ← tsum_mul_left, ← s1.tsum_sub (s2.mul_left 2),
    ← (s1.sub (s2.mul_left 2)).tsum_add (s3.mul_left _)]
  unfold aliasSumL
  refine tsum_congr fun p => ?_
  have hv := norm_add_latticePt_pos hu p.2
  have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu0
  simp only [aliasLogTerm, aliasTerm]
  rw [Real.log_div hv.ne' hu'.ne']
  ring

variable {e₀ ℓ₀ : Freq d → ℝ} {β c : ℝ}

/-- `|x^{2β} log x| ≤ K` on `(0, π]`. -/
lemma rpow_mul_log_bdd (hβ : 0 < β) : ∃ K ≥ 0, ∀ x : ℝ, 0 < x → x ≤ π → |x ^ (2 * β) * Real.log x| ≤ K := by
  set t := 2 * β
  have ht : 0 < t := by positivity
  set A := 1 / t + 2 ^ t
  refine ⟨A * π ^ t + π ^ t * |Real.log π|, by positivity, fun x hx hxπ => ?_⟩
  have hxp : 0 < x / π := div_pos hx Real.pi_pos
  have hx1 : x / π ≤ 2 := by rw [div_le_iff₀ Real.pi_pos]; nlinarith [Real.pi_pos]
  have hl := abs_log_le_rpow_neg hxp hx1 ht
  have hsplit : Real.log x = Real.log (x / π) + Real.log π := by
    rw [Real.log_div hx.ne' Real.pi_ne_zero]; ring
  have hxt : 0 < x ^ t := Real.rpow_pos_of_pos hx t
  have hxt' : x ^ t ≤ π ^ t := Real.rpow_le_rpow hx.le hxπ ht.le
  have e1 : x ^ t * (x / π) ^ (-t) = π ^ t := by
    rw [Real.div_rpow hx.le Real.pi_pos.le, Real.rpow_neg hx.le, Real.rpow_neg Real.pi_pos.le]
    field_simp
  rw [abs_mul, abs_of_pos hxt, hsplit]
  calc x ^ t * |Real.log (x / π) + Real.log π| ≤ x ^ t * (A * (x / π) ^ (-t) + |Real.log π|) :=
        mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hl le_rfl)) hxt.le
    _ = A * (x ^ t * (x / π) ^ (-t)) + x ^ t * |Real.log π| := by ring
    _ ≤ A * π ^ t + π ^ t * |Real.log π| := by
        rw [e1]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hxt' (abs_nonneg _))

/-- Hypotheses on the profile `L_c`: `0 < c < 1`, `2β > d`, `e_0 > 0` continuous on the sphere, `ℓ_0` continuous on
the sphere. -/
structure LcHyp (e₀ ℓ₀ : Freq d → ℝ) (β c : ℝ) : Prop where
  c_pos : 0 < c
  c_lt_one : c < 1
  two_beta : (d : ℝ) < 2 * β
  e_cont : ContinuousOn e₀ (sphere 0 1)
  e_pos : ∀ y ∈ sphere (0 : Freq d) 1, 0 < e₀ y
  ell_cont : ContinuousOn ℓ₀ (sphere 0 1)

namespace LcHyp

variable (H : LcHyp e₀ ℓ₀ β c)
include H

lemma r_pos : 0 < c * π := mul_pos H.c_pos Real.pi_pos

lemma r_le_pi : c * π ≤ π := by nlinarith [Real.pi_pos, H.c_lt_one]

lemma beta_pos : 0 < β := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith [H.two_beta]

lemma continuousOn_dir {g : Freq d → ℝ} (hg : ContinuousOn g (sphere 0 1)) :
    ContinuousOn (fun u : Freq d => g (‖u‖⁻¹ • u)) (puncBall d (c * π)) := by
  have hn : ContinuousOn (fun u : Freq d => ‖u‖⁻¹) (puncBall d (c * π)) :=
    continuous_norm.continuousOn.inv₀ fun u hu => norm_ne_zero_iff.2 hu.2
  exact ContinuousOn.comp (g := g) hg (hn.smul continuousOn_id) fun u hu => normalize_mem_sphere hu.2

/-- The denominator of `L_c` is bounded below by `min e_0 > 0`. -/
lemma exists_den_lb : ∃ m > 0, ∀ u : Freq d, u ≠ 0 → ‖u‖ ≤ π →
    m ≤ e₀ (‖u‖⁻¹ • u) + ‖u‖ ^ (2 * β) * aliasSum e₀ (2 * β) u := by
  rcases (sphere (0 : Freq d) 1).eq_empty_or_nonempty with hE | hne
  · refine ⟨1, one_pos, fun u hu0 _ => ?_⟩
    have := normalize_mem_sphere hu0
    rw [hE] at this; exact absurd this (Set.notMem_empty _)
  obtain ⟨y, hy, hmin⟩ := (isCompact_sphere (0 : Freq d) 1).exists_isMinOn hne H.e_cont
  refine ⟨e₀ y, H.e_pos y hy, fun u hu0 hu => ?_⟩
  have h1 : e₀ y ≤ e₀ (‖u‖⁻¹ • u) := hmin (normalize_mem_sphere hu0)
  have h2 : 0 ≤ aliasSum e₀ (2 * β) u := aliasSum_nonneg (fun y hy => (H.e_pos y hy).le) _ hu
  have h3 : 0 ≤ ‖u‖ ^ (2 * β) := Real.rpow_nonneg (norm_nonneg _) _
  nlinarith

/-- The numerator of `L_c`, in the decomposed form. -/
noncomputable def numL (e₀ ℓ₀ : Freq d → ℝ) (β : ℝ) (u : Freq d) : ℝ :=
  ℓ₀ (‖u‖⁻¹ • u) * e₀ (‖u‖⁻¹ • u) + ‖u‖ ^ (2 * β) *
    (aliasSum (fun y => ℓ₀ y * e₀ y) (2 * β) u - 2 * aliasLog e₀ (2 * β) u) +
    2 * (‖u‖ ^ (2 * β) * Real.log ‖u‖) * aliasSum e₀ (2 * β) u

lemma num_eq {u : Freq d} (hu0 : u ≠ 0) (hu : ‖u‖ ≤ π) :
    ℓ₀ (‖u‖⁻¹ • u) * e₀ (‖u‖⁻¹ • u) + ‖u‖ ^ (2 * β) * aliasSumL e₀ ℓ₀ β u = numL e₀ ℓ₀ β u := by
  rw [aliasSumL_eq H.e_cont H.ell_cont H.two_beta hu0 hu, numL]; ring

lemma continuousOn_numL' : ContinuousOn (numL e₀ ℓ₀ β) (puncBall d (c * π)) := by
  have hsub : puncBall d (c * π) ⊆ closedBall 0 (c * π) := sdiff_subset
  have hle : ContinuousOn (fun y => ℓ₀ y * e₀ y) (sphere (0 : Freq d) 1) := H.ell_cont.mul H.e_cont
  have hn : ContinuousOn (fun u : Freq d => ‖u‖ ^ (2 * β)) (puncBall d (c * π)) :=
    continuous_norm.continuousOn.rpow_const fun _ _ => Or.inr (by linarith [H.beta_pos])
  have hlog : ContinuousOn (fun u : Freq d => Real.log ‖u‖) (puncBall d (c * π)) :=
    continuous_norm.continuousOn.log fun u hu => norm_ne_zero_iff.2 hu.2
  have a1 := (continuousOn_aliasSum hle H.two_beta H.r_le_pi).mono hsub
  have a2 := (continuousOn_aliasLog H.e_cont H.two_beta H.r_le_pi).mono hsub
  have a3 := (continuousOn_aliasSum H.e_cont H.two_beta H.r_le_pi).mono hsub
  exact (((H.continuousOn_dir H.ell_cont).mul (H.continuousOn_dir H.e_cont)).add
    (hn.mul (a1.sub (continuousOn_const.mul a2)))).add
    ((continuousOn_const.mul (hn.mul hlog)).mul a3)

/-- **`L_c` is continuous** on `{0 < |u| ≤ cπ}`. -/
theorem continuousOn_Lc : ContinuousOn (Lc e₀ ℓ₀ β) (puncBall d (c * π)) := by
  obtain ⟨m, hm, hden⟩ := H.exists_den_lb
  have hsub : puncBall d (c * π) ⊆ closedBall 0 (c * π) := sdiff_subset
  have hn : ContinuousOn (fun u : Freq d => ‖u‖ ^ (2 * β)) (puncBall d (c * π)) :=
    continuous_norm.continuousOn.rpow_const fun _ _ => Or.inr (by linarith [H.beta_pos])
  have hD := (H.continuousOn_dir H.e_cont).add
    (hn.mul ((continuousOn_aliasSum H.e_cont H.two_beta H.r_le_pi).mono hsub))
  refine (H.continuousOn_numL'.div hD fun u hu => (lt_of_lt_of_le hm (hden u hu.2
    ((mem_closedBall_zero_iff.1 hu.1).trans H.r_le_pi))).ne').congr fun u hu => ?_
  have hu' := (mem_closedBall_zero_iff.1 hu.1).trans H.r_le_pi
  simp only [Lc, H.num_eq hu.2 hu', Pi.div_apply, Pi.add_apply, Pi.mul_apply]

/-- **`L_c` is bounded** on `{0 < |u| ≤ cπ}`. -/
theorem Lc_bdd : ∃ C ≥ 0, ∀ u ∈ puncBall d (c * π), |Lc e₀ ℓ₀ β u| ≤ C := by
  obtain ⟨m, hm, hden⟩ := H.exists_den_lb
  have hle : ContinuousOn (fun y => ℓ₀ y * e₀ y) (sphere (0 : Freq d) 1) := H.ell_cont.mul H.e_cont
  obtain ⟨M1, hM1⟩ := (isCompact_sphere (0 : Freq d) 1).exists_bound_of_continuousOn hle
  obtain ⟨M2, hM2⟩ := (isCompact_closedBall (0 : Freq d) (c * π)).exists_bound_of_continuousOn
    (continuousOn_aliasSum hle H.two_beta H.r_le_pi)
  obtain ⟨M3, hM3⟩ := (isCompact_closedBall (0 : Freq d) (c * π)).exists_bound_of_continuousOn
    (continuousOn_aliasLog H.e_cont H.two_beta H.r_le_pi)
  obtain ⟨M4, hM4⟩ := (isCompact_closedBall (0 : Freq d) (c * π)).exists_bound_of_continuousOn
    (continuousOn_aliasSum H.e_cont H.two_beta H.r_le_pi)
  obtain ⟨K, hK0, hK⟩ := rpow_mul_log_bdd H.beta_pos
  have hr := H.r_pos
  set P := (c * π) ^ (2 * β)
  set B := |M1| + P * (|M2| + 2 * |M3|) + 2 * K * |M4|
  refine ⟨B / m, by positivity, fun u hu => ?_⟩
  have hu0 := hu.2
  have hur := mem_closedBall_zero_iff.1 hu.1
  have hu' := hur.trans H.r_le_pi
  have hD := hden u hu0 hu'
  have hDpos := lt_of_lt_of_le hm hD
  have hpos : 0 < ‖u‖ := norm_pos_iff.2 hu0
  unfold Lc
  rw [H.num_eq hu0 hu', abs_div, abs_of_pos hDpos, div_le_div_iff₀ hDpos hm]
  have hn1 : |ℓ₀ (‖u‖⁻¹ • u) * e₀ (‖u‖⁻¹ • u)| ≤ |M1| := by
    have := hM1 _ (normalize_mem_sphere hu0); rw [Real.norm_eq_abs] at this; exact this.trans (le_abs_self _)
  have hn2 : |aliasSum (fun y => ℓ₀ y * e₀ y) (2 * β) u| ≤ |M2| := by
    have := hM2 u hu.1; rw [Real.norm_eq_abs] at this; exact this.trans (le_abs_self _)
  have hn3 : |aliasLog e₀ (2 * β) u| ≤ |M3| := by
    have := hM3 u hu.1; rw [Real.norm_eq_abs] at this; exact this.trans (le_abs_self _)
  have hn4 : |aliasSum e₀ (2 * β) u| ≤ |M4| := by
    have := hM4 u hu.1; rw [Real.norm_eq_abs] at this; exact this.trans (le_abs_self _)
  have hP : ‖u‖ ^ (2 * β) ≤ P := Real.rpow_le_rpow (norm_nonneg _) hur (by linarith [H.beta_pos])
  have hP0 : 0 ≤ ‖u‖ ^ (2 * β) := Real.rpow_nonneg (norm_nonneg _) _
  have hlk := hK ‖u‖ hpos hu'
  have hnum : |numL e₀ ℓ₀ β u| ≤ B := by
    unfold numL
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hn1 ?_)) ?_)
    · rw [abs_mul, abs_of_nonneg hP0]
      refine mul_le_mul hP ((abs_sub _ _).trans (add_le_add hn2 ?_)) (abs_nonneg _) (by positivity)
      rw [abs_mul, abs_two]; linarith
    · rw [abs_mul, abs_mul, abs_two]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hlk (by norm_num)) hn4 (abs_nonneg _) (by positivity)
  calc |numL e₀ ℓ₀ β u| * m ≤ B * m := mul_le_mul_of_nonneg_right hnum hm.le
    _ ≤ B * (e₀ (‖u‖⁻¹ • u) + ‖u‖ ^ (2 * β) * aliasSum e₀ (2 * β) u) :=
        mul_le_mul_of_nonneg_left hD (by positivity)

/-- `Φ_β` is continuous on `{0 < |u| ≤ cπ}`. -/
theorem continuousOn_phiBetaC : ContinuousOn (phiBetaC e₀ ℓ₀ β c) (puncBall d (c * π)) := by
  have hlog : ContinuousOn (fun u : Freq d => Real.log (‖u‖ / (c * π))) (puncBall d (c * π)) :=
    (continuous_norm.continuousOn.div_const _).log fun u hu =>
      div_ne_zero (norm_ne_zero_iff.2 hu.2) H.r_pos.ne'
  exact ((continuousOn_const.mul hlog).sub H.continuousOn_Lc).neg

/-- `|Φ_β(u)| ≤ A|u|^{-t}` on `{0 < |u| ≤ cπ}`, for every `t > 0`. -/
theorem phiBetaC_bound {t : ℝ} (ht : 0 < t) : ∃ A ≥ 0, ∀ u ∈ puncBall d (c * π),
    |phiBetaC e₀ ℓ₀ β c u| ≤ A * ‖u‖ ^ (-t) := by
  obtain ⟨C, hC0, hC⟩ := H.Lc_bdd
  have hr := H.r_pos
  set A := 2 * (1 / t + 2 ^ t) * (c * π) ^ t + C * (c * π) ^ t
  refine ⟨A, by positivity, fun u hu => ?_⟩
  have hu0 := hu.2
  have hur := mem_closedBall_zero_iff.1 hu.1
  have hpos : 0 < ‖u‖ := norm_pos_iff.2 hu0
  have hx : 0 < ‖u‖ / (c * π) := div_pos hpos hr
  have hx1 : ‖u‖ / (c * π) ≤ 2 := by rw [div_le_iff₀ hr]; linarith
  have hl := abs_log_le_rpow_neg hx hx1 ht
  have e1 : (‖u‖ / (c * π)) ^ (-t) = (c * π) ^ t * ‖u‖ ^ (-t) := by
    rw [Real.div_rpow hpos.le hr.le, Real.rpow_neg hpos.le, Real.rpow_neg hr.le]; field_simp
  have h1 : 1 ≤ (c * π) ^ t * ‖u‖ ^ (-t) := by
    rw [← e1, Real.rpow_neg hx.le, one_le_inv₀ (Real.rpow_pos_of_pos hx _)]
    exact Real.rpow_le_one hx.le (by rw [div_le_one hr]; exact hur) ht.le
  have hL := hC u hu
  unfold phiBetaC
  rw [abs_neg]
  calc |2 * Real.log (‖u‖ / (c * π)) - Lc e₀ ℓ₀ β u| ≤ 2 * |Real.log (‖u‖ / (c * π))| + |Lc e₀ ℓ₀ β u| := by
        refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_two]
    _ ≤ 2 * ((1 / t + 2 ^ t) * ((c * π) ^ t * ‖u‖ ^ (-t))) + C * ((c * π) ^ t * ‖u‖ ^ (-t)) := by
        rw [← e1]; refine add_le_add (by linarith) ?_; rw [e1]; nlinarith
    _ = A * ‖u‖ ^ (-t) := by simp only [A]; ring

end LcHyp

lemma aliasSumL_neg {e₀ ℓ₀ : Freq d → ℝ} (he : ∀ y, e₀ (-y) = e₀ y) (hl : ∀ y, ℓ₀ (-y) = ℓ₀ y) (β : ℝ)
    (u : Freq d) : aliasSumL e₀ ℓ₀ β (-u) = aliasSumL e₀ ℓ₀ β u := by
  unfold aliasSumL
  let E : {p : Fin d → ℤ // p ≠ 0} ≃ {p : Fin d → ℤ // p ≠ 0} :=
    (Equiv.neg (Fin d → ℤ)).subtypeEquiv fun p => by simp
  rw [← E.tsum_eq]
  refine tsum_congr fun p => ?_
  have h : -u + latticePt d (2 * π) (E p : Fin d → ℤ) = -(u + latticePt d (2 * π) (p : Fin d → ℤ)) := by
    simp only [E, Equiv.subtypeEquiv_apply, Equiv.neg_apply, latticePt_neg']; abel
  rw [h, norm_neg, smul_neg, he, hl, norm_neg]

/-- **`L_c` is even.** -/
theorem Lc_neg {e₀ ℓ₀ : Freq d → ℝ} (he : ∀ y, e₀ (-y) = e₀ y) (hl : ∀ y, ℓ₀ (-y) = ℓ₀ y) (β : ℝ)
    (u : Freq d) : Lc e₀ ℓ₀ β (-u) = Lc e₀ ℓ₀ β u := by
  simp only [Lc, norm_neg, smul_neg, he, hl, aliasSumL_neg he hl, aliasSum_neg he]

theorem phiBetaC_neg {e₀ ℓ₀ : Freq d → ℝ} (he : ∀ y, e₀ (-y) = e₀ y) (hl : ∀ y, ℓ₀ (-y) = ℓ₀ y) (β c : ℝ)
    (u : Freq d) : phiBetaC e₀ ℓ₀ β c (-u) = phiBetaC e₀ ℓ₀ β c u := by
  simp only [phiBetaC, norm_neg, Lc_neg he hl]

end Microergodic
