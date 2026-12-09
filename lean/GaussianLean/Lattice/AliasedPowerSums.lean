import Mathlib
import GaussianLean.Lattice.PSeries
import GaussianLean.Tapers.AliasedWindows

/-!
# Aliased power sums over the lattice `2πℤ^d`
(the paper's `Ψ_i`, Section `sec:grid`)

* `aliasSum e s u = ∑_{p ≠ 0} e((u + 2πp)/|u + 2πp|) |u + 2πp|^{-s}`;
* `continuousOn_aliasSum`, `aliasSum_nonneg`, `aliasSum_neg`: for `s > d` and `e` continuous on the sphere, `Ψ` is
  continuous on `{|u| ≤ π}` (Weierstrass test with the majorant `M 2^s |2πp|^{-s}`), nonnegative if `e ≥ 0`, even if `e` is;
* `aliasLog e s u = ∑_{p ≠ 0} log|u+2πp| e(·)|u+2πp|^{-s}` and `continuousOn_aliasLog` (majorant `(M/ε)(|2πp|/2)^{-(s-ε)}`).
-/

open MeasureTheory Metric
open scoped Real

namespace GaussianLean

set_option linter.unusedSectionVars false

variable {d : ℕ}

/-- The aliased power sum `Ψ(u) = ∑_{p ∈ ℤ^d, p ≠ 0} e((u + 2πp)/|u + 2πp|) |u + 2πp|^{-s}`. -/
noncomputable def aliasSum (e : Freq d → ℝ) (s : ℝ) (u : Freq d) : ℝ :=
  ∑' p : {p : Fin d → ℤ // p ≠ 0},
    e (‖u + latticePt d (2 * π) p‖⁻¹ • (u + latticePt d (2 * π) p)) * ‖u + latticePt d (2 * π) p‖ ^ (-s)

lemma two_pi_le_norm_latticePt {p : Fin d → ℤ} (hp : p ≠ 0) : 2 * π ≤ ‖latticePt d (2 * π) p‖ := by
  obtain ⟨i, hi⟩ : ∃ i, p i ≠ 0 := by
    by_contra h; push Not at h; exact hp (funext h)
  have h1 := abs_apply_le_norm (latticePt d (2 * π) p) i
  rw [latticePt_apply, abs_mul, abs_of_pos Real.two_pi_pos] at h1
  have h2 : (1 : ℝ) ≤ |(p i : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hi
  nlinarith [Real.two_pi_pos]

lemma half_norm_le_norm_add {u : Freq d} (hu : ‖u‖ ≤ π) {p : Fin d → ℤ} (hp : p ≠ 0) :
    ‖latticePt d (2 * π) p‖ / 2 ≤ ‖u + latticePt d (2 * π) p‖ := by
  have h1 := two_pi_le_norm_latticePt hp
  have h2 : ‖latticePt d (2 * π) p‖ ≤ ‖u + latticePt d (2 * π) p‖ + ‖u‖ := by
    have := norm_sub_le (u + latticePt d (2 * π) p) u
    simpa using this
  linarith

lemma norm_add_latticePt_pos {u : Freq d} (hu : ‖u‖ ≤ π) {p : Fin d → ℤ} (hp : p ≠ 0) :
    0 < ‖u + latticePt d (2 * π) p‖ :=
  lt_of_lt_of_le (by linarith [two_pi_le_norm_latticePt hp, Real.pi_pos]) (half_norm_le_norm_add hu hp)

/-- The `p`-th term of `Ψ`. -/
noncomputable def aliasTerm (e : Freq d → ℝ) (s : ℝ) (p : {p : Fin d → ℤ // p ≠ 0}) (u : Freq d) : ℝ :=
  e (‖u + latticePt d (2 * π) p‖⁻¹ • (u + latticePt d (2 * π) p)) * ‖u + latticePt d (2 * π) p‖ ^ (-s)

lemma aliasSum_eq (e : Freq d → ℝ) (s : ℝ) : aliasSum e s = fun u => ∑' p, aliasTerm e s p u := rfl

lemma normalize_mem_sphere {x : Freq d} (hx : x ≠ 0) : ‖x‖⁻¹ • x ∈ sphere (0 : Freq d) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]

lemma continuousOn_aliasTerm {e : Freq d → ℝ} (he : ContinuousOn e (sphere 0 1)) (s : ℝ) {r : ℝ}
    (hr : r ≤ π) (p : {p : Fin d → ℤ // p ≠ 0}) : ContinuousOn (aliasTerm e s p) (closedBall 0 r) := by
  set P := latticePt d (2 * π) p
  have hne : ∀ u ∈ closedBall (0 : Freq d) r, u + P ≠ 0 := fun u hu =>
    norm_pos_iff.1 (norm_add_latticePt_pos ((mem_closedBall_zero_iff.1 hu).trans hr) p.2)
  have hc : Continuous fun u : Freq d => u + P := continuous_id.add continuous_const
  have hn : ContinuousOn (fun u : Freq d => ‖u + P‖⁻¹) (closedBall 0 r) :=
    hc.norm.continuousOn.inv₀ fun u hu => norm_ne_zero_iff.2 (hne u hu)
  have hv : ContinuousOn (fun u : Freq d => ‖u + P‖⁻¹ • (u + P)) (closedBall 0 r) :=
    hn.smul hc.continuousOn
  have h1 : ContinuousOn (fun u : Freq d => e (‖u + P‖⁻¹ • (u + P))) (closedBall 0 r) :=
    ContinuousOn.comp (g := e) he hv fun u hu => normalize_mem_sphere (hne u hu)
  have h2 : ContinuousOn (fun u : Freq d => ‖u + P‖ ^ (-s)) (closedBall 0 r) :=
    hc.norm.continuousOn.rpow_const fun u hu => Or.inl (norm_ne_zero_iff.2 (hne u hu))
  exact h1.mul h2

/-- **Continuity of the aliased power sum** on `{|u| ≤ r}`, `r ≤ π`, for `s > d`. -/
theorem continuousOn_aliasSum {e : Freq d → ℝ} (he : ContinuousOn e (sphere 0 1)) {s : ℝ}
    (hs : (d : ℝ) < s) {r : ℝ} (hr : r ≤ π) : ContinuousOn (aliasSum e s) (closedBall 0 r) := by
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : Freq d) 1).exists_bound_of_continuousOn he
  have hs0 : 0 < s := lt_of_le_of_lt (Nat.cast_nonneg d) hs
  have h0 : -s < -(d : ℝ) := by linarith
  have h1 : Summable fun p : {p : Fin d → ℤ // p ≠ 0} => ‖latticePt d (2 * π) p‖ ^ (-s) :=
    (summable_lattice_rpow_all (d := d) (a := 2 * π) Real.two_pi_pos h0).subtype _
  have hsum := (h1.mul_left ((1 / 2 : ℝ) ^ (-s))).mul_left M
  rw [aliasSum_eq]
  refine continuousOn_tsum (continuousOn_aliasTerm he s hr) hsum fun p u hu => ?_
  have hu' : ‖u‖ ≤ π := (mem_closedBall_zero_iff.1 hu).trans hr
  have hpos := norm_add_latticePt_pos hu' p.2
  have hsph := normalize_mem_sphere (norm_pos_iff.1 hpos)
  simp only [aliasTerm]
  rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
  refine mul_le_mul (hM _ hsph) ?_ (Real.rpow_nonneg hpos.le _) ((norm_nonneg _).trans (hM _ hsph))
  rw [← Real.mul_rpow (by norm_num) (norm_nonneg _)]
  refine Real.rpow_le_rpow_of_nonpos (mul_pos (by norm_num) (lt_of_lt_of_le Real.two_pi_pos (two_pi_le_norm_latticePt p.2))) ?_ (by linarith)
  have := half_norm_le_norm_add hu' p.2
  linarith

/-- `Ψ ≥ 0` when `e ≥ 0` on the sphere. -/
theorem aliasSum_nonneg {e : Freq d → ℝ} (he : ∀ y ∈ sphere (0 : Freq d) 1, 0 ≤ e y) (s : ℝ)
    {u : Freq d} (hu : ‖u‖ ≤ π) : 0 ≤ aliasSum e s u := by
  refine tsum_nonneg fun p => mul_nonneg (he _ ?_) (Real.rpow_nonneg (norm_nonneg _) _)
  have hpos := norm_add_latticePt_pos hu p.2
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']

lemma aliasSum_neg {e : Freq d → ℝ} (he : ∀ y, e (-y) = e y) (s : ℝ) (u : Freq d) :
    aliasSum e s (-u) = aliasSum e s u := by
  unfold aliasSum
  let E : {p : Fin d → ℤ // p ≠ 0} ≃ {p : Fin d → ℤ // p ≠ 0} :=
    (Equiv.neg (Fin d → ℤ)).subtypeEquiv fun p => by simp
  rw [← E.tsum_eq]
  refine tsum_congr fun p => ?_
  have h : -u + latticePt d (2 * π) (E p : Fin d → ℤ) = -(u + latticePt d (2 * π) (p : Fin d → ℤ)) := by
    simp only [E, Equiv.subtypeEquiv_apply, Equiv.neg_apply, latticePt_neg']; abel
  rw [h, norm_neg, smul_neg, he]

/-- The `p`-th term of `Ψ^{log}`, `log|v_p| e(y_p)|v_p|^{-s}`. -/
noncomputable def aliasLogTerm (e : Freq d → ℝ) (s : ℝ) (p : {p : Fin d → ℤ // p ≠ 0}) (u : Freq d) : ℝ :=
  Real.log ‖u + latticePt d (2 * π) p‖ * aliasTerm e s p u

/-- `Ψ^{log}(u) = ∑_{p ≠ 0} log|u+2πp| e((u+2πp)/|u+2πp|)|u+2πp|^{-s}`. -/
noncomputable def aliasLog (e : Freq d → ℝ) (s : ℝ) (u : Freq d) : ℝ := ∑' p, aliasLogTerm e s p u

lemma one_le_norm_add {u : Freq d} (hu : ‖u‖ ≤ π) {p : Fin d → ℤ} (hp : p ≠ 0) :
    1 ≤ ‖u + latticePt d (2 * π) p‖ := by
  have h1 := two_pi_le_norm_latticePt hp
  have h2 := half_norm_le_norm_add hu hp
  have : (1 : ℝ) ≤ π := by linarith [Real.pi_gt_three]
  linarith

/-- The majorant `|aliasTerm| ≤ M (|2πp|/2)^{-s}` on `|u| ≤ π`. -/
lemma abs_aliasTerm_le {e : Freq d → ℝ} {M s : ℝ} (hM : ∀ y ∈ sphere (0 : Freq d) 1, |e y| ≤ M) (hs : 0 ≤ s)
    {u : Freq d} (hu : ‖u‖ ≤ π) (p : {p : Fin d → ℤ // p ≠ 0}) :
    |aliasTerm e s p u| ≤ M * ((1 / 2 : ℝ) ^ (-s) * ‖latticePt d (2 * π) p‖ ^ (-s)) := by
  have hpos := norm_add_latticePt_pos hu p.2
  have hsph := normalize_mem_sphere (norm_pos_iff.1 hpos)
  unfold aliasTerm
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hpos.le _)]
  refine mul_le_mul (hM _ hsph) ?_ (Real.rpow_nonneg hpos.le _) ((abs_nonneg _).trans (hM _ hsph))
  rw [← Real.mul_rpow (by norm_num) (norm_nonneg _)]
  refine Real.rpow_le_rpow_of_nonpos (mul_pos (by norm_num)
    (lt_of_lt_of_le Real.two_pi_pos (two_pi_le_norm_latticePt p.2))) ?_ (by linarith)
  have := half_norm_le_norm_add hu p.2
  linarith

/-- The majorant of the logarithmic terms: `|log|v_p| e(y_p)|v_p|^{-s}| ≤ (M/ε)(|2πp|/2)^{-(s-ε)}`. -/
lemma abs_aliasLogTerm_le {e : Freq d → ℝ} {M s ε : ℝ} (hM : ∀ y ∈ sphere (0 : Freq d) 1, |e y| ≤ M)
    (hε : 0 < ε) (hεs : ε ≤ s) {u : Freq d} (hu : ‖u‖ ≤ π) (p : {p : Fin d → ℤ // p ≠ 0}) :
    |aliasLogTerm e s p u| ≤ M / ε * ((1 / 2 : ℝ) ^ (-(s - ε)) * ‖latticePt d (2 * π) p‖ ^ (-(s - ε))) := by
  set v := u + latticePt d (2 * π) p
  have h1 : 1 ≤ ‖v‖ := one_le_norm_add hu p.2
  have hpos : 0 < ‖v‖ := by linarith
  have hsph := normalize_mem_sphere (norm_pos_iff.1 hpos)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM _ hsph)
  have hlog0 : 0 ≤ Real.log ‖v‖ := Real.log_nonneg h1
  have hlog : Real.log ‖v‖ ≤ ‖v‖ ^ ε / ε := Real.log_le_rpow_div hpos.le hε
  have hv : ‖v‖ ^ (-(s - ε)) ≤ (1 / 2 : ℝ) ^ (-(s - ε)) * ‖latticePt d (2 * π) p‖ ^ (-(s - ε)) := by
    rw [← Real.mul_rpow (by norm_num) (norm_nonneg _)]
    refine Real.rpow_le_rpow_of_nonpos (mul_pos (by norm_num)
      (lt_of_lt_of_le Real.two_pi_pos (two_pi_le_norm_latticePt p.2))) ?_ (by linarith)
    have := half_norm_le_norm_add hu p.2
    linarith
  unfold aliasLogTerm aliasTerm
  rw [abs_mul, abs_mul, abs_of_nonneg hlog0, abs_of_nonneg (Real.rpow_nonneg hpos.le _)]
  have he := hM _ hsph
  have e1 : ‖v‖ ^ ε * ‖v‖ ^ (-s) = ‖v‖ ^ (-(s - ε)) := by
    rw [← Real.rpow_add hpos]; ring_nf
  calc Real.log ‖v‖ * (|e (‖v‖⁻¹ • v)| * ‖v‖ ^ (-s))
      ≤ ‖v‖ ^ ε / ε * (M * ‖v‖ ^ (-s)) :=
        mul_le_mul hlog (mul_le_mul_of_nonneg_right he (Real.rpow_nonneg hpos.le _))
          (by positivity) (by positivity)
    _ = M / ε * (‖v‖ ^ ε * ‖v‖ ^ (-s)) := by ring
    _ ≤ M / ε * ((1 / 2 : ℝ) ^ (-(s - ε)) * ‖latticePt d (2 * π) p‖ ^ (-(s - ε))) := by
        rw [e1]; exact mul_le_mul_of_nonneg_left hv (by positivity)

lemma summable_majorant {t : ℝ} (ht : (d : ℝ) < t) (C : ℝ) :
    Summable fun p : {p : Fin d → ℤ // p ≠ 0} =>
      C * ((1 / 2 : ℝ) ^ (-t) * ‖latticePt d (2 * π) p‖ ^ (-t)) :=
  (((summable_lattice_rpow_all (d := d) (a := 2 * π) Real.two_pi_pos (by linarith : -t < -(d : ℝ))).subtype
    _).mul_left _).mul_left C

lemma summable_aliasTerm {e : Freq d → ℝ} (he : ContinuousOn e (sphere 0 1)) {s : ℝ} (hs : (d : ℝ) < s)
    {u : Freq d} (hu : ‖u‖ ≤ π) : Summable fun p => aliasTerm e s p u := by
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : Freq d) 1).exists_bound_of_continuousOn he
  have hs0 : 0 ≤ s := le_trans (Nat.cast_nonneg d) hs.le
  exact Summable.of_norm_bounded (summable_majorant hs M) fun p => by
    rw [Real.norm_eq_abs]; exact abs_aliasTerm_le (fun y hy => by simpa using hM y hy) hs0 hu p

/-- The exponent `ε = (s - d)/2` of the logarithmic majorant. -/
lemma eps_bounds {s : ℝ} (hs : (d : ℝ) < s) : 0 < (s - d) / 2 ∧ (s - d) / 2 ≤ s ∧ (d : ℝ) < s - (s - d) / 2 := by
  have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  refine ⟨by linarith, by linarith, by linarith⟩

lemma summable_aliasLogTerm {e : Freq d → ℝ} (he : ContinuousOn e (sphere 0 1)) {s : ℝ} (hs : (d : ℝ) < s)
    {u : Freq d} (hu : ‖u‖ ≤ π) : Summable fun p => aliasLogTerm e s p u := by
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : Freq d) 1).exists_bound_of_continuousOn he
  obtain ⟨hε, hεs, hds⟩ := eps_bounds hs
  exact Summable.of_norm_bounded (summable_majorant hds (M / ((s - d) / 2))) fun p => by
    rw [Real.norm_eq_abs]; exact abs_aliasLogTerm_le (fun y hy => by simpa using hM y hy) hε hεs hu p

lemma continuousOn_aliasLogTerm {e : Freq d → ℝ} (he : ContinuousOn e (sphere 0 1)) (s : ℝ) {r : ℝ}
    (hr : r ≤ π) (p : {p : Fin d → ℤ // p ≠ 0}) : ContinuousOn (aliasLogTerm e s p) (closedBall 0 r) := by
  have hne : ∀ u ∈ closedBall (0 : Freq d) r, ‖u + latticePt d (2 * π) p‖ ≠ 0 := fun u hu =>
    (norm_add_latticePt_pos ((mem_closedBall_zero_iff.1 hu).trans hr) p.2).ne'
  have hl : ContinuousOn (fun u : Freq d => Real.log ‖u + latticePt d (2 * π) p‖) (closedBall 0 r) :=
    ((continuous_id.add continuous_const).norm.continuousOn).log hne
  exact hl.mul (continuousOn_aliasTerm he s hr p)

/-- **`Ψ^{log}` is continuous on `{|u| ≤ r}`**, `r ≤ π`, `s > d`. -/
theorem continuousOn_aliasLog {e : Freq d → ℝ} (he : ContinuousOn e (sphere 0 1)) {s : ℝ}
    (hs : (d : ℝ) < s) {r : ℝ} (hr : r ≤ π) : ContinuousOn (aliasLog e s) (closedBall 0 r) := by
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : Freq d) 1).exists_bound_of_continuousOn he
  obtain ⟨hε, hεs, hds⟩ := eps_bounds hs
  refine continuousOn_tsum (continuousOn_aliasLogTerm he s hr) (summable_majorant hds (M / ((s - d) / 2)))
    fun p u hu => ?_
  rw [Real.norm_eq_abs]
  exact abs_aliasLogTerm_le (fun y hy => by simpa using hM y hy) hε hεs
    ((mem_closedBall_zero_iff.1 hu).trans hr) p

end GaussianLean
