import Mathlib
import GaussianLean.Fourier.AliasedSymbols

/-!
# Lemma `lem:alias` on the paper's full range `h ≤ (2-c')π`
(paper: Lemma `lem:alias`)

`lem_alias_full` (below, now a corollary) assumes `2h ≤ (2-c')π`, because termwise differentiation was done on an open ball
around `U_h` on which *every* shifted term stays in `{|ξ| ≥ 1}`. At the extreme `h = (2-c')π`, `|ω| = c'π/h`,
some shifted points `ω + 2πp/h` (`|p| = 1`) have norm exactly `1`, so no such ball exists. The restriction is
not genuinely needed: here the finitely many near shifts `p ∈ {-1,0,1}^d` are split off. Each of them is
differentiable at `ω` (its shifted point has norm `≥ 1`); the remaining shifts (`|p| ≥ 2`) stay in
`{|ξ| ≥ 1}` on the larger ball `|y| < ((c'+2)/2)π/h`, with a summable uniform derivative majorant, so Mathlib's
`hasFDerivAt_tsum_of_isPreconnected` applies to them.
* `hasFDerivAt_aliasTail_full`: termwise differentiation for `h ≤ (2-c')π`, `|ω| ≤ c'π/h`;
* `lem_alias_paper_range`: `lem_alias_full` with `h ≤ (2-c')π` and the separation constant `κ = (2-c')π`
  (the paper's `|ω + 2πp/h| ≥ (2-c')π|p|/h`).
-/

open Real Filter Topology Metric

noncomputable section

namespace GaussianLean

variable {d : ℕ}

/-- The near shifts `p ∈ {-1,0,1}^d`. -/
def nearP (d : ℕ) : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-1 : ℤ) 1

lemma zero_mem_nearP : (0 : Fin d → ℤ) ∈ nearP d := by simp [nearP]

lemma two_le_norm_of_not_mem_nearP {p : Fin d → ℤ} (hp : p ∉ nearP d) : 2 ≤ ‖latticePt d 1 p‖ := by
  simp only [nearP, Fintype.mem_piFinset, not_forall, Finset.mem_Icc] at hp
  obtain ⟨i, hi⟩ := hp
  have h1 : (2 : ℝ) ≤ |(p i : ℝ)| := by
    have : (2 : ℤ) ≤ |p i| := by rw [le_abs]; omega
    exact_mod_cast this
  calc (2 : ℝ) ≤ |(p i : ℝ)| := h1
    _ = |latticePt d 1 p i| := by simp [latticePt]
    _ ≤ ‖latticePt d 1 p‖ := abs_apply_le_norm _ i

/-- Far shifts on the larger ball: `|y + 2πp/h| ≥ κ|p|/h ≥ 1`, `κ = (2-c')π/2`. -/
lemma far_sep {c' h : ℝ} (hc' : c' < 2) (hh : 0 < h) (hh2 : h ≤ (2 - c') * π) {y : Freq d}
    (hy : ‖y‖ ≤ (c' + 2) / 2 * π / h) {p : Fin d → ℤ} (hp : p ∉ nearP d) :
    (2 - c') * π / 2 / h * ‖latticePt d 1 p‖ ≤ ‖y + latticePt d (2 * π / h) p‖ ∧
      1 ≤ (2 - c') * π / 2 / h * ‖latticePt d 1 p‖ := by
  have hp0 : p ≠ 0 := fun h0 => hp (h0 ▸ zero_mem_nearP)
  have hs := sep_ball hh hy hp0
  have h2 := two_le_norm_of_not_mem_nearP hp
  have hκ : 0 < (2 - c') * π := mul_pos (by linarith) pi_pos
  refine ⟨le_of_eq_of_le (by ring) hs, ?_⟩
  rw [div_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul]
  nlinarith

lemma far_bound {E : Type*} [NormedAddCommGroup E] {ψ : Freq d → E} {r C c' h : ℝ} (hr : 0 ≤ r)
    (hC : 0 ≤ C) (hψ : ∀ ξ, 1 ≤ ‖ξ‖ → ‖ψ ξ‖ ≤ C * ‖ξ‖ ^ (-r)) (hc' : c' < 2) (hh : 0 < h)
    (hh2 : h ≤ (2 - c') * π) {y : Freq d} (hy : ‖y‖ ≤ (c' + 2) / 2 * π / h) (p : Fin d → ℤ) :
    ‖(if p ∈ nearP d then (0 : E) else ψ (y + latticePt d (2 * π / h) p))‖ ≤
      C * ((2 - c') * π / 2 / h) ^ (-r) * ‖latticePt d 1 p‖ ^ (-r) := by
  by_cases hp : p ∈ nearP d
  · simp only [hp, if_true, norm_zero]; positivity
  · simp only [hp, if_false]
    obtain ⟨h1, h2⟩ := far_sep hc' hh hh2 hy hp
    have hX : 0 < (2 - c') * π / 2 / h * ‖latticePt d 1 p‖ := lt_of_lt_of_le one_pos h2
    refine (hψ _ (h2.trans h1)).trans ?_
    rw [mul_assoc, ← Real.mul_rpow (by positivity) (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hX h1 (by linarith)) hC

lemma far_summable {E : Type*} [NormedAddCommGroup E] {ψ : Freq d → E} {r C c' h : ℝ} (hr : (d : ℝ) < r)
    (hC : 0 ≤ C) (hψ : ∀ ξ, 1 ≤ ‖ξ‖ → ‖ψ ξ‖ ≤ C * ‖ξ‖ ^ (-r)) (hc' : c' < 2) (hh : 0 < h)
    (hh2 : h ≤ (2 - c') * π) {y : Freq d} (hy : ‖y‖ ≤ (c' + 2) / 2 * π / h) :
    Summable fun p => ‖(if p ∈ nearP d then (0 : E) else ψ (y + latticePt d (2 * π / h) p))‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (far_bound ((Nat.cast_nonneg d).trans hr.le) hC hψ hc' hh hh2 hy)
    ((summable_lattice_rpow_all one_pos (by linarith)).mul_left _)

lemma ite_nearP_filt {E : Type*} [Zero E] (ψ : Freq d → E) (h : ℝ) (y : Freq d) (p : Fin d → ℤ) :
    (if p ∈ nearP d then (0 : E) else (if p = 0 then (0 : E) else ψ (y + latticePt d (2 * π / h) p))) =
      if p ∈ nearP d then 0 else ψ (y + latticePt d (2 * π / h) p) := by
  by_cases hp : p ∈ nearP d
  · simp [hp]
  · have hp0 : p ≠ 0 := fun h0 => hp (h0 ▸ zero_mem_nearP)
    simp [hp, hp0]

/-- Splitting off a finite set of indices. -/
lemma tsum_split_finset {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {ι : Type*} [DecidableEq ι]
    (T : ι → E) (F : Finset ι) (hT : Summable fun p => if p ∈ F then (0 : E) else T p) :
    ∑' p, T p = ∑ p ∈ F, T p + ∑' p, (if p ∈ F then (0 : E) else T p) := by
  have hA : Summable fun p => if p ∈ F then T p else (0 : E) :=
    summable_of_ne_finset_zero (s := F) fun p hp => if_neg hp
  have hsplit : T = fun p => (if p ∈ F then T p else 0) + (if p ∈ F then (0 : E) else T p) := by
    funext p; split_ifs <;> simp
  conv_lhs => rw [hsplit]
  rw [hA.tsum_add hT, tsum_eq_sum (s := F) fun p hp => if_neg hp]
  congr 1
  exact Finset.sum_congr rfl fun p hp => if_pos hp

/-- **Termwise differentiation of the alias tail on the paper's range** `h ≤ (2-c')π`, `|ω| ≤ c'π/h`;
also the tail converges absolutely near `ω`. -/
theorem hasFDerivAt_aliasTail_full {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {φ : Freq d → E} {φ' : Freq d → (Freq d →L[ℝ] E)} {t C c' h : ℝ} (ht : (d : ℝ) < t) (hC : 0 ≤ C)
    (hφ : ∀ ξ, 1 ≤ ‖ξ‖ → ‖φ ξ‖ ≤ C * ‖ξ‖ ^ (-t))
    (hφd : ∀ ξ, 1 ≤ ‖ξ‖ → HasFDerivAt φ (φ' ξ) ξ)
    (hφ' : ∀ ξ, 1 ≤ ‖ξ‖ → ‖φ' ξ‖ ≤ C * ‖ξ‖ ^ (-(t + 1)))
    (hc' : c' < 2) (hh : 0 < h) (hh2 : h ≤ (2 - c') * π) {ω : Freq d} (hω : ‖ω‖ ≤ c' * π / h) :
    HasFDerivAt (aliasTail φ h) (aliasTail φ' h ω) ω ∧
      ∀ᶠ y in 𝓝 ω, Summable (fun p => ‖if p = 0 then (0 : E) else φ (y + latticePt d (2 * π / h) p)‖) := by
  classical
  have : CompleteSpace (Freq d →L[ℝ] E) := inferInstance
  set ρ := (c' + 2) / 2 * π / h
  set s := ball (0 : Freq d) ρ
  have hmem : ∀ y ∈ s, ‖y‖ ≤ ρ := fun y hy => (mem_ball_zero_iff.1 hy).le
  have hωs : ω ∈ s := by
    refine mem_ball_zero_iff.2 (lt_of_le_of_lt hω ?_)
    apply div_lt_div_of_pos_right _ hh; nlinarith [pi_pos]
  have hφ'' : ∀ ξ, 1 ≤ ‖ξ‖ → ‖φ' ξ‖ ≤ C * ‖ξ‖ ^ (-(t + 1)) := hφ'
  -- the far part
  set f : (Fin d → ℤ) → Freq d → E := fun p y => if p ∈ nearP d then 0 else φ (y + latticePt d (2 * π / h) p)
  set f' : (Fin d → ℤ) → Freq d → (Freq d →L[ℝ] E) := fun p y => if p ∈ nearP d then 0 else φ' (y + latticePt d (2 * π / h) p)
  set u : (Fin d → ℤ) → ℝ := fun p => C * ((2 - c') * π / 2 / h) ^ (-(t + 1)) * ‖latticePt d 1 p‖ ^ (-(t + 1))
  have hu : Summable u := (summable_lattice_rpow_all one_pos (by linarith)).mul_left _
  have hf : ∀ p y, y ∈ s → HasFDerivAt (f p) (f' p y) y := by
    intro p y hy
    by_cases hp : p ∈ nearP d
    · simp only [f, f', hp, if_true]; exact hasFDerivAt_const _ _
    · simp only [f, f', hp, if_false]
      obtain ⟨h1, h2⟩ := far_sep hc' hh hh2 (hmem y hy) hp
      have := (hφd _ (h2.trans h1)).comp y ((hasFDerivAt_id y).add_const (latticePt d (2 * π / h) p))
      simpa [Function.comp_def] using this
  have hf' : ∀ p y, y ∈ s → ‖f' p y‖ ≤ u p := fun p y hy =>
    far_bound (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]) hC hφ'' hc' hh hh2 (hmem y hy) p
  have hfs : ∀ y ∈ s, Summable fun p => ‖f p y‖ := fun y hy =>
    far_summable ht hC hφ hc' hh hh2 (hmem y hy)
  have hf's : Summable fun p => ‖f' p ω‖ :=
    far_summable (r := t + 1) (by linarith) hC hφ'' hc' hh hh2 (hmem ω hωs)
  have key := hasFDerivAt_tsum_of_isPreconnected (𝕜 := ℝ) (f := f) (f' := f')
    hu isOpen_ball (convex_ball _ _).isPreconnected hf hf' hωs (hfs ω hωs).of_norm hωs
  -- the near part
  have hnear : HasFDerivAt (fun y => ∑ p ∈ nearP d, (if p = 0 then (0 : E) else φ (y + latticePt d (2 * π / h) p)))
      (∑ p ∈ nearP d, (if p = 0 then (0 : Freq d →L[ℝ] E) else φ' (ω + latticePt d (2 * π / h) p))) ω := by
    refine HasFDerivAt.fun_sum fun p _ => ?_
    by_cases hp : p = 0
    · simp only [hp, if_true]; exact hasFDerivAt_const _ _
    · simp only [hp, if_false]
      obtain ⟨h1, h2⟩ := sl_shift_ge hc' hh hh2 hω hp
      have := (hφd _ (h2.trans h1)).comp ω ((hasFDerivAt_id ω).add_const (latticePt d (2 * π / h) p))
      simpa [Function.comp_def] using this
  -- the splitting identities
  have hsplitφ : ∀ y ∈ s, aliasTail φ h y =
      ∑ p ∈ nearP d, (if p = 0 then (0 : E) else φ (y + latticePt d (2 * π / h) p)) + ∑' p, f p y := by
    intro y hy
    unfold aliasTail
    rw [tsum_split_finset _ (nearP d)
      ((hfs y hy).of_norm.congr fun p => (ite_nearP_filt φ h y p).symm)]
    congr 1; exact tsum_congr fun p => ite_nearP_filt φ h y p
  have hsplitφ' : aliasTail φ' h ω =
      ∑ p ∈ nearP d, (if p = 0 then (0 : Freq d →L[ℝ] E) else φ' (ω + latticePt d (2 * π / h) p)) + ∑' p, f' p ω := by
    unfold aliasTail
    rw [tsum_split_finset _ (nearP d)
      (hf's.of_norm.congr fun p => (ite_nearP_filt φ' h ω p).symm)]
    congr 1; exact tsum_congr fun p => ite_nearP_filt φ' h ω p
  have hev : aliasTail φ h =ᶠ[𝓝 ω]
      fun y => ∑ p ∈ nearP d, (if p = 0 then (0 : E) else φ (y + latticePt d (2 * π / h) p)) + ∑' p, f p y := by
    filter_upwards [isOpen_ball.mem_nhds hωs] with y hy
    exact hsplitφ y hy
  refine ⟨?_, ?_⟩
  · rw [hsplitφ']
    exact (hnear.add key).congr_of_eventuallyEq hev
  · filter_upwards [isOpen_ball.mem_nhds hωs] with y hy
    have hA : Summable fun p => ‖if p ∈ nearP d then (if p = 0 then (0 : E) else φ (y + latticePt d (2 * π / h) p)) else 0‖ :=
      summable_of_ne_finset_zero (s := nearP d) fun p hp => by simp [hp]
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) (hA.add (hfs y hy))
    by_cases hp : p ∈ nearP d
    · simp only [f, hp, if_true, norm_zero, add_zero]; exact le_rfl
    · simp only [f, hp, if_false, norm_zero, zero_add]
      have hp0 : p ≠ 0 := fun h0 => hp (h0 ▸ zero_mem_nearP)
      simp [hp0]

/-- **Lemma `lem:alias` (Aliased symbols), decomposition and derivative bounds.**
`g1 = Dg`, `g2 = D²g` on `{|ξ| ≥ 1}`. With `κ = (2-c')π`, on `U_h = {‖ω‖ ≤ c'π/h}`, `h ≤ (2-c')π` (the paper's range):
`g_h = g + g̃_h`, `‖D^j g̃_h(ω)‖ ≤ Cκ^{-(s+j)}ζ(s+j) h^{s+j}`, and, for `1 ≤ ‖ω‖`,
`‖D^j g_h(ω)‖ ≤ (C + Cκ^{-(s+j)}ζ(s+j)(c'π)^{s+j}) ‖ω‖^{-(s+j)}` (`j = 0, 1, 2`). -/
theorem lem_alias_paper_range {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : Freq d → E} {g1 : Freq d → (Freq d →L[ℝ] E)} {g2 : Freq d → (Freq d →L[ℝ] Freq d →L[ℝ] E)}
    {s C c' h : ℝ} (hs : (d : ℝ) < s) (hC : 0 ≤ C)
    (hg : ∀ ξ, 1 ≤ ‖ξ‖ → ‖g ξ‖ ≤ C * ‖ξ‖ ^ (-s))
    (hg1d : ∀ ξ, 1 ≤ ‖ξ‖ → HasFDerivAt g (g1 ξ) ξ) (hg1 : ∀ ξ, 1 ≤ ‖ξ‖ → ‖g1 ξ‖ ≤ C * ‖ξ‖ ^ (-(s + 1)))
    (hg2d : ∀ ξ, 1 ≤ ‖ξ‖ → HasFDerivAt g1 (g2 ξ) ξ) (hg2 : ∀ ξ, 1 ≤ ‖ξ‖ → ‖g2 ξ‖ ≤ C * ‖ξ‖ ^ (-(s + 2)))
    (hc' : c' < 2) (hh : 0 < h) (hh2 : h ≤ (2 - c') * π) {ω : Freq d} (hω : ‖ω‖ ≤ c' * π / h) :
    let κ := (2 - c') * π
    -- the decomposition and the three bounds on the aliased part
    ∑' p, g (ω + latticePt d (2 * π / h) p) = g ω + aliasTail g h ω ∧
    ‖aliasTail g h ω‖ ≤ C * κ ^ (-s) * latticeZeta d s * h ^ s ∧
    (HasFDerivAt (aliasTail g h) (aliasTail g1 h ω) ω ∧
      ‖aliasTail g1 h ω‖ ≤ C * κ ^ (-(s + 1)) * latticeZeta d (s + 1) * h ^ (s + 1)) ∧
    (HasFDerivAt (aliasTail g1 h) (aliasTail g2 h ω) ω ∧
      ‖aliasTail g2 h ω‖ ≤ C * κ ^ (-(s + 2)) * latticeZeta d (s + 2) * h ^ (s + 2)) ∧
    -- in particular: the symbol bounds of `g_h` for `1 ≤ ‖ω‖`
    (1 ≤ ‖ω‖ →
      ‖∑' p, g (ω + latticePt d (2 * π / h) p)‖ ≤
        (C + C * κ ^ (-s) * latticeZeta d s * (c' * π) ^ s) * ‖ω‖ ^ (-s) ∧
      HasFDerivAt (fun y => ∑' p, g (y + latticePt d (2 * π / h) p)) (g1 ω + aliasTail g1 h ω) ω ∧
      ‖g1 ω + aliasTail g1 h ω‖ ≤
        (C + C * κ ^ (-(s + 1)) * latticeZeta d (s + 1) * (c' * π) ^ (s + 1)) * ‖ω‖ ^ (-(s + 1)) ∧
      HasFDerivAt (fun y => g1 y + aliasTail g1 h y) (g2 ω + aliasTail g2 h ω) ω ∧
      ‖g2 ω + aliasTail g2 h ω‖ ≤
        (C + C * κ ^ (-(s + 2)) * latticeZeta d (s + 2) * (c' * π) ^ (s + 2)) * ‖ω‖ ^ (-(s + 2))) := by
  intro κ
  have : CompleteSpace (Freq d →L[ℝ] E) := inferInstance
  have : CompleteSpace (Freq d →L[ℝ] Freq d →L[ℝ] E) := inferInstance
  have hκ : 0 < κ := mul_pos (by linarith) pi_pos
  have hs0 : 0 ≤ s := (Nat.cast_nonneg d).trans hs.le
  have hsep : ∀ p, p ≠ 0 → κ * ‖latticePt d 1 p‖ / h ≤ ‖ω + latticePt d (2 * π / h) p‖ :=
    fun p hp => sep_ball hh hω hp
  have hCg1 : ∀ ξ, 1 ≤ ‖ξ‖ → ‖g1 ξ‖ ≤ C * ‖ξ‖ ^ (-(s + 1)) := hg1
  have T0 := alias_tail_le hs hC hg hκ hh hh2 ω hsep
  have T1 := alias_tail_le (E := Freq d →L[ℝ] E) (t := s + 1) (by linarith) hC hg1 hκ hh hh2 ω hsep
  have T2 := alias_tail_le (E := Freq d →L[ℝ] Freq d →L[ℝ] E) (t := s + 2) (by linarith) hC hg2 hκ hh hh2 ω hsep
  have hsplit := periodization_split g h ω T0.1
  have F1 := hasFDerivAt_aliasTail_full hs hC hg hg1d (by simpa using hg1) hc' hh hh2 hω
  have D1 : HasFDerivAt (aliasTail g h) (aliasTail g1 h ω) ω := F1.1
  have D2 : HasFDerivAt (aliasTail g1 h) (aliasTail g2 h ω) ω :=
    (hasFDerivAt_aliasTail_full (t := s + 1) (by linarith) hC hg1 hg2d
      (fun ξ hξ => by have := hg2 ξ hξ; rwa [show s + 2 = s + 1 + 1 by ring] at this) hc' hh hh2 hω).1
  refine ⟨hsplit, T0.2, ⟨D1, T1.2⟩, ⟨D2, T2.2⟩, fun hω1' => ?_⟩
  have hx : 0 < ‖ω‖ := lt_of_lt_of_le one_pos hω1'
  have hZ : ∀ t, 0 ≤ latticeZeta d t := fun t => tsum_nonneg fun p => Real.rpow_nonneg (norm_nonneg _) _
  have hcomb : ∀ (t : ℝ) (A B : ℝ), 0 ≤ t → A ≤ C * ‖ω‖ ^ (-t) → B ≤ C * κ ^ (-t) * latticeZeta d t * h ^ t →
      A + B ≤ (C + C * κ ^ (-t) * latticeZeta d t * (c' * π) ^ t) * ‖ω‖ ^ (-t) := by
    intro t A B ht hA hB
    have hK : 0 ≤ C * κ ^ (-t) * latticeZeta d t := mul_nonneg (mul_nonneg hC (by positivity)) (hZ t)
    have := mul_le_mul_of_nonneg_left (sl_h_rpow_le hh hx hω ht) hK
    nlinarith
  have hev : (fun y => ∑' p, g (y + latticePt d (2 * π / h) p)) =ᶠ[𝓝 ω] fun y => g y + aliasTail g h y := by
    filter_upwards [F1.2] with y hy
    exact periodization_split g h y hy
  refine ⟨?_, ((hg1d ω hω1').add D1).congr_of_eventuallyEq hev, ?_, (hg2d ω hω1').add D2, ?_⟩
  · rw [hsplit]
    exact (norm_add_le _ _).trans (hcomb s _ _ hs0 (hg ω hω1') T0.2)
  · exact (norm_add_le _ _).trans (hcomb (s + 1) ‖g1 ω‖ ‖aliasTail g1 h ω‖ (by linarith) (hg1 ω hω1') T1.2)
  · exact (norm_add_le (g2 ω) (aliasTail g2 h ω)).trans (hcomb (s + 2) ‖g2 ω‖ ‖aliasTail g2 h ω‖ (by linarith) (hg2 ω hω1') T2.2)

end GaussianLean
