import Mathlib
import Microergodic.Grid.Assumptions
import GaussianLean.Fourier.HomogeneousSymbols

/-!
# Assumption `ass:C` with `C²` direction functions (`AssC2`) and the symbol bounds of the basis
(paper: Assumption `ass:C`: "even functions `e_0, …, e_J ∈ C²(S^{d-1})`" and the bound on
`∂^a_ω{b_j - ∑_i T_{ji} e_i(ω/|ω|)|ω|^{-2β-γ_i}}` for `|a| ≤ 2`; proof of Lemma `lem:smooth`, cutoff)

`AssC` (`Microergodic/Grid/Assumptions.lean`) asks the direction functions `e_i` only to be continuous on the sphere, and it bounds
`iteratedFDeriv` of the remainder without asserting that the derivatives exist. `AssC2` adds the paper's regularity:
* `e_C2`: `ω ↦ e_i(ω/|ω|)` is `C²` on `{ω ≠ 0}` (the formulation of `C²(S^{d-1})` of `JetFamily.CoeffC2`,
  `Microergodic/Theorem1/JetDichotomy.lean`);
* `b_C2`: `b_j` is `C²` on `{|ω| > 1}` (the derivatives `∂^a b_j`, `|a| ≤ 2`, appearing in Assumption `ass:C` exist and
  are continuous there; equivalently, given `e_C2`, the remainder of the expansion is `C²` there).

Main result: `AssC2.exists_split` — for `γ` monotone with `γ_j ≤ γ_{J+1}` and `2β + γ_j ≥ 0`, each basis function splits
as `b_j = g₁ + g₂`, `g₁ ∈ C²` with `|D^k g₁(ω)| ≤ C(1+|ω|)^{-2β-γ_j-k}` (`k = 0, 1, 2`) and `g₂` bounded, measurable,
vanishing for `|ω| > 2` (the input `BasisRegular` of Lemma `lem:smooth`).
-/

open MeasureTheory GaussianLean Metric Filter Topology
open scoped Real

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d J : ℕ}

/-- **Assumption `ass:C` with the paper's `C²` regularity.** -/
structure AssC2 (b : Fin (J + 1) → Freq d → ℝ) (e : Fin (J + 1) → Freq d → ℝ) (β : ℝ)
    (γ : Fin (J + 1) → ℝ) (γR : ℝ) : Prop extends AssC b e β γ γR where
  /-- `e_i ∈ C²(S^{d-1})`, as `ω ↦ e_i(ω/|ω|)` being `C²` on `{ω ≠ 0}` -/
  e_C2 : ∀ j, ContDiffOn ℝ 2 (fun ω => e j (‖ω‖⁻¹ • ω)) (puncture (Freq d))
  /-- the derivatives of `b_j` in Assumption `ass:C` exist and are continuous on `{|ω| > 1}` -/
  b_C2 : ∀ j, ContDiffOn ℝ 2 (b j) {ω : Freq d | 1 < ‖ω‖}

/-! ### Symbol bounds in `iteratedFDeriv` form -/

/-- `g ∈ C²` and `‖D^k g(ω)‖ ≤ K(1+|ω|)^{-s-k}` for `k ≤ 2`. -/
def SymbK (g : Freq d → ℝ) (s : ℝ) : Prop :=
  ContDiff ℝ 2 g ∧ ∀ k ≤ 2, ∃ K, ∀ ω, ‖iteratedFDeriv ℝ k g ω‖ ≤ K * (1 + ‖ω‖) ^ (-(s + k))

namespace SymbK

lemma zero (s : ℝ) : SymbK (fun _ : Freq d => (0 : ℝ)) s := by
  refine ⟨contDiff_const, fun k _ => ⟨0, fun ω => ?_⟩⟩
  have : iteratedFDeriv ℝ k (fun _ : Freq d => (0 : ℝ)) ω = 0 := by
    have h := iteratedFDeriv_zero (𝕜 := ℝ) (E := Freq d) (F := ℝ) (n := k)
    exact congrFun h ω
  rw [this, norm_zero, zero_mul]

lemma add {g h : Freq d → ℝ} {s : ℝ} (hg : SymbK g s) (hh : SymbK h s) : SymbK (fun ω => g ω + h ω) s := by
  refine ⟨hg.1.add hh.1, fun k hk => ?_⟩
  obtain ⟨K₁, h₁⟩ := hg.2 k hk
  obtain ⟨K₂, h₂⟩ := hh.2 k hk
  refine ⟨K₁ + K₂, fun ω => ?_⟩
  have hk' : ((k : ℕ) : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hk
  have e : iteratedFDeriv ℝ k (fun ω => g ω + h ω) ω = iteratedFDeriv ℝ k g ω + iteratedFDeriv ℝ k h ω :=
    iteratedFDeriv_add_apply ((hg.1.of_le hk').contDiffAt) ((hh.1.of_le hk').contDiffAt)
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have := add_le_add (h₁ ω) (h₂ ω)
  linarith

lemma const_mul {g : Freq d → ℝ} {s : ℝ} (hg : SymbK g s) (c : ℝ) : SymbK (fun ω => c * g ω) s := by
  refine ⟨contDiff_const.mul hg.1, fun k hk => ?_⟩
  obtain ⟨K, hK⟩ := hg.2 k hk
  refine ⟨|c| * K, fun ω => ?_⟩
  have hk' : ((k : ℕ) : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hk
  have e : iteratedFDeriv ℝ k (fun ω => c * g ω) ω = c • iteratedFDeriv ℝ k g ω := by
    exact iteratedFDeriv_const_smul_apply' (𝕜 := ℝ) (a := c) (f := g) (x := ω) (i := k)
      ((hg.1.of_le hk').contDiffAt)
  rw [e, norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hK ω) (abs_nonneg c)

lemma mono {g : Freq d → ℝ} {s s' : ℝ} (hg : SymbK g s) (hs : s' ≤ s) : SymbK g s' := by
  refine ⟨hg.1, fun k hk => ?_⟩
  obtain ⟨K, hK⟩ := hg.2 k hk
  refine ⟨|K|, fun ω => (hK ω).trans ?_⟩
  have h1 : 1 ≤ 1 + ‖ω‖ := by linarith [norm_nonneg ω]
  exact mul_le_mul (le_abs_self K) (Real.rpow_le_rpow_of_exponent_le h1 (by linarith))
    (Real.rpow_nonneg (by positivity) _) (abs_nonneg K)

lemma sum {ι : Type*} (u : Finset ι) {g : ι → Freq d → ℝ} {s : ℝ} (hg : ∀ i ∈ u, SymbK (g i) s) :
    SymbK (fun ω => ∑ i ∈ u, g i ω) s := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using zero (d := d) s
  | insert i u hi ih =>
    simp only [Finset.sum_insert hi]
    exact add (hg i (Finset.mem_insert_self _ _)) (ih fun j hj => hg j (Finset.mem_insert_of_mem hj))

lemma bdd {g : Freq d → ℝ} {s : ℝ} (hg : SymbK g s) (hs : 0 ≤ s) : ∃ C, ∀ ω, |g ω| ≤ C := by
  obtain ⟨K, hK⟩ := hg.2 0 (by norm_num)
  refine ⟨|K|, fun ω => ?_⟩
  have h := hK ω
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  refine h.trans ((mul_le_mul_of_nonneg_right (le_abs_self K) (Real.rpow_nonneg (by positivity) _)).trans ?_)
  exact mul_le_of_le_one_right (abs_nonneg K)
    (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by simp; linarith))

lemma fderiv_bound {g : Freq d → ℝ} {s : ℝ} (hg : SymbK g s) :
    ∃ C, ∀ ω, ‖fderiv ℝ g ω‖ ≤ C * (1 + ‖ω‖) ^ (-(s + 1)) := by
  obtain ⟨K, hK⟩ := hg.2 1 (by norm_num)
  exact ⟨K, fun ω => by have := hK ω; rw [norm_iteratedFDeriv_one] at this; simpa using this⟩

lemma fderiv2_bound {g : Freq d → ℝ} {s : ℝ} (hg : SymbK g s) :
    ∃ C, ∀ ω, ‖fderiv ℝ (fderiv ℝ g) ω‖ ≤ C * (1 + ‖ω‖) ^ (-(s + 2)) := by
  obtain ⟨K, hK⟩ := hg.2 2 (by norm_num)
  refine ⟨K, fun ω => ?_⟩
  have := hK ω
  rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at this
  simpa using this

/-- `SymbolBounds` (fderiv form, `Theorem1.LocVarExpansions`) gives `SymbK`. -/
lemma of_symbolBounds {g : Freq d → ℝ} {s : ℝ} (hg : SymbolBounds g s)
    (h0 : ∃ C₀, ∀ ω, |g ω| ≤ C₀ * (1 + ‖ω‖) ^ (-s)) : SymbK g s := by
  obtain ⟨hc, -, ⟨C₁, h₁⟩, ⟨C₂, h₂⟩⟩ := hg
  obtain ⟨C₀, h₀⟩ := h0
  refine ⟨hc, fun k hk => ?_⟩
  interval_cases k
  · exact ⟨C₀, fun ω => by rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]; simpa using h₀ ω⟩
  · exact ⟨C₁, fun ω => by rw [norm_iteratedFDeriv_one]; simpa using h₁ ω⟩
  · refine ⟨C₂, fun ω => ?_⟩
    rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
    simpa using h₂ ω

end SymbK

/-! ### Cutting off a remainder that is a symbol on `{|ω| ≥ 1}` -/

/-- The cutoff `η₁`: smooth, `= 1` on `|ω| ≤ 3/2`, `= 0` on `|ω| ≥ 2`. -/
noncomputable def cutBump (d : ℕ) : ContDiffBump (0 : Freq d) := ⟨3 / 2, 2, by norm_num, by norm_num⟩

/-- `q̃ = (1 - η₁) q`. -/
noncomputable def cutRem (q : Freq d → ℝ) (ω : Freq d) : ℝ := (1 - cutBump d ω) * q ω

lemma cutRem_eq_of_le {q : Freq d → ℝ} {ω : Freq d} (h : 2 ≤ ‖ω‖) : cutRem q ω = q ω := by
  have : cutBump d ω = 0 := (cutBump d).zero_of_le_dist (by rw [dist_zero_right]; exact h)
  simp [cutRem, this]

lemma cutRem_contDiff {q : Freq d → ℝ} (hq : ContDiffOn ℝ 2 q {ω : Freq d | 1 < ‖ω‖}) :
    ContDiff ℝ 2 (cutRem q) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases lt_or_ge ‖x‖ (3 / 2) with hx | hx
  · have hev : cutRem q =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      have : ball (0 : Freq d) (3 / 2) ∈ 𝓝 x := isOpen_ball.mem_nhds (by simpa using hx)
      refine Filter.mem_of_superset this fun y hy => ?_
      have : cutBump d y = 1 := (cutBump d).one_of_mem_closedBall (ball_subset_closedBall hy)
      simp [cutRem, this]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hopen : IsOpen {ω : Freq d | 1 < ‖ω‖} := isOpen_lt continuous_const continuous_norm
    exact (contDiffAt_const.sub (cutBump d).contDiff.contDiffAt).mul
      (hq.contDiffAt (hopen.mem_nhds (show 1 < ‖x‖ by linarith)))

/-- Weighted bound with a threshold `R ≥ 1`. -/
theorem weight_bound_of_continuous_R {G : Freq d → ℝ} (hG : Continuous G) {s K R : ℝ} (hs : 0 ≤ s)
    (hR : 1 ≤ R) (hK : ∀ ω : Freq d, R < ‖ω‖ → G ω ≤ K * ‖ω‖ ^ (-s)) :
    ∃ C : ℝ, ∀ ω : Freq d, G ω ≤ C * (1 + ‖ω‖) ^ (-s) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Freq d) R).exists_bound_of_continuousOn hG.continuousOn
  refine weight_bound_of_continuous hG hs (K := |K| + |M| * R ^ s) fun ω hω => ?_
  have h0 : 0 < ‖ω‖ := by linarith
  have hp : 0 ≤ ‖ω‖ ^ (-s) := Real.rpow_nonneg h0.le _
  rcases lt_or_ge R ‖ω‖ with h | h
  · have := mul_nonneg (mul_nonneg (abs_nonneg M) (Real.rpow_nonneg (by linarith : (0:ℝ) ≤ R) s)) hp
    calc G ω ≤ K * ‖ω‖ ^ (-s) := hK ω h
      _ ≤ |K| * ‖ω‖ ^ (-s) := mul_le_mul_of_nonneg_right (le_abs_self K) hp
      _ ≤ _ := by rw [add_mul]; linarith
  · have hb : G ω ≤ |M| := by
      have := hM ω (by simpa using h); rw [Real.norm_eq_abs] at this
      exact (le_abs_self _).trans (this.trans (le_abs_self M))
    have h1 : 1 ≤ R ^ s * ‖ω‖ ^ (-s) := by
      rw [Real.rpow_neg h0.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos h0 s), one_mul]
      exact Real.rpow_le_rpow h0.le h hs
    have := mul_nonneg (abs_nonneg K) hp
    calc G ω ≤ |M| := hb
      _ ≤ |M| * (R ^ s * ‖ω‖ ^ (-s)) := le_mul_of_one_le_right (abs_nonneg M) h1
      _ ≤ _ := by rw [add_mul]; nlinarith

/-- **Symbol bounds of the cut-off remainder.** If `q` is `C²` on `{|ω| > 1}` and
`‖D^k q(ω)‖ ≤ C|ω|^{-s-k}` for `|ω| ≥ 1`, `k ≤ 2`, then `(1 - η₁) q` has symbol bounds of order `s`. -/
theorem symbK_cutRem {q : Freq d → ℝ} {s C : ℝ} (hs : 0 ≤ s)
    (hq : ContDiffOn ℝ 2 q {ω : Freq d | 1 < ‖ω‖})
    (hb : ∀ k ≤ 2, ∀ ω : Freq d, 1 ≤ ‖ω‖ → ‖iteratedFDeriv ℝ k q ω‖ ≤ C * ‖ω‖ ^ (-s - k)) :
    SymbK (cutRem q) s := by
  have hc := cutRem_contDiff hq
  refine ⟨hc, fun k hk => ?_⟩
  have hk' : ((k : ℕ) : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hk
  have hcont : Continuous fun ω => ‖iteratedFDeriv ℝ k (cutRem q) ω‖ :=
    (hc.continuous_iteratedFDeriv hk').norm
  have hopen : IsOpen {ω : Freq d | 2 < ‖ω‖} := isOpen_lt continuous_const continuous_norm
  obtain ⟨K, hK⟩ := weight_bound_of_continuous_R hcont (s := s + k) (K := C) (R := 2)
    (by positivity) (by norm_num) fun ω hω => by
      have hev : cutRem q =ᶠ[𝓝 ω] q :=
        Filter.mem_of_superset (hopen.mem_nhds hω) fun y (hy : 2 < ‖y‖) => cutRem_eq_of_le hy.le
      have := (hev.iteratedFDeriv ℝ k).self_of_nhds
      show ‖iteratedFDeriv ℝ k (cutRem q) ω‖ ≤ _
      rw [this, show -(s + k) = -s - k by ring]
      exact hb k hk ω (by linarith)
  exact ⟨K, hK⟩

/-! ### The split of the basis -/

/-- The direction function as a `0`-homogeneous function on `ℝ^d`. -/
noncomputable def eHom (e : Freq d → ℝ) (ω : Freq d) : ℝ := e (‖ω‖⁻¹ • ω)

lemma eHom_smul (e : Freq d → ℝ) {t : ℝ} (ht : 0 < t) (x : Freq d) : eHom e (t • x) = eHom e x := by
  unfold eHom
  congr 1
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, smul_smul]
  rcases eq_or_ne x 0 with hx | hx
  · simp [hx]
  · congr 1; field_simp

lemma jetTerm_eq_homogTerm (e : Freq d → ℝ) (s : ℝ) : jetTerm e s = homogTerm (eHom e) s := rfl

namespace AssC2

variable {b e : Fin (J + 1) → Freq d → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}
  (H : AssC2 b e β γ γR)
include H

/-- **The split of the basis** (proof of Lemma `lem:smooth`, cutoff): `b_j = g₁ + g₂` with `g₁` a symbol of order
`2β + γ_j` (`k = 0, 1, 2`) and `g₂` bounded, measurable, vanishing for `|ω| > 2`. -/
theorem exists_split (hmono : Monotone γ) (hγR : ∀ j, γ j ≤ γR) (hs : ∀ j, 0 ≤ 2 * β + γ j) (j : Fin (J + 1)) :
    ∃ g₁ g₂ : Freq d → ℝ, b j = g₁ + g₂ ∧ SymbK g₁ (2 * β + γ j) ∧
      Measurable g₂ ∧ (∃ B, ∀ ω, |g₂ ω| ≤ B) ∧ (∀ ω, 2 < ‖ω‖ → g₂ ω = 0) := by
  obtain ⟨T, C, hT1, hT0, hexp⟩ := H.expansion
  set q : Freq d → ℝ := fun ω => b j ω - ∑ i, T j i * jetTerm (e i) (2 * β + γ i) ω with hq
  have hsR : 0 ≤ 2 * β + γR := by linarith [hs j, hγR j]
  -- the remainder is `C²` on `{|ω| > 1}`
  have hqC : ContDiffOn ℝ 2 q {ω : Freq d | 1 < ‖ω‖} := by
    have hsub : {ω : Freq d | 1 < ‖ω‖} ⊆ puncture (Freq d) := fun ω (hω : 1 < ‖ω‖) h => by
      rw [h, norm_zero] at hω; linarith
    refine (H.b_C2 j).sub (ContDiffOn.sum fun i _ => contDiffOn_const.mul ?_)
    rw [jetTerm_eq_homogTerm]
    exact (homog_term_contDiffOn (H.e_C2 i)).mono hsub
  have hq_symb : SymbK (cutRem q) (2 * β + γR) :=
    symbK_cutRem hsR hqC fun k hk ω hω => by
      have := hexp j k hk ω hω
      simpa [hq] using this
  -- the cut-off jet terms
  have hp : ∀ i, SymbK (cutoffTerm (eHom (e i)) (2 * β + γ i)) (2 * β + γ i) ∧
      ∀ ω : Freq d, 1 / 2 < ‖ω‖ → cutoffTerm (eHom (e i)) (2 * β + γ i) ω = jetTerm (e i) (2 * β + γ i) ω := by
    intro i
    obtain ⟨h1, h2, h3⟩ := symbolBounds_cutoffTerm (g := eHom (e i)) (a := 2 * β + γ i)
      (fun t ht x => eHom_smul (e i) ht x) (H.e_C2 i) (hs i)
    exact ⟨SymbK.of_symbolBounds h1 h2, fun ω hω => h3 ω hω⟩
  set g₁ : Freq d → ℝ := fun ω => cutRem q ω +
    ∑ i, T j i * cutoffTerm (eHom (e i)) (2 * β + γ i) ω with hg₁
  have hg₁s : SymbK g₁ (2 * β + γ j) := by
    refine (hq_symb.mono (by linarith [hγR j])).add (SymbK.sum _ fun i _ => ?_)
    by_cases hij : i < j
    · have : (fun ω => T j i * cutoffTerm (eHom (e i)) (2 * β + γ i) ω) = fun _ => (0 : ℝ) := by
        funext ω; rw [hT0 i j hij, zero_mul]
      rw [this]; exact SymbK.zero _
    · exact ((hp i).1.mono (by linarith [hmono (not_lt.1 hij)])).const_mul _
  refine ⟨g₁, fun ω => b j ω - g₁ ω, by funext ω; simp, hg₁s, ?_, ?_, ?_⟩
  · exact (H.meas j).sub hg₁s.1.continuous.measurable
  · obtain ⟨M, hM⟩ := H.bdd
    obtain ⟨C₁, hC₁⟩ := hg₁s.bdd (hs j)
    exact ⟨M + C₁, fun ω => (abs_sub _ _).trans (add_le_add (hM j ω) (hC₁ ω))⟩
  · intro ω hω
    simp only [hg₁, cutRem_eq_of_le hω.le, hq]
    have : ∀ i, cutoffTerm (eHom (e i)) (2 * β + γ i) ω = jetTerm (e i) (2 * β + γ i) ω :=
      fun i => (hp i).2 ω (by linarith)
    simp only [this]; ring

end AssC2

end Microergodic
