import Mathlib
import GaussianLean.Fourier.HomogeneousDyadic

/-!
# Lemma `lem:homog` (Homogeneous symbol estimate), with the dyadic decomposition constructed
(paper: Section `app:families`, Lemma `lem:homog` and its proof)

The paper: let `g` be supported in `{|x| ≤ 1/2}`, smooth on `{x ≠ 0}`, with `|∂^a g(x)| ≤ C|x|^{s-|a|}` for
`|a| ≤ L = d + ⌈s⌉ + 4`, `s > -d`. Then `|∂^b ĝ(ω)| ≤ C'|ω|^{-d-s-|b|}` for `|ω| ≥ 1`, `|b| ≤ 2`.
The proof: `ψ` smooth in `{1/2 ≤ |x| ≤ 2}` with `∑_q ψ(2^q x) = 1`; `g = ∑_{q ≥ 0} g ψ(2^q ·)`,
`gψ(2^q ·) = 2^{-qs} G_q(2^q ·)` with `G_q` supported in the annulus and uniformly bounded derivatives; then the
summation of `Fourier.HomogeneousDyadic`.

`lem_homog_paper` constructs what `lem_homog_of_decomposition` (`Fourier.HomogeneousDyadic`) assumed:
* the partition of unity: `ψ(x) = φ(x) - φ(2x)` with `φ` a `ContDiffBump` (`= 1` on `|x| ≤ 1`, `= 0` on `|x| ≥ 2`);
  the series `∑_q ψ(2^q x)` telescopes and has finitely many nonzero terms, so `∑_q ψ(2^q x) g(x) = g(x)` for
  `x ≠ 0` (`a.e.`);
* `G_q(y) = ψ(y) 2^{qs} g(2^{-q} y)`, and the Leibniz bound (`norm_iteratedFDerivWithin_smul_le` on `{y ≠ 0}`)
  with the chain rule for the dilation: `‖D^i G_q(y)‖ ≤ K 1{|y| ≤ 2}` uniformly in `q`, since
  `2^{qs}2^{-qm}|2^{-q}y|^{s-m} = |y|^{s-m} ≤ 2^{|s|+L}` on the annulus.
Differences in form: `ĝ` is Mathlib's `𝓕 g(ω) = ∫ e^{-2πi⟨x,ω⟩} g(x) dx` (the paper's `∫ e^{iω·x} g` is
`𝓕 g(-ω/2π)`, so the bound transfers with the constant `(2π)^{s+d}`); derivatives are `iteratedFDeriv` norms,
required for orders `i ≤ L` with any natural `L > s + d` (the paper's `L = d + ⌈s⌉ + 4` qualifies); `g` is
`ContDiffOn ℝ L` on `{x ≠ 0}` (not `C^∞`). Only the case `b = 0` is proved: the paper's reduction of `|b| ≤ 2` to
`b = 0` (differentiating under `𝓕` and checking that `(-ix)^b g` satisfies the hypotheses with `s + |b|`) is not
formalized.
-/

open Real MeasureTheory Finset Metric Filter
open scoped FourierTransform Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace GaussianLean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The bump `φ`: `1` on `|x| ≤ 1`, `0` on `|x| ≥ 2`. -/
def dyBump : ContDiffBump (0 : V) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The dyadic piece `ψ(x) = φ(x) - φ(2x)`. -/
def dyPsi (x : V) : ℝ := (dyBump : ContDiffBump (0 : V)) x - (dyBump : ContDiffBump (0 : V)) ((2 : ℝ) • x)

lemma dyBump_eq_one {x : V} (hx : ‖x‖ ≤ 1) : (dyBump : ContDiffBump (0 : V)) x = 1 :=
  ContDiffBump.one_of_mem_closedBall _ (by rw [mem_closedBall, dist_zero_right]; exact hx)

lemma dyBump_eq_zero {x : V} (hx : 2 ≤ ‖x‖) : (dyBump : ContDiffBump (0 : V)) x = 0 := by
  have : x ∉ Function.support (dyBump : ContDiffBump (0 : V)) := by
    rw [ContDiffBump.support_eq, mem_ball, dist_zero_right]; exact not_lt.2 hx
  simpa [Function.mem_support] using this

lemma norm_two_smul' (x : V) : ‖(2 : ℝ) • x‖ = 2 * ‖x‖ := by
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)]

lemma dyPsi_small {x : V} (hx : ‖x‖ < 1 / 2) : dyPsi x = 0 := by
  rw [dyPsi, dyBump_eq_one (by linarith), dyBump_eq_one (by rw [norm_two_smul']; linarith)]; ring

lemma dyPsi_large {x : V} (hx : 2 ≤ ‖x‖) : dyPsi x = 0 := by
  rw [dyPsi, dyBump_eq_zero hx, dyBump_eq_zero (by rw [norm_two_smul']; linarith)]; ring

lemma dyPsi_contDiff_top : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (dyPsi (V := V)) :=
  ((dyBump : ContDiffBump (0 : V)).contDiff).sub
    ((dyBump : ContDiffBump (0 : V)).contDiff.comp (contDiff_const_smul (2 : ℝ)))

lemma dyPsi_contDiffL (L : ℕ) : ContDiff ℝ L (dyPsi (V := V)) :=
  dyPsi_contDiff_top.of_le (by exact_mod_cast le_top)

lemma dyPsi_eventually_zero {y : V} (hy : ‖y‖ < 1 / 2 ∨ 2 < ‖y‖) : dyPsi =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
  rcases hy with hy | hy
  · filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hy] with z hz
    exact dyPsi_small hz
  · filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (show y ∈ {b : V | (2 : ℝ) < ‖b‖} from hy)]
      with z hz
    exact dyPsi_large (le_of_lt hz)

/-- `r^e ≤ 2^{|e|}` for `1/2 ≤ r ≤ 2`. -/
lemma rpow_le_two_rpow_abs {r e : ℝ} (h1 : 1 / 2 ≤ r) (h2 : r ≤ 2) : r ^ e ≤ (2 : ℝ) ^ |e| := by
  have hr : 0 < r := by linarith
  rcases le_or_gt 0 e with he | he
  · rw [abs_of_nonneg he]; exact Real.rpow_le_rpow hr.le h2 he
  · rw [abs_of_neg he]
    calc r ^ e ≤ (1 / 2 : ℝ) ^ e := Real.rpow_le_rpow_of_nonpos (by norm_num) h1 he.le
      _ = (2 : ℝ) ^ (-e) := by
        rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]

/-- **Lemma `lem:homog` (Homogeneous symbol estimate), case `b = 0`.** -/
theorem lem_homog_paper (hn : 0 < Module.finrank ℝ V) {g : V → ℂ} {s C : ℝ} {L : ℕ}
    (ha : 0 < s + Module.finrank ℝ V) (hL : s + Module.finrank ℝ V < L)
    (hsupp : ∀ x : V, 1 / 2 < ‖x‖ → g x = 0)
    (hgd : ContDiffOn ℝ L g {x | x ≠ 0})
    (hbd : ∀ i ≤ L, ∀ x : V, x ≠ 0 → ‖iteratedFDeriv ℝ i g x‖ ≤ C * ‖x‖ ^ (s - i)) :
    ∃ K, ∀ ω : V, 1 ≤ ‖ω‖ → ‖𝓕 g ω‖ ≤ K * ‖ω‖ ^ (-(s + Module.finrank ℝ V)) := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos hn
  set U : Set V := {x | x ≠ 0}
  have hU : IsOpen U := isOpen_ne
  set C' := max C 0
  have hC' : 0 ≤ C' := le_max_right _ _
  have hbd' : ∀ i ≤ L, ∀ x : V, x ≠ 0 → ‖iteratedFDeriv ℝ i g x‖ ≤ C' * ‖x‖ ^ (s - i) := fun i hi x hx =>
    (hbd i hi x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _))
  have h2q : ∀ q : ℕ, (0 : ℝ) < (2 : ℝ) ^ q := fun q => by positivity
  -- the pieces
  set h : ℕ → V → ℂ := fun q y => (((2 : ℝ) ^ q) ^ s) • g (((2 : ℝ) ^ q)⁻¹ • y) with hh_def
  set G : ℕ → V → ℂ := fun q y => dyPsi y • h q y with hG_def
  have hgAt : ∀ z : V, z ≠ 0 → ContDiffAt ℝ L g z := fun z hz => hgd.contDiffAt (hU.mem_nhds hz)
  have hhAt : ∀ q (y : V), y ≠ 0 → ContDiffAt ℝ L (h q) y := by
    intro q y hy
    have hz : ((2 : ℝ) ^ q)⁻¹ • y ≠ 0 := smul_ne_zero (inv_ne_zero (h2q q).ne') hy
    exact ((hgAt _ hz).comp y (contDiff_const_smul _).contDiffAt).const_smul _
  have hGzero : ∀ q (y : V), ‖y‖ < 1 / 2 ∨ 2 < ‖y‖ → G q =ᶠ[𝓝 y] fun _ => (0 : ℂ) := by
    intro q y hy
    filter_upwards [dyPsi_eventually_zero hy] with z hz
    simp only [G, hz, zero_smul]
  have hGcd : ∀ q, ContDiff ℝ L (G q) := by
    intro q
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y = 0
    · subst hy
      exact contDiffAt_const.congr_of_eventuallyEq (hGzero q 0 (Or.inl (by simp)))
    · exact ((dyPsi_contDiffL L).contDiffAt).smul (hhAt q y hy)
  -- the derivative bound of `h_q` on the annulus
  set Kh := C' * (2 : ℝ) ^ (|s| + L)
  have hKh : 0 ≤ Kh := by positivity
  have hhbd : ∀ q, ∀ m ≤ L, ∀ y : V, 1 / 2 ≤ ‖y‖ → ‖y‖ ≤ 2 → ‖iteratedFDeriv ℝ m (h q) y‖ ≤ Kh := by
    intro q m hm y hy1 hy2
    set c := (2 : ℝ) ^ q
    have hc : 0 < c := h2q q
    have hy0 : y ≠ 0 := by intro h0; rw [h0, norm_zero] at hy1; linarith
    set S : V ≃L[ℝ] V := ContinuousLinearEquiv.smulLeft (Units.mk0 c⁻¹ (inv_ne_zero hc.ne'))
    have hS : ∀ z, S z = c⁻¹ • z := fun z => rfl
    have hSy : S y ∈ U := by rw [hS]; exact smul_ne_zero (inv_ne_zero hc.ne') hy0
    have hcomp : (fun z => g (c⁻¹ • z)) = g ∘ S := by funext z; rw [Function.comp_apply, hS]
    have hAt : ContDiffAt ℝ m (g ∘ S) y := by
      rw [← hcomp]
      exact ((hgAt _ hSy).comp y (contDiff_const_smul _).contDiffAt).of_le (by exact_mod_cast hm)
    have e1 : iteratedFDeriv ℝ m (h q) y = (c ^ s) • iteratedFDeriv ℝ m (g ∘ S) y := by
      have : h q = (c ^ s) • (g ∘ S) := by funext z; rfl
      rw [this, iteratedFDeriv_const_smul_apply hAt]
    have hpre : IsOpen (S ⁻¹' U) := hU.preimage S.continuous
    have hyp : y ∈ S ⁻¹' U := hSy
    have e2 : iteratedFDeriv ℝ m (g ∘ S) y =
        (iteratedFDeriv ℝ m g (S y)).compContinuousLinearMap fun _ => (S : V →L[ℝ] V) := by
      rw [← iteratedFDerivWithin_of_isOpen m hpre hyp,
        S.iteratedFDerivWithin_comp_right g hU.uniqueDiffOn hSy m,
        iteratedFDerivWithin_of_isOpen m hU hSy]
    have hSn : ‖(S : V →L[ℝ] V)‖ ≤ c⁻¹ :=
      ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hc.le) fun z => by
        rw [ContinuousLinearEquiv.coe_coe, hS, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc.le)]
    have hprod : ∏ _i : Fin m, ‖(S : V →L[ℝ] V)‖ ≤ c⁻¹ ^ m := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_pow_left₀ (norm_nonneg _) hSn m
    have hSyn : ‖S y‖ = c⁻¹ * ‖y‖ := by rw [hS, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc.le)]
    have hgS : ‖iteratedFDeriv ℝ m g (S y)‖ ≤ C' * (c⁻¹ ^ (s - m) * ‖y‖ ^ (s - m)) := by
      have := hbd' m hm (S y) hSy
      rwa [hSyn, Real.mul_rpow (inv_nonneg.2 hc.le) (norm_nonneg _)] at this
    have key : c ^ s * (c⁻¹ ^ (s - m) * c⁻¹ ^ m) = 1 := by
      rw [Real.inv_rpow hc.le, inv_pow, ← Real.rpow_natCast, ← mul_inv, ← Real.rpow_add hc]
      simp only [sub_add_cancel]
      exact mul_inv_cancel₀ (Real.rpow_pos_of_pos hc _).ne'
    have hpow : ‖y‖ ^ (s - m) ≤ (2 : ℝ) ^ (|s| + L) := by
      refine (rpow_le_two_rpow_abs hy1 hy2).trans
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
      have : |s - (m : ℝ)| ≤ |s| + m := by
        refine (abs_sub _ _).trans ?_; rw [Nat.abs_cast]
      have hmL : (m : ℝ) ≤ L := by exact_mod_cast hm
      linarith
    rw [e1, e2, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hc.le _)]
    have hcs : 0 ≤ c ^ s := Real.rpow_nonneg hc.le _
    calc c ^ s * ‖(iteratedFDeriv ℝ m g (S y)).compContinuousLinearMap fun _ => (S : V →L[ℝ] V)‖
        ≤ c ^ s * (‖iteratedFDeriv ℝ m g (S y)‖ * ∏ _i : Fin m, ‖(S : V →L[ℝ] V)‖) :=
          mul_le_mul_of_nonneg_left (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _) hcs
      _ ≤ c ^ s * ((C' * (c⁻¹ ^ (s - m) * ‖y‖ ^ (s - m))) * c⁻¹ ^ m) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hgS hprod (Finset.prod_nonneg fun _ _ => norm_nonneg _)
            (mul_nonneg hC' (mul_nonneg (Real.rpow_nonneg (inv_nonneg.2 hc.le) _)
              (Real.rpow_nonneg (norm_nonneg _) _)))) hcs
      _ = C' * ‖y‖ ^ (s - m) * (c ^ s * (c⁻¹ ^ (s - m) * c⁻¹ ^ m)) := by ring
      _ ≤ Kh := by rw [key, mul_one]; exact mul_le_mul_of_nonneg_left hpow hC'
  -- bounds for the derivatives of `ψ` on the annulus
  set A : Set V := {y | 1 / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 2}
  have hAc : IsCompact A := by
    refine (isCompact_closedBall (0 : V) 2).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)) ?_
    intro y hy; rw [mem_closedBall_zero_iff]; exact hy.2
  have hψb : ∀ j : ℕ, ∃ M, 0 ≤ M ∧ ∀ y ∈ A, ‖iteratedFDeriv ℝ j (dyPsi (V := V)) y‖ ≤ M := by
    intro j
    have hcont : Continuous (iteratedFDeriv ℝ j (dyPsi (V := V))) :=
      dyPsi_contDiff_top.continuous_iteratedFDeriv (by exact_mod_cast le_top)
    obtain ⟨M, hM⟩ := hAc.exists_bound_of_continuousOn hcont.continuousOn
    exact ⟨max M 0, le_max_right _ _, fun y hy => (hM y hy).trans (le_max_left _ _)⟩
  choose Mj hMj0 hMj using hψb
  set Mψ := ∑ j ∈ range (L + 1), Mj j
  have hMψ : ∀ j ≤ L, ∀ y ∈ A, ‖iteratedFDeriv ℝ j (dyPsi (V := V)) y‖ ≤ Mψ := fun j hj y hy =>
    (hMj j y hy).trans (single_le_sum (f := Mj) (fun i _ => hMj0 i) (mem_range.2 (by omega)))
  have hMψ0 : 0 ≤ Mψ := sum_nonneg fun i _ => hMj0 i
  -- the derivative bound of `G_q`
  set Kd := (2 : ℝ) ^ L * Mψ * Kh
  have hGbd : ∀ q, ∀ i ≤ L, ∀ y : V,
      ‖iteratedFDeriv ℝ i (G q) y‖ ≤ (closedBall (0 : V) 2).indicator (fun _ => Kd) y := by
    intro q i hi y
    by_cases hy : ‖y‖ < 1 / 2 ∨ 2 < ‖y‖
    · have h0 : ‖iteratedFDeriv ℝ i (G q) y‖ = 0 := by
        rw [((hGzero q y hy).iteratedFDeriv ℝ i).eq_of_nhds]
        rcases i with _ | i
        · rw [norm_iteratedFDeriv_zero]; simp
        · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero _)]; simp
      rw [h0]
      exact Set.indicator_nonneg (fun _ _ => by positivity) _
    · push Not at hy
      have hyA : y ∈ A := hy
      have hyB : y ∈ closedBall (0 : V) 2 := by rw [mem_closedBall_zero_iff]; exact hy.2
      rw [Set.indicator_of_mem hyB]
      have hyU : y ∈ U := by intro h0; rw [h0, norm_zero] at hy; linarith [hy.1]
      have hψU : ContDiffOn ℝ L (dyPsi (V := V)) U := (dyPsi_contDiffL L).contDiffOn
      have hhU : ContDiffOn ℝ L (h q) U := fun z hz => (hhAt q z hz).contDiffWithinAt
      rw [← iteratedFDerivWithin_of_isOpen i hU hyU]
      refine (norm_iteratedFDerivWithin_smul_le hψU hhU hU.uniqueDiffOn hyU (by exact_mod_cast hi)).trans ?_
      calc ∑ j ∈ range (i + 1), (i.choose j : ℝ) * ‖iteratedFDerivWithin ℝ j dyPsi U y‖ *
            ‖iteratedFDerivWithin ℝ (i - j) (h q) U y‖
          ≤ ∑ j ∈ range (i + 1), (i.choose j : ℝ) * Mψ * Kh := by
            refine sum_le_sum fun j hj => ?_
            have hj' : j ≤ i := Nat.lt_succ_iff.1 (mem_range.1 hj)
            rw [iteratedFDerivWithin_of_isOpen j hU hyU, iteratedFDerivWithin_of_isOpen (i - j) hU hyU]
            gcongr
            · exact hMψ j (hj'.trans hi) y hyA
            · exact hhbd q (i - j) (by omega) y hy.1 hy.2
        _ = (2 : ℝ) ^ i * Mψ * Kh := by
            rw [← sum_mul, ← sum_mul]; congr 2; exact_mod_cast Nat.sum_range_choose i
        _ ≤ Kd := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num) hi) hMψ0) hKh
  -- integrals
  have hcs : ∀ q, HasCompactSupport (G q) := fun q =>
    HasCompactSupport.intro (isCompact_closedBall (0 : V) 2) fun y hy => by
      have : 2 < ‖y‖ := by rw [mem_closedBall_zero_iff, not_le] at hy; exact hy
      simp only [G, dyPsi_large this.le, zero_smul]
  have hDint : ∀ q, ∀ i ≤ L, Integrable (fun v => ‖iteratedFDeriv ℝ i (G q) v‖) := fun q i hi =>
    (((hGcd q).continuous_iteratedFDeriv (by exact_mod_cast hi)).integrable_of_hasCompactSupport
      ((hcs q).iteratedFDeriv i)).norm
  set vol := (volume : Measure V).real (closedBall (0 : V) 2)
  have hint_le : ∀ q, ∀ i ≤ L, ∫ v, ‖iteratedFDeriv ℝ i (G q) v‖ ≤ vol * Kd := by
    intro q i hi
    calc ∫ v, ‖iteratedFDeriv ℝ i (G q) v‖ ≤ ∫ v, (closedBall (0 : V) 2).indicator (fun _ => Kd) v :=
          integral_mono (hDint q i hi)
            ((ContinuousOn.integrableOn_compact (isCompact_closedBall (0 : V) 2) continuousOn_const).integrable_indicator
              measurableSet_closedBall)
            (hGbd q i hi)
      _ = vol * Kd := by rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul]
  have hB₁ : ∀ q, ∫ v, ‖G q v‖ ≤ vol * Kd := fun q => by
    have := hint_le q 0 (Nat.zero_le _)
    simpa only [norm_iteratedFDeriv_zero] using this
  have hA₀ : ∀ q w, ‖𝓕 (G q) w‖ ≤ vol * Kd := fun q w => (norm_fourier_le_integral _ w).trans (hB₁ q)
  have hA_L : ∀ q w, ‖w‖ ^ L * ‖𝓕 (G q) w‖ ≤ 2 ^ L * ((L + 1) * (vol * Kd)) := by
    intro q w
    refine (fourier_piece_bound (hGcd q) (hDint q) w).trans ?_
    gcongr
    calc ∑ i ∈ range (L + 1), ∫ v, ‖iteratedFDeriv ℝ i (G q) v‖ ≤ ∑ _i ∈ range (L + 1), vol * Kd :=
          sum_le_sum fun i hi => hint_le q i (Nat.lt_succ_iff.1 (mem_range.1 hi))
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  have hGi : ∀ q, Integrable (G q) := fun q => (hGcd q).continuous.integrable_of_hasCompactSupport (hcs q)
  have hdec := lem_homog_of_decomposition ha hL G hGi hB₁ hA₀ hA_L
  -- the decomposition reproduces `g` away from `0`
  have hsum : ∀ x : V, x ≠ 0 → ∑' q : ℕ, (((2 : ℝ) ^ q) ^ (-s)) • G q (((2 : ℝ) ^ q) • x) = g x := by
    intro x hx
    have hterm : ∀ q : ℕ, (((2 : ℝ) ^ q) ^ (-s)) • G q (((2 : ℝ) ^ q) • x) = dyPsi (((2 : ℝ) ^ q) • x) • g x := by
      intro q
      simp only [G, h]
      rw [inv_smul_smul₀ (h2q q).ne', smul_smul, smul_smul]
      congr 1
      rw [Real.rpow_neg (h2q q).le]
      field_simp
    simp only [hterm]
    by_cases hx2 : 1 / 2 < ‖x‖
    · simp [hsupp x hx2]
    · push Not at hx2
      have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
      obtain ⟨Q, hQ⟩ := pow_unbounded_of_one_lt (2 / ‖x‖) (by norm_num : (1 : ℝ) < 2)
      have hbig : ∀ q, Q ≤ q → 2 ≤ ‖((2 : ℝ) ^ q) • x‖ := by
        intro q hq
        rw [norm_smul, Real.norm_of_nonneg (h2q q).le]
        have h1 : (2 : ℝ) ^ Q ≤ 2 ^ q := pow_le_pow_right₀ (by norm_num) hq
        rw [div_lt_iff₀ hxpos] at hQ
        nlinarith
      rw [tsum_eq_sum (s := range Q) fun q hq => by
        rw [dyPsi_large (hbig q (not_lt.1 (fun h' => hq (mem_range.2 h')))), zero_smul]]
      rw [← sum_smul]
      have htel : ∑ q ∈ range Q, dyPsi (((2 : ℝ) ^ q) • x) =
          (dyBump : ContDiffBump (0 : V)) (((2 : ℝ) ^ 0) • x) - (dyBump : ContDiffBump (0 : V)) (((2 : ℝ) ^ Q) • x) := by
        rw [← sum_range_sub' (fun q => (dyBump : ContDiffBump (0 : V)) (((2 : ℝ) ^ q) • x))]
        refine sum_congr rfl fun q _ => ?_
        simp only [dyPsi, smul_smul, pow_succ, mul_comm]
      rw [htel, pow_zero, one_smul, dyBump_eq_one (by linarith), dyBump_eq_zero (hbig Q le_rfl)]
      simp
  have hae : (fun x => ∑' q : ℕ, (((2 : ℝ) ^ q) ^ (-s)) • G q (((2 : ℝ) ^ q) • x)) =ᵐ[volume] g := by
    have h0 : ∀ᵐ x ∂(volume : Measure V), x ≠ 0 := by
      rw [ae_iff]; simp
    filter_upwards [h0] with x hx
    exact hsum x hx
  have hF : 𝓕 (fun x => ∑' q : ℕ, (((2 : ℝ) ^ q) ^ (-s)) • G q (((2 : ℝ) ^ q) • x)) = 𝓕 g := by
    ext w
    simp only [Real.fourier_eq]
    exact integral_congr_ae (hae.mono fun x hx => by simp only [hx])
  refine ⟨max (vol * Kd) (2 ^ L * ((L + 1) * (vol * Kd))) *
    dyadicConst (s + Module.finrank ℝ V) L, fun ω hω => ?_⟩
  rw [← hF]
  exact hdec ω hω

end GaussianLean
