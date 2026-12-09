import Mathlib
import GaussianLean.CovarianceModels.GeneralizedCauchySymbols
import GaussianLean.Fourier.HomogeneousDerivatives
import GaussianLean.PowerTerms.FourierPower

/-!
# Generalized Cauchy expansion IV: the expansion (B1) of the generalized Cauchy spectral density
(paper: proof of Proposition `prop:gc`, part (B))

For `K(x) = (1 + (‖x‖/a)^δ)^{-β_c/δ}` (`δ > 0`, `β_c > d = dim V ≥ 1`) and every `N`,
`(2π)^{-d} K̂(w) = ∑_{j ≤ N} a^{-jδ} binom(-β_c/δ, j) c_{d,jδ} |w|^{-d-jδ} + O(|w|^{-d-(N+1)δ})` on `|w| ≥ 1`
(`gce_expansion`).

Proof: `K = ∑_j a^{-jδ} binom(-β_c/δ,j) ζ|x|^{jδ} + ζ R_N((|x|/a)^δ) + (1-ζ) K` with a cutoff `ζ` supported in
`|x| < min(a, 1/2)`. The power terms are `lem_power` / `lem_power_even`; the remainder satisfies the hypotheses of
`lem_homog` with `s = (N+1)δ` (`symbBd_gceR`); `(1-ζ)K` is smooth with all derivatives `≲ (1+|x|)^{-β_c}`
(`symbBd_gcK_far`), so its transform decays faster than any power (`Real.pow_mul_norm_iteratedFDeriv_fourier_le`).
-/

open Real Set Finset Metric MeasureTheory Filter
open scoped Nat FourierTransform

noncomputable section

set_option linter.unusedSectionVars false

namespace GaussianLean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ### Linearity and the shell `1 ≤ |w| ≤ 2π` -/

lemma integrable_exp_mul {g : V → ℂ} (hg : Integrable g) (ξ : V) :
    Integrable (fun t => Complex.exp (-(inner ℝ t ξ : ℂ) * Complex.I) * g t) :=
  hg.bdd_mul (c := 1) (by fun_prop) (Eventually.of_forall fun t => by rw [Complex.norm_exp]; simp)

lemma paperFT_add' {g h : V → ℂ} (hg : Integrable g) (hh : Integrable h) (ξ : V) :
    paperFT (fun x => g x + h x) ξ = paperFT g ξ + paperFT h ξ := by
  unfold paperFT
  rw [← integral_add (integrable_exp_mul hg ξ) (integrable_exp_mul hh ξ)]
  congr 1; funext t; ring

lemma paperFT_add3 {f g h : V → ℂ} (hf : Integrable f) (hg : Integrable g) (hh : Integrable h) (ξ : V) :
    paperFT (fun x => f x + g x + h x) ξ = paperFT f ξ + paperFT g ξ + paperFT h ξ := by
  have h1 := paperFT_add' (hf.add hg) hh ξ
  have h2 : paperFT (f + g) ξ = paperFT f ξ + paperFT g ξ := paperFT_add' hf hg ξ
  simp only [Pi.add_apply] at h1
  rw [h1, h2]

lemma paperFT_sum' {ι : Type*} (s : Finset ι) (g : ι → V → ℂ) (hg : ∀ i ∈ s, Integrable (g i)) (ξ : V) :
    paperFT (fun x => ∑ i ∈ s, g i x) ξ = ∑ i ∈ s, paperFT (g i) ξ := by
  unfold paperFT
  rw [← integral_finsetSum s fun i hi => integrable_exp_mul (hg i hi) ξ]
  congr 1; funext t; rw [mul_sum]

lemma paperFT_const_mul' (c : ℂ) (g : V → ℂ) (ξ : V) :
    paperFT (fun x => c * g x) ξ = c * paperFT g ξ := by
  unfold paperFT
  rw [← integral_const_mul]
  congr 1; funext t; ring

/-- From a bound on `𝓕 g` on `|ξ| ≥ 1` to a bound on `ĝ` on `|w| ≥ 1` (shell `1 ≤ |w| < 2π` by `‖ĝ‖ ≤ ‖g‖₁`). -/
lemma paperFT_bound_of_fourier {g : V → ℂ} {M K : ℝ} (hM : 0 ≤ M)
    (hK : ∀ ξ : V, 1 ≤ ‖ξ‖ → ‖𝓕 g ξ‖ ≤ K * ‖ξ‖ ^ (-M)) :
    ∃ C, ∀ w : V, 1 ≤ ‖w‖ → ‖paperFT g w‖ ≤ C * ‖w‖ ^ (-M) := by
  set I := ∫ x, ‖g x‖
  have hI : 0 ≤ I := integral_nonneg fun _ => norm_nonneg _
  have h2π : (0 : ℝ) < 2 * π := by positivity
  refine ⟨max (max K 0) I * (2 * π) ^ M, fun w hw => ?_⟩
  have hw0 : 0 < ‖w‖ := by linarith
  rcases le_or_gt (2 * π) ‖w‖ with h | h
  · rw [paperFT_eq_fourier]
    have hn : ‖(2 * π)⁻¹ • w‖ = ‖w‖ / (2 * π) := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h2π]; ring
    have h1 : 1 ≤ ‖(2 * π)⁻¹ • w‖ := by rw [hn, le_div_iff₀ h2π]; linarith
    have e : (‖w‖ / (2 * π)) ^ (-M) = (2 * π) ^ M * ‖w‖ ^ (-M) := by
      rw [div_eq_mul_inv, mul_rpow hw0.le (inv_nonneg.2 h2π.le), inv_rpow h2π.le, rpow_neg h2π.le,
        inv_inv]; ring
    refine (hK _ h1).trans ?_
    rw [hn, e]
    have hX : 0 ≤ (2 * π) ^ M * ‖w‖ ^ (-M) := by positivity
    calc K * ((2 * π) ^ M * ‖w‖ ^ (-M)) ≤ max (max K 0) I * ((2 * π) ^ M * ‖w‖ ^ (-M)) :=
          mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hX
      _ = _ := by ring
  · have h1 : (2 * π) ^ (-M) ≤ ‖w‖ ^ (-M) := rpow_le_rpow_of_nonpos hw0 h.le (by linarith)
    have h2 : 1 ≤ (2 * π) ^ M * ‖w‖ ^ (-M) := by
      calc (1 : ℝ) = (2 * π) ^ M * (2 * π) ^ (-M) := by rw [← rpow_add h2π]; simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
    calc ‖paperFT g w‖ ≤ I := norm_paperFT_le g w
      _ ≤ I * ((2 * π) ^ M * ‖w‖ ^ (-M)) := le_mul_of_one_le_right hI h2
      _ ≤ max (max K 0) I * ((2 * π) ^ M * ‖w‖ ^ (-M)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ = _ := by ring

/-! ### The power terms -/

lemma cPow_even (d : ℝ) (k : ℕ) : cPow d (2 * k) = 0 := by
  unfold cPow
  rw [show -(2 * (k : ℝ)) / 2 = -(k : ℝ) by ring, Real.Gamma_neg_nat_eq_zero]; simp

/-- Each power term: `(2π)^{-d} \widehat{ζ|·|^s}(w) - c_{d,s}|w|^{-d-s} = O(|w|^{-M})` (both cases). -/
lemma powFT_term_bound [Nontrivial V] {ζ : V → ℝ} (hζ : IsCutoff ζ) {s : ℝ} (hs : -dimR V < s) (M : ℝ) :
    ∃ C, ∀ w : V, 1 ≤ ‖w‖ → ‖(((2 * π) ^ (-dimR V) : ℝ) : ℂ) * powFT ζ s w -
      (cPow (dimR V) s : ℂ) * ((‖w‖ ^ (-(dimR V + s)) : ℝ) : ℂ)‖ ≤ C * ‖w‖ ^ (-M) := by
  by_cases hk : ∀ k : ℕ, s ≠ 2 * k
  · obtain ⟨C, hC⟩ := lem_power hζ hs hk M
    exact ⟨C, fun w hw => by simpa [norm_iteratedFDeriv_zero] using hC 0 (by norm_num) w hw⟩
  · push_neg at hk
    obtain ⟨k, rfl⟩ := hk
    obtain ⟨C, hC0, hC⟩ := (lem_power_even hζ k 0).nonneg_const (max M 0)
    refine ⟨((2 * π) ^ (-dimR V)) * C, fun w hw => ?_⟩
    have hw0 : 0 < ‖w‖ := by linarith
    have h1 := hC w
    rw [norm_iteratedFDeriv_zero] at h1
    rw [cPow_even]
    simp only [Complex.ofReal_zero, zero_mul, sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < (2 * π) ^ (-dimR V)), mul_assoc]
    refine mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left ?_ hC0)) (by positivity)
    calc (1 + ‖w‖) ^ (-max M 0) ≤ ‖w‖ ^ (-max M 0) :=
          rpow_le_rpow_of_nonpos hw0 (by linarith) (by simp)
      _ ≤ ‖w‖ ^ (-M) := rpow_le_rpow_of_exponent_le hw (by simp)

/-! ### The near remainder -/

/-- The near remainder `ρ = ζ R_N((|x|/a)^δ)` with `ζ = gceCut r`. -/
def gceRho (p : ℝ) (N : ℕ) (a δ r : ℝ) (x : V) : ℝ := gceCut r x * gceR p N ((‖x‖ / a) ^ δ)

lemma continuous_gceR_comp (p : ℝ) (N : ℕ) {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    Continuous (fun x : V => gceR p N ((‖x‖ / a) ^ δ)) := by
  have hu : Continuous (fun x : V => (‖x‖ / a) ^ δ) :=
    (continuous_norm.div_const a).rpow_const fun _ => Or.inr hδ.le
  unfold gceR
  refine ((continuous_const.add hu).rpow_const fun x => Or.inl ?_).sub ((gceP p N).continuous.comp hu)
  have : 0 ≤ (‖x‖ / a) ^ δ := rpow_nonneg (div_nonneg (norm_nonneg x) ha.le) _
  simp only [Pi.add_apply]
  linarith

lemma contDiffOn_gceR_comp (p : ℝ) (N : ℕ) {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (fun x : V => gceR p N ((‖x‖ / a) ^ δ)) {x | x ≠ 0} := by
  have hfun : (fun x : V => gceR p N ((‖x‖ / a) ^ δ)) = fun x => gceR p N (a ^ (-δ) * ‖x‖ ^ δ) := by
    funext x; rw [div_rpow_eq ha _ (norm_nonneg x)]
  rw [hfun]
  exact (contDiffOn_gceR p N).comp (fun y hy => (contDiffAt_const_mul_rpow_norm _ _ hy).contDiffWithinAt)
    (fun y hy => by have : y ≠ 0 := hy; simp only [Set.mem_Ioi]; positivity)

lemma homogHyp_gceRho (p : ℝ) (N L : ℕ) {a δ r : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hr : 0 < r)
    (hra : r ≤ a) (hr2 : r ≤ 1 / 2) :
    ∃ C, HomogHyp (fun x : V => ((gceRho p N a δ r x : ℝ) : ℂ)) ((N + 1) * δ) C L := by
  set S : Set V := {x | x ≠ 0 ∧ ‖x‖ ≤ r}
  have hζ := (symbBd_of_compact (gceCut_contDiff (V := V) r) (gceCut_isCutoff hr).compact L).mono
    (T := S) fun x hx => ⟨hx.1, hx.2.trans (by linarith)⟩
  have hR := (symbBd_gceR (V := V) p N L ha hδ).mono (T := S) fun x hx => ⟨hx.1, hx.2.trans hra⟩
  obtain ⟨C, hC0, hC⟩ := hζ.mul (U := {x | x ≠ 0}) isOpen_ne (fun x (hx : x ∈ S) => hx.1) (fun x (hx : x ∈ S) => hx.1)
    ((gceCut_contDiff r).of_le (by exact_mod_cast le_top)).contDiffOn (contDiffOn_gceR_comp p N ha hδ) hR
  rw [zero_add] at hC
  have hnorm : ∀ (i : ℕ) (x : V), x ≠ 0 → ‖iteratedFDeriv ℝ i (fun x : V => ((gceRho p N a δ r x : ℝ) : ℂ)) x‖ =
      ‖iteratedFDeriv ℝ i (gceRho p N a δ r) x‖ := fun i x hx =>
    LinearIsometry.norm_iteratedFDeriv_comp_left (n := i) Complex.ofRealLI
      ((((gceCut_contDiff r).of_le (by exact_mod_cast le_top)).contDiffOn.mul
        (contDiffOn_gceR_comp p N ha hδ)).contDiffAt (isOpen_ne.mem_nhds hx)) le_rfl
  refine ⟨C, ⟨fun x hx => ?_, ?_, fun i hi x hx => ?_⟩⟩
  · simp [gceRho, gceCut_zero hr (show r ≤ ‖x‖ by linarith)]
  · exact Complex.ofRealCLM.contDiff.comp_contDiffOn
      (((gceCut_contDiff r).of_le (by exact_mod_cast le_top)).contDiffOn.mul (contDiffOn_gceR_comp p N ha hδ))
  · rw [hnorm i x hx]
    by_cases hxr : ‖x‖ ≤ r
    · exact hC i hi x ⟨hx, hxr⟩
    · have hns : x ∉ tsupport (gceRho p N a δ r) := fun h => by
        have := tsupport_gceCut (V := V) hr (tsupport_mul_subset_left h)
        simp only [mem_closedBall, dist_zero_right] at this
        exact hxr this
      have : iteratedFDeriv ℝ i (gceRho p N a δ r) x = 0 := by
        by_contra h
        exact hns (support_iteratedFDeriv_subset i h)
      rw [this, norm_zero]
      exact mul_nonneg hC0 (rpow_nonneg (norm_nonneg _) _)

/-! ### The far part -/

/-- The far part `phiC = (1-ζ) K`. -/
def gcePhi (a δ b r : ℝ) (x : V) : ℝ := (1 - gceCut r x) * (1 + (‖x‖ / a) ^ δ) ^ (-b)

lemma contDiffAt_gcK {a δ b : ℝ} (ha : 0 < a) (hδ : 0 < δ) {n : WithTop ℕ∞} {x : V} (hx : x ≠ 0) :
    ContDiffAt ℝ n (fun x : V => (1 + (‖x‖ / a) ^ δ) ^ (-b)) x := by
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h1 : ContDiffAt ℝ n (fun x : V => (‖x‖ / a) ^ δ) x :=
    ((contDiffAt_norm ℝ hx).div_const a).rpow_const_of_ne (by positivity)
  exact (contDiffAt_const.add h1).rpow_const_of_ne (by positivity)

lemma contDiff_gcePhi {a δ b r : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hr : 0 < r) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (gcePhi (V := V) a δ b r) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : ‖x‖ < r / 2
  · have hev : gcePhi (V := V) a δ b r =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [isOpen_lt continuous_norm continuous_const |>.mem_nhds hx] with y hy
      simp [gcePhi, gceCut_one hr (le_of_lt hy)]
    exact (contDiffAt_const).congr_of_eventuallyEq hev
  · have hx0 : x ≠ 0 := fun h => by simp [h] at hx; linarith
    exact (contDiffAt_const.sub (gceCut_contDiff r).contDiffAt).mul (contDiffAt_gcK ha hδ hx0)

/-- All derivatives of `phiC` are `≲ (1+|x|)^{-bδ}`. -/
lemma gcePhi_deriv_bound {a δ b r : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hb : 0 ≤ b) (hr : 0 < r)
    (hr1 : r < 1) (n : ℕ) :
    ∃ C, ∀ x : V, ‖iteratedFDeriv ℝ n (gcePhi a δ b r) x‖ ≤ C * (1 + ‖x‖) ^ (-(b * δ)) := by
  obtain ⟨C1, hC10, hC1⟩ := symbBd_gcK_far (V := V) n (b := b) ha hδ
  have hcont : Continuous (iteratedFDeriv ℝ n (gcePhi (V := V) a δ b r)) :=
    (contDiff_gcePhi ha hδ hr).continuous_iteratedFDeriv (by exact_mod_cast le_top)
  obtain ⟨C2, hC2⟩ := (isCompact_closedBall (0 : V) 1).exists_bound_of_continuousOn hcont.continuousOn
  set e := b * δ
  have he : 0 ≤ e := by positivity
  refine ⟨max C1 C2 * 2 ^ e, fun x => ?_⟩
  have h1x : 0 < 1 + ‖x‖ := by positivity
  rcases le_or_gt ‖x‖ 1 with hx | hx
  · have := hC2 x (by simpa using hx)
    refine this.trans ?_
    have h2 : 1 ≤ 2 ^ e * (1 + ‖x‖) ^ (-e) := by
      have : (1 + ‖x‖) ^ (-e) ≥ 2 ^ (-e) := rpow_le_rpow_of_nonpos h1x (by linarith)
        (by linarith)
      calc (1 : ℝ) = 2 ^ e * 2 ^ (-e) := by rw [← rpow_add (by norm_num)]; simp
        _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
    have hC2' : 0 ≤ C2 := (norm_nonneg _).trans this
    calc C2 ≤ C2 * (2 ^ e * (1 + ‖x‖) ^ (-e)) := le_mul_of_one_le_right hC2' h2
      _ ≤ max C1 C2 * (2 ^ e * (1 + ‖x‖) ^ (-e)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ = _ := by ring
  · have hx0 : 0 < ‖x‖ := by linarith
    have hev : gcePhi (V := V) a δ b r =ᶠ[nhds x] fun x => (1 + (‖x‖ / a) ^ δ) ^ (-b) := by
      filter_upwards [isOpen_lt continuous_const continuous_norm |>.mem_nhds (show r < ‖x‖ by linarith)]
        with y hy
      simp [gcePhi, gceCut_zero hr (le_of_lt hy)]
    rw [(hev.iteratedFDeriv ℝ n).eq_of_nhds]
    refine (hC1 n le_rfl x hx.le).trans ?_
    have h3 : ‖x‖ ^ (-e - n) ≤ ‖x‖ ^ (-e) := rpow_le_rpow_of_exponent_le hx.le (by simp)
    have h4 : ‖x‖ ^ (-e) ≤ 2 ^ e * (1 + ‖x‖) ^ (-e) := by
      have : (1 + ‖x‖) ^ (-e) ≥ (2 * ‖x‖) ^ (-e) := rpow_le_rpow_of_nonpos h1x (by linarith)
        (by linarith)
      rw [mul_rpow (by norm_num) hx0.le, rpow_neg (by norm_num : (0:ℝ) ≤ 2)] at this
      calc ‖x‖ ^ (-e) = 2 ^ e * ((2 ^ e)⁻¹ * ‖x‖ ^ (-e)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
    calc C1 * ‖x‖ ^ (-e - n) ≤ C1 * (2 ^ e * (1 + ‖x‖) ^ (-e)) :=
          mul_le_mul_of_nonneg_left (h3.trans h4) hC10
      _ ≤ max C1 C2 * (2 ^ e * (1 + ‖x‖) ^ (-e)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ = _ := by ring

lemma integrable_of_deriv0 {g : V → ℝ} (hg : Continuous g) {C e : ℝ} (he : dimR V < e)
    (h : ∀ x, ‖iteratedFDeriv ℝ 0 g x‖ ≤ C * (1 + ‖x‖) ^ (-e)) : Integrable g := by
  refine ((integrable_one_add_norm he).const_mul C).mono' hg.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  simpa [norm_iteratedFDeriv_zero] using h x

/-- **Rapid decay of `\widehat{(1-ζ)K}`.** -/
lemma gcePhi_paperFT_bound {a δ b r : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hbd : dimR V < b * δ) (hr : 0 < r)
    (hr1 : r < 1) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C, ∀ w : V, 1 ≤ ‖w‖ → ‖paperFT (fun x => ((gcePhi a δ b r x : ℝ) : ℂ)) w‖ ≤ C * ‖w‖ ^ (-M) := by
  have hb : 0 ≤ b := by
    by_contra h; push_neg at h
    have : b * δ < 0 := mul_neg_of_neg_of_pos h hδ
    have : (0 : ℝ) ≤ dimR V := Nat.cast_nonneg _
    linarith
  set n0 := ⌈M⌉₊
  set phiC : V → ℂ := fun x => ((gcePhi a δ b r x : ℝ) : ℂ)
  have hphiCe : phiC = Complex.ofRealLI ∘ gcePhi a δ b r := rfl
  have hnorm : ∀ (i : ℕ) x, ‖iteratedFDeriv ℝ i phiC x‖ = ‖iteratedFDeriv ℝ i (gcePhi a δ b r) x‖ :=
    fun i x => LinearIsometry.norm_iteratedFDeriv_comp_left (n := i) Complex.ofRealLI
      ((contDiff_gcePhi ha hδ hr).contDiffAt.of_le (by exact_mod_cast le_top)) le_rfl
  have hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) phiC := Complex.ofRealCLM.contDiff.comp (contDiff_gcePhi ha hδ hr)
  have hint : ∀ i : ℕ, Integrable (fun v => ‖iteratedFDeriv ℝ i phiC v‖) := by
    intro i
    obtain ⟨C, hC⟩ := gcePhi_deriv_bound (V := V) ha hδ hb hr hr1 i
    refine ((integrable_one_add_norm hbd).const_mul C).mono'
      ((hsm.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [norm_norm, hnorm]; exact hC x
  have key := fun w => Real.pow_mul_norm_iteratedFDeriv_fourier_le (f := phiC) (K := 0) (N := n0)
    (hsm.of_le (by exact_mod_cast le_top)) (fun k i hk _ => by
      have : k = 0 := by exact_mod_cast le_zero_iff.1 hk
      subst this; simpa using hint i) (k := 0) (n := n0) le_rfl le_rfl w
  set Q := (2 * π) ^ 0 * (2 * (0 : ℕ) + 2 : ℝ) ^ n0 * ∑ p ∈ range (0 + 1) ×ˢ range (n0 + 1),
    ∫ v, ‖v‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 phiC v‖
  refine paperFT_bound_of_fourier hM (K := Q) fun ξ hξ => ?_
  have h := key ξ
  rw [norm_iteratedFDeriv_zero] at h
  have hξ0 : 0 < ‖ξ‖ := by linarith
  have hpow : 0 < ‖ξ‖ ^ n0 := by positivity
  have h1 : ‖𝓕 phiC ξ‖ ≤ Q * (‖ξ‖ ^ n0)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hpow, mul_comm]; exact h
  have hQ : 0 ≤ Q := by
    by_contra hneg; push_neg at hneg
    have := mul_neg_of_neg_of_pos hneg (inv_pos.2 hpow)
    linarith [norm_nonneg (𝓕 phiC ξ)]
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hQ)
  rw [← rpow_natCast, ← rpow_neg hξ0.le]
  exact rpow_le_rpow_of_exponent_le hξ (by simp [n0, Nat.le_ceil])

/-! ### The expansion -/

/-- **(B1) for the generalized Cauchy covariance** (`σ² = 1`): for every `N`,
`(2π)^{-d} K̂(w) - ∑_{j ≤ N} a^{-jδ} binom(-β_c/δ, j) c_{d,jδ} |w|^{-d-jδ} = O(|w|^{-d-(N+1)δ})` on `|w| ≥ 1`. -/
theorem gce_expansion (hd : 0 < Module.finrank ℝ V) {a δ βc : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hβ : dimR V < βc) (N : ℕ) :
    ∃ C, ∀ w : V, 1 ≤ ‖w‖ →
      ‖(((2 * π) ^ (-dimR V) : ℝ) : ℂ) *
          paperFT (fun x => (((1 + (‖x‖ / a) ^ δ) ^ (-(βc / δ)) : ℝ) : ℂ)) w -
        ∑ j ∈ range (N + 1), ((a ^ (-(j * δ)) * Ring.choose (-(βc / δ)) j * cPow (dimR V) (j * δ) *
          ‖w‖ ^ (-(dimR V + j * δ)) : ℝ) : ℂ)‖ ≤ C * ‖w‖ ^ (-(dimR V + (N + 1) * δ)) := by
  haveI : Nontrivial V := Module.nontrivial_of_finrank_pos hd
  have hd0 : (0 : ℝ) < dimR V := by simp only [dimR]; exact_mod_cast hd
  set r := min a (1 / 2) with hrdef
  have hr : 0 < r := lt_min ha (by norm_num)
  have hr1 : r < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hζ : IsCutoff (gceCut (V := V) r) := gceCut_isCutoff hr
  set M := dimR V + (N + 1) * δ with hMdef
  have hM : 0 ≤ M := by positivity
  set κ : ℂ := (((2 * π) ^ (-dimR V) : ℝ) : ℂ)
  set c : ℕ → ℝ := fun j => a ^ (-(j * δ)) * Ring.choose (-(βc / δ)) j
  have hbδ : βc / δ * δ = βc := div_mul_cancel₀ _ hδ.ne'
  -- the decomposition
  have hreal : ∀ x : V, (1 + (‖x‖ / a) ^ δ) ^ (-(βc / δ)) =
      ∑ j ∈ range (N + 1), c j * (gceCut r x * ‖x‖ ^ (j * δ)) + gceRho (-(βc / δ)) N a δ r x +
        gcePhi a δ (βc / δ) r x := by
    intro x
    have h1 := one_add_rpow_eq_gce (-(βc / δ)) N ((‖x‖ / a) ^ δ)
    have h2 : ∀ j : ℕ, ((‖x‖ / a) ^ δ) ^ j = a ^ (-(j * δ)) * ‖x‖ ^ (j * δ) := fun j => by
      rw [div_rpow_eq ha _ (norm_nonneg x), mul_pow, ← rpow_natCast (a ^ (-δ)), ← rpow_natCast (‖x‖ ^ δ),
        ← rpow_mul ha.le, ← rpow_mul (norm_nonneg x)]; ring_nf
    simp_rw [h2] at h1
    have hs : ∑ j ∈ range (N + 1), c j * (gceCut r x * ‖x‖ ^ (j * δ)) = gceCut r x *
        ∑ j ∈ range (N + 1), Ring.choose (-(βc / δ)) j * (a ^ (-(j * δ)) * ‖x‖ ^ (j * δ)) := by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by simp only [c]; ring
    rw [hs, gceRho, gcePhi]
    linear_combination (gceCut r x) * h1
  have hdec : (fun x : V => (((1 + (‖x‖ / a) ^ δ) ^ (-(βc / δ)) : ℝ) : ℂ)) = fun x =>
      (∑ j ∈ range (N + 1), (c j : ℂ) * powMul (gceCut r) (j * δ) x) +
        ((gceRho (-(βc / δ)) N a δ r x : ℝ) : ℂ) + ((gcePhi a δ (βc / δ) r x : ℝ) : ℂ) := by
    funext x
    rw [hreal x]
    simp only [powMul]
    push_cast
    rfl
  -- integrability
  have hpowint : ∀ j ∈ range (N + 1), Integrable (fun x : V => (c j : ℂ) * powMul (gceCut r) (j * δ) x) :=
    fun j _ => by
      have h0 : 0 ≤ (j : ℝ) * δ := by positivity
      exact (hζ.integrable (s := j * δ) (by linarith)).const_mul _
  have hsumint : Integrable (fun x : V => ∑ j ∈ range (N + 1), (c j : ℂ) * powMul (gceCut r) (j * δ) x) :=
    integrable_finsetSum _ hpowint
  have hρint : Integrable (fun x : V => ((gceRho (-(βc / δ)) N a δ r x : ℝ) : ℂ)) := by
    have hc : Continuous (gceRho (V := V) (-(βc / δ)) N a δ r) :=
      (gceCut_contDiff r).continuous.mul (continuous_gceR_comp _ N ha hδ)
    have hs : HasCompactSupport (gceRho (V := V) (-(βc / δ)) N a δ r) := hζ.compact.mul_right
    exact (Complex.continuous_ofReal.comp hc).integrable_of_hasCompactSupport
      (hs.comp_left Complex.ofReal_zero)
  have hphiCint : Integrable (fun x : V => ((gcePhi a δ (βc / δ) r x : ℝ) : ℂ)) := by
    obtain ⟨C, hC⟩ := gcePhi_deriv_bound (V := V) (b := βc / δ) ha hδ (div_nonneg (by linarith) hδ.le) hr hr1 0
    rw [hbδ] at hC
    exact (integrable_of_deriv0 (contDiff_gcePhi ha hδ hr).continuous hβ hC).ofReal
  -- bounds
  have hE := fun j : ℕ => powFT_term_bound hζ (s := j * δ) (by
    have : 0 ≤ (j : ℝ) * δ := by positivity
    linarith) M
  choose CE hCE using hE
  obtain ⟨Cρ0, hH⟩ := homogHyp_gceRho (V := V) (-(βc / δ)) N (⌈M⌉₊ + 1) ha hδ hr (min_le_left _ _)
    (min_le_right _ _)
  obtain ⟨Kρ, hKρ⟩ := lem_homog_paper hd (by positivity)
    (by
      have := Nat.le_ceil M
      have e : ((N : ℝ) + 1) * δ + Module.finrank ℝ V = M := by simp only [hMdef, dimR]; ring
      push_cast; linarith) hH.supp hH.cd hH.bd
  have e : -(((N : ℝ) + 1) * δ + Module.finrank ℝ V) = -M := by simp only [hMdef, dimR]; ring
  rw [e] at hKρ
  obtain ⟨Cρ, hCρ⟩ := paperFT_bound_of_fourier hM hKρ
  obtain ⟨CphiC, hCphiC⟩ := gcePhi_paperFT_bound (V := V) ha hδ (by rw [hbδ]; exact hβ) hr hr1 hM
  refine ⟨∑ j ∈ range (N + 1), |c j| * CE j + (2 * π) ^ (-dimR V) * (Cρ + CphiC), fun w hw => ?_⟩
  have hsplit := paperFT_add3 hsumint hρint hphiCint w
  beta_reduce at hsplit
  rw [hdec, hsplit, paperFT_sum' _ (fun j => fun x => (c j : ℂ) * powMul (gceCut r) (j * δ) x) hpowint]
  simp_rw [paperFT_const_mul']
  have hS2 : ∑ j ∈ range (N + 1), ((a ^ (-(j * δ)) * Ring.choose (-(βc / δ)) j * cPow (dimR V) (j * δ) *
      ‖w‖ ^ (-(dimR V + j * δ)) : ℝ) : ℂ) = ∑ j ∈ range (N + 1),
        (c j : ℂ) * ((cPow (dimR V) (j * δ) : ℂ) * ((‖w‖ ^ (-(dimR V + j * δ)) : ℝ) : ℂ)) :=
    sum_congr rfl fun j _ => by simp only [c]; push_cast; ring
  have hid : κ * (∑ j ∈ range (N + 1), (c j : ℂ) * powFT (gceCut r) (j * δ) w +
      paperFT (fun x => ((gceRho (-(βc / δ)) N a δ r x : ℝ) : ℂ)) w +
      paperFT (fun x => ((gcePhi a δ (βc / δ) r x : ℝ) : ℂ)) w) -
      ∑ j ∈ range (N + 1), (c j : ℂ) * ((cPow (dimR V) (j * δ) : ℂ) * ((‖w‖ ^ (-(dimR V + j * δ)) : ℝ) : ℂ)) =
      ∑ j ∈ range (N + 1), (c j : ℂ) * (κ * powFT (gceCut r) (j * δ) w -
        (cPow (dimR V) (j * δ) : ℂ) * ((‖w‖ ^ (-(dimR V + j * δ)) : ℝ) : ℂ)) +
      κ * paperFT (fun x => ((gceRho (-(βc / δ)) N a δ r x : ℝ) : ℂ)) w +
      κ * paperFT (fun x => ((gcePhi a δ (βc / δ) r x : ℝ) : ℂ)) w := by
    have : ∑ j ∈ range (N + 1), (c j : ℂ) * (κ * powFT (gceCut r) (j * δ) w -
        (cPow (dimR V) (j * δ) : ℂ) * ((‖w‖ ^ (-(dimR V + j * δ)) : ℝ) : ℂ)) =
        κ * ∑ j ∈ range (N + 1), (c j : ℂ) * powFT (gceCut r) (j * δ) w -
        ∑ j ∈ range (N + 1), (c j : ℂ) * ((cPow (dimR V) (j * δ) : ℂ) * ((‖w‖ ^ (-(dimR V + j * δ)) : ℝ) : ℂ)) := by
      rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
    rw [this]; ring
  have hpowFT : ∀ j : ℕ, paperFT (powMul (gceCut (V := V) r) (j * δ)) w = powFT (gceCut r) (j * δ) w :=
    fun j => rfl
  simp_rw [hpowFT]
  rw [hS2, hid]
  have hκ : ‖κ‖ = (2 * π) ^ (-dimR V) := by
    simp only [κ, Complex.norm_real, Real.norm_eq_abs]; exact abs_of_pos (by positivity)
  have hX : 0 ≤ ‖w‖ ^ (-M) := by positivity
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  have h1 : ‖∑ j ∈ range (N + 1), (c j : ℂ) * (κ * powFT (gceCut r) (j * δ) w -
      (cPow (dimR V) (j * δ) : ℂ) * ((‖w‖ ^ (-(dimR V + j * δ)) : ℝ) : ℂ))‖ ≤
      (∑ j ∈ range (N + 1), |c j| * CE j) * ‖w‖ ^ (-M) := by
    refine (norm_sum_le _ _).trans ?_
    rw [sum_mul]
    refine sum_le_sum fun j _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hCE j w hw) (abs_nonneg _)
  have h2 := hCρ w hw
  have h3 := hCphiC w hw
  rw [norm_mul, hκ, norm_mul, hκ]
  have hk0 : 0 ≤ (2 * π) ^ (-dimR V) := by positivity
  calc _ ≤ (∑ j ∈ range (N + 1), |c j| * CE j) * ‖w‖ ^ (-M) + (2 * π) ^ (-dimR V) * (Cρ * ‖w‖ ^ (-M)) +
        (2 * π) ^ (-dimR V) * (CphiC * ‖w‖ ^ (-M)) :=
        add_le_add (add_le_add h1 (mul_le_mul_of_nonneg_left h2 hk0)) (mul_le_mul_of_nonneg_left h3 hk0)
    _ = _ := by ring

end GaussianLean
