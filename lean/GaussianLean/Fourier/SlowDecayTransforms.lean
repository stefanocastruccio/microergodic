import Mathlib
import GaussianLean.Fourier.TransformRescaling

/-!
# Generalized Cauchy, derivatives II: derivatives of the transform of a slowly decaying smooth function

For `u` smooth with `‖D^nu(x)‖ ≲ (1+|x|)^{-e}` (`e > d`) and `‖D^{n+2}u(x)‖ ≲ (1+|x|)^{-e-2}`, the moments
`|x|^k u` (`k ≤ 2`) need not be integrable (`d < e ≤ d+2`), so `D^k \hat u` cannot be computed under the integral.
Instead, with the Laplacian-type contraction `Δu = ∑_i ∂_{b_i}∂_{b_i}u`, `𝓕(Δu)(ξ) = -4π²|ξ|² 𝓕u(ξ)`
(`fourier_lapOf`), and `Δu` has `|x|^k D^nΔu ∈ L¹` for `k ≤ 2` and all `n`. Hence on `|ξ| > 1/8`,
`𝓕u = χ · (-4π²)^{-1} 𝓕(Δu)` with `χ = (1-ζ)|·|^{-2}` smooth, and every `D^k`, `k ≤ 2`, of `\hat u`
decays faster than any power on `|w| ≥ 1` (`far_paperFT_deriv_bound`), and `\hat u` is `C²` there.
-/

open Real Set Finset Metric MeasureTheory Filter
open scoped Nat FourierTransform ContDiff InnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false

namespace GaussianLean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Directional derivative `∂_e g`. -/
def dirD (e : V) (g : V → ℂ) : V → ℂ := fun y => fderiv ℝ g y e

lemma dirD_eq (e : V) (g : V → ℂ) : dirD e g = (ContinuousLinearMap.apply ℝ ℂ e) ∘ fderiv ℝ g := rfl

lemma contDiff_dirD {g : V → ℂ} (hg : ContDiff ℝ ∞ g) (e : V) : ContDiff ℝ ∞ (dirD e g) := by
  rw [dirD_eq]
  exact (ContinuousLinearMap.apply ℝ ℂ e).contDiff.comp (hg.fderiv_right (m := ∞) (by simp))

lemma norm_apply_clm_le (e : V) : ‖ContinuousLinearMap.apply ℝ ℂ e‖ ≤ ‖e‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun T => by
    rw [ContinuousLinearMap.apply_apply, mul_comm]; exact T.le_opNorm e

lemma norm_iter_dirD_le {g : V → ℂ} (hg : ContDiff ℝ ∞ g) (e : V) (n : ℕ) (x : V) :
    ‖iteratedFDeriv ℝ n (dirD e g) x‖ ≤ ‖e‖ * ‖iteratedFDeriv ℝ (n + 1) g x‖ := by
  rw [dirD_eq]
  refine ((ContinuousLinearMap.apply ℝ ℂ e).norm_iteratedFDeriv_comp_left
    ((hg.fderiv_right (m := ∞) (by simp)).contDiffAt) (by exact_mod_cast le_top)).trans ?_
  rw [norm_iteratedFDeriv_fderiv]
  exact mul_le_mul_of_nonneg_right (norm_apply_clm_le e) (norm_nonneg _)

lemma fourier_dirD {g : V → ℂ} (h0 : Integrable g) (hd : Differentiable ℝ g)
    (h1 : Integrable (fderiv ℝ g)) (e w : V) :
    𝓕 (dirD e g) w = ((2 * π * ⟪w, e⟫_ℝ : ℝ) : ℂ) * Complex.I * 𝓕 g w := by
  show 𝓕 (fun y => fderiv ℝ g y e) w = _
  rw [← Real.fourier_continuousLinearMap_apply h1, Real.fourier_fderiv h0 hd h1]
  have hn : ((-⇑(innerSL ℝ)) w) e = -⟪w, e⟫_ℝ := by simp
  simp only [VectorFourier.fourierSMulRight_apply, Complex.real_smul, smul_eq_mul]
  push_cast; rw [hn]; push_cast; ring

/-- `Δg = ∑_i ∂_{b_i}∂_{b_i} g`. -/
def lapOf (g : V → ℂ) : V → ℂ :=
  ∑ i, dirD (stdOrthonormalBasis ℝ V i) (dirD (stdOrthonormalBasis ℝ V i) g)

lemma integrable_of_norm_iter {g : V → ℂ} (hg : ContDiff ℝ ∞ g) {C e : ℝ}
    (he : (Module.finrank ℝ V : ℝ) < e) (n : ℕ)
    (h : ∀ x, ‖iteratedFDeriv ℝ n g x‖ ≤ C * (1 + ‖x‖) ^ (-e)) :
    Integrable (iteratedFDeriv ℝ n g) :=
  ((integrable_one_add_norm he).const_mul C).mono'
    ((hg.continuous_iteratedFDeriv (by exact_mod_cast le_top)).aestronglyMeasurable)
    (Eventually.of_forall h)

/-- The decay hypotheses on `u`. -/
structure FarHyp (u : V → ℂ) (e : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ u
  dim_lt : (Module.finrank ℝ V : ℝ) < e
  bd0 : ∀ n : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ n u x‖ ≤ C * (1 + ‖x‖) ^ (-e)
  bd2 : ∀ n : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ (n + 2) u x‖ ≤ C * (1 + ‖x‖) ^ (-(e + 2))

lemma FarHyp.int {u : V → ℂ} {e : ℝ} (h : FarHyp u e) (n : ℕ) : Integrable (iteratedFDeriv ℝ n u) := by
  obtain ⟨C, hC⟩ := h.bd0 n
  exact integrable_of_norm_iter h.smooth h.dim_lt n hC

lemma FarHyp.int_fderiv {u : V → ℂ} {e : ℝ} (h : FarHyp u e) : Integrable (fderiv ℝ u) := by
  have := h.int 1
  refine this.congr' (h.smooth.continuous_fderiv (by simp)).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  simp

lemma FarHyp.int0 {u : V → ℂ} {e : ℝ} (h : FarHyp u e) : Integrable u := by
  have := h.int 0
  refine this.congr' h.smooth.continuous.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  simp

/-- `∂_e u` again satisfies the integrability needed for `fourier_dirD` (one derivative). -/
lemma FarHyp.dirD_int {u : V → ℂ} {e : ℝ} (h : FarHyp u e) (v : V) :
    Integrable (dirD v u) ∧ Integrable (fderiv ℝ (dirD v u)) := by
  have hs := contDiff_dirD h.smooth v
  obtain ⟨C1, hC1⟩ := h.bd0 1
  obtain ⟨C2, hC2⟩ := h.bd0 2
  have i0 := integrable_of_norm_iter hs h.dim_lt 0 (C := ‖v‖ * C1) fun x => by
    refine (norm_iter_dirD_le h.smooth v 0 x).trans ?_
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hC1 x) (norm_nonneg _)
  have i1 := integrable_of_norm_iter hs h.dim_lt 1 (C := ‖v‖ * C2) fun x => by
    refine (norm_iter_dirD_le h.smooth v 1 x).trans ?_
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hC2 x) (norm_nonneg _)
  constructor
  · exact i0.congr' hs.continuous.aestronglyMeasurable (Eventually.of_forall fun x => by simp)
  · exact i1.congr' (hs.continuous_fderiv (by simp)).aestronglyMeasurable
      (Eventually.of_forall fun x => by simp)

lemma fourier_finset_sum {ι : Type*} (s : Finset ι) (g : ι → V → ℂ) (hg : ∀ i ∈ s, Integrable (g i))
    (w : V) : 𝓕 (∑ i ∈ s, g i) w = ∑ i ∈ s, 𝓕 (g i) w := by
  simp only [Real.fourier_eq, Finset.sum_apply, Finset.smul_sum]
  exact integral_finsetSum _ fun i hi =>
    (VectorFourier.fourierIntegral_convergent_iff (L := innerₗ V) Real.continuous_fourierChar
        (continuous_fst.inner continuous_snd) w).2 (hg i hi)

lemma integrable_dirD_of {v : V → ℂ} (hv : ContDiff ℝ ∞ v) (h1 : Integrable (fderiv ℝ v)) (e : V) :
    Integrable (dirD e v) :=
  (h1.norm.mul_const ‖e‖).mono' (contDiff_dirD hv e).continuous.aestronglyMeasurable
    (Eventually.of_forall fun x => (fderiv ℝ v x).le_opNorm e)

/-- **`𝓕(Δu)(ξ) = -4π²|ξ|² 𝓕u(ξ)`.** -/
lemma fourier_lapOf {u : V → ℂ} {e : ℝ} (h : FarHyp u e) (w : V) :
    𝓕 (lapOf u) w = ((-(4 * π ^ 2 * ‖w‖ ^ 2) : ℝ) : ℂ) * 𝓕 u w := by
  set b := stdOrthonormalBasis ℝ V
  have hint : ∀ i, Integrable (dirD (b i) (dirD (b i) u)) := fun i =>
    integrable_dirD_of (contDiff_dirD h.smooth _) (h.dirD_int (b i)).2 _
  rw [lapOf, fourier_finset_sum _ _ fun i _ => hint i]
  have hi : ∀ i, 𝓕 (dirD (b i) (dirD (b i) u)) w =
      ((-(4 * π ^ 2 * (⟪w, b i⟫_ℝ * ⟪b i, w⟫_ℝ)) : ℝ) : ℂ) * 𝓕 u w := by
    intro i
    rw [fourier_dirD (h.dirD_int (b i)).1 ((contDiff_dirD h.smooth _).differentiable (by simp))
      (h.dirD_int (b i)).2, fourier_dirD h.int0 (h.smooth.differentiable (by simp)) h.int_fderiv,
      real_inner_comm (b i) w]
    push_cast
    ring_nf
    rw [Complex.I_sq]; ring
  rw [Finset.sum_congr rfl fun i _ => hi i, ← Finset.sum_mul]
  congr 1
  have := b.sum_inner_mul_inner w w
  rw [real_inner_self_eq_norm_sq] at this
  rw [← this]; push_cast
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]

lemma contDiff_lapOf {u : V → ℂ} (hs : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (lapOf u) := by
  rw [show lapOf u = fun x => ∑ i, dirD (stdOrthonormalBasis ℝ V i) (dirD (stdOrthonormalBasis ℝ V i) u) x
    from funext fun x => Finset.sum_apply _ _ _]
  exact ContDiff.sum fun i _ => contDiff_dirD (contDiff_dirD hs _) _

lemma norm_iter_lapOf_le {u : V → ℂ} (hs : ContDiff ℝ ∞ u) (n : ℕ) (x : V) :
    ‖iteratedFDeriv ℝ n (lapOf u) x‖ ≤ Module.finrank ℝ V * ‖iteratedFDeriv ℝ (n + 2) u x‖ := by
  unfold lapOf
  rw [iteratedFDeriv_sum_apply fun i _ => ((contDiff_dirD (contDiff_dirD hs _) _).contDiffAt).of_le
    (by exact_mod_cast le_top)]
  refine (norm_sum_le _ _).trans ?_
  have hb : ∀ i, ‖stdOrthonormalBasis ℝ V i‖ = 1 := fun i => (stdOrthonormalBasis ℝ V).orthonormal.1 i
  have : ∀ i ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ V))),
      ‖iteratedFDeriv ℝ n (dirD (stdOrthonormalBasis ℝ V i) (dirD (stdOrthonormalBasis ℝ V i) u)) x‖ ≤
        ‖iteratedFDeriv ℝ (n + 2) u x‖ := fun i _ => by
    refine (norm_iter_dirD_le (contDiff_dirD hs _) _ n x).trans ?_
    rw [hb, one_mul]
    refine (norm_iter_dirD_le hs _ (n + 1) x).trans ?_
    rw [hb, one_mul]
  refine (Finset.sum_le_sum this).trans ?_
  simp

/-- The smooth multiplier `(1 - ζ_{1/8}) |ξ|^{-2}`. -/
def farChi (x : V) : ℝ := (1 - gceCut (1 / 8) x) * ‖x‖ ^ (-2 : ℝ)

lemma contDiff_farChi : ContDiff ℝ ∞ (farChi (V := V)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : ‖x‖ < 1 / 16
  · have hev : farChi (V := V) =ᶠ[nhds x] fun _ => 0 := by
      have hm : {y : V | ‖y‖ < 1 / 16} ∈ nhds x := isOpen_lt continuous_norm continuous_const |>.mem_nhds hx
      filter_upwards [hm] with y hy
      rw [farChi, gceCut_one (show (0 : ℝ) < 1 / 8 by norm_num) (show ‖y‖ ≤ 1 / 8 / 2 by linarith)]; simp
    exact (contDiffAt_const).congr_of_eventuallyEq hev
  · have hx0 : x ≠ 0 := fun h => by simp [h] at hx
    exact (contDiffAt_const.sub (gceCut_contDiff _).contDiffAt).mul
      ((contDiffAt_norm ℝ hx0).rpow_const_of_ne (norm_ne_zero_iff.2 hx0))

lemma farChi_ev {ξ : V} (hξ : 1 / 8 < ‖ξ‖) : farChi (V := V) =ᶠ[nhds ξ] fun y => ‖y‖ ^ (-2 : ℝ) := by
  have hm : {y : V | 1 / 8 < ‖y‖} ∈ nhds ξ := isOpen_lt continuous_const continuous_norm |>.mem_nhds hξ
  filter_upwards [hm] with y hy
  rw [farChi, gceCut_zero (show (0 : ℝ) < 1 / 8 by norm_num) hy.le]; simp

lemma farChi_deriv_bound : ∃ C, 0 ≤ C ∧ ∀ i ≤ 2, ∀ ξ : V, (2 * π)⁻¹ ≤ ‖ξ‖ →
    ‖iteratedFDeriv ℝ i (farChi (V := V)) ξ‖ ≤ C := by
  obtain ⟨C0, hC0, hC⟩ := norm_iteratedFDeriv_rpow_norm (V := V) (-2) 2
  have h2π : (0 : ℝ) < (2 * π)⁻¹ := by positivity
  have h2π1 : (2 * π)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  have h8 : (1 : ℝ) / 8 < (2 * π)⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) (by positivity)]; linarith [Real.pi_lt_d2]
  refine ⟨C0 * ((2 * π)⁻¹) ^ (-4 : ℝ), by positivity, fun i hi ξ hξ => ?_⟩
  have hξ0 : ξ ≠ 0 := fun h => by rw [h, norm_zero] at hξ; linarith
  rw [((farChi_ev (h8.trans_le hξ)).iteratedFDeriv ℝ i).eq_of_nhds]
  refine (hC i hi ξ hξ0).trans (mul_le_mul_of_nonneg_left ?_ hC0)
  refine (rpow_le_rpow_of_nonpos h2π hξ (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])).trans ?_
  refine rpow_le_rpow_of_exponent_ge h2π h2π1 ?_
  have : (i : ℝ) ≤ 2 := by exact_mod_cast hi
  linarith

/-- **Local representation of `𝓕u` off the origin**: `𝓕u = χ · G` near every `|ξ| > 1/8`, where `G` is `C²` and
`|ξ|^N ‖D^k G(ξ)‖` is bounded for every `N`, `k ≤ 2`. -/
lemma far_local {u : V → ℂ} {e : ℝ} (h : FarHyp u e) : ∃ G : V → ℂ, ContDiff ℝ 2 G ∧
    (∀ N : ℕ, ∃ Q, 0 ≤ Q ∧ ∀ k ≤ 2, ∀ ξ : V, ‖ξ‖ ^ N * ‖iteratedFDeriv ℝ k G ξ‖ ≤ Q) ∧
    ∀ ξ : V, 1 / 8 < ‖ξ‖ → 𝓕 u =ᶠ[nhds ξ] fun η => farChi η • G η := by
  set c : ℂ := ((-(4 * π ^ 2)) : ℂ)⁻¹
  set H := 𝓕 (lapOf u)
  have hls := contDiff_lapOf h.smooth
  have hmom : ∀ k n : ℕ, k ≤ 2 → Integrable (fun v => ‖v‖ ^ k * ‖iteratedFDeriv ℝ n (lapOf u) v‖) := by
    intro k n hk
    obtain ⟨C, hC⟩ := h.bd2 n
    refine ((integrable_one_add_norm h.dim_lt).const_mul (Module.finrank ℝ V * C)).mono'
      ((continuous_norm.pow k).mul (hls.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
        |>.aestronglyMeasurable) (Eventually.of_forall fun v => ?_)
    have h1 : 1 ≤ 1 + ‖v‖ := by linarith [norm_nonneg v]
    have hp : ‖v‖ ^ k ≤ (1 + ‖v‖) ^ (2 : ℝ) := by
      rw [rpow_two]
      exact (pow_le_pow_left₀ (norm_nonneg v) (by linarith) k).trans (pow_le_pow_right₀ h1 hk)
    have hC0 : 0 ≤ Module.finrank ℝ V * C * (1 + ‖v‖) ^ (-(e + 2)) := by
      have := (norm_iter_lapOf_le h.smooth n v).trans
        (mul_le_mul_of_nonneg_left (hC v) (Nat.cast_nonneg _))
      rw [← mul_assoc] at this
      exact (norm_nonneg _).trans this
    rw [norm_mul, norm_norm, norm_pow, norm_norm]
    calc ‖v‖ ^ k * ‖iteratedFDeriv ℝ n (lapOf u) v‖
        ≤ (1 + ‖v‖) ^ (2 : ℝ) * (Module.finrank ℝ V * C * (1 + ‖v‖) ^ (-(e + 2))) := by
          refine mul_le_mul hp ?_ (norm_nonneg _) (by positivity)
          rw [mul_assoc]
          exact (norm_iter_lapOf_le h.smooth n v).trans
            (mul_le_mul_of_nonneg_left (hC v) (Nat.cast_nonneg _))
      _ = Module.finrank ℝ V * C * (1 + ‖v‖) ^ (-e) := by
          rw [mul_left_comm, ← rpow_add (by linarith)]; ring_nf
  refine ⟨c • H, ?_, ?_, ?_⟩
  · refine ContDiff.const_smul c (Real.contDiff_fourier (N := 2) fun n hn => ?_)
    have := hmom n 0 (by exact_mod_cast hn)
    simpa only [norm_iteratedFDeriv_zero] using this
  · intro N
    have key : ∀ k ≤ 2, ∃ Q, 0 ≤ Q ∧ ∀ ξ : V, ‖ξ‖ ^ N * ‖iteratedFDeriv ℝ k H ξ‖ ≤ Q := by
      intro k hk
      refine ⟨_, ?_, fun ξ => Real.pow_mul_norm_iteratedFDeriv_fourier_le (K := 2) (N := N)
        (hls.of_le (by exact_mod_cast le_top)) (fun k n hk _ => hmom k n (by exact_mod_cast hk))
        (k := k) (n := N) (by exact_mod_cast hk) le_rfl ξ⟩
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ => integral_nonneg fun v => ?_)
      positivity
    choose Q hQ0 hQ using key
    refine ⟨‖c‖ * ∑ k ∈ Finset.range 3, (if hk : k ≤ 2 then Q k hk else 0), by
      refine mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun k _ => ?_)
      split_ifs <;> simp [hQ0], fun k hk ξ => ?_⟩
    have hca : ContDiffAt ℝ k H ξ := ((Real.contDiff_fourier (N := 2) fun n hn => by
      simpa only [norm_iteratedFDeriv_zero] using hmom n 0 (by exact_mod_cast hn)).of_le
        (by exact_mod_cast hk)).contDiffAt
    rw [iteratedFDeriv_const_smul_apply hca, norm_smul, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (hQ k hk ξ).trans ?_
    have hmem : k ∈ Finset.range 3 := Finset.mem_range.2 (by omega)
    refine le_trans (le_of_eq (dite_eq_left_iff.2 (fun h => absurd hk h)).symm) (Finset.single_le_sum (f := fun k =>
      if hk : k ≤ 2 then Q k hk else 0) (fun j _ => ?_) hmem)
    split_ifs <;> simp [hQ0]
  · intro ξ hξ
    have hm : {y : V | 1 / 8 < ‖y‖} ∈ nhds ξ := isOpen_lt continuous_const continuous_norm |>.mem_nhds hξ
    filter_upwards [hm] with η hη
    have hη0 : 0 < ‖η‖ := by linarith
    rw [farChi, gceCut_zero (show (0 : ℝ) < 1 / 8 by norm_num) hη.le]
    simp only [sub_zero, one_mul, Pi.smul_apply, H, c, fourier_lapOf h η]
    rw [rpow_neg hη0.le, rpow_two, Complex.real_smul, smul_eq_mul]
    have : (4 : ℂ) * (π : ℂ) ^ 2 ≠ 0 := by
      have := Real.pi_pos; exact mul_ne_zero (by norm_num) (pow_ne_zero _ (by exact_mod_cast this.ne'))
    have hn : ((‖η‖ : ℂ)) ≠ 0 := by exact_mod_cast hη0.ne'
    push_cast
    field_simp

lemma one_eighth_lt {ξ : V} (hξ : (2 * π)⁻¹ ≤ ‖ξ‖) : 1 / 8 < ‖ξ‖ := by
  have h8 : (1 : ℝ) / 8 < (2 * π)⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) (by positivity)]; linarith [Real.pi_lt_d2]
  linarith

theorem far_fourier_bound {u : V → ℂ} {e : ℝ} (h : FarHyp u e) (N : ℕ) : ∃ K, 0 ≤ K ∧ ∀ k ≤ 2,
    ∀ ξ : V, (2 * π)⁻¹ ≤ ‖ξ‖ → ‖iteratedFDeriv ℝ k (𝓕 u) ξ‖ ≤ K * ‖ξ‖ ^ (-(N : ℝ)) := by
  obtain ⟨G, hG, hGb, hev⟩ := far_local h
  obtain ⟨Q, hQ0, hQ⟩ := hGb N
  obtain ⟨Cχ, hCχ0, hCχ⟩ := farChi_deriv_bound (V := V)
  refine ⟨4 * Cχ * Q, by positivity, fun k hk ξ hξ => ?_⟩
  have h8 := one_eighth_lt hξ
  have hξ0 : 0 < ‖ξ‖ := by linarith
  have hGj : ∀ j ≤ 2, ‖iteratedFDeriv ℝ j G ξ‖ ≤ Q * ‖ξ‖ ^ (-(N : ℝ)) := fun j hj => by
    rw [rpow_neg hξ0.le, rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    exact hQ j hj ξ
  rw [((hev ξ h8).iteratedFDeriv ℝ k).eq_of_nhds]
  refine (norm_iteratedFDeriv_smul_le (contDiff_farChi.of_le (by simp)) hG ξ
    (by exact_mod_cast hk)).trans ?_
  have hX : 0 ≤ Q * ‖ξ‖ ^ (-(N : ℝ)) := by positivity
  calc _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (Cχ * (Q * ‖ξ‖ ^ (-(N : ℝ)))) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' := Finset.mem_range.1 hi
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hCχ i (by omega) ξ hξ) (hGj (k - i) (by omega))
          (norm_nonneg _) hCχ0) (Nat.cast_nonneg _)
    _ = 2 ^ k * (Cχ * (Q * ‖ξ‖ ^ (-(N : ℝ)))) := by
        rw [← Finset.sum_mul]; congr 1; exact_mod_cast Nat.sum_range_choose k
    _ ≤ 4 * (Cχ * (Q * ‖ξ‖ ^ (-(N : ℝ)))) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        calc (2 : ℝ) ^ k ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) hk
          _ = 4 := by norm_num
    _ = 4 * Cχ * Q * ‖ξ‖ ^ (-(N : ℝ)) := by ring

/-- **Rapid decay of `D^k \hat u`, `k ≤ 2`, on `|w| ≥ 1`.** -/
theorem far_paperFT_deriv_bound {u : V → ℂ} {e : ℝ} (h : FarHyp u e) (M : ℝ) :
    ∃ C, ∀ k ≤ 2, ∀ w : V, 1 ≤ ‖w‖ → ‖iteratedFDeriv ℝ k (paperFT u) w‖ ≤ C * ‖w‖ ^ (-M) := by
  obtain ⟨K, hK0, hK⟩ := far_fourier_bound h ⌈M⌉₊
  refine ⟨K * (2 * π) ^ (⌈M⌉₊ : ℝ), fun k hk w hw => ?_⟩
  refine (paperFT_iter_bound (hK k hk) w hw).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact rpow_le_rpow_of_exponent_le hw (by linarith [Nat.le_ceil M])

theorem far_paperFT_contDiffAt {u : V → ℂ} {e : ℝ} (h : FarHyp u e) {w : V} (hw : 1 ≤ ‖w‖) :
    ContDiffAt ℝ 2 (paperFT u) w := by
  obtain ⟨G, hG, -, hev⟩ := far_local h
  have hξ : (2 * π)⁻¹ ≤ ‖scaleEquiv V w‖ := by
    rw [scaleEquiv_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    nlinarith [inv_pos.2 (show (0 : ℝ) < 2 * π by positivity)]
  have hF : ContDiffAt ℝ 2 (𝓕 u) (scaleEquiv V w) :=
    (((contDiff_farChi (V := V)).of_le (by simp)).smul hG).contDiffAt.congr_of_eventuallyEq
      (hev _ (one_eighth_lt hξ))
  rw [paperFT_eq_comp]
  exact hF.comp w (scaleEquiv V).contDiff.contDiffAt

end GaussianLean
