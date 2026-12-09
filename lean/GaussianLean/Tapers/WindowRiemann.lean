import Mathlib
import GaussianLean.Tapers.DiscreteTaper
import GaussianLean.Tapers.ModulatedWindow
import GaussianLean.Fourier.Tiling
import GaussianLean.Fourier.FourierDecay

/-!
# Riemann sums for the lattice sum `T_h`, and a uniform lower bound for the window mass
(paper: Section `app:grid`, item 1 of "Uniform versions" (`χ̂_h = χ̂ + O(h^M)` on the period
cell) and item 2 ("the integral is positive because `χ̂ ≢ 0` on any open set"); "`χ̂_h → χ̂` uniformly on compact
sets", paragraph after the uniform items)

* `riemann_real`: for `F` Lipschitz (constant `Lp`) vanishing off `B(0,ρ)`, `0 < h ≤ 1`,
  `|h^d ∑_m F(hm) - ∫F| ≤ h K_{d,ρ} Lp` (cell tiling, `lattice_sum_comparison_cells`).
* `latticeFT_sub_invFT_le`: `|T_h(η) - χ̌(η)| ≤ C(1+|η|) h`, `χ̌(η) = ∫χ(x)e^{iη·x}dx` (`paperInvFT`).
* `exists_invFT_ne_zero`: `χ̌ ≢ 0` if `χ ≢ 0` (Fourier inversion).
* `windowMass_lower`: for every `s`, there are `c > 0`, `h₀ > 0` with `∫(1+|η|)^{-s}|T_h(η)|² ≥ c` for `0 < h ≤ h₀`.
(The paper's rate `O(h^M)` is not needed; `O(h)` suffices for the lower bound.)
-/

open MeasureTheory Real Metric FourierTransform
open scoped RealInnerProductSpace

namespace GaussianLean

variable {d : ℕ}

lemma lcPt_eq_latticePt (a : ℝ) (m : Fin d → ℤ) : lcPt d a m = latticePt d a m := rfl

lemma hasCompactSupport_of_suppIn {F : Freq d → ℝ} {ρ : ℝ} (hF : SuppIn F ρ) : HasCompactSupport F :=
  HasCompactSupport.intro (isCompact_closedBall 0 ρ) fun x hx => by
    by_contra h; exact hx (mem_closedBall_zero_iff.2 (hF x h))

lemma zero_of_suppIn {F : Freq d → ℝ} {ρ : ℝ} (hF : SuppIn F ρ) {x : Freq d} (hx : ρ < ‖x‖) : F x = 0 := by
  by_contra h; exact absurd (hF x h) (not_le.2 hx)

/-- **Riemann sums** for a Lipschitz function supported in a ball. -/
theorem riemann_real {F : Freq d → ℝ} {ρ Lp h : ℝ} (hρ : 0 ≤ ρ) (hF : SuppIn F ρ) (hLp : 0 ≤ Lp)
    (hLip : ∀ x y, |F x - F y| ≤ Lp * ‖x - y‖) (hh : 0 < h) (hh1 : h ≤ 1) :
    |h ^ d * ∑ m ∈ box d ⌈ρ / h⌉₊, F (latticePt d h m) - ∫ x, F x| ≤
      h * (√d / 2 * (2 * (ρ + 2 * √d + 1) + 3) ^ d * Lp) := by
  classical
  set R := ρ + √d + 1
  set ρc := h * √d / 2
  have hsd : 0 ≤ √(d : ℝ) := Real.sqrt_nonneg _
  have hρc : ρc ≤ √d / 2 := by
    simp only [ρc]; have := mul_le_mul_of_nonneg_right hh1 hsd; linarith
  have hρc0 : 0 ≤ ρc := by positivity
  set n := ⌈(R + √d) / h⌉₊
  set Ω : Set (Freq d) := closedBall 0 R
  have hcont : Continuous F := by
    refine continuous_iff_continuousAt.2 fun x => Metric.continuousAt_iff.2 fun ε hε => ?_
    refine ⟨ε / (Lp + 1), by positivity, fun y hy => ?_⟩
    rw [Real.dist_eq]
    calc |F y - F x| ≤ Lp * ‖y - x‖ := hLip y x
      _ ≤ Lp * (ε / (Lp + 1)) := mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact hy.le) hLp
      _ < ε := by rw [mul_div_assoc']; rw [div_lt_iff₀ (by positivity)]; nlinarith
  have hFi : Integrable F := hcont.integrable_of_hasCompactSupport (hasCompactSupport_of_suppIn hF)
  set S := (box d n).filter fun m => (closedBall (lcPt d h m) ρc ∩ closure Ω).Nonempty
  set B := (box d n).filter fun m => (closedBall (lcPt d h m) ρc ∩ frontier Ω).Nonempty
  have hbox : ∀ m, ‖latticePt d h m‖ ≤ R + √d → m ∈ box d n := fun m hm => mem_box_of_norm_le hh hm
  have hnear : ∀ m, (closedBall (lcPt d h m) ρc ∩ closure Ω).Nonempty → ‖latticePt d h m‖ ≤ R + √d := by
    rintro m ⟨z, hz1, hz2⟩
    rw [closure_closedBall, mem_closedBall_zero_iff] at hz2
    rw [mem_closedBall, dist_eq_norm] at hz1
    have := norm_sub_norm_le (lcPt d h m) z
    rw [norm_sub_rev] at this
    rw [← lcPt_eq_latticePt]; linarith
  have hS_in : ∀ m, closedBall (lcPt d h m) ρc ⊆ Ω → m ∈ S := by
    intro m hm
    have hc : lcPt d h m ∈ closedBall (lcPt d h m) ρc ∩ closure Ω :=
      ⟨mem_closedBall_self hρc0, subset_closure (hm (mem_closedBall_self hρc0))⟩
    exact Finset.mem_filter.2 ⟨hbox m (hnear m ⟨_, hc⟩), ⟨_, hc⟩⟩
  have hS_out : ∀ m ∈ S, (closedBall (lcPt d h m) ρc ∩ closure Ω).Nonempty :=
    fun m hm => (Finset.mem_filter.1 hm).2
  have hB : ∀ m, (closedBall (lcPt d h m) ρc ∩ frontier Ω).Nonempty → m ∈ B := by
    rintro m ⟨z, hz1, hz2⟩
    refine Finset.mem_filter.2 ⟨hbox m (hnear m ⟨z, hz1, frontier_subset_closure hz2⟩), ⟨z, hz1, hz2⟩⟩
  have hG : ∀ m ∈ S, ∀ ω ∈ latticeCell d h m, |F ω - F (lcPt d h m)| ≤ ρc * Lp := by
    intro m _ ω hω
    have h1 := latticeCell_subset_closedBall hh m hω
    rw [mem_closedBall, dist_eq_norm] at h1
    exact (hLip _ _).trans (by rw [mul_comm ρc]; exact mul_le_mul_of_nonneg_left h1 hLp)
  have hFs : ∀ m ∈ B, ∀ ω ∈ latticeCell d h m, |F ω| ≤ 0 := by
    intro m hm ω hω
    obtain ⟨z, hz1, hz2⟩ := (Finset.mem_filter.1 hm).2
    have hzR : ‖z‖ = R := by
      have := frontier_closedBall_subset_sphere hz2; rwa [mem_sphere_zero_iff_norm] at this
    have h1 := latticeCell_subset_closedBall hh m hω
    rw [mem_closedBall, dist_eq_norm] at h1 hz1
    have h2 : ‖z - ω‖ ≤ 2 * ρc := by
      have := norm_sub_le (z - lcPt d h m) (ω - lcPt d h m)
      rw [sub_sub_sub_cancel_right] at this
      have hρcd : ρc = h * √d / 2 := rfl
      linarith
    have hR : R = ρ + √d + 1 := rfl
    have h3 : ρ < ‖ω‖ := by
      have := norm_sub_norm_le z ω; linarith
    rw [zero_of_suppIn hF h3, abs_zero]
  have hmain := lattice_sum_comparison_cells hh (Ω := Ω) measurableSet_closedBall S B hS_in hS_out hB
    (F := F) (W := Set.univ) hFi.integrableOn (Set.subset_univ _) (fun _ _ => Set.subset_univ _)
    (fun _ _ => Set.subset_univ _) (fun _ => Lp) (fun _ => 0) hG hFs
  simp only [Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul] at hmain
  -- the set integral is the integral
  have hΩ : ∫ ω in Ω, F ω = ∫ ω, F ω :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      have hx' : R < ‖x‖ := by simpa [Ω] using hx
      have hR : R = ρ + √d + 1 := rfl
      exact zero_of_suppIn hF (by linarith)
  -- the sums agree
  have hsum : ∑ m ∈ S, F (lcPt d h m) = ∑ m ∈ box d ⌈ρ / h⌉₊, F (latticePt d h m) := by
    have z1 : ∀ m ∉ S, F (latticePt d h m) = 0 := by
      intro m hm
      by_contra hne
      have hn := hF _ hne
      apply hm
      refine hS_in m fun ω hω => ?_
      rw [mem_closedBall, dist_eq_norm] at hω
      rw [mem_closedBall_zero_iff]
      have := norm_le_norm_add_norm_sub' ω (lcPt d h m)
      rw [lcPt_eq_latticePt] at this hω
      linarith
    have z2 : ∀ m ∉ box d ⌈ρ / h⌉₊, F (latticePt d h m) = 0 := by
      intro m hm; by_contra hne; exact hm (mem_box_of_norm_le hh (hF _ hne))
    show ∑ m ∈ S, F (latticePt d h m) = _
    have t1 : ∑' m, F (latticePt d h m) = ∑ m ∈ S, F (latticePt d h m) := tsum_eq_sum z1
    have t2 : ∑' m, F (latticePt d h m) = ∑ m ∈ box d ⌈ρ / h⌉₊, F (latticePt d h m) := tsum_eq_sum z2
    rw [← t1, t2]
  rw [hsum, hΩ] at hmain
  have hpos : 0 < h ^ d := pow_pos hh d
  have hcard : (h ^ d) * (S.card : ℝ) ≤ (2 * (ρ + 2 * √d + 1) + 3) ^ d := by
    have hc1 : (S.card : ℝ) ≤ (2 * n + 1) ^ d := by
      have := Finset.card_filter_le (box d n) fun m => (closedBall (lcPt d h m) ρc ∩ closure Ω).Nonempty
      rw [card_box] at this; exact_mod_cast this
    have hn : (n : ℝ) ≤ (R + √d) / h + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : h * (2 * (n : ℝ) + 1) ≤ 2 * (ρ + 2 * √d + 1) + 3 := by
      have : h * (n : ℝ) ≤ R + √d + h := by
        calc h * (n : ℝ) ≤ h * ((R + √d) / h + 1) := mul_le_mul_of_nonneg_left hn hh.le
          _ = R + √d + h := by field_simp
      simp only [R] at this; nlinarith
    calc h ^ d * (S.card : ℝ) ≤ h ^ d * (2 * n + 1) ^ d := mul_le_mul_of_nonneg_left hc1 hpos.le
      _ = (h * (2 * n + 1)) ^ d := by rw [mul_pow]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h2 d
  have e : h ^ d * ∑ m ∈ box d ⌈ρ / h⌉₊, F (latticePt d h m) - ∫ x, F x =
      h ^ d * (∑ m ∈ box d ⌈ρ / h⌉₊, F (latticePt d h m) - (h ^ d)⁻¹ * ∫ ω, F ω) := by
    field_simp
  rw [e, abs_mul, abs_of_pos hpos]
  calc h ^ d * |∑ m ∈ box d ⌈ρ / h⌉₊, F (latticePt d h m) - (h ^ d)⁻¹ * ∫ ω, F ω|
      ≤ h ^ d * (ρc * ((S.card : ℝ) * Lp)) := mul_le_mul_of_nonneg_left hmain hpos.le
    _ = h * √d / 2 * Lp * (h ^ d * (S.card : ℝ)) := by simp only [ρc]; ring
    _ ≤ h * √d / 2 * Lp * (2 * (ρ + 2 * √d + 1) + 3) ^ d :=
        mul_le_mul_of_nonneg_left hcard (by positivity)
    _ = _ := by ring

/-- Lipschitz bound for `χ(x) cos⟪η,x⟫` and `χ(x) sin⟪η,x⟫`. -/
lemma lip_modulated {χ : Freq d → ℝ} {L1 B0 : ℝ} (hL : ∀ x y, |χ x - χ y| ≤ L1 * ‖x - y‖)
    (hB : ∀ x, |χ x| ≤ B0) (η : Freq d) (trig : ℝ → ℝ) (htrig : ∀ a, |trig a| ≤ 1)
    (htl : ∀ a b, |trig a - trig b| ≤ |a - b|) (x y : Freq d) :
    |χ x * trig ⟪η, x⟫ - χ y * trig ⟪η, y⟫| ≤ (L1 + B0 * ‖η‖) * ‖x - y‖ := by
  have e : χ x * trig ⟪η, x⟫ - χ y * trig ⟪η, y⟫ =
      (χ x - χ y) * trig ⟪η, x⟫ + χ y * (trig ⟪η, x⟫ - trig ⟪η, y⟫) := by ring
  have h1 : |trig ⟪η, x⟫ - trig ⟪η, y⟫| ≤ ‖η‖ * ‖x - y‖ := by
    refine (htl _ _).trans ?_
    rw [← inner_sub_right]; exact abs_real_inner_le_norm _ _
  have hB0 : 0 ≤ B0 := (abs_nonneg _).trans (hB 0)
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have := mul_le_mul (hL x y) (htrig ⟪η, x⟫) (abs_nonneg _) (by
    have := (abs_nonneg _).trans (hL x y); exact this)
  have := mul_le_mul (hB y) h1 (abs_nonneg _) hB0
  nlinarith

/-- **Riemann sums for the lattice sum**: `|T_h(η) - χ̌(η)| ≤ C(1+|η|)h`, `χ̌(η) = ∫χ(x)e^{iη·x}dx`. -/
theorem latticeFT_sub_invFT_le {χ : Freq d → ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (hs : HasCompactSupport χ) :
    ∃ C, ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ η : Freq d,
      ‖latticeFT χ h η - paperInvFT (fun x => (χ x : ℂ)) η‖ ≤ C * (1 + ‖η‖) * h := by
  obtain ⟨ρ0, hρ0⟩ := hs.isCompact.isBounded.subset_closedBall 0
  set ρ := max ρ0 0
  have hρ : 0 ≤ ρ := le_max_right _ _
  have hsupp : SuppIn χ ρ := fun x hx => by
    have := hρ0 (subset_tsupport χ hx)
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact this.trans (le_max_left _ _)
  obtain ⟨B0, hB0⟩ := hχ.continuous.bounded_above_of_compact_support hs
  obtain ⟨L1, hL1⟩ := (hχ.continuous_fderiv (by simp)).bounded_above_of_compact_support (hs.fderiv (𝕜 := ℝ))
  have hdiff : Differentiable ℝ χ := hχ.differentiable (by simp)
  have hL : ∀ x y, |χ x - χ y| ≤ L1 * ‖x - y‖ := fun x y => by
    have := Convex.norm_image_sub_le_of_norm_fderiv_le (f := χ) (s := Set.univ)
      (fun z _ => hdiff z) (fun z _ => hL1 z) convex_univ (Set.mem_univ y) (Set.mem_univ x)
    rwa [Real.norm_eq_abs] at this
  have hB : ∀ x, |χ x| ≤ B0 := fun x => by rw [← Real.norm_eq_abs]; exact hB0 x
  have hB00 : 0 ≤ B0 := (abs_nonneg _).trans (hB 0)
  have hL10 : 0 ≤ L1 := (norm_nonneg _).trans (hL1 0)
  set K := √d / 2 * (2 * (ρ + 2 * √d + 1) + 3) ^ d
  have hK : 0 ≤ K := by positivity
  refine ⟨2 * K * (L1 + B0), fun h hh hh1 η => ?_⟩
  set Fr : Freq d → ℝ := fun x => χ x * Real.cos ⟪η, x⟫
  set Fi : Freq d → ℝ := fun x => χ x * Real.sin ⟪η, x⟫
  have hsr : SuppIn Fr ρ := fun x hx => hsupp x (fun h0 => hx (by simp [Fr, h0]))
  have hsi : SuppIn Fi ρ := fun x hx => hsupp x (fun h0 => hx (by simp [Fi, h0]))
  have hLp : 0 ≤ L1 + B0 * ‖η‖ := by positivity
  have hr := riemann_real hρ hsr hLp (lip_modulated hL hB η Real.cos Real.abs_cos_le_one
    Real.abs_cos_sub_cos_le) hh hh1
  have hi := riemann_real hρ hsi hLp (lip_modulated hL hB η Real.sin Real.abs_sin_le_one
    Real.abs_sin_sub_sin_le) hh hh1
  change |_| ≤ h * (K * (L1 + B0 * ‖η‖)) at hr hi
  -- real and imaginary parts
  set G : Freq d → ℂ := fun x => Complex.exp ((⟪x, η⟫ : ℂ) * Complex.I) * (χ x : ℂ)
  have hGc : Continuous G := by
    simp only [G]; exact (by fun_prop : Continuous fun x : Freq d => Complex.exp ((⟪x, η⟫ : ℂ) * Complex.I)).mul
      (Complex.continuous_ofReal.comp hχ.continuous)
  have hGi : Integrable G := hGc.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall 0 ρ) fun x hx => by
      have : χ x = 0 := by
        by_contra h0; exact hx (mem_closedBall_zero_iff.2 (hsupp x h0))
      simp [G, this])
  have hGre : ∀ x, (G x).re = Fr x := fun x => by
    simp only [G, Fr]; rw [mul_comm, Complex.re_ofReal_mul, mul_comm ((⟪x, η⟫ : ℂ)), exp_I_mul_re,
      real_inner_comm]
  have hGim : ∀ x, (G x).im = Fi x := fun x => by
    simp only [G, Fi]; rw [mul_comm, Complex.im_ofReal_mul, mul_comm ((⟪x, η⟫ : ℂ)), exp_I_mul_im,
      real_inner_comm]
  have hIre : (paperInvFT (fun x => (χ x : ℂ)) η).re = ∫ x, Fr x := by
    have := integral_re hGi; simp only [RCLike.re_to_complex] at this
    rw [paperInvFT]; change (∫ x, G x).re = _; rw [← this]; simp_rw [hGre]
  have hIim : (paperInvFT (fun x => (χ x : ℂ)) η).im = ∫ x, Fi x := by
    have := integral_im hGi; simp only [RCLike.im_to_complex] at this
    rw [paperInvFT]; change (∫ x, G x).im = _; rw [← this]; simp_rw [hGim]
  have hTre : (latticeFT χ h η).re = h ^ d * ∑ m ∈ box d ⌈ρ / h⌉₊, Fr (latticePt d h m) := by
    rw [latticeFT_eq_sum hh hsupp, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Complex.re_ofReal_mul, exp_I_mul_re]; simp only [Fr]; ring
  have hTim : (latticeFT χ h η).im = h ^ d * ∑ m ∈ box d ⌈ρ / h⌉₊, Fi (latticePt d h m) := by
    rw [latticeFT_eq_sum hh hsupp, Complex.im_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Complex.im_ofReal_mul, exp_I_mul_im]; simp only [Fi]; ring
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.sub_im, hTre, hTim, hIre, hIim]
  have hη : L1 + B0 * ‖η‖ ≤ (L1 + B0) * (1 + ‖η‖) := by nlinarith [norm_nonneg η]
  have : h * (K * (L1 + B0 * ‖η‖)) ≤ h * (K * ((L1 + B0) * (1 + ‖η‖))) := by gcongr
  nlinarith

/-- **`χ̌ ≢ 0`** for `χ ≢ 0` (Fourier inversion). -/
theorem exists_invFT_ne_zero {χ : Freq d → ℝ} (hc : Continuous χ) (hi : Integrable χ)
    (hne : ∃ x, χ x ≠ 0) : ∃ η, paperInvFT (fun x => (χ x : ℂ)) η ≠ 0 := by
  by_contra h
  push Not at h
  set φ : Freq d → ℂ := fun x => (χ x : ℂ)
  have hF : 𝓕 φ = 0 := by
    funext w
    have := h (-((2 * π) • w))
    rw [paperInvFT_eq_fourier] at this
    rwa [smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ (by positivity), one_smul] at this
  have hφc : Continuous φ := Complex.continuous_ofReal.comp hc
  have hφi : Integrable φ := hi.ofReal
  have hinv := hφc.fourierInv_fourier_eq hφi (by rw [hF]; exact integrable_zero _ _ _)
  rw [hF] at hinv
  obtain ⟨x, hx⟩ := hne
  have := congr_fun hinv x
  apply hx
  have h0 : (𝓕⁻ (0 : Freq d → ℂ)) x = 0 := by
    simp [Real.fourierInv_eq]
  rw [h0] at this
  have h2 : ((χ x : ℝ) : ℂ) = 0 := this.symm
  exact_mod_cast h2

lemma continuous_latticeFT {χ : Freq d → ℝ} {ρ h : ℝ} (hh : 0 < h) (hs : SuppIn χ ρ) :
    Continuous (latticeFT χ h) := by
  have : latticeFT χ h = fun η => ∑ m ∈ box d ⌈ρ / h⌉₊, ((h ^ d * χ (latticePt d h m) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (⟪η, latticePt d h m⟫ : ℂ)) := funext fun η => latticeFT_eq_sum hh hs η
  rw [this]; fun_prop

/-- **Uniform lower bound for the window mass**: for `χ ∈ C_c^∞`, `χ ≢ 0`, and `s > d`, there are `c > 0` and
`h₀ > 0` with `∫(1+|η|)^{-s}|T_h(η)|² dη ≥ c` for `0 < h ≤ h₀`. -/
theorem windowMass_lower {χ : Freq d → ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (hs : HasCompactSupport χ) (hne : ∃ x, χ x ≠ 0) {s : ℝ} (hsd : (d : ℝ) < s) :
    ∃ c > 0, ∃ h₀ > 0, ∀ h : ℝ, 0 < h → h ≤ h₀ →
      c ≤ ∫ η, (1 + ‖η‖) ^ (-s) * ‖latticeFT χ h η‖ ^ 2 := by
  have hs0 : 0 ≤ s := (Nat.cast_nonneg d).trans hsd.le
  set φ : Freq d → ℂ := fun x => (χ x : ℂ)
  have hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ := Complex.ofRealCLM.contDiff.comp hχ
  have hφs : HasCompactSupport φ := hs.comp_left Complex.ofReal_zero
  have hAc : Continuous (paperInvFT φ) := by
    have e : paperInvFT φ = fun η => 𝓕 φ (-((2 * π)⁻¹ • η)) := funext fun η => paperInvFT_eq_fourier φ η
    rw [e]
    exact (contDiff_fourier_of_compactSupport hφ hφs).continuous.comp (by fun_prop)
  obtain ⟨η0, hη0⟩ := exists_invFT_ne_zero hχ.continuous (hχ.continuous.integrable_of_hasCompactSupport hs) hne
  set a := ‖paperInvFT φ η0‖
  have ha : 0 < a := norm_pos_iff.2 hη0
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.1 hAc.continuousAt (a / 2) (by positivity)
  set r' := min r 1
  have hr' : 0 < r' := lt_min hr one_pos
  obtain ⟨C, hC⟩ := latticeFT_sub_invFT_le hχ hs
  set Q := 2 + ‖η0‖
  have hQ : 0 < Q := by positivity
  set h₀ := min 1 (a / (4 * (|C| + 1) * Q))
  have hh₀ : 0 < h₀ := lt_min one_pos (by positivity)
  set v := Q ^ (-s) * (a / 4) ^ 2
  set V := volume.real (ball η0 r')
  have hV : 0 < V := by
    simp only [V, measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos volume η0 hr').ne' measure_ball_lt_top.ne
  refine ⟨V * v, by positivity, h₀, hh₀, fun h hh hhh => ?_⟩
  have hh1 : h ≤ 1 := hhh.trans (min_le_left _ _)
  -- pointwise lower bound on the ball
  have hpt : ∀ η ∈ ball η0 r', v ≤ (1 + ‖η‖) ^ (-s) * ‖latticeFT χ h η‖ ^ 2 := by
    intro η hη
    have hd : dist η η0 < r' := hη
    have hn : ‖η‖ ≤ ‖η0‖ + 1 := by
      have := norm_le_norm_add_norm_sub' η η0
      rw [← dist_eq_norm] at this; linarith [min_le_right r 1]
    have hA : a / 2 < ‖paperInvFT φ η‖ := by
      have := hball (lt_of_lt_of_le hd (min_le_left _ _))
      rw [dist_eq_norm] at this
      have := norm_sub_norm_le (paperInvFT φ η0) (paperInvFT φ η)
      rw [norm_sub_rev] at this
      linarith
    have hE := hC h hh hh1 η
    have hE' : ‖latticeFT χ h η - paperInvFT φ η‖ ≤ a / 4 := by
      refine hE.trans ?_
      have h1 : C * (1 + ‖η‖) * h ≤ (|C| + 1) * Q * h := by
        have : C * (1 + ‖η‖) ≤ (|C| + 1) * Q := by
          have := le_abs_self C
          nlinarith [norm_nonneg η, abs_nonneg C]
        exact mul_le_mul_of_nonneg_right this hh.le
      have h2 : (|C| + 1) * Q * h ≤ a / 4 := by
        have : h ≤ a / (4 * (|C| + 1) * Q) := hhh.trans (min_le_right _ _)
        rw [le_div_iff₀ (by positivity)] at this; nlinarith
      linarith
    have hT : a / 4 ≤ ‖latticeFT χ h η‖ := by
      have := norm_sub_norm_le (paperInvFT φ η) (latticeFT χ h η)
      rw [norm_sub_rev] at this; linarith
    have hw : Q ^ (-s) ≤ (1 + ‖η‖) ^ (-s) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by simp only [Q]; linarith) (by linarith)
    have : (a / 4) ^ 2 ≤ ‖latticeFT χ h η‖ ^ 2 := pow_le_pow_left₀ (by positivity) hT 2
    exact mul_le_mul hw this (by positivity) (by positivity)
  -- integrability
  obtain ⟨ρ0, hρ0⟩ := hs.isCompact.isBounded.subset_closedBall 0
  have hsupp : SuppIn χ (max ρ0 0) := fun x hx => by
    have := hρ0 (subset_tsupport χ hx)
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact this.trans (le_max_left _ _)
  obtain ⟨B0, hB0⟩ := hχ.continuous.bounded_above_of_compact_support hs
  have hTb : ∀ η, ‖latticeFT χ h η‖ ^ 2 ≤ ((2 * max ρ0 0 + 3 * h) ^ d * B0) ^ 2 := fun η =>
    pow_le_pow_left₀ (norm_nonneg _) (norm_latticeFT_le hh (le_max_right _ _) hsupp
      (fun x => by rw [← Real.norm_eq_abs]; exact hB0 x) η) 2
  have hint : Integrable fun η : Freq d => (1 + ‖η‖) ^ (-s) * ‖latticeFT χ h η‖ ^ 2 :=
    integrable_mul_of_continuous_bdd (integrable_bracket hsd)
      ((continuous_latticeFT hh hsupp).norm.pow 2)
      (fun η => by rw [abs_of_nonneg (by positivity)]; exact hTb η)
  calc V * v = volume.real (ball η0 r') • v := by rw [smul_eq_mul]
    _ ≤ ∫ η in ball η0 r', (1 + ‖η‖) ^ (-s) * ‖latticeFT χ h η‖ ^ 2 :=
        setIntegral_ge_of_const_le measurableSet_ball measure_ball_lt_top.ne hpt hint.integrableOn
    _ ≤ ∫ η, (1 + ‖η‖) ^ (-s) * ‖latticeFT χ h η‖ ^ 2 :=
        setIntegral_le_integral hint (Filter.Eventually.of_forall fun η => by positivity)

end GaussianLean
