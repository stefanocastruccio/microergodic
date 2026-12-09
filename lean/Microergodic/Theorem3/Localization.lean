import Mathlib
import Microergodic.Theorem3.ContinuousModel
import GaussianLean.Fourier.LocalStationarity

/-!
# Lemmas `lem:loc` and `lem:locstat` on the frequency lattice, for the continuously observed field
(paper: Lemmas `lem:loc`, `lem:locstat`; proof of Theorem `thm:clt`, Step 2)

From `lem_loc_taper` and `lem_locstat` (which hold at all `k, ℓ ∈ ℝ^d`) and the identification of the data
covariances (`ContModelPaper.rSq_eq`, `pSq_eq`, `coefVar_eq`):
* `loc_r`: `|r_{kℓ}|² ≤ C(1+|k-ℓ|)^{-M}`, `M > 2d+2`; `loc_p`: `|p_{kℓ}|² ≤ C(1+|k+ℓ|)^{-M}`, `M > 2d`;
* `locstat`: `||r_{kℓ}|² - |ρ_χ(ℓ-k)|²| ≤ C(1+|ℓ-k|)^{-M}(1+|k|)^{-1}`, `M > d`;
* `rho_summable`: `∑_m |ρ_χ(m)|² < ∞`;
* `var_pos`, `B_pos`: `v_k > 0`, `B_0(k) > 0`; `B_neg`: `B_j(-k) = B_j(k)`;
* `coefVar_div_B0`: `v_k/B_0(k) = a(k)ᵀμ + v_{R̃}(k)/B_0(k)` (exact linear model).
-/

open MeasureTheory ProbabilityTheory Filter Matrix Complex GaussianLean Metric
open scoped Real Topology ComplexConjugate

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d J : ℕ}

lemma freqPt_sub' (L : ℝ) (k l : Fin d → ℤ) : freqPt L k - freqPt L l = freqPt L (k - l) :=
  latticePt_sub _ _ _

lemma freqPt_add' (L : ℝ) (k l : Fin d → ℤ) : freqPt L k + freqPt L l = freqPt L (k + l) :=
  latticePt_add _ _ _

lemma rpow_neg_two_mul {x M : ℝ} (hx : 0 ≤ x) : ((1 + x) ^ (-M)) ^ 2 = (1 + x) ^ (-(2 * M)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; congr 1; push_cast; ring

/-- `‖Σ‖²/(v v') ≤ (K w)²` from `‖Σ‖ ≤ K w √(v v')`. -/
lemma sq_div_le_of_le_sqrt {s K w v v' : ℝ} (hv : 0 < v) (hv' : 0 < v') (hs : 0 ≤ s)
    (h : s ≤ K * w * √(v * v')) : s ^ 2 / (v * v') ≤ K ^ 2 * w ^ 2 := by
  have hvv : 0 < v * v' := mul_pos hv hv'
  rw [div_le_iff₀ hvv]
  have h2 : s ^ 2 ≤ (K * w * √(v * v')) ^ 2 := pow_le_pow_left₀ hs h 2
  rw [mul_pow, Real.sq_sqrt hvv.le] at h2
  nlinarith [h2]

namespace ContModelPaper

variable {D : ContDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : ContModelPaper D f μ e β γ γR)
include M

lemma asymp_f : ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ (∀ ω, c₁ * (1 + ‖ω‖) ^ (-(2 * β)) ≤ f ω) ∧
    ∀ ω, f ω ≤ C₁ * (1 + ‖ω‖) ^ (-(2 * β)) := by
  obtain ⟨c₁, c₂, hc, h⟩ := M.density.asymp
  exact ⟨c₁, c₂, hc, fun ω => (h ω).1, fun ω => (h ω).2⟩
/-- Lemma `lem:loc` for the model, at a given decay order. -/
lemma loc_taper {Mw : ℝ} (hMw : 0 ≤ Mw) :
    (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ k, a * f k ≤ locVar f D.A k ∧ locVar f D.A k ≤ b * f k) ∧
    (∃ K : ℝ, ∀ k ℓ, ‖locCov f D.A D.A k ℓ‖ ≤ K * (1 + ‖k - ℓ‖) ^ (-Mw) * √(locVar f D.A k * locVar f D.A ℓ)) ∧
    (∃ K : ℝ, ∀ k ℓ, ‖pseudoCov f D.A k ℓ‖ ≤ K * (1 + ‖k + ℓ‖) ^ (-Mw) * √(locVar f D.A k * locVar f D.A ℓ)) := by
  obtain ⟨c₁, C₁, hc, hlo, hup⟩ := M.asymp_f
  exact lem_loc_taper M.chiC_smooth M.chiC_compact M.chi_ne hc hlo hup M.density.meas.aestronglyMeasurable hMw
lemma locVar_pos (k : Freq d) : 0 < locVar f D.A k := by
  obtain ⟨⟨a, b, ha, hb, hab⟩, -, -⟩ := M.loc_taper (Mw := 0) le_rfl
  exact lt_of_lt_of_le (mul_pos ha (M.density.pos k)) (hab k).1
section Data

variable [IsFiniteMeasure (spectralMeasure volume f)]

theorem var_pos : ∀ N, ∀ k ∈ D.K N, 0 < coefVar (D.S (spectralMeasure volume f) N) (D.w N) k :=
  fun N k hk => by rw [M.coefVar_eq N hk]; exact M.locVar_pos _
/-- **Lemma `lem:loc`, `|r_{kℓ}|²`.** -/
theorem loc_r : ∃ Mr C : ℝ, 2 * (d : ℝ) + 2 < Mr ∧ ∀ N, ∀ k ∈ D.K N, ∀ l ∈ D.K N,
    rSq (D.S (spectralMeasure volume f) N) (D.w N) k l ≤
      C * (1 + ‖latticePt d (2 * π / D.L) (k - l)‖) ^ (-Mr) := by
  obtain ⟨-, ⟨K, hK⟩, -⟩ := M.loc_taper (Mw := (d : ℝ) + 2) (by positivity)
  refine ⟨2 * ((d : ℝ) + 2), K ^ 2, by linarith, fun N k hk l hl => ?_⟩
  rw [M.rSq_eq N hk hl]
  have h := sq_div_le_of_le_sqrt (M.locVar_pos _) (M.locVar_pos _) (norm_nonneg _) (hK (freqPt D.L k) (freqPt D.L l))
  rwa [freqPt_sub', rpow_neg_two_mul (norm_nonneg _)] at h
/-- **Lemma `lem:loc`, `|p_{kℓ}|²`.** -/
theorem loc_p : ∃ Mp C : ℝ, 2 * (d : ℝ) < Mp ∧ ∀ N, ∀ k ∈ D.K N, ∀ l ∈ D.K N,
    pSq (D.S (spectralMeasure volume f) N) (D.w N) k l ≤
      C * (1 + ‖latticePt d (2 * π / D.L) (k + l)‖) ^ (-Mp) := by
  obtain ⟨-, -, ⟨K, hK⟩⟩ := M.loc_taper (Mw := (d : ℝ) + 2) (by positivity)
  refine ⟨2 * ((d : ℝ) + 2), K ^ 2, by linarith, fun N k hk l hl => ?_⟩
  rw [M.pSq_eq N hk hl]
  have h := sq_div_le_of_le_sqrt (M.locVar_pos _) (M.locVar_pos _) (norm_nonneg _) (hK (freqPt D.L k) (freqPt D.L l))
  rwa [freqPt_add', rpow_neg_two_mul (norm_nonneg _)] at h
end Data

/-- `|ρ_χ(m)|²` on the lattice. -/
noncomputable def rhoL (D : ContDesign d J) (m : Fin d → ℤ) : ℝ := rhoSq D.A (freqPt D.L m)

omit M in
lemma rhoL_nonneg (m : Fin d → ℤ) : 0 ≤ rhoL D m :=
  div_nonneg (sq_nonneg _) (sq_nonneg _)
/-- **(B2) gives the gradient bound of `lem:locstat` at high frequencies**: on `{|ω| > 2}`, `f` is differentiable
and `|∇f(ω)| ≤ L(1+|ω|)^{-1} f(ω)` (from `f = ∑ μ_j b_j + R̃`, the cutoff split of `b_j`, `AssC2.exists_split`,
the bound (B2) on `∇R̃`, and `ass:A`). -/
theorem f_grad_far : (∀ ω : Freq d, 2 < ‖ω‖ → DifferentiableAt ℝ f ω) ∧
    ∃ L, ∀ ω : Freq d, 2 < ‖ω‖ → ‖fderiv ℝ f ω‖ ≤ L * (1 + ‖ω‖) ^ (-1 : ℝ) * f ω := by
  have hU : IsOpen {ω : Freq d | 1 < ‖ω‖} := isOpen_lt continuous_const continuous_norm
  have hfd : ∀ ω : Freq d, 1 < ‖ω‖ → DifferentiableAt ℝ f ω := fun ω hω =>
    M.f_diff.differentiableAt (hU.mem_nhds hω)
  have hbd : ∀ j, ∀ ω : Freq d, 1 < ‖ω‖ → DifferentiableAt ℝ (D.b j) ω := fun j ω hω =>
    ((M.basis_C2.b_C2 j).differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hω)
  refine ⟨fun ω hω => hfd ω (by linarith), ?_⟩
  have hd0 : (0 : ℝ) < d := by exact_mod_cast M.d_pos
  have hβ : 0 < β := by have := M.two_beta; linarith
  have hs : ∀ i, 0 ≤ 2 * β + γ i := fun i => by linarith [M.gamma_nonneg i]
  have hγR : ∀ i, γ i ≤ γR := fun i => by linarith [M.gamma_le i, M.gammaR]
  have hsplit := fun j => M.basis_C2.exists_split M.gamma_mono.monotone hγR hs j
  choose g₁ g₂ hb hg₁ _ _ hg₂ using hsplit
  choose C₁ hC₁ using fun j => (hg₁ j).fderiv_bound
  obtain ⟨Cr, hCr⟩ := M.density.rem_symbol
  obtain ⟨c₁, C₁', hc, hlo, -⟩ := M.asymp_f
  set R : Freq d → ℝ := fun ω => f ω - ∑ j, μ j * D.b j ω
  have hγR0 : 0 ≤ 2 * β + γR := by linarith [hs 0, hγR 0]
  set K := ∑ j, |μ j| * |C₁ j| + |Cr| * 2 ^ (2 * β + γR + 1)
  refine ⟨K / c₁, fun ω hω => ?_⟩
  have hω1 : 1 < ‖ω‖ := by linarith
  set P := 1 + ‖ω‖
  have hP : 1 ≤ P := by simp [P]
  have hP0 : 0 < P := by linarith
  -- `b_j = g₁_j` near `ω`
  have hev : ∀ j, D.b j =ᶠ[𝓝 ω] g₁ j := fun j => by
    have : {x : Freq d | 2 < ‖x‖} ∈ 𝓝 ω := (isOpen_lt continuous_const continuous_norm).mem_nhds hω
    filter_upwards [this] with x hx
    rw [hb j]; simp [hg₂ j x hx]
  have hRd : DifferentiableAt ℝ R ω :=
    (hfd ω hω1).sub (DifferentiableAt.fun_sum fun j _ => (hbd j ω hω1).const_mul _)
  have hfeq : f = fun x => R x + ∑ j, μ j * D.b j x := by funext x; simp [R]
  have hdf : fderiv ℝ f ω = fderiv ℝ R ω + ∑ j, μ j • fderiv ℝ (g₁ j) ω := by
    rw [hfeq, fderiv_fun_add hRd (DifferentiableAt.fun_sum fun j _ => (hbd j ω hω1).const_mul _),
      fderiv_fun_sum fun j _ => (hbd j ω hω1).const_mul _]
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    rw [fderiv_const_mul (hbd j ω hω1), (hev j).fderiv_eq]
  -- bounds by `P^{-(2β+1)}`
  have e1 : ∀ x : ℝ, 0 ≤ x → P ^ (-(2 * β + x + 1)) ≤ P ^ (-(2 * β) - 1) := fun x hx =>
    Real.rpow_le_rpow_of_exponent_le hP (by linarith)
  have hR1 : ‖fderiv ℝ R ω‖ ≤ |Cr| * 2 ^ (2 * β + γR + 1) * P ^ (-(2 * β) - 1) := by
    have h := hCr 1 (by norm_num) ω hω1.le
    rw [norm_iteratedFDeriv_one] at h
    have hb2 := rpow_norm_le_bracket (β := (2 * β + γR + 1) / 2) (by linarith) hω1.le
    have ee : 2 * ((2 * β + γR + 1) / 2) = 2 * β + γR + 1 := by ring
    rw [ee] at hb2
    have ee2 : -(2 * β + γR) - ((1 : ℕ) : ℝ) = -(2 * β + γR + 1) := by push_cast; ring
    rw [ee2] at h
    calc ‖fderiv ℝ R ω‖ ≤ Cr * ‖ω‖ ^ (-(2 * β + γR + 1)) := h
      _ ≤ |Cr| * (2 ^ (2 * β + γR + 1) * P ^ (-(2 * β + γR + 1))) :=
          mul_le_mul (le_abs_self _) hb2 (by positivity) (abs_nonneg _)
      _ ≤ |Cr| * (2 ^ (2 * β + γR + 1) * P ^ (-(2 * β) - 1)) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (e1 γR (by linarith [hs 0, hγR 0, M.gamma_nonneg 0])) (by positivity)) (abs_nonneg _)
      _ = _ := by ring
  have hG : ∀ j, ‖μ j • fderiv ℝ (g₁ j) ω‖ ≤ |μ j| * |C₁ j| * P ^ (-(2 * β) - 1) := fun j => by
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hC₁ j ω).trans ?_) (abs_nonneg _)
    have := e1 (γ j) (M.gamma_nonneg j)
    have e3 : -(2 * β + γ j + 1) = -(2 * β + γ j + 1) := rfl
    calc C₁ j * (1 + ‖ω‖) ^ (-(2 * β + γ j + 1)) ≤ |C₁ j| * P ^ (-(2 * β + γ j + 1)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left this (abs_nonneg _)
  have htot : ‖fderiv ℝ f ω‖ ≤ K * P ^ (-(2 * β) - 1) := by
    rw [hdf]
    refine (norm_add_le _ _).trans ?_
    have hs' := (norm_sum_le Finset.univ fun j => μ j • fderiv ℝ (g₁ j) ω).trans
      (Finset.sum_le_sum fun j _ => hG j)
    rw [← Finset.sum_mul] at hs'
    have := add_le_add hR1 hs'
    simp only [K]; nlinarith [this]
  have hsplitP : P ^ (-(2 * β) - 1) = P ^ (-1 : ℝ) * P ^ (-(2 * β)) := by
    rw [← Real.rpow_add hP0]; ring_nf
  have hK0 : 0 ≤ K := by positivity
  calc ‖fderiv ℝ f ω‖ ≤ K * P ^ (-(2 * β) - 1) := htot
    _ = K / c₁ * P ^ (-1 : ℝ) * (c₁ * P ^ (-(2 * β))) := by rw [hsplitP]; field_simp
    _ ≤ K / c₁ * P ^ (-1 : ℝ) * f ω :=
        mul_le_mul_of_nonneg_left (hlo ω) (by positivity)

/-- **Lemma `lem:locstat`** on the lattice. -/
theorem locstat [IsFiniteMeasure (spectralMeasure volume f)] : ∃ Ms C : ℝ, (d : ℝ) < Ms ∧ ∀ N, ∀ k ∈ D.K N, ∀ l ∈ D.K N,
    |rSq (D.S (spectralMeasure volume f) N) (D.w N) k l - rhoL D (l - k)| ≤
      C * (1 + ‖latticePt d (2 * π / D.L) (l - k)‖) ^ (-Ms) * (1 + ‖latticePt d (2 * π / D.L) k‖)⁻¹ := by
  obtain ⟨c₁, C₁, hc, hlo, hup⟩ := M.asymp_f
  obtain ⟨hfd, L, hL⟩ := M.f_grad_far
  obtain ⟨K, hK⟩ := lem_locstat_local hc hlo hup M.density.meas (by norm_num : (0 : ℝ) ≤ 2) hfd hL
    M.A_rapid M.A_cont M.chi_ne
    (M := (d : ℝ) + 1) (by positivity)
  refine ⟨(d : ℝ) + 1, K, by linarith, fun N k hk l hl => ?_⟩
  have h := hK (freqPt D.L k) (freqPt D.L (l - k))
  have e1 : freqPt D.L k + freqPt D.L (l - k) = freqPt D.L l := by rw [freqPt_add']; congr 1; abel
  rw [corrSq, e1, Real.rpow_neg_one] at h
  rw [M.rSq_eq N hk hl]
  exact h
omit M in
/-- `∑_m |ρ_χ(m)|² < ∞`. -/
theorem rho_summable (hA : RapidDecay D.A) (hL : 0 < D.L) : Summable (rhoL D) := by
  obtain ⟨KP, hKP⟩ := corrP_decay hA (M := (d : ℝ) + 1) (by positivity)
  have hs := (summable_one_add_norm_lattice (d := d) (a := 2 * π / D.L) (by positivity)
    (M := 2 * ((d : ℝ) + 1)) (by linarith)).mul_left (KP ^ 2 / (∫ η, ‖D.A η‖ ^ 2) ^ 2)
  refine hs.of_nonneg_of_le (fun m => rhoL_nonneg m) fun m => ?_
  unfold rhoL rhoSq
  rcases (sq_nonneg (∫ η, ‖D.A η‖ ^ 2)).eq_or_lt with h0 | hP
  · rw [← h0, div_zero]; positivity
  · rw [mul_comm, mul_div_assoc', div_le_div_iff_of_pos_right hP]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hKP (freqPt D.L m)) 2
    rw [mul_pow, rpow_neg_two_mul (norm_nonneg _)] at h1
    linarith
/-! ### The regressors -/

omit M in
/-- `v_g(-κ) = v_g(κ)` for even `g` and a real taper. -/
lemma locVar_neg_of_even {g : Freq d → ℝ} (hg : ∀ ω, g (-ω) = g ω) (κ : Freq d) :
    locVar g D.A (-κ) = locVar g D.A κ := by
  unfold locVar
  have h := integral_neg_eq_self (fun ω => g ω * ‖D.A (ω - -κ)‖ ^ 2) volume
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [hg, show -ω - -κ = -(ω - κ) by abel, ContDesign.A, paperFT_neg_real, Complex.norm_conj]
lemma B_neg (j : Fin (J + 1)) (k : Fin d → ℤ) : D.B j (-k) = D.B j k := by
  unfold ContDesign.B
  rw [freqPt_neg]; exact locVar_neg_of_even (M.basis.even j) _
lemma a_neg (k : Fin d → ℤ) (j : Fin (J + 1)) : D.a (-k) j = D.a k j := by
  simp only [ContDesign.a, M.B_neg]
lemma B0_pos (k : Fin d → ℤ) : 0 < D.B0 k := by
  obtain ⟨c₁, c₂, hc, h⟩ := M.basis.b0_asymp
  obtain ⟨a, b, ha, hb, hab⟩ := locVar_asymp hc (fun ω => (h ω).1) (fun ω => (h ω).2)
    (M.basis.meas 0).aestronglyMeasurable M.A_rapid M.A_cont M.chi_ne
  exact lt_of_lt_of_le (mul_pos ha (M.basis.b0_pos _)) (hab _).1
lemma a_zero (k : Fin d → ℤ) : D.a k 0 = 1 := div_self (M.B0_pos k).ne'
omit M in
lemma integrable_mul_window {g : Freq d → ℝ} (hA : RapidDecay D.A) (hAc : Continuous D.A)
    (hgm : AEStronglyMeasurable g) {C : ℝ} (hg : ∀ ω, |g ω| ≤ C) (κ : Freq d) :
    Integrable fun ω => g ω * ‖D.A (ω - κ)‖ ^ 2 := by
  have hW : Integrable fun ω : Freq d => ‖D.A (ω - κ)‖ ^ 2 := by
    have := (integrable_weight_normSq hA hAc 0).comp_sub_right κ
    simpa using this
  exact hW.bdd_mul hgm (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hg ω)
/-- **The exact linear model** `v(k) = ∑_j μ_j B_j(k) + v_{R̃}(k)`. -/
theorem locVar_decomp (κ : Freq d) :
    locVar f D.A κ = ∑ j, μ j * locVar (D.b j) D.A κ + locVar (f - ∑ j, μ j • D.b j) D.A κ := by
  obtain ⟨Mb, hMb⟩ := M.basis.bdd
  obtain ⟨Mr, hMr⟩ := M.density.rem_bdd
  have hbi : ∀ j, Integrable fun ω => D.b j ω * ‖D.A (ω - κ)‖ ^ 2 := fun j =>
    integrable_mul_window M.A_rapid M.A_cont (M.basis.meas j).aestronglyMeasurable (hMb j) κ
  have hRm : AEStronglyMeasurable (f - ∑ j, μ j • D.b j) := by
    refine (M.density.meas.sub ?_).aestronglyMeasurable
    have e : (∑ j, μ j • D.b j) = fun ω => ∑ j, μ j * D.b j ω := by
      funext ω; simp [Finset.sum_apply]
    rw [e]
    exact Finset.measurable_sum _ fun j _ => (M.basis.meas j).const_mul (μ j)
  have hRi : Integrable fun ω => (f - ∑ j, μ j • D.b j) ω * ‖D.A (ω - κ)‖ ^ 2 :=
    integrable_mul_window M.A_rapid M.A_cont hRm (C := Mr) (fun ω => by
      simpa [Finset.sum_apply] using hMr ω) κ
  have hsum : Integrable fun ω => ∑ j, μ j * (D.b j ω * ‖D.A (ω - κ)‖ ^ 2) :=
    integrable_finsetSum _ fun j _ => (hbi j).const_mul (μ j)
  unfold locVar
  calc ∫ ω, f ω * ‖D.A (ω - κ)‖ ^ 2
      = ∫ ω, ((∑ j, μ j * (D.b j ω * ‖D.A (ω - κ)‖ ^ 2)) +
          (f - ∑ j, μ j • D.b j) ω * ‖D.A (ω - κ)‖ ^ 2) := by
        congr 1; funext ω
        simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [sub_mul, Finset.sum_mul]
        have : ∀ j, μ j * (D.b j ω * ‖D.A (ω - κ)‖ ^ 2) = μ j * D.b j ω * ‖D.A (ω - κ)‖ ^ 2 :=
          fun j => by ring
        simp_rw [this]; ring
    _ = (∑ j, μ j * ∫ ω, D.b j ω * ‖D.A (ω - κ)‖ ^ 2) +
          ∫ ω, (f - ∑ j, μ j • D.b j) ω * ‖D.A (ω - κ)‖ ^ 2 := by
        rw [integral_add hsum hRi, integral_finsetSum _ fun j _ => (hbi j).const_mul (μ j)]
        simp_rw [integral_const_mul]
end ContModelPaper

end Microergodic
