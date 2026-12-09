import Mathlib
import Microergodic.Theorem3.AsymptoticNormality
import Microergodic.Theorem3.TaperFactor
import Microergodic.Common.LimitConstants
import Microergodic.Families.MaternRangeDelta
import GaussianLean.Lattice.CriticalPowerSums
import GaussianLean.Fourier.WindowAutocorrelation

/-!
# Corollary `cor:matern` with the paper's explicit constants
(paper: Corollary `cor:matern` and its proof; Theorem `thm:clt`, the formulas for `G`, `D_N`, `κ_χ`)

`cor_matern_full2` (`Microergodic/Theorem3/AsymptoticNormality.lean`) normalizes by `√D_{N,11}` and leaves `κ_χ = ∑_m |ρ_χ(m)|²`. Here, with the paper's
two standing facts of the setting made explicit,

* `ChiCube D`: `supp χ` lies in a cube of side `L` (the paper's choice of `L`, `Λ = (2π/L)ℤ^d`);
* `IsoDir e`: `ẽ_1 = e_1/e_0 ≡ 1` on `S³` (isotropic basis, e.g. `b_j = (α_b² + |ω|²)^{-β-j}`, `e_0 = e_1 = 1`),

we prove

* `ContModelPaper.kappa_eq_kappaChi`: `κ_χ = L^d ∫χ⁴/(∫χ²)²` (Fourier inversion `rhoSq_paperFT_ofReal` and Parseval on
  the torus `tsum_rhoChiSq`);
* `ContModelPaper.gramDiag_one_div_log`: `D_{N,11} / log R_N → π²(L/2π)⁴` (`= ½|S³|(L/2π)⁴`), from the exact lattice
  asymptotics `tendsto_sum_freqSet_inv_dim_div_log` and the regressor expansion;
* `cor_matern_explicit`: `G = I` and
  `√(log R_N) (α̂² - α²) ⇒ N(0, 16π²∫χ⁴/(β²(∫χ²)²))`, the paper's display.
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean Metric
open scoped Real Topology

namespace Microergodic

variable {d J : ℕ}

/-- `supp χ ⊆ a + [0, L]^d`: `L` is the side of a cube containing the support of the taper. -/
def ChiCube (D : ContDesign d J) : Prop := ∃ a : Freq d, tsupport D.χ ⊆ cubeSet a D.L

/-- `ẽ_1 = e_1/e_0 ≡ 1` on the sphere (isotropic boundary coordinate). -/
def IsoDir (e : Fin (J + 1) → Freq d → ℝ) (j : Fin (J + 1)) : Prop := ∀ y ∈ sphere (0 : Freq d) 1, e j y = e 0 y

namespace ContModelPaper

variable {D : ContDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}

/-- **`κ_χ = L^d ∫χ⁴/(∫χ²)²`.** -/
theorem kappa_eq_kappaChi (M : ContModelPaper D f μ e β γ γR) (hcube : ChiCube D) :
    D.kappa = kappaChi D.χ D.L := by
  obtain ⟨a, ha⟩ := hcube
  have hc := M.chi_smooth.continuous
  have hF : Integrable D.A := M.A_rapid.integrable M.A_cont.aestronglyMeasurable
  rw [ContDesign.kappa, ← tsum_rhoChiSq hc M.chi_compact M.L_pos ha]
  congr 1; funext m
  rw [ContDesign.A, rhoSq_paperFT_ofReal hc M.chi_integrable hF, rhoChiSq]

lemma dirC_eq_one {e : Fin (J + 1) → Freq d → ℝ} {j : Fin (J + 1)} (he : IsoDir e j)
    (he0 : ∀ y ∈ sphere (0 : Freq d) 1, 0 < e 0 y) {u : Freq d} (hu : u ≠ 0) : dirC e j u = 1 := by
  have hs := normalize_mem_sphere hu
  rw [dirC, he _ hs, div_self (he0 _ hs).ne']

variable {D : ContDesign 4 1} {f : Freq 4 → ℝ} {μ : Fin 2 → ℝ} {e : Fin 2 → Freq 4 → ℝ}
  {β : ℝ} {γ : Fin 2 → ℝ} {γR : ℝ}

/-- Pointwise: `|a_1(k)² - |k|^{-4}| ≤ |η|(2+|η|)|k|^{-4}` from `|a_1(k) - |k|^{-2}| ≤ |η||k|^{-2}`. -/
lemma sq_sub_le_of_abs_sub_le {a x η : ℝ} (hx : 0 < x) (h : |a - x ^ (-(2 : ℝ)) * 1| ≤ |η| * x ^ (-(2 : ℝ))) :
    |a ^ 2 - x ^ (-((4 : ℕ) : ℝ))| ≤ |η| * (2 + |η|) * x ^ (-((4 : ℕ) : ℝ)) := by
  set p := x ^ (-(2 : ℝ))
  have hp : 0 ≤ p := (Real.rpow_pos_of_pos hx _).le
  have h4 : x ^ (-((4 : ℕ) : ℝ)) = p ^ 2 := by
    simp only [p]; rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
  rw [h4, mul_one] at *
  set r := a - p
  have ha : a = p + r := by simp only [r]; ring
  have hr : |r| ≤ |η| * p := h
  rw [ha, show (p + r) ^ 2 - p ^ 2 = r * (2 * p + r) by ring, abs_mul]
  have h2 : |2 * p + r| ≤ (2 + |η|) * p := by
    calc |2 * p + r| ≤ |2 * p| + |r| := abs_add_le _ _
      _ ≤ 2 * p + |η| * p := by rw [abs_of_nonneg (by linarith)]; linarith
      _ = _ := by ring
  calc |r| * |2 * p + r| ≤ (|η| * p) * ((2 + |η|) * p) :=
        mul_le_mul hr h2 (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- **The exact normalization**: `D_{N,11}/log R_N → π²(L/2π)⁴` (`= ½|S³|(L/2π)⁴`, Theorem `thm:clt` with
`‖ẽ_1‖² = |S³|`). -/
theorem gramDiag_one_div_log (M : ContModelPaper D f μ e β γ γR) (hγ1 : γ 1 = 2) (he : IsoDir e 1) :
    Tendsto (fun N => gramDiag (D.K N) D.a 1 / Real.log (D.R N)) atTop
      (𝓝 (π ^ 2 * (D.L / (2 * π)) ^ 4)) := by
  obtain ⟨η, hη, hX⟩ := M.expansion
  have hc : (D.L / (2 * π)) ^ 4 * ((4 : ℕ) * volume.real (ball (0 : Freq 4) 1)) / 2 =
      π ^ 2 * (D.L / (2 * π)) ^ 4 := by rw [sphereArea_four]; ring
  have hlogR : Tendsto (fun N => Real.log (D.R N)) atTop atTop := Real.tendsto_log_atTop.comp M.R_tendsto
  have hmain := (tendsto_sum_freqSet_inv_dim_div_log (d := 4) (by norm_num) M.L_pos M.K0_pos).comp M.R_tendsto
  rw [hc] at hmain
  set w : (Fin 4 → ℤ) → ℝ := fun k => ‖freqPt D.L k‖ ^ (-((4 : ℕ) : ℝ))
  set η' : (Fin 4 → ℤ) → ℝ := fun k => |η k| * (2 + |η k|)
  have hη' : Tendsto η' cofinite (𝓝 0) := by
    have := hη.abs.mul (tendsto_const_nhds (x := (2 : ℝ)).add hη.abs)
    simpa [η'] using this
  have herr := tendsto_sum_abs_mul_div_of_cofinite hη' (w := w) (fun k => Real.rpow_nonneg (norm_nonneg _) _)
    (S := D.K) hlogR hmain
  have hdiff : Tendsto (fun N => (gramDiag (D.K N) D.a 1 - ∑ k ∈ D.K N, w k) / Real.log (D.R N)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ herr
    filter_upwards [hlogR.eventually_gt_atTop 0] with N hl
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hl]
    refine div_le_div_of_nonneg_right ?_ hl.le
    rw [gramDiag, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    have hk : D.K₀ ≤ ‖freqPt D.L k‖ := ((mem_freqSet M.L_pos).1 hk).2.1
    have hx : 0 < ‖freqPt D.L k‖ := lt_of_lt_of_le M.K0_pos hk
    have h1 := hX k hk 1
    rw [hγ1, dirC_eq_one he M.basis.e0_pos (norm_pos_iff.1 hx)] at h1
    have := sq_sub_le_of_abs_sub_le hx h1
    simp only [w, η']
    rwa [abs_of_nonneg (by positivity : 0 ≤ |η k| * (2 + |η k|))]
  have h := hdiff.add hmain
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [hlogR.eventually_gt_atTop 0] with N hl
  simp only [Function.comp_apply, ContDesign.K]
  ring

end ContModelPaper

/-- **The explicit normalization step of `cor:matern`** with the limit of `D_{N,11}/log R_N` as a hypothesis
(the general form; `tendsto_explicit_of_gramDiag` is the `IsoDir` case). -/
theorem tendsto_explicit_of_gramDiag' {D : ContDesign 4 1} {f : Freq 4 → ℝ} {μ : Fin 2 → ℝ}
    {e : Fin 2 → Freq 4 → ℝ} {β : ℝ} {γ : Fin 2 → ℝ} {γR : ℝ} (M : ContModelPaper D f μ e β γ γR)
    (hcube : ChiCube D)
    (hD : Tendsto (fun N => gramDiag (D.K N) D.a 1 / Real.log (D.R N)) atTop
      (𝓝 (π ^ 2 * (D.L / (2 * π)) ^ 4)))
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {g : ℕ → Ω → ℝ} (hgm : ∀ N, AEMeasurable (g N) P)
    (h1 : TendstoInDistribution (fun N ω => √(gramDiag (D.K N) D.a 1) * g N ω) atTop (id : ℝ → ℝ) (fun _ => P)
      (gaussianReal 0 (D.kappa / β ^ 2).toNNReal))
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0
      (16 * π ^ 2 * (∫ x, D.χ x ^ 4) / (β ^ 2 * (∫ x, D.χ x ^ 2) ^ 2)).toNNReal) P') :
    TendstoInDistribution (fun N ω => √(Real.log (D.R N)) * g N ω) atTop Z (fun _ => P) P' := by
  have hκ := M.kappa_eq_kappaChi hcube
  have hβ : β ≠ 0 := by have := M.two_beta; intro h; rw [h] at this; norm_num at this
  set cL := π ^ 2 * (D.L / (2 * π)) ^ 4 with hcL
  have hL := M.L_pos
  have hcL0 : 0 < cL := by positivity
  set v : NNReal := (D.kappa / β ^ 2).toNNReal
  have hs : Tendsto (fun N => √(Real.log (D.R N) / gramDiag (D.K N) D.a 1)) atTop (𝓝 √(cL⁻¹)) := by
    have := (hD.inv₀ hcL0.ne').sqrt
    refine this.congr fun N => ?_
    rw [inv_div]
  have h2 := GaussianLean.TendstoInDistribution.mul_tendstoInProb h1
    (A := fun N _ => √(Real.log (D.R N) / gramDiag (D.K N) D.a 1))
    (tendstoInProb_of_tendsto hs) (fun N => aemeasurable_const)
  have hlogR : Tendsto (fun N => Real.log (D.R N)) atTop atTop := Real.tendsto_log_atTop.comp M.R_tendsto
  have hDpos : ∀ᶠ N in atTop, 0 < gramDiag (D.K N) D.a 1 := by
    filter_upwards [hD.eventually (lt_mem_nhds hcL0), hlogR.eventually_gt_atTop 0] with N hN hl
    by_contra h
    push Not at h
    have : gramDiag (D.K N) D.a 1 / Real.log (D.R N) ≤ 0 := div_nonpos_of_nonpos_of_nonneg h hl.le
    linarith
  have h3 := tendstoInDistribution_congr_eventually h2 (Y := fun N ω => √(Real.log (D.R N)) * g N ω)
    (by
      filter_upwards [hDpos, hlogR.eventually_gt_atTop 0] with N hN hl
      funext ω
      rw [← mul_assoc, ← Real.sqrt_mul (div_nonneg hl.le hN.le), div_mul_cancel₀ _ hN.ne'])
    (fun N => (hgm N).const_mul _)
  refine TendstoInDistribution.congr_law h3 hZ.aemeasurable ?_
  rw [hZ.map_eq]
  have hmap : (gaussianReal 0 v).map (fun ω => √(cL⁻¹) * id ω) =
      gaussianReal 0 (⟨√(cL⁻¹) ^ 2, sq_nonneg _⟩ * v) := by
    have := gaussianReal_map_const_mul (μ := 0) (v := v) √(cL⁻¹)
    rw [mul_zero] at this
    exact this
  rw [hmap]
  congr 1
  apply NNReal.eq
  have hκ0 : 0 ≤ D.kappa / β ^ 2 :=
    div_nonneg (tsum_nonneg fun m => div_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  have halg : cL⁻¹ * (kappaChi D.χ D.L / β ^ 2) =
      16 * π ^ 2 * (∫ x, D.χ x ^ 4) / (β ^ 2 * (∫ x, D.χ x ^ 2) ^ 2) := by
    by_cases h0 : ∫ x, D.χ x ^ 2 = 0
    · simp [kappaChi, h0]
    · have hI : 0 < ∫ x, D.χ x ^ 2 :=
        lt_of_le_of_ne (integral_nonneg fun x => sq_nonneg _) (Ne.symm h0)
      rw [← matern_d4_variance hL hβ hI, kappaChi, hcL]
      field_simp
  change _ = √(cL⁻¹) ^ 2 * ((D.kappa / β ^ 2).toNNReal : ℝ)
  rw [Real.coe_toNNReal', Real.coe_toNNReal']
  have hfin : cL⁻¹ * (D.kappa / β ^ 2) =
      16 * π ^ 2 * (∫ x, D.χ x ^ 4) / (β ^ 2 * (∫ x, D.χ x ^ 2) ^ 2) := by rw [hκ]; exact halg
  have hfin0 : 0 ≤ cL⁻¹ * (D.kappa / β ^ 2) := mul_nonneg (inv_nonneg.2 hcL0.le) hκ0
  rw [Real.sq_sqrt (inv_nonneg.2 hcL0.le), max_eq_left hκ0, hfin, max_eq_left (hfin ▸ hfin0)]

/-- **The explicit normalization step of `cor:matern`**: if `√D_{N,11} g_N ⇒ N(0, κ_χ/β²)` then
`√(log R_N) g_N ⇒ N(0, 16π²∫χ⁴/(β²(∫χ²)²))` (with `ChiCube`, `IsoDir`, `γ_1 = 2`). Shared by `cor_matern_explicit`
and `cor_materbeta_explicit`. -/
theorem tendsto_explicit_of_gramDiag {D : ContDesign 4 1} {f : Freq 4 → ℝ} {μ : Fin 2 → ℝ} {e : Fin 2 → Freq 4 → ℝ}
    {β : ℝ} {γ : Fin 2 → ℝ} {γR : ℝ} (M : ContModelPaper D f μ e β γ γR)
    (hγ1 : γ 1 = 2) (hcube : ChiCube D) (he : IsoDir e 1)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {g : ℕ → Ω → ℝ} (hgm : ∀ N, AEMeasurable (g N) P)
    (h1 : TendstoInDistribution (fun N ω => √(gramDiag (D.K N) D.a 1) * g N ω) atTop (id : ℝ → ℝ) (fun _ => P)
      (gaussianReal 0 (D.kappa / β ^ 2).toNNReal))
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0
      (16 * π ^ 2 * (∫ x, D.χ x ^ 4) / (β ^ 2 * (∫ x, D.χ x ^ 2) ^ 2)).toNNReal) P') :
    TendstoInDistribution (fun N ω => √(Real.log (D.R N)) * g N ω) atTop Z (fun _ => P) P' := by
  exact tendsto_explicit_of_gramDiag' M hcube (M.gramDiag_one_div_log hγ1 he) hgm h1 hZ

/-- **Corollary `cor:matern`** (Matérn range in `d = 4`) with the paper's explicit constants: in the setting of
`cor_matern_full2`, with `supp χ` in a cube of side `L` and the isotropic basis (`ẽ_1 ≡ 1`),
`G = I`, `κ_χ = L⁴∫χ⁴/(∫χ²)²`, `D_{N,11} ∼ π²(L/2π)⁴ log R_N`, and

  `√(log R_N) (α̂² - α²) ⇒ N(0, 16π²∫χ⁴/(β²(∫χ²)²))`. -/
theorem cor_matern_explicit {D : ContDesign 4 1} {f : Freq 4 → ℝ} {μ : Fin 2 → ℝ} {e : Fin 2 → Freq 4 → ℝ}
    {β : ℝ} {γ : Fin 2 → ℝ} {γR : ℝ} (M : ContModelPaper D f μ e β γ γR)
    [IsFiniteMeasure (spectralMeasure volume f)] (hγ1 : γ 1 = 2) (hcube : ChiCube D) (he : IsoDir e 1)
    {αb2 α2 : ℝ} (hμ1 : μ 1 = -μ 0 * β * (α2 - αb2))
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0
      (16 * π ^ 2 * (∫ x, D.χ x ^ 4) / (β ^ 2 * (∫ x, D.χ x ^ 2) ^ 2)).toNNReal) P') :
    contG e γ = 1 ∧ D.kappa = kappaChi D.χ D.L ∧
    Tendsto (fun N => gramDiag (D.K N) D.a 1 / Real.log (D.R N)) atTop (𝓝 (π ^ 2 * (D.L / (2 * π)) ^ 4)) ∧
    TendstoInDistribution
      (fun N ω => √(Real.log (D.R N)) *
        (αb2 - D.est (spectralMeasure volume f) N ω 1 / (β * D.est (spectralMeasure volume f) N ω 0) - α2))
      atTop Z (fun _ => gaussianField (spectralMeasure volume f)) P' := by
  have S := M.smoothingFacts (M.gradFact (M.basisRegular M.basis_C2))
  refine ⟨M.contG_eq_one S hγ1, M.kappa_eq_kappaChi hcube, M.gramDiag_one_div_log hγ1 he, ?_⟩
  set v : NNReal := (D.kappa / β ^ 2).toNNReal
  have h1 := (cor_matern_full2 M hγ1 hμ1 (P' := gaussianReal 0 v) (Z := id) HasLaw.id).1
  -- measurability of the estimator
  have hgm : ∀ N, AEMeasurable (fun ω => αb2 - D.est (spectralMeasure volume f) N ω 1 /
      (β * D.est (spectralMeasure volume f) N ω 0) - α2) (gaussianField (spectralMeasure volume f)) := by
    intro N
    have hc : Continuous fun x : EuclideanSpace ℝ (Fin (nK (D.K N))) =>
        (WithLp.toLp 2 (lsPgram (D.K N) (D.w N) D.a D.B0 x.ofLp) : EuclideanSpace ℝ (Fin 2)) :=
      (PiLp.continuous_toLp 2 _).comp ((continuous_lsPgram _ _ _ _).comp (PiLp.continuous_ofLp 2 _))
    have h := ((measurable_rangeEst β αb2).comp_aemeasurable
      (hc.measurable.comp_aemeasurable (M.hasLaw_ξ N).aemeasurable)).sub_const α2
    refine h.congr (Eventually.of_forall fun ω => ?_)
    simp only [Function.comp_apply, ContDesign.est_eq, rangeEst]
  exact tendsto_explicit_of_gramDiag M hγ1 hcube he hgm h1 hZ

end Microergodic
