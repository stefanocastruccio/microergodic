import Mathlib
import Microergodic.Grid.GrowthOfD
import Microergodic.Theorem4.MaternBetaReduction
import Microergodic.Families.MaternRangeConstants
import Microergodic.Families.MaternGrid

/-!
# Corollaries `cor:matern`, its anisotropic version, and `cor:materbeta` for grid data
(paper: Theorem `thm:grid`, closing "In particular Corollary `cor:matern`, and its version for
geometric anisotropy of known shape in Corollary `cor:families`(3), hold for grid data with `log N` replaced by
`log(1/h)`, and so does Corollary `cor:materbeta` with the gridded ratio pilot of (b)")

For the paper's grid design (`GridModelPaperC2W`, `GridModelDW`; `h ≤ h₀` only), `d = 4`, `J = 1`, `γ_1 = 2`:

* `cor_matern_grid_W`: `G_c = I`, `D_{N,11}/log(1/h) → π²(L/2π)⁴` and
  `√(log(1/h))(α̂² - α²) ⇒ N(0, 16π²∫χ⁴/(β²(∫χ²)²))`, `α̂² = α_b² - μ̂^h_1/(βμ̂^h_0)`, for any direction functions
  with `‖ẽ_1‖²_σ = |S³| = 2π²` — the isotropic case (`cor_matern_grid_iso_W`, `ẽ_1 ≡ 1`) and geometric anisotropy of
  known shape (`det Ω = 1`, where `‖ẽ_1‖²_σ = |S³|` is `sphInt_equiv_rpow`, `Families.AnisotropyD4`);
* `cor_materbeta_grid_W`: the same limit for `α̂² = α_b² - μ̂_1/(β̂μ̂_0)` with `ν` unknown and the gridded ratio
  pilot of Theorem `thm:grid`(b);
* `cor_matern_grid_matern`, `cor_materbeta_grid_matern`: the Matérn witnesses of `Families.MaternGrid` (`matern_gridModelD_d4`).
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean Metric
open scoped Real Topology RealInnerProductSpace

namespace Microergodic

set_option linter.unusedSectionVars false

/-! ### Tools on varying probability spaces -/

section Tools

variable {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : ∀ N, Measure (Ω N)}

lemma TendstoInProb.congr_ev' {X Y : ∀ N, Ω N → ℝ} {c : ℝ} (h : TendstoInProb P atTop X c)
    (hXY : ∀ᶠ N in atTop, ∀ ω, X N ω = Y N ω) : TendstoInProb P atTop Y c := by
  intro ε hε
  refine (h ε hε).congr' ?_
  filter_upwards [hXY] with N hN
  congr 1; ext ω; simp only [Set.mem_ofPred_eq, hN ω]

lemma TendstoInProb.congr_near' {X Y Z : ∀ N, Ω N → ℝ} {c z δ : ℝ} (hδ : 0 < δ)
    (hY : TendstoInProb P atTop Y c) (hZ : TendstoInProb P atTop Z z)
    (h : ∀ N ω, |Z N ω - z| < δ → X N ω = Y N ω) : TendstoInProb P atTop X c := by
  intro ε hε
  have hs := (hY ε hε).add (hZ δ hδ)
  rw [add_zero] at hs
  refine tendsto_zero_of_eventually_le hs (Eventually.of_forall fun N => ?_)
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  simp only [Set.mem_ofPred_eq, Set.mem_union, Real.norm_eq_abs] at hω ⊢
  by_cases hz : |Z N ω - z| < δ
  · left; rw [← h N ω hz]; exact hω
  · right; exact not_lt.1 hz

lemma tendstoInProb_of_sub' {X : ∀ N, Ω N → ℝ} {c : ℝ}
    (h : TendstoInProb P atTop (fun N ω => X N ω - c) 0) : TendstoInProb P atTop X c := by
  intro ε hε; simpa using h ε hε

lemma tendstoInProb_det_mul' {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0)) {X : ∀ N, Ω N → ℝ}
    (hX : IsBigOP P atTop X 1) : TendstoInProb P atTop (fun N ω => u N * X N ω) 0 := by
  rw [tendstoInProb_zero_iff]
  have hu' : IsLittleOP P atTop (fun N (_ : Ω N) => u N) 1 :=
    isLittleOP_of_isLittleO ((Asymptotics.isLittleO_one_iff ℝ).2 hu)
  have := hu'.of_norm_le_mul hX 1 (W := fun N ω => u N * X N ω)
    (Eventually.of_forall fun N ω => le_of_eq (by rw [one_mul, norm_mul]))
  simpa using this

lemma tendstoInProb_mul' {X Y : ∀ N, Ω N → ℝ} {a b : ℝ} (hX : TendstoInProb P atTop X a)
    (hY : TendstoInProb P atTop Y b) : TendstoInProb P atTop (fun N ω => X N ω * Y N ω) (a * b) :=
  hX.smul hY

end Tools

/-- **The explicit normalization step of `cor:matern`**, abstractly: if `D_N/ℓ_N → π²(L/2π)⁴`, `ℓ_N → ∞` and
`√D_N g_N ⇒ N(0, κ_χ/β²)`, `κ_χ = L⁴∫χ⁴/(∫χ²)²`, then `√ℓ_N g_N ⇒ N(0, 16π²∫χ⁴/(β²(∫χ²)²))`. -/
theorem tendsto_explicit_gen {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : ∀ N, Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)] {χ : Freq 4 → ℝ} {L β : ℝ} (hL : 0 < L) (hβ : β ≠ 0)
    {D1 lg : ℕ → ℝ} (hlg : Tendsto lg atTop atTop)
    (hD : Tendsto (fun N => D1 N / lg N) atTop (𝓝 (π ^ 2 * (L / (2 * π)) ^ 4)))
    {g : ∀ N, Ω N → ℝ} (hgm : ∀ N, AEMeasurable (g N) (P N))
    (h1 : TendstoInDistribution (fun N ω => √(D1 N) * g N ω) atTop (id : ℝ → ℝ) P
      (gaussianReal 0 (kappaChi χ L / β ^ 2).toNNReal))
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0
      (16 * π ^ 2 * (∫ x, χ x ^ 4) / (β ^ 2 * (∫ x, χ x ^ 2) ^ 2)).toNNReal) P') :
    TendstoInDistribution (fun N ω => √(lg N) * g N ω) atTop Z P P' := by
  set cL := π ^ 2 * (L / (2 * π)) ^ 4 with hcL
  have hcL0 : 0 < cL := by positivity
  set v : NNReal := (kappaChi χ L / β ^ 2).toNNReal
  have hs : Tendsto (fun N => √(lg N / D1 N)) atTop (𝓝 √(cL⁻¹)) := by
    have := (hD.inv₀ hcL0.ne').sqrt
    refine this.congr fun N => ?_
    rw [inv_div]
  have h2 := GaussianLean.TendstoInDistribution.mul_tendstoInProb h1
    (A := fun N _ => √(lg N / D1 N)) (tendstoInProb_of_tendsto hs) (fun N => aemeasurable_const)
  have hDpos : ∀ᶠ N in atTop, 0 < D1 N := by
    filter_upwards [hD.eventually (lt_mem_nhds hcL0), hlg.eventually_gt_atTop 0] with N hN hl
    by_contra h
    push Not at h
    have : D1 N / lg N ≤ 0 := div_nonpos_of_nonpos_of_nonneg h hl.le
    linarith
  have h3 := tendstoInDistribution_congr_eventually h2 (Y := fun N ω => √(lg N) * g N ω)
    (by
      filter_upwards [hDpos, hlg.eventually_gt_atTop 0] with N hN hl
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
  have hκ0 : 0 ≤ kappaChi χ L / β ^ 2 := div_nonneg (kappaChi_nonneg χ hL.le) (sq_nonneg _)
  have halg : cL⁻¹ * (kappaChi χ L / β ^ 2) =
      16 * π ^ 2 * (∫ x, χ x ^ 4) / (β ^ 2 * (∫ x, χ x ^ 2) ^ 2) := by
    by_cases h0 : ∫ x, χ x ^ 2 = 0
    · simp [kappaChi, h0]
    · have hI : 0 < ∫ x, χ x ^ 2 :=
        lt_of_le_of_ne (integral_nonneg fun x => sq_nonneg _) (Ne.symm h0)
      rw [← matern_d4_variance hL hβ hI, kappaChi, hcL]
      field_simp
  change _ = √(cL⁻¹) ^ 2 * ((kappaChi χ L / β ^ 2).toNNReal : ℝ)
  rw [Real.coe_toNNReal', Real.coe_toNNReal']
  have hfin0 : 0 ≤ cL⁻¹ * (kappaChi χ L / β ^ 2) := mul_nonneg (inv_nonneg.2 hcL0.le) hκ0
  rw [Real.sq_sqrt (inv_nonneg.2 hcL0.le), max_eq_left hκ0, halg, max_eq_left (halg ▸ hfin0)]

/-! ### The deterministic rates in `d = 4` -/

variable {D : GridDesign 4 1} {f : Freq 4 → ℝ} {μ : Fin 2 → ℝ} {e : Fin 2 → Freq 4 → ℝ}
  {β : ℝ} {γ : Fin 2 → ℝ} {γR : ℝ}

lemma GridDesignPaperW.h_nhdsGT (P : GridDesignPaperW D) : Tendsto D.h atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨P.h_tendsto, Eventually.of_forall P.h_pos⟩

lemma GridDesignPaperW.R_tendsto (P : GridDesignPaperW D) : Tendsto D.R atTop atTop := by
  have hcπ : 0 < D.c * π := mul_pos P.c_pos Real.pi_pos
  exact ((tendsto_inv_nhdsGT_zero.comp P.h_nhdsGT).const_mul_atTop hcπ).congr fun N => by
    simp only [GridDesign.R, Function.comp_apply, div_eq_mul_inv]

/-- `c h^{-4} ≤ D_N` gives `c' R_N⁴ ≤ D_N`. -/
lemma GridDesignPaperW.R4_of_h (P : GridDesignPaperW D) {c : ℝ} {X : ℕ → ℝ}
    (h : ∀ᶠ N in atTop, c * D.h N ^ (-(4 : ℝ)) ≤ X N) :
    ∀ᶠ N in atTop, c / (D.c * π) ^ 4 * D.R N ^ 4 ≤ X N := by
  have hcπ : 0 < D.c * π := mul_pos P.c_pos Real.pi_pos
  filter_upwards [h] with N hN
  have hh := P.h_pos N
  convert hN using 1
  rw [Real.rpow_neg hh.le, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast, GridDesign.R]
  have := P.c_pos.ne'
  field_simp

/-- **The rates of `D_N` in `d = 4`, `J = 1`, `γ_1 = 2`**, given `‖ẽ_1‖²_σ = |S³|`. -/
theorem GridModelPaperC2W.d4_rates (M : GridModelPaperC2W D f μ e β γ γR) (hγ1 : γ 1 = 2)
    (hS : sphInt (fun y => dirC e 1 y * dirC e 1 y) = 2 * π ^ 2) :
    (∃ c0 > 0, ∀ᶠ N in atTop, c0 * D.R N ^ 4 ≤ gramDiag (D.K N) (D.a N) 0) ∧
    (∃ C1, ∀ᶠ N in atTop, gramDiag (D.K N) (D.a N) 1 ≤ C1 * Real.log (D.R N)) ∧
    Tendsto (fun N => gramDiag (D.K N) (D.a N) 1 / Real.log (1 / D.h N)) atTop
      (𝓝 (π ^ 2 * (D.L / (2 * π)) ^ 4)) ∧
    Tendsto (fun N => gramDiag (D.K N) (D.a N) 1) atTop atTop ∧
    Tendsto (fun N => gramDiag (D.K N) (D.a N) 0) atTop atTop := by
  have hcπ : 0 < D.c * π := mul_pos M.design.c_pos Real.pi_pos
  have hR := M.design.R_tendsto
  have hlogh : Tendsto (fun N => Real.log (1 / D.h N)) atTop atTop := by
    simp only [one_div]; exact Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp M.design.h_nhdsGT)
  -- `D_{N,00}`
  have hγ0 : γ 0 < (4 : ℕ) / 2 := by rw [M.gamma_zero]; norm_num
  obtain ⟨c, hc, _C, hev⟩ := M.gramDiag_asymp_W hγ0
  have hev' : ∀ᶠ N in atTop, c * D.h N ^ (-(4 : ℝ)) ≤ gramDiag (D.K N) (D.a N) 0 := by
    filter_upwards [hev] with N hN
    have : 2 * γ 0 - ((4 : ℕ) : ℝ) = -(4 : ℝ) := by rw [M.gamma_zero]; norm_num
    rw [← this]; exact hN.1
  have h0 := M.design.R4_of_h hev'
  -- `D_{N,11}`
  have hB := M.gramDiag_boundary_tendsto_W (j := 1) (by rw [hγ1]; norm_num)
  rw [hS] at hB
  have hlim : (D.L / (2 * π)) ^ 4 * (2 * π ^ 2) / 2 = π ^ 2 * (D.L / (2 * π)) ^ 4 := by ring
  rw [hlim] at hB
  have hc1 : 0 < π ^ 2 * (D.L / (2 * π)) ^ 4 := by have := M.design.L_pos; positivity
  refine ⟨⟨_, by positivity, h0⟩, ?_, hB, ?_, ?_⟩
  · refine ⟨2 * (π ^ 2 * (D.L / (2 * π)) ^ 4 + 1), ?_⟩
    filter_upwards [hB.eventually (gt_mem_nhds (lt_add_one _)), hlogh.eventually_gt_atTop 0,
      (Real.tendsto_log_atTop.comp hR).eventually_ge_atTop |Real.log (D.c * π)|] with N h1 h2 h3
    simp only [Function.comp_apply] at h3
    have hh := M.design.h_pos N
    have e : Real.log (1 / D.h N) = Real.log (D.R N) - Real.log (D.c * π) := by
      rw [GridDesign.R, Real.log_div hcπ.ne' hh.ne', one_div, Real.log_inv]; ring
    have h4 : Real.log (1 / D.h N) ≤ 2 * Real.log (D.R N) := by
      rw [e]; linarith [neg_abs_le (Real.log (D.c * π))]
    rw [div_lt_iff₀ h2] at h1
    have : 0 ≤ π ^ 2 * (D.L / (2 * π)) ^ 4 + 1 := by positivity
    nlinarith
  · refine (Tendsto.pos_mul_atTop hc1 hB hlogh).congr' ?_
    filter_upwards [hlogh.eventually_gt_atTop 0] with N hl
    exact div_mul_cancel₀ _ hl.ne'
  · refine tendsto_atTop_mono' atTop h0 (Tendsto.const_mul_atTop (by positivity) ?_)
    exact (tendsto_pow_atTop (by norm_num)).comp hR

/-! ### Corollary `cor:matern` on the grid -/

lemma gridGc_d4_eq_one (M : GridModelPaperC2W D f μ e β γ γR) (hγ1 : γ 1 = 2) : gridGc e β γ D.c = 1 := by
  obtain ⟨N₀, M'⟩ := M.exists_shift
  have hI : 0 < gcInt e β γ D.c 0 0 := M'.toGridModelPaper.gcInt_diag_pos (i := 0) (by rw [M.gamma_zero]; norm_num)
  have h2 : γ 1 = ((4 : ℕ) : ℝ) / 2 := by rw [hγ1]; norm_num
  have h0 : γ 0 ≠ ((4 : ℕ) : ℝ) / 2 := by rw [M.gamma_zero]; norm_num
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [gridGc, or_self, Matrix.one_apply_eq]
    have e1 : ∫ u in closedBall (0 : Freq 4) (D.c * π), ‖u‖ ^ (-(2 * γ 0)) * gDir e β γ 0 u ^ 2 =
        gcInt e β γ D.c 0 0 := by
      unfold gcInt; congr 1; funext u; rw [show 2 * γ 0 = γ 0 + γ 0 by ring]; ring
    simp only [Fin.zero_eta, Fin.isValue]
    rw [e1, show ∫ u in closedBall (0 : Freq 4) (D.c * π), ‖u‖ ^ (-(γ 0 + γ 0)) * gDir e β γ 0 u *
      gDir e β γ 0 u = gcInt e β γ D.c 0 0 from rfl, Real.sqrt_mul_self hI.le, div_self hI.ne']
    split_ifs <;> simp
  all_goals simp [gridGc, h2]

variable {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
  [∀ N, IsProbabilityMeasure (P N)]
  {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **Corollary `cor:matern` for grid data** (`d = 4`, `γ_1 = 2`, `‖ẽ_1‖²_σ = |S³|`, `μ_1 = -μ_0β(α² - α_b²)`):
`G_c = I`, `D_{N,11}/log(1/h) → π²(L/2π)⁴` and `√(log(1/h))(α̂² - α²) ⇒ N(0, 16π²∫χ⁴/(β²(∫χ²)²))`. -/
theorem cor_matern_grid_W (M : GridModelPaperC2W D f μ e β γ γR) (hγ1 : γ 1 = 2)
    (hS : sphInt (fun y => dirC e 1 y * dirC e 1 y) = 2 * π ^ 2) {αb2 α2 : ℝ}
    (hμ1 : μ 1 = -μ 0 * β * (α2 - αb2))
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N)) {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0
      (16 * π ^ 2 * (∫ x, D.χ x ^ 4) / (β ^ 2 * (∫ x, D.χ x ^ 2) ^ 2)).toNNReal) P') :
    gridGc e β γ D.c = 1 ∧
    Tendsto (fun N => gramDiag (D.K N) (D.a N) 1 / Real.log (1 / D.h N)) atTop (𝓝 (π ^ 2 * (D.L / (2 * π)) ^ 4)) ∧
    TendstoInDistribution
      (fun N ω => √(Real.log (1 / D.h N)) *
        (αb2 - D.est N (ξ N ω).ofLp 1 / (β * D.est N (ξ N ω).ofLp 0) - α2)) atTop Z P P' := by
  have hβ : β ≠ 0 := by have := M.two_beta; intro h; rw [h] at this; norm_num at this
  have hμ0 := M.density.mu0_pos
  have hG1 := gridGc_d4_eq_one M hγ1
  obtain ⟨⟨c0, hc0, hD0⟩, ⟨C1, hC1⟩, hB, hD1, hD0t⟩ := M.d4_rates hγ1 hS
  have hR := M.design.R_tendsto
  refine ⟨hG1, hB, ?_⟩
  set κ := kappaChi D.χ D.L
  have hκ : 0 ≤ κ := kappaChi_nonneg _ M.design.L_pos.le
  set Smat : Matrix (Fin 2) (Fin 2) ℝ := (μ 0 ^ 2 * κ) • (gridGc e β γ D.c)⁻¹
  have hSpsd : Smat.PosSemidef := by
    simp only [Smat, hG1, inv_one]
    exact Matrix.PosSemidef.one.smul (by positivity)
  set W := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) Smat
  have hW : HasLaw (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) W W := HasLaw.id
  obtain ⟨-, hclt⟩ := thm_grid_a_W D f μ e β γ γR M ξ hξ hW
  set θ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 μ
  have hθ0 : θ 0 ≠ 0 := hμ0.ne'
  have hgrad := hasGradientAt_rangeEst hβ αb2 hθ0
  set lam : Fin 2 → ℝ := ![0, 1]
  have hD1pos : ∀ᶠ N in atTop, 0 < gramDiag (D.K N) (D.a N) 1 := hD1.eventually_gt_atTop 0
  have hs : ∀ j, Tendsto (fun N => √(gramDiag (D.K N) (D.a N) 1) / √(gramDiag (D.K N) (D.a N) j)) atTop
      (𝓝 (lam j)) := by
    intro j
    fin_cases j
    · have h1 := (tendsto_logpow_div hR hc0 hD0 1).const_mul C1
      rw [mul_zero] at h1
      have h2 : Tendsto (fun N => gramDiag (D.K N) (D.a N) 1 / gramDiag (D.K N) (D.a N) 0) atTop (𝓝 0) := by
        refine squeeze_zero' ?_ ?_ h1
        · filter_upwards [hD0, hR.eventually_gt_atTop 0] with N h1 h2
          exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (le_trans (by positivity) h1)
        · filter_upwards [hC1, hD0, hR.eventually_gt_atTop 0] with N hN h1 h2
          rw [pow_one, mul_div_assoc']
          exact div_le_div_of_nonneg_right hN (le_trans (by positivity) h1)
      show Tendsto _ atTop (𝓝 0)
      have h3 := h2.sqrt
      rw [Real.sqrt_zero] at h3
      exact h3.congr fun N => Real.sqrt_div' _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hD1pos] with N hN
      simp only [lam, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.head_cons]
      exact (div_self (Real.sqrt_pos.2 hN).ne').symm
  have hd : ∀ j : Fin 2, Tendsto (fun N => gramDiag (D.K N) (D.a N) j) atTop atTop := by
    intro j; fin_cases j
    · exact hD0t
    · exact hD1
  have hgm : ∀ N, AEMeasurable (fun ω => rangeEst β αb2 (WithLp.toLp 2 (D.est N (ξ N ω).ofLp))) (P N) := fun N =>
    (measurable_rangeEst β αb2).comp_aemeasurable
      (((PiLp.continuous_toLp 2 _).comp ((D.continuous_est N).comp (PiLp.continuous_ofLp 2 _))).measurable.comp_aemeasurable
        (hξ N).aemeasurable)
  obtain ⟨hconv, hlaw⟩ := delta_method_diagonal_gaussian (P := P)
    (θhat := fun N ω => WithLp.toLp 2 (D.est N (ξ N ω).ofLp)) (θ := θ) hgrad
    (d := fun N j => gramDiag (D.K N) (D.a N) j) hd (s := fun N => √(gramDiag (D.K N) (D.a N) 1)) hs
    hSpsd hW (by simpa [sqrtD] using hclt) hgm
  have hval : rangeGrad β θ ⬝ᵥ (Matrix.diagonal lam * Smat * (Matrix.diagonal lam).transpose) *ᵥ
      rangeGrad β θ = κ / β ^ 2 := by
    simp only [Smat, hG1, inv_one, rangeGrad, lam, θ]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.diagonal, Matrix.mul_apply, Matrix.one_apply]
    field_simp
  rw [hval] at hlaw
  have hgθ : rangeEst β αb2 θ = α2 := by
    simp only [rangeEst, θ]
    rw [hμ1]
    field_simp; ring
  rw [hgθ] at hconv
  have h1 : TendstoInDistribution (fun N ω => √(gramDiag (D.K N) (D.a N) 1) *
      (αb2 - D.est N (ξ N ω).ofLp 1 / (β * D.est N (ξ N ω).ofLp 0) - α2)) atTop (id : ℝ → ℝ) P
      (gaussianReal 0 (κ / β ^ 2).toNNReal) := by
    refine TendstoInDistribution.congr_law hconv aemeasurable_id ?_
    rw [hlaw.map_eq, Measure.map_id]
  have hlogh : Tendsto (fun N => Real.log (1 / D.h N)) atTop atTop := by
    simp only [one_div]; exact Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp M.design.h_nhdsGT)
  exact tendsto_explicit_gen M.design.L_pos hβ hlogh hB (fun N => (hgm N).sub_const α2) h1 hZ

/-- `‖ẽ_1‖²_σ = |S³| = 2π²` when `ẽ_1 ≡ 1`. -/
lemma sphInt_iso_four {e : Fin 2 → Freq 4 → ℝ} (he0 : ∀ y ∈ sphere (0 : Freq 4) 1, 0 < e 0 y) (he : IsoDir e 1) :
    sphInt (fun y => dirC e 1 y * dirC e 1 y) = 2 * π ^ 2 := by
  have h1 : sphInt (fun y => dirC e 1 y * dirC e 1 y) = sphInt (fun _ : Freq 4 => (1 : ℝ)) := by
    rw [sphInt, sphInt]; congr 1; funext y
    have hy : ‖(y : Freq 4)‖ = 1 := by simpa using y.2
    have hp := he0 y y.2
    simp only [dirC, hy, inv_one, one_smul, he y y.2, div_self hp.ne', mul_one]
  rw [h1, sphInt_one (by norm_num), sphereArea_four]

/-- **Corollary `cor:matern` for grid data, isotropic basis** (`ẽ_1 ≡ 1`, so `‖ẽ_1‖²_σ = |S³|`). -/
theorem cor_matern_grid_iso_W (M : GridModelPaperC2W D f μ e β γ γR) (hγ1 : γ 1 = 2) (he : IsoDir e 1)
    {αb2 α2 : ℝ} (hμ1 : μ 1 = -μ 0 * β * (α2 - αb2))
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N)) {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0
      (16 * π ^ 2 * (∫ x, D.χ x ^ 4) / (β ^ 2 * (∫ x, D.χ x ^ 2) ^ 2)).toNNReal) P') :
    gridGc e β γ D.c = 1 ∧
    Tendsto (fun N => gramDiag (D.K N) (D.a N) 1 / Real.log (1 / D.h N)) atTop (𝓝 (π ^ 2 * (D.L / (2 * π)) ^ 4)) ∧
    TendstoInDistribution
      (fun N ω => √(Real.log (1 / D.h N)) *
        (αb2 - D.est N (ξ N ω).ofLp 1 / (β * D.est N (ξ N ω).ofLp 0) - α2)) atTop Z P P' := by
  exact cor_matern_grid_W M hγ1 (sphInt_iso_four M.basis.e0_pos he) hμ1 ξ hξ hZ

/-! ### Corollary `cor:materbeta` on the grid -/

lemma GridDesign.gramDiag_aE_castSucc' {d J : ℕ} (D : GridDesign d J) (lam : ℕ → (Fin d → ℤ) → ℝ) (N : ℕ)
    (i : Fin (J + 1)) : gramDiag (D.K N) (D.aE lam N) i.castSucc = gramDiag (D.K N) (D.a N) i := by
  simp [gramDiag, GridDesign.aE]

/-- **Corollary `cor:materbeta` for grid data** (`ν` unknown, gridded ratio pilot of Theorem `thm:grid`(b)):
`d = 4`, `γ_1 = 2`, `‖ẽ_1‖²_σ = |S³|`, `μ_1 = -μ_0β(α² - α_b²)`; with `α̂² = α_b² - μ̂_1/(β̂μ̂_0)`,
`√(log(1/h))(α̂² - α²) ⇒ N(0, 16π²∫χ⁴/(β²(∫χ²)²))` (via `√D_{N,11}(α̂² - α²) ⇒ N(0, κ_χ/β²)`). -/
theorem cor_materbeta_grid_W {bF eF ℓ : ℝ → Fin 2 → Freq 4 → ℝ} {𝓑 : Set ℝ}
    (M : GridModelDW D f μ bF eF ℓ 𝓑 β γ γR) (hoff : MeasOffB bF 𝓑) (hγ1 : γ 1 = 2)
    (hS : sphInt (fun y => dirC (eF β) 1 y * dirC (eF β) 1 y) = 2 * π ^ 2) {αb2 α2 : ℝ}
    (hμ1 : μ 1 = -μ 0 * β * (α2 - αb2)) {η : ℝ}
    (hw : ((4 : ℕ) : ℝ) / (8 * β) < η ∧ η < min (1 / 2) (1 - ((4 : ℕ) : ℝ) / (4 * 2)))
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N)) {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0
      (16 * π ^ 2 * (∫ x, D.χ x ^ 4) / (β ^ 2 * (∫ x, D.χ x ^ 2) ^ 2)).toNNReal) P') :
    TendstoInDistribution
      (fun N ω => √(Real.log (1 / D.h N)) *
        (αb2 - D.muHat bF (D.pilotRatio η) N (ξ N ω).ofLp 1 /
          (D.betaHat bF (D.pilotRatio η) N (ξ N ω).ofLp * D.muHat bF (D.pilotRatio η) N (ξ N ω).ofLp 0) - α2))
      atTop Z P P' := by
  have MM := M.model
  have hβ : β ≠ 0 := by have := MM.two_beta; intro h; rw [h] at this; norm_num at this
  have hμ0 := MM.density.mu0_pos
  obtain ⟨⟨c0, hc0, hD0⟩, ⟨C1, hC1⟩, hB1, hD1t, -⟩ := MM.d4_rates hγ1 hS
  have hR := MM.design.R_tendsto
  set κ := kappaChi D.χ D.L
  have hκ : 0 ≤ κ := kappaChi_nonneg _ MM.design.L_pos.le
  set βt := D.pilotRatio η
  set Ge := gridGe (eF β) β γ (ℓ β 0) D.c
  set lamP := D.lamP (eF β 0) (ℓ β 0) β (μ 0)
  obtain ⟨N₀, M'⟩ := M.exists_shift
  have hB : ∀ N j k, Measurable fun b => D.Bb bF b N j k := M'.measurable_Bb_any hoff
  have hξm : ∀ N, AEMeasurable (ξ N) (P N) := fun N => (hξ N).aemeasurable
  have hβt : ∀ N, AEMeasurable (fun ω => βt N (ξ N ω).ofLp) (P N) := fun N =>
    (D.measurable_pilotRatio η N).comp_aemeasurable ((PiLp.continuous_ofLp 2 _).measurable.comp_aemeasurable (hξm N))
  -- the Gaussian limit of Theorem `thm:grid`(b)
  set Smat : Matrix (Fin 3) (Fin 3) ℝ := (μ 0 ^ 2 * κ) • Ge⁻¹
  have hmR : (2 : ℝ) ≤ γR := by have := MM.gammaR; norm_num at this; linarith
  have hmj : ∀ j : Fin 2, j ≠ 0 → (2 : ℝ) ≤ γ j := by
    intro j hj
    have : j = 1 := by fin_cases j <;> simp_all
    subst this; rw [hγ1]
  have hGpos : Ge.PosDef := (thm_grid_b_paper_W D f μ bF eF ℓ 𝓑 β γ γR M (m := 2) (by norm_num) le_rfl hmR hmj hw
    hoff ξ hξ (HasLaw.id (μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 3)) Smat))).1
  have hSpsd : Smat.PosSemidef := hGpos.inv.posSemidef.smul (by positivity)
  set W := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 3)) Smat
  have hW : HasLaw (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) W W := HasLaw.id
  obtain ⟨-, hclt⟩ := thm_grid_b_paper_W D f μ bF eF ℓ 𝓑 β γ γR M (m := 2) (by norm_num) le_rfl hmR hmj hw
    hoff ξ hξ hW
  set V : ∀ N, Ω N → EuclideanSpace ℝ (Fin 3) := fun N ω =>
    Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.aE lamP N))
      (WithLp.toLp 2 (D.errE bF βt β μ N (ξ N ω).ofLp))
  have hVO : IsBigOP P atTop V 1 := GaussianLean.TendstoInDistribution.isBigOP_one hclt
  have hcoord : ∀ j : Fin 3, IsBigOP P atTop (fun N ω => V N ω j) 1 := fun j =>
    hVO.of_norm_le 1 (Eventually.of_forall fun N ω => by rw [one_mul]; exact PiLp.norm_apply_le _ j)
  -- notation
  set m0 : ∀ N, Ω N → ℝ := fun N ω => D.muHat bF βt N (ξ N ω).ofLp 0
  set m1 : ∀ N, Ω N → ℝ := fun N ω => D.muHat bF βt N (ξ N ω).ofLp 1
  set bh : ∀ N, Ω N → ℝ := fun N ω => D.betaHat bF βt N (ξ N ω).ofLp
  set D0 : ℕ → ℝ := fun N => gramDiag (D.K N) (D.a N) 0
  set D1 : ℕ → ℝ := fun N => gramDiag (D.K N) (D.a N) 1
  set Db : ℕ → ℝ := fun N => gramDiag (D.K N) (D.aE lamP N) (Fin.last _)
  set lR : ℕ → ℝ := fun N => Real.log (D.R N)
  have hVi : ∀ N ω i, V N ω i = √(gramDiag (D.K N) (D.aE lamP N) i) * D.errE bF βt β μ N (ξ N ω).ofLp i := by
    intro N ω i
    simp only [V, Matrix.toEuclideanCLM_toLp, sqrtD, mulVec_diagonal]
  have hV0 : ∀ N ω, V N ω 0 = √(D0 N) * (m0 N ω - 2 * m0 N ω * (bh N ω - β) * lR N - μ 0) := by
    intro N ω
    rw [hVi, show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl, GridDesign.gramDiag_aE_castSucc']
    simp only [GridDesign.errE, Fin.snoc_castSucc, GridDesign.muHatC, ite_true]
    rfl
  have hV1 : ∀ N ω, V N ω 1 = √(D1 N) * (m1 N ω - μ 1) := by
    intro N ω
    rw [hVi, show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl, GridDesign.gramDiag_aE_castSucc']
    simp only [GridDesign.errE, Fin.snoc_castSucc]
    rw [ite_eq_right_of_eq_false _ _ (show ((1 : Fin 2) = 0) = False by decide)]
  have hV2 : ∀ N ω, V N ω 2 = √(Db N) * (bh N ω - β) := by
    intro N ω
    rw [hVi, show (2 : Fin 3) = Fin.last 2 from rfl]
    simp only [GridDesign.errE, Fin.snoc_last]
    rfl
  -- deterministic rates
  have hLb : 0 < μ 0 ^ 2 * ((D.L / (2 * π)) ^ 4 *
      (∫ u in closedBall (0 : Freq 4) (D.c * π), phiBetaC (eF β 0) (ℓ β 0) β D.c u ^ 2) / 2) := by
    have hI : 0 < ∫ u in closedBall (0 : Freq 4) (D.c * π), phiBetaC (eF β 0) (ℓ β 0) β D.c u ^ 2 := by
      have := M'.int_sq_pos (Fin.last _) (bdE_last γ)
      simp only [PsiGc, Fin.snoc_last] at this
      exact this
    have := MM.design.L_pos
    positivity
  set Lb := μ 0 ^ 2 * ((D.L / (2 * π)) ^ 4 *
      (∫ u in closedBall (0 : Freq 4) (D.c * π), phiBetaC (eF β 0) (ℓ β 0) β D.c u ^ 2) / 2)
  have hbt := M.gramDiag_beta_tendsto_W
  have hDb' : ∀ᶠ N in atTop, Lb / 2 * D.h N ^ (-(4 : ℝ)) ≤ Db N := by
    filter_upwards [hbt.eventually (lt_mem_nhds (show Lb / 2 < Lb by linarith))] with N hN
    have hh := MM.design.h_pos N
    have hx : D.h N ^ ((4 : ℕ) : ℝ) * D.h N ^ (-(4 : ℝ)) = 1 := by
      rw [← Real.rpow_add hh]; norm_num
    have hp : 0 < D.h N ^ (-(4 : ℝ)) := Real.rpow_pos_of_pos hh _
    calc Lb / 2 * D.h N ^ (-(4 : ℝ)) ≤ D.h N ^ ((4 : ℕ) : ℝ) * Db N * D.h N ^ (-(4 : ℝ)) :=
          mul_le_mul_of_nonneg_right hN.le hp.le
      _ = Db N := by rw [mul_comm (D.h N ^ ((4 : ℕ) : ℝ)), mul_assoc, hx, mul_one]
  have hDb := MM.design.R4_of_h hDb'
  set cb := Lb / 2 / (D.c * π) ^ 4
  have hcb : 0 < cb := by have := mul_pos MM.design.c_pos Real.pi_pos; positivity
  have hDbpos : ∀ᶠ N in atTop, 0 < Db N := by
    filter_upwards [hDb, hR.eventually_gt_atTop 0] with N h1 h2; exact lt_of_lt_of_le (by positivity) h1
  have hD0pos : ∀ᶠ N in atTop, 0 < D0 N := by
    filter_upwards [hD0, hR.eventually_gt_atTop 0] with N h1 h2; exact lt_of_lt_of_le (by positivity) h1
  have hD1pos : ∀ᶠ N in atTop, 0 < D1 N := hD1t.eventually_gt_atTop 0
  have hlog0 : ∀ᶠ N in atTop, 0 ≤ lR N := by
    filter_upwards [hR.eventually_ge_atTop 1] with N h; exact Real.log_nonneg h
  have hratio : ∀ (x : ℕ → ℝ) (Dx : ℕ → ℝ) (cx : ℝ), 0 < cx → (∀ᶠ N in atTop, cx * D.R N ^ 4 ≤ Dx N) →
      ∀ (n : ℕ) (C : ℝ), (∀ᶠ N in atTop, 0 ≤ x N ∧ x N ≤ C * lR N ^ n) →
      Tendsto (fun N => √(x N / Dx N)) atTop (𝓝 0) := by
    intro x Dx cx hcx hDx n C hx
    have h1 := (tendsto_logpow_div hR hcx hDx n).const_mul C
    rw [mul_zero] at h1
    have h2 : Tendsto (fun N => x N / Dx N) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ h1
      · filter_upwards [hx, hDx, hR.eventually_gt_atTop 0] with N hN h1 h2
        exact div_nonneg hN.1 (le_trans (by positivity) h1)
      · filter_upwards [hx, hDx, hR.eventually_gt_atTop 0] with N hN h1 h2
        rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right hN.2 (le_trans (by positivity) h1)
    simpa using h2.sqrt
  have hD1ev : ∀ᶠ N in atTop, 0 ≤ D1 N ∧ D1 N ≤ C1 * lR N ^ 1 := by
    filter_upwards [hC1] with N hN
    exact ⟨Finset.sum_nonneg fun _ _ => sq_nonneg _, by simpa using hN⟩
  have hu1 : Tendsto (fun N => √(D1 N / Db N)) atTop (𝓝 0) := hratio D1 Db cb hcb hDb 1 C1 hD1ev
  have hu3 : Tendsto (fun N => √(D1 N / D0 N)) atTop (𝓝 0) := hratio D1 D0 c0 hc0 hD0 1 C1 hD1ev
  have hu2 : Tendsto (fun N => √(D1 N * lR N ^ 2 / Db N)) atTop (𝓝 0) := by
    refine hratio _ Db cb hcb hDb 3 |C1| ?_
    filter_upwards [hD1ev, hlog0] with N hN hl
    refine ⟨mul_nonneg hN.1 (sq_nonneg _), ?_⟩
    calc D1 N * lR N ^ 2 ≤ C1 * lR N ^ 1 * lR N ^ 2 := mul_le_mul_of_nonneg_right hN.2 (sq_nonneg _)
      _ ≤ |C1| * lR N ^ 3 := by
        rw [show C1 * lR N ^ 1 * lR N ^ 2 = C1 * lR N ^ 3 by ring]
        exact mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hl 3)
  have hu4 : Tendsto (fun N => √(lR N ^ 2 / Db N)) atTop (𝓝 0) :=
    hratio _ Db cb hcb hDb 2 1 (by filter_upwards [hlog0] with N hl; exact ⟨sq_nonneg _, by simp⟩)
  have hu5 : Tendsto (fun N => √(1 / D0 N)) atTop (𝓝 0) :=
    hratio _ D0 c0 hc0 hD0 0 1 (by filter_upwards with N; simp)
  have hu6 : Tendsto (fun N => √(1 / Db N)) atTop (𝓝 0) :=
    hratio _ Db cb hcb hDb 0 1 (by filter_upwards with N; simp)
  have hs1inv : Tendsto (fun N => (√(D1 N))⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp hD1t).inv_tendsto_atTop
  -- the pieces
  have hb : TendstoInProb P atTop (fun N ω => bh N ω - β) 0 := by
    refine TendstoInProb.congr_ev' (tendstoInProb_det_mul' hu6 (hcoord 2)) ?_
    filter_upwards [hDbpos] with N hN ω
    rw [hV2, ← mul_assoc, ← sqrt_eq_sqrt_div_mul hN, Real.sqrt_one, one_mul]
  have hx : TendstoInProb P atTop (fun N ω => (bh N ω - β) * lR N) 0 := by
    refine TendstoInProb.congr_ev' (tendstoInProb_det_mul' hu4 (hcoord 2)) ?_
    filter_upwards [hDbpos, hlog0] with N hN hl ω
    rw [hV2, ← mul_assoc, ← sqrt_eq_sqrt_div_mul hN, Real.sqrt_sq hl]; ring
  have hy : TendstoInProb P atTop (fun N ω => m0 N ω - 2 * m0 N ω * (bh N ω - β) * lR N) (μ 0) := by
    have := (tendstoInProb_det_mul' hu5 (hcoord 0)).add (tendstoInProb_const (P := P) (l := atTop) (μ 0))
    rw [zero_add] at this
    refine TendstoInProb.congr_ev' this ?_
    filter_upwards [hD0pos] with N hN ω
    rw [hV0, ← mul_assoc, ← sqrt_eq_sqrt_div_mul hN, Real.sqrt_one, one_mul]; ring
  have hm0 : TendstoInProb P atTop m0 (μ 0) := by
    have hg := (hy.prodMk hx).continuousAt_comp (g := fun p : ℝ × ℝ => p.1 / (1 - 2 * p.2))
      (by fun_prop (disch := norm_num))
    simp only [mul_zero, sub_zero, div_one] at hg
    refine TendstoInProb.congr_near' (δ := 1 / 4) (by norm_num) hg hx fun N ω h => ?_
    rw [sub_zero] at h
    have hne : 1 - 2 * ((bh N ω - β) * lR N) ≠ 0 := by
      intro h0; have := abs_lt.1 h; linarith
    rw [eq_div_iff hne]; ring
  have hq1 : TendstoInProb P atTop (fun N ω => √(D1 N) * (bh N ω - β)) 0 := by
    refine TendstoInProb.congr_ev' (tendstoInProb_det_mul' hu1 (hcoord 2)) ?_
    filter_upwards [hDbpos] with N hN ω
    rw [hV2, ← mul_assoc, ← sqrt_eq_sqrt_div_mul hN]
  have hq2 : TendstoInProb P atTop
      (fun N ω => √(D1 N) * (m0 N ω - 2 * m0 N ω * (bh N ω - β) * lR N - μ 0)) 0 := by
    refine TendstoInProb.congr_ev' (tendstoInProb_det_mul' hu3 (hcoord 0)) ?_
    filter_upwards [hD0pos] with N hN ω
    rw [hV0, ← mul_assoc, ← sqrt_eq_sqrt_div_mul hN]
  have hq3 : TendstoInProb P atTop (fun N ω => √(D1 N) * (bh N ω - β) * lR N) 0 := by
    refine TendstoInProb.congr_ev' (tendstoInProb_det_mul' hu2 (hcoord 2)) ?_
    filter_upwards [hDbpos, hlog0, hD1pos] with N hN hl h1 ω
    rw [hV2, ← mul_assoc, ← sqrt_eq_sqrt_div_mul hN, Real.sqrt_mul h1.le, Real.sqrt_sq hl]; ring
  have hq : TendstoInProb P atTop (fun N ω => √(D1 N) * (bh N ω * m0 N ω - β * μ 0)) 0 := by
    have h := (tendstoInProb_mul' hm0 hq1).add (tendstoInProb_mul' (tendstoInProb_const (P := P)
      (l := atTop) β) (hq2.add (tendstoInProb_mul' (tendstoInProb_const (P := P) (l := atTop) 2)
        (tendstoInProb_mul' hm0 hq3))))
    simp only [mul_zero, add_zero] at h
    refine TendstoInProb.congr_ev' h (Eventually.of_forall fun N ω => ?_)
    ring
  have hbm : TendstoInProb P atTop (fun N ω => bh N ω * m0 N ω) (β * μ 0) :=
    tendstoInProb_mul' (tendstoInProb_of_sub' hb) hm0
  have hβμ : β * μ 0 ≠ 0 := mul_ne_zero hβ hμ0.ne'
  have hsΔ : TendstoInProb P atTop (fun N ω => √(D1 N) * (1 / (β * μ 0) - 1 / (bh N ω * m0 N ω))) 0 := by
    have hh := hbm.continuousAt_comp (g := fun x : ℝ => 1 / (β * μ 0 * x))
      (by fun_prop (disch := exact mul_ne_zero hβμ hβμ))
    have h := tendstoInProb_mul' hq hh
    rw [zero_mul] at h
    refine TendstoInProb.congr_near' (δ := |β * μ 0| / 2) (by positivity) h hbm fun N ω hN => ?_
    have hne : bh N ω * m0 N ω ≠ 0 := by
      intro h0; rw [h0, zero_sub, abs_neg] at hN; linarith [abs_pos.2 hβμ]
    have hb0 : bh N ω ≠ 0 := left_ne_zero_of_mul hne
    have hm0' : m0 N ω ≠ 0 := right_ne_zero_of_mul hne
    field_simp
  have hΔ : TendstoInProb P atTop (fun N ω => 1 / (β * μ 0) - 1 / (bh N ω * m0 N ω)) 0 := by
    have h := tendstoInProb_mul' (tendstoInProb_of_tendsto (P := P) hs1inv) hsΔ
    rw [zero_mul] at h
    refine TendstoInProb.congr_ev' h ?_
    filter_upwards [hD1pos] with N hN ω
    field_simp
  -- the linear term and the remainder
  set v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (Pi.single 1 (-1 / (β * μ 0)))
  have hlin := GaussianLean.TendstoInDistribution.continuous_comp' (g := fun x => ⟪v, x⟫)
    (continuous_const.inner continuous_id) hclt
  have hinner : ∀ x : EuclideanSpace ℝ (Fin 3), ⟪v, x⟫ = -1 / (β * μ 0) * x 1 := by
    intro x
    simp [v, PiLp.inner_apply]
    ring
  have hrem : IsLittleOP P atTop (fun N ω => √(D1 N) * (αb2 - m1 N ω / (bh N ω * m0 N ω) - α2) -
      ⟪v, V N ω⟫) 1 := by
    rw [← tendstoInProb_zero_iff]
    have h := ((hcoord 1).of_norm_le_mul_isLittleOP (tendstoInProb_zero_iff.1 hΔ) 1
      (W := fun N ω => V N ω 1 * (1 / (β * μ 0) - 1 / (bh N ω * m0 N ω)))
      (Eventually.of_forall fun N ω => by rw [norm_mul, one_mul]))
    have h' := (tendstoInProb_zero_iff.2 (by simpa using h)).add
      (tendstoInProb_mul' (tendstoInProb_const (P := P) (l := atTop) (μ 1)) hsΔ)
    simp only [mul_zero, add_zero] at h'
    refine TendstoInProb.congr_ev' h' (Eventually.of_forall fun N ω => ?_)
    have hα : α2 = αb2 - μ 1 / (β * μ 0) := by rw [hμ1]; field_simp; ring
    rw [hinner, hV1, hα]
    ring
  have hgm : ∀ N, AEMeasurable (fun ω => αb2 - m1 N ω / (bh N ω * m0 N ω) - α2) (P N) := by
    intro N
    have hO := (PiLp.continuous_ofLp 2 _).measurable.comp_aemeasurable (D.aemeasurable_oneStep' bF hB hξm hβt N)
    have hc : ∀ i, AEMeasurable (fun ω => D.oneStep bF βt N (ξ N ω).ofLp i) (P N) :=
      fun i => (measurable_pi_apply i).comp_aemeasurable hO
    exact (((hc _).div ((hc _).mul (hc _))).const_sub αb2).sub_const α2
  have hconv := tendstoInDistribution_of_isLittleOP_sub hlin hrem (fun N => (hgm N).const_mul _)
  -- identify the limit law: `(G_{e,c}⁻¹)_{11} = 1`
  have hlaw := hW.inner_multivariateGaussian hSpsd v
  have hcol : Ge *ᵥ Pi.single 1 1 = Pi.single 1 1 := by
    have hb1 : bdE (d := 4) γ 1 := by
      rw [show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl, bdE_castSucc, hγ1]; norm_num
    ext i
    rw [mulVec_single_one, Matrix.col_apply]
    simp only [Ge, gridGe, Matrix.of_apply, hb1, or_true, ite_true, Pi.single_apply]
  have hinv : Ge⁻¹ *ᵥ Pi.single 1 1 = Pi.single 1 1 := by
    have hU : IsUnit Ge.det := isUnit_iff_ne_zero.2 hGpos.det_pos.ne'
    conv_lhs => rw [← hcol]
    rw [mulVec_mulVec, nonsing_inv_mul _ hU, one_mulVec]
  have hvar : v ⬝ᵥ Smat *ᵥ v = κ / β ^ 2 := by
    have e1 : (WithLp.ofLp v : Fin 3 → ℝ) = (-1 / (β * μ 0)) • Pi.single 1 1 := by
      ext i; simp [v, Pi.single_apply]
    simp only [Smat]
    rw [show (v ⬝ᵥ ((μ 0 ^ 2 * κ) • Ge⁻¹) *ᵥ v) =
      (WithLp.ofLp v) ⬝ᵥ ((μ 0 ^ 2 * κ) • Ge⁻¹) *ᵥ (WithLp.ofLp v) from rfl, e1, smul_mulVec,
      mulVec_smul, hinv]
    simp [dotProduct, Pi.single_apply]
    field_simp
  rw [hvar] at hlaw
  have h1 : TendstoInDistribution (fun N ω => √(D1 N) * (αb2 - m1 N ω / (bh N ω * m0 N ω) - α2)) atTop
      (id : ℝ → ℝ) P (gaussianReal 0 (κ / β ^ 2).toNNReal) := by
    refine TendstoInDistribution.congr_law hconv aemeasurable_id ?_
    rw [hlaw.map_eq, inner_zero_right, Measure.map_id]
  have hlogh : Tendsto (fun N => Real.log (1 / D.h N)) atTop atTop := by
    simp only [one_div]; exact Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp MM.design.h_nhdsGT)
  exact tendsto_explicit_gen MM.design.L_pos hβ hlogh hB1 hgm h1 hZ

/-! ### The Matérn witnesses (`Families.MaternGrid`) -/

lemma mFam_measOffB_grid (A : ℝ) : MeasOffB (mFam (d := 4) A 1) (Set.Ioi 0) := by
  intro j
  simp only [mFam, mBasis]
  fun_prop

/-- **Corollary `cor:matern` for the gridded Matérn field** (`d = 4`, `β = ν + 2`, `α_b² = A`, the concrete grid
design `mGrid` of `Families.MaternGrid`): `G_c = I`, `D_{N,11}/log(1/h) → π²(L/2π)⁴` and
`√(log(1/h))(α_b² - μ̂^h_1/(βμ̂^h_0) - α²) ⇒ N(0, 16π²∫χ⁴/(β²(∫χ²)²))`. -/
theorem cor_matern_grid_matern {A C0 α2 ν : ℝ} (hA : 0 < A) (hC : 0 < C0) (hα : 0 < α2) (hν : 0 < ν)
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin ((mGrid 4 1 A (ν + 2)).n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 ((mGrid 4 1 A (ν + 2)).S (mDensity C0 α2 (ν + 2)) N)) (P N))
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 (16 * π ^ 2 * (∫ x, (mGrid 4 1 A (ν + 2)).χ x ^ 4) /
      ((ν + 2) ^ 2 * (∫ x, (mGrid 4 1 A (ν + 2)).χ x ^ 2) ^ 2)).toNNReal) P') :
    gridGc (mDir (d := 4) 1) (ν + 2) (mGamma 1) (mGrid 4 1 A (ν + 2)).c = 1 ∧
    Tendsto (fun N => gramDiag ((mGrid 4 1 A (ν + 2)).K N) ((mGrid 4 1 A (ν + 2)).a N) 1 /
      Real.log (1 / (mGrid 4 1 A (ν + 2)).h N)) atTop (𝓝 (π ^ 2 * ((mGrid 4 1 A (ν + 2)).L / (2 * π)) ^ 4)) ∧
    TendstoInDistribution
      (fun N ω => √(Real.log (1 / (mGrid 4 1 A (ν + 2)).h N)) *
        (A - (mGrid 4 1 A (ν + 2)).est N (ξ N ω).ofLp 1 / ((ν + 2) * (mGrid 4 1 A (ν + 2)).est N (ξ N ω).ofLp 0) -
          α2)) atTop Z P P' := by
  have M := (matern_gridModelD_d4 hA hC hα hν).model.toW
  exact cor_matern_grid_iso_W M (by simp [mGamma]) (fun _ _ => rfl) (matern_mu1 C0 α2 A (ν + 2)) ξ hξ hZ

/-- **Corollary `cor:materbeta` for the gridded Matérn field** (`ν` unknown, gridded ratio pilot with
`d/(8β) < η < 1/2`): `√(log(1/h))(α_b² - μ̂_1/(β̂μ̂_0) - α²) ⇒ N(0, 16π²∫χ⁴/(β²(∫χ²)²))`. -/
theorem cor_materbeta_grid_matern {A C0 α2 ν : ℝ} (hA : 0 < A) (hC : 0 < C0) (hα : 0 < α2) (hν : 0 < ν) {η : ℝ}
    (hw : ((4 : ℕ) : ℝ) / (8 * (ν + 2)) < η ∧ η < min (1 / 2) (1 - ((4 : ℕ) : ℝ) / (4 * 2)))
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin ((mGrid 4 1 A (ν + 2)).n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 ((mGrid 4 1 A (ν + 2)).S (mDensity C0 α2 (ν + 2)) N)) (P N))
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 (16 * π ^ 2 * (∫ x, (mGrid 4 1 A (ν + 2)).χ x ^ 4) /
      ((ν + 2) ^ 2 * (∫ x, (mGrid 4 1 A (ν + 2)).χ x ^ 2) ^ 2)).toNNReal) P') :
    TendstoInDistribution
      (fun N ω => √(Real.log (1 / (mGrid 4 1 A (ν + 2)).h N)) *
        (A - (mGrid 4 1 A (ν + 2)).muHat (mFam A 1) ((mGrid 4 1 A (ν + 2)).pilotRatio η) N (ξ N ω).ofLp 1 /
          ((mGrid 4 1 A (ν + 2)).betaHat (mFam A 1) ((mGrid 4 1 A (ν + 2)).pilotRatio η) N (ξ N ω).ofLp *
            (mGrid 4 1 A (ν + 2)).muHat (mFam A 1) ((mGrid 4 1 A (ν + 2)).pilotRatio η) N (ξ N ω).ofLp 0) - α2))
      atTop Z P P' := by
  have M := (matern_gridModelD_d4 hA hC hα hν).toW
  exact cor_materbeta_grid_W M (mFam_measOffB_grid A) (by simp [mGamma])
    (sphInt_iso_four M.model.basis.e0_pos (fun _ _ => rfl)) (matern_mu1 C0 α2 A (ν + 2)) hw ξ hξ hZ

end Microergodic
