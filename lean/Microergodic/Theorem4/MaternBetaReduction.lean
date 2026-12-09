import Mathlib
import Microergodic.Theorem4.OneStepReduction
import Microergodic.Families.MaternRangeDelta

/-!
# Corollary `cor:materbeta` (Matérn, `d = 4`, unknown smoothness)
(paper: Corollary `cor:materbeta` and its proof)

Setting of Theorem `thm:unknownbeta` (`thm_unknownbeta_logPgram`) with `d = 4`, `J = 1`, `γ_1 = 2 = d/2` and the
Matérn relation `μ_1 = -μ_0β(α² - α_b²)`. With the log-periodogram pilot (valid since `min(γ₁, 2) = 2 > d/4 = 1`)
and `α̂² = α_b² - μ̂_1/(β̂μ̂_0)`:

`cor_materbeta`: `√D_{N,11}(α̂² - α²) ⇒ N(0, κ_χ/β²)`, the limit of Corollary `cor:matern`, unchanged.

**Proof** (as in the paper): by Theorem `thm:unknownbeta` the boundary coordinate `μ̂_1` has the limit of Theorem
`thm:clt` (`(G_e⁻¹)_{11} = 1`, since the `μ_1`-column of `G_e` is the unit vector), and `β̂ - β`, `μ̂^c_0 - μ_0` are
`O_P(N^{-2})` while `D_{N,11} ≍ log N`; so `μ̂_0 → μ_0`, `√D_{N,11}(β̂μ̂_0 - βμ_0) → 0` in probability, and the
delta-method remainder vanishes (Slutsky).

**Hypothesis** besides those of Theorem `thm:unknownbeta`: `(G_e)_{1β} = 0` ("`(G_e)_{Jβ} = 0` if `γ_J = d/2`").
The other entries of the `μ_1`-column of `G_e` are derived from Lemma `lem:G` (`contG = I`).
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean Finset
open scoped Real Topology RealInnerProductSpace

namespace Microergodic

set_option linter.unusedSectionVars false

/-! ### Convergence in probability: small tools -/

section Tools

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Eventual pointwise equality transfers convergence in probability. -/
lemma TendstoInProb.congr_ev {X Y : ℕ → Ω → ℝ} {c : ℝ} (h : TendstoInProb (fun _ => P) atTop X c)
    (hXY : ∀ᶠ N in atTop, ∀ ω, X N ω = Y N ω) : TendstoInProb (fun _ => P) atTop Y c := by
  intro ε hε
  refine (h ε hε).congr' ?_
  filter_upwards [hXY] with N hN
  congr 1; ext ω; simp only [Set.mem_ofPred_eq, hN ω]

/-- If `X = Y` wherever `Z` is `δ`-close to `z`, `Z → z` and `Y → c`, then `X → c`. -/
lemma TendstoInProb.congr_near {X Y Z : ℕ → Ω → ℝ} {c z δ : ℝ} (hδ : 0 < δ)
    (hY : TendstoInProb (fun _ => P) atTop Y c) (hZ : TendstoInProb (fun _ => P) atTop Z z)
    (h : ∀ N ω, |Z N ω - z| < δ → X N ω = Y N ω) : TendstoInProb (fun _ => P) atTop X c := by
  intro ε hε
  have hs := (hY ε hε).add (hZ δ hδ)
  rw [add_zero] at hs
  refine tendsto_zero_of_eventually_le hs (Eventually.of_forall fun N => ?_)
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  simp only [Set.mem_ofPred_eq, Set.mem_union, Real.norm_eq_abs] at hω ⊢
  by_cases hz : |Z N ω - z| < δ
  · left; rw [← h N ω hz]; exact hω
  · right; exact not_lt.1 hz

lemma tendstoInProb_of_sub {X : ℕ → Ω → ℝ} {c : ℝ}
    (h : TendstoInProb (fun _ => P) atTop (fun N ω => X N ω - c) 0) : TendstoInProb (fun _ => P) atTop X c := by
  intro ε hε; simpa using h ε hε

/-- A deterministic factor `u_N → 0` times an `O_P(1)` sequence tends to `0` in probability. -/
lemma tendstoInProb_det_mul {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0)) {X : ℕ → Ω → ℝ}
    (hX : IsBigOP (fun _ => P) atTop X 1) : TendstoInProb (fun _ => P) atTop (fun N ω => u N * X N ω) 0 := by
  rw [tendstoInProb_zero_iff]
  have hu' : IsLittleOP (fun _ => P) atTop (fun N (_ : Ω) => u N) 1 :=
    isLittleOP_of_isLittleO ((Asymptotics.isLittleO_one_iff ℝ).2 hu)
  have := hu'.of_norm_le_mul hX 1 (W := fun N ω => u N * X N ω)
    (Eventually.of_forall fun N ω => le_of_eq (by rw [one_mul, norm_mul]))
  simpa using this

lemma tendstoInProb_mul {X Y : ℕ → Ω → ℝ} {a b : ℝ} (hX : TendstoInProb (fun _ => P) atTop X a)
    (hY : TendstoInProb (fun _ => P) atTop Y b) : TendstoInProb (fun _ => P) atTop (fun N ω => X N ω * Y N ω) (a * b) :=
  hX.smul hY

/-- `log^n R_N / D_N → 0` when `D_N ≥ c R_N⁴`. -/
lemma tendsto_logpow_div {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) {c : ℝ} (hc : 0 < c) {Dβ : ℕ → ℝ}
    (hD : ∀ᶠ N in atTop, c * R N ^ 4 ≤ Dβ N) (n : ℕ) :
    Tendsto (fun N => Real.log (R N) ^ n / Dβ N) atTop (𝓝 0) := by
  have h0 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 n one_ne_zero).comp hR
  have h1 : Tendsto (fun N => c⁻¹ * (Real.log (R N) ^ n / (1 * R N + 0))) atTop (𝓝 0) := by
    simpa using h0.const_mul c⁻¹
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [hD, hR.eventually_ge_atTop 1] with N hN h1
    exact div_nonneg (pow_nonneg (Real.log_nonneg h1) _) (le_trans (by positivity) hN)
  · filter_upwards [hD, hR.eventually_ge_atTop 1] with N hN h1
    have hl : 0 ≤ Real.log (R N) ^ n := pow_nonneg (Real.log_nonneg h1) _
    have hR4 : R N ≤ R N ^ 4 := by
      calc R N = R N ^ 1 := (pow_one _).symm
        _ ≤ R N ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
    have hpos : 0 < c * R N ^ 4 := by positivity
    calc Real.log (R N) ^ n / Dβ N ≤ Real.log (R N) ^ n / (c * R N ^ 4) := div_le_div_of_nonneg_left hl hpos hN
      _ ≤ Real.log (R N) ^ n / (c * R N) := div_le_div_of_nonneg_left hl (by positivity)
          (mul_le_mul_of_nonneg_left hR4 hc.le)
      _ = _ := by rw [one_mul, add_zero]; field_simp

/-- `√a = √(a/b)·√b` for `b > 0`. -/
lemma sqrt_eq_sqrt_div_mul {a b : ℝ} (hb : 0 < b) : √a = √(a / b) * √b := by
  by_cases ha : 0 ≤ a
  · rw [← Real.sqrt_mul (div_nonneg ha hb.le), div_mul_cancel₀ _ hb.ne']
  · have : a / b < 0 := div_neg_of_neg_of_pos (not_le.1 ha) hb
    rw [Real.sqrt_eq_zero'.2 (not_le.1 ha).le, Real.sqrt_eq_zero'.2 this.le, zero_mul]

end Tools

/-! ### The corollary -/

variable {d : ℕ}

lemma normGram_apply {ι : Type*} {p : ℕ} (K : Finset ι) (a : ι → Fin p → ℝ) (i j : Fin p) :
    normGram K a i j = (√(gramDiag K a i))⁻¹ * gramOn K a i j * (√(gramDiag K a j))⁻¹ := by
  simp [normGram, invSqrtD, diagonal_mul, mul_diagonal]

lemma gramOn_aE_castSucc {J : ℕ} (D : ContDesign d J) (lam : ℕ → (Fin d → ℤ) → ℝ) (N : ℕ) (i j : Fin (J + 1)) :
    gramOn (D.K N) (D.aE lam N) i.castSucc j.castSucc = gramOn (D.K N) D.a i j := by
  simp [gramOn, Matrix.sum_apply, vecMulVec_apply, ContDesign.aE]

lemma gramDiag_aE_castSucc' {J : ℕ} (D : ContDesign d J) (lam : ℕ → (Fin d → ℤ) → ℝ) (N : ℕ) (i : Fin (J + 1)) :
    gramDiag (D.K N) (D.aE lam N) i.castSucc = gramDiag (D.K N) D.a i := by
  simp [gramDiag, ContDesign.aE]

lemma normGram_aE_castSucc {J : ℕ} (D : ContDesign d J) (lam : ℕ → (Fin d → ℤ) → ℝ) (N : ℕ) (i j : Fin (J + 1)) :
    normGram (D.K N) (D.aE lam N) i.castSucc j.castSucc = normGram (D.K N) D.a i j := by
  rw [normGram_apply, normGram_apply, gramOn_aE_castSucc, gramDiag_aE_castSucc', gramDiag_aE_castSucc']

lemma gramDiag_aE_last {J : ℕ} (D : ContDesign d J) (lam : ℕ → (Fin d → ℤ) → ℝ) (N : ℕ) :
    gramDiag (D.K N) (D.aE lam N) (Fin.last _) = ∑ k ∈ D.K N, lam N k ^ 2 := by
  simp [gramDiag, ContDesign.aE]

namespace ContModelPaper

variable {D : ContDesign 4 1} {f : Freq 4 → ℝ} {μ : Fin 2 → ℝ} {e : Fin 2 → Freq 4 → ℝ}
  {β : ℝ} {γ : Fin 2 → ℝ} {γR : ℝ} (M : ContModelPaper D f μ e β γ γR)
include M

/-- **The `μ_1`-column of `G_e` is the unit vector** (`(G_e)_{01} = 0`, `(G_e)_{11} = 1` by Lemma `lem:G`;
`(G_e)_{β1} = 0` from the named `(G_e)_{1β} = 0`), hence `(G_e⁻¹)_{11} = 1`. -/
lemma Ge_inv_one (S : ContSmoothingFacts D f μ e γ γR) (hγ1 : γ 1 = 2) {lam : ℕ → (Fin 4 → ℤ) → ℝ}
    {Ge : Matrix (Fin 3) (Fin 3) ℝ} (X : ExtRegressorFacts D lam Ge) (hGe : Ge 1 2 = 0) :
    Ge⁻¹ *ᵥ Pi.single 1 1 = Pi.single 1 1 := by
  have G := M.gramSetup S
  have hG1 := M.contG_eq_one S hγ1
  have hent : ∀ i j : Fin 2, Ge i.castSucc j.castSucc = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := by
    intro i j
    have h1 : Tendsto (fun N => normGram (D.K N) (D.aE lam N) i.castSucc j.castSucc) atTop
        (𝓝 (Ge i.castSucc j.castSucc)) :=
      ((continuous_apply_apply i.castSucc j.castSucc).tendsto Ge).comp X.normGram_tendsto
    have h2 : Tendsto (fun N => normGram (D.K N) D.a i j) atTop (𝓝 ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j)) := by
      rw [← hG1]
      exact ((continuous_apply_apply i j).tendsto _).comp G.normGram_tendsto
    simp_rw [normGram_aE_castSucc] at h1
    exact tendsto_nhds_unique h1 h2
  have hsym : Ge 2 1 = Ge 1 2 := by
    have := X.posDef.isHermitian.apply 1 2
    simpa using this
  have hcol : Ge *ᵥ Pi.single 1 1 = Pi.single 1 1 := by
    ext i
    rw [mulVec_single_one, Matrix.col_apply]
    fin_cases i
    · have := hent 0 1; simpa using this
    · have := hent 1 1; simpa using this
    · rw [show ((⟨2, by norm_num⟩ : Fin 3)) = 2 from rfl, hsym, hGe]; simp
  have hU : IsUnit Ge.det := isUnit_iff_ne_zero.2 X.posDef.det_pos.ne'
  conv_lhs => rw [← hcol]
  rw [mulVec_mulVec, nonsing_inv_mul _ hU, one_mulVec]

end ContModelPaper

/-- **Corollary `cor:materbeta`** (Matérn, `d = 4`, unknown smoothness): with the log-periodogram pilot, the basis at
`β` (`D.b = bF β`), the hypotheses of Theorem `thm:unknownbeta` and `(G_e)_{1β} = 0`, the estimator
`α̂² = α_b² - μ̂_1/(β̂μ̂_0)` satisfies `√D_{N,11}(α̂² - α²) ⇒ N(0, κ_χ/β²)`: the limit of Corollary `cor:matern`. -/
theorem cor_materbeta {D : ContDesign 4 1} {f : Freq 4 → ℝ} {μ : Fin 2 → ℝ} {e : Fin 2 → Freq 4 → ℝ}
    {β : ℝ} {γ : Fin 2 → ℝ} {γR : ℝ} (M : ContModelPaper D f μ e β γ γR) (H : AssC2 D.b e β γ γR)
    (bF : ℝ → Fin 2 → Freq 4 → ℝ) (Ge : Matrix (Fin 3) (Fin 3) ℝ) (X : ExtRegressorFacts D (D.lamC bF β μ) Ge)
    (hGe : Ge 1 2 = 0)
    [IsFiniteMeasure (spectralMeasure volume f)] (Fp : PilotFacts D f β 2)
    (OS : OneStepReduction D f bF (D.pilotLP (spectralMeasure volume f)) β μ)
    (hγ1 : γ 1 = 2) {αb2 α2 : ℝ} (hμ1 : μ 1 = -μ 0 * β * (α2 - αb2))
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 (D.kappa / β ^ 2).toNNReal) P') :
    TendstoInDistribution
      (fun N ω => √(gramDiag (D.K N) D.a 1) *
        (αb2 - D.muHat bF (spectralMeasure volume f) (D.pilotLP (spectralMeasure volume f)) N ω 1 /
          (D.betaHat bF (spectralMeasure volume f) (D.pilotLP (spectralMeasure volume f)) N ω *
            D.muHat bF (spectralMeasure volume f) (D.pilotLP (spectralMeasure volume f)) N ω 0) - α2))
      atTop Z (fun _ => gaussianField (spectralMeasure volume f)) P' := by
  have S := M.smoothingFacts (M.gradFact (M.basisRegular H))
  have G := M.gramSetup S
  have hβ : β ≠ 0 := by have := M.two_beta; intro h; rw [h] at this; norm_num at this
  have hμ0 := M.density.mu0_pos
  have hκ : 0 ≤ D.kappa := tsum_nonneg fun m => ContModelPaper.rhoL_nonneg m
  set P := gaussianField (spectralMeasure volume f)
  set βt := D.pilotLP (spectralMeasure volume f)
  -- the Gaussian limit of Theorem `thm:unknownbeta`
  set Smat : Matrix (Fin 3) (Fin 3) ℝ := (μ 0 ^ 2 * D.kappa) • Ge⁻¹
  have hSpsd : Smat.PosSemidef := X.posDef.inv.posSemidef.smul (by positivity)
  set W := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 3)) Smat
  have hW : HasLaw (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) W W := HasLaw.id
  obtain ⟨-, hclt⟩ := thm_unknownbeta_logPgram D f μ e β γ γR M H bF Ge X (m := 2) (by norm_num)
    (by norm_num) Fp OS hW
  set V : ℕ → (Freq 4 → ℝ) → EuclideanSpace ℝ (Fin 3) := fun N ω =>
    Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.aE (D.lamC bF β μ) N))
      (WithLp.toLp 2 (D.errE bF (spectralMeasure volume f) βt β μ N ω))
  have hVO : IsBigOP (fun _ => P) atTop V 1 := GaussianLean.TendstoInDistribution.isBigOP_one hclt
  have hcoord : ∀ j : Fin 3, IsBigOP (fun _ => P) atTop (fun N ω => V N ω j) 1 := fun j =>
    hVO.of_norm_le 1 (Eventually.of_forall fun N ω => by rw [one_mul]; exact PiLp.norm_apply_le _ j)
  -- notation
  set m0 : ℕ → (Freq 4 → ℝ) → ℝ := fun N ω => D.muHat bF (spectralMeasure volume f) βt N ω 0
  set m1 : ℕ → (Freq 4 → ℝ) → ℝ := fun N ω => D.muHat bF (spectralMeasure volume f) βt N ω 1
  set bh : ℕ → (Freq 4 → ℝ) → ℝ := fun N ω => D.betaHat bF (spectralMeasure volume f) βt N ω
  set D0 : ℕ → ℝ := fun N => gramDiag (D.K N) D.a 0
  set D1 : ℕ → ℝ := fun N => gramDiag (D.K N) D.a 1
  set Db : ℕ → ℝ := fun N => ∑ k ∈ D.K N, D.lamC bF β μ N k ^ 2
  set lR : ℕ → ℝ := fun N => Real.log (D.R N)
  have hV0 : ∀ N ω, V N ω 0 = √(D0 N) * (m0 N ω - 2 * m0 N ω * (bh N ω - β) * lR N - μ 0) := by
    intro N ω
    simp only [V, Matrix.toEuclideanCLM_toLp, sqrtD, mulVec_diagonal]
    rw [show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl, gramDiag_aE_castSucc']
    simp only [ContDesign.errE, Fin.snoc_castSucc, ContDesign.muHatC]
    simp only [ite_true]
    rfl
  have hV1 : ∀ N ω, V N ω 1 = √(D1 N) * (m1 N ω - μ 1) := by
    intro N ω
    simp only [V, Matrix.toEuclideanCLM_toLp, sqrtD, mulVec_diagonal]
    rw [show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl, gramDiag_aE_castSucc']
    simp only [ContDesign.errE, Fin.snoc_castSucc]
    rw [ite_eq_right_of_eq_false _ _ (show ((1 : Fin 2) = 0) = False by decide)]
  have hV2 : ∀ N ω, V N ω 2 = √(Db N) * (bh N ω - β) := by
    intro N ω
    simp only [V, Matrix.toEuclideanCLM_toLp, sqrtD, mulVec_diagonal]
    rw [show (2 : Fin 3) = Fin.last 2 from rfl, gramDiag_aE_last]
    simp only [ContDesign.errE, Fin.snoc_last]
    rfl
  -- deterministic rates
  obtain ⟨cb, hcb, hDb⟩ := X.diag_lower
  obtain ⟨c0, hc0, hD0'⟩ := G.diag_interior (j := 0) (by rw [M.gamma_zero]; norm_num)
  have hD0 : ∀ᶠ N in atTop, c0 * D.R N ^ 4 ≤ D0 N := by
    filter_upwards [hD0'] with N hN
    have e : ((4 : ℕ) : ℝ) - 2 * γ 0 = ((4 : ℕ) : ℝ) := by rw [M.gamma_zero]; ring
    rw [e, Real.rpow_natCast] at hN
    exact hN
  obtain ⟨C1, hC1⟩ := M.diag_one_upper S hγ1
  have hR := M.R_tendsto
  have hDbpos : ∀ᶠ N in atTop, 0 < Db N := by
    filter_upwards [hDb, hR.eventually_gt_atTop 0] with N h1 h2; exact lt_of_lt_of_le (by positivity) h1
  have hD0pos : ∀ᶠ N in atTop, 0 < D0 N := by
    filter_upwards [hD0, hR.eventually_gt_atTop 0] with N h1 h2; exact lt_of_lt_of_le (by positivity) h1
  have hD1pos : ∀ᶠ N in atTop, 0 < D1 N := (G.diag_tendsto 1).eventually_gt_atTop 0
  have hlog0 : ∀ᶠ N in atTop, 0 ≤ lR N := by
    filter_upwards [hR.eventually_ge_atTop 1] with N h; exact Real.log_nonneg h
  -- `x/Dβ → 0` for `0 ≤ x ≤ C log^n`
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
    (Real.tendsto_sqrt_atTop.comp (G.diag_tendsto 1)).inv_tendsto_atTop
  -- the pieces
  have hb : TendstoInProb (fun _ => P) atTop (fun N ω => bh N ω - β) 0 := by
    refine TendstoInProb.congr_ev (tendstoInProb_det_mul hu6 (hcoord 2)) ?_
    filter_upwards [hDbpos] with N hN ω
    rw [hV2, ← mul_assoc, ← sqrt_eq_sqrt_div_mul hN, Real.sqrt_one, one_mul]
  have hx : TendstoInProb (fun _ => P) atTop (fun N ω => (bh N ω - β) * lR N) 0 := by
    refine TendstoInProb.congr_ev (tendstoInProb_det_mul hu4 (hcoord 2)) ?_
    filter_upwards [hDbpos, hlog0] with N hN hl ω
    rw [hV2, ← mul_assoc, ← sqrt_eq_sqrt_div_mul hN, Real.sqrt_sq hl]; ring
  have hy : TendstoInProb (fun _ => P) atTop
      (fun N ω => m0 N ω - 2 * m0 N ω * (bh N ω - β) * lR N) (μ 0) := by
    have := (tendstoInProb_det_mul hu5 (hcoord 0)).add (tendstoInProb_const (P := fun (_ : ℕ) => P) (l := atTop) (μ 0))
    rw [zero_add] at this
    refine TendstoInProb.congr_ev this ?_
    filter_upwards [hD0pos] with N hN ω
    rw [hV0, ← mul_assoc, ← sqrt_eq_sqrt_div_mul hN, Real.sqrt_one, one_mul]; ring
  -- `μ̂_0 → μ_0`
  have hm0 : TendstoInProb (fun _ => P) atTop m0 (μ 0) := by
    have hg := (hy.prodMk hx).continuousAt_comp (g := fun p : ℝ × ℝ => p.1 / (1 - 2 * p.2))
      (by fun_prop (disch := norm_num))
    simp only [mul_zero, sub_zero, div_one] at hg
    refine TendstoInProb.congr_near (δ := 1 / 4) (by norm_num) hg hx fun N ω h => ?_
    rw [sub_zero] at h
    have hne : 1 - 2 * ((bh N ω - β) * lR N) ≠ 0 := by
      intro h0; have := abs_lt.1 h; linarith
    rw [eq_div_iff hne]; ring
  -- `√D_{11}(β̂μ̂_0 - βμ_0) → 0`
  have hq1 : TendstoInProb (fun _ => P) atTop (fun N ω => √(D1 N) * (bh N ω - β)) 0 := by
    refine TendstoInProb.congr_ev (tendstoInProb_det_mul hu1 (hcoord 2)) ?_
    filter_upwards [hDbpos] with N hN ω
    rw [hV2, ← mul_assoc, ← sqrt_eq_sqrt_div_mul hN]
  have hq2 : TendstoInProb (fun _ => P) atTop
      (fun N ω => √(D1 N) * (m0 N ω - 2 * m0 N ω * (bh N ω - β) * lR N - μ 0)) 0 := by
    refine TendstoInProb.congr_ev (tendstoInProb_det_mul hu3 (hcoord 0)) ?_
    filter_upwards [hD0pos] with N hN ω
    rw [hV0, ← mul_assoc, ← sqrt_eq_sqrt_div_mul hN]
  have hq3 : TendstoInProb (fun _ => P) atTop (fun N ω => √(D1 N) * (bh N ω - β) * lR N) 0 := by
    refine TendstoInProb.congr_ev (tendstoInProb_det_mul hu2 (hcoord 2)) ?_
    filter_upwards [hDbpos, hlog0, hD1pos] with N hN hl h1 ω
    rw [hV2, ← mul_assoc, ← sqrt_eq_sqrt_div_mul hN, Real.sqrt_mul h1.le, Real.sqrt_sq hl]; ring
  have hq : TendstoInProb (fun _ => P) atTop (fun N ω => √(D1 N) * (bh N ω * m0 N ω - β * μ 0)) 0 := by
    have h := (tendstoInProb_mul hm0 hq1).add (tendstoInProb_mul (tendstoInProb_const (P := fun (_ : ℕ) => P)
      (l := atTop) β) (hq2.add (tendstoInProb_mul (tendstoInProb_const (P := fun (_ : ℕ) => P) (l := atTop) 2)
        (tendstoInProb_mul hm0 hq3))))
    simp only [mul_zero, add_zero] at h
    refine TendstoInProb.congr_ev h (Eventually.of_forall fun N ω => ?_)
    ring
  have hbm : TendstoInProb (fun _ => P) atTop (fun N ω => bh N ω * m0 N ω) (β * μ 0) := by
    exact tendstoInProb_mul (tendstoInProb_of_sub hb) hm0
  have hβμ : β * μ 0 ≠ 0 := mul_ne_zero hβ hμ0.ne'
  -- `√D_{11}Δ → 0` and `Δ → 0`, `Δ = 1/(βμ_0) - 1/(β̂μ̂_0)`
  have hsΔ : TendstoInProb (fun _ => P) atTop
      (fun N ω => √(D1 N) * (1 / (β * μ 0) - 1 / (bh N ω * m0 N ω))) 0 := by
    have hh := hbm.continuousAt_comp (g := fun x : ℝ => 1 / (β * μ 0 * x))
      (by fun_prop (disch := exact mul_ne_zero hβμ hβμ))
    have h := tendstoInProb_mul hq hh
    rw [zero_mul] at h
    refine TendstoInProb.congr_near (δ := |β * μ 0| / 2) (by positivity) h hbm fun N ω hN => ?_
    have hne : bh N ω * m0 N ω ≠ 0 := by
      intro h0; rw [h0, zero_sub, abs_neg] at hN; linarith [abs_pos.2 hβμ]
    have hb0 : bh N ω ≠ 0 := left_ne_zero_of_mul hne
    have hm0' : m0 N ω ≠ 0 := right_ne_zero_of_mul hne
    field_simp
  have hΔ : TendstoInProb (fun _ => P) atTop (fun N ω => 1 / (β * μ 0) - 1 / (bh N ω * m0 N ω)) 0 := by
    have h := tendstoInProb_mul (tendstoInProb_of_tendsto (P := fun _ => P) hs1inv) hsΔ
    rw [zero_mul] at h
    refine TendstoInProb.congr_ev h ?_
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
  have hrem : IsLittleOP (fun _ => P) atTop (fun N ω => √(D1 N) * (αb2 - m1 N ω / (bh N ω * m0 N ω) - α2) -
      ⟪v, V N ω⟫) 1 := by
    rw [← tendstoInProb_zero_iff]
    have h := ((hcoord 1).of_norm_le_mul_isLittleOP (tendstoInProb_zero_iff.1 hΔ) 1
      (W := fun N ω => V N ω 1 * (1 / (β * μ 0) - 1 / (bh N ω * m0 N ω)))
      (Eventually.of_forall fun N ω => by rw [norm_mul, one_mul]))
    have h' := (tendstoInProb_zero_iff.2 (by simpa using h)).add
      (tendstoInProb_mul (tendstoInProb_const (P := fun (_ : ℕ) => P) (l := atTop) (μ 1)) hsΔ)
    simp only [mul_zero, add_zero] at h'
    refine TendstoInProb.congr_ev h' (Eventually.of_forall fun N ω => ?_)
    have hα : α2 = αb2 - μ 1 / (β * μ 0) := by rw [hμ1]; field_simp; ring
    rw [hinner, hV1, hα]
    ring
  have hconv := tendstoInDistribution_of_isLittleOP_sub hlin hrem ?_
  · -- identify the limit law
    have hlaw := hW.inner_multivariateGaussian hSpsd v
    have hinv := M.Ge_inv_one S hγ1 X hGe
    have hvar : v ⬝ᵥ Smat *ᵥ v = D.kappa / β ^ 2 := by
      have e1 : (WithLp.ofLp v : Fin 3 → ℝ) = (-1 / (β * μ 0)) • Pi.single 1 1 := by
        ext i; simp [v, Pi.single_apply]
      simp only [Smat]
      rw [show (v ⬝ᵥ ((μ 0 ^ 2 * D.kappa) • Ge⁻¹) *ᵥ v) =
        (WithLp.ofLp v) ⬝ᵥ ((μ 0 ^ 2 * D.kappa) • Ge⁻¹) *ᵥ (WithLp.ofLp v) from rfl, e1, smul_mulVec,
        mulVec_smul, hinv]
      simp [dotProduct, Pi.single_apply]
      field_simp
    rw [hvar] at hlaw
    refine TendstoInDistribution.congr_law hconv hZ.aemeasurable ?_
    rw [hZ.map_eq, hlaw.map_eq, inner_zero_right]
  · intro N
    have hm := (OS (by
      obtain ⟨U, V', hEUV, hU, hV'⟩ := M.lem_pilot H (by norm_num : (0 : ℝ) ≤ 2) Fp
      exact pilot_condition_of_bound M.R_tendsto (by norm_num) (by norm_num) hEUV hU hV')).measurable N
    have p0 : Measurable fun x : EuclideanSpace ℝ (Fin 3) => x 0 :=
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.measurable
    have p1 : Measurable fun x : EuclideanSpace ℝ (Fin 3) => x 1 :=
      (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.measurable
    have p2 : Measurable fun x : EuclideanSpace ℝ (Fin 3) => x 2 :=
      (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.measurable
    have hc : Measurable fun x : EuclideanSpace ℝ (Fin 3) => √(D1 N) * (αb2 - x 1 / (x 2 * x 0) - α2) :=
      measurable_const.mul ((measurable_const.sub (p1.div (p2.mul p0))).sub measurable_const)
    refine (hc.comp_aemeasurable hm).congr (Eventually.of_forall fun ω => ?_)
    rfl

end Microergodic
