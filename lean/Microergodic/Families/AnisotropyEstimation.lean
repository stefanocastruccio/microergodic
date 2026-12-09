import Mathlib
import Microergodic.Families.AnisotropyAB
import Microergodic.Families.BracketBasis
import Microergodic.Families.MaternRangeHighDim
import GaussianLean.Fourier.SymbolLinearChange

/-!
# Corollary `cor:familiesfull` (3), estimation with known shape `Ω`
(paper: appendix, `cor:familiesfull` item 3, "Known shape": with `Ω = AᵀA/s` known, `f(ω) = C_νφs^{-β}(α²/s + ωᵀΩω)^{-β}`,
the basis `b_j = (α_b² + ωᵀΩω)^{-β-j}` satisfies `ass:C` with `e_i(y) = (yᵀΩy)^{-β-i}` and the Matérn `T`; Theorem
`thm:clt` applies with `μ_0 = C_νφs^{-β}`, `μ_1 = -μ_0β(α²/s - α_b²)`.)

We write `Ω = BᵀB` (`B` invertible, known), so `ωᵀΩω = |Bω|²`, and work with any continuous linear equivalence `L`
(here `L = B`) by a **linear change of variables** from the isotropic Matérn instance:

* `assAB_comp_equiv`: Assumptions `ass:A`–`ass:B` are preserved by `f ↦ f∘L`, `b_j ↦ b_j∘L`;
* `aBasis L A J β j = mBasis A J β j ∘ L`, `aDir L J β j y = |Ly|^{-2β-2j}`, `aBasis_assC2`: `ass:C` (`C²` form), same `T`;
* `aniso_f_eq`: under `AᵀA = s·BᵀB`, `f_θ = mDensity(C_νφs^{-β}, α²/s, β) ∘ B`;
* `aniso_contModelPaper`: **`ContModelPaper`** for the anisotropic Matérn field with known shape, and
  `cor_families_aniso_clt` (Theorem `thm:clt`), `cor_families_aniso_range` (`α̂_Ω² → α²/s` at rate `N^{-(d/2-2)}`,
  `d > 4`).
-/

open MeasureTheory GaussianLean Metric Finset Real Filter ProbabilityTheory Matrix
open scoped Topology

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d : ℕ}

lemma equiv_bounds (L : Freq d ≃L[ℝ] Freq d) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ ω, m * ‖ω‖ ≤ ‖L ω‖ ∧ ‖L ω‖ ≤ M * ‖ω‖ := by
  refine ⟨(‖(L.symm : Freq d →L[ℝ] Freq d)‖ + 1)⁻¹, ‖(L : Freq d →L[ℝ] Freq d)‖ + 1, by positivity, by positivity,
    fun ω => ⟨?_, ?_⟩⟩
  · have h1 : ‖ω‖ ≤ ‖(L.symm : Freq d →L[ℝ] Freq d)‖ * ‖L ω‖ := by
      conv_lhs => rw [← L.symm_apply_apply ω]
      exact (L.symm : Freq d →L[ℝ] Freq d).le_opNorm _
    rw [inv_mul_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg (L ω)]
  · have := (L : Freq d →L[ℝ] Freq d).le_opNorm ω
    simp only [ContinuousLinearEquiv.coe_coe] at this
    nlinarith [norm_nonneg ω]

lemma bracket_comp_equiv (L : Freq d ≃L[ℝ] Freq d) {β : ℝ} (hβ : 0 ≤ β) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ ω, a * (1 + ‖ω‖) ^ (-(2 * β)) ≤ (1 + ‖L ω‖) ^ (-(2 * β)) ∧
      (1 + ‖L ω‖) ^ (-(2 * β)) ≤ b * (1 + ‖ω‖) ^ (-(2 * β)) := by
  obtain ⟨m, M, hm, hM, hb⟩ := equiv_bounds L
  refine ⟨(max M 1) ^ (-(2 * β)), (min m 1) ^ (-(2 * β)), by positivity,
    by have := lt_min hm one_pos; positivity, fun ω => ?_⟩
  exact one_add_rpow_cmp hm hM (norm_nonneg ω) hβ (hb ω).1 (hb ω).2

/-- **Assumptions `ass:A`–`ass:B` under a linear change of variables.** -/
theorem assAB_comp_equiv {J : ℕ} {f : Freq d → ℝ} {b : Fin (J + 1) → Freq d → ℝ} {μ : Fin (J + 1) → ℝ}
    {β γR : ℝ} (hAB : AssAB f b μ β γR) (hβ : 0 ≤ β) (hγR : 0 ≤ γR)
    (hG : ContDiffOn ℝ 2 (fun x => f x - ∑ j, μ j * b j x) {x | x ≠ 0}) (L : Freq d ≃L[ℝ] Freq d) :
    AssAB (f ∘ L) (fun j => b j ∘ L) μ β γR where
  meas := hAB.meas.comp L.continuous.measurable
  asymp := by
    obtain ⟨c₁, c₂, hc₁, h⟩ := hAB.asymp
    obtain ⟨a, b', ha, hb', hab⟩ := bracket_comp_equiv L hβ
    refine ⟨c₁ * a, |c₂| * b', by positivity, fun ω => ⟨?_, ?_⟩⟩
    · have := (h (L ω)).1; have := (hab ω).1
      simp only [Function.comp_apply]; nlinarith
    · have h2 := (h (L ω)).2; have := (hab ω).2
      have h0 : 0 ≤ (1 + ‖L ω‖) ^ (-(2 * β)) := by positivity
      have h3 : c₂ * (1 + ‖L ω‖) ^ (-(2 * β)) ≤ |c₂| * (1 + ‖L ω‖) ^ (-(2 * β)) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) h0
      simp only [Function.comp_apply]
      nlinarith [abs_nonneg c₂]
  rem_bdd := by
    obtain ⟨M, hM⟩ := hAB.rem_bdd
    exact ⟨M, fun ω => hM (L ω)⟩
  rem_symbol := by
    obtain ⟨C, hC⟩ := hAB.rem_symbol
    have hC' : ∀ k ≤ 2, ∀ x : Freq d, 1 ≤ ‖x‖ →
        ‖iteratedFDeriv ℝ k (fun x => f x - ∑ j, μ j * b j x) x‖ ≤ C * ‖x‖ ^ (-(2 * β + γR) - k) := hC
    obtain ⟨C', h⟩ := symbol_comp_equiv hG (by linarith) hC' L
    exact ⟨C', h⟩
  mu0_pos := hAB.mu0_pos

/-! ### The anisotropic basis -/

/-- `b_j = (A + |Lω|²)^{-β-j}`. -/
noncomputable def aBasis (L : Freq d ≃L[ℝ] Freq d) (A : ℝ) (J : ℕ) (β : ℝ) : Fin (J + 1) → Freq d → ℝ :=
  fun j => mBasis A J β j ∘ L

/-- `e_j(y) = |Ly|^{-2β-2j}` (`= (yᵀΩy)^{-β-j}` for `Ω = LᵀL`). -/
noncomputable def aDir (L : Freq d ≃L[ℝ] Freq d) (J : ℕ) (β : ℝ) : Fin (J + 1) → Freq d → ℝ :=
  fun j y => ‖L y‖ ^ (-(2 * β + mGamma J j))

lemma equiv_dir_rpow (L : Freq d ≃L[ℝ] Freq d) {ω : Freq d} (hω : ω ≠ 0) (x : ℝ) :
    ‖L (‖ω‖⁻¹ • ω)‖ ^ x * ‖ω‖ ^ x = ‖L ω‖ ^ x := by
  have hr : 0 < ‖ω‖ := norm_pos_iff.2 hω
  rw [map_smul, norm_smul, norm_inv, norm_norm, ← mul_rpow (by positivity) hr.le,
    mul_comm, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]

lemma mJet_contDiffOn {J : ℕ} {A : ℝ} (hA : 0 < A) (β : ℝ) (j : Fin (J + 1)) :
    ContDiffOn ℝ 2 (fun x : Freq d => mBasis A J β j x -
      ∑ i, mT A J β j i * jetTerm (mDir J i) (2 * β + mGamma J i) x) {x | x ≠ 0} := by
  intro x hx
  have hx' : x ≠ 0 := hx
  refine ContDiffAt.contDiffWithinAt ?_
  refine (mBasis_contDiff hA J β j).contDiffAt.sub (ContDiffAt.sum fun i _ => contDiffAt_const.mul ?_)
  change ContDiffAt ℝ 2 (fun x : Freq d => (1 : ℝ) * ‖x‖ ^ (-(2 * β + mGamma J i))) x
  exact contDiffAt_const.mul ((contDiffAt_norm ℝ hx').rpow_const_of_ne (norm_ne_zero_iff.2 hx'))

/-- **Assumption `ass:C` (`C²` form) for the anisotropic basis** `b_j = (A + |Lω|²)^{-β-j}` with
`e_j(y) = |Ly|^{-2β-2j}` and the Matérn matrix `T`. -/
theorem aBasis_assC2 (hd : 0 < d) (L : Freq d ≃L[ℝ] Freq d) {A : ℝ} (hA : 0 < A) (J : ℕ) {β : ℝ} (hβ : 0 < β) :
    AssC2 (aBasis L A J β) (aDir L J β) β (mGamma J) (mGammaR J) where
  meas j := ((mBasis_contDiff hA J β j (n := 0)).continuous.comp L.continuous).measurable
  bdd := ⟨_, fun j ω => mBasis_abs_le hA J hβ.le le_rfl j (L ω)⟩
  even j ω := by simp [aBasis, mBasis]
  b0_asymp := by
    obtain ⟨a, b, ha, hb, hab⟩ := bracket_comp_equiv L hβ.le
    refine ⟨(A + 1) ^ (-β) * a, (min A 1 / 2) ^ (-β) * b, by positivity, fun ω => ?_⟩
    obtain ⟨h1, h2⟩ := mBasis0_bracket hA J hβ.le le_rfl (L ω)
    obtain ⟨h3, h4⟩ := hab ω
    have hk1 : 0 ≤ (A + 1) ^ (-β) := by positivity
    have hk2 : 0 ≤ (min A 1 / 2) ^ (-β) := by have := lt_min hA one_pos; positivity
    simp only [aBasis, Function.comp_apply]
    constructor
    · rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left h3 hk1).trans h1
    · rw [mul_assoc]; exact h2.trans (mul_le_mul_of_nonneg_left h4 hk2)
  e_cont j := fun y hy => by
    have hy0 : y ≠ 0 := by intro h; rw [h] at hy; simp at hy
    have hL : L y ≠ 0 := (L.map_ne_zero_iff).2 hy0
    exact (L.continuous.norm.continuousAt.rpow_const (Or.inl (norm_ne_zero_iff.2 hL))).continuousWithinAt
  e_even j y := by simp [aDir]
  e_ne j := by
    obtain ⟨y, hy, -⟩ := exists_unit hd
    have hy0 : y ≠ 0 := by intro h; rw [h] at hy; simp at hy
    exact ⟨y, hy, (rpow_pos_of_pos (norm_pos_iff.2 ((L.map_ne_zero_iff).2 hy0)) _).ne'⟩
  e0_pos y hy := by
    have hy0 : y ≠ 0 := by intro h; rw [h] at hy; simp at hy
    exact rpow_pos_of_pos (norm_pos_iff.2 ((L.map_ne_zero_iff).2 hy0)) _
  expansion := by
    have hM : 0 ≤ 2 * β + mGammaR J := by simp only [mGammaR]; positivity
    have hj : ∀ j : Fin (J + 1), ∃ C, ∀ k ≤ 2, ∀ ω : Freq d, 1 ≤ ‖ω‖ →
        ‖iteratedFDeriv ℝ k ((fun x => mBasis A J β j x -
          ∑ i, mT A J β j i * jetTerm (mDir J i) (2 * β + mGamma J i) x) ∘ L) ω‖ ≤
          C * ‖ω‖ ^ (-(2 * β + mGammaR J) - k) := fun j =>
      symbol_comp_equiv (mJet_contDiffOn hA β j) hM (mBasis_expansion hA J hβ.le le_rfl j) L
    choose C hC using hj
    refine ⟨mT A J β, ∑ j, |C j|, mT_diag A J β, fun i j h => mT_lower A J β i j h, fun j k hk ω hω => ?_⟩
    have hω0 : ω ≠ 0 := by intro h; rw [h, norm_zero] at hω; linarith
    have hev : (fun ω => aBasis L A J β j ω -
        ∑ i, mT A J β j i * jetTerm (aDir L J β i) (2 * β + mGamma J i) ω) =ᶠ[𝓝 ω]
        ((fun x => mBasis A J β j x - ∑ i, mT A J β j i * jetTerm (mDir J i) (2 * β + mGamma J i) x) ∘ L) := by
      filter_upwards [isOpen_ne.mem_nhds hω0] with ω' h'
      simp only [aBasis, Function.comp_apply]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      simp only [jetTerm, aDir, mDir, one_mul]
      rw [equiv_dir_rpow L h']
    rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds]
    refine (hC j k hk ω hω).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (single_le_sum (f := fun j => |C j|) (fun _ _ => abs_nonneg _) (mem_univ j))) (rpow_nonneg (norm_nonneg _) _))
  e_C2 j := by
    intro x hx
    have hx' : x ≠ 0 := hx
    have hL : L (dir x) ≠ 0 := (L.map_ne_zero_iff).2 (by
      intro h; have := norm_dir hx'; rw [h, norm_zero] at this; exact zero_ne_one this)
    have h1 : ContDiffWithinAt ℝ 2 (fun ω => L (dir ω)) (puncture (Freq d)) x :=
      L.contDiff.contDiffAt.comp_contDiffWithinAt x (contDiffOn_dir x hx)
    have h2 : ContDiffWithinAt ℝ 2 (fun ω => ‖L (dir ω)‖) (puncture (Freq d)) x :=
      (contDiffAt_norm ℝ hL).comp_contDiffWithinAt x h1
    exact h2.rpow_const_of_ne (norm_ne_zero_iff.2 hL)
  b_C2 j := ((mBasis_contDiff hA J β j).comp L.contDiff).contDiffOn

/-! ### The anisotropic Matérn field with known shape -/

set_option linter.deprecated false in
/-- The equivalence `ω ↦ Bω`, `det B ≠ 0`. -/
noncomputable def bEquiv (B : Matrix (Fin d) (Fin d) ℝ) (hB : B.det ≠ 0) : Freq d ≃L[ℝ] Freq d :=
  ContinuousLinearEquiv.equivOfInverse (aL B) (aL B⁻¹) (fun ω => aL_inv_cancel hB ω) (fun ω => by
    have h : (aL B (aL B⁻¹ ω)).ofLp = ω.ofLp := by
      rw [aL_apply, aL_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (Ne.isUnit hB), Matrix.one_mulVec]
    ext i; exact congrFun h i)

lemma bEquiv_apply {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) (ω : Freq d) : bEquiv B hB ω = aL B ω := rfl

variable {ν : ℝ}

/-- **Known shape**: if `AᵀA = s·BᵀB` (`Ω = BᵀB`), then `f_θ(ω) = C_νφs^{-β}(α²/s + |Bω|²)^{-β}`. -/
lemma aniso_f_eq (θ : AnisoParam d) {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) {s : ℝ} (hs : 0 < s)
    (hshape : θ.Aᵀ * θ.A = s • (Bᵀ * B)) :
    (anisoFam d ν).f θ =
      mDensity (maternCnu d ν * θ.φ * s ^ (-(ν + d / 2))) (θ.α ^ 2 / s) (ν + d / 2) ∘ bEquiv B hB := by
  funext ω
  rw [anisoFam_f]
  simp only [mDensity, Function.comp_apply, bEquiv_apply]
  have hn : ‖aL θ.A ω‖ ^ 2 = s * ‖aL B ω‖ ^ 2 := by rw [aL_norm_sq, aL_norm_sq, hshape, qf_smul_left]
  rw [hn, show θ.α ^ 2 + s * ‖aL B ω‖ ^ 2 = s * (θ.α ^ 2 / s + ‖aL B ω‖ ^ 2) by field_simp,
    mul_rpow hs.le (by have := θ.α_pos; positivity)]
  ring

/-- **The anisotropic Matérn field with known shape satisfies `ContModelPaper`**: basis
`b_j = (α_b² + |Bω|²)^{-β-j}`, directions `e_j(y) = |By|^{-2β-2j}`, `μ = mMu(C_νφs^{-β}, α²/s, α_b², β)` (so
`μ_0 = C_νφs^{-β}`, `μ_1 = -μ_0β(α²/s - α_b²)`), `4J ≤ d < 4(J+1)`. -/
theorem aniso_contModelPaper {J : ℕ} (hd : 0 < d) (hJ : 4 * J ≤ d) (hJ' : d < 4 * (J + 1)) (hν : 0 < ν)
    (θ : AnisoParam d) {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) {s : ℝ} (hs : 0 < s)
    (hshape : θ.Aᵀ * θ.A = s • (Bᵀ * B)) {αb2 : ℝ} (hA : 0 < αb2) :
    ContModelPaper (bDesign d J (aBasis (bEquiv B hB) αb2 J (ν + d / 2))) ((anisoFam d ν).f θ)
      (mMu (maternCnu d ν * θ.φ * s ^ (-(ν + d / 2))) (θ.α ^ 2 / s) αb2 (ν + d / 2) J)
      (aDir (bEquiv B hB) J (ν + d / 2)) (ν + d / 2) (mGamma J) (mGammaR J) := by
  set L := bEquiv B hB
  have hβ : 0 < ν + (d : ℝ) / 2 := by positivity
  have hβd : (d : ℝ) < 2 * (ν + d / 2) := by linarith
  have hC : 0 < maternCnu d ν * θ.φ * s ^ (-(ν + d / 2)) := by
    have := maternCnu_pos d hν; have := θ.φ_pos; positivity
  have hα : 0 < θ.α ^ 2 / s := by have := θ.α_pos; positivity
  have M0 := matern_contModelPaper hd hJ hJ' hA hC hα hβd
  have hAB0 := mDensity_assAB (d := d) hC hα hA hβ J
  have hG : ContDiffOn ℝ 2 (fun x => mDensity (maternCnu d ν * θ.φ * s ^ (-(ν + d / 2))) (θ.α ^ 2 / s)
      (ν + d / 2) x - ∑ j, mMu (maternCnu d ν * θ.φ * s ^ (-(ν + d / 2))) (θ.α ^ 2 / s) αb2 (ν + d / 2) J j *
        mBasis αb2 J (ν + d / 2) j x) {x | x ≠ 0} :=
    ((mDensity_contDiff (d := d) hα _ _).sub (ContDiff.sum fun j _ => contDiff_const.mul
      (mBasis_contDiff (d := d) hA J _ j))).contDiffOn
  have hAB := assAB_comp_equiv hAB0 hβ.le (by simp only [mGammaR]; positivity) hG L
  rw [aniso_f_eq θ hB hs hshape]
  exact bDesign_contModelPaper hd (aBasis_assC2 hd L hA J hβ) hAB (fun ω => by simp [mDensity])
    (ContDiffOn.differentiableOn (n := 2)
      ((mDensity_contDiff hα _ _).comp L.contDiff).contDiffOn (by norm_num)) hβd M0.gamma_zero M0.gamma_mono
    M0.gamma_le M0.gammaR

/-- **Corollary `cor:familiesfull` (3), known shape: Theorem `thm:clt`** for the anisotropic Matérn field. -/
theorem cor_families_aniso_clt {J : ℕ} (hd : 0 < d) (hJ : 4 * J ≤ d) (hJ' : d < 4 * (J + 1)) (hν : 0 < ν)
    (θ : AnisoParam d) {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) {s : ℝ} (hs : 0 < s)
    (hshape : θ.Aᵀ * θ.A = s • (Bᵀ * B)) {αb2 : ℝ} (hA : 0 < αb2)
    [IsFiniteMeasure (spectralMeasure volume ((anisoFam d ν).f θ))]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 1))}
    (hY : HasLaw Y (multivariateGaussian 0
      ((mMu (maternCnu d ν * θ.φ * s ^ (-(ν + d / 2))) (θ.α ^ 2 / s) αb2 (ν + d / 2) J 0 ^ 2 *
        (bDesign d J (aBasis (bEquiv B hB) αb2 J (ν + d / 2))).kappa) •
        (contG (aDir (bEquiv B hB) J (ν + d / 2)) (mGamma J))⁻¹)) P') :
    (contG (aDir (bEquiv B hB) J (ν + d / 2)) (mGamma J)).PosDef ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ)
        (sqrtD ((bDesign d J (aBasis (bEquiv B hB) αb2 J (ν + d / 2))).K N)
          (bDesign d J (aBasis (bEquiv B hB) αb2 J (ν + d / 2))).a)
        (WithLp.toLp 2 ((bDesign d J (aBasis (bEquiv B hB) αb2 J (ν + d / 2))).est
            (spectralMeasure volume ((anisoFam d ν).f θ)) N ω) -
          WithLp.toLp 2 (mMu (maternCnu d ν * θ.φ * s ^ (-(ν + d / 2))) (θ.α ^ 2 / s) αb2 (ν + d / 2) J)))
      atTop Y (fun _ => gaussianField (spectralMeasure volume ((anisoFam d ν).f θ))) P' :=
  thm_clt_full2 _ _ _ _ _ _ _ (aniso_contModelPaper hd hJ hJ' hν θ hB hs hshape hA) hY

/-- **Known shape, `d > 4`: the range estimator** `α̂_Ω² = α_b² - μ̂_1/(βμ̂_0)` of `α²/s` satisfies
`√D_{N,11}(α̂_Ω² - α²/s) ⇒ N(0, κ_χ[G^{-1}]_{11}/β²)`, `D_{N,11} ∼ cR_N^{d-4}`, `c > 0`. -/
theorem cor_families_aniso_range {J : ℕ} (hJ : 4 * (J + 1) ≤ d) (hJ' : d < 4 * (J + 2)) (hd4 : 4 < d)
    (hν : 0 < ν) (θ : AnisoParam d) {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) {s : ℝ} (hs : 0 < s)
    (hshape : θ.Aᵀ * θ.A = s • (Bᵀ * B)) {αb2 : ℝ} (hA : 0 < αb2)
    [IsFiniteMeasure (spectralMeasure volume ((anisoFam d ν).f θ))]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 ((bDesign d (J + 1) (aBasis (bEquiv B hB) αb2 (J + 1) (ν + d / 2))).kappa *
      (contG (aDir (bEquiv B hB) (J + 1) (ν + d / 2)) (mGamma (J + 1)))⁻¹ 1 1 / (ν + d / 2) ^ 2).toNNReal) P') :
    TendstoInDistribution
      (fun N ω => √(gramDiag ((bDesign d (J + 1) (aBasis (bEquiv B hB) αb2 (J + 1) (ν + d / 2))).K N)
          (bDesign d (J + 1) (aBasis (bEquiv B hB) αb2 (J + 1) (ν + d / 2))).a 1) *
        (αb2 - (bDesign d (J + 1) (aBasis (bEquiv B hB) αb2 (J + 1) (ν + d / 2))).est
            (spectralMeasure volume ((anisoFam d ν).f θ)) N ω 1 /
          ((ν + d / 2) * (bDesign d (J + 1) (aBasis (bEquiv B hB) αb2 (J + 1) (ν + d / 2))).est
            (spectralMeasure volume ((anisoFam d ν).f θ)) N ω 0) - θ.α ^ 2 / s))
      atTop Z (fun _ => gaussianField (spectralMeasure volume ((anisoFam d ν).f θ))) P' ∧
    ∃ c > 0, Tendsto (fun N : ℕ => ((N : ℝ) + 1)⁻¹ ^ ((d : ℝ) - 4) *
      gramDiag ((bDesign d (J + 1) (aBasis (bEquiv B hB) αb2 (J + 1) (ν + d / 2))).K N)
        (bDesign d (J + 1) (aBasis (bEquiv B hB) αb2 (J + 1) (ν + d / 2))).a 1) atTop (𝓝 c) := by
  have M := aniso_contModelPaper (J := J + 1) (by omega) hJ hJ' hν θ hB hs hshape hA
  have hd : (4 : ℝ) < d := by exact_mod_cast hd4
  obtain ⟨h1, h2, h3⟩ := M.range_interior2 (by simp [mGamma]) hd (matern_mu1' _ _ _ _ J) hZ
  exact ⟨h1, _, h3, h2⟩

end Microergodic
