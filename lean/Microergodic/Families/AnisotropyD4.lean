import Mathlib
import Microergodic.Families.AnisotropyEstimation
import Microergodic.Theorem3.DiagonalConstants
import Microergodic.Families.MaternRangeConstants

/-!
# Corollary `cor:familiesfull` (3), known shape, `d = 4`: the explicit constant of `cor:matern`
(paper: appendix, `cor:familiesfull` item 3 "Known shape": with `det Ω = 1`,
`∫_{S^{d-1}}(yᵀΩy)^{-d/2}dσ = |S^{d-1}|`, so the anisotropic range limit is the isotropic one of `cor:matern`.)

* `sphInt_equiv_rpow`: for a linear equivalence `L` with `|det L| = 1`, `∫_{S^{d-1}} |Ly|^{-d} dσ = |S^{d-1}|`
  (polar coordinates `x = r y` for the indicator of `{|Lx| ≤ 1}`, whose volume is `|B₁|`);
* `gramDiag_div_log_aniso`: `D_{N,11}/log R_N → π²(L/2π)⁴` for the known-shape basis (from
  `gramDiag_boundary_tendsto_polar`, `‖ẽ_1‖²_σ = ∫|By|^{-4}dσ = |S³| = 2π²`);
* `cor_families_aniso_explicit`: `G = I`, `κ = κ_χ`, and
  `√(log R_N)(α̂_Ω² - α²/s) ⇒ N(0, 16π²∫χ⁴/(β²(∫χ²)²))`, the constant of `cor:matern`.
-/

open MeasureTheory GaussianLean Metric Real Filter ProbabilityTheory Matrix Set
open scoped Topology

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d : ℕ}

/-- `∫_{r>0} 1_{r ≤ c} r^{d-1} dr = c^d/d`. -/
lemma radial_indicator_integral (hd : 0 < d) {c : ℝ} (hc : 0 ≤ c) :
    ∫ r : Ioi (0 : ℝ), (if (r : ℝ) ≤ c then (1 : ℝ) else 0)
      ∂(Measure.volumeIoiPow (Module.finrank ℝ (Freq d) - 1)) = c ^ d / d := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have h := integral_polar_mul hd (fun _ => (1 : ℝ)) (fun r => if r ≤ c then (1 : ℝ) else 0)
  have hL : ∫ x : Freq d, (fun _ => (1 : ℝ)) (‖x‖⁻¹ • x) * (fun r => if r ≤ c then (1 : ℝ) else 0) ‖x‖ =
      volume.real (closedBall (0 : Freq d) c) := by
    rw [← integral_indicator_one measurableSet_closedBall]
    congr 1; funext x
    by_cases hx : ‖x‖ ≤ c
    · rw [indicator_of_mem (by simpa using hx)]; simp [hx]
    · rw [indicator_of_notMem (by simpa using hx)]; simp [hx]
  rw [hL, Measure.addHaar_real_closedBall _ _ hc, finrank_euclideanSpace_fin, integral_const, smul_eq_mul, mul_one,
    Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin] at h
  have hV := volBall_pos d
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [finrank_euclideanSpace_fin, eq_div_iff hd'.ne']
  apply mul_right_cancel₀ hV.ne'
  linarith [h]

/-- **`∫_{S^{d-1}} |Ly|^{-d} dσ = |S^{d-1}| = d|B₁|`** when `|det L| = 1`. -/
theorem sphInt_equiv_rpow (hd : 0 < d) (L : Freq d ≃L[ℝ] Freq d)
    (hL : |LinearMap.det (L : Freq d →ₗ[ℝ] Freq d)| = 1) :
    sphInt (fun y => ‖L y‖ ^ (-(d : ℝ))) = d * volume.real (ball (0 : Freq d) 1) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  set S := {x : Freq d | ‖L x‖ ≤ 1}
  set F : Freq d → ℝ := S.indicator 1
  have hS : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
  have hdet : LinearMap.det (L : Freq d →ₗ[ℝ] Freq d) ≠ 0 := by intro h; rw [h] at hL; simp at hL
  have hSe : S = ((L : Freq d →L[ℝ] Freq d) : Freq d → Freq d) ⁻¹' closedBall 0 1 := by ext x; simp [S]
  have hvolE : volume S = volume (ball (0 : Freq d) 1) := by
    have hL' : |LinearMap.det ((L : Freq d →L[ℝ] Freq d) : Freq d →ₗ[ℝ] Freq d)| = 1 := hL
    rw [hSe, Measure.addHaar_preimage_continuousLinearMap _ hdet, abs_inv, hL', inv_one, ENNReal.ofReal_one, one_mul,
      Measure.addHaar_closedBall_eq_addHaar_ball]
  have hvol : ∫ x, F x = volume.real (ball (0 : Freq d) 1) := by
    rw [integral_indicator_one hS, measureReal_def, hvolE, ← measureReal_def]
  have hF : Integrable F :=
    (integrable_indicator_iff hS).2 (integrableOn_const (by rw [hvolE]; exact measure_ball_lt_top.ne))
  have mp := (volume : Measure (Freq d)).measurePreserving_homeomorphUnitSphereProd
  set G : sphere (0 : Freq d) 1 × Ioi (0 : ℝ) → ℝ := fun p => F ((p.2 : ℝ) • (p.1 : Freq d))
  have hGc : (G ∘ homeomorphUnitSphereProd (Freq d)) = fun x => F x.val := by
    funext x
    have hx : (x : Freq d) ≠ 0 := x.2
    simp only [G, Function.comp_apply, homeomorphUnitSphereProd_apply_snd_coe,
      homeomorphUnitSphereProd_apply_fst_coe]
    rw [smul_inv_smul₀ (norm_ne_zero_iff.2 hx)]
  have hG : Integrable G ((volume : Measure (Freq d)).toSphere.prod
      (Measure.volumeIoiPow (Module.finrank ℝ (Freq d) - 1))) := by
    rw [← mp.integrable_comp_emb (Homeomorph.measurableEmbedding _), hGc]
    exact (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).1 hF.integrableOn
  have e1 : ∫ x, F x = ∫ p, G p ∂((volume : Measure (Freq d)).toSphere.prod
      (Measure.volumeIoiPow (Module.finrank ℝ (Freq d) - 1))) := by
    rw [← mp.integral_comp (Homeomorph.measurableEmbedding _)]
    have hGc' : (fun x => G (homeomorphUnitSphereProd (Freq d) x)) = fun x => F x.val := hGc
    rw [hGc', integral_subtype_comap (measurableSet_singleton _).compl F, restrict_compl_singleton]
  rw [e1, integral_prod G hG] at hvol
  have hin : ∀ y : sphere (0 : Freq d) 1,
      ∫ r : Ioi (0 : ℝ), G (y, r) ∂(Measure.volumeIoiPow (Module.finrank ℝ (Freq d) - 1)) =
        ‖L y‖ ^ (-(d : ℝ)) / d := by
    intro y
    have hy : (y : Freq d) ≠ 0 := ne_zero_of_mem_sphere one_ne_zero y
    have hp : 0 < ‖L y‖ := norm_pos_iff.2 (by simpa using hy)
    have : ∀ r : Ioi (0 : ℝ), G (y, r) = if (r : ℝ) ≤ ‖L y‖⁻¹ then 1 else 0 := by
      intro r
      have hr : (0 : ℝ) < r := r.2
      simp only [G, F, S, Set.indicator, Set.mem_ofPred_eq, map_smul, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr, Pi.one_apply]
      congr 1
      exact propext (by rw [← mul_one (‖L y‖⁻¹), le_inv_mul_iff₀' hp])
    simp_rw [this]
    rw [radial_indicator_integral hd (inv_nonneg.2 hp.le), Real.rpow_neg hp.le, Real.rpow_natCast, inv_pow]
  simp_rw [hin] at hvol
  rw [integral_div] at hvol
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [sphInt, ← hvol]
  field_simp

/-- `|det B| = 1` from `det(BᵀB) = 1`, as the determinant of `ω ↦ Bω`. -/
lemma bEquiv_abs_det {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) (hΩ : (Bᵀ * B).det = 1) :
    |LinearMap.det ((bEquiv B hB : Freq d ≃L[ℝ] Freq d) : Freq d →ₗ[ℝ] Freq d)| = 1 := by
  have h1 : LinearMap.det ((bEquiv B hB : Freq d ≃L[ℝ] Freq d) : Freq d →ₗ[ℝ] Freq d) = B.det := by
    change LinearMap.det (Matrix.toEuclideanLin B) = B.det
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
  rw [h1]
  rw [det_mul, det_transpose] at hΩ
  have : |B.det| ^ 2 = 1 := by rw [sq_abs, sq, hΩ]
  nlinarith [abs_nonneg B.det]

/-- On the sphere, `ẽ_1(y)² = |Ly|^{-4}` for the known-shape directions (`J = 1`). -/
lemma aDir_dirC_sq (L : Freq d ≃L[ℝ] Freq d) (β : ℝ) {y : Freq d} (hy : y ∈ sphere (0 : Freq d) 1) :
    dirC (aDir L 1 β) 1 y * dirC (aDir L 1 β) 1 y = ‖L y‖ ^ (-(4 : ℝ)) := by
  have hn : ‖y‖ = 1 := by simpa using hy
  have hy0 : y ≠ 0 := ne_zero_of_mem_sphere one_ne_zero ⟨y, hy⟩
  have hp : 0 < ‖L y‖ := norm_pos_iff.2 (by simpa using hy0)
  simp only [dirC, aDir, mGamma, hn, inv_one, one_smul]
  rw [← Real.rpow_sub hp, ← Real.rpow_add hp]
  norm_num

/-- The design's taper lives in the cube `[-1, 1]^4` of side `L = 2`. -/
lemma bDesign_chiCube (b : Fin 2 → Freq 4 → ℝ) : ChiCube (bDesign 4 1 b) := by
  refine ⟨WithLp.toLp 2 (fun _ => -1), fun x hx => ?_⟩
  have hx' : x ∈ closedBall (0 : Freq 4) 1 := by
    have h := (mBump 4).tsupport_eq
    simp only [bDesign, mChi] at hx
    rw [h] at hx
    simpa [mBump] using hx
  have hn : ‖x‖ ≤ 1 := by simpa using hx'
  intro i
  have hi : |x i| ≤ 1 := by
    have := PiLp.norm_apply_le x i
    rw [Real.norm_eq_abs] at this
    linarith
  simp only [bDesign]
  constructor <;> linarith [abs_le.mp hi]

/-- **The normalization `D_{N,11}/log R_N → π²(L/2π)⁴`** without isotropy, given `‖ẽ_1‖²_σ = |S³|`. -/
theorem ContModelPaper.gramDiag_div_log_of_sphInt {D : ContDesign 4 1} {f : Freq 4 → ℝ} {μ : Fin 2 → ℝ}
    {e : Fin 2 → Freq 4 → ℝ} {β : ℝ} {γ : Fin 2 → ℝ} {γR : ℝ} (M : ContModelPaper D f μ e β γ γR)
    (H : AssC2 D.b e β γ γR) (hγ1 : γ 1 = 2)
    (hS : sphInt (fun y => dirC e 1 y * dirC e 1 y) = (4 : ℕ) * volume.real (ball (0 : Freq 4) 1)) :
    Tendsto (fun N => gramDiag (D.K N) D.a 1 / Real.log (D.R N)) atTop
      (𝓝 (π ^ 2 * (D.L / (2 * π)) ^ 4)) := by
  have h := M.gramDiag_boundary_tendsto_polar H (j := 1) (by rw [hγ1]; norm_num)
  rw [hS, sphereArea_four] at h
  convert h using 2
  ring

variable {ν : ℝ}

/-- **Corollary `cor:familiesfull` (3), known shape, `d = 4`, with the explicit constants of `cor:matern`**:
`Ω = BᵀB`, `det Ω = 1`, `AᵀA = sΩ`, `β = ν + 2`, `J = 1`, the concrete design `bDesign` (`L = 2`). Then `G = I`,
`κ = κ_χ`, `D_{N,11}/log R_N → π²(L/2π)⁴` (since `∫_{S³}(yᵀΩy)^{-2}dσ = |S³|`), and

  `√(log R_N) (α_b² - μ̂₁/(βμ̂₀) - α²/s) ⇒ N(0, 16π²∫χ⁴/(β²(∫χ²)²))`. -/
theorem cor_families_aniso_explicit (hν : 0 < ν) (θ : AnisoParam 4) {B : Matrix (Fin 4) (Fin 4) ℝ}
    (hB : B.det ≠ 0) (hΩ : (Bᵀ * B).det = 1) {s : ℝ} (hs : 0 < s) (hshape : θ.Aᵀ * θ.A = s • (Bᵀ * B))
    {αb2 : ℝ} (hA : 0 < αb2) [IsFiniteMeasure (spectralMeasure volume ((anisoFam 4 ν).f θ))]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 (16 * π ^ 2 * (∫ x, (bDesign 4 1 (aBasis (bEquiv B hB) αb2 1 (ν + 2))).χ x ^ 4) /
      ((ν + 2) ^ 2 * (∫ x, (bDesign 4 1 (aBasis (bEquiv B hB) αb2 1 (ν + 2))).χ x ^ 2) ^ 2)).toNNReal) P') :
    contG (aDir (bEquiv B hB) 1 (ν + 2)) (mGamma 1) = 1 ∧
    (bDesign 4 1 (aBasis (bEquiv B hB) αb2 1 (ν + 2))).kappa =
      kappaChi (bDesign 4 1 (aBasis (bEquiv B hB) αb2 1 (ν + 2))).χ
        (bDesign 4 1 (aBasis (bEquiv B hB) αb2 1 (ν + 2))).L ∧
    Tendsto (fun N => gramDiag ((bDesign 4 1 (aBasis (bEquiv B hB) αb2 1 (ν + 2))).K N)
        (bDesign 4 1 (aBasis (bEquiv B hB) αb2 1 (ν + 2))).a 1 /
        Real.log ((bDesign 4 1 (aBasis (bEquiv B hB) αb2 1 (ν + 2))).R N)) atTop
      (𝓝 (π ^ 2 * ((bDesign 4 1 (aBasis (bEquiv B hB) αb2 1 (ν + 2))).L / (2 * π)) ^ 4)) ∧
    TendstoInDistribution
      (fun N ω => √(Real.log ((bDesign 4 1 (aBasis (bEquiv B hB) αb2 1 (ν + 2))).R N)) *
        (αb2 - (bDesign 4 1 (aBasis (bEquiv B hB) αb2 1 (ν + 2))).est
            (spectralMeasure volume ((anisoFam 4 ν).f θ)) N ω 1 /
          ((ν + 2) * (bDesign 4 1 (aBasis (bEquiv B hB) αb2 1 (ν + 2))).est
            (spectralMeasure volume ((anisoFam 4 ν).f θ)) N ω 0) - θ.α ^ 2 / s))
      atTop Z (fun _ => gaussianField (spectralMeasure volume ((anisoFam 4 ν).f θ))) P' := by
  have M := aniso_contModelPaper (d := 4) (J := 1) (by norm_num) (by norm_num) (by norm_num) hν θ hB hs hshape hA
  have h2 : ν + ((4 : ℕ) : ℝ) / 2 = ν + 2 := by norm_num
  rw [h2] at M
  set D := bDesign 4 1 (aBasis (bEquiv B hB) αb2 1 (ν + 2))
  set f := (anisoFam 4 ν).f θ
  have H : AssC2 D.b (aDir (bEquiv B hB) 1 (ν + 2)) (ν + 2) (mGamma 1) (mGammaR 1) :=
    aBasis_assC2 (by norm_num) _ hA 1 (by linarith)
  have hγ1 : mGamma 1 1 = 2 := by simp [mGamma]
  have hS : sphInt (fun y => dirC (aDir (bEquiv B hB) 1 (ν + 2)) 1 y * dirC (aDir (bEquiv B hB) 1 (ν + 2)) 1 y) =
      (4 : ℕ) * volume.real (ball (0 : Freq 4) 1) := by
    rw [← sphInt_equiv_rpow (by norm_num) (bEquiv B hB) (bEquiv_abs_det hB hΩ), sphInt, sphInt]
    congr 1; funext y
    rw [aDir_dirC_sq _ _ y.2]
    norm_num
  have hD := M.gramDiag_div_log_of_sphInt H hγ1 hS
  have S := M.smoothingFacts (M.gradFact (M.basisRegular M.basis_C2))
  refine ⟨M.contG_eq_one S hγ1, M.kappa_eq_kappaChi (bDesign_chiCube _), hD, ?_⟩
  set v : NNReal := (D.kappa / (ν + 2) ^ 2).toNNReal
  have h1 := (cor_matern_full2 M hγ1 (matern_mu1 _ _ _ _) (P' := gaussianReal 0 v) (Z := id) HasLaw.id).1
  have hgm : ∀ N, AEMeasurable (fun ω => αb2 - D.est (spectralMeasure volume f) N ω 1 /
      ((ν + 2) * D.est (spectralMeasure volume f) N ω 0) - θ.α ^ 2 / s) (gaussianField (spectralMeasure volume f)) := by
    intro N
    have hc : Continuous fun x : EuclideanSpace ℝ (Fin (nK (D.K N))) =>
        (WithLp.toLp 2 (lsPgram (D.K N) (D.w N) D.a D.B0 x.ofLp) : EuclideanSpace ℝ (Fin 2)) :=
      (PiLp.continuous_toLp 2 _).comp ((continuous_lsPgram _ _ _ _).comp (PiLp.continuous_ofLp 2 _))
    have h := ((measurable_rangeEst (ν + 2) αb2).comp_aemeasurable
      (hc.measurable.comp_aemeasurable (M.hasLaw_ξ N).aemeasurable)).sub_const (θ.α ^ 2 / s)
    refine h.congr (Eventually.of_forall fun ω => ?_)
    simp only [Function.comp_apply, ContDesign.est_eq, rangeEst]
  exact tendsto_explicit_of_gramDiag' M (bDesign_chiCube _) hD hgm h1 hZ

end Microergodic
