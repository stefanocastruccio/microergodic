import Mathlib
import Microergodic.Families.AnyDesign
import Microergodic.Theorem3.SecondaryClaims

/-!
# Remaining explicit claims of `cor:materall` and `cor:families` (1)
(paper: Corollary `cor:materall` (2) "`φ̂` converges at rate `N^{-d/2}` in every dimension";
Corollary `cor:families` (1): "`σ²` and `a` are separately microergodic, and asymptotically normal estimators exist,
iff ...; otherwise only `σ²a^{-δ}` is microergodic")

* `ContModelPaper.mu0_rate`: under any model of Theorem `thm:clt`, `μ̂_0 - μ_0 = O_P(R_N^{-d/2})` (from the CLT,
  `SCRates.coord_isBigOP_of_sqrtD` and `D_{N,00} ∼ c R_N^d`).
* `cor_materall_phi_rate`: Matérn, any `d ≥ 1`, any admissible design: `φ̂ = μ̂_0/C_ν` has `φ̂ - φ = O_P(R_N^{-d/2})`.
* `cor_families_gc_only_product`: if no `j ≥ 2` is in the jet (`¬ SepMicro`), a parameter function is microergodic iff
  it is a function of `σ²a^{-δ}`.
* `ContModelPaper.delta_pair`: the delta method for a smooth function of `(μ̂_0, μ̂_k)`, `k ≠ 0`, normalized by
  `√D_{N,kk}` (the error of `μ̂_0` being of smaller order).
* `cor_families_gc_delta`: **generalized Cauchy, asymptotic normality of `(σ̂², â)`** when `SepMicro d δ`: with `j ≥ 2`
  in the jet and `k` its index, `â = ((μ̂_k/K_j)/(μ̂_0/K_1))^{-1/((j-1)δ)}`, `σ̂² = (μ̂_0/K_1) â^δ` satisfy
  `√D_{N,kk}(â - a) ⇒ N(0, v_a)`, `√D_{N,kk}(σ̂² - σ²) ⇒ N(0, v_σ)` (`v = (∂_{μ_k} g)² μ_0²κ[G^{-1}]_{kk}`), any admissible
  design, with `D_{N,kk} → ∞` at the rates of `cor_families_gc_clt_design`.
-/

open MeasureTheory GaussianLean Metric Real Filter ProbabilityTheory Matrix Asymptotics
open scoped Topology

namespace Microergodic

set_option linter.unusedSectionVars false

namespace ContModelPaper

variable {d J : ℕ} {D : ContDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ}
  {e : Fin (J + 1) → Freq d → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : ContModelPaper D f μ e β γ γR)
include M

/-- **`μ̂_0 - μ_0 = O_P(R_N^{-d/2})`** for any model of Theorem `thm:clt`. -/
theorem mu0_rate [IsFiniteMeasure (spectralMeasure volume f)] :
    IsBigOP (fun _ => gaussianField (spectralMeasure volume f)) atTop
      (fun N ω => D.est (spectralMeasure volume f) N ω 0 - μ 0) (fun N => D.R N ^ (-((d : ℝ) / 2))) := by
  set W := multivariateGaussian (0 : EuclideanSpace ℝ (Fin (J + 1))) ((μ 0 ^ 2 * D.kappa) • (contG e γ)⁻¹)
  obtain ⟨-, hclt⟩ := thm_clt_full2 D f μ e β γ γR M (HasLaw.id (μ := W))
  have hX := GaussianLean.TendstoInDistribution.isBigOP_one hclt
  have hd0 : (0 : ℝ) < d := by exact_mod_cast M.d_pos
  have h0 : γ 0 < d / 2 := by rw [M.gamma_zero]; linarith
  have hlim := M.gramDiag_scaled_tendsto M.basis_C2 h0
  have hpos : 0 < (D.L / (2 * π)) ^ d * cInt e γ 0 0 / 2 := by
    have := (M.gramSetup' M.basis_C2).cInt_diag_pos h0; have := M.L_pos; positivity
  rw [M.gamma_zero, mul_zero, sub_zero] at hlim
  have hc := coord_isBigOP_of_sqrtD (P := fun _ => gaussianField (spectralMeasure volume f))
    (v := fun N ω => D.est (spectralMeasure volume f) N ω - μ) (by simpa using hX) 0 (half_pos hpos)
    (r := fun N => D.R N ^ (d : ℝ)) (Eventually.of_forall fun N => Real.rpow_pos_of_pos (M.R_pos N) _)
    (eventually_ge_of_scaled M.R_pos hlim hpos)
  have e1 : (fun N => (Real.sqrt (D.R N ^ (d : ℝ)))⁻¹) = fun N => D.R N ^ (-((d : ℝ) / 2)) := by
    funext N
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (M.R_pos N).le, ← Real.rpow_neg (M.R_pos N).le]
    ring_nf
  rw [e1] at hc
  exact hc.congr_norm (Eventually.of_forall fun N ω => by simp)

/-- **`√D_{N,kk}/√D_{N,00} → 0`** for an isotropic model and `0 < γ_k ≤ d/2`. -/
theorem ratio_iso_tendsto_zero (hiso : ∀ j, ∀ y ∈ sphere (0 : Freq d) 1, e j y = e 0 y) {k : Fin (J + 1)}
    (hk0 : 0 < γ k) (hkd : γ k ≤ d / 2) :
    Tendsto (fun N => √(gramDiag (D.K N) D.a k) / √(gramDiag (D.K N) D.a 0)) atTop (𝓝 0) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast M.d_pos
  have G := M.gramSetup' M.basis_C2
  have hR := M.R_tendsto
  have ha : ∀ N, 0 ≤ gramDiag (D.K N) D.a k := fun N => Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨hI, hB⟩ := M.iso_rates hiso
  obtain ⟨c0, hc0, h0⟩ := hI 0 (by rw [M.gamma_zero]; linarith)
  rw [M.gamma_zero, mul_zero, sub_zero] at h0
  have hb_pos : ∀ᶠ N in atTop, 0 < gramDiag (D.K N) D.a 0 := (G.diag_tendsto 0).eventually_gt_atTop 0
  have hRpos : ∀ N, 0 < D.R N := M.R_pos
  suffices h : Tendsto (fun N => gramDiag (D.K N) D.a k / gramDiag (D.K N) D.a 0) atTop (𝓝 0) by
    have := (Real.continuous_sqrt.tendsto 0).comp h
    rw [Real.sqrt_zero] at this
    exact this.congr fun N => by simp only [Function.comp_apply]; rw [Real.sqrt_div (ha N)]
  rcases hkd.lt_or_eq with hlt | heq
  · obtain ⟨ck, -, hk⟩ := hI k hlt
    have ht : Tendsto (fun N => (D.R N ^ (2 * γ k))⁻¹) atTop (𝓝 0) :=
      (tendsto_rpow_atTop (by linarith)).comp hR |>.inv_tendsto_atTop
    have hlim := (hk.div h0 hc0.ne').mul ht
    rw [mul_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [hb_pos] with N hbN
    have hR0 := hRpos N
    have hsplit : D.R N ^ (d : ℝ) = D.R N ^ ((d : ℝ) - 2 * γ k) * D.R N ^ (2 * γ k) := by
      rw [← Real.rpow_add hR0]; ring_nf
    have h1 : 0 < D.R N ^ ((d : ℝ) - 2 * γ k) := Real.rpow_pos_of_pos hR0 _
    have h2 : 0 < D.R N ^ (2 * γ k) := Real.rpow_pos_of_pos hR0 _
    simp only [Pi.div_apply]
    rw [hsplit]
    field_simp
  · obtain ⟨ck, -, hk⟩ := hB k heq
    have ht : Tendsto (fun N => Real.log (D.R N) / D.R N ^ (d : ℝ)) atTop (𝓝 0) :=
      ((isLittleO_log_rpow_atTop hd0).tendsto_div_nhds_zero).comp hR
    have hlim := (hk.div h0 hc0.ne').mul ht
    rw [mul_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [hb_pos, hR.eventually_gt_atTop 1] with N hbN hR1
    have hl : 0 < Real.log (D.R N) := Real.log_pos hR1
    have h1 : 0 < D.R N ^ (d : ℝ) := Real.rpow_pos_of_pos (hRpos N) _
    simp only [Pi.div_apply]
    field_simp

/-- **The delta method on `(μ̂_0, μ̂_k)`**, normalized by `√D_{N,kk}`, when `√D_{N,kk}/√D_{N,00} → 0`. -/
theorem delta_pair [IsFiniteMeasure (spectralMeasure volume f)] {k : Fin (J + 1)}
    (hratio : Tendsto (fun N => √(gramDiag (D.K N) D.a k) / √(gramDiag (D.K N) D.a 0)) atTop (𝓝 0))
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} {v : EuclideanSpace ℝ (Fin 2)}
    (hg : HasGradientAt g v (WithLp.toLp 2 ![μ 0, μ k])) (hgm : Measurable g)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 (v 1 ^ 2 * (μ 0 ^ 2 * D.kappa * (contG e γ)⁻¹ k k)).toNNReal) P') :
    TendstoInDistribution
      (fun N ω => √(gramDiag (D.K N) D.a k) *
        (g (WithLp.toLp 2 ![D.est (spectralMeasure volume f) N ω 0, D.est (spectralMeasure volume f) N ω k]) -
          g (WithLp.toLp 2 ![μ 0, μ k])))
      atTop Z (fun _ => gaussianField (spectralMeasure volume f)) P' := by
  have G := M.gramSetup' M.basis_C2
  set Smat : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ := (μ 0 ^ 2 * D.kappa) • (contG e γ)⁻¹
  have hκ : 0 ≤ D.kappa := tsum_nonneg fun m => rhoL_nonneg m
  set W := multivariateGaussian (0 : EuclideanSpace ℝ (Fin (J + 1))) Smat
  have hW : HasLaw (id : EuclideanSpace ℝ (Fin (J + 1)) → EuclideanSpace ℝ (Fin (J + 1))) W W := HasLaw.id
  obtain ⟨hpd, hclt⟩ := thm_clt_full2 D f μ e β γ γR M hW
  have hSpsd : Smat.PosSemidef := hpd.inv.posSemidef.smul (by positivity)
  set σ : Fin 2 → Fin (J + 1) := ![0, k]
  set Pσ := rectCLM (coordMat σ)
  have hP : ∀ x : Fin (J + 1) → ℝ, Pσ (WithLp.toLp 2 x) = WithLp.toLp 2 ![x 0, x k] := by
    intro x; ext i; fin_cases i <;> simp [Pσ, rectCLM_coordMat_apply, σ]
  obtain ⟨hclt2, hW2⟩ := tendstoInDistribution_diag_coord (P := fun _ => gaussianField (spectralMeasure volume f))
    (θhat := fun N ω => WithLp.toLp 2 (D.est (spectralMeasure volume f) N ω)) (θ := WithLp.toLp 2 μ)
    (d := fun N j => gramDiag (D.K N) D.a j) hSpsd hW (by simpa [sqrtD] using hclt) σ
  set S2 := coordMat σ * Smat * (coordMat σ)ᵀ
  have hS2 : S2.PosSemidef := by
    simpa [S2, conjTranspose_eq_transpose_of_trivial] using hSpsd.mul_mul_conjTranspose_same (coordMat σ)
  set lam : Fin 2 → ℝ := ![0, 1]
  have hs : ∀ j, Tendsto (fun N => √(gramDiag (D.K N) D.a k) / √(gramDiag (D.K N) D.a (σ j))) atTop
      (𝓝 (lam j)) := by
    intro j
    fin_cases j
    · exact hratio
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [(G.diag_tendsto k).eventually_gt_atTop 0] with N hN
      simp only [lam, σ, Fin.mk_one, Fin.isValue, Matrix.cons_val_one]
      exact (div_self (Real.sqrt_pos.2 hN).ne').symm
  have hgm' : ∀ N, AEMeasurable (fun ω => g (Pσ (WithLp.toLp 2 (D.est (spectralMeasure volume f) N ω))))
      (gaussianField (spectralMeasure volume f)) := by
    intro N
    have hc : Continuous fun x : EuclideanSpace ℝ (Fin (nK (D.K N))) =>
        Pσ (WithLp.toLp 2 (lsPgram (D.K N) (D.w N) D.a D.B0 x.ofLp) : EuclideanSpace ℝ (Fin (J + 1))) :=
      Pσ.continuous.comp
        ((PiLp.continuous_toLp 2 _).comp ((continuous_lsPgram _ _ _ _).comp (PiLp.continuous_ofLp 2 _)))
    have h := hgm.comp_aemeasurable (hc.measurable.comp_aemeasurable (M.hasLaw_ξ N).aemeasurable)
    refine h.congr (Eventually.of_forall fun ω => ?_)
    simp only [Function.comp_apply, ContDesign.est_eq]
  rw [← hP] at hg
  obtain ⟨hconv, hlaw⟩ := delta_method_diagonal_gaussian (P := fun _ => gaussianField (spectralMeasure volume f))
    (θhat := fun N ω => Pσ (WithLp.toLp 2 (D.est (spectralMeasure volume f) N ω))) hg
    (d := fun N j => gramDiag (D.K N) D.a (σ j)) (fun j => G.diag_tendsto (σ j))
    (s := fun N => √(gramDiag (D.K N) D.a k)) hs hS2 hW2 hclt2 hgm'
  have hval : v ⬝ᵥ (Matrix.diagonal lam * S2 * (Matrix.diagonal lam).transpose) *ᵥ v =
      v 1 ^ 2 * (μ 0 ^ 2 * D.kappa * (contG e γ)⁻¹ k k) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.diagonal_transpose, Matrix.mul_diagonal,
      Matrix.diagonal_mul, S2, coordMat_mul_apply]
    simp [lam, σ, Smat]
    ring
  rw [hval] at hlaw
  simp only [hP] at hconv
  exact TendstoInDistribution.congr_law hconv hZ.aemeasurable (by rw [hZ.map_eq, hlaw.map_eq])

end ContModelPaper

/-! ### Matérn: `φ̂` at rate `R_N^{-d/2}` -/

/-- **Corollary `cor:materall` (2): `φ̂ = μ̂_0/C_ν` converges at rate `R_N^{-d/2}` in every dimension**, any admissible
design with the basis `(α_b² + |ω|²)^{-β-j}`. -/
theorem cor_materall_phi_rate {d : ℕ} {ν : ℝ} (hd : 0 < d) (hν : 0 < ν) (θ : MatParam) {αb2 : ℝ}
    (hA : 0 < αb2) (D : ContDesign d (d / 4)) (hD : D.Admissible) (hb : D.b = mBasis αb2 (d / 4) (ν + d / 2)) :
    haveI := maternFam_isFinite (d := d) hν θ
    IsBigOP (fun _ => gaussianField (spectralMeasure volume ((maternFam d ν).f θ))) atTop
      (fun N ω => D.est (spectralMeasure volume ((maternFam d ν).f θ)) N ω 0 / maternCnu d ν - θ.φ ν)
      (fun N => D.R N ^ (-((d : ℝ) / 2))) := by
  have := maternFam_isFinite (d := d) hν θ
  have M := cor_materall_model_design hd hν θ hA D hD hb
  have hC := (maternCnu_pos d hν).ne'
  refine (M.mu0_rate.const_smul (maternCnu d ν)⁻¹).congr_norm (Eventually.of_forall fun N ω => ?_)
  congr 1
  simp only [mMu, mwc_zero, Fin.val_zero, pow_zero, mul_one, smul_eq_mul]
  field_simp

/-! ### Generalized Cauchy -/

section GC

variable {d : ℕ} {δ βc : ℝ} (hd : 0 < d) (hδ : 0 < δ) (h2 : δ < 2) (hβd : (d : ℝ) < βc)
include hd hδ h2 hβd

/-- **`cor:families` (1), "otherwise only `σ²a^{-δ}` is microergodic"**: if no `j ≥ 2` is in the jet, a parameter
function is microergodic iff it factors through `σ²a^{-δ}`. -/
theorem cor_families_gc_only_product (hS : ¬ SepMicro d δ) {D : Set (Freq d)} (hD : Bornology.IsBounded D)
    (hDi : (interior D).Nonempty) {X : Type*} (g : GCParam → X) :
    IsMicroergodic (gcLawU hd hδ h2 hβd) D g ↔
      ∀ θ θ' : GCParam, θ.1.1 * θ.2.1 ^ (-δ) = θ'.1.1 * θ'.2.1 ^ (-δ) → g θ = g θ' := by
  rw [cor_families_gc_microergodic_iff_uncond hd hδ h2 hβd hD hDi]
  have hK : Ring.choose (-(βc / δ)) 1 * cds d (1 * δ) ≠ 0 :=
    gc_K_ne_zero (Nat.cast_pos.2 hd) hδ (gcβc_pos hd hδ h2 hβd) 1 (gcJet_one (Nat.cast_nonneg d) hδ h2)
  have key : ∀ θ θ' : GCParam, (∀ j, GCJet d δ j → gcCoef d δ βc θ j = gcCoef d δ βc θ' j) ↔
      θ.1.1 * θ.2.1 ^ (-δ) = θ'.1.1 * θ'.2.1 ^ (-δ) := by
    intro θ θ'
    constructor
    · intro h
      have h1 := h 1 (gcJet_one (Nat.cast_nonneg d) hδ h2)
      simp only [gcCoef, gcJetMap, Nat.cast_one, one_mul] at h1 hK
      exact mul_right_cancel₀ hK h1
    · intro h j hj
      have hj1 : j = 1 := by
        by_contra hne
        exact hS ⟨j, by have := hj.1; omega, hj⟩
      subst hj1
      simp only [gcCoef, gcJetMap, Nat.cast_one, one_mul]
      rw [h]
  exact forall_congr' fun θ => forall_congr' fun θ' => by rw [key]

/-- The jet constant `K_j = binom(-β_c/δ, j) c_{d,jδ}`. -/
noncomputable def gcKc (d : ℕ) (δ βc : ℝ) (j : ℕ) : ℝ := Ring.choose (-(βc / δ)) j * cds d (j * δ)

omit hd hδ h2 hβd in
/-- The range estimator `â = ((x_k/K_j)/(x_0/K_1))^{-1/((j-1)δ)}` from `x = (μ̂_0, μ̂_k)`. -/
noncomputable def gcRangeEst (d : ℕ) (δ βc : ℝ) (j : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((x 1 / gcKc d δ βc j) / (x 0 / gcKc d δ βc 1)) ^ (-(1 / (((j : ℝ) - 1) * δ)))

omit hd hδ h2 hβd in
/-- The variance estimator `σ̂² = (x_0/K_1) â^δ`. -/
noncomputable def gcVarEst (d : ℕ) (δ βc : ℝ) (j : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x 0 / gcKc d δ βc 1 * gcRangeEst d δ βc j x ^ δ

omit hd hδ h2 hβd in
lemma gcRangeEst_measurable (j : ℕ) : Measurable (gcRangeEst d δ βc j) := by
  unfold gcRangeEst; fun_prop

omit hd hδ h2 hβd in
lemma gcVarEst_measurable (j : ℕ) : Measurable (gcVarEst d δ βc j) := by
  unfold gcVarEst; have := gcRangeEst_measurable (d := d) (δ := δ) (βc := βc) j; fun_prop

/-- At the true jet, `â = a` and `σ̂² = σ²`; both are differentiable there. -/
lemma gc_ests_at_truth (θ : GCParam) {j : ℕ} (hj2 : 2 ≤ j) (hj : GCJet d δ j) :
    gcRangeEst d δ βc j (WithLp.toLp 2 ![gcCoef d δ βc θ 1, gcCoef d δ βc θ j]) = θ.2.1 ∧
    gcVarEst d δ βc j (WithLp.toLp 2 ![gcCoef d δ βc θ 1, gcCoef d δ βc θ j]) = θ.1.1 ∧
    DifferentiableAt ℝ (gcRangeEst d δ βc j) (WithLp.toLp 2 ![gcCoef d δ βc θ 1, gcCoef d δ βc θ j]) ∧
    DifferentiableAt ℝ (gcVarEst d δ βc j) (WithLp.toLp 2 ![gcCoef d δ βc θ 1, gcCoef d δ βc θ j]) := by
  have hK1 : gcKc d δ βc 1 ≠ 0 :=
    gc_K_ne_zero (Nat.cast_pos.2 hd) hδ (gcβc_pos hd hδ h2 hβd) 1 (gcJet_one (Nat.cast_nonneg d) hδ h2)
  have hKj : gcKc d δ βc j ≠ 0 := gc_K_ne_zero (Nat.cast_pos.2 hd) hδ (gcβc_pos hd hδ h2 hβd) j hj
  have hσ := θ.1.2
  have ha := θ.2.2
  set σ2 := θ.1.1
  set a := θ.2.1
  set p := ((j : ℝ) - 1) * δ with hp
  have hp0 : 0 < p := by
    have : (2 : ℝ) ≤ j := by exact_mod_cast hj2
    apply mul_pos <;> linarith
  have hc1 : gcCoef d δ βc θ 1 = σ2 * a ^ (-δ) * gcKc d δ βc 1 := by
    simp [gcCoef, gcJetMap, gcKc, σ2, a]
  have hcj : gcCoef d δ βc θ j = σ2 * (a ^ (-δ) * a ^ (-p)) * gcKc d δ βc j := by
    have e : a ^ (-δ) * a ^ (-p) = a ^ (-((j : ℝ) * δ)) := by
      rw [← Real.rpow_add ha]; congr 1; rw [hp]; ring
    rw [e]; simp [gcCoef, gcJetMap, gcKc, σ2, a]
  have hpos1 : 0 < a ^ (-δ) := Real.rpow_pos_of_pos ha _
  have hpos2 : 0 < a ^ (-p) := Real.rpow_pos_of_pos ha _
  set x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![gcCoef d δ βc θ 1, gcCoef d δ βc θ j]
  have hx0 : x 0 = gcCoef d δ βc θ 1 := by simp [x]
  have hx1 : x 1 = gcCoef d δ βc θ j := by simp [x]
  have hr : x 1 / gcKc d δ βc j / (x 0 / gcKc d δ βc 1) = a ^ (-p) := by
    rw [hx0, hx1, hc1, hcj]; field_simp
  have hA : gcRangeEst d δ βc j x = a := by
    unfold gcRangeEst
    rw [hr, ← Real.rpow_mul ha.le, show -p * -(1 / (((j : ℝ) - 1) * δ)) = 1 by rw [← hp]; field_simp,
      Real.rpow_one]
  refine ⟨hA, ?_, ?_, ?_⟩
  · unfold gcVarEst
    rw [hA, hx0, hc1, mul_div_assoc, div_self hK1, mul_one, mul_assoc, ← Real.rpow_add ha, neg_add_cancel,
      Real.rpow_zero, mul_one]
  · have h0 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) => y 0) x :=
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).differentiableAt
    have h1 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) => y 1) x :=
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).differentiableAt
    have hx0' : x 0 / gcKc d δ βc 1 ≠ 0 := by rw [hx0, hc1]; field_simp; positivity
    have hq : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) =>
        y 1 / gcKc d δ βc j / (y 0 / gcKc d δ βc 1)) x := by
      have hx0'' : x 0 * (gcKc d δ βc 1)⁻¹ ≠ 0 := by simpa only [div_eq_mul_inv] using hx0'
      have h := (h1.mul_const (gcKc d δ βc j)⁻¹).mul ((h0.mul_const (gcKc d δ βc 1)⁻¹).inv hx0'')
      exact h.congr_of_eventuallyEq (Eventually.of_forall fun y => by simp [div_eq_mul_inv])
    unfold gcRangeEst
    exact hq.rpow_const (Or.inl (by rw [hr]; exact hpos2.ne'))
  · have h0 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) => y 0) x :=
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).differentiableAt
    have h1 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) => y 1) x :=
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).differentiableAt
    have hx0' : x 0 / gcKc d δ βc 1 ≠ 0 := by rw [hx0, hc1]; field_simp; positivity
    have hq : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) =>
        y 1 / gcKc d δ βc j / (y 0 / gcKc d δ βc 1)) x := by
      have hx0'' : x 0 * (gcKc d δ βc 1)⁻¹ ≠ 0 := by simpa only [div_eq_mul_inv] using hx0'
      have h := (h1.mul_const (gcKc d δ βc j)⁻¹).mul ((h0.mul_const (gcKc d δ βc 1)⁻¹).inv hx0'')
      exact h.congr_of_eventuallyEq (Eventually.of_forall fun y => by simp [div_eq_mul_inv])
    have hR : DifferentiableAt ℝ (gcRangeEst d δ βc j) x := by
      unfold gcRangeEst
      exact hq.rpow_const (Or.inl (by rw [hr]; exact hpos2.ne'))
    have hR2 : DifferentiableAt ℝ (fun y => gcRangeEst d δ βc j y ^ δ) x :=
      hR.rpow_const (Or.inl (by rw [hA]; exact ha.ne'))
    have h := (h0.mul_const (gcKc d δ βc 1)⁻¹).mul hR2
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun y => by simp [gcVarEst, div_eq_mul_inv])

/-- **`cor:families` (1), estimation: asymptotically normal estimators of `(σ², a)`** for the generalized Cauchy family
when some `j ≥ 2` is in the jet (`SepMicro d δ`; `gcGamma_surj` gives the index `k` of order `(j-1)δ`), any admissible
design with the bracket basis: `√D_{N,kk}(â - a) ⇒ N(0, v_a)` and `√D_{N,kk}(σ̂² - σ²) ⇒ N(0, v_σ)`,
`v_g = (∂_{μ_k} g)²μ_0²κ[G^{-1}]_{kk}`, with `D_{N,kk} → ∞` (rates `R_N^{d-2γ_k}`, resp. `log R_N`, of
`cor_families_gc_clt_design`). -/
theorem cor_families_gc_delta (θ : GCParam) {j : ℕ} (hj2 : 2 ≤ j) (hj : GCJet d δ j)
    {k : Fin ((gcFam d δ βc).J + 1)} (hk : gcGamma d δ k = gcO δ j)
    (D : ContDesign d (gcFam d δ βc).J) (hD : D.Admissible) (hb : D.b = brkBasis (gcFam d δ βc).β (gcGam d δ βc))
    [IsFiniteMeasure (spectralMeasure volume (gcF d δ βc θ))]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {Za Zs : Ω' → ℝ}
    (hZa : HasLaw Za (gaussianReal 0
      ((gradient (gcRangeEst d δ βc j) (WithLp.toLp 2 ![gcJet d δ βc θ 0, gcJet d δ βc θ k]) 1) ^ 2 *
        (gcJet d δ βc θ 0 ^ 2 * D.kappa *
          (contG (mDir (d := d) (gcFam d δ βc).J) (gcGam d δ βc))⁻¹ k k)).toNNReal) P')
    (hZs : HasLaw Zs (gaussianReal 0
      ((gradient (gcVarEst d δ βc j) (WithLp.toLp 2 ![gcJet d δ βc θ 0, gcJet d δ βc θ k]) 1) ^ 2 *
        (gcJet d δ βc θ 0 ^ 2 * D.kappa *
          (contG (mDir (d := d) (gcFam d δ βc).J) (gcGam d δ βc))⁻¹ k k)).toNNReal) P') :
    k ≠ 0 ∧ Tendsto (fun N => gramDiag (D.K N) D.a k) atTop atTop ∧
    TendstoInDistribution
      (fun N ω => √(gramDiag (D.K N) D.a k) *
        (gcRangeEst d δ βc j (WithLp.toLp 2 ![D.est (spectralMeasure volume (gcF d δ βc θ)) N ω 0,
          D.est (spectralMeasure volume (gcF d δ βc θ)) N ω k]) - θ.2.1))
      atTop Za (fun _ => gaussianField (spectralMeasure volume (gcF d δ βc θ))) P' ∧
    TendstoInDistribution
      (fun N ω => √(gramDiag (D.K N) D.a k) *
        (gcVarEst d δ βc j (WithLp.toLp 2 ![D.est (spectralMeasure volume (gcF d δ βc θ)) N ω 0,
          D.est (spectralMeasure volume (gcF d δ βc θ)) N ω k]) - θ.1.1))
      atTop Zs (fun _ => gaussianField (spectralMeasure volume (gcF d δ βc θ))) P' := by
  have M := (gc_contModelPaper hd hδ h2 hβd θ).redesign hD hb
  have hθ0 : gcJet d δ βc θ 0 = gcCoef d δ βc θ 1 :=
    gcJet_of_mem hδ h2 θ (one_mem_gcP hδ h2) (by rw [gcGamma_zero hδ h2]; simp [gcO])
  have hθk : gcJet d δ βc θ k = gcCoef d δ βc θ j := gcJet_of_mem hδ h2 θ ((mem_gcP hδ).2 hj) hk
  have hO : 0 < gcO δ j := by
    have : (2 : ℝ) ≤ j := by exact_mod_cast hj2
    unfold gcO; apply mul_pos <;> linarith
  have hγk : gcGam d δ βc k = gcO δ j := hk
  have hk0 : k ≠ 0 := by
    rintro rfl
    have : gcGamma d δ 0 = gcO δ j := hk
    rw [gcGamma_zero hδ h2] at this; linarith
  have hratio := M.ratio_iso_tendsto_zero (fun _ _ _ => rfl) (k := k) (by rw [hγk]; exact hO)
    (gcGam_le hd hδ h2 hβd k)
  obtain ⟨hA, hS, hdA, hdS⟩ := gc_ests_at_truth hd hδ h2 hβd θ hj2 hj
  rw [← hθ0, ← hθk] at hA hS hdA hdS
  refine ⟨hk0, (M.gramSetup' M.basis_C2).diag_tendsto k, ?_, ?_⟩
  · have h := M.delta_pair hratio hdA.hasGradientAt (gcRangeEst_measurable j) hZa
    simp only [Fin.val_zero] at h
    rwa [hA] at h
  · have h := M.delta_pair hratio hdS.hasGradientAt (gcVarEst_measurable j) hZs
    simp only [Fin.val_zero] at h
    rwa [hS] at h

end GC

end Microergodic
