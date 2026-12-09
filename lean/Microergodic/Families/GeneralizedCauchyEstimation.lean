import Mathlib
import Microergodic.Families.GeneralizedCauchyB1
import Microergodic.Families.BracketBasis
import Microergodic.Theorem3.AsymptoticNormality
import GaussianLean.CovarianceModels.GeneralizedCauchyDerivatives

/-!
# Corollary `cor:familiesfull` (1), estimation: generalized Cauchy with the bracket basis
(paper: appendix, `cor:familiesfull` item 1; Proposition `prop:gc`, (B2))

* `gc_rem_eq`: `f_θ - ∑_j c_j|ω|^{-2β-γ_j} = σ² Re[(2π)^{-d}K̂_1 - ∑_{j≤N} …]` (the bracket of `gce_expansion_deriv`).
* `gc_symbol`: **(B2)** — the symbol bound (`k ≤ 2` derivatives, `|ω| ≥ 1`) of the jet remainder, order
  `2β + γ_{J+1} = d + (N+1)δ`, for every `β_c > d` (no restriction `β_c > d + 2`).
* `gc_contModelPaper`: **`ContModelPaper`** for the generalized Cauchy family with the bracket basis
  `b_j = ⟨ω⟩^{-2β-γ_j}` (`T = I`, `μ_j = c_j = gcJet`), `e_j = 1`, and the concrete continuous design.
* `cor_families_gc_clt`: Theorem `thm:clt` for it, with the rates `R_N^{d-2γ_j}` / `log R_N`.
-/

open MeasureTheory GaussianLean Metric Finset Real Filter ProbabilityTheory
open scoped Topology

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d : ℕ} {δ βc : ℝ} (hd : 0 < d) (hδ : 0 < δ) (h2 : δ < 2) (hβd : (d : ℝ) < βc)
include hd hδ h2 hβd

/-- **The jet remainder of the generalized Cauchy density as the real part of the (B1) bracket.** -/
lemma gc_rem_eq (θ : GCParam) (ω : Freq d) :
    gcF d δ βc θ ω - ∑ j : Fin ((gcFam d δ βc).J + 1),
        gcJet d δ βc θ j * ‖ω‖ ^ (-(2 * (gcFam d δ βc).β + (gcFam d δ βc).γ j)) =
      θ.1.1 * (gceG (V := Freq d) θ.2.1 δ βc (gcN d δ) ω).re := by
  have hjet0 : ∑ j : Fin ((gcFam d δ βc).J + 1),
        gcJet d δ βc θ j * ‖ω‖ ^ (-(2 * (gcFam d δ βc).β + (gcFam d δ βc).γ j)) =
      (gcFam d δ βc).jetSum ((gcFam d δ βc).c θ) ω := by
    simp only [JetFamily.jetSum]
    rw [← Fin.sum_univ_eq_sum_range (fun j => (gcFam d δ βc).c θ j (dir ω) * ‖ω‖ ^ (-2 * (gcFam d δ βc).β -
      (gcFam d δ βc).γ j))]
    refine sum_congr rfl fun j _ => ?_
    simp only [gcFam]; ring_nf
  rw [hjet0, gcE_jetSum hd hδ h2]
  have hK : (fun x => ((gcK d δ βc θ x : ℝ) : ℂ)) =
      fun x => (θ.1.1 : ℂ) * (((1 + (‖x‖ / θ.2.1) ^ δ) ^ (-(βc / δ)) : ℝ) : ℂ) := by
    funext x; simp [gcK]
  unfold gcF
  rw [hK, paperFT_const_mul']
  simp only [gceG, gcE_dimR, Complex.sub_re, Complex.re_sum, Complex.ofReal_re,
    Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero]
  simp only [gcCoef, gcJetMap, cds, cPow]
  rw [mul_sub, mul_sum]
  congr 1
  · ring
  · exact sum_congr rfl fun j _ => by ring

lemma gc_G_props (θ : GCParam) :
    (∀ w : Freq d, 1 ≤ ‖w‖ → ContDiffAt ℝ 2 (gceG θ.2.1 δ βc (gcN d δ)) w) ∧
    ∃ C, ∀ k ≤ 2, ∀ w : Freq d, 1 ≤ ‖w‖ →
      ‖iteratedFDeriv ℝ k (gceG θ.2.1 δ βc (gcN d δ)) w‖ ≤ C * ‖w‖ ^ (-((d : ℝ) + (gcN d δ + 1) * δ) - k) := by
  have hfr : 0 < Module.finrank ℝ (Freq d) := by simpa using hd
  have := gce_expansion_deriv (V := Freq d) hfr θ.2.2 hδ (by rw [gcE_dimR]; exact hβd) (gcN d δ)
  simpa only [gcE_dimR] using this

/-- **(B2) for the generalized Cauchy family**: the symbol bound (`k ≤ 2`) of the jet remainder. -/
theorem gc_symbol (θ : GCParam) : ∃ C, ∀ k ≤ 2, ∀ ω : Freq d, 1 ≤ ‖ω‖ →
    ‖iteratedFDeriv ℝ k (fun ω => gcF d δ βc θ ω - ∑ j : Fin ((gcFam d δ βc).J + 1),
        gcJet d δ βc θ j * ‖ω‖ ^ (-(2 * (gcFam d δ βc).β + (gcFam d δ βc).γ j))) ω‖ ≤
      C * ‖ω‖ ^ (-(2 * (gcFam d δ βc).β + gcN d δ * δ) - k) := by
  obtain ⟨hc, C, hC⟩ := gc_G_props hd hδ h2 hβd θ
  refine ⟨θ.1.1 * C, fun k hk ω hω => ?_⟩
  have he : (fun ω => gcF d δ βc θ ω - ∑ j : Fin ((gcFam d δ βc).J + 1),
        gcJet d δ βc θ j * ‖ω‖ ^ (-(2 * (gcFam d δ βc).β + (gcFam d δ βc).γ j))) =
      fun ω => θ.1.1 * (Complex.reCLM ∘ gceG (V := Freq d) θ.2.1 δ βc (gcN d δ)) ω :=
    funext fun ω => gc_rem_eq hd hδ h2 hβd θ ω
  have hca : ContDiffAt ℝ k (Complex.reCLM ∘ gceG (V := Freq d) θ.2.1 δ βc (gcN d δ)) ω :=
    (Complex.reCLM.contDiff.contDiffAt.comp ω (hc ω hω)).of_le (by exact_mod_cast hk)
  have e1 := iteratedFDeriv_const_smul_apply' (a := θ.1.1) hca
  simp only [smul_eq_mul] at e1
  rw [he, e1, norm_smul, Real.norm_eq_abs, abs_of_pos θ.1.2, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ θ.1.2.le
  refine (Complex.reCLM.norm_iteratedFDeriv_comp_left ((hc ω hω).of_le (by exact_mod_cast hk)) le_rfl).trans ?_
  rw [Complex.reCLM_norm, one_mul]
  refine (hC k hk ω hω).trans (le_of_eq ?_)
  congr 2; simp only [gcFam]; ring

lemma gc_f_contDiffOn (θ : GCParam) :
    ContDiffOn ℝ 2 ((gcFam d δ βc).f θ) {ω : Freq d | 1 < ‖ω‖} := by
  obtain ⟨hc, -⟩ := gc_G_props hd hδ h2 hβd θ
  intro ω hω
  have hω' : 1 < ‖ω‖ := hω
  have hω0 : ω ≠ 0 := fun h => by rw [h, norm_zero] at hω'; linarith
  have he : (gcFam d δ βc).f θ = fun ω => θ.1.1 * (Complex.reCLM ∘ gceG (V := Freq d) θ.2.1 δ βc (gcN d δ)) ω +
      ∑ j : Fin ((gcFam d δ βc).J + 1),
        gcJet d δ βc θ j * ‖ω‖ ^ (-(2 * (gcFam d δ βc).β + (gcFam d δ βc).γ j)) := by
    funext ω
    have := gc_rem_eq hd hδ h2 hβd θ ω
    simp only [Function.comp_apply, Complex.reCLM_apply]
    show gcF d δ βc θ ω = _
    linarith
  rw [he]
  refine ContDiffAt.contDiffWithinAt ?_
  exact (contDiffAt_const.mul (Complex.reCLM.contDiff.contDiffAt.comp ω (hc ω hω'.le))).add
    (ContDiffAt.sum fun j _ => contDiffAt_const.mul
      ((contDiffAt_norm ℝ hω0).rpow_const_of_ne (norm_ne_zero_iff.2 hω0)))

omit hd hδ h2 hβd in
/-- The exponents `γ_0, …, γ_J` of the generalized Cauchy family as a vector. -/
noncomputable def gcGam (d : ℕ) (δ βc : ℝ) : Fin ((gcFam d δ βc).J + 1) → ℝ :=
  fun j => (gcFam d δ βc).γ j

lemma gcGam_zero : gcGam d δ βc 0 = 0 := (gcFam_exponents (βc := βc) hδ h2).gamma_zero

lemma gcGam_mono : StrictMono (gcGam d δ βc) := by
  refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
  have := (gcFam_exponents (d := d) (βc := βc) hδ h2).gamma_lt i (by omega)
  simpa [gcGam, Fin.val_succ] using this

lemma gcGam_le (j : Fin ((gcFam d δ βc).J + 1)) : gcGam d δ βc j ≤ d / 2 := by
  have h1 := (gcGam_mono hd hδ h2 hβd).monotone (Fin.le_last j)
  have h2' := (gcFam_exponents (d := d) (βc := βc) hδ h2).gamma_J_le
  simp only [gcGam, Fin.val_last] at h1 ⊢
  linarith

lemma gcGam_nonneg (j : Fin ((gcFam d δ βc).J + 1)) : 0 ≤ gcGam d δ βc j := by
  rw [← gcGam_zero hd hδ h2 hβd]; exact (gcGam_mono hd hδ h2 hβd).monotone (Fin.zero_le j)

lemma gcGR_gt : (d : ℝ) / 2 < gcN d δ * δ := by
  have := gcN_gt (d := d) hδ; linarith

/-- **The generalized Cauchy family satisfies `ContModelPaper`** with the bracket basis
`b_j = ⟨ω⟩^{-2β-γ_j}` (`T = I`, `μ_j = c_j = gcJet`), `e_j = 1`, `γ_{J+1} = Nδ`, and the concrete design. -/
theorem gc_contModelPaper (θ : GCParam) :
    ContModelPaper (bDesign d (gcFam d δ βc).J (brkBasis (gcFam d δ βc).β (gcGam d δ βc))) (gcF d δ βc θ)
      (fun j => gcJet d δ βc θ j) (mDir (gcFam d δ βc).J) (gcFam d δ βc).β (gcGam d δ βc)
      (gcN d δ * δ) := by
  have hA := gcFam_assumptionA hd hδ h2 hβd (gcPos hδ h2 hβd) (gcB1 hd hδ h2 hβd)
  have hβ : (d : ℝ) / 2 < (gcFam d δ βc).β := hA.beta_gt
  have hβ0 : 0 ≤ (gcFam d δ βc).β := le_trans (by positivity) hβ.le
  refine bDesign_contModelPaper hd (brkBasis_assC2 hd _ hβ0 (gcGam_zero hd hδ h2 hβd)
    (gcGam_nonneg hd hδ h2 hβd)) ?_ (gcFam_even hd hδ h2 hβd θ)
    ((gc_f_contDiffOn hd hδ h2 hβd θ).differentiableOn (by norm_num)) (by linarith) (gcGam_zero hd hδ h2 hβd)
    (gcGam_mono hd hδ h2 hβd) (gcGam_le hd hδ h2 hβd) (gcGR_gt hd hδ h2 hβd)
  refine brkBasis_assAB hβ0 (gcGam_nonneg hd hδ h2 hβd) (gcFam_measurable hd hδ h2 hβd θ) ?_
    (gc_symbol hd hδ h2 hβd θ) (gcFam_c0_pos hδ h2 hd (gcβc_pos hd hδ h2 hβd) θ)
  obtain ⟨c, C, hc, -, h⟩ := hA.bounds θ
  exact ⟨c, C, hc, fun ω => by have := h ω; simp only [neg_mul] at this; exact this⟩

/-- **Corollary `cor:familiesfull` (1), estimation**: for the generalized Cauchy family with the bracket basis
and the concrete continuous design, Theorem `thm:clt` holds for the jet coefficients `c_j = μ_j`:
`√D_N(μ̂_N - c) ⇒ N(0, c_0²κ_χG^{-1})`, `G ≻ 0`; each coefficient of order `γ_j < d/2` has
`D_{N,jj} ∼ c R_N^{d-2γ_j}`, and `γ_j = d/2` has `D_{N,jj} ∼ c log R_N`, `c > 0`. -/
theorem cor_families_gc_clt (θ : GCParam) [IsFiniteMeasure (spectralMeasure volume (gcF d δ βc θ))]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → EuclideanSpace ℝ (Fin ((gcFam d δ βc).J + 1))}
    (hY : HasLaw Y (multivariateGaussian 0 ((gcJet d δ βc θ 0 ^ 2 *
      (bDesign d (gcFam d δ βc).J (brkBasis (gcFam d δ βc).β (gcGam d δ βc))).kappa) •
        (contG (mDir (d := d) (gcFam d δ βc).J) (gcGam d δ βc))⁻¹)) P') :
    (contG (mDir (d := d) (gcFam d δ βc).J) (gcGam d δ βc)).PosDef ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ)
        (sqrtD ((bDesign d (gcFam d δ βc).J (brkBasis (gcFam d δ βc).β (gcGam d δ βc))).K N)
          (bDesign d (gcFam d δ βc).J (brkBasis (gcFam d δ βc).β (gcGam d δ βc))).a)
        (WithLp.toLp 2 ((bDesign d (gcFam d δ βc).J (brkBasis (gcFam d δ βc).β (gcGam d δ βc))).est
            (spectralMeasure volume (gcF d δ βc θ)) N ω) -
          WithLp.toLp 2 (fun j : Fin ((gcFam d δ βc).J + 1) => gcJet d δ βc θ j)))
      atTop Y (fun _ => gaussianField (spectralMeasure volume (gcF d δ βc θ))) P' ∧
    (∀ j, gcGam d δ βc j < d / 2 → ∃ c > 0, Tendsto (fun N =>
      gramDiag ((bDesign d (gcFam d δ βc).J (brkBasis (gcFam d δ βc).β (gcGam d δ βc))).K N)
        (bDesign d (gcFam d δ βc).J (brkBasis (gcFam d δ βc).β (gcGam d δ βc))).a j /
        ((N : ℝ) + 1) ^ ((d : ℝ) - 2 * gcGam d δ βc j)) atTop (𝓝 c)) ∧
    (∀ j, gcGam d δ βc j = d / 2 → ∃ c > 0, Tendsto (fun N =>
      gramDiag ((bDesign d (gcFam d δ βc).J (brkBasis (gcFam d δ βc).β (gcGam d δ βc))).K N)
        (bDesign d (gcFam d δ βc).J (brkBasis (gcFam d δ βc).β (gcGam d δ βc))).a j /
        Real.log ((N : ℝ) + 1)) atTop (𝓝 c)) := by
  have M := gc_contModelPaper hd hδ h2 hβd θ
  obtain ⟨h1, h2'⟩ := thm_clt_full2 _ _ _ _ _ _ _ M hY
  refine ⟨h1, h2', fun j hj => ⟨_, ?_, M.gramDiag_iso_interior M.basis_C2 hj fun _ _ => rfl⟩,
    fun j hj => ⟨_, ?_, M.gramDiag_iso_boundary M.basis_C2 hj fun _ _ => rfl⟩⟩
  · have : 0 < (d : ℝ) - 2 * gcGam d δ βc j := by linarith
    have hv : 0 < volume.real (ball (0 : Freq d) 1) :=
      ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
    simp only [bDesign]; positivity
  · have hv : 0 < volume.real (ball (0 : Freq d) 1) :=
      ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    simp only [bDesign]; positivity

end Microergodic
