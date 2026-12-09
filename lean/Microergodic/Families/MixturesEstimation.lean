import Mathlib
import Microergodic.Families.MixturesAB
import Microergodic.Families.BracketBasis

/-!
# Corollary `cor:familiesfull` (2), estimation: Matérn mixtures with the bracket basis
(paper: appendix, `cor:familiesfull` item 2: "the estimation statements use the basis `⟨ω⟩^{-2β-γ_j}` of item 1 ...
Each jet coefficient of order `γ < d/2` (respectively `= d/2`) is estimable at rate `N^{-(d/2-γ)}` (respectively
`(log N)^{-1/2}`)".)

* `mix_rem_eq`: `f_θ - jet = ∑_l K_l R_{n_l}(β_l; α_l², |ω|²)` off the origin;
* `mix_symbol`: the symbol bound (`k ≤ 2` derivatives) of that remainder, order `2β + γ_{J+1}`;
* `mix_contModelPaper`: **`ContModelPaper`** for the mixture, the bracket basis `b_j = ⟨ω⟩^{-2β-γ_j}` (`T = I`, so
  `μ_j = c_j`, the merged jet coefficients `mixJet`), and the concrete continuous design;
* `cor_families_mixture_clt`: Theorem `thm:clt` for it (`√D_N(μ̂ - c) ⇒ N(0, c_0²κ_χG^{-1})`), with
  `D_{N,jj}/R_N^{d-2γ_j} → c_j > 0` for `γ_j < d/2` and `D_{N,jj}/log R_N → c > 0` for `γ_j = d/2`.
-/

open MeasureTheory GaussianLean Metric Finset Real Filter ProbabilityTheory
open scoped Topology

namespace Microergodic

set_option linter.unusedSectionVars false

variable {L d : ℕ} {ν : Fin (L + 1) → ℝ} (hν : ∀ l, 0 < ν l) (h0 : ∀ l, ν 0 ≤ ν l)
include hν h0

/-- The jet remainder of the mixture, off the origin. -/
lemma mix_rem_eq (θ : MixParam L) {ω : Freq d} (hω : ω ≠ 0) :
    (mixFam d ν).f θ ω - ∑ j : Fin ((mixFam d ν).J + 1),
        mixJet d ν θ j * ‖ω‖ ^ (-(2 * (mixFam d ν).β + (mixFam d ν).γ j)) =
      ∑ l, mixK d ν θ l * mwR (mixN d ν l) (ν l + d / 2) (θ.α l ^ 2) (0 + ‖ω‖ ^ 2) := by
  set β := ν 0 + (d : ℝ) / 2
  set n := mixN d ν
  set r := ‖ω‖
  have hr : 0 < r := norm_pos_iff.2 hω
  have hjet0 : ∑ j : Fin ((mixFam d ν).J + 1),
        mixJet d ν θ j * ‖ω‖ ^ (-(2 * (mixFam d ν).β + (mixFam d ν).γ j)) =
      (mixFam d ν).jetSum ((mixFam d ν).c θ) ω := by
    simp only [JetFamily.jetSum]
    rw [← Fin.sum_univ_eq_sum_range (fun j => (mixFam d ν).c θ j (dir ω) * ‖ω‖ ^ (-2 * (mixFam d ν).β -
      (mixFam d ν).γ j))]
    refine sum_congr rfl fun j _ => ?_
    simp only [mixFam]; ring_nf
  have hjet : (mixFam d ν).jetSum ((mixFam d ν).c θ) ω =
      ∑ p ∈ mixP d ν, mixCoef d ν θ p * r ^ (-2 * β - mixO ν p) := by
    simp only [JetFamily.jetSum]
    exact mix_regroup hν h0 (θ' := θ) (fun p => r ^ (-2 * β - mixO ν p)) (fun s => r ^ (-2 * β - s))
      (fun _ _ => rfl) _ (fun k => rfl)
  rw [hjet0, hjet, mixP, sum_sigma]
  show ∑ l, mixK d ν θ l * (θ.α l ^ 2 + ‖ω‖ ^ 2) ^ (-(ν l + d / 2)) - _ = _
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun l _ => ?_
  rw [mwR, zero_add, mul_sub, mul_sum]
  refine congrArg₂ (· - ·) rfl (sum_congr rfl fun j _ => ?_)
  have : r ^ (-2 * β - mixO ν ⟨l, j⟩) = (r ^ 2) ^ (-(ν l + d / 2) - (j : ℝ)) := by
    rw [← rpow_natCast, ← rpow_mul hr.le]; simp only [mixO, mixOrder, β]; push_cast; ring_nf
  rw [this, mixCoef]; ring

/-- `γ_{J+1} = mixGR`. -/
lemma mix_gammaR : (mixFam d ν).γ ((mixFam d ν).J + 1) = mixGR d ν := by
  rw [mixFam_J (d := d) hν h0]; simp only [mixFam]; rw [mixGamma_card (d := d) hν h0]

/-- **The symbol bound of the mixture's jet remainder** (`k ≤ 2`, `|ω| ≥ 1`). -/
lemma mix_symbol (θ : MixParam L) : ∃ C, ∀ k ≤ 2, ∀ ω : Freq d, 1 ≤ ‖ω‖ →
    ‖iteratedFDeriv ℝ k (fun ω => (mixFam d ν).f θ ω - ∑ j : Fin ((mixFam d ν).J + 1),
        mixJet d ν θ j * ‖ω‖ ^ (-(2 * (mixFam d ν).β + (mixFam d ν).γ j))) ω‖ ≤
      C * ‖ω‖ ^ (-(2 * (mixFam d ν).β + mixGR d ν) - k) := by
  set n := mixN d ν
  set s : Fin (L + 1) → ℝ := fun l => ν l + d / 2
  have hs : ∀ l, 0 ≤ s l := fun l => by have := hν l; simp only [s]; positivity
  set Fl : Fin (L + 1) → Freq d → ℝ := fun l ω => mwR (n l) (s l) (θ.α l ^ 2) (0 + ‖ω‖ ^ 2)
  refine ⟨∑ l, mixK d ν θ l * (3 * mwK (n l) (s l) (θ.α l ^ 2)), fun k hk ω hω => ?_⟩
  have hω0 : ω ≠ 0 := by intro h; rw [h, norm_zero] at hω; linarith
  have hev : (fun ω => (mixFam d ν).f θ ω - ∑ j : Fin ((mixFam d ν).J + 1),
        mixJet d ν θ j * ‖ω‖ ^ (-(2 * (mixFam d ν).β + (mixFam d ν).γ j))) =ᶠ[𝓝 ω]
      ∑ l, fun ω => mixK d ν θ l * Fl l ω := by
    filter_upwards [isOpen_ne.mem_nhds hω0] with ω' h'
    rw [mix_rem_eq hν h0 θ h', Finset.sum_apply]
  rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds]
  have hq : ContDiffAt ℝ k (fun ω : Freq d => 0 + ‖ω‖ ^ 2) ω :=
    contDiffAt_const.add (contDiff_norm_sq ℝ).contDiffAt
  have hq0 : (0 : ℝ) + ‖ω‖ ^ 2 ≠ 0 := by have := norm_pos_iff.2 hω0; positivity
  have hFc : ∀ l, ContDiffAt ℝ k (Fl l) ω := by
    intro l
    have hA : θ.α l ^ 2 + (0 + ‖ω‖ ^ 2) ≠ 0 := by have := θ.α_pos l; positivity
    simp only [Fl, mwR]
    exact ((contDiffAt_const.add hq).rpow_const_of_ne hA).sub
      (ContDiffAt.sum fun m _ => contDiffAt_const.mul (hq.rpow_const_of_ne hq0))
  rw [iteratedFDeriv_sum_apply (fun l _ => contDiffAt_const.mul (hFc l)), sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun l _ => ?_)
  have hK := mixK_pos (d := d) hν h0 θ l
  have e1 : iteratedFDeriv ℝ k (fun ω => mixK d ν θ l * Fl l ω) ω = mixK d ν θ l • iteratedFDeriv ℝ k (Fl l) ω :=
    by simpa only [smul_eq_mul] using iteratedFDeriv_const_smul_apply' (a := mixK d ν θ l) (hFc l)
  rw [e1, norm_smul, Real.norm_eq_abs, abs_of_pos hK, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hK.le
  have hb := mwR_symbol (V := Freq d) (n l) (s := s l) (S := s l) (A := θ.α l ^ 2) (B := 0) (R₀ := 1)
    (hs l) le_rfl le_rfl (by have := θ.α_pos l; positivity) le_rfl (by nlinarith [sq_nonneg (θ.α l)])
    (F := Fl l) (fun y _ => rfl) k hk ω hω
  refine hb.trans (mul_le_mul_of_nonneg_left ?_ (by have := mwK_nonneg (n l) (hs l) (θ.α l ^ 2); positivity))
  have hexp : -(2 * s l + 2 * (n l : ℝ)) ≤ -(2 * (mixFam d ν).β + mixGR d ν) := by
    have : mixGR d ν ≤ mixOrder (ν l) (ν 0) (n l) := inf'_le _ (mem_univ l)
    simp only [mixOrder] at this; simp only [mixFam, s]; linarith
  exact rpow_le_rpow_of_exponent_le hω (by linarith)

omit hν h0 in
/-- The exponents `γ_0, …, γ_J` of the mixture as a vector. -/
noncomputable def mixGam (d : ℕ) (ν : Fin (L + 1) → ℝ) : Fin ((mixFam d ν).J + 1) → ℝ :=
  fun j => (mixFam d ν).γ j

lemma mixGam_zero : mixGam d ν 0 = 0 := (mixFam_exponents hν h0).gamma_zero

lemma mixGam_mono : StrictMono (mixGam d ν) := by
  refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
  have := (mixFam_exponents (d := d) hν h0).gamma_lt i (by omega)
  simpa [mixGam, Fin.val_succ] using this

lemma mixGam_le (j : Fin ((mixFam d ν).J + 1)) : mixGam d ν j ≤ d / 2 := by
  have h1 := (mixGam_mono (d := d) hν h0).monotone (Fin.le_last j)
  have h2 := (mixFam_exponents (d := d) hν h0).gamma_J_le
  simp only [mixGam, Fin.val_last] at h1 ⊢
  linarith

lemma mixGam_nonneg (j : Fin ((mixFam d ν).J + 1)) : 0 ≤ mixGam d ν j := by
  rw [← mixGam_zero (d := d) hν h0]; exact (mixGam_mono hν h0).monotone (Fin.zero_le j)

lemma mixGR_gt' : (d : ℝ) / 2 < mixGR d ν := by
  have := (mixFam_exponents (d := d) hν h0).gamma_J1_gt
  rw [mix_gammaR hν h0] at this; linarith

lemma mix_f_contDiff (θ : MixParam L) : ContDiff ℝ 2 ((mixFam d ν).f θ) := by
  show ContDiff ℝ 2 fun ω : Freq d => ∑ l, mixK d ν θ l * (θ.α l ^ 2 + ‖ω‖ ^ 2) ^ (-(ν l + d / 2))
  refine ContDiff.sum fun l _ => contDiff_const.mul ((contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne
    fun ω => ?_)
  have := θ.α_pos l; positivity

lemma mix_c0_pos (hd : 0 < d) (θ : MixParam L) : 0 < mixJet d ν θ 0 := by
  obtain ⟨y, hy, -⟩ := exists_unit hd
  exact (mixFam_assumptionB_paper hν h0).c0_pos θ y (by simpa using hy)

/-- **The Matérn mixture satisfies `ContModelPaper`** with the bracket basis `b_j = ⟨ω⟩^{-2β-γ_j}`
(`T = I`, `μ_j = c_j` the merged jet coefficients), `e_j = 1`, `γ_{J+1} = mixGR`, and the concrete design. -/
theorem mix_contModelPaper (hd : 0 < d) (θ : MixParam L) :
    ContModelPaper (bDesign d (mixFam d ν).J (brkBasis (mixFam d ν).β (mixGam d ν))) ((mixFam d ν).f θ)
      (fun j => mixJet d ν θ j) (mDir (mixFam d ν).J) (mixFam d ν).β (mixGam d ν) (mixGR d ν) := by
  have hA := mixFam_assumptionA (d := d) hν h0
  have hβ : (d : ℝ) / 2 < (mixFam d ν).β := hA.beta_gt
  have hβ0 : 0 ≤ (mixFam d ν).β := le_trans (by positivity) hβ.le
  refine bDesign_contModelPaper hd (brkBasis_assC2 hd _ hβ0 (mixGam_zero hν h0) (mixGam_nonneg hν h0)) ?_
    (mixFam_even hν h0 θ) (ContDiffOn.differentiableOn (n := 2) (mix_f_contDiff hν h0 θ).contDiffOn (by norm_num))
    (by linarith) (mixGam_zero hν h0) (mixGam_mono hν h0)
    (mixGam_le hν h0) (mixGR_gt' hν h0)
  refine brkBasis_assAB hβ0 (mixGam_nonneg hν h0) (mixFam_measurable hν h0 θ) ?_ (mix_symbol hν h0 θ)
    (mix_c0_pos hν h0 hd θ)
  obtain ⟨c, C, hc, -, h⟩ := hA.bounds θ
  exact ⟨c, C, hc, fun ω => by simpa only [neg_mul] using h ω⟩

/-- **Corollary `cor:familiesfull` (2), estimation**: for the Matérn mixture with the bracket basis and the concrete
continuous design, Theorem `thm:clt` holds for the merged jet coefficients `c_j = μ_j`:
`√D_N(μ̂_N - c) ⇒ N(0, c_0²κ_χG^{-1})`, `G ≻ 0`; and each coefficient of order `γ_j < d/2` has
`D_{N,jj} ∼ c R_N^{d-2γ_j}` (rate `N^{-(d/2-γ_j)}`), while `γ_j = d/2` has `D_{N,jj} ∼ c log R_N` (rate
`(log N)^{-1/2}`), `c > 0`. -/
theorem cor_families_mixture_clt (hd : 0 < d) (θ : MixParam L)
    [IsFiniteMeasure (spectralMeasure volume ((mixFam d ν).f θ))]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → EuclideanSpace ℝ (Fin ((mixFam d ν).J + 1))}
    (hY : HasLaw Y (multivariateGaussian 0 ((mixJet d ν θ 0 ^ 2 *
      (bDesign d (mixFam d ν).J (brkBasis (mixFam d ν).β (mixGam d ν))).kappa) •
        (contG (mDir (d := d) (mixFam d ν).J) (mixGam d ν))⁻¹)) P') :
    (contG (mDir (d := d) (mixFam d ν).J) (mixGam d ν)).PosDef ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ)
        (sqrtD ((bDesign d (mixFam d ν).J (brkBasis (mixFam d ν).β (mixGam d ν))).K N)
          (bDesign d (mixFam d ν).J (brkBasis (mixFam d ν).β (mixGam d ν))).a)
        (WithLp.toLp 2 ((bDesign d (mixFam d ν).J (brkBasis (mixFam d ν).β (mixGam d ν))).est
            (spectralMeasure volume ((mixFam d ν).f θ)) N ω) - WithLp.toLp 2 (fun j : Fin ((mixFam d ν).J + 1) => mixJet d ν θ j)))
      atTop Y (fun _ => gaussianField (spectralMeasure volume ((mixFam d ν).f θ))) P' ∧
    (∀ j, mixGam d ν j < d / 2 → ∃ c > 0, Tendsto (fun N =>
      gramDiag ((bDesign d (mixFam d ν).J (brkBasis (mixFam d ν).β (mixGam d ν))).K N)
        (bDesign d (mixFam d ν).J (brkBasis (mixFam d ν).β (mixGam d ν))).a j /
        ((N : ℝ) + 1) ^ ((d : ℝ) - 2 * mixGam d ν j)) atTop (𝓝 c)) ∧
    (∀ j, mixGam d ν j = d / 2 → ∃ c > 0, Tendsto (fun N =>
      gramDiag ((bDesign d (mixFam d ν).J (brkBasis (mixFam d ν).β (mixGam d ν))).K N)
        (bDesign d (mixFam d ν).J (brkBasis (mixFam d ν).β (mixGam d ν))).a j /
        Real.log ((N : ℝ) + 1)) atTop (𝓝 c)) := by
  have M := mix_contModelPaper hν h0 hd θ
  have hv : 0 < volume.real (ball (0 : Freq d) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨h1, h2⟩ := thm_clt_full2 _ _ _ _ _ _ _ M hY
  refine ⟨h1, h2, fun j hj => ⟨_, ?_, M.gramDiag_iso_interior M.basis_C2 hj fun _ _ => rfl⟩,
    fun j hj => ⟨_, ?_, M.gramDiag_iso_boundary M.basis_C2 hj fun _ _ => rfl⟩⟩
  · have : 0 < (d : ℝ) - 2 * mixGam d ν j := by linarith
    simp only [bDesign]; positivity
  · simp only [bDesign]; positivity

end Microergodic
