import Mathlib
import Microergodic.Grid.Theorem5a
import Microergodic.Grid.LambdaGradient
import Microergodic.Grid.OneStepFacts

/-!
# Theorem `thm:grid` with `h ≤ h₀` only, and Theorem `thm:grid`(b) for a general pilot
(paper: Theorem `thm:grid` ("the proofs use `h ≤ h₀`"), (b) ("a pilot with
`β̃ - β = o_P(h^{d/4}{log(1/h)}^{-3/2})`"); Section S4)

**Grid hitting (`h ≤ h₀`).** `GridDesignPaper.chi_hit` asks that `h_N ℤ^d` meets `{χ ≠ 0}` for *every* `N`.
Here the paper's design `GridDesignPaperW` only asks `χ ≢ 0` (`chi_ne`); `GridDesignPaperW.eventually_hit`
derives the hitting for all large `N` from `χ ≢ 0`, continuity of `χ` and `h_N → 0`. The time shift
`GridDesign.shift D N₀` (`h'_N = h_{N+N₀}`, …) of such a design is a `GridDesignPaper` (`GridDesignPaperW.shift`), and
convergence in distribution is insensitive to the shift (`tendstoInDistribution_of_shift`), so every grid theorem
transfers to the weak models `GridModelPaperC2W`, `GridModelDW` (which are `GridModelPaperC2`/`GridModelD` with
`GridDesignPaperW` in place of `GridDesignPaper`):

* `thm_grid_a_W`: Theorem `thm:grid`(a);
* `thm_grid_b_paper_W`: Theorem `thm:grid`(b), gridded ratio pilot, paper normalization;
* `thm_grid_b_pilot`, `thm_grid_b_pilot_W`: **Theorem `thm:grid`(b) for any pilot** `β̃_N` (an a.e.-measurable
  statistic of the gridded data) with `β̃ - β = o_P(h^{d/4}{log(1/h)}^{-3/2})` (`gridRate`), paper normalization;
  the gridded counterpart of `thm_unknownbeta_pilot`, through the reduction `grid_prop_onestep`.
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean Metric
open scoped Real Topology

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d J : ℕ}

/-! ### Shifts -/

/-- `D` with the time index shifted by `N₀`. -/
def GridDesign.shift (D : GridDesign d J) (N₀ : ℕ) : GridDesign d J :=
  { D with h := fun N => D.h (N + N₀), n := fun N => D.n (N + N₀), pts := fun N => D.pts (N + N₀) }

/-- Convergence in distribution only depends on the tail. -/
theorem tendstoInDistribution_of_shift {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)] {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : ∀ N, Ω N → E} {Z : Ω' → E} (k : ℕ) (hX : ∀ N, AEMeasurable (X N) (P N))
    (h : TendstoInDistribution (fun N => X (N + k)) atTop Z (fun N => P (N + k)) P') :
    TendstoInDistribution X atTop Z P P' where
  forall_aemeasurable := hX
  aemeasurable_limit := h.aemeasurable_limit
  tendsto := (tendsto_add_atTop_iff_nat (f := fun n => ((P n).map (X n)).toProbabilityMeasure) k).1 h.tendsto

/-! ### The paper's grid design: `χ ≢ 0` instead of grid hitting -/

/-- **The paper's grid design** (`GridDesignPaper` with `χ ≢ 0` in place of `chi_hit`). -/
structure GridDesignPaperW (D : GridDesign d J) : Prop where
  L_pos : 0 < D.L
  K0_pos : 0 < D.K₀
  c_pos : 0 < D.c
  c_lt_one : D.c < 1
  h_pos : ∀ N, 0 < D.h N
  h_tendsto : Tendsto D.h atTop (𝓝 0)
  chi_smooth : ContDiff ℝ (⊤ : ℕ∞) D.χ
  chi_compact : HasCompactSupport D.χ
  chi_cube : ∃ a : Freq d, tsupport D.χ ⊆ {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + D.L}
  pts_inj : ∀ N, Function.Injective (D.pts N)
  pts_cover : ∀ N (m : Fin d → ℤ), D.χ (gridPt (D.h N) m) ≠ 0 → ∃ i, D.pts N i = m
  /-- `χ ≢ 0` -/
  chi_ne : ∃ x, D.χ x ≠ 0

/-- A grid of spacing `h ≤ δ` has a point within `√d·δ/2` of any `x`. -/
lemma exists_gridPt_near (x : Freq d) {h : ℝ} (hh : 0 < h) :
    ∃ m : Fin d → ℤ, dist (gridPt h m) x ≤ Real.sqrt d * (h / 2) := by
  refine ⟨fun i => round (x i / h), ?_⟩
  rw [EuclideanSpace.dist_eq]
  have hi : ∀ i, dist (gridPt h (fun i => round (x i / h)) i) (x i) ^ 2 ≤ (h / 2) ^ 2 := by
    intro i
    simp only [gridPt, latticePt_apply, Real.dist_eq]
    have h1 := abs_sub_round (x i / h)
    have : |h * (round (x i / h) : ℝ) - x i| ≤ h / 2 := by
      have e : h * (round (x i / h) : ℝ) - x i = -(h * (x i / h - round (x i / h))) := by
        field_simp; ring
      rw [e, abs_neg, abs_mul, abs_of_pos hh]
      nlinarith
    rw [← sq_abs, abs_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  calc Real.sqrt (∑ i, dist (gridPt h (fun i => round (x i / h)) i) (x i) ^ 2)
      ≤ Real.sqrt (∑ _i : Fin d, (h / 2) ^ 2) := Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => hi i)
    _ = Real.sqrt d * (h / 2) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
        Real.sqrt_sq (by linarith)]

namespace GridDesignPaperW

variable {D : GridDesign d J} (P : GridDesignPaperW D)
include P

/-- **The grid meets `{χ ≠ 0}` for all small `h`** (the paper's `h ≤ h₀`). -/
theorem eventually_hit : ∀ᶠ N in atTop, ∃ m : Fin d → ℤ, D.χ (gridPt (D.h N) m) ≠ 0 := by
  obtain ⟨x, hx⟩ := P.chi_ne
  have hopen : IsOpen {y | D.χ y ≠ 0} := isOpen_ne_fun P.chi_smooth.continuous continuous_const
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen x hx
  have hδ : 0 < r / (Real.sqrt d + 1) := div_pos hr (by positivity)
  filter_upwards [P.h_tendsto.eventually (gt_mem_nhds hδ)] with N hN
  obtain ⟨m, hm⟩ := exists_gridPt_near x (P.h_pos N)
  refine ⟨m, hball ?_⟩
  rw [Metric.mem_ball]
  have hs := Real.sqrt_nonneg (d : ℝ)
  have hh := P.h_pos N
  have : Real.sqrt d * (D.h N / 2) < r := by
    rw [lt_div_iff₀ (by positivity)] at hN
    nlinarith
  linarith

/-- The shifted design is a `GridDesignPaper` once the grid meets `{χ ≠ 0}` from `N₀` on. -/
theorem shift {N₀ : ℕ} (hN₀ : ∀ N ≥ N₀, ∃ m : Fin d → ℤ, D.χ (gridPt (D.h N) m) ≠ 0) :
    GridDesignPaper (D.shift N₀) where
  L_pos := P.L_pos
  K0_pos := P.K0_pos
  c_pos := P.c_pos
  c_lt_one := P.c_lt_one
  h_pos N := P.h_pos (N + N₀)
  h_tendsto := (tendsto_add_atTop_iff_nat (f := D.h) N₀).2 P.h_tendsto
  chi_smooth := P.chi_smooth
  chi_compact := P.chi_compact
  chi_cube := P.chi_cube
  pts_inj N := P.pts_inj (N + N₀)
  pts_cover N := P.pts_cover (N + N₀)
  chi_hit N := hN₀ (N + N₀) (Nat.le_add_left _ _)

/-- Some shift is a `GridDesignPaper`. -/
theorem exists_shift : ∃ N₀, GridDesignPaper (D.shift N₀) := by
  obtain ⟨N₀, h⟩ := eventually_atTop.1 P.eventually_hit
  exact ⟨N₀, P.shift h⟩

end GridDesignPaperW

/-- `GridDesignPaper` implies the paper's design. -/
theorem GridDesignPaper.toW {D : GridDesign d J} (P : GridDesignPaper D) : GridDesignPaperW D where
  L_pos := P.L_pos
  K0_pos := P.K0_pos
  c_pos := P.c_pos
  c_lt_one := P.c_lt_one
  h_pos := P.h_pos
  h_tendsto := P.h_tendsto
  chi_smooth := P.chi_smooth
  chi_compact := P.chi_compact
  chi_cube := P.chi_cube
  pts_inj := P.pts_inj
  pts_cover := P.pts_cover
  chi_ne := by obtain ⟨m, hm⟩ := P.chi_hit 0; exact ⟨_, hm⟩

/-! ### The weak models -/

/-- **The paper's model for Theorem `thm:grid`(a)**: `GridModelPaperC2` with the design `GridDesignPaperW`. -/
structure GridModelPaperC2W (D : GridDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (e : Fin (J + 1) → Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ) : Prop where
  design : GridDesignPaperW D
  basis : AssC D.b e β γ γR
  density : AssAB f D.b μ β γR
  d_pos : 0 < d
  two_beta : (d : ℝ) < 2 * β
  gamma_zero : γ 0 = 0
  gamma_mono : StrictMono γ
  gamma_le : ∀ j, γ j ≤ d / 2
  gammaR : (d : ℝ) / 2 < γR
  basis_C2 : AssC2 D.b e β γ γR
  f_C2 : ContDiffOn ℝ 2 f {ω : Freq d | 1 < ‖ω‖}

/-- **The paper's model for Theorem `thm:grid`(b)**: `GridModelD` with the design `GridDesignPaperW`. -/
structure GridModelDW (D : GridDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ) (𝓑 : Set ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ) : Prop where
  model : GridModelPaperC2W D f μ (eF β) β γ γR
  assD : AssD bF eF ℓ 𝓑 β γ γR
  compat : bF β = D.b

/-- The strong model gives the weak one. -/
theorem GridModelPaperC2.toW {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ}
    {e : Fin (J + 1) → Freq d → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : GridModelPaperC2 D f μ e β γ γR) :
    GridModelPaperC2W D f μ e β γ γR :=
  ⟨M.design.toW, M.basis, M.density, M.d_pos, M.two_beta, M.gamma_zero, M.gamma_mono, M.gamma_le, M.gammaR,
    M.basis_C2, M.f_C2⟩

theorem GridModelD.toW {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ}
    {bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {𝓑 : Set ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}
    (M : GridModelD D f μ bF eF ℓ 𝓑 β γ γR) : GridModelDW D f μ bF eF ℓ 𝓑 β γ γR :=
  ⟨M.model.toW, M.assD, M.compat⟩

/-- Some shift of a weak model is a model. -/
theorem GridModelPaperC2W.exists_shift {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ}
    {e : Fin (J + 1) → Freq d → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : GridModelPaperC2W D f μ e β γ γR) :
    ∃ N₀, GridModelPaperC2 (D.shift N₀) f μ e β γ γR := by
  obtain ⟨N₀, hP⟩ := M.design.exists_shift
  exact ⟨N₀, ⟨⟨hP, M.basis, M.density, M.d_pos, M.two_beta, M.gamma_zero, M.gamma_mono, M.gamma_le, M.gammaR⟩,
    M.basis_C2, M.f_C2⟩⟩

theorem GridModelDW.exists_shift {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ}
    {bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {𝓑 : Set ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}
    (M : GridModelDW D f μ bF eF ℓ 𝓑 β γ γR) : ∃ N₀, GridModelD (D.shift N₀) f μ bF eF ℓ 𝓑 β γ γR := by
  obtain ⟨N₀, hM⟩ := M.model.exists_shift
  exact ⟨N₀, ⟨hM, M.assD, M.compat⟩⟩

/-! ### Measurability at every `N` -/

lemma GridDesign.continuous_est (D : GridDesign d J) (N : ℕ) : Continuous (D.est N) :=
  continuous_lsPgram _ _ _ _

/-- `β' ↦ B^h_j(k; β')` is measurable at every `N` (only Assumption `ass:D` and `MeasOffB` are used). -/
theorem GridModelD.measurable_Bb_any {D D' : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ}
    {bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {𝓑 : Set ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}
    (M : GridModelD D' f μ bF eF ℓ 𝓑 β γ γR) (hoff : MeasOffB bF 𝓑) (N : ℕ) (j : Fin (J + 1))
    (k : Fin d → ℤ) : Measurable fun b => D.Bb bF b N j k := by
  unfold GridDesign.Bb gridB coefCov gridCov
  refine Complex.measurable_re.comp (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun i' _ => ?_)
  exact measurable_const.mul (Complex.measurable_ofReal.comp (M.measurable_specCov hoff j _))

/-- **The gridded one-step estimator is a random variable** for an a.e.-measurable pilot. -/
theorem GridDesign.aemeasurable_oneStep' (D : GridDesign d J) (bF : ℝ → Fin (J + 1) → Freq d → ℝ)
    (hB : ∀ N j k, Measurable fun b => D.Bb bF b N j k) {βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ}
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    {ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N))} (hξ : ∀ N, AEMeasurable (ξ N) (P N))
    (hβt : ∀ N, AEMeasurable (fun ω => βt N (ξ N ω).ofLp) (P N)) (N : ℕ) :
    AEMeasurable (fun ω => WithLp.toLp 2 (D.oneStep bF βt N (ξ N ω).ofLp) :
      Ω N → EuclideanSpace ℝ (Fin (J + 2))) (P N) := by
  have hy : AEMeasurable (fun ω => (ξ N ω).ofLp) (P N) :=
    (PiLp.continuous_ofLp 2 _).measurable.comp_aemeasurable (hξ N)
  have hb := hβt N
  have hBb : ∀ j k, AEMeasurable (fun ω => D.Bb bF (βt N (ξ N ω).ofLp) N j k) (P N) := fun j k =>
    (hB N j k).comp_aemeasurable hb
  have hdB : ∀ j k, AEMeasurable (fun ω => D.dBb bF (βt N (ξ N ω).ofLp) N j k) (P N) := fun j k =>
    (measurable_deriv _).comp_aemeasurable hb
  have hab : ∀ k i, AEMeasurable (fun ω => D.ab bF (βt N (ξ N ω).ofLp) N k i) (P N) := fun k i =>
    (hBb i k).div (hBb 0 k)
  have hX : ∀ k, AEMeasurable (fun ω => Complex.normSq (coefVal (D.w N k) (ξ N ω).ofLp)) (P N) := fun k =>
    (measurable_normSq_coefVal _).comp_aemeasurable hy
  have hmu : ∀ i, AEMeasurable (fun ω => D.muAt bF (βt N (ξ N ω).ofLp) N (ξ N ω).ofLp i) (P N) := by
    intro i
    unfold GridDesign.muAt lsPgram
    exact aemeasurable_lsq (D.K N) (fun k _ i => hab k i) (fun k _ => (hX k).div (hBb 0 k)) i
  have hg : ∀ k i, AEMeasurable (fun ω => D.gradM bF (βt N (ξ N ω).ofLp) N
      (D.muAt bF (βt N (ξ N ω).ofLp) N (ξ N ω).ofLp) k i) (P N) := by
    intro k i
    unfold GridDesign.gradM
    refine aemeasurable_snoc (fun i => hab k i) ?_ i
    exact Finset.aemeasurable_fun_sum _ fun j _ => ((hmu j).mul (hdB j k)).div (hBb 0 k)
  refine (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (AEMeasurable.of_eval fun i => ?_)
  unfold GridDesign.oneStep
  simp only [Pi.add_apply]
  refine (aemeasurable_snoc hmu hb i).add ?_
  refine aemeasurable_lsq (D.K N) (fun k _ i => hg k i) (fun k _ => ?_) i
  refine ((hX k).div (hBb 0 k)).sub ?_
  simp only [dotProduct]
  exact Finset.aemeasurable_fun_sum _ fun j _ => (hab k j).mul (hmu j)

lemma GridDesign.aemeasurable_errE (D : GridDesign d J) (bF : ℝ → Fin (J + 1) → Freq d → ℝ)
    (hB : ∀ N j k, Measurable fun b => D.Bb bF b N j k) {βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ} (β : ℝ)
    (μ : Fin (J + 1) → ℝ) {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    {ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N))} (hξ : ∀ N, AEMeasurable (ξ N) (P N))
    (hβt : ∀ N, AEMeasurable (fun ω => βt N (ξ N ω).ofLp) (P N)) (N : ℕ) :
    AEMeasurable (fun ω => (WithLp.toLp 2 (D.errE bF βt β μ N (ξ N ω).ofLp) :
      EuclideanSpace ℝ (Fin (J + 2)))) (P N) :=
  ((continuous_errE_of β μ (Real.log (D.R N))).measurable.comp_aemeasurable
    (D.aemeasurable_oneStep' bF hB hξ hβt N)).congr (Eventually.of_forall fun ω => by
    simp only [Function.comp_apply, GridDesign.errE, GridDesign.muHatC, GridDesign.muHat, GridDesign.betaHat])

/-! ### Theorem `thm:grid`(b) for a general pilot -/

/-- **Theorem `thm:grid`(b) for any pilot** with `β̃ - β = o_P(h^{d/4}{log(1/h)}^{-3/2})`, paper normalization:
`G_{e,c} ≻ 0` and `D^{e1/2}_N(μ̂^c_0 - μ_0, μ̂_1 - μ_1, …, μ̂_J - μ_J, β̂ - β) ⇒ N(0, μ₀²κ_χG_{e,c}⁻¹)`, with `D^e_N`
the diagonal of the Gram matrix of `(a^h_0, …, a^h_J, λ_N)`, `λ_N(k) = -μ_0{2log(|k|/N) - L_c(hk)}`. -/
theorem thm_grid_b_pilot (D : GridDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ) (𝓑 : Set ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ)
    (M : GridModelD D f μ bF eF ℓ 𝓑 β γ γR) (hoff : MeasOffB bF 𝓑)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N))
    (βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ) (hβt : ∀ N, AEMeasurable (fun ω => βt N (ξ N ω).ofLp) (P N))
    (hpil : IsLittleOP P atTop (fun N ω => βt N (ξ N ω).ofLp - β) (fun N => gridRate d (D.h N)))
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 2))}
    (hY : HasLaw Y (multivariateGaussian 0
      ((μ 0 ^ 2 * kappaChi D.χ D.L) • (gridGe (eF β) β γ (ℓ β 0) D.c)⁻¹)) P') :
    (gridGe (eF β) β γ (ℓ β 0) D.c).PosDef ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.aE (D.lamP (eF β 0) (ℓ β 0) β (μ 0)) N))
        (WithLp.toLp 2 (D.errE bF βt β μ N (ξ N ω).ofLp)))
      atTop Y P P' := by
  have Λ := M.gridLambdaFacts_of (M.gridLambda0_of M.gridLamGrad)
  have X := M.gridExtRegressorCore Λ
  have C := M.oneStepCoreM ξ hξ Λ hpil
  have hB : ∀ N j k, Measurable fun b => D.Bb bF b N j k := M.measurable_Bb_any hoff
  have hξm : ∀ N, AEMeasurable (ξ N) (P N) := fun N => (hξ N).aemeasurable
  -- `GridOneStepFacts`, as in `GridModelD.gridOneStepFacts`, with an a.e.-measurable pilot
  set Se := (μ 0 ^ 2 * kappaChi D.χ D.L) • (gridGe (eF β) β γ (ℓ β 0) D.c)⁻¹
  obtain ⟨hpos, hclt⟩ := thm_grid_clt_ext D f μ (eF β) β γ γR M.model (D.lamC bF β μ) _ X ξ hξ
    (Y := id) (HasLaw.id (μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin (J + 2))) Se))
  have hvO := GaussianLean.TendstoInDistribution.isBigOP_one hclt
  have hlin := C.lin.linearization X.normGram_tendsto hpos hvO
  have F : GridOneStepFacts D bF βt β μ P ξ :=
    { linearization := hlin
      recenter := M.recenter_of_linearization Λ hlin hvO C.mu0
      measurable := D.aemeasurable_oneStep' bF hB hξm hβt }
  obtain ⟨hG, h⟩ := grid_prop_onestep D f μ (eF β) β γ γR M.model bF _ X βt ξ hξ F hY
  obtain ⟨hr, hp⟩ := M.gramDiag_lamC_div_lamP Λ
  exact ⟨hG, tendstoInDistribution_sqrtD_last (fun N k i => by simp [GridDesign.aE]) hr hp
    (D.aemeasurable_errE bF hB β μ hξm hβt) h⟩

/-! ### The theorems for the paper's design (`h ≤ h₀`) -/

/-- **Theorem `thm:grid`(a)** for the paper's model (`χ ≢ 0`, no grid hitting at every `N`):
`G_c ≻ 0` and `D_N^{1/2}(μ̂^h_N - μ) ⇒ N(0, μ₀²κ_χG_c⁻¹)`. -/
theorem thm_grid_a_W (D : GridDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (e : Fin (J + 1) → Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ)
    (M : GridModelPaperC2W D f μ e β γ γR)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N))
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 1))}
    (hY : HasLaw Y (multivariateGaussian 0
      ((μ 0 ^ 2 * kappaChi D.χ D.L) • (gridGc e β γ D.c)⁻¹)) P') :
    (gridGc e β γ D.c).PosDef ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.a N))
        (WithLp.toLp 2 (D.est N (ξ N ω).ofLp) - WithLp.toLp 2 μ))
      atTop Y P P' := by
  obtain ⟨N₀, M'⟩ := M.exists_shift
  obtain ⟨hG, h⟩ := thm_grid_a_full (D.shift N₀) f μ e β γ γR M' (Ω := fun N => Ω (N + N₀))
    (P := fun N => P (N + N₀)) (fun N => ξ (N + N₀)) (fun N => hξ (N + N₀)) hY
  refine ⟨hG, tendstoInDistribution_of_shift N₀ (fun N => ?_) h⟩
  exact (Matrix.toEuclideanCLM (𝕜 := ℝ) _).continuous.measurable.comp_aemeasurable
    ((((PiLp.continuous_toLp 2 _).comp ((D.continuous_est N).comp (PiLp.continuous_ofLp 2 _))).measurable.comp_aemeasurable
      (hξ N).aemeasurable).sub_const _)

/-- **Theorem `thm:grid`(b)** (gridded ratio pilot, paper normalization) for the paper's model. -/
theorem thm_grid_b_paper_W (D : GridDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ) (𝓑 : Set ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ)
    (M : GridModelDW D f μ bF eF ℓ 𝓑 β γ γR) {m η : ℝ} (hm : 0 < m) (hm2 : m ≤ 2) (hmR : m ≤ γR)
    (hmj : ∀ j, j ≠ 0 → m ≤ γ j)
    (hw : (d : ℝ) / (8 * β) < η ∧ η < min (1 / 2) (1 - d / (4 * m)))
    (hoff : MeasOffB bF 𝓑)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N))
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 2))}
    (hY : HasLaw Y (multivariateGaussian 0
      ((μ 0 ^ 2 * kappaChi D.χ D.L) • (gridGe (eF β) β γ (ℓ β 0) D.c)⁻¹)) P') :
    (gridGe (eF β) β γ (ℓ β 0) D.c).PosDef ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.aE (D.lamP (eF β 0) (ℓ β 0) β (μ 0)) N))
        (WithLp.toLp 2 (D.errE bF (D.pilotRatio η) β μ N (ξ N ω).ofLp)))
      atTop Y P P' := by
  obtain ⟨N₀, M'⟩ := M.exists_shift
  obtain ⟨hG, h⟩ := thm_grid_b_paper_Z (D.shift N₀) f μ bF eF ℓ 𝓑 β γ γR M' hm hm2 hmR hmj hw hoff
    (Ω := fun N => Ω (N + N₀)) (P := fun N => P (N + N₀)) (fun N => ξ (N + N₀)) (fun N => hξ (N + N₀)) hY
  refine ⟨hG, tendstoInDistribution_of_shift N₀ (fun N => ?_) h⟩
  exact (Matrix.toEuclideanCLM (𝕜 := ℝ) _).continuous.measurable.comp_aemeasurable
    (D.aemeasurable_errE bF (M'.measurable_Bb_any hoff) β μ (fun N => (hξ N).aemeasurable)
      (fun N => (D.measurable_pilotRatio η N).comp_aemeasurable
        ((PiLp.continuous_ofLp 2 _).measurable.comp_aemeasurable (hξ N).aemeasurable)) N)

/-- **Theorem `thm:grid`(b) for any pilot** (`β̃ - β = o_P(h^{d/4}{log(1/h)}^{-3/2})`, a.e.-measurable),
paper normalization, for the paper's model. -/
theorem thm_grid_b_pilot_W (D : GridDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ) (𝓑 : Set ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ)
    (M : GridModelDW D f μ bF eF ℓ 𝓑 β γ γR) (hoff : MeasOffB bF 𝓑)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N))
    (βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ) (hβt : ∀ N, AEMeasurable (fun ω => βt N (ξ N ω).ofLp) (P N))
    (hpil : IsLittleOP P atTop (fun N ω => βt N (ξ N ω).ofLp - β) (fun N => gridRate d (D.h N)))
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 2))}
    (hY : HasLaw Y (multivariateGaussian 0
      ((μ 0 ^ 2 * kappaChi D.χ D.L) • (gridGe (eF β) β γ (ℓ β 0) D.c)⁻¹)) P') :
    (gridGe (eF β) β γ (ℓ β 0) D.c).PosDef ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.aE (D.lamP (eF β 0) (ℓ β 0) β (μ 0)) N))
        (WithLp.toLp 2 (D.errE bF βt β μ N (ξ N ω).ofLp)))
      atTop Y P P' := by
  obtain ⟨N₀, M'⟩ := M.exists_shift
  have hpil' : IsLittleOP (fun N => P (N + N₀)) atTop (fun N ω => βt (N + N₀) (ξ (N + N₀) ω).ofLp - β)
      (fun N => gridRate d (D.h (N + N₀))) := fun ε hε =>
    (tendsto_add_atTop_iff_nat (f := fun i => P i {ω | ε * ‖gridRate d (D.h i)‖ < ‖βt i (ξ i ω).ofLp - β‖}) N₀).2
      (hpil ε hε)
  obtain ⟨hG, h⟩ := thm_grid_b_pilot (D.shift N₀) f μ bF eF ℓ 𝓑 β γ γR M' hoff
    (Ω := fun N => Ω (N + N₀)) (P := fun N => P (N + N₀)) (fun N => ξ (N + N₀)) (fun N => hξ (N + N₀))
    (fun N => βt (N + N₀)) (fun N => hβt (N + N₀)) hpil' hY
  refine ⟨hG, tendstoInDistribution_of_shift N₀ (fun N => ?_) h⟩
  exact (Matrix.toEuclideanCLM (𝕜 := ℝ) _).continuous.measurable.comp_aemeasurable
    (D.aemeasurable_errE bF (M'.measurable_Bb_any hoff) β μ (fun N => (hξ N).aemeasurable) hβt N)

end Microergodic
