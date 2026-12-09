import Mathlib
import GaussianLean.Asymptotics.StochasticOrder
import GaussianLean.Asymptotics.Slutsky
import GaussianLean.GaussianMeasures.LinearImage

/-!
# The delta method for triangular arrays (varying probability spaces)

## Main statements

* `tendstoInDistribution_delta_method_clm`: the delta method with **operator-valued rates**.
  If `R i (θ̂ i - θ) ⇒ Z`, `Rinv i` is eventually a left inverse of `R i` with `Rinv i → 0`,
  `g` has Fréchet derivative `D` at `θ`, and the output scalings `S i` satisfy
  `‖S i‖ ‖Rinv i‖ = O(1)` and `S i ∘ D ∘ Rinv i → Λ`, then `S i (g (θ̂ i) - g θ) ⇒ Λ Z`.
  This covers heterogeneous rates such as `D_N^{1/2}(μ̂ - μ) ⇒ N(0, Σ)` with a diagonal
  `D_N` whose entries diverge at different speeds.
* Gaussian corollaries: `delta_method_multivariateGaussian` (limit law
  `multivariateGaussian 0 (M S Mᵀ)` when `Dg(θ) = M`), `delta_method_gradient_gaussian`
  (scalar `g` with gradient `v`: limit `N(0, vᵀ S v)`).
* The normalisation used in the paper: `delta_method_diagonal_gaussian`
  (`D_N^{1/2}(μ̂ - μ) ⇒ N(0, S)` with diagonal `D_N = diag(d_{N,j})`, `d_{N,j} → ∞`,
  a smooth scalar `g` with gradient `v`, and an output scale `s_N` with
  `s_N / √d_{N,j} → λ_j`: `s_N (g(μ̂) - g(μ)) ⇒ N(0, vᵀ Λ S Λ v)`, `Λ = diag λ`), and
  `tendstoInDistribution_conj_matrix` (`D_N^{1/2} T D_N^{-1/2} → A₀` implies
  `D_N^{1/2} T (μ̂ - μ) ⇒ A₀ Z`).
-/

open MeasureTheory Filter Topology ProbabilityTheory Asymptotics
open Matrix
open scoped ENNReal RealInnerProductSpace

namespace GaussianLean

variable {ι : Type*} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)}
  {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] {l : Filter ι}
  {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- Convergence in distribution only depends on the tail of the sequence. -/
theorem tendstoInDistribution_congr_eventually [l.IsCountablyGenerated]
    {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E] [SecondCountableTopology E]
    [BorelSpace E] {X Y : ∀ i, Ω i → E} {Z : Ω' → E}
    (hXZ : TendstoInDistribution X l Z P P') (hXY : ∀ᶠ i in l, X i = Y i)
    (hY : ∀ i, AEMeasurable (Y i) (P i)) : TendstoInDistribution Y l Z P P' := by
  refine tendstoInDistribution_of_isLittleOP_sub hXZ ?_ hY
  refine (isLittleOP_zero (E := E)).of_norm_le 0 (hXY.mono fun i hi ω => ?_)
  simp [hi]

section General

variable {E E' F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [MeasurableSpace E'] [SecondCountableTopology E']
  [BorelSpace E']
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G] [SecondCountableTopology G]
  [BorelSpace G]

omit [SecondCountableTopology E'] in
/-- **Delta method with operator-valued rates.** -/
theorem tendstoInDistribution_delta_method_clm [l.IsCountablyGenerated]
    {θhat : ∀ i, Ω i → E} {θ : E} {g : E → F} {D : E →L[ℝ] F} (hg : HasFDerivAt g D θ)
    (R : ι → E →L[ℝ] E') (Rinv : ι → E' →L[ℝ] E) (S : ι → F →L[ℝ] G) (Λ : E' →L[ℝ] G)
    {Z : Ω' → E'}
    (hY : TendstoInDistribution (fun i ω => R i (θhat i ω - θ)) l Z P P')
    (hinv : ∀ᶠ i in l, ∀ v, Rinv i (R i v) = v)
    (hRinv : Tendsto Rinv l (𝓝 0))
    (hSR : ∃ C, ∀ᶠ i in l, ‖S i‖ * ‖Rinv i‖ ≤ C)
    (hΛ : Tendsto (fun i => (S i).comp (D.comp (Rinv i))) l (𝓝 Λ))
    (hm : ∀ i, AEMeasurable (fun ω => S i (g (θhat i ω) - g θ)) (P i)) :
    TendstoInDistribution (fun i ω => S i (g (θhat i ω) - g θ)) l (fun ω => Λ (Z ω)) P P' := by
  set Y : ∀ i, Ω i → E' := fun i ω => R i (θhat i ω - θ) with hYdef
  -- linear part
  have h1 : TendstoInDistribution (fun i ω => ((S i).comp (D.comp (Rinv i))) (Y i ω)) l
      (fun ω => Λ (Z ω)) P P' :=
    TendstoInDistribution.clm_apply_of_tendsto hY hΛ
  refine tendstoInDistribution_of_isLittleOP_sub h1 ?_ hm
  -- `Y = O_P(1)` and `θ̂ - θ = o_P(1)`
  have hYO : IsBigOP P l Y 1 := TendstoInDistribution.isBigOP_one hY
  have hRinvO : IsLittleOP P l (fun i (_ : Ω i) => Rinv i) 1 :=
    isLittleOP_of_isLittleO ((isLittleO_one_iff ℝ).mpr hRinv)
  have hdiff : IsLittleOP P l (fun i ω => θhat i ω - θ) 1 := by
    have := hRinvO.of_norm_le_mul hYO 1 (W := fun i ω => θhat i ω - θ)
      (hinv.mono fun i hi ω => by
        rw [one_mul, ← hi (θhat i ω - θ)]
        exact (Rinv i).le_opNorm _)
    simpa using this
  obtain ⟨C, hC⟩ := hSR
  rw [isLittleOP_iff]
  intro ε hε δ hδ
  obtain ⟨M, hM⟩ := hYO (δ / 2) (ENNReal.half_pos hδ.ne')
  have hM' : 0 < max M 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hC' : 0 < max C 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  set ε' := ε / (max C 1 * max M 1) with hε'def
  have hε' : 0 < ε' := by positivity
  obtain ⟨η, hη, hgη⟩ := Metric.eventually_nhds_iff.mp (hg.isLittleO.def hε')
  filter_upwards [hM, (isLittleOP_iff.mp hdiff) (η / 2) (by positivity) (δ / 2)
    (ENNReal.half_pos hδ.ne'), hC, hinv] with i hiM hid hiC hinv_i
  refine (measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans
    ((add_le_add hiM hid).trans (ENNReal.add_halves δ).le))
  simp only [Set.mem_ofPred_eq, Set.mem_union, Pi.one_apply, norm_one, mul_one] at hω ⊢
  by_contra hcon
  push Not at hcon
  obtain ⟨hyM, hdη⟩ := hcon
  have hθY : θhat i ω - θ = Rinv i (Y i ω) := (hinv_i _).symm
  have hrem := hgη (y := θhat i ω) (by rw [dist_eq_norm]; linarith)
  have hW : (S i) (g (θhat i ω) - g θ) - ((S i).comp (D.comp (Rinv i))) (Y i ω)
      = S i (g (θhat i ω) - g θ - D (θhat i ω - θ)) := by
    rw [hθY]; simp [map_sub]
  have hYle : ‖Y i ω‖ ≤ max M 1 := hyM.trans (le_max_left _ _)
  have hnorm : ‖θhat i ω - θ‖ ≤ ‖Rinv i‖ * ‖Y i ω‖ := by
    rw [hθY]; exact (Rinv i).le_opNorm _
  have key : ‖(S i) (g (θhat i ω) - g θ) - ((S i).comp (D.comp (Rinv i))) (Y i ω)‖ ≤ ε := by
    rw [hW]
    calc ‖S i (g (θhat i ω) - g θ - D (θhat i ω - θ))‖
        ≤ ‖S i‖ * ‖g (θhat i ω) - g θ - D (θhat i ω - θ)‖ := (S i).le_opNorm _
      _ ≤ ‖S i‖ * (ε' * ‖θhat i ω - θ‖) := by gcongr
      _ ≤ ‖S i‖ * (ε' * (‖Rinv i‖ * ‖Y i ω‖)) := by gcongr
      _ = ε' * ((‖S i‖ * ‖Rinv i‖) * ‖Y i ω‖) := by ring
      _ ≤ ε' * (max C 1 * max M 1) := by
          gcongr
          · exact hiC.trans (le_max_left _ _)
      _ = ε := by rw [hε'def]; field_simp
  linarith

variable [MeasurableSpace E] [SecondCountableTopology E] [BorelSpace E]
  [MeasurableSpace F] [SecondCountableTopology F] [BorelSpace F]

end General

/-! ### Gaussian limits -/

section Gaussian

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [IsProbabilityMeasure P'] in
/-- The image of a `multivariateGaussian 0 S` vector under the matrix `M`. -/
theorem hasLaw_toEuclideanCLM_multivariateGaussian {Z : Ω' → EuclideanSpace ℝ n}
    {S : Matrix n n ℝ} (hS : S.PosSemidef) (hZ : HasLaw Z (multivariateGaussian 0 S) P')
    (M : Matrix n n ℝ) :
    HasLaw (fun ω => Matrix.toEuclideanCLM (𝕜 := ℝ) M (Z ω))
      (multivariateGaussian 0 (M * S * M.transpose)) P' := by
  have hM : HasLaw (Matrix.toEuclideanCLM (𝕜 := ℝ) M) (multivariateGaussian 0 (M * S * M.transpose))
      (multivariateGaussian 0 S) :=
    ⟨(Matrix.toEuclideanCLM (𝕜 := ℝ) M).continuous.measurable.aemeasurable,
      map_multivariateGaussian S M hS⟩
  exact hM.fun_comp hZ

/-! ### The normalisation of the paper: diagonal rates `D_N^{1/2}` -/

/-- The diagonal scaling `diag(√d)` and its inverse. -/
lemma toEuclideanCLM_diagonal_inv_sqrt_comp {d : n → ℝ} (hd : ∀ j, 0 < d j)
    (w : EuclideanSpace ℝ n) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal fun j => (Real.sqrt (d j))⁻¹)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal fun j => Real.sqrt (d j)) w) = w := by
  rw [show ∀ A B : Matrix n n ℝ, Matrix.toEuclideanCLM (𝕜 := ℝ) A (Matrix.toEuclideanCLM (𝕜 := ℝ) B w)
      = (Matrix.toEuclideanCLM (𝕜 := ℝ) A * Matrix.toEuclideanCLM (𝕜 := ℝ) B) w from fun _ _ => rfl,
    ← map_mul, Matrix.diagonal_mul_diagonal]
  have : (fun j => (Real.sqrt (d j))⁻¹ * Real.sqrt (d j)) = fun _ => (1 : ℝ) := by
    funext j
    exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hd j)).ne'
  rw [this, Matrix.diagonal_one, map_one]; rfl

/-- **Delta method for the normalisation of the paper.** Let `D_N = diag(d_{N,j})` with every
`d_{N,j} → ∞`, and `D_N^{1/2}(θ̂_N - θ) ⇒ Z ~ N(0, S)`. Let `g` have gradient `v` at `θ`, and let
the output scale `s_N` satisfy `s_N / √d_{N,j} → λ_j` for each `j`. Then
`s_N (g(θ̂_N) - g(θ)) ⇒ ⟪v, Λ Z⟫ ~ N(0, vᵀ Λ S Λᵀ v)`, `Λ = diag λ`.
(Typically `s_N = √d_{N,j₀}` for the slowest coordinate `j₀`, so `λ_{j₀} = 1` and `λ_j` is the limit
of `√(d_{N,j₀}/d_{N,j})`.) -/
theorem delta_method_diagonal_gaussian [l.IsCountablyGenerated]
    {θhat : ∀ i, Ω i → EuclideanSpace ℝ n} {θ : EuclideanSpace ℝ n}
    {g : EuclideanSpace ℝ n → ℝ} {v : EuclideanSpace ℝ n} (hg : HasGradientAt g v θ)
    {d : ι → n → ℝ} (hd : ∀ j, Tendsto (fun i => d i j) l atTop)
    {s : ι → ℝ} {lam : n → ℝ} (hs : ∀ j, Tendsto (fun i => s i / Real.sqrt (d i j)) l (𝓝 (lam j)))
    {Z : Ω' → EuclideanSpace ℝ n} {S : Matrix n n ℝ} (hS : S.PosSemidef)
    (hZ : HasLaw Z (multivariateGaussian 0 S) P')
    (hY : TendstoInDistribution (fun i ω => Matrix.toEuclideanCLM (𝕜 := ℝ)
      (Matrix.diagonal fun j => Real.sqrt (d i j)) (θhat i ω - θ)) l Z P P')
    (hgm : ∀ i, AEMeasurable (fun ω => g (θhat i ω)) (P i)) :
    TendstoInDistribution (fun i ω => s i * (g (θhat i ω) - g θ)) l
        (fun ω => ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal lam) (Z ω)⟫) P P' ∧
      HasLaw (fun ω => ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal lam) (Z ω)⟫)
        (gaussianReal 0
          (v ⬝ᵥ (Matrix.diagonal lam * S * (Matrix.diagonal lam).transpose) *ᵥ v).toNNReal) P' := by
  set T := Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) with hT
  have hTc : Continuous T := continuous_toEuclideanCLM
  have hdpos : ∀ᶠ i in l, ∀ j, 0 < d i j :=
    eventually_all.mpr fun j => (hd j).eventually_gt_atTop 0
  set D : EuclideanSpace ℝ n →L[ℝ] ℝ := InnerProductSpace.toDual ℝ _ v with hD
  have hgD : HasFDerivAt g D θ := hasGradientAt_iff_hasFDerivAt.mp hg
  -- the scaled inverse `s_N D_N^{-1/2}` converges
  have hsR : Tendsto (fun i => T (Matrix.diagonal fun j => s i / Real.sqrt (d i j))) l
      (𝓝 (T (Matrix.diagonal lam))) :=
    (hTc.tendsto _).comp ((continuous_id.matrix_diagonal.tendsto _).comp (tendsto_pi_nhds.mpr hs))
  have hsmul : ∀ i, s i • T (Matrix.diagonal fun j => (Real.sqrt (d i j))⁻¹) =
      T (Matrix.diagonal fun j => s i / Real.sqrt (d i j)) := by
    intro i
    rw [← map_smul]
    congr 1
    ext a b
    by_cases h : a = b <;> simp [h, div_eq_mul_inv]
  have h := tendstoInDistribution_delta_method_clm hgD
    (fun i => T (Matrix.diagonal fun j => Real.sqrt (d i j)))
    (fun i => T (Matrix.diagonal fun j => (Real.sqrt (d i j))⁻¹))
    (fun i => s i • ContinuousLinearMap.id ℝ ℝ) (D.comp (T (Matrix.diagonal lam))) (Z := Z) hY
    (hdpos.mono fun i hi w => toEuclideanCLM_diagonal_inv_sqrt_comp hi w)
    (by
      have h0 : Tendsto (fun i => fun j => (Real.sqrt (d i j))⁻¹) l (𝓝 (fun _ => (0 : ℝ))) :=
        tendsto_pi_nhds.mpr fun j =>
          tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (hd j))
      have := (hTc.tendsto _).comp ((continuous_id.matrix_diagonal.tendsto _).comp h0)
      simpa [Function.comp_def] using this)
    (by
      obtain ⟨c, hc⟩ : ∃ c, ∀ᶠ i in l,
          ‖T (Matrix.diagonal fun j => s i / Real.sqrt (d i j))‖ ≤ c :=
        ⟨_, hsR.norm.eventually (ge_mem_nhds (lt_add_one _))⟩
      refine ⟨c, hc.mono fun i hi => ?_⟩
      calc ‖s i • ContinuousLinearMap.id ℝ ℝ‖ * ‖T (Matrix.diagonal fun j => (Real.sqrt (d i j))⁻¹)‖
          ≤ ‖s i‖ * ‖T (Matrix.diagonal fun j => (Real.sqrt (d i j))⁻¹)‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            exact (norm_smul_le (s i) (ContinuousLinearMap.id ℝ ℝ)).trans
              (le_of_eq (by rw [ContinuousLinearMap.norm_id, mul_one]))
        _ = ‖s i • T (Matrix.diagonal fun j => (Real.sqrt (d i j))⁻¹)‖ := (norm_smul _ _).symm
        _ = _ := by rw [hsmul]
        _ ≤ c := hi)
    (by
      have hcomp : Tendsto (fun i => D.comp (T (Matrix.diagonal fun j => s i / Real.sqrt (d i j))))
          l (𝓝 (D.comp (T (Matrix.diagonal lam)))) :=
        ((ContinuousLinearMap.compL ℝ _ _ ℝ D).continuous.tendsto _).comp hsR
      refine hcomp.congr fun i => ?_
      rw [← hsmul]
      ext w
      simp [D])
    (fun i => by
      simpa using ((hgm i).sub_const (g θ)).const_mul (s i))
  refine ⟨by simpa [D] using h, ?_⟩
  have h2 := (hasLaw_toEuclideanCLM_multivariateGaussian hS hZ (Matrix.diagonal lam)).inner_multivariateGaussian
    (by simpa [conjTranspose_eq_transpose_of_trivial] using
      hS.mul_mul_conjTranspose_same (Matrix.diagonal lam)) v
  simpa using h2

/-- **Linear transformation with conjugated rates** (the paper's `ĉ = Tᵀ μ̂`): if
`R i (μ̂ i - μ) ⇒ Z`, `Rinv i` is eventually a left inverse of `R i`, and
`R i * T * Rinv i → A₀`, then `R i (T (μ̂ i - μ)) ⇒ A₀ Z`. With `R i = D_N^{1/2}`,
`T` upper triangular and `D_N^{1/2} T D_N^{-1/2} → I`, the limit is `Z` itself. -/
theorem tendstoInDistribution_conj_matrix [l.IsCountablyGenerated]
    {μhat : ∀ i, Ω i → EuclideanSpace ℝ n} {μ : EuclideanSpace ℝ n}
    (R Rinv : ι → Matrix n n ℝ) (T A₀ : Matrix n n ℝ) {Z : Ω' → EuclideanSpace ℝ n}
    (hY : TendstoInDistribution (fun i ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (R i) (μhat i ω - μ))
      l Z P P')
    (hinv : ∀ᶠ i in l, Rinv i * R i = 1)
    (hconj : Tendsto (fun i => R i * T * Rinv i) l (𝓝 A₀))
    (hμ : ∀ i, AEMeasurable (μhat i) (P i)) :
    TendstoInDistribution
      (fun i ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (R i * T) (μhat i ω - μ)) l
      (fun ω => Matrix.toEuclideanCLM (𝕜 := ℝ) A₀ (Z ω)) P P' := by
  have h := TendstoInDistribution.matrix_mulVec_of_tendsto hY hconj
  refine tendstoInDistribution_congr_eventually h (hinv.mono fun i hi => ?_) (fun i => ?_)
  · funext ω
    rw [show ∀ A B : Matrix n n ℝ, Matrix.toEuclideanCLM (𝕜 := ℝ) A (Matrix.toEuclideanCLM (𝕜 := ℝ) B (μhat i ω - μ))
      = (Matrix.toEuclideanCLM (𝕜 := ℝ) A * Matrix.toEuclideanCLM (𝕜 := ℝ) B) (μhat i ω - μ) from fun _ _ => rfl,
      ← map_mul, mul_assoc, hi, mul_one]
  · exact (Matrix.toEuclideanCLM (𝕜 := ℝ) (R i * T)).continuous.measurable.comp_aemeasurable
      ((hμ i).sub_const μ)

end Gaussian

end GaussianLean
