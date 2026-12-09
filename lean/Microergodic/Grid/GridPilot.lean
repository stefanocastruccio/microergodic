import Mathlib
import Microergodic.Grid.Lambda
import Microergodic.Grid.PilotFrequencies
import Microergodic.Theorem4.LogPeriodogramL2
import Microergodic.Theorem4.Pilots
import GaussianLean.Asymptotics.Chebyshev

/-!
# The field `pilot` of `GridBInputs`: Lemma `lem:gridpilot`
(paper: Section `app:gridbeta`, Lemma `lem:gridpilot` and its proof: "The proof of
Lemma `lem:ratiopilot` applies with the gridded coefficients, by the uniform versions of Lemmas `lem:loc` and
`lem:smooth` in Section `app:grid`, except for the mean … The variance is `O(M^{-d})` as before")

The data law at stage `N` is `ν_N = N(0, Σ_N)` on `ℝ^{n_N}` (`Σ_N = D.S f N`); `log|X^h_k|²` is the function
`GridDesign.logXE` of the data vector.

**Hypotheses** (`GridPilotFacts`), each a sentence of the proof:
* `arcones`: Arcones' inequality for the gridded coefficients, `|Cov(log|X^h_k|², log|X^h_ℓ|²)| ≤ C(|r_{kℓ}| + |p_{kℓ}|)²`
  on `𝒦_N` (the proof of Lemma `lem:ratiopilot` "with the gridded coefficients");
* `mean`: the mean of the ratio, `E log(|X^h_{2k}|²/|X^h_k|²) = -2β log 2 + O(|k|^{-m}) + O(|hk|^{2β})` on `𝓡''_M`
  (Lemma `lem:alias` applied to the jet terms of `f`, "`log(v^h_{2k}/v^h_k) = -2βlog2 + O(|u|^{2β}) + O(|k|^{-min(γ₁,2)})`").

**Proved here** (`GridModelD.gridPilotBound`): the bound `GridPilotBound` of Lemma `lem:gridpilot`, i.e.
`β̃ - β = U_N + V_N`, `U_N = O_P(M^{-d/2})` (Schur test with the row sums of the uniform Lemma `lem:loc`,
`LatticeStep2.loc_sqRowSum`, `#𝓡''_M ≥ cM^d`, Chebyshev), `|V_N| ≤ C(M^{-m} + (hM)^{2β})` (averaging the mean);
`log|X^h_k|² ∈ L²` is proved (`memLp_logXE`: the real and imaginary parts of `X^h_k` are real Gaussian).
-/

open MeasureTheory ProbabilityTheory Filter Metric Set GaussianLean Matrix Finset
open scoped Real Topology

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d J : ℕ}

namespace GridDesign

variable (D : GridDesign d J)

/-- `log|X^h_k|²` as a function of the data vector. -/
noncomputable def logXE (N : ℕ) (k : Fin d → ℤ) (y : EuclideanSpace ℝ (Fin (D.n N))) : ℝ := D.logX N k y.ofLp

end GridDesign

/-- `log|X^h_k|² ∈ L²(N(0, Σ))`, for every covariance `Σ` and every `k`. -/
theorem memLp_logXE (D : GridDesign d J) (N : ℕ) (k : Fin d → ℤ) (S : Matrix (Fin (D.n N)) (Fin (D.n N)) ℝ) :
    MemLp (D.logXE N k) 2 (multivariateGaussian 0 S) := by
  set w := D.w N k
  set Lre : EuclideanSpace ℝ (Fin (D.n N)) →L[ℝ] ℝ := innerSL ℝ (WithLp.toLp 2 fun i => (w i).re)
  set Lim : EuclideanSpace ℝ (Fin (D.n N)) →L[ℝ] ℝ := innerSL ℝ (WithLp.toLp 2 fun i => (w i).im)
  have hid := IsGaussian.hasGaussianLaw_id (μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin (D.n N))) S)
  have hU := hid.map_fun Lre
  have hV := hid.map_fun Lim
  have h := memLp_log_sq_add_sq hU hV
  refine h.congr_norm ?_ (Eventually.of_forall fun y => ?_)
  · exact (Real.measurable_log.comp ((Complex.continuous_normSq.comp
      (continuous_finsetSum _ fun i _ => continuous_const.mul
        (Complex.continuous_ofReal.comp ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _))))).measurable)).aestronglyMeasurable
  · congr 1
    simp only [GridDesign.logXE, GridDesign.logX, Lre, Lim, innerSL_apply_apply, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, id]
    congr 1
    rw [Complex.normSq_apply, coefVal]
    simp only [Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    simp only [sq]
    congr 1 <;> congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring

/-- **The hypotheses of Lemma `lem:gridpilot`** (Arcones' inequality and the mean, on the data law). -/
structure GridPilotFacts (D : GridDesign d J) (f : Freq d → ℝ) (β m η : ℝ) : Prop where
  /-- `|Cov(log|X^h_k|², log|X^h_ℓ|²)| ≤ C(|r_{kℓ}| + |p_{kℓ}|)²` on `𝒦_N` -/
  arcones : ∃ C, ∀ N, ∀ k ∈ D.K N, ∀ l ∈ D.K N,
    |cov[D.logXE N k, D.logXE N l; multivariateGaussian 0 (D.S f N)]| ≤
      C * (Real.sqrt (rSq (D.S f N) (D.w N) k l) + Real.sqrt (pSq (D.S f N) (D.w N) k l)) ^ 2
  /-- `E log(|X^h_{2k}|²/|X^h_k|²) = -2β log 2 + O(|k|^{-m}) + O(|hk|^{2β})` on `𝓡''_M` -/
  mean : ∃ C, ∀ᶠ N in atTop, ∀ k ∈ D.ratioSet η N,
    |∫ y, D.logXE N (k + k) y ∂(multivariateGaussian 0 (D.S f N)) -
      ∫ y, D.logXE N k y ∂(multivariateGaussian 0 (D.S f N)) + 2 * β * Real.log 2| ≤
      C * (‖freqPt D.L k‖ ^ (-m) + (D.h N * ‖freqPt D.L k‖) ^ (2 * β))

namespace GridModelD

variable {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ}
  {𝓑 : Set ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : GridModelD D f μ bF eF ℓ 𝓑 β γ γR)
include M

/-- The localization kernel `|r_{kℓ}|² + |p_{kℓ}|²` on the grid: symmetric, nonnegative, bounded row sums. -/
lemma loc_kernel : ∃ CW, ∀ N, (∀ k l, rSq (D.S f N) (D.w N) k l + pSq (D.S f N) (D.w N) k l =
      rSq (D.S f N) (D.w N) l k + pSq (D.S f N) (D.w N) l k) ∧
    (∀ k l, 0 ≤ rSq (D.S f N) (D.w N) k l + pSq (D.S f N) (D.w N) k l) ∧
    ∀ k ∈ D.K N, ∑ l ∈ D.K N, (rSq (D.S f N) (D.w N) k l + pSq (D.S f N) (D.w N) k l) ≤ CW := by
  have U := M.P.uniformLemmas (M.P.uniformLemmasTG M.model.gridLocGrad)
  obtain ⟨g0, H0⟩ := M.P.latticeStep2 M.P.gridJetSmoothing U
  obtain ⟨CW, hCW⟩ := H0.loc_sqRowSum
  refine ⟨CW, fun N => ⟨fun k l => ?_, fun k l => add_nonneg (rSq_nonneg (H0.posSemidef N) _ k l)
    (pSq_nonneg (H0.posSemidef N) _ k l), hCW N⟩⟩
  have hS : (D.S f N)ᵀ = D.S f N :=
    (Matrix.conjTranspose_eq_transpose_of_trivial _).symm.trans (H0.posSemidef N).1.eq
  rw [rSq_symm hS, pSq_symm hS]

/-- **Lemma `lem:gridpilot`** (the bound): `β̃ - β = U_N + V_N`, `U_N = O_P(M^{-d/2})`,
`|V_N| ≤ C(M^{-m} + (hM)^{2β})`, for `0 < η < 1`, `m ≥ 0`. -/
theorem gridPilotBound {m η : ℝ} (hm : 0 ≤ m) (hη0 : 0 < η) (hη1 : η < 1) (Fp : GridPilotFacts D f β m η)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)] (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N)) :
    GridPilotBound D (D.pilotRatio η) β m η P ξ := by
  classical
  have hXmem : ∀ N k, MemLp (fun ω => D.logXE N k (ξ N ω)) 2 (P N) := fun N k =>
    (hξ N).memLp_comp (memLp_logXE D N k (D.S f N))
  have hXint : ∀ N k, ∫ ω, D.logXE N k (ξ N ω) ∂(P N) =
      ∫ y, D.logXE N k y ∂(multivariateGaussian 0 (D.S f N)) := fun N k =>
    (hξ N).integral_comp (memLp_logXE D N k (D.S f N)).aestronglyMeasurable
  have hXcov : ∀ N k l, cov[fun ω => D.logXE N k (ξ N ω), fun ω => D.logXE N l (ξ N ω); P N] =
      cov[D.logXE N k, D.logXE N l; multivariateGaussian 0 (D.S f N)] := fun N k l =>
    (hξ N).covariance_fun_comp (memLp_logXE D N k (D.S f N)).aestronglyMeasurable.aemeasurable
      (memLp_logXE D N l (D.S f N)).aestronglyMeasurable.aemeasurable
  obtain ⟨Z, hZdef⟩ : ∃ Z : ∀ N, Ω N → ℝ, Z = fun N ω => D.pilotRatio η N (ξ N ω).ofLp := ⟨_, rfl⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨cc, hcc, hcard⟩ := M.P.ratioSet_card hη1
  have hMt := M.P.Mη_tendsto hη1
  have hMpos : ∀ᶠ N in atTop, 0 < ((D.Mη η N : ℕ) : ℝ) := hMt.eventually_gt_atTop 0
  have hcard' : ∀ᶠ N in atTop, 0 < ((D.ratioSet η N).card : ℝ) := by
    filter_upwards [hcard, hMpos] with N hN hM
    exact lt_of_lt_of_le (mul_pos hcc (pow_pos hM d)) hN
  have hsub := M.P.Mη_le_R hη0
  set φ : (Fin d → ℤ) × Bool → Fin d → ℤ := fun q => if q.2 then q.1 + q.1 else q.1
  set sg : Bool → ℝ := fun b => if b then 1 else -1
  have hZ : ∀ N, Z N = fun ω => ∑ q ∈ D.ratioSet η N ×ˢ (Finset.univ : Finset Bool),
      (-(2 * Real.log 2)⁻¹ * ((D.ratioSet η N).card : ℝ)⁻¹ * sg q.2) * D.logXE N (φ q) (ξ N ω) := by
    intro N; funext ω
    simp only [hZdef, GridDesign.pilotRatio, GridDesign.logXE, Finset.sum_product, Fintype.sum_bool, φ, sg,
      ite_true, Bool.false_eq_true, ite_false, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hZmem : ∀ N, MemLp (Z N) 2 (P N) := fun N => by
    rw [hZ N]; exact memLp_finsetSum _ fun q _ => (hXmem N (φ q)).const_mul _
  refine ⟨fun N ω => Z N ω - ∫ x, Z N x ∂(P N), fun N => (∫ x, Z N x ∂(P N)) - β, fun N ω => by rw [hZdef]; ring, ?_, ?_⟩
  · -- the stochastic part
    obtain ⟨CW, hCW⟩ := M.loc_kernel
    obtain ⟨Ca, hCa⟩ := Fp.arcones
    refine isBigOP_of_variance_le' Z hZmem _ (by filter_upwards [hMpos] with N hN; exact Real.rpow_pos_of_pos hN _)
      (C := (2 * |Ca|) * |CW| * (2 * ((2 * Real.log 2)⁻¹ ^ 2 * cc⁻¹))) ?_
    filter_upwards [hcard, hcard', hsub, hMpos] with N hN hN' hMR hM
    have hφK : ∀ q ∈ D.ratioSet η N ×ˢ (Finset.univ : Finset Bool), φ q ∈ D.K N := by
      intro q hq
      obtain ⟨hq1, -⟩ := Finset.mem_product.1 hq
      obtain ⟨h1, h2⟩ := M.P.ratioSet_sub_K hMR hq1
      cases hb : q.2
      · simp only [φ, hb]; exact h1
      · simp only [φ, hb, ite_true]; exact h2
    have hnorm : ∀ k ∈ D.ratioSet η N, ((D.Mη η N : ℕ) : ℝ) / 4 < ‖freqPt D.L k‖ ∧
        ‖freqPt D.L k‖ ≤ ((D.Mη η N : ℕ) : ℝ) / 2 := by
      intro k hk
      unfold GridDesign.ratioSet at hk
      obtain ⟨hkF, h4⟩ := Finset.mem_filter.1 hk
      exact ⟨h4, ((mem_freqSet M.model.design.L_pos).1 hkF).2.2⟩
    have hφinj : Set.InjOn φ (D.ratioSet η N ×ˢ (Finset.univ : Finset Bool) : Finset _) := by
      intro q hq q' hq' hqq
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hq hq'
      have n1 := hnorm _ hq.1
      have n2 := hnorm _ hq'.1
      rcases q with ⟨k, b⟩; rcases q' with ⟨k', b'⟩
      simp only at n1 n2
      cases b <;> cases b' <;> simp only [φ, ite_true, Bool.false_eq_true, ite_false] at hqq
      · rw [hqq]
      · have := congrArg (fun x => ‖freqPt D.L x‖) hqq
        simp only [GridModelPaper.norm_freqPt_add_self'] at this
        linarith [n1.2, n2.1]
      · have := congrArg (fun x => ‖freqPt D.L x‖) hqq
        simp only [GridModelPaper.norm_freqPt_add_self'] at this
        linarith [n1.1, n2.2]
      · have hk : k = k' := by
          funext i; have := congrFun hqq i; simp only [Pi.add_apply] at this; omega
        rw [hk]
    obtain ⟨hsym, hnn, hrow⟩ := hCW N
    set Kc : (Fin d → ℤ) × Bool → (Fin d → ℤ) × Bool → ℝ := fun q q' =>
      rSq (D.S f N) (D.w N) (φ q) (φ q') + pSq (D.S f N) (D.w N) (φ q) (φ q')
    have hrow' : ∀ q ∈ D.ratioSet η N ×ˢ (Finset.univ : Finset Bool),
        ∑ q' ∈ D.ratioSet η N ×ˢ (Finset.univ : Finset Bool), Kc q q' ≤ |CW| := by
      intro q hq
      rw [← Finset.sum_image (f := fun l => rSq (D.S f N) (D.w N) (φ q) l + pSq (D.S f N) (D.w N) (φ q) l) hφinj]
      refine ((Finset.sum_le_sum_of_subset_of_nonneg ?_ fun l _ _ => hnn _ l).trans
        (hrow _ (hφK q hq))).trans (le_abs_self _)
      intro l hl
      obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hl
      exact hφK q' hq'
    have hcovK : ∀ q ∈ D.ratioSet η N ×ˢ (Finset.univ : Finset Bool),
        ∀ q' ∈ D.ratioSet η N ×ˢ (Finset.univ : Finset Bool), |cov[fun ω => D.logXE N (φ q) (ξ N ω), fun ω => D.logXE N (φ q') (ξ N ω); P N]| ≤ (2 * |Ca|) * Kc q q' := by
      intro q hq q' hq'
      rw [hXcov]
      have h := hCa N _ (hφK q hq) _ (hφK q' hq')
      have hPS : (D.S f N).PosSemidef :=
        gridCov_posSemidef (fun ω => (M.P.positivity.f_pos ω).le) M.P.positivity.f_int (D.t N)
      have h0 := ContModelPaper.sqrt_add_sqrt_sq_le (rSq_nonneg hPS (D.w N) (φ q) (φ q'))
        (pSq_nonneg hPS (D.w N) (φ q) (φ q'))
      refine h.trans ?_
      calc Ca * _ ≤ |Ca| * (Real.sqrt (rSq (D.S f N) (D.w N) (φ q) (φ q')) +
            Real.sqrt (pSq (D.S f N) (D.w N) (φ q) (φ q'))) ^ 2 :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
        _ ≤ |Ca| * (2 * Kc q q') := mul_le_mul_of_nonneg_left h0 (abs_nonneg _)
        _ = _ := by ring
    have hV := variance_weighted_sum_le (P := P N) (D.ratioSet η N ×ˢ (Finset.univ : Finset Bool))
      (fun q ω => D.logXE N (φ q) (ξ N ω)) (fun q _ => hXmem N (φ q))
      (fun q => -(2 * Real.log 2)⁻¹ * ((D.ratioSet η N).card : ℝ)⁻¹ * sg q.2) Kc (C := 2 * |Ca|) (ρ := |CW|)
      (by positivity) (fun q q' => hnn _ _) (fun q q' => hsym _ _) hcovK hrow'
    rw [hZ N]
    refine hV.trans ?_
    have hw : ∑ q ∈ D.ratioSet η N ×ˢ (Finset.univ : Finset Bool),
        (-(2 * Real.log 2)⁻¹ * ((D.ratioSet η N).card : ℝ)⁻¹ * sg q.2) ^ 2 =
          2 * ((2 * Real.log 2)⁻¹ ^ 2 * ((D.ratioSet η N).card : ℝ)⁻¹) := by
      rw [Finset.sum_product]
      simp only [Fintype.sum_bool, sg, ite_true, Bool.false_eq_true, ite_false, Finset.sum_const, nsmul_eq_mul]
      field_simp; ring
    rw [hw]
    set Mr := ((D.Mη η N : ℕ) : ℝ)
    have hR : (Mr ^ (-((d : ℝ) / 2))) ^ 2 = (Mr ^ d)⁻¹ := by
      rw [sq, ← Real.rpow_add hM, ← Real.rpow_natCast, ← Real.rpow_neg hM.le]
      congr 1; ring
    rw [hR]
    have hRd := pow_pos hM d
    have hinv : ((D.ratioSet η N).card : ℝ)⁻¹ ≤ cc⁻¹ * (Mr ^ d)⁻¹ := by
      rw [← mul_inv]; exact inv_anti₀ (by positivity) hN
    have hA : 0 ≤ 2 * |Ca| * |CW| := by positivity
    calc 2 * |Ca| * |CW| * (2 * ((2 * Real.log 2)⁻¹ ^ 2 * ((D.ratioSet η N).card : ℝ)⁻¹))
        ≤ 2 * |Ca| * |CW| * (2 * ((2 * Real.log 2)⁻¹ ^ 2 * (cc⁻¹ * (Mr ^ d)⁻¹))) := by gcongr
      _ = _ := by ring
  · -- the deterministic part
    obtain ⟨Cm, hmean⟩ := Fp.mean
    have hβ : 0 < β := by have := M.model.two_beta; have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
    refine ⟨(2 * Real.log 2)⁻¹ * (|Cm| * (4 ^ m + 1)), ?_⟩
    filter_upwards [hcard', hmean, hsub, hMpos] with N hN hmN hMR hM
    set R := D.ratioSet η N
    set Mr := ((D.Mη η N : ℕ) : ℝ)
    set ε : (Fin d → ℤ) → ℝ := fun k => ∫ ω, D.logXE N (k + k) (ξ N ω) ∂(P N) -
      ∫ ω, D.logXE N k (ξ N ω) ∂(P N) + 2 * β * Real.log 2
    have hint : ∫ x, Z N x ∂(P N) =
        -(2 * Real.log 2)⁻¹ * ((R.card : ℝ)⁻¹ * ∑ k ∈ R, (ε k - 2 * β * Real.log 2)) := by
      rw [hZ N]
      have hi : ∀ q ∈ R ×ˢ (Finset.univ : Finset Bool), Integrable (fun ω =>
          (-(2 * Real.log 2)⁻¹ * ((R.card : ℝ)⁻¹) * sg q.2) * D.logXE N (φ q) (ξ N ω)) (P N) :=
        fun q _ => ((hXmem N (φ q)).integrable one_le_two).const_mul _
      rw [integral_finsetSum _ hi, Finset.sum_product, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Fintype.sum_bool, sg, φ, ite_true, Bool.false_eq_true, ite_false, integral_const_mul, ε]
      ring
    have hsplit : -(2 * Real.log 2)⁻¹ * ((R.card : ℝ)⁻¹ * ∑ k ∈ R, (ε k - 2 * β * Real.log 2)) - β =
        -(2 * Real.log 2)⁻¹ * ((R.card : ℝ)⁻¹ * ∑ k ∈ R, ε k) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      field_simp; ring
    rw [hint, hsplit]
    have hε : ∀ k ∈ R, |ε k| ≤ |Cm| * (4 ^ m + 1) * (Mr ^ (-m) + (D.h N * Mr) ^ (2 * β)) := by
      intro k hk
      have hk' : Mr / 4 < ‖freqPt D.L k‖ ∧ ‖freqPt D.L k‖ ≤ Mr / 2 := by
        have hk2 := hk
        obtain ⟨hkF, h4⟩ := Finset.mem_filter.1 hk2
        exact ⟨h4, ((mem_freqSet M.model.design.L_pos).1 hkF).2.2⟩
      have e : ε k = ∫ y, D.logXE N (k + k) y ∂(multivariateGaussian 0 (D.S f N)) -
          ∫ y, D.logXE N k y ∂(multivariateGaussian 0 (D.S f N)) + 2 * β * Real.log 2 := by
        simp only [ε, hXint]
      rw [e]
      refine (hmN k hk).trans ?_
      have hpos : 0 < Mr / 4 := by positivity
      have hx : 0 < ‖freqPt D.L k‖ := lt_trans hpos hk'.1
      have hh := M.model.design.h_pos N
      have h1 : ‖freqPt D.L k‖ ^ (-m) ≤ 4 ^ m * Mr ^ (-m) := by
        refine (Real.rpow_le_rpow_of_nonpos hpos hk'.1.le (by linarith)).trans (le_of_eq ?_)
        rw [Real.div_rpow hM.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4)]
        field_simp
      have h2 : (D.h N * ‖freqPt D.L k‖) ^ (2 * β) ≤ (D.h N * Mr) ^ (2 * β) :=
        Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left (by linarith [hk'.2]) hh.le) (by linarith)
      have hA : 0 ≤ Mr ^ (-m) := Real.rpow_nonneg hM.le _
      have hB : 0 ≤ (D.h N * Mr) ^ (2 * β) := Real.rpow_nonneg (by positivity) _
      have h4 : (1 : ℝ) ≤ 4 ^ m := Real.one_le_rpow (by norm_num) hm
      calc Cm * (‖freqPt D.L k‖ ^ (-m) + (D.h N * ‖freqPt D.L k‖) ^ (2 * β))
          ≤ |Cm| * (‖freqPt D.L k‖ ^ (-m) + (D.h N * ‖freqPt D.L k‖) ^ (2 * β)) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ |Cm| * (4 ^ m * Mr ^ (-m) + (D.h N * Mr) ^ (2 * β)) :=
            mul_le_mul_of_nonneg_left (add_le_add h1 h2) (abs_nonneg _)
        _ ≤ |Cm| * (4 ^ m + 1) * (Mr ^ (-m) + (D.h N * Mr) ^ (2 * β)) := by
            have := abs_nonneg Cm
            nlinarith [mul_nonneg this hA, mul_nonneg this hB, mul_nonneg (mul_nonneg this hA) (sub_nonneg.2 h4)]
    have havg : |(R.card : ℝ)⁻¹ * ∑ k ∈ R, ε k| ≤ |Cm| * (4 ^ m + 1) * (Mr ^ (-m) + (D.h N * Mr) ^ (2 * β)) := by
      rw [abs_mul, abs_inv, Nat.abs_cast, inv_mul_le_iff₀ hN]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum hε).trans (le_of_eq ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [abs_mul, abs_neg, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.log 2)]
    calc (2 * Real.log 2)⁻¹ * |(R.card : ℝ)⁻¹ * ∑ k ∈ R, ε k|
        ≤ (2 * Real.log 2)⁻¹ * (|Cm| * (4 ^ m + 1) * (Mr ^ (-m) + (D.h N * Mr) ^ (2 * β))) :=
          mul_le_mul_of_nonneg_left havg (by positivity)
      _ = _ := by ring

end GridModelD

end Microergodic
