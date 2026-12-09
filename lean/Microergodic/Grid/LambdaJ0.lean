import Mathlib
import Microergodic.Grid.Theorem5bModel2

/-!
# Lemma `lem:gridlambda` narrowed to the `j = 0` term
(paper: Section `app:gridbeta`, Lemma `lem:gridlambda`: "The terms `j ≥ 1` are
`O(|k|^{-γ_j}{1+log(1/h)})`, which is of the form of `r^h_k`")

`λ^h(k) = μ_0∂_βB^h_0(k)/B^h_0(k) + ∑_{j≥1}μ_j∂_βB^h_j(k)/B^h_0(k)`. The terms `j ≥ 1` are bounded from the model
(`abs_iteratedDeriv_Bb_le`, `B0_lower_unif` of `Grid.BetaDerivatives`: `|∂_βB^h_j(k)/B^h_0(k)| ≤ C(1+|k|)^{-γ_j}ℓ_N`, and
`ℓ_N ≤ C(1 + |log h|)`), so the expansion of `GridLambdaFacts` reduces to the expansion of the `j = 0` term,
the gridded log-commutator for `b_0` alone (`GridLambda0.expansion0`):
`|∂_βB^h_0(k)/B^h_0(k) + 2log|k| - L_c(hk)| ≤ C|k|^{-δ}{1 + |log h|}`.

Main result: `GridModelD.gridLambdaFacts_of : GridLambda0 … → GridLambdaFacts …`, and `thm_grid_b_Y0`.
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean Finset Metric
open scoped Real Topology

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d J : ℕ}

/-- **Lemma `lem:gridlambda`, narrowed**: the expansion of the `j = 0` term `∂_βB^h_0/B^h_0` and the gradient
bound on `λ^h`. -/
structure GridLambda0 (D : GridDesign d J) (bF : ℝ → Fin (J + 1) → Freq d → ℝ) (e₀ ℓ₀ : Freq d → ℝ)
    (β : ℝ) (μ : Fin (J + 1) → ℝ) : Prop where
  /-- `∂_βB^h_0(k)/B^h_0(k) = -{2log|k| - L_c(hk)} + O(|k|^{-δ}{1 + |log h|})` -/
  expansion0 : ∃ δ : ℝ, 0 < δ ∧ ∃ C, ∀ N, ∀ k ∈ D.K N,
    |D.dBb bF β N 0 k / D.Bb bF β N 0 k + (2 * Real.log ‖freqPt D.L k‖ - Lc e₀ ℓ₀ β (D.h N • freqPt D.L k))| ≤
      C * ‖freqPt D.L k‖ ^ (-δ) * (1 + |Real.log (D.h N)|)
  /-- `|∇_kλ^h(k)| ≤ C|k|^{-1}`, integrated along `[k, ℓ]` (the field `grad` of `GridLambdaFacts`) -/
  grad : ∃ C, ∀ N, ∀ k ∈ D.K N, ∀ l ∈ D.K N,
    ‖latticePt d (2 * π / D.L) (k - l)‖ ≤ ‖latticePt d (2 * π / D.L) k‖ / 2 →
    |D.lamH bF β μ N k - D.lamH bF β μ N l| ≤
      C * ‖latticePt d (2 * π / D.L) (k - l)‖ * (1 + ‖latticePt d (2 * π / D.L) k‖)⁻¹

namespace GridModelD

variable {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ}
  {𝓑 : Set ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : GridModelD D f μ bF eF ℓ 𝓑 β γ γR)
include M

/-- `ℓ_N ≤ (1 + log(1+cπ))(1 + |log h|)` for `h ≤ 1`. -/
lemma LN_le {N : ℕ} (hh1 : D.h N ≤ 1) :
    D.LN N ≤ (1 + Real.log (1 + D.c * π)) * (1 + |Real.log (D.h N)|) := by
  have hh := M.model.design.h_pos N
  have hc := M.model.design.c_pos
  have hcπ : 0 < D.c * π := mul_pos hc Real.pi_pos
  have hl0 : 0 ≤ Real.log (1 + D.c * π) := Real.log_nonneg (by linarith)
  have habs : |Real.log (D.h N)| = Real.log (D.h N)⁻¹ := by
    rw [Real.log_inv, abs_of_nonpos (Real.log_nonpos hh.le hh1)]
  have h1 : 1 + D.R N ≤ (1 + D.c * π) * (D.h N)⁻¹ := by
    rw [show D.R N = D.c * π / D.h N from rfl, div_eq_mul_inv, add_mul, one_mul]
    have : 1 ≤ (D.h N)⁻¹ := one_le_inv₀ hh |>.2 hh1
    nlinarith
  have h2 : Real.log (1 + D.R N) ≤ Real.log (1 + D.c * π) + Real.log (D.h N)⁻¹ := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by have := M.P.R_pos N; positivity) h1
  have h3 : 0 ≤ Real.log (D.h N)⁻¹ := by rw [← habs]; exact abs_nonneg _
  unfold GridDesign.LN
  rw [habs]
  nlinarith

/-- **The terms `j ≥ 1`**: `|∂_βB^h_j(k)/B^h_0(k)| ≤ C|k|^{-γ_j}(1 + |log h|)` on `𝒦_N`, for all `N`. -/
lemma dBb_ratio_le (j : Fin (J + 1)) : ∃ C, ∀ N, ∀ k ∈ D.K N,
    |D.dBb bF β N j k / D.Bb bF β N 0 k| ≤ C * (‖freqPt D.L k‖ ^ (-γ j) * (1 + |Real.log (D.h N)|)) := by
  obtain ⟨ε, hε, hεβ, hεd, hεB⟩ := M.exists_radius
  obtain ⟨C, hC0, hC⟩ := M.abs_iteratedDeriv_Bb_le hε.le hεβ hεd hεB
  obtain ⟨c, hc, hB0⟩ := M.B0_lower_unif hε.le hεβ hεd hεB
  have hK := M.model.design.K0_pos
  have hγ := M.gamma_nonneg' j
  set A := 1 + Real.log (1 + D.c * π)
  have hev : ∀ᶠ N in atTop, ∀ k ∈ D.K N,
      |D.dBb bF β N j k / D.Bb bF β N 0 k| ≤ (C / c * A) * (‖freqPt D.L k‖ ^ (-γ j) * (1 + |Real.log (D.h N)|)) := by
    filter_upwards [hC, hB0, M.model.design.h_tendsto.eventually (ge_mem_nhds one_pos)] with N hN hN0 hh1 k hk
    have h1 := hN 1 (by norm_num) β (mem_ball_self hε) j k hk
    have h0 := hN0 β (mem_closedBall_self hε.le) k hk
    rw [iteratedDeriv_one] at h1
    have hx : 0 < ‖freqPt D.L k‖ := lt_of_lt_of_le hK (norm_freq_bounds D M.model.design.L_pos hk).1
    set x := ‖freqPt D.L k‖
    have hp : 0 < (1 + x) ^ (-(2 * β)) := Real.rpow_pos_of_pos (by positivity) _
    have hBpos : 0 < D.Bb bF β N 0 k := lt_of_lt_of_le (mul_pos hc hp) h0
    have hLN := M.LN_le hh1
    have hLN0 : 0 ≤ D.LN N := (zero_le_one.trans (M.one_le_LN N))
    rw [abs_div, abs_of_pos hBpos, div_le_iff₀ hBpos]
    have e : (1 + x) ^ (-(2 * β + γ j)) = (1 + x) ^ (-γ j) * (1 + x) ^ (-(2 * β)) := by
      rw [← Real.rpow_add (by positivity)]; ring_nf
    have hxg : (1 + x) ^ (-γ j) ≤ x ^ (-γ j) := Real.rpow_le_rpow_of_nonpos hx (by linarith) (by linarith)
    have hxg0 : 0 ≤ (1 + x) ^ (-γ j) := Real.rpow_nonneg (by positivity) _
    calc |D.dBb bF β N j k| ≤ C * (1 + x) ^ (-(2 * β + γ j)) * D.LN N ^ 1 := by
          simpa [GridDesign.dBb] using h1
      _ = C / c * ((1 + x) ^ (-γ j) * D.LN N) * (c * (1 + x) ^ (-(2 * β))) := by
          rw [e, pow_one]; field_simp
      _ ≤ C / c * (x ^ (-γ j) * (A * (1 + |Real.log (D.h N)|))) * D.Bb bF β N 0 k := by
          have hA0 : 0 ≤ A * (1 + |Real.log (D.h N)|) := le_trans hLN0 hLN
          have hxg' : 0 ≤ x ^ (-γ j) := Real.rpow_nonneg hx.le _
          refine mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul hxg hLN hLN0 hxg') (by positivity)) h0
            (by positivity) (by positivity)
      _ = C / c * A * (x ^ (-γ j) * (1 + |Real.log (D.h N)|)) * D.Bb bF β N 0 k := by ring
  have hw : ∀ N, ∀ k ∈ D.K N, 0 < ‖freqPt D.L k‖ ^ (-γ j) * (1 + |Real.log (D.h N)|) := fun N k hk =>
    mul_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le hK (norm_freq_bounds D M.model.design.L_pos hk).1) _)
      (by positivity)
  obtain ⟨C', hC'⟩ := forall_of_eventually_bound_zero D.K (fun N k => D.dBb bF β N j k / D.Bb bF β N 0 k)
    (fun N k => ‖freqPt D.L k‖ ^ (-γ j) * (1 + |Real.log (D.h N)|)) (fun N k hk => (hw N k hk).le)
    (fun N k hk h0 => absurd h0 (hw N k hk).ne') hev
  exact ⟨C', hC'⟩

/-- **`GridLambdaFacts` from the `j = 0` expansion** and the gradient bound. -/
theorem gridLambdaFacts_of (G : GridLambda0 D bF (eF β 0) (ℓ β 0) β μ) :
    GridLambdaFacts D bF (eF β 0) (ℓ β 0) β μ where
  grad := G.grad
  expansion := by
    obtain ⟨δ, hδ, C0, hC0⟩ := G.expansion0
    have hK := M.model.design.K0_pos
    -- the smallest positive exponent
    set g1 : ℝ := if hJ : 0 < J then γ ⟨1, by omega⟩ else 1
    have hg1 : 0 < g1 := by
      simp only [g1]; split_ifs with hJ
      · rw [← M.model.gamma_zero]; exact M.model.gamma_mono (Fin.mk_lt_mk.2 (by norm_num))
      · exact one_pos
    have hg1j : ∀ i : Fin J, g1 ≤ γ i.succ := fun i => by
      have hJ : 0 < J := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
      simp only [g1, hJ, ↓reduceDIte]
      exact M.model.gamma_mono.monotone (Fin.mk_le_mk.2 (by simp))
    set δ' := min δ g1
    have hδ' : 0 < δ' := lt_min hδ hg1
    choose Cj hCj using fun i : Fin J => M.dBb_ratio_le i.succ
    -- `|k|^{-a} ≤ K₀^{-(a-δ')}|k|^{-δ'}` for `a ≥ δ'`
    have hpow : ∀ a : ℝ, δ' ≤ a → ∀ x : ℝ, D.K₀ ≤ x → x ^ (-a) ≤ D.K₀ ^ (-(a - δ')) * x ^ (-δ') := by
      intro a ha x hx
      have hx0 : 0 < x := lt_of_lt_of_le hK hx
      rw [show -a = -(a - δ') + -δ' by ring, Real.rpow_add hx0]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hK hx (by linarith))
        (Real.rpow_nonneg hx0.le _)
    refine ⟨δ', hδ', |μ 0| * |C0| * D.K₀ ^ (-(δ - δ')) +
      ∑ i : Fin J, |μ i.succ| * |Cj i| * D.K₀ ^ (-(γ i.succ - δ')), fun N k hk => ?_⟩
    have hx := (norm_freq_bounds D M.model.design.L_pos hk).1
    set x := ‖freqPt D.L k‖
    have hx0 : 0 < x := lt_of_lt_of_le hK hx
    set Lh := 1 + |Real.log (D.h N)|
    have hLh : 0 ≤ Lh := by positivity
    have hxd : 0 ≤ x ^ (-δ') := Real.rpow_nonneg hx0.le _
    have hsplit : D.lamH bF β μ N k + μ 0 * (2 * Real.log x - Lc (eF β 0) (ℓ β 0) β (D.h N • freqPt D.L k)) =
        μ 0 * (D.dBb bF β N 0 k / D.Bb bF β N 0 k +
          (2 * Real.log x - Lc (eF β 0) (ℓ β 0) β (D.h N • freqPt D.L k))) +
        ∑ i : Fin J, μ i.succ * (D.dBb bF β N i.succ k / D.Bb bF β N 0 k) := by
      simp only [GridDesign.lamH, Fin.sum_univ_succ, mul_div_assoc]; ring
    rw [hsplit]
    have t0 : |μ 0 * (D.dBb bF β N 0 k / D.Bb bF β N 0 k +
        (2 * Real.log x - Lc (eF β 0) (ℓ β 0) β (D.h N • freqPt D.L k)))| ≤
        |μ 0| * |C0| * D.K₀ ^ (-(δ - δ')) * x ^ (-δ') * Lh := by
      rw [abs_mul]
      have h := (hC0 N k hk).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C0)
        (Real.rpow_nonneg hx0.le _)) hLh)
      have h2 := hpow δ (min_le_left _ _) x hx
      calc |μ 0| * |D.dBb bF β N 0 k / D.Bb bF β N 0 k +
            (2 * Real.log x - Lc (eF β 0) (ℓ β 0) β (D.h N • freqPt D.L k))|
          ≤ |μ 0| * (|C0| * x ^ (-δ) * Lh) := mul_le_mul_of_nonneg_left h (abs_nonneg _)
        _ ≤ |μ 0| * (|C0| * (D.K₀ ^ (-(δ - δ')) * x ^ (-δ')) * Lh) := by gcongr
        _ = _ := by ring
    have tj : ∀ i : Fin J, |μ i.succ * (D.dBb bF β N i.succ k / D.Bb bF β N 0 k)| ≤
        |μ i.succ| * |Cj i| * D.K₀ ^ (-(γ i.succ - δ')) * x ^ (-δ') * Lh := by
      intro i
      rw [abs_mul]
      have h := (hCj i N k hk).trans (mul_le_mul_of_nonneg_right (le_abs_self (Cj i))
        (mul_nonneg (Real.rpow_nonneg hx0.le _) hLh))
      have h2 := hpow (γ i.succ) ((min_le_right _ _).trans (hg1j i)) x hx
      calc |μ i.succ| * |D.dBb bF β N i.succ k / D.Bb bF β N 0 k|
          ≤ |μ i.succ| * (|Cj i| * (x ^ (-γ i.succ) * Lh)) := mul_le_mul_of_nonneg_left h (abs_nonneg _)
        _ ≤ |μ i.succ| * (|Cj i| * ((D.K₀ ^ (-(γ i.succ - δ')) * x ^ (-δ')) * Lh)) := by gcongr
        _ = _ := by ring
    have hsum := (Finset.abs_sum_le_sum_abs (fun i : Fin J => μ i.succ *
      (D.dBb bF β N i.succ k / D.Bb bF β N 0 k)) Finset.univ).trans (Finset.sum_le_sum fun i _ => tj i)
    refine (abs_add_le _ _).trans ((add_le_add t0 hsum).trans (le_of_eq ?_))
    rw [add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]

end GridModelD

/-- **Theorem `thm:grid`(b)** from the model, the narrowed Lemma `lem:gridlambda` (`GridLambda0`: the `j = 0`
log-commutator expansion and the gradient bound) and `MeasOffB`, for `0 < m ≤ min(2, γ_{J+1}, γ_j (j ≥ 1))`. -/
theorem thm_grid_b_Y0 (D : GridDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ) (𝓑 : Set ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ)
    (M : GridModelD D f μ bF eF ℓ 𝓑 β γ γR) {m η : ℝ} (hm : 0 < m) (hm2 : m ≤ 2) (hmR : m ≤ γR)
    (hmj : ∀ j, j ≠ 0 → m ≤ γ j)
    (hw : (d : ℝ) / (8 * β) < η ∧ η < min (1 / 2) (1 - d / (4 * m)))
    (G : GridLambda0 D bF (eF β 0) (ℓ β 0) β μ) (hoff : MeasOffB bF 𝓑)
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
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.aE (D.lamC bF β μ) N))
        (WithLp.toLp 2 (D.errE bF (D.pilotRatio η) β μ N (ξ N ω).ofLp)))
      atTop Y P P' :=
  thm_grid_b_Y D f μ bF eF ℓ 𝓑 β γ γR M hm hm2 hmR hmj hw (M.gridLambdaFacts_of G) hoff ξ hξ hY

end Microergodic
