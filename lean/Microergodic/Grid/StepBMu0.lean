import Mathlib
import Microergodic.Grid.StepsCDProbability

/-!
# Step (b) on the grid: the field `mu0` of `GridOneStepCoreM`
(paper: proof of Proposition `prop:onestep`, (b): "`δμ_0 = O_P(δβ log N + N^{-d/2})`"; "since `μ̃`
uses the random `β̃` … the stochastic part of these bounds needs uniformity in `β'`"; Section `app:gridbeta`)

The gridded version of `Theorem4.StepBMu0`: the crude uniform-in-`β'` bound of (b),
`c_N D_N^{1/2}(μ̃(β̃) - μ) = o_P(1)` for deterministic `c_N → 0` with
`c_N√#𝒦_N log N = O(N^{d/4}(log N)^{3/2})` (`GridModelD.sqrtD_muAt_sub_isLittleOP`), and from it
`log N(μ̃_0 - μ_0) = o_P(1)` (`GridModelD.mu0_of_pilot`), from the pilot rate alone, under `GridModelD`.
The uniform Gram matrix and the uniform fluctuation use the coefficient bounds `GCoefBounds` (`Grid.StepsCDTaylor`); the oracle
is Theorem `thm:grid`(a) (`thm_grid_a_full`); the crude fluctuation bound uses `E Z⁰_k ≤ C` (`Grid.StepsCDProbability`).
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean Finset Metric Asymptotics
open scoped Real Topology ENNReal

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d J : ℕ}

namespace GridModelD

variable {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ}
  {𝓑 : Set ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : GridModelD D f μ bF eF ℓ 𝓑 β γ γR)
include M

/-- **The perturbation bounds on `𝒦_N`** (from `coef_jets`), eventually in `N`. -/
lemma perturb_K : ∃ ε₀ > 0, ∃ K ≥ 0, ∀ᶠ N in atTop, ∀ b, |b - β| < ε₀ →
    (1 + D.R N) ^ (2 * |b - β|) ≤ 2 → |b - β| * (1 + Real.log (1 + D.R N)) ≤ 1 → ∀ k ∈ D.K N,
    0 < D.Bb bF b N 0 k ∧ (∀ i, |D.a N k i| ≤ K) ∧
    (∀ i, |D.ab bF b N k i * (D.B0 N k / D.Bb bF b N 0 k) - D.a N k i| ≤
      K * (|b - β| * (1 + Real.log (1 + D.R N))) * ‖freqPt D.L k‖ ^ (-γ i)) ∧
    (∀ i j, |D.ab bF b N k i * D.ab bF b N k j - D.a N k i * D.a N k j| ≤
      K * (|b - β| * (1 + Real.log (1 + D.R N))) * (‖freqPt D.L k‖ ^ (-γ i) * ‖freqPt D.L k‖ ^ (-γ j))) ∧
    (∀ i j, |D.ab bF b N k i * D.ab bF b N k j - D.a N k i * D.a N k j| ≤
      K * (|b - β| * (1 + Real.log (1 + D.R N))) * ‖freqPt D.L k‖ ^ (-γ i)) := by
  obtain ⟨ε₀, hε₀, C, hC0, φ1, g1, lam1, ψ1, hCB⟩ := M.coef_jets
  refine ⟨ε₀, hε₀, 2 * C ^ 2 + C, by positivity, ?_⟩
  filter_upwards [hCB] with N hN b hb hx2 hpL k hk
  have hR := (M.P.R_pos N).le
  obtain ⟨-, -, hkR0⟩ := (mem_freqSet M.P.design.L_pos).1 hk
  have hkR : ‖freqPt D.L k‖ ≤ D.R N := hkR0
  have hk0 := M.P.freq_pos hk
  set x := 1 + ‖freqPt D.L k‖
  have hx1 : 1 ≤ x := by simp only [x]; linarith
  have hx2' : x ^ (2 * |b - β|) ≤ 2 :=
    (Real.rpow_le_rpow (by linarith) (show x ≤ 1 + D.R N by simp only [x]; linarith) (by positivity)).trans hx2
  have hpL' : D.LN N * |b - β| ≤ 1 := by rw [mul_comm]; exact hpL
  have CB := hN b hb k hk (D.LN N) le_rfl hpL' hx2'
  set p := |b - β| * (1 + Real.log (1 + D.R N))
  have hp0 : 0 ≤ p := mul_nonneg (abs_nonneg _)
    (by have := Real.log_nonneg (show (1:ℝ) ≤ 1 + D.R N by linarith); linarith)
  have hpe : D.LN N * |b - β| = p := by simp only [p, GridDesign.LN]; ring
  have hxk : ∀ i, x ^ (-γ i) ≤ ‖freqPt D.L k‖ ^ (-γ i) := fun i =>
    Real.rpow_le_rpow_of_nonpos hk0 (by simp only [x]; linarith) (by linarith [M.gamma_nonneg' i])
  have hx0 : ∀ i, 0 ≤ x ^ (-γ i) := fun i => Real.rpow_nonneg (by linarith) _
  have hx1' : ∀ i, x ^ (-γ i) ≤ 1 := fun i =>
    Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith [M.gamma_nonneg' i])
  have hab : ∀ i, |D.ab bF b N k i| ≤ C := fun i => (CB.ab_le i).trans (mul_le_of_le_one_right hC0 (hx1' i))
  have ha : ∀ i, |D.a N k i| ≤ C := fun i => (CB.a_le i).trans (mul_le_of_le_one_right hC0 (hx1' i))
  have hprod : ∀ i j, |D.ab bF b N k i * D.ab bF b N k j - D.a N k i * D.a N k j| ≤
      2 * C ^ 2 * p * (x ^ (-γ i) * x ^ (-γ j)) := by
    intro i j
    have e : D.ab bF b N k i * D.ab bF b N k j - D.a N k i * D.a N k j =
        (D.ab bF b N k i - D.a N k i) * D.ab bF b N k j + D.a N k i * (D.ab bF b N k j - D.a N k j) := by ring
    rw [e]
    have h1 := CB.ab_sub i
    have h2 := CB.ab_sub j
    rw [hpe] at h1 h2
    have hai := CB.a_le i
    have habj := CB.ab_le j
    calc |(D.ab bF b N k i - D.a N k i) * D.ab bF b N k j + D.a N k i * (D.ab bF b N k j - D.a N k j)|
        ≤ |D.ab bF b N k i - D.a N k i| * |D.ab bF b N k j| + |D.a N k i| * |D.ab bF b N k j - D.a N k j| := by
          refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
      _ ≤ (C * x ^ (-γ i) * p) * (C * x ^ (-γ j)) + (C * x ^ (-γ i)) * (C * x ^ (-γ j) * p) := by
          gcongr
      _ = 2 * C ^ 2 * p * (x ^ (-γ i) * x ^ (-γ j)) := by ring
  refine ⟨CB.pos, fun i => (ha i).trans (by nlinarith), fun i => ?_, fun i j => ?_, fun i j => ?_⟩
  · have h := CB.jφ i |>.hd
    simp only [sub_zero] at h
    rw [hpe] at h
    calc |D.ab bF b N k i * (D.B0 N k / D.Bb bF b N 0 k) - D.a N k i|
        = |D.B0 N k / D.Bb bF b N 0 k * D.ab bF b N k i - D.a N k i| := by ring_nf
      _ ≤ C * x ^ (-γ i) * p := h
      _ ≤ (2 * C ^ 2 + C) * p * ‖freqPt D.L k‖ ^ (-γ i) := by
          have : C * x ^ (-γ i) * p ≤ C * ‖freqPt D.L k‖ ^ (-γ i) * p :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hxk i) hC0) hp0
          nlinarith [mul_nonneg (mul_nonneg (sq_nonneg C) hp0) (Real.rpow_nonneg hk0.le (-γ i))]
  · refine (hprod i j).trans ?_
    have : x ^ (-γ i) * x ^ (-γ j) ≤ ‖freqPt D.L k‖ ^ (-γ i) * ‖freqPt D.L k‖ ^ (-γ j) :=
      mul_le_mul (hxk i) (hxk j) (hx0 j) (Real.rpow_nonneg hk0.le _)
    have h0 : 0 ≤ ‖freqPt D.L k‖ ^ (-γ i) * ‖freqPt D.L k‖ ^ (-γ j) :=
      mul_nonneg (Real.rpow_nonneg hk0.le _) (Real.rpow_nonneg hk0.le _)
    calc 2 * C ^ 2 * p * (x ^ (-γ i) * x ^ (-γ j)) ≤ 2 * C ^ 2 * p *
          (‖freqPt D.L k‖ ^ (-γ i) * ‖freqPt D.L k‖ ^ (-γ j)) := by gcongr
      _ ≤ (2 * C ^ 2 + C) * p * (‖freqPt D.L k‖ ^ (-γ i) * ‖freqPt D.L k‖ ^ (-γ j)) := by
          gcongr; linarith
  · refine (hprod i j).trans ?_
    have : x ^ (-γ i) * x ^ (-γ j) ≤ ‖freqPt D.L k‖ ^ (-γ i) :=
      (mul_le_of_le_one_right (hx0 i) (hx1' j)).trans (hxk i)
    calc 2 * C ^ 2 * p * (x ^ (-γ i) * x ^ (-γ j)) ≤ 2 * C ^ 2 * p * ‖freqPt D.L k‖ ^ (-γ i) := by gcongr
      _ ≤ (2 * C ^ 2 + C) * p * ‖freqPt D.L k‖ ^ (-γ i) := by
          have := Real.rpow_nonneg hk0.le (-γ i)
          gcongr; linarith

/-- **The envelope**: `∑_{k ∈ 𝒦_N}|k|^{-2γ_i} ≤ B D_{N,ii}` eventually. -/
lemma envelope : ∃ B ≥ 0, ∀ᶠ N in atTop, ∀ i,
    ∑ k ∈ D.K N, ‖freqPt D.L k‖ ^ (-(2 * γ i)) ≤ B * gramDiag (D.K N) (D.a N) i := by
  have W := M.P.gridWindowFacts
  have X := M.P.expansion_of_smoothing W M.P.gridJetSmoothing
  have h : ∀ i, ∃ B ≥ 0, ∀ᶠ N in atTop,
      ∑ k ∈ D.K N, ‖freqPt D.L k‖ ^ (-(2 * γ i)) ≤ B * gramDiag (D.K N) (D.a N) i := by
    intro i
    obtain ⟨B, hB⟩ := env_mass_freqSet M.model.d_pos M.P.design.L_pos M.P.design.K0_pos (M.gamma_nonneg' i)
      (by linarith [M.model.gamma_le i]) M.P.R_tendsto (M.P.diag_envRate X i)
    refine ⟨max B 0, le_max_right _ _, ?_⟩
    filter_upwards [hB] with N hN
    refine hN.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sum_nonneg fun _ _ => sq_nonneg _))
  choose B hB0 hB using h
  refine ⟨∑ i, B i, sum_nonneg fun i _ => hB0 i, ?_⟩
  filter_upwards [eventually_all.2 hB] with N hN i
  refine (hN i).trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _))
  exact single_le_sum (f := B) (fun j _ => hB0 j) (mem_univ i)

/-- `D_{N,ii} > 0` eventually. -/
lemma diag_pos : ∀ᶠ N in atTop, ∀ i, 0 < gramDiag (D.K N) (D.a N) i := by
  have W := M.P.gridWindowFacts
  have X := M.P.expansion_of_smoothing W M.P.gridJetSmoothing
  refine eventually_all.2 fun i => ?_
  obtain ⟨c, hc, hD⟩ := M.P.diag_envRate X i
  have hR := M.P.R_tendsto
  filter_upwards [hD, hR.eventually_gt_atTop 1] with N hN hR1
  refine lt_of_lt_of_le (mul_pos hc ?_) hN
  unfold envRate
  split_ifs
  · exact Real.rpow_pos_of_pos (lt_trans one_pos hR1) _
  · exact Real.log_pos hR1

/-- `#𝒦_N ≥ cR_N^d`. -/
lemma card_K_lower : ∃ c > 0, ∀ᶠ N in atTop, c * D.R N ^ d ≤ ((D.K N).card : ℝ) := by
  obtain ⟨c, hc, h⟩ := M.D00_lower (bF := bF)
  exact ⟨c, hc, h.mono fun N hN => by rwa [GridDesign.gramDiag_aE_zero, M.gramDiag_a_zero] at hN⟩

variable {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
  [∀ N, IsProbabilityMeasure (P N)] (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
  (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N))
include hξ

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1000000 in
/-- **Step (b), uniformly in `β'`, on the grid**: the crude bound `c_N D_N^{1/2}(μ̃(β̃) - μ) = o_P(1)`. -/
theorem sqrtD_muAt_sub_isLittleOP {βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ}
    (hpil : IsLittleOP P atTop (fun N ω => βt N (ξ N ω).ofLp - β) (fun N => pilotRate d (D.R N)))
    {c : ℕ → ℝ} (hc0 : ∀ᶠ N in atTop, 0 ≤ c N) (hc : Tendsto c atTop (𝓝 0))
    (hcp : (fun N => c N * √((D.K N).card : ℝ) * (1 + Real.log (1 + D.R N))) =O[atTop]
      fun N => (pilotRate d (D.R N))⁻¹) :
    IsLittleOP P atTop
      (fun N ω => (WithLp.toLp 2 (c N • (sqrtD (D.K N) (D.a N) *ᵥ
        (D.muAt bF (βt N (ξ N ω).ofLp) N (ξ N ω).ofLp - μ))) : EuclideanSpace ℝ (Fin (J + 1)))) 1 := by
  have hd : 0 < d := M.model.d_pos
  have hR := M.P.R_tendsto
  have W := M.P.gridWindowFacts
  have X := M.P.expansion_of_smoothing W M.P.gridJetSmoothing
  set Ginf := gridGc (eF β) β γ D.c
  have hGN : Tendsto (fun N => normGram (D.K N) (D.a N)) atTop (𝓝 Ginf) := M.P.normGram_tendsto_of_expansion W X
  have hGpos : Ginf.PosDef := M.P.gram_posDef
  -- the pilot step
  obtain ⟨ε, hε0, hlog, hε2, hPε, -, hεo⟩ :=
    pilot_eps_le_two (P := P) (by exact_mod_cast hd : (0 : ℝ) < d) hR hpil
  obtain ⟨ε₀, hε₀, K, hK0, hpert⟩ := M.perturb_K
  obtain ⟨B, hB0, hB⟩ := M.envelope
  obtain ⟨cK, hcK, hcard⟩ := M.card_K_lower
  obtain ⟨CZ, hCZ0', hCZ⟩ := M.meanZ_le
  set ℓN : ℕ → ℝ := fun N => 1 + Real.log (1 + D.R N) with hℓN
  set nK : ℕ → ℝ := fun N => ((D.K N).card : ℝ) with hnK
  set Dg : ℕ → Fin (J + 1) → ℝ := fun N i => gramDiag (D.K N) (D.a N) i with hDg
  set Mμ : ℝ := ∑ j, |μ j| with hMμ
  have hMμ0 : 0 ≤ Mμ := sum_nonneg fun j _ => abs_nonneg _
  -- deterministic rates
  have hlogR : Tendsto (fun N => Real.log (D.R N)) atTop atTop := Real.tendsto_log_atTop.comp hR
  have hℓ0 : ∀ᶠ N in atTop, 0 ≤ ℓN N := by
    filter_upwards [hR.eventually_ge_atTop 0] with N hN
    have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + D.R N by linarith); simp only [ℓN]; linarith
  have hεlog2 : Tendsto (fun N => ε N * ℓN N * Real.log (D.R N)) atTop (𝓝 0) := by
    have h2 := (hlog 2).const_mul 3
    rw [mul_zero] at h2
    refine squeeze_zero' ?_ ?_ h2
    · filter_upwards [hℓ0, hlogR.eventually_ge_atTop 0] with N hN hl
      have := hε0 N; positivity
    · filter_upwards [hR.eventually_ge_atTop 2, hlogR.eventually_ge_atTop 1] with N hN hl
      have h3 : ℓN N ≤ 3 * Real.log (D.R N) := by
        simp only [ℓN]
        have h2R : 1 + D.R N ≤ D.R N ^ 2 := by nlinarith
        have := Real.log_le_log (by linarith) h2R
        rw [Real.log_pow] at this; push_cast at this; linarith
      rw [Real.rpow_two]
      have he := hε0 N
      calc ε N * ℓN N * Real.log (D.R N) = (ε N * Real.log (D.R N)) * ℓN N := by ring
        _ ≤ (ε N * Real.log (D.R N)) * (3 * Real.log (D.R N)) :=
            mul_le_mul_of_nonneg_left h3 (mul_nonneg he (by linarith))
        _ = 3 * (ε N * Real.log (D.R N) ^ 2) := by ring
  have hεℓ : Tendsto (fun N => ε N * ℓN N) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hεlog2
    · filter_upwards [hℓ0] with N hN; exact mul_nonneg (hε0 N) hN
    · filter_upwards [hℓ0, hlogR.eventually_ge_atTop 1] with N hN hl
      exact le_mul_of_one_le_right (mul_nonneg (hε0 N) hN) hl
  have hε : Tendsto ε atTop (𝓝 0) := by simpa using hlog 0
  -- the good `N`
  have hdet : ∀ᶠ N in atTop, IsUnit (normGram (D.K N) (D.a N)).det := by
    have h := ((continuous_id.matrix_det).tendsto Ginf).comp hGN
    filter_upwards [h.eventually (isOpen_ne.mem_nhds hGpos.det_pos.ne')] with N hN
    exact isUnit_iff_ne_zero.2 hN
  have hDpos : ∀ᶠ N in atTop, ∀ i, 0 < Dg N i := M.diag_pos
  have hnKpos : ∀ᶠ N in atTop, 0 < nK N := by
    filter_upwards [hcard] with N hN
    exact lt_of_lt_of_le (mul_pos hcK (pow_pos (M.P.R_pos N) d)) hN
  have hgood : ∀ᶠ N in atTop, ε N < ε₀ ∧ (1 + D.R N) ^ (2 * ε N) ≤ 2 ∧ ε N * ℓN N ≤ 1 ∧
      (∀ i, 0 < Dg N i) ∧ (∀ i, ∑ k ∈ D.K N, ‖freqPt D.L k‖ ^ (-(2 * γ i)) ≤ B * Dg N i) ∧ 0 < nK N ∧
      IsUnit (normGram (D.K N) (D.a N)).det ∧ 0 ≤ Real.log (D.R N) ∧ 0 ≤ ℓN N ∧
      (∀ b, |b - β| < ε₀ → (1 + D.R N) ^ (2 * |b - β|) ≤ 2 → |b - β| * (1 + Real.log (1 + D.R N)) ≤ 1 →
        ∀ k ∈ D.K N, 0 < D.Bb bF b N 0 k ∧ (∀ i, |D.a N k i| ≤ K) ∧
        (∀ i, |D.ab bF b N k i * (D.B0 N k / D.Bb bF b N 0 k) - D.a N k i| ≤
          K * (|b - β| * (1 + Real.log (1 + D.R N))) * ‖freqPt D.L k‖ ^ (-γ i)) ∧
        (∀ i j, |D.ab bF b N k i * D.ab bF b N k j - D.a N k i * D.a N k j| ≤
          K * (|b - β| * (1 + Real.log (1 + D.R N))) * (‖freqPt D.L k‖ ^ (-γ i) * ‖freqPt D.L k‖ ^ (-γ j))) ∧
        (∀ i j, |D.ab bF b N k i * D.ab bF b N k j - D.a N k i * D.a N k j| ≤
          K * (|b - β| * (1 + Real.log (1 + D.R N))) * ‖freqPt D.L k‖ ^ (-γ i))) := by
    filter_upwards [hε.eventually (Iio_mem_nhds hε₀), hε2, hεℓ.eventually (Iic_mem_nhds one_pos), hDpos, hB,
      hnKpos, hdet, hlogR.eventually_ge_atTop 0, hℓ0, hpert] with N h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  -- the event `{|δβ| ≤ ε_N}`
  set A : ∀ N, Set (Ω N) := fun N => {ω | |βt N (ξ N ω).ofLp - β| ≤ ε N} with hAdef
  have hA : Tendsto (fun N => P N (A N)ᶜ) atTop (𝓝 0) := by
    refine hPε.congr fun N => ?_
    congr 1; ext ω; simp [A, not_le]
  -- the regime of `perturb_K` on the event
  have hreg : ∀ᶠ N in atTop, ∀ ω ∈ A N, |βt N (ξ N ω).ofLp - β| < ε₀ ∧ (1 + D.R N) ^ (2 * |βt N (ξ N ω).ofLp - β|) ≤ 2 ∧
      |βt N (ξ N ω).ofLp - β| * ℓN N ≤ 1 ∧ |βt N (ξ N ω).ofLp - β| * ℓN N ≤ ε N * ℓN N := by
    filter_upwards [hgood, hR.eventually_ge_atTop 0] with N hN hR0 ω hω
    obtain ⟨h1, h2, h3, -, -, -, -, -, h9, -⟩ := hN
    have hω' : |βt N (ξ N ω).ofLp - β| ≤ ε N := hω
    have h4 : |βt N (ξ N ω).ofLp - β| * ℓN N ≤ ε N * ℓN N := mul_le_mul_of_nonneg_right hω' h9
    refine ⟨lt_of_le_of_lt hω' h1, le_trans (Real.rpow_le_rpow_of_exponent_le (by linarith)
      (by linarith)) h2, h4.trans h3, h4⟩
  -- **the uniform Gram matrix**
  set Gp : (N : ℕ) → Ω N → Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ := fun N ω =>
    invSqrtD (D.K N) (D.a N) * gramOn (D.K N) (D.ab bF (βt N (ξ N ω).ofLp) N) * invSqrtD (D.K N) (D.a N) with hGp
  have hentry : ∀ᶠ N in atTop, ∀ ω ∈ A N, ∀ i j,
      |Gp N ω i j - normGram (D.K N) (D.a N) i j| ≤ K * (ε N * ℓN N) * B := by
    filter_upwards [hgood, hreg] with N hN hregN ω hω i j
    obtain ⟨-, -, -, hD, hBN, -, -, -, h9, hpertN⟩ := hN
    obtain ⟨hb1, hb2, hb3, hb4⟩ := hregN ω hω
    have hk := fun k hk => hpertN (βt N (ξ N ω).ofLp) hb1 hb2 hb3 k hk
    have hsi := Real.sqrt_pos.2 (hD i)
    have hsj := Real.sqrt_pos.2 (hD j)
    simp only [Gp]
    rw [conjGram_apply, normGram_apply', gramOn_apply', ← sub_div, ← sum_sub_distrib, abs_div,
      abs_of_pos (mul_pos hsi hsj), div_le_iff₀ (mul_pos hsi hsj)]
    have hcs := sum_rpow_mul_le_sqrt (D.K N) (fun k => ‖freqPt D.L k‖) (fun k => norm_nonneg _) (γ i) (γ j)
    have hKe : 0 ≤ K * (ε N * ℓN N) := mul_nonneg hK0 (mul_nonneg (hε0 N) h9)
    calc |∑ k ∈ D.K N, (D.ab bF (βt N (ξ N ω).ofLp) N k i * D.ab bF (βt N (ξ N ω).ofLp) N k j - D.a N k i * D.a N k j)|
        ≤ ∑ k ∈ D.K N, |D.ab bF (βt N (ξ N ω).ofLp) N k i * D.ab bF (βt N (ξ N ω).ofLp) N k j - D.a N k i * D.a N k j| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ D.K N, K * (ε N * ℓN N) * (‖freqPt D.L k‖ ^ (-γ i) * ‖freqPt D.L k‖ ^ (-γ j)) := by
          refine sum_le_sum fun k hkK => ((hk k hkK).2.2.2.1 i j).trans ?_
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb4 hK0)
            (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))
      _ = K * (ε N * ℓN N) * ∑ k ∈ D.K N, ‖freqPt D.L k‖ ^ (-γ i) * ‖freqPt D.L k‖ ^ (-γ j) := by
          rw [mul_sum]
      _ ≤ K * (ε N * ℓN N) * (√(B * Dg N i) * √(B * Dg N j)) := by
          refine mul_le_mul_of_nonneg_left (hcs.trans ?_) hKe
          exact mul_le_mul (Real.sqrt_le_sqrt (hBN i)) (Real.sqrt_le_sqrt (hBN j)) (Real.sqrt_nonneg _)
            (Real.sqrt_nonneg _)
      _ = K * (ε N * ℓN N) * B * (√(gramDiag (D.K N) (D.a N) i) * √(gramDiag (D.K N) (D.a N) j)) := by
          rw [Real.sqrt_mul hB0, Real.sqrt_mul hB0]
          have := Real.mul_self_sqrt hB0
          simp only [Dg]
          linear_combination (K * (ε N * ℓN N) * √(gramDiag (D.K N) (D.a N) i) * √(gramDiag (D.K N) (D.a N) j)) * this
  have hGpP : TendstoInProb P atTop (fun N ω => Matrix.of.symm (Gp N ω)) (Matrix.of.symm Ginf) := by
    intro η hη
    have hent : ∀ i j, Tendsto (fun N => normGram (D.K N) (D.a N) i j) atTop (𝓝 (Ginf i j)) := fun i j =>
      tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hGN i) j
    have h1 : ∀ᶠ N in atTop, ∀ i j, |normGram (D.K N) (D.a N) i j - Ginf i j| < η / 2 := by
      refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
      exact (Metric.tendsto_nhds.1 (hent i j) (η / 2) (by positivity)).mono fun N hN => by
        rwa [Real.dist_eq] at hN
    have h2 : ∀ᶠ N in atTop, K * (ε N * ℓN N) * B < η / 2 := by
      have : Tendsto (fun N => K * (ε N * ℓN N) * B) atTop (𝓝 0) := by
        simpa using (hεℓ.const_mul K).mul_const B
      exact this.eventually (Iio_mem_nhds (by positivity))
    refine tendsto_zero_of_eventually_le hA ?_
    filter_upwards [hentry, h1, h2] with N hN1 hN2 hN3
    refine measure_mono fun ω hω => ?_
    by_contra hωA
    simp only [Set.mem_compl_iff, not_not] at hωA
    simp only [Set.mem_ofPred_eq] at hω
    have : ‖Matrix.of.symm (Gp N ω) - Matrix.of.symm Ginf‖ < η := by
      refine (pi_norm_lt_iff hη).2 fun i => (pi_norm_lt_iff hη).2 fun j => ?_
      simp only [Pi.sub_apply, Matrix.of_symm_apply, Real.norm_eq_abs]
      calc |Gp N ω i j - Ginf i j| ≤ |Gp N ω i j - normGram (D.K N) (D.a N) i j| +
            |normGram (D.K N) (D.a N) i j - Ginf i j| := abs_sub_le _ _ _
        _ < η := by linarith [hN1 ω hωA i j, hN2 i j]
    linarith
  set E := EuclideanSpace ℝ (Fin (J + 1))
  set Gh : (N : ℕ) → Ω N → (E →L[ℝ] E) := fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (Gp N ω) with hGh
  have hcont : Continuous fun X : Fin (J + 1) → Fin (J + 1) → ℝ =>
      Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of X) :=
    continuous_toEuclideanCLM.comp (continuous_id (X := Fin (J + 1) → Fin (J + 1) → ℝ))
  have hGhP : TendstoInProb P atTop Gh (Matrix.toEuclideanCLM (𝕜 := ℝ) Ginf) := by
    have := hGpP.continuousAt_comp hcont.continuousAt
    simpa only [Equiv.apply_symm_apply] using this
  have hGeU : IsUnit (Matrix.toEuclideanCLM (𝕜 := ℝ) Ginf) :=
    (isUnit_toEuclideanCLM_iff Ginf).2 (isUnit_iff_ne_zero.2 hGpos.det_pos.ne')
  have hunit := tendsto_measure_not_isUnit hGeU hGhP
  obtain ⟨U, hU⟩ := hGeU
  have hinv : TendstoInProb P atTop (fun N ω => Ring.inverse (Gh N ω))
      (Ring.inverse (Matrix.toEuclideanCLM (𝕜 := ℝ) Ginf)) := by
    rw [← hU] at hGhP ⊢; exact hGhP.continuousAt_comp (NormedRing.inverse_continuousAt U)
  have hinvO := hinv.isBigOP
  -- **the oracle**: `T⁻¹∑_k e_k(β)a(k) = G_N T(μ̂ - μ) = O_P(1)`
  have hY : HasLaw (id : E → E) (multivariateGaussian 0 ((μ 0 ^ 2 * kappaChi D.χ D.L) • Ginf⁻¹))
      (multivariateGaussian 0 ((μ 0 ^ 2 * kappaChi D.χ D.L) • Ginf⁻¹)) := HasLaw.id
  obtain ⟨-, hclt⟩ := thm_grid_a_full D f μ (eF β) β γ γR M.model ξ hξ hY
  have hvO := TendstoInDistribution.isBigOP_one hclt
  set sβ : (N : ℕ) → Ω N → E := fun N ω =>
    WithLp.toLp 2 (invSqrtD (D.K N) (D.a N) *ᵥ ∑ k ∈ D.K N, (Complex.normSq (coefVal (D.w N k) (ξ N ω).ofLp) / D.B0 N k - D.a N k ⬝ᵥ μ) • D.a N k)
  have hsβ : IsBigOP P atTop sβ 1 := by
    have hGNO : IsBigOP P atTop
        (fun N (_ : Ω N) => Matrix.toEuclideanCLM (𝕜 := ℝ) (normGram (D.K N) (D.a N))) 1 :=
      (tendstoInProb_of_tendsto ((continuous_toEuclideanCLM.tendsto Ginf).comp hGN)).isBigOP
    have h := hGNO.bilin (ContinuousLinearMap.id ℝ (E →L[ℝ] E)) hvO
    simp only [mul_one, ContinuousLinearMap.id_apply] at h
    refine h.congr_norm ?_
    filter_upwards [hgood] with N hN ω
    obtain ⟨-, -, -, hD, -, -, hdetN, -, -, -⟩ := hN
    have key := sqrtD_lsq_sub_eq (D.K N) (D.a N) (D.a N) (fun k => Complex.normSq (coefVal (D.w N k) (ξ N ω).ofLp) / D.B0 N k) μ hD hdetN
    have hest : D.est N (ξ N ω).ofLp = (gramOn (D.K N) (D.a N))⁻¹ *ᵥ
        ∑ k ∈ D.K N, (Complex.normSq (coefVal (D.w N k) (ξ N ω).ofLp) / D.B0 N k) • D.a N k := rfl
    have hv : Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.a N))
        (WithLp.toLp 2 (D.est N (ξ N ω).ofLp) - WithLp.toLp 2 μ) = WithLp.toLp 2 ((normGram (D.K N) (D.a N))⁻¹ *ᵥ
          (invSqrtD (D.K N) (D.a N) *ᵥ ∑ k ∈ D.K N, (Complex.normSq (coefVal (D.w N k) (ξ N ω).ofLp) / D.B0 N k - D.a N k ⬝ᵥ μ) • D.a N k)) := by
      rw [← WithLp.toLp_sub, Matrix.toEuclideanCLM_toLp, hest, key]; rfl
    rw [hv, Matrix.toEuclideanCLM_toLp, mulVec_mulVec, mul_nonsing_inv _ hdetN, one_mulVec]
  -- `r₁ = (log N/√#𝒦_N) s_β = o_P(1)`
  set r1 : (N : ℕ) → Ω N → E := fun N ω => c N • sβ N ω
  have hr1 : IsLittleOP P atTop r1 1 := by
    have h := (isLittleOP_of_isLittleO (P := P) (f := c)
      ((isLittleO_one_iff ℝ).2 hc)).smul hsβ
    rw [mul_one] at h
    exact h
  -- **the crude fluctuation bound**: `W_N = O_P(1)`
  set w : ℕ → Fin (J + 1) → (Fin d → ℤ) → ℝ := fun N i k =>
    (√(nK N))⁻¹ * (√(Dg N i))⁻¹ * ‖freqPt D.L k‖ ^ (-γ i) with hw
  have hw0 : ∀ N i k, 0 ≤ w N i k := fun N i k => by
    have := Real.rpow_nonneg (norm_nonneg (freqPt D.L k)) (-γ i); positivity
  set W : (N : ℕ) → Ω N → ℝ := fun N ω =>
    ∑ i, ∑ k ∈ D.K N, w N i k * (Complex.normSq (coefVal (D.w N k) (ξ N ω).ofLp) / D.B0 N k + Mμ) with hW
  have hZ0 : ∀ N k (ω : Ω N), 0 ≤ Complex.normSq (coefVal (D.w N k) (ξ N ω).ofLp) / D.B0 N k := fun N k ω =>
    div_nonneg (Complex.normSq_nonneg _) (M.P.positivity.B0_pos N k).le
  have hW0 : ∀ N ω, 0 ≤ W N ω := fun N ω =>
    sum_nonneg fun i _ => sum_nonneg fun k _ => mul_nonneg (hw0 N i k) (add_nonneg (hZ0 N k ω) hMμ0)
  set CZ' := max CZ 0
  have hWO : IsBigOP P atTop W 1 := by
    refine isBigOP_of_integral_le (P := P) hW0 (Eventually.of_forall fun N => ?_)
      (C := ∑ _i : Fin (J + 1), (CZ' + Mμ) * √B) ?_
    · exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
        (((M.integrable_normSq ξ hξ N k).div_const _).add (integrable_const _)).const_mul _
    · filter_upwards [hgood] with N hN
      obtain ⟨-, -, -, hD, hBN, hnK0, -, -, -, -⟩ := hN
      have hint : ∀ i k, Integrable (fun ω => w N i k * (Complex.normSq (coefVal (D.w N k) (ξ N ω).ofLp) / D.B0 N k + Mμ)) (P N) := fun i k =>
        (((M.integrable_normSq ξ hξ N k).div_const _).add (integrable_const Mμ)).const_mul _
      show ∫ ω, ∑ i, ∑ k ∈ D.K N, w N i k * (Complex.normSq (coefVal (D.w N k) (ξ N ω).ofLp) / D.B0 N k + Mμ) ∂(P N) ≤ _
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hint i k]
      refine sum_le_sum fun i _ => ?_
      rw [integral_finsetSum _ fun k _ => hint i k]
      have hsD := Real.sqrt_pos.2 (hD i)
      have hsK := Real.sqrt_pos.2 hnK0
      have hcs := sum_rpow_le_sqrt_card (D.K N) (fun k => ‖freqPt D.L k‖) (fun k => norm_nonneg _) (γ i)
      calc ∑ k ∈ D.K N, ∫ ω, w N i k * (Complex.normSq (coefVal (D.w N k) (ξ N ω).ofLp) / D.B0 N k + Mμ) ∂(P N)
          = ∑ k ∈ D.K N, w N i k * (coefVar (D.S f N) (D.w N) k / D.B0 N k + Mμ) := by
            refine sum_congr rfl fun k _ => ?_
            rw [integral_const_mul, integral_add ((M.integrable_normSq ξ hξ N k).div_const _)
              (integrable_const _), integral_div, M.integral_normSq ξ hξ N k, integral_const]
            simp
        _ ≤ ∑ k ∈ D.K N, w N i k * (CZ' + Mμ) := by
            refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (hw0 N i k)
            linarith [(hCZ N k hk).2, le_max_left CZ 0]
        _ = (CZ' + Mμ) * ((√(nK N))⁻¹ * (√(Dg N i))⁻¹ * ∑ k ∈ D.K N, ‖freqPt D.L k‖ ^ (-γ i)) := by
            rw [mul_sum, mul_sum]
            refine sum_congr rfl fun k _ => ?_
            simp only [w]; ring
        _ ≤ (CZ' + Mμ) * √B := by
            refine mul_le_mul_of_nonneg_left ?_ (add_nonneg (le_max_right _ _) hMμ0)
            rw [mul_assoc, inv_mul_le_iff₀ hsK, inv_mul_le_iff₀ hsD]
            refine hcs.trans ?_
            calc √(nK N) * √(∑ k ∈ D.K N, ‖freqPt D.L k‖ ^ (-(2 * γ i)))
                ≤ √(nK N) * √(B * Dg N i) := by gcongr; exact hBN i
              _ = √(Dg N i) * (√(nK N) * √B) := by rw [Real.sqrt_mul hB0]; ring
  -- `rr - r₁`, bounded on the event by `K ε_N ℓ_N log R_N · W_N`
  set c2 : ℕ → ℝ := fun N => K * (ε N * ℓN N) * (c N * √(nK N)) with hc2def
  have hc2 : Tendsto c2 atTop (𝓝 0) := by
    have h1 := hεo.mul_isBigO hcp
    have h2 : (fun N => pilotRate d (D.R N) * (pilotRate d (D.R N))⁻¹) =ᶠ[atTop] fun _ => (1 : ℝ) := by
      filter_upwards [hR.eventually_gt_atTop 1] with N hN
      exact mul_inv_cancel₀ (pilotRate_pos hN).ne'
    have h3 := (isLittleO_one_iff ℝ).1 (h1.congr' EventuallyEq.rfl h2)
    have h4 := h3.const_mul K
    rw [mul_zero] at h4
    refine h4.congr fun N => ?_
    simp only [c2, ℓN, nK]; ring
  set rr : (N : ℕ) → Ω N → E := fun N ω => WithLp.toLp 2 (c N •
    (invSqrtD (D.K N) (D.a N) *ᵥ ∑ k ∈ D.K N, (Complex.normSq (coefVal (D.w N k) (ξ N ω).ofLp) / D.Bb bF (βt N (ξ N ω).ofLp) N 0 k -
      D.ab bF (βt N (ξ N ω).ofLp) N k ⬝ᵥ μ) • D.ab bF (βt N (ξ N ω).ofLp) N k)) with hrr
  have hdiff : ∀ᶠ N in atTop, ∀ ω ∈ A N, ‖rr N ω - r1 N ω‖ ≤ ‖c2 N • W N ω‖ := by
    filter_upwards [hgood, hreg, hc0] with N hN hregN hcN ω hω
    obtain ⟨-, -, -, hD, -, hnK0, -, hlog0, h9, hpertN⟩ := hN
    obtain ⟨hb1, hb2, hb3, hb4⟩ := hregN ω hω
    set b := βt N (ξ N ω).ofLp
    have hk := fun k hk => hpertN b hb1 hb2 hb3 k hk
    set cN := c N
    have hsK : √(nK N) ≠ 0 := (Real.sqrt_pos.2 hnK0).ne'
    have hKe : 0 ≤ K * (ε N * ℓN N) := mul_nonneg hK0 (mul_nonneg (hε0 N) h9)
    -- the summands
    have hΔ : ∀ i, ∀ k ∈ D.K N,
        |(Complex.normSq (coefVal (D.w N k) (ξ N ω).ofLp) / D.Bb bF b N 0 k - D.ab bF b N k ⬝ᵥ μ) * D.ab bF b N k i -
          (Complex.normSq (coefVal (D.w N k) (ξ N ω).ofLp) / D.B0 N k - D.a N k ⬝ᵥ μ) * D.a N k i| ≤
        K * (ε N * ℓN N) * (‖freqPt D.L k‖ ^ (-γ i) * (Complex.normSq (coefVal (D.w N k) (ξ N ω).ofLp) / D.B0 N k + Mμ)) := by
      intro i k hkK
      obtain ⟨hBb, -, hg, -, hrow⟩ := hk k hkK
      have hB0 := (M.P.positivity.B0_pos N k).ne'
      set Z := Complex.normSq (coefVal (D.w N k) (ξ N ω).ofLp) / D.B0 N k
      have hZ : Complex.normSq (coefVal (D.w N k) (ξ N ω).ofLp) / D.Bb bF b N 0 k = Z * (D.B0 N k / D.Bb bF b N 0 k) := by
        simp only [Z]; field_simp
      have hs : ∑ j, μ j * (D.ab bF b N k i * D.ab bF b N k j - D.a N k i * D.a N k j) =
          D.ab bF b N k i * (D.ab bF b N k ⬝ᵥ μ) - D.a N k i * (D.a N k ⬝ᵥ μ) := by
        simp only [dotProduct]
        rw [mul_sum, mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun j _ => by ring
      have e : (Complex.normSq (coefVal (D.w N k) (ξ N ω).ofLp) / D.Bb bF b N 0 k - D.ab bF b N k ⬝ᵥ μ) * D.ab bF b N k i -
          (Z - D.a N k ⬝ᵥ μ) * D.a N k i = Z * (D.ab bF b N k i * (D.B0 N k / D.Bb bF b N 0 k) - D.a N k i) -
            ∑ j, μ j * (D.ab bF b N k i * D.ab bF b N k j - D.a N k i * D.a N k j) := by
        rw [hs, hZ]; ring
      rw [e]
      have hZ0' : 0 ≤ Z := hZ0 N k ω
      set q := K * (|b - β| * (1 + Real.log (1 + D.R N)))
      have hq : q ≤ K * (ε N * ℓN N) := mul_le_mul_of_nonneg_left hb4 hK0
      have hx : 0 ≤ ‖freqPt D.L k‖ ^ (-γ i) := Real.rpow_nonneg (norm_nonneg _) _
      have h1 : |Z * (D.ab bF b N k i * (D.B0 N k / D.Bb bF b N 0 k) - D.a N k i)| ≤ Z * (q * ‖freqPt D.L k‖ ^ (-γ i)) := by
        rw [abs_mul, abs_of_nonneg hZ0']; exact mul_le_mul_of_nonneg_left (hg i) hZ0'
      have h2 : |∑ j, μ j * (D.ab bF b N k i * D.ab bF b N k j - D.a N k i * D.a N k j)| ≤
          Mμ * (q * ‖freqPt D.L k‖ ^ (-γ i)) := by
        refine (abs_sum_le_sum_abs _ _).trans ?_
        rw [sum_mul]
        refine sum_le_sum fun j _ => ?_
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hrow i j) (abs_nonneg _)
      calc _ ≤ |Z * (D.ab bF b N k i * (D.B0 N k / D.Bb bF b N 0 k) - D.a N k i)| +
            |∑ j, μ j * (D.ab bF b N k i * D.ab bF b N k j - D.a N k i * D.a N k j)| := abs_sub _ _
        _ ≤ Z * (q * ‖freqPt D.L k‖ ^ (-γ i)) + Mμ * (q * ‖freqPt D.L k‖ ^ (-γ i)) := add_le_add h1 h2
        _ = q * (‖freqPt D.L k‖ ^ (-γ i) * (Z + Mμ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hq (mul_nonneg hx (add_nonneg hZ0' hMμ0))
    -- the vector
    have hvec : rr N ω - r1 N ω = WithLp.toLp 2 (fun i => cN * ((√(Dg N i))⁻¹ * ∑ k ∈ D.K N,
        ((Complex.normSq (coefVal (D.w N k) (ξ N ω).ofLp) / D.Bb bF b N 0 k - D.ab bF b N k ⬝ᵥ μ) * D.ab bF b N k i -
          (Complex.normSq (coefVal (D.w N k) (ξ N ω).ofLp) / D.B0 N k - D.a N k ⬝ᵥ μ) * D.a N k i))) := by
      simp only [rr, r1, sβ]
      rw [← WithLp.toLp_smul, ← WithLp.toLp_sub]
      congr 1
      funext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, invSqrtD, mulVec_diagonal, Finset.sum_apply, Dg, cN]
      rw [sum_sub_distrib]; ring
    rw [hvec]
    refine (norm_toLp_le_sum_abs _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hW0 N ω)]
    have hc2N : |c2 N| = K * (ε N * ℓN N) * (cN * √(nK N)) :=
      abs_of_nonneg (mul_nonneg hKe (mul_nonneg hcN (Real.sqrt_nonneg _)))
    rw [hc2N]
    simp only [W]
    conv_rhs => rw [Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    have hsD := Real.sqrt_nonneg (Dg N i)
    rw [abs_mul, abs_of_nonneg hcN, abs_mul, abs_of_nonneg (inv_nonneg.2 hsD)]
    calc cN * ((√(Dg N i))⁻¹ * |∑ k ∈ D.K N, _|)
        ≤ cN * ((√(Dg N i))⁻¹ * ∑ k ∈ D.K N,
          K * (ε N * ℓN N) * (‖freqPt D.L k‖ ^ (-γ i) * (Complex.normSq (coefVal (D.w N k) (ξ N ω).ofLp) / D.B0 N k + Mμ))) := by
          gcongr
          exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hkK => hΔ i k hkK)
      _ = _ := by
          rw [mul_sum, mul_sum, mul_sum]
          refine sum_congr rfl fun k _ => ?_
          simp only [w, cN]; field_simp
  have hr : IsLittleOP P atTop rr 1 := by
    have hcW : IsLittleOP P atTop (fun N ω => c2 N • W N ω) 1 := by
      have h := (isLittleOP_of_isLittleO (P := P) (f := c2) ((isLittleO_one_iff ℝ).2 hc2)).smul hWO
      rw [mul_one] at h; exact h
    have h2 : IsLittleOP P atTop (fun N ω => rr N ω - r1 N ω) 1 :=
      isLittleOP_of_le_on A hA hdiff hcW
    have h3 := h2.add hr1
    refine h3.congr_norm (Eventually.of_forall fun N ω => ?_)
    simp
  -- `u = (log N/√#𝒦_N) T(μ̃ - μ) = Ĝ⁻¹ rr` on `{Ĝ invertible}`
  set u : (N : ℕ) → Ω N → E := fun N ω => WithLp.toLp 2 (c N •
    (sqrtD (D.K N) (D.a N) *ᵥ (D.muAt bF (βt N (ξ N ω).ofLp) N (ξ N ω).ofLp - μ))) with hu
  have hu : IsLittleOP P atTop u 1 := by
    have h := hinvO.bilin_isLittleOP (ContinuousLinearMap.id ℝ (E →L[ℝ] E)) hr
    simp only [mul_one, ContinuousLinearMap.id_apply] at h
    refine isLittleOP_of_eq_on (fun N => {ω | IsUnit (Gh N ω)}) hunit ?_ h
    filter_upwards [hgood] with N hN ω hω
    obtain ⟨-, -, -, hD, -, -, -, -, -, -⟩ := hN
    have hdetω : IsUnit (Gp N ω).det := (isUnit_toEuclideanCLM_iff _).1 hω
    have key := sqrtD_lsq_sub_eq (D.K N) (D.a N) (D.ab bF (βt N (ξ N ω).ofLp) N)
      (fun k => Complex.normSq (coefVal (D.w N k) (ξ N ω).ofLp) / D.Bb bF (βt N (ξ N ω).ofLp) N 0 k) μ hD hdetω
    have hmu : D.muAt bF (βt N (ξ N ω).ofLp) N (ξ N ω).ofLp = (gramOn (D.K N) (D.ab bF (βt N (ξ N ω).ofLp) N))⁻¹ *ᵥ
        ∑ k ∈ D.K N, (Complex.normSq (coefVal (D.w N k) (ξ N ω).ofLp) / D.Bb bF (βt N (ξ N ω).ofLp) N 0 k) • D.ab bF (βt N (ξ N ω).ofLp) N k := rfl
    simp only [u, rr, Gh]
    rw [← toEuclideanCLM_inv, Matrix.toEuclideanCLM_toLp, mulVec_smul, hmu, key]
  exact hu

/-- **Step (b) for `μ_0` on the grid**: `log N(μ̃_0 - μ_0) = o_P(1)` from the pilot rate. -/
theorem mu0_of_pilot {βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ}
    (hpil : IsLittleOP P atTop (fun N ω => βt N (ξ N ω).ofLp - β) (fun N => pilotRate d (D.R N))) :
    IsLittleOP P atTop
      (fun N ω => Real.log (D.R N) * (D.muAt bF (βt N (ξ N ω).ofLp) N (ξ N ω).ofLp 0 - μ 0)) 1 := by
  have hd : 0 < d := M.model.d_pos
  have hR := M.P.R_tendsto
  obtain ⟨cK, hcK, hcard⟩ := M.card_K_lower
  set nK : ℕ → ℝ := fun N => ((D.K N).card : ℝ) with hnK
  have hnKpos : ∀ᶠ N in atTop, 0 < nK N := by
    filter_upwards [hcard] with N hN
    exact lt_of_lt_of_le (mul_pos hcK (pow_pos (M.P.R_pos N) d)) hN
  have hlogR : Tendsto (fun N => Real.log (D.R N)) atTop atTop := Real.tendsto_log_atTop.comp hR
  have hrate : Tendsto (fun N => Real.log (D.R N) / √(nK N)) atTop (𝓝 0) := by
    have := tendsto_log_pow_div_sqrt hR 1 hcK hd hcard
    simpa using this
  have hc0 : ∀ᶠ N in atTop, 0 ≤ Real.log (D.R N) / √(nK N) := by
    filter_upwards [hlogR.eventually_ge_atTop 0] with N hN
    exact div_nonneg hN (Real.sqrt_nonneg _)
  have hcp : (fun N => Real.log (D.R N) / √(nK N) * √(nK N) * (1 + Real.log (1 + D.R N))) =O[atTop]
      fun N => (pilotRate d (D.R N))⁻¹ := by
    have hp := (pilotRate_mul_log_tendsto (d := (d : ℝ)) (by exact_mod_cast hd) 2).comp hR
    refine Asymptotics.IsBigO.of_bound 3 ?_
    filter_upwards [hp.eventually (Iic_mem_nhds one_pos), hnKpos, hR.eventually_ge_atTop 2,
      hlogR.eventually_ge_atTop 1] with N hp1 hN hR2 hl
    have hpR := pilotRate_pos (d := (d : ℝ)) (show 1 < D.R N by linarith)
    have h3 : 1 + Real.log (1 + D.R N) ≤ 3 * Real.log (D.R N) := by
      have h2R : 1 + D.R N ≤ D.R N ^ 2 := by nlinarith
      have := Real.log_le_log (by linarith) h2R
      rw [Real.log_pow] at this; push_cast at this; linarith
    have hl3 : 0 ≤ 1 + Real.log (1 + D.R N) := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + D.R N by linarith); linarith
    simp only [Function.comp_apply, Real.rpow_two] at hp1
    have e : Real.log (D.R N) / √(nK N) * √(nK N) = Real.log (D.R N) := by
      field_simp [(Real.sqrt_pos.2 hN).ne']
    rw [e, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) hl3),
      abs_of_pos (inv_pos.2 hpR), ← div_eq_mul_inv, le_div_iff₀ hpR]
    calc Real.log (D.R N) * (1 + Real.log (1 + D.R N)) * pilotRate d (D.R N)
        ≤ Real.log (D.R N) * (3 * Real.log (D.R N)) * pilotRate d (D.R N) := by gcongr
      _ = 3 * (pilotRate d (D.R N) * Real.log (D.R N) ^ 2) := by ring
      _ ≤ 3 := by linarith
  have hu := M.sqrtD_muAt_sub_isLittleOP ξ hξ hpil hc0 hrate hcp
  refine hu.of_norm_le 1 ?_
  filter_upwards [hnKpos] with N hnK0 ω
  have hsK : √(nK N) ≠ 0 := (Real.sqrt_pos.2 hnK0).ne'
  have h0 : (WithLp.toLp 2 ((Real.log (D.R N) / √(nK N)) • (sqrtD (D.K N) (D.a N) *ᵥ
      (D.muAt bF (βt N (ξ N ω).ofLp) N (ξ N ω).ofLp - μ))) : EuclideanSpace ℝ (Fin (J + 1))) 0 =
      Real.log (D.R N) * (D.muAt bF (βt N (ξ N ω).ofLp) N (ξ N ω).ofLp 0 - μ 0) := by
    simp only [Pi.smul_apply, smul_eq_mul, sqrtD, mulVec_diagonal, Pi.sub_apply]
    rw [M.gramDiag_a_zero N]
    field_simp
    rfl
  rw [one_mul, ← h0]
  exact PiLp.norm_apply_le _ 0

end GridModelD

end Microergodic
