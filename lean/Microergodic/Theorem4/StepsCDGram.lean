import Mathlib
import Microergodic.Theorem4.StepsCDSetup
import GaussianLean.Matrices.GramDeviation
import GaussianLean.Asymptotics.StochasticOrderHelpers

/-!
# Steps (c)–(d) of Proposition `prop:onestep`: the random Gram matrix and the quadratic remainder
(paper: proof of Proposition `prop:onestep`, (d): "The replacement of `𝓗^c(θ̃)` by `𝓗^c(θ)` … costs,
in normalized operator norm, `O(|δβ|log N + ∑_j|δμ_j|N^{-γ_j}log N) = o_P(1)`"; (c) "Quadratic remainders")

With `T = D^{e1/2}`, `Δ_m(k) = ∇^c_m m_k(θ̃) - a^e_m(k)` and `d_m = ‖Δ_m‖₂/T_m`:

* `abs_conjGram_sub_le`: `|Ĝ_{mn} - G_{N,mn}| ≤ d_m + d_n + d_md_n` (Cauchy–Schwarz, `‖a^e_m‖₂ = T_m`);
* `abs_quad_coord_le`: `|(T⁻¹∑_k q_k∇^c m_k(θ̃))_m| ≤ ‖q‖₂(1 + d_m)`;
* `ContModelD.gDev_isLittleOP`: `d_m = o_P(1)`, from `|a_i(k;β̃) - a_i(k)| ≤ CN^{-γ_i}·δβ log N` and, for the
  `β`-coordinate, `|Δ_β(k)| ≤ C log²N |δβ| + C log N ∑_j|δμ_j||k|^{-γ_j}`, with the crude bound of (b)
  (`ContModelD.sqrtD_muAt_sub_isLittleOP`, `c_N = (ρ_N√#𝒦_N ℓ_N)⁻¹`);
* `ContModelD.qNorm_isLittleOP`: `‖q‖₂ = o_P(1)`, from
  `|q_k| ≤ C(log N δβ)² + C log N|δβ|∑_j|δμ_j||k|^{-γ_j}` (Taylor in `β`; `m_k` linear in `μ`);
* `ContModelD.lin_gram`, `ContModelD.lin_quad`: the fields `gram` and `quad` of `OneStepLinFacts`.

The deterministic bounds (`relDev`, `abs_conjGram_sub_le`, `abs_quad_coord_le`) and `isLittleOP_det_add_mul` are general and live in `GaussianLean/Matrices/GramDeviation.lean`, `GaussianLean/Asymptotics/StochasticOrderHelpers.lean`.
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean Finset Metric Asymptotics
open scoped Real Topology ENNReal

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d J : ℕ}

/-! ### The pointwise bounds on the deviations -/

namespace ContModelD

variable {D : ContDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ}
  {𝓑 : Set ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : ContModelD D f μ bF eF ℓ 𝓑 β γ γR)
include M

variable [IsFiniteMeasure (spectralMeasure volume f)]

/-- `|Δ_β(k)| ≤ ∑_j|μ_j|CΛ(Λ|δβ|) + ∑_j|δμ_j|C|k|^{-γ_j}Λ + 2|δμ_0|Λ`. -/
lemma gcT_last_sub_le {βt : ℕ → (Freq d → ℝ) → ℝ} {N : ℕ} {ω : Freq d → ℝ} {k : Fin d → ℤ} {Λ C : ℝ}
    {φ1 g1 : Fin (J + 1) → (Fin d → ℤ) → ℝ} {lam1 ψ1 : (Fin d → ℤ) → ℝ}
    (CB : CoefBounds D bF β μ γ (βt N ω) k Λ C φ1 g1 lam1 ψ1) (hlog : |Real.log (D.R N)| ≤ Λ) :
    |D.gcT bF (spectralMeasure volume f) βt N ω k (Fin.last _) - D.aE (D.lamC bF β μ) N k (Fin.last _)| ≤
      (∑ j, |μ j|) * (C * Λ * (Λ * |βt N ω - β|)) +
      ∑ j, |D.muAt bF (spectralMeasure volume f) (βt N ω) N ω j - μ j| *
        (C * ((1 + ‖freqPt D.L k‖) ^ (-γ j) * Λ)) +
      2 * |D.muAt bF (spectralMeasure volume f) (βt N ω) N ω 0 - μ 0| * Λ := by
  set b := βt N ω
  set μt := D.muAt bF (spectralMeasure volume f) b N ω
  have hab0 : D.ab bF b k 0 = 1 := div_self CB.pos.ne'
  rw [ContDesign.gcT_last, ContDesign.aE_last, hab0, ContDesign.lamC]
  have e : ∑ j, μt j * D.dBb bF b j k / D.Bb bF b 0 k + 2 * μt 0 * Real.log (D.R N) * 1 -
      (∑ j, μ j * D.dBb bF β j k / D.Bb bF β 0 k + 2 * μ 0 * Real.log (D.R N)) =
      ∑ j, μ j * (D.dBb bF b j k / D.Bb bF b 0 k - D.dBb bF β j k / D.Bb bF β 0 k) +
      ∑ j, (μt j - μ j) * (D.dBb bF b j k / D.Bb bF b 0 k) + 2 * (μt 0 - μ 0) * Real.log (D.R N) := by
    rw [← sum_add_distrib]
    have : ∑ j, μt j * D.dBb bF b j k / D.Bb bF b 0 k - ∑ j, μ j * D.dBb bF β j k / D.Bb bF β 0 k =
        ∑ j, (μ j * (D.dBb bF b j k / D.Bb bF b 0 k - D.dBb bF β j k / D.Bb bF β 0 k) +
          (μt j - μ j) * (D.dBb bF b j k / D.Bb bF b 0 k)) := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
    linear_combination this
  rw [e]
  have hΛ : 0 ≤ Λ := (abs_nonneg _).trans hlog
  have hxγ1 : ∀ j, (1 + ‖freqPt D.L k‖) ^ (-γ j) ≤ 1 := fun j =>
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg (freqPt D.L k)])
      (by linarith [M.model.gamma_nonneg j])
  have t1 : |∑ j, μ j * (D.dBb bF b j k / D.Bb bF b 0 k - D.dBb bF β j k / D.Bb bF β 0 k)| ≤
      (∑ j, |μ j|) * (C * Λ * (Λ * |b - β|)) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [sum_mul]
    refine sum_le_sum fun j _ => ?_
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((CB.g_sub j).trans ?_) (abs_nonneg _)
    have hC0 : 0 ≤ C := by
      have := CB.jψ.CG_nonneg; simpa using this
    have h1 : (1 + ‖freqPt D.L k‖) ^ (-γ j) * Λ ≤ Λ := mul_le_of_le_one_left hΛ (hxγ1 j)
    have hq : 0 ≤ Λ * |b - β| := mul_nonneg hΛ (abs_nonneg _)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hC0) hq
  have t2 : |∑ j, (μt j - μ j) * (D.dBb bF b j k / D.Bb bF b 0 k)| ≤
      ∑ j, |μt j - μ j| * (C * ((1 + ‖freqPt D.L k‖) ^ (-γ j) * Λ)) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (CB.g_le j) (abs_nonneg _)
  have t3 : |2 * (μt 0 - μ 0) * Real.log (D.R N)| ≤ 2 * |μt 0 - μ 0| * Λ := by
    rw [abs_mul, abs_mul, abs_two]; exact mul_le_mul_of_nonneg_left hlog (by positivity)
  exact (abs_add_three _ _ _).trans (add_le_add_three t1 t2 t3)
/-- `|q_k| ≤ ∑_j|μ_j|C(Λ|δβ|)² + |δβ|∑_j|δμ_j|C|k|^{-γ_j}Λ`. -/
lemma qT_le {βt : ℕ → (Freq d → ℝ) → ℝ} {N : ℕ} {ω : Freq d → ℝ} {k : Fin d → ℤ} {Λ C : ℝ}
    {φ1 g1 : Fin (J + 1) → (Fin d → ℤ) → ℝ} {lam1 ψ1 : (Fin d → ℤ) → ℝ}
    (CB : CoefBounds D bF β μ γ (βt N ω) k Λ C φ1 g1 lam1 ψ1) :
    |D.qT bF (spectralMeasure volume f) βt β μ N ω k| ≤
      (∑ j, |μ j|) * (C * (Λ * |βt N ω - β|) ^ 2) +
      |βt N ω - β| * ∑ j, |D.muAt bF (spectralMeasure volume f) (βt N ω) N ω j - μ j| *
        (C * ((1 + ‖freqPt D.L k‖) ^ (-γ j) * Λ)) := by
  rw [ContDesign.qT_eq]
  have hxγ1 : ∀ j, (1 + ‖freqPt D.L k‖) ^ (-γ j) ≤ 1 := fun j =>
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg (freqPt D.L k)])
      (by linarith [M.model.gamma_nonneg j])
  have hC0 : 0 ≤ C := by have := CB.jψ.CG_nonneg; simpa using this
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [sum_mul]
    refine sum_le_sum fun j _ => ?_
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((CB.q_le j).trans ?_) (abs_nonneg _)
    calc C * (1 + ‖freqPt D.L k‖) ^ (-γ j) * (Λ * |βt N ω - β|) ^ 2 ≤ C * 1 * (Λ * |βt N ω - β|) ^ 2 := by
          gcongr; exact hxγ1 j
      _ = _ := by ring
  · rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)) (abs_nonneg _)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (CB.g_le j) (abs_nonneg _)
/-! ### `d_m = o_P(1)` and `‖q‖₂ = o_P(1)` -/

variable {βt : ℕ → (Freq d → ℝ) → ℝ}

omit M in
lemma sqrtK_le (S : OSSetup D f bF β μ γ βt) {N : ℕ}
    (h : ((D.K N).card : ℝ) ≤ S.Ck * D.Td (D.lamC bF β μ) N (Fin.last _) ^ 2) :
    √((D.K N).card : ℝ) ≤ √S.Ck * D.Td (D.lamC bF β μ) N (Fin.last _) := by
  rw [← Real.sqrt_sq (D.Td_nonneg _ N _), ← Real.sqrt_mul S.hCk]; exact Real.sqrt_le_sqrt h
omit M in
lemma l2G_le (S : OSSetup D f bF β μ γ βt) {N : ℕ} (i : Fin (J + 1))
    (h : ∑ k ∈ D.K N, ((1 + ‖freqPt D.L k‖) ^ (-γ i)) ^ 2 ≤ S.B * D.Td (D.lamC bF β μ) N i.castSucc ^ 2) :
    √(∑ k ∈ D.K N, ((1 + ‖freqPt D.L k‖) ^ (-γ i)) ^ 2) ≤ √S.B * D.Td (D.lamC bF β μ) N i.castSucc := by
  rw [← Real.sqrt_sq (D.Td_nonneg _ N _), ← Real.sqrt_mul S.hB]; exact Real.sqrt_le_sqrt h
omit M in
/-- `‖∑_j |δμ_j| C|k|^{-γ_j}Λ‖₂ ≤ CΛ√B U_N`. -/
lemma l2_sum_dmu_le (S : OSSetup D f bF β μ γ βt) {N : ℕ} {ω : Freq d → ℝ} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hB : ∀ i, ∑ k ∈ D.K N, ((1 + ‖freqPt D.L k‖) ^ (-γ i)) ^ 2 ≤ S.B * D.Td (D.lamC bF β μ) N i.castSucc ^ 2) :
    ∑ j, √(∑ k ∈ D.K N, (|D.muAt bF (spectralMeasure volume f) (βt N ω) N ω j - μ j| *
      (S.C * ((1 + ‖freqPt D.L k‖) ^ (-γ j) * Λ))) ^ 2) ≤
      S.C * Λ * √S.B * D.Uδ bF (spectralMeasure volume f) βt μ N ω := by
  rw [ContDesign.Uδ, mul_sum]
  refine sum_le_sum fun j _ => ?_
  have e : ∀ k : Fin d → ℤ, |D.muAt bF (spectralMeasure volume f) (βt N ω) N ω j - μ j| *
      (S.C * ((1 + ‖freqPt D.L k‖) ^ (-γ j) * Λ)) = (|D.muAt bF (spectralMeasure volume f) (βt N ω) N ω j - μ j| *
        S.C * Λ) * (1 + ‖freqPt D.L k‖) ^ (-γ j) := fun k => by ring
  simp_rw [e]
  rw [l2_const_mul, abs_of_nonneg (by have := S.hC; positivity)]
  have h := l2G_le S j (hB j)
  rw [ContDesign.Td_castSucc] at h
  calc |D.muAt bF (spectralMeasure volume f) (βt N ω) N ω j - μ j| * S.C * Λ *
        √(∑ k ∈ D.K N, ((1 + ‖freqPt D.L k‖) ^ (-γ j)) ^ 2)
      ≤ |D.muAt bF (spectralMeasure volume f) (βt N ω) N ω j - μ j| * S.C * Λ *
        (√S.B * √(gramDiag (D.K N) D.a j)) := by
        gcongr; have := S.hC; positivity
    _ = _ := by ring
/-- **`d_m = o_P(1)`**. -/
theorem gDev_isLittleOP (S : OSSetup D f bF β μ γ βt) (m : Fin (J + 2)) :
    IsLittleOP (fun _ => gaussianField (spectralMeasure volume f)) atTop
      (fun N ω => relDev (D.K N) (D.gcT bF (spectralMeasure volume f) βt N ω) (D.aE (D.lamC bF β μ) N) m) 1 := by
  set A : ℕ → Set (Freq d → ℝ) := fun N => {ω | |βt N ω - β| ≤ S.ε N}
  have hC := S.hC
  have hB := S.hB
  refine Fin.lastCases ?_ (fun i => ?_) m
  · -- the `β`-coordinate
    set Mμ := ∑ j, |μ j|
    have hMμ : 0 ≤ Mμ := sum_nonneg fun j _ => abs_nonneg _
    refine isLittleOP_of_abs_le_on A S.hA ?_ (isLittleOP_det_add_mul
      (a := fun N => Mμ * S.C * √S.Ck * (S.ε N * D.LN N ^ 2))
      (b := fun N => (S.C * √S.B + 2) * √S.Ck * (pilotRate d (D.R N) * D.LN N ^ 2))
      (by simpa using ((S.hεL 2).const_mul (Mμ * S.C * √S.Ck)))
      (by simpa using ((S.hρL 2).const_mul ((S.C * √S.B + 2) * √S.Ck))) S.hU)
    filter_upwards [S.good] with N hN ω hω
    obtain ⟨hL1, hlR, hlRL, hρ, hK, hT, hKT, hBN, hCB⟩ := hN
    have hω' : |βt N ω - β| ≤ S.ε N := hω
    have hTl := hT (Fin.last _)
    rw [abs_of_nonneg (relDev_nonneg _ _ _ _), relDev]
    change _ / D.Td (D.lamC bF β μ) N (Fin.last _) ≤ _
    rw [div_le_iff₀ hTl]
    set L := D.LN N
    set U := D.Uδ bF (spectralMeasure volume f) βt μ N ω
    set δ := fun j => D.muAt bF (spectralMeasure volume f) (βt N ω) N ω j - μ j
    have hL0 : 0 ≤ L := by linarith
    have hpt : ∀ k ∈ D.K N, |D.gcT bF (spectralMeasure volume f) βt N ω k (Fin.last _) -
        D.aE (D.lamC bF β μ) N k (Fin.last _)| ≤ (fun (_ : Fin d → ℤ) => Mμ * (S.C * L * (L * S.ε N))) k +
          (fun k => ∑ j, |δ j| * (S.C * ((1 + ‖freqPt D.L k‖) ^ (-γ j) * L))) k +
          (fun (_ : Fin d → ℤ) => 2 * |δ 0| * L) k := by
      intro k hk
      have h := M.gcT_last_sub_le (hCB _ hω' k hk) (by rw [abs_of_nonneg hlR]; exact hlRL)
      refine h.trans (add_le_add_three (mul_le_mul_of_nonneg_left ?_ hMμ) le_rfl le_rfl)
      gcongr
    have h1 := l2_le_add3 (D.K N) hpt
    rw [l2_const, l2_const] at h1
    have h2 := l2_le_sum_l2 (D.K N) Finset.univ (u := fun k => ∑ j, |δ j| * (S.C * ((1 + ‖freqPt D.L k‖) ^ (-γ j) * L)))
      (w := fun j k => |δ j| * (S.C * ((1 + ‖freqPt D.L k‖) ^ (-γ j) * L))) fun k _ => by
        rw [abs_of_nonneg (sum_nonneg fun j _ => by positivity)]
    have h3 := l2_sum_dmu_le (ω := ω) S hL0 hBN
    have hsK := sqrtK_le S hKT
    have hu0 : 2 * |δ 0| * L * √((D.K N).card : ℝ) ≤ 2 * L * U := by
      have := D.sqrt_mul_abs_le_Uδ bF (spectralMeasure volume f) βt μ N ω 0
      rw [M.gramDiag_a_zero N] at this
      nlinarith
    have hcU : L * U ≤ √S.Ck * (pilotRate d (D.R N) * L ^ 2) * (D.cN N * U) *
        D.Td (D.lamC bF β μ) N (Fin.last _) := by
      have hcN : D.cN N * (pilotRate d (D.R N) * √((D.K N).card : ℝ) * L) = 1 := by
        simp only [ContDesign.cN]; exact inv_mul_cancel₀ (by positivity)
      have hU0 : 0 ≤ U := D.Uδ_nonneg _ _ _ _ _ _
      calc L * U = L * U * (D.cN N * (pilotRate d (D.R N) * √((D.K N).card : ℝ) * L)) := by rw [hcN, mul_one]
        _ = pilotRate d (D.R N) * L ^ 2 * (D.cN N * U) * √((D.K N).card : ℝ) := by ring
        _ ≤ pilotRate d (D.R N) * L ^ 2 * (D.cN N * U) * (√S.Ck * D.Td (D.lamC bF β μ) N (Fin.last _)) := by
            gcongr
            have : 0 ≤ D.cN N := by simp only [ContDesign.cN]; positivity
            positivity
        _ = _ := by ring
    have hK1 : |Mμ * (S.C * L * (L * S.ε N))| * √((D.K N).card : ℝ) ≤
        Mμ * S.C * √S.Ck * (S.ε N * L ^ 2) * D.Td (D.lamC bF β μ) N (Fin.last _) := by
      rw [abs_of_nonneg (by have := S.hε0 N; positivity)]
      calc Mμ * (S.C * L * (L * S.ε N)) * √((D.K N).card : ℝ) ≤
          Mμ * (S.C * L * (L * S.ε N)) * (√S.Ck * D.Td (D.lamC bF β μ) N (Fin.last _)) := by
            gcongr; have := S.hε0 N; positivity
        _ = _ := by ring
    calc √(∑ k ∈ D.K N, (D.gcT bF (spectralMeasure volume f) βt N ω k (Fin.last _) -
          D.aE (D.lamC bF β μ) N k (Fin.last _)) ^ 2)
        ≤ |Mμ * (S.C * L * (L * S.ε N))| * √((D.K N).card : ℝ) + S.C * L * √S.B * U +
          |2 * |δ 0| * L| * √((D.K N).card : ℝ) := h1.trans (by gcongr; exact h2.trans h3)
      _ ≤ Mμ * S.C * √S.Ck * (S.ε N * L ^ 2) * D.Td (D.lamC bF β μ) N (Fin.last _) +
          (S.C * √S.B + 2) * (L * U) := by
          rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * |δ 0| * L)]
          nlinarith [hK1, hu0]
      _ ≤ (Mμ * S.C * √S.Ck * (S.ε N * L ^ 2) + (S.C * √S.B + 2) * √S.Ck * (pilotRate d (D.R N) * L ^ 2) *
          (D.cN N * U)) * D.Td (D.lamC bF β μ) N (Fin.last _) := by
          have := mul_le_mul_of_nonneg_left hcU (by positivity : (0 : ℝ) ≤ S.C * √S.B + 2)
          nlinarith
  · -- the coordinates `a_i`
    refine isLittleOP_of_abs_le_on A S.hA ?_ (isLittleOP_of_isLittleO (f := fun N => S.C * √S.B * (S.ε N * D.LN N))
      ((isLittleO_one_iff ℝ).2 (by simpa using (S.hεL 1).const_mul (S.C * √S.B))))
    filter_upwards [S.good] with N hN ω hω
    obtain ⟨hL1, hlR, hlRL, hρ, hK, hT, hKT, hBN, hCB⟩ := hN
    have hω' : |βt N ω - β| ≤ S.ε N := hω
    have hTi := hT i.castSucc
    rw [abs_of_nonneg (relDev_nonneg _ _ _ _), relDev]
    change _ / D.Td (D.lamC bF β μ) N i.castSucc ≤ _
    rw [div_le_iff₀ hTi]
    have hpt : ∀ k ∈ D.K N, |D.gcT bF (spectralMeasure volume f) βt N ω k i.castSucc -
        D.aE (D.lamC bF β μ) N k i.castSucc| ≤ (S.C * (D.LN N * S.ε N)) * (1 + ‖freqPt D.L k‖) ^ (-γ i) := by
      intro k hk
      rw [ContDesign.gcT_castSucc, ContDesign.aE_castSucc]
      refine ((hCB _ hω' k hk).ab_sub i).trans ?_
      have : D.LN N * |βt N ω - β| ≤ D.LN N * S.ε N := mul_le_mul_of_nonneg_left hω' (by linarith)
      have h0 : 0 ≤ (1 + ‖freqPt D.L k‖) ^ (-γ i) := Real.rpow_nonneg (by positivity) _
      calc S.C * (1 + ‖freqPt D.L k‖) ^ (-γ i) * (D.LN N * |βt N ω - β|) ≤
          S.C * (1 + ‖freqPt D.L k‖) ^ (-γ i) * (D.LN N * S.ε N) := by gcongr
        _ = _ := by ring
    refine (l2_le_l2 _ hpt).trans ?_
    rw [l2_const_mul, abs_of_nonneg (by have := S.hε0 N; positivity)]
    calc S.C * (D.LN N * S.ε N) * √(∑ k ∈ D.K N, ((1 + ‖freqPt D.L k‖) ^ (-γ i)) ^ 2)
        ≤ S.C * (D.LN N * S.ε N) * (√S.B * D.Td (D.lamC bF β μ) N i.castSucc) :=
          mul_le_mul_of_nonneg_left (l2G_le S i (hBN i)) (by have := S.hε0 N; positivity)
      _ = _ := by ring
omit M in
/-- `ε_N²√#𝒦_N ℓ_N³ → 0`. -/
lemma rate_ε2 (S : OSSetup D f bF β μ γ βt) :
    Tendsto (fun N => S.ε N ^ 2 * √((D.K N).card : ℝ) * D.LN N ^ 3) atTop (𝓝 0) := by
  have h := (S.hερ.pow 2).mul_const S.C5
  rw [zero_pow two_ne_zero, zero_mul] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [S.good] with N hN
    have := S.hε0 N; have := hN.1
    have : 0 ≤ D.LN N := by linarith
    positivity
  · filter_upwards [S.good, S.hC5] with N hN h5
    obtain ⟨hL1, -, -, hρ, -⟩ := hN
    rw [div_pow]
    calc S.ε N ^ 2 * √((D.K N).card : ℝ) * D.LN N ^ 3 =
        S.ε N ^ 2 / pilotRate d (D.R N) ^ 2 * (pilotRate d (D.R N) ^ 2 * √((D.K N).card : ℝ) * D.LN N ^ 3) := by
          field_simp
      _ ≤ S.ε N ^ 2 / pilotRate d (D.R N) ^ 2 * S.C5 := by gcongr
omit M in
/-- `ε_Nρ_N√#𝒦_N ℓ_N³ → 0`. -/
lemma rate_ερ (S : OSSetup D f bF β μ γ βt) :
    Tendsto (fun N => S.ε N * pilotRate d (D.R N) * √((D.K N).card : ℝ) * D.LN N ^ 3) atTop (𝓝 0) := by
  have h := S.hερ.mul_const S.C5
  rw [zero_mul] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [S.good] with N hN
    have := S.hε0 N; have := hN.1; have := hN.2.2.2.1
    have : 0 ≤ D.LN N := by linarith
    positivity
  · filter_upwards [S.good, S.hC5] with N hN h5
    obtain ⟨hL1, -, -, hρ, -⟩ := hN
    have := S.hε0 N
    calc S.ε N * pilotRate d (D.R N) * √((D.K N).card : ℝ) * D.LN N ^ 3 =
        S.ε N / pilotRate d (D.R N) * (pilotRate d (D.R N) ^ 2 * √((D.K N).card : ℝ) * D.LN N ^ 3) := by
          field_simp
      _ ≤ S.ε N / pilotRate d (D.R N) * S.C5 := by gcongr
/-- **`‖q‖₂ = o_P(1)`**. -/
theorem qNorm_isLittleOP (S : OSSetup D f bF β μ γ βt) :
    IsLittleOP (fun _ => gaussianField (spectralMeasure volume f)) atTop
      (fun N ω => √(∑ k ∈ D.K N, D.qT bF (spectralMeasure volume f) βt β μ N ω k ^ 2)) 1 := by
  set A : ℕ → Set (Freq d → ℝ) := fun N => {ω | |βt N ω - β| ≤ S.ε N}
  have hC := S.hC
  set Mμ := ∑ j, |μ j|
  have hMμ : 0 ≤ Mμ := sum_nonneg fun j _ => abs_nonneg _
  refine isLittleOP_of_abs_le_on A S.hA ?_ (isLittleOP_det_add_mul
    (a := fun N => Mμ * S.C * (S.ε N ^ 2 * √((D.K N).card : ℝ) * D.LN N ^ 3))
    (b := fun N => S.C * √S.B * (S.ε N * pilotRate d (D.R N) * √((D.K N).card : ℝ) * D.LN N ^ 3))
    (by simpa using (rate_ε2 S).const_mul (Mμ * S.C)) (by simpa using (rate_ερ S).const_mul (S.C * √S.B)) S.hU)
  filter_upwards [S.good] with N hN ω hω
  obtain ⟨hL1, hlR, hlRL, hρ, hK, hT, hKT, hBN, hCB⟩ := hN
  have hω' : |βt N ω - β| ≤ S.ε N := hω
  set L := D.LN N
  set U := D.Uδ bF (spectralMeasure volume f) βt μ N ω
  set δ := fun j => D.muAt bF (spectralMeasure volume f) (βt N ω) N ω j - μ j
  have hL0 : 0 ≤ L := by linarith
  have hε0 := S.hε0 N
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  have hpt : ∀ k ∈ D.K N, |D.qT bF (spectralMeasure volume f) βt β μ N ω k| ≤
      (fun (_ : Fin d → ℤ) => Mμ * (S.C * (L * S.ε N) ^ 2)) k +
      (fun k => ∑ j, S.ε N * (|δ j| * (S.C * ((1 + ‖freqPt D.L k‖) ^ (-γ j) * L)))) k +
      (fun (_ : Fin d → ℤ) => (0 : ℝ)) k := by
    intro k hk
    refine (M.qT_le (hCB _ hω' k hk)).trans ?_
    simp only [add_zero]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ hMμ) ?_
    · gcongr
    · rw [← mul_sum]
      exact mul_le_mul_of_nonneg_right hω' (sum_nonneg fun j _ => by positivity)
  have h1 := l2_le_add3 (D.K N) hpt
  rw [l2_const, l2_const, abs_zero, zero_mul, add_zero] at h1
  have h2 := l2_le_sum_l2 (D.K N) Finset.univ
    (u := fun k => ∑ j, S.ε N * (|δ j| * (S.C * ((1 + ‖freqPt D.L k‖) ^ (-γ j) * L))))
    (w := fun j k => S.ε N * (|δ j| * (S.C * ((1 + ‖freqPt D.L k‖) ^ (-γ j) * L)))) fun k _ => by
      rw [abs_of_nonneg (sum_nonneg fun j _ => by positivity)]
  simp only [l2_const_mul (D.K N) (S.ε N)] at h2
  rw [← mul_sum, abs_of_nonneg hε0] at h2
  have h3 := l2_sum_dmu_le (ω := ω) S hL0 hBN
  have hcU : S.ε N * (S.C * L * √S.B * U) = S.C * √S.B * (S.ε N * pilotRate d (D.R N) *
      √((D.K N).card : ℝ) * L ^ 3) * (D.cN N * U) * L⁻¹ := by
    have hcN : D.cN N * (pilotRate d (D.R N) * √((D.K N).card : ℝ) * L) = 1 := by
      simp only [ContDesign.cN]; exact inv_mul_cancel₀ (by positivity)
    have hL : L ≠ 0 := by positivity
    calc S.ε N * (S.C * L * √S.B * U) = S.ε N * (S.C * L * √S.B * U) *
          (D.cN N * (pilotRate d (D.R N) * √((D.K N).card : ℝ) * L)) := by rw [hcN, mul_one]
      _ = _ := by field_simp
  have hU0 : 0 ≤ D.cN N * U := mul_nonneg (by simp only [ContDesign.cN]; positivity) (D.Uδ_nonneg _ _ _ _ _ _)
  have hLinv : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL1
  calc √(∑ k ∈ D.K N, D.qT bF (spectralMeasure volume f) βt β μ N ω k ^ 2)
      ≤ |Mμ * (S.C * (L * S.ε N) ^ 2)| * √((D.K N).card : ℝ) + S.ε N * (S.C * L * √S.B * U) :=
        h1.trans (add_le_add le_rfl (h2.trans (mul_le_mul_of_nonneg_left h3 hε0)))
    _ ≤ Mμ * S.C * (S.ε N ^ 2 * √((D.K N).card : ℝ) * L ^ 3) +
        S.C * √S.B * (S.ε N * pilotRate d (D.R N) * √((D.K N).card : ℝ) * L ^ 3) * (D.cN N * U) := by
        rw [abs_of_nonneg (by positivity), hcU]
        have hsK := Real.sqrt_nonneg ((D.K N).card : ℝ)
        have e1 : Mμ * (S.C * (L * S.ε N) ^ 2) * √((D.K N).card : ℝ) =
            Mμ * S.C * (S.ε N ^ 2 * √((D.K N).card : ℝ) * L ^ 2) := by ring
        have e2 : L ^ 2 ≤ L ^ 3 := by nlinarith
        have hX : 0 ≤ S.C * √S.B * (S.ε N * pilotRate d (D.R N) * √((D.K N).card : ℝ) * L ^ 3) * (D.cN N * U) := by
          positivity
        rw [e1]
        refine add_le_add (by gcongr) ?_
        calc S.C * √S.B * (S.ε N * pilotRate d (D.R N) * √((D.K N).card : ℝ) * L ^ 3) * (D.cN N * U) * L⁻¹
            ≤ S.C * √S.B * (S.ε N * pilotRate d (D.R N) * √((D.K N).card : ℝ) * L ^ 3) * (D.cN N * U) * 1 := by
              gcongr
          _ = _ := mul_one _
/-- **The field `gram` of `OneStepLinFacts`**: `Ĝ → G_e` in probability. -/
theorem lin_gram (S : OSSetup D f bF β μ γ βt) {Ge : Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ}
    (hGN : Tendsto (fun N => normGram (D.K N) (D.aE (D.lamC bF β μ) N)) atTop (𝓝 Ge)) :
    TendstoInProb (fun _ => gaussianField (spectralMeasure volume f)) atTop
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ)
        (D.GhatT bF (spectralMeasure volume f) βt (D.lamC bF β μ) N ω)) (Matrix.toEuclideanCLM (𝕜 := ℝ) Ge) := by
  set P := gaussianField (spectralMeasure volume f)
  -- the entries
  have hent : ∀ m n, IsLittleOP (fun _ => P) atTop (fun N ω =>
      D.GhatT bF (spectralMeasure volume f) βt (D.lamC bF β μ) N ω m n -
        normGram (D.K N) (D.aE (D.lamC bF β μ) N) m n) 1 := by
    intro m n
    have hm := M.gDev_isLittleOP S m
    have hn := M.gDev_isLittleOP S n
    have hY := (hm.add hn).add (IsLittleOP.mul_real hm hn)
    refine hY.of_norm_le 1 ?_
    filter_upwards [S.good] with N hN ω
    have hT := hN.2.2.2.2.2.1
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    refine (abs_conjGram_sub_le (D.K N) _ _ m n (hT m) (hT n)).trans (le_of_eq ?_)
    have h1 := relDev_nonneg (D.K N) (D.gcT bF (spectralMeasure volume f) βt N ω) (D.aE (D.lamC bF β μ) N) m
    have h2 := relDev_nonneg (D.K N) (D.gcT bF (spectralMeasure volume f) βt N ω) (D.aE (D.lamC bF β μ) N) n
    rw [abs_of_nonneg (by positivity)]
  -- the matrix, in the product topology
  have hmat : IsLittleOP (fun _ => P) atTop (fun N ω => Matrix.of.symm
      (D.GhatT bF (spectralMeasure volume f) βt (D.lamC bF β μ) N ω - normGram (D.K N) (D.aE (D.lamC bF β μ) N))) 1 := by
    have habs : ∀ m n, IsLittleOP (fun _ => P) atTop (fun N ω => |D.GhatT bF (spectralMeasure volume f) βt
        (D.lamC bF β μ) N ω m n - normGram (D.K N) (D.aE (D.lamC bF β μ) N) m n|) 1 := fun m n =>
      (hent m n).congr_norm (Eventually.of_forall fun N ω => by rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs])
    have hs := isLittleOP_finset_sum (P := fun _ => P) Finset.univ (fun m _ =>
      isLittleOP_finset_sum (P := fun _ => P) Finset.univ (fun n _ => habs m n))
    refine hs.of_norm_le 1 (Eventually.of_forall fun N ω => ?_)
    rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (sum_nonneg fun m _ => sum_nonneg fun n _ => abs_nonneg _)]
    refine (pi_norm_le_iff_of_nonneg (sum_nonneg fun m _ => sum_nonneg fun n _ => abs_nonneg _)).2 fun m => ?_
    refine (pi_norm_le_iff_of_nonneg (sum_nonneg fun m _ => sum_nonneg fun n _ => abs_nonneg _)).2 fun n => ?_
    simp only [Matrix.of_symm_apply, Matrix.sub_apply, Real.norm_eq_abs]
    refine le_trans ?_ (single_le_sum (f := fun m => ∑ n, |D.GhatT bF (spectralMeasure volume f) βt
      (D.lamC bF β μ) N ω m n - normGram (D.K N) (D.aE (D.lamC bF β μ) N) m n|)
      (fun m _ => sum_nonneg fun n _ => abs_nonneg _) (mem_univ m))
    exact single_le_sum (f := fun n => |D.GhatT bF (spectralMeasure volume f) βt
      (D.lamC bF β μ) N ω m n - normGram (D.K N) (D.aE (D.lamC bF β μ) N) m n|)
      (fun n _ => abs_nonneg _) (mem_univ n)
  have hdet : IsLittleOP (fun _ => P) atTop (fun N (_ : Freq d → ℝ) => Matrix.of.symm
      (normGram (D.K N) (D.aE (D.lamC bF β μ) N)) - Matrix.of.symm Ge) 1 := by
    refine isLittleOP_of_isLittleO ((isLittleO_one_iff ℝ).2 ?_)
    rw [← sub_self (Matrix.of.symm Ge)]
    exact hGN.sub_const _
  have hP : TendstoInProb (fun _ => P) atTop (fun N ω => Matrix.of.symm
      (D.GhatT bF (spectralMeasure volume f) βt (D.lamC bF β μ) N ω)) (Matrix.of.symm Ge) := by
    rw [tendstoInProb_iff_isLittleOP]
    refine (hmat.add hdet).congr_norm (Eventually.of_forall fun N ω => ?_)
    congr 1
    exact (sub_add_sub_cancel (Matrix.of.symm (D.GhatT bF (spectralMeasure volume f) βt (D.lamC bF β μ) N ω))
      (Matrix.of.symm (normGram (D.K N) (D.aE (D.lamC bF β μ) N))) (Matrix.of.symm Ge)).symm
  have hcont : Continuous fun X : Fin (J + 2) → Fin (J + 2) → ℝ =>
      Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of X) :=
    continuous_toEuclideanCLM.comp (continuous_id (X := Fin (J + 2) → Fin (J + 2) → ℝ))
  have := hP.continuousAt_comp hcont.continuousAt
  simpa only [Equiv.apply_symm_apply] using this
/-- **The field `quad` of `OneStepLinFacts`**: `T⁻¹∑_k q_k∇^c m_k(θ̃) = o_P(1)`. -/
theorem lin_quad (S : OSSetup D f bF β μ γ βt) :
    IsLittleOP (fun _ => gaussianField (spectralMeasure volume f)) atTop
      (fun N ω => (WithLp.toLp 2 (invSqrtD (D.K N) (D.aE (D.lamC bF β μ) N) *ᵥ
        ∑ k ∈ D.K N, D.qT bF (spectralMeasure volume f) βt β μ N ω k •
          D.gcT bF (spectralMeasure volume f) βt N ω k) : EuclideanSpace ℝ (Fin (J + 2)))) 1 := by
  refine isLittleOP_toLp_of_coord fun m => ?_
  have hq := M.qNorm_isLittleOP S
  have hm := M.gDev_isLittleOP S m
  refine (hq.add (IsLittleOP.mul_real hq hm)).of_norm_le 1 ?_
  filter_upwards [S.good] with N hN ω
  have hT := hN.2.2.2.2.2.1
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  refine (abs_quad_coord_le (D.K N) _ _ _ m (hT m)).trans (le_of_eq ?_)
  have h1 := relDev_nonneg (D.K N) (D.gcT bF (spectralMeasure volume f) βt N ω) (D.aE (D.lamC bF β μ) N) m
  rw [abs_of_nonneg (by positivity)]
  ring
end ContModelD

end Microergodic
