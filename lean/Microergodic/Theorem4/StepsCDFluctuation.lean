import Mathlib
import Microergodic.Theorem4.StepsCDGram
import GaussianLean.Elementary.TaylorJets
import GaussianLean.Matrices.GramDeviation

/-!
# Step (d) of Proposition `prop:onestep`: the random regressors in the fluctuation
(paper: proof of Proposition `prop:onestep`, (d) "Random regressors": "`Z_k = Z⁰_kψ_k(β̃)`; every
fluctuation term has the form `S(β') = ∑_kΦ_k(β')(Z⁰_k - EZ⁰_k)` … By Taylor's formula,
`S(β̃) = S(β) + δβS'(β) + ½δβ²S''(β̄)`"; "the `β`-regressor also depends on `μ̃` … `(μ̃_j - μ_j)S_j(β̃)`")

With `e_k = Z⁰_k - a(k)ᵀμ` (`ContDesign.eZ`), `Z_k - m_k(θ) = ψ_k(β̃)e_k` (`ContModelD.resT_eq`), the `m`-th
coordinate of `T⁻¹{∑_k∇^c m_k(θ̃)(Z_k - m_k(θ)) - ∑_k a^e(k)e_k}` is `T_m⁻¹∑_k(ψ_k∇^c_m m_k(θ̃) - a^e_m(k))e_k`:

* `abs_sum_jet_le`: for coefficients with second-order jets (`Jet2`), `∑_kΦ_k(β̃)e_k` is bounded by the linear
  statistics `∑_kΦ_k(β)e_k`, `δβ∑_kΦ'_k(β)e_k` (Step 2: `O_P(‖Φ‖₂)`, `ContModelD.linStat_isBigOP`) and the crude
  remainder `C(Λδβ)²∑_kG_k|e_k|` (`ContModelD.absStat_isBigOP`);
* `ContModelD.fluct_castSucc`: the coordinates `a_i`, `Φ_k = ψ_ka_i(k;·)`, `Φ_k(β) = a_i(k)`;
* `ContModelD.fluct_last`: the `β`-coordinate, `ψ_k(∑_jμ̃_j∂_βB_j/B_0 + 2μ̃_0 log N) - λ^c(k)`, split as
  `(ψλ - λ) + 2μ_0 log N(ψ - 1) + ∑_jδμ_j ψ∂_βB_j/B_0 + 2δμ_0 log N ψ`, the `δμ` terms with the crude bound of (b);
* `ContModelD.lin_fluct`: the field `fluct` of `OneStepLinFacts`.

`abs_sum_jet_le` is general and lives in `GaussianLean/Elementary/TaylorJets.lean`.
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean Finset Metric Asymptotics
open scoped Real Topology ENNReal

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d J : ℕ}

namespace ContModelD

variable {D : ContDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ}
  {𝓑 : Set ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : ContModelD D f μ bF eF ℓ 𝓑 β γ γR)
include M

variable [IsFiniteMeasure (spectralMeasure volume f)] {βt : ℕ → (Freq d → ℝ) → ℝ}

/-- The coordinates of the fluctuation vector. -/
lemma fluct_coord (N : ℕ) (ω : Freq d → ℝ) (m : Fin (J + 2)) :
    (invSqrtD (D.K N) (D.aE (D.lamC bF β μ) N) *ᵥ
      (∑ k ∈ D.K N, D.resT bF (spectralMeasure volume f) βt β μ N ω k •
          D.gcT bF (spectralMeasure volume f) βt N ω k -
        ∑ k ∈ D.K N, (‖D.X (spectralMeasure volume f) k ω‖ ^ 2 / D.B0 k - D.a k ⬝ᵥ μ) •
          D.aE (D.lamC bF β μ) N k)) m =
      (D.Td (D.lamC bF β μ) N m)⁻¹ * ∑ k ∈ D.K N, (D.B0 k / D.Bb bF (βt N ω) 0 k *
        D.gcT bF (spectralMeasure volume f) βt N ω k m - D.aE (D.lamC bF β μ) N k m) *
          D.eZ (spectralMeasure volume f) μ k ω := by
  simp only [invSqrtD, mulVec_diagonal, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    M.resT_eq, ContDesign.Td]
  rw [← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  simp only [ContDesign.eZ]; ring
/-- **The coordinates `a_i` of the fluctuation**. -/
theorem fluct_castSucc (S : OSSetup D f bF β μ γ βt) (i : Fin (J + 1)) :
    IsLittleOP (fun _ => gaussianField (spectralMeasure volume f)) atTop
      (fun N ω => (invSqrtD (D.K N) (D.aE (D.lamC bF β μ) N) *ᵥ
      (∑ k ∈ D.K N, D.resT bF (spectralMeasure volume f) βt β μ N ω k •
          D.gcT bF (spectralMeasure volume f) βt N ω k -
        ∑ k ∈ D.K N, (‖D.X (spectralMeasure volume f) k ω‖ ^ 2 / D.B0 k - D.a k ⬝ᵥ μ) •
          D.aE (D.lamC bF β μ) N k)) i.castSucc) 1 := by
  set A : ℕ → Set (Freq d → ℝ) := fun N => {ω | |βt N ω - β| ≤ S.ε N}
  have hC := S.hC
  have hB := S.hB
  set T : ℕ → ℝ := fun N => D.Td (D.lamC bF β μ) N i.castSucc
  set G : (Fin d → ℤ) → ℝ := fun k => (1 + ‖freqPt D.L k‖) ^ (-γ i)
  set e := D.eZ (spectralMeasure volume f) μ
  have hG0 : ∀ k, 0 ≤ G k := fun k => Real.rpow_nonneg (by positivity) _
  -- the linear statistic `∑_k φ'_k e_k/T`
  have hY1 := M.linStat_isBigOP (c := fun N k => (T N)⁻¹ * S.φ1 i k)
    (s := fun N => (S.C + 1) * D.LN N * √(S.B + 1)) (by
      filter_upwards [S.good] with N hN
      have := hN.1; positivity) (by
      filter_upwards [S.good] with N hN
      obtain ⟨hL1, -, -, -, -, hT, -, hBN, hCB⟩ := hN
      have hTi : 0 < T N := hT i.castSucc
      have hφ : ∀ k ∈ D.K N, |S.φ1 i k| ≤ S.C * D.LN N * G k := fun k hk => by
        have := ((hCB β (by simp [S.hε0 N]) k hk).jφ i).h1
        simpa only [mul_comm, mul_left_comm, mul_assoc] using this
      calc ∑ k ∈ D.K N, ((T N)⁻¹ * S.φ1 i k) ^ 2 ≤ ∑ k ∈ D.K N, ((T N)⁻¹ * (S.C * D.LN N)) ^ 2 * G k ^ 2 := by
            refine sum_le_sum fun k hk => ?_
            rw [← mul_pow, ← sq_abs, abs_mul, abs_of_pos (inv_pos.2 hTi)]
            refine pow_le_pow_left₀ (by positivity) ?_ 2
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hφ k hk) (by positivity)
        _ = ((T N)⁻¹ * (S.C * D.LN N)) ^ 2 * ∑ k ∈ D.K N, G k ^ 2 := by rw [mul_sum]
        _ ≤ ((T N)⁻¹ * (S.C * D.LN N)) ^ 2 * (S.B * T N ^ 2) := by gcongr; exact hBN i
        _ = (S.C * D.LN N) ^ 2 * S.B := by field_simp
        _ ≤ ((S.C + 1) * D.LN N * √(S.B + 1)) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
            have : 0 ≤ D.LN N ^ 2 := sq_nonneg _
            have h1 : (S.C * D.LN N) ^ 2 ≤ ((S.C + 1) * D.LN N) ^ 2 :=
              pow_le_pow_left₀ (by positivity) (by nlinarith) 2
            nlinarith)
  -- the crude remainder `∑_k G_k|e_k|/T`
  have hY2 := M.absStat_isBigOP (E := fun N k => (T N)⁻¹ * G k)
    (fun N k => mul_nonneg (inv_nonneg.2 (D.Td_nonneg _ N _)) (hG0 k))
    (s := fun N => √(S.B + 1) * √((D.K N).card : ℝ)) (by
      filter_upwards [S.good] with N hN
      have := hN.2.2.2.2.1; positivity) (by
      filter_upwards [S.good] with N hN
      obtain ⟨-, -, -, -, -, hT, -, hBN, -⟩ := hN
      have hTi : 0 < T N := hT i.castSucc
      rw [← mul_sum, inv_mul_le_iff₀ hTi]
      refine (sum_le_sqrt_card_mul_l2 _ _).trans ?_
      have := l2G_le S i (hBN i)
      calc √((D.K N).card : ℝ) * √(∑ k ∈ D.K N, G k ^ 2) ≤ √((D.K N).card : ℝ) * (√S.B * T N) := by gcongr
        _ ≤ √((D.K N).card : ℝ) * (√(S.B + 1) * T N) := by
            gcongr; linarith
        _ = _ := by ring)
  have h1 := IsBigOP.scale_tendsto hY1 (d := S.ε) (by
    have := (S.hεL 1).const_mul ((S.C + 1) * √(S.B + 1))
    rw [mul_zero] at this
    refine this.congr fun N => ?_
    ring)
  have h2 := IsBigOP.scale_tendsto hY2 (d := fun N => S.C * (S.ε N ^ 2 * D.LN N ^ 3)) (by
    have := (rate_ε2 S).const_mul (S.C * √(S.B + 1))
    rw [mul_zero] at this
    refine this.congr fun N => ?_
    ring)
  have h1' := h1.congr_norm (Y := fun N ω => |S.ε N * ∑ k ∈ D.K N, (T N)⁻¹ * S.φ1 i k * e k ω|)
    (Eventually.of_forall fun N ω => by rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs])
  refine isLittleOP_of_abs_le_on A S.hA ?_ (h1'.add h2)
  filter_upwards [S.good] with N hN ω hω
  obtain ⟨hL1, -, -, -, -, hT, -, -, hCB⟩ := hN
  have hω' : |βt N ω - β| ≤ S.ε N := hω
  have hTi : 0 < T N := hT i.castSucc
  rw [M.fluct_coord N ω, abs_mul, abs_of_pos (inv_pos.2 hTi)]
  have hjet : ∀ k ∈ D.K N, Jet2 (D.B0 k / D.Bb bF (βt N ω) 0 k * D.gcT bF (spectralMeasure volume f) βt N ω k
      i.castSucc - D.aE (D.lamC bF β μ) N k i.castSucc) 0 (S.φ1 i k) (βt N ω - β) (G k) (D.LN N) S.C := by
    intro k hk
    rw [ContDesign.gcT_castSucc, ContDesign.aE_castSucc]
    exact (hCB _ hω' k hk).jφ i
  have h := abs_sum_jet_le (D.K N) (e := fun k => e k ω) (inv_nonneg.2 hTi.le) hjet
  simp only [mul_zero, zero_mul, sum_const_zero, abs_zero, zero_add] at h
  refine h.trans ?_
  have hε0 := S.hε0 N
  have hW : 0 ≤ ∑ k ∈ D.K N, (T N)⁻¹ * G k * |e k ω| :=
    sum_nonneg fun k _ => mul_nonneg (mul_nonneg (inv_nonneg.2 hTi.le) (hG0 k)) (abs_nonneg _)
  have hL : D.LN N ^ 2 ≤ D.LN N ^ 3 := by nlinarith
  simp only [abs_mul, abs_of_nonneg hε0]
  refine add_le_add ?_ ?_
  · exact mul_le_mul_of_nonneg_right hω' (abs_nonneg _)
  · have hp : (D.LN N * |βt N ω - β|) ^ 2 ≤ S.ε N ^ 2 * D.LN N ^ 3 := by
      calc (D.LN N * |βt N ω - β|) ^ 2 ≤ (D.LN N * S.ε N) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hω' (by linarith)) 2
        _ = S.ε N ^ 2 * D.LN N ^ 2 := by ring
        _ ≤ S.ε N ^ 2 * D.LN N ^ 3 := by gcongr
    calc S.C * (D.LN N * |βt N ω - β|) ^ 2 * ∑ k ∈ D.K N, (T N)⁻¹ * G k * |e k ω|
        ≤ S.C * (S.ε N ^ 2 * D.LN N ^ 3) * ∑ k ∈ D.K N, (T N)⁻¹ * G k * |e k ω| := by gcongr
      _ = _ := rfl
/-- **The jets of the `β`-coordinate**: with `ψ = B_0(k)/B_0(k;b)`, `g_j = ∂_βB_j(k;b)/B_0(k;b)`,
`Φ = (ψ∑_jμ_jg_j - λ(k)) + 2μ_0 log N(ψ - 1)` and `H_j = ψg_j + [j = 0]2 log N ψ`. -/
lemma last_jets {N : ℕ} {b : ℝ} {k : Fin d → ℤ} {Λ C : ℝ}
    {φ1 g1 : Fin (J + 1) → (Fin d → ℤ) → ℝ} {lam1 ψ1 : (Fin d → ℤ) → ℝ}
    (CB : CoefBounds D bF β μ γ b k Λ C φ1 g1 lam1 ψ1) (hlog : |Real.log (D.R N)| ≤ Λ) (hΛ1 : 1 ≤ Λ) :
    Jet2 (D.B0 k / D.Bb bF b 0 k * ∑ j, μ j * D.dBb bF b j k / D.Bb bF b 0 k -
        ∑ j, μ j * D.dBb bF β j k / D.Bb bF β 0 k +
        2 * μ 0 * Real.log (D.R N) * (D.B0 k / D.Bb bF b 0 k - 1)) 0
      (lam1 k + 2 * μ 0 * Real.log (D.R N) * ψ1 k) (b - β) Λ Λ (C * (1 + 2 * |μ 0|)) ∧
    (∀ j, Jet2 (D.B0 k / D.Bb bF b 0 k * (D.dBb bF b j k / D.Bb bF b 0 k) +
        if j = 0 then 2 * Real.log (D.R N) * (D.B0 k / D.Bb bF b 0 k) else 0)
      (D.dBb bF β j k / D.Bb bF β 0 k + if j = 0 then 2 * Real.log (D.R N) else 0)
      (g1 j k + if j = 0 then 2 * Real.log (D.R N) * ψ1 k else 0) (b - β)
      ((1 + ‖freqPt D.L k‖) ^ (-γ j) * Λ) Λ (3 * C + 2)) := by
  have hΛ0 : 0 ≤ Λ := by linarith
  have hC0 : 0 ≤ C := by have := CB.jψ.CG_nonneg; simpa using this
  set ψ := D.B0 k / D.Bb bF b 0 k
  set a := 2 * μ 0 * Real.log (D.R N)
  have ha : |a| ≤ 2 * |μ 0| * Λ := by
    simp only [a, abs_mul, abs_two]; exact mul_le_mul_of_nonneg_left hlog (by positivity)
  -- `ψ` with value `1`
  have Jψ : Jet2 ψ 1 (ψ1 k) (b - β) 1 Λ (C + 1) := by
    have J := CB.jψ
    have hCC : C * 1 ≤ (C + 1) * 1 := by linarith
    refine ⟨by simp; linarith, ?_, ?_, ?_⟩
    · exact J.h1.trans (mul_le_mul_of_nonneg_right hCC hΛ0)
    · have := J.hd; simp only [sub_zero] at this
      exact this.trans (mul_le_mul_of_nonneg_right hCC (by positivity))
    · have := J.h2; simp only [sub_zero] at this
      exact this.trans (mul_le_mul_of_nonneg_right hCC (by positivity))
  refine ⟨?_, fun j => ?_⟩
  · have J1 := (CB.jψ.const_mul a).mono (G' := Λ) (C' := 2 * |μ 0| * C) hΛ0 (by
      calc |a| * C * 1 ≤ 2 * |μ 0| * Λ * C * 1 := by gcongr
        _ = _ := by ring)
    have J2 := CB.jlam.add J1
    refine (J2.mono_C hΛ0 hΛ0 (le_of_eq (by ring))).congr ?_ (by ring) rfl
    ring
  · have hG0 : (1 + ‖freqPt D.L k‖) ^ (-γ 0) = 1 := by rw [M.model.gamma_zero, neg_zero, Real.rpow_zero]
    have hG : 0 ≤ (1 + ‖freqPt D.L k‖) ^ (-γ j) * Λ := mul_nonneg (Real.rpow_nonneg (by positivity) _) hΛ0
    by_cases hj : j = 0
    · subst hj
      simp only [ite_true]
      have J1 := (Jψ.const_mul (2 * Real.log (D.R N))).mono (G' := (1 + ‖freqPt D.L k‖) ^ (-γ 0) * Λ)
        (C' := 2 * (C + 1)) hΛ0 (by
          rw [hG0, one_mul, abs_mul, abs_two]
          calc 2 * |Real.log (D.R N)| * (C + 1) * 1 ≤ 2 * Λ * (C + 1) * 1 := by gcongr
            _ = _ := by ring)
      refine ((CB.jg 0).add J1).mono_C hΛ0 hG (by linarith) |>.congr rfl (by ring) rfl
    · simp only [hj, ite_false, add_zero]
      exact (CB.jg j).mono_C hΛ0 hG (by linarith)
/-- **The decomposition of the `β`-coefficient**: `ψ∇^c_β m_k(θ̃) - λ^c(k) = Φ + ∑_jδμ_jH_j`. -/
lemma last_decomp {N : ℕ} {ω : Freq d → ℝ} {k : Fin d → ℤ} (hB : 0 < D.Bb bF (βt N ω) 0 k) :
    D.B0 k / D.Bb bF (βt N ω) 0 k * D.gcT bF (spectralMeasure volume f) βt N ω k (Fin.last _) -
        D.aE (D.lamC bF β μ) N k (Fin.last _) =
      (D.B0 k / D.Bb bF (βt N ω) 0 k * ∑ j, μ j * D.dBb bF (βt N ω) j k / D.Bb bF (βt N ω) 0 k -
        ∑ j, μ j * D.dBb bF β j k / D.Bb bF β 0 k +
        2 * μ 0 * Real.log (D.R N) * (D.B0 k / D.Bb bF (βt N ω) 0 k - 1)) +
      ∑ j, (D.muAt bF (spectralMeasure volume f) (βt N ω) N ω j - μ j) *
        (D.B0 k / D.Bb bF (βt N ω) 0 k * (D.dBb bF (βt N ω) j k / D.Bb bF (βt N ω) 0 k) +
          if j = 0 then 2 * Real.log (D.R N) * (D.B0 k / D.Bb bF (βt N ω) 0 k) else 0) := by
  set b := βt N ω
  set ψ := D.B0 k / D.Bb bF b 0 k
  have hab0 : D.ab bF b k 0 = 1 := div_self hB.ne'
  rw [ContDesign.gcT_last, ContDesign.aE_last, hab0, ContDesign.lamC]
  simp only [mul_add, mul_ite, mul_zero, sum_add_distrib, Fintype.sum_ite_eq']
  rw [mul_sum, mul_sum]
  have e : ∀ j, ψ * (D.muAt bF (spectralMeasure volume f) b N ω j * D.dBb bF b j k / D.Bb bF b 0 k) =
      ψ * (μ j * D.dBb bF b j k / D.Bb bF b 0 k) + (D.muAt bF (spectralMeasure volume f) b N ω j - μ j) *
        (ψ * (D.dBb bF b j k / D.Bb bF b 0 k)) := fun j => by ring
  rw [sum_congr rfl fun j _ => e j, sum_add_distrib]
  ring
/-- **The `β`-coordinate of the fluctuation**. -/
theorem fluct_last (S : OSSetup D f bF β μ γ βt) :
    IsLittleOP (fun _ => gaussianField (spectralMeasure volume f)) atTop
      (fun N ω => (invSqrtD (D.K N) (D.aE (D.lamC bF β μ) N) *ᵥ
      (∑ k ∈ D.K N, D.resT bF (spectralMeasure volume f) βt β μ N ω k •
          D.gcT bF (spectralMeasure volume f) βt N ω k -
        ∑ k ∈ D.K N, (‖D.X (spectralMeasure volume f) k ω‖ ^ 2 / D.B0 k - D.a k ⬝ᵥ μ) •
          D.aE (D.lamC bF β μ) N k)) (Fin.last _)) 1 := by
  set A : ℕ → Set (Freq d → ℝ) := fun N => {ω | |βt N ω - β| ≤ S.ε N}
  have hC := S.hC
  have hB := S.hB
  have hCk := S.hCk
  set T : ℕ → ℝ := fun N => D.Td (D.lamC bF β μ) N (Fin.last _)
  set Tj : ℕ → Fin (J + 1) → ℝ := fun N j => D.Td (D.lamC bF β μ) N j.castSucc
  set ρ : ℕ → ℝ := fun N => pilotRate d (D.R N)
  set L : ℕ → ℝ := fun N => D.LN N
  set G : Fin (J + 1) → (Fin d → ℤ) → ℝ := fun j k => (1 + ‖freqPt D.L k‖) ^ (-γ j)
  set e := D.eZ (spectralMeasure volume f) μ
  set Cμ := S.C * (1 + 2 * |μ 0|)
  set CH := 3 * S.C + 2
  have hCμ : 0 ≤ Cμ := by positivity
  have hCH : 0 ≤ CH := by positivity
  have hG0 : ∀ j k, 0 ≤ G j k := fun j k => Real.rpow_nonneg (by positivity) _
  set Φ1 : ℕ → (Fin d → ℤ) → ℝ := fun N k => S.lam1 k + 2 * μ 0 * Real.log (D.R N) * S.ψ1 k
  set H0 : ℕ → Fin (J + 1) → (Fin d → ℤ) → ℝ := fun N j k =>
    D.dBb bF β j k / D.Bb bF β 0 k + if j = 0 then 2 * Real.log (D.R N) else 0
  set H1 : ℕ → Fin (J + 1) → (Fin d → ℤ) → ℝ := fun N j k =>
    S.g1 j k + if j = 0 then 2 * Real.log (D.R N) * S.ψ1 k else 0
  set α : ℕ → Fin (J + 1) → ℝ := fun N j => (Tj N j * T N * D.cN N)⁻¹
  -- the good `N`, at `b = β`
  have hgood : ∀ᶠ N in atTop, 1 ≤ L N ∧ 0 < T N ∧ (∀ j, 0 < Tj N j) ∧ 0 < ρ N ∧ 0 < ((D.K N).card : ℝ) ∧
      √((D.K N).card : ℝ) ≤ √S.Ck * T N ∧ (∀ j, √(∑ k ∈ D.K N, G j k ^ 2) ≤ √S.B * Tj N j) ∧
      (T N * D.cN N)⁻¹ ≤ √S.Ck * (ρ N * L N) ∧ 0 < D.cN N ∧
      (∀ k ∈ D.K N, |Φ1 N k| ≤ Cμ * L N * L N) ∧ (∀ j, ∀ k ∈ D.K N, |H0 N j k| ≤ CH * (G j k * L N)) ∧
      (∀ j, ∀ k ∈ D.K N, |H1 N j k| ≤ CH * (G j k * L N) * L N) := by
    filter_upwards [S.good] with N hN
    obtain ⟨hL1, hlR, hlRL, hρ, hK, hT, hKT, hBN, hCB⟩ := hN
    have hsK := sqrtK_le S hKT
    have hTl := hT (Fin.last _)
    have hcN : 0 < D.cN N := by simp only [ContDesign.cN]; have := hL1; positivity
    have hlog : |Real.log (D.R N)| ≤ D.LN N := by rw [abs_of_nonneg hlR]; exact hlRL
    have hjβ := fun k hk => M.last_jets (N := N) (hCB β (by simp [S.hε0 N]) k hk) hlog hL1
    refine ⟨hL1, hTl, fun j => hT _, hρ, hK, hsK, fun j => l2G_le S j (hBN j), ?_, hcN,
      fun k hk => (hjβ k hk).1.h1, fun j k hk => ((hjβ k hk).2 j).h0, fun j k hk => ((hjβ k hk).2 j).h1⟩
    have e : (T N * D.cN N)⁻¹ = (T N)⁻¹ * (ρ N * √((D.K N).card : ℝ) * L N) := by
      simp only [ContDesign.cN, mul_inv, inv_inv]; rfl
    rw [e, inv_mul_le_iff₀ hTl]
    calc ρ N * √((D.K N).card : ℝ) * L N ≤ ρ N * (√S.Ck * T N) * L N := by gcongr
      _ = _ := by ring
  -- the linear statistics and crude bounds
  have hY1 := M.linStat_isBigOP (c := fun N k => (T N)⁻¹ * Φ1 N k)
    (s := fun N => (Cμ + 1) * √(S.Ck + 1) * L N ^ 2) (by
      filter_upwards [hgood] with N hN; have := hN.1; positivity) (by
      filter_upwards [hgood] with N hN
      obtain ⟨hL1, hT, -, -, hK, hsK, -, -, -, hΦ, -, -⟩ := hN
      calc ∑ k ∈ D.K N, ((T N)⁻¹ * Φ1 N k) ^ 2 ≤ ∑ _k ∈ D.K N, ((T N)⁻¹ * (Cμ * L N * L N)) ^ 2 := by
            refine sum_le_sum fun k hk => ?_
            rw [← sq_abs, abs_mul, abs_of_pos (inv_pos.2 hT)]
            exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hΦ k hk) (by positivity)) 2
        _ = ((T N)⁻¹ * √((D.K N).card : ℝ)) ^ 2 * (Cμ * L N ^ 2) ^ 2 := by
            rw [sum_const, nsmul_eq_mul, mul_pow ((T N)⁻¹) (√_), Real.sq_sqrt hK.le]; ring
        _ ≤ (√S.Ck) ^ 2 * (Cμ * L N ^ 2) ^ 2 := by
            gcongr
            rw [inv_mul_le_iff₀ hT]; linarith
        _ ≤ ((Cμ + 1) * √(S.Ck + 1) * L N ^ 2) ^ 2 := by
            have e1 : ((Cμ + 1) * √(S.Ck + 1) * L N ^ 2) ^ 2 = (S.Ck + 1) * ((Cμ + 1) ^ 2 * (L N ^ 2) ^ 2) := by
              rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; ring
            rw [e1, Real.sq_sqrt hCk, mul_pow]
            gcongr <;> linarith)
  have hY2 := M.absStat_isBigOP (E := fun N _ => (T N)⁻¹ * L N)
    (fun N k => mul_nonneg (inv_nonneg.2 (D.Td_nonneg _ N _)) (by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + D.R N by linarith [M.model.R_pos N])
      simp only [L, ContDesign.LN]; linarith))
    (s := fun N => √(S.Ck + 1) * √((D.K N).card : ℝ) * L N) (by
      filter_upwards [hgood] with N hN; have := hN.1; have := hN.2.2.2.2.1; positivity) (by
      filter_upwards [hgood] with N hN
      obtain ⟨hL1, hT, -, -, hK, hsK, -⟩ := hN
      rw [sum_const, nsmul_eq_mul]
      have hKe : √((D.K N).card : ℝ) * √((D.K N).card : ℝ) = ((D.K N).card : ℝ) := Real.mul_self_sqrt hK.le
      have h1 : √((D.K N).card : ℝ) * (T N)⁻¹ ≤ √(S.Ck + 1) := by
        rw [mul_inv_le_iff₀ hT]
        exact hsK.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) hT.le)
      calc ((D.K N).card : ℝ) * ((T N)⁻¹ * L N) =
          (√((D.K N).card : ℝ) * √((D.K N).card : ℝ)) * ((T N)⁻¹ * L N) := by rw [hKe]
        _ = √((D.K N).card : ℝ) * (√((D.K N).card : ℝ) * (T N)⁻¹) * L N := by ring
        _ ≤ √((D.K N).card : ℝ) * √(S.Ck + 1) * L N :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)) (by linarith)
        _ = _ := by ring)
  have hY5 : ∀ j, IsBigOP (fun _ => gaussianField (spectralMeasure volume f)) atTop
      (fun N ω => ∑ k ∈ D.K N, α N j * H0 N j k * e k ω)
      (fun N => (CH + 1) * √(S.B + 1) * √(S.Ck + 1) * (ρ N * L N ^ 2)) := fun j =>
    M.linStat_isBigOP (c := fun N k => α N j * H0 N j k) (by
      filter_upwards [hgood] with N hN
      have : 0 < L N := by linarith [hN.1]
      have := hN.2.2.2.1; positivity) (by
      filter_upwards [hgood] with N hN
      obtain ⟨hL1, hT, hTj, hρ, hK, hsK, hGj, hTc, hcN, -, hH0, -⟩ := hN
      have hα : 0 < α N j := inv_pos.2 (mul_pos (mul_pos (hTj j) hT) hcN)
      have hαe : α N j * Tj N j = (T N * D.cN N)⁻¹ := by
        have := (hTj j).ne'; have := hT.ne'; have := hcN.ne'
        simp only [α]; field_simp
      calc ∑ k ∈ D.K N, (α N j * H0 N j k) ^ 2 ≤ ∑ k ∈ D.K N, (α N j * (CH * L N)) ^ 2 * G j k ^ 2 := by
            refine sum_le_sum fun k hk => ?_
            rw [← mul_pow, ← sq_abs, abs_mul, abs_of_pos hα]
            refine pow_le_pow_left₀ (by positivity) ?_ 2
            calc α N j * |H0 N j k| ≤ α N j * (CH * (G j k * L N)) := mul_le_mul_of_nonneg_left (hH0 j k hk) hα.le
              _ = _ := by ring
        _ = (α N j * (CH * L N)) ^ 2 * (√(∑ k ∈ D.K N, G j k ^ 2)) ^ 2 := by
            rw [← mul_sum, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
        _ ≤ (α N j * (CH * L N)) ^ 2 * (√S.B * Tj N j) ^ 2 := by gcongr; exact hGj j
        _ = (CH * L N * √S.B) ^ 2 * (α N j * Tj N j) ^ 2 := by ring
        _ ≤ (CH * L N * √S.B) ^ 2 * (√S.Ck * (ρ N * L N)) ^ 2 := by
            rw [hαe]; gcongr
        _ ≤ ((CH + 1) * √(S.B + 1) * √(S.Ck + 1) * (ρ N * L N ^ 2)) ^ 2 := by
            have hL0 : 0 < L N := by linarith
            have h : CH * L N * √S.B * (√S.Ck * (ρ N * L N)) ≤
                (CH + 1) * √(S.B + 1) * √(S.Ck + 1) * (ρ N * L N ^ 2) := by
              calc CH * L N * √S.B * (√S.Ck * (ρ N * L N)) = CH * √S.B * √S.Ck * (ρ N * L N ^ 2) := by ring
                _ ≤ (CH + 1) * √(S.B + 1) * √(S.Ck + 1) * (ρ N * L N ^ 2) := by
                    gcongr <;> linarith
            rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h 2)
  have hY6 : ∀ j, IsBigOP (fun _ => gaussianField (spectralMeasure volume f)) atTop
      (fun N ω => ∑ k ∈ D.K N, α N j * H1 N j k * e k ω)
      (fun N => (CH + 1) * √(S.B + 1) * √(S.Ck + 1) * (ρ N * L N ^ 3)) := fun j =>
    M.linStat_isBigOP (c := fun N k => α N j * H1 N j k) (by
      filter_upwards [hgood] with N hN
      have : 0 < L N := by linarith [hN.1]
      have := hN.2.2.2.1; positivity) (by
      filter_upwards [hgood] with N hN
      obtain ⟨hL1, hT, hTj, hρ, hK, hsK, hGj, hTc, hcN, -, -, hH1⟩ := hN
      have hα : 0 < α N j := inv_pos.2 (mul_pos (mul_pos (hTj j) hT) hcN)
      have hαe : α N j * Tj N j = (T N * D.cN N)⁻¹ := by
        have := (hTj j).ne'; have := hT.ne'; have := hcN.ne'
        simp only [α]; field_simp
      calc ∑ k ∈ D.K N, (α N j * H1 N j k) ^ 2 ≤ ∑ k ∈ D.K N, (α N j * (CH * L N * L N)) ^ 2 * G j k ^ 2 := by
            refine sum_le_sum fun k hk => ?_
            rw [← mul_pow, ← sq_abs, abs_mul, abs_of_pos hα]
            refine pow_le_pow_left₀ (by positivity) ?_ 2
            calc α N j * |H1 N j k| ≤ α N j * (CH * (G j k * L N) * L N) :=
                  mul_le_mul_of_nonneg_left (hH1 j k hk) hα.le
              _ = _ := by ring
        _ = (α N j * (CH * L N * L N)) ^ 2 * (√(∑ k ∈ D.K N, G j k ^ 2)) ^ 2 := by
            rw [← mul_sum, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
        _ ≤ (α N j * (CH * L N * L N)) ^ 2 * (√S.B * Tj N j) ^ 2 := by gcongr; exact hGj j
        _ = (CH * L N * L N * √S.B) ^ 2 * (α N j * Tj N j) ^ 2 := by ring
        _ ≤ (CH * L N * L N * √S.B) ^ 2 * (√S.Ck * (ρ N * L N)) ^ 2 := by
            rw [hαe]; gcongr
        _ ≤ ((CH + 1) * √(S.B + 1) * √(S.Ck + 1) * (ρ N * L N ^ 3)) ^ 2 := by
            have hL0 : 0 < L N := by linarith
            have h : CH * L N * L N * √S.B * (√S.Ck * (ρ N * L N)) ≤
                (CH + 1) * √(S.B + 1) * √(S.Ck + 1) * (ρ N * L N ^ 3) := by
              calc CH * L N * L N * √S.B * (√S.Ck * (ρ N * L N)) = CH * √S.B * √S.Ck * (ρ N * L N ^ 3) := by
                    ring
                _ ≤ (CH + 1) * √(S.B + 1) * √(S.Ck + 1) * (ρ N * L N ^ 3) := by
                    gcongr <;> linarith
            rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h 2)
  have hLnn : ∀ N, 0 ≤ L N := fun N => by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + D.R N by linarith [M.model.R_pos N])
    simp only [L, ContDesign.LN]; linarith
  have hY7 : ∀ j, IsBigOP (fun _ => gaussianField (spectralMeasure volume f)) atTop
      (fun N ω => ∑ k ∈ D.K N, |α N j| * (G j k * L N) * |e k ω|)
      (fun N => √(S.B + 1) * √(S.Ck + 1) * (ρ N * √((D.K N).card : ℝ) * L N ^ 2)) := fun j =>
    M.absStat_isBigOP (E := fun N k => |α N j| * (G j k * L N))
      (fun N k => mul_nonneg (abs_nonneg _) (mul_nonneg (hG0 j k) (hLnn N))) (by
      filter_upwards [hgood] with N hN
      have : 0 < L N := by linarith [hN.1]
      have := hN.2.2.2.1; have := hN.2.2.2.2.1; positivity) (by
      filter_upwards [hgood] with N hN
      obtain ⟨hL1, hT, hTj, hρ, hK, hsK, hGj, hTc, hcN, -⟩ := hN
      have hα : 0 < α N j := inv_pos.2 (mul_pos (mul_pos (hTj j) hT) hcN)
      have hαe : α N j * Tj N j = (T N * D.cN N)⁻¹ := by
        have := (hTj j).ne'; have := hT.ne'; have := hcN.ne'
        simp only [α]; field_simp
      have hL0 : 0 < L N := by linarith
      rw [abs_of_pos hα]
      calc ∑ k ∈ D.K N, α N j * (G j k * L N) = α N j * L N * ∑ k ∈ D.K N, G j k := by
            rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
        _ ≤ α N j * L N * (√((D.K N).card : ℝ) * (√S.B * Tj N j)) := by
            gcongr
            exact (sum_le_sqrt_card_mul_l2 _ _).trans (mul_le_mul_of_nonneg_left (hGj j) (Real.sqrt_nonneg _))
        _ = L N * √((D.K N).card : ℝ) * √S.B * (α N j * Tj N j) := by ring
        _ ≤ L N * √((D.K N).card : ℝ) * √S.B * (√S.Ck * (ρ N * L N)) := by rw [hαe]; gcongr
        _ ≤ √(S.B + 1) * √(S.Ck + 1) * (ρ N * √((D.K N).card : ℝ) * L N ^ 2) := by
            calc L N * √((D.K N).card : ℝ) * √S.B * (√S.Ck * (ρ N * L N)) =
                √S.B * √S.Ck * (ρ N * √((D.K N).card : ℝ) * L N ^ 2) := by ring
              _ ≤ _ := by gcongr <;> linarith)
  -- the `o_P(1)` terms
  have hε : Tendsto S.ε atTop (𝓝 0) := by simpa using S.hεL 0
  have o1 := IsBigOP.scale_tendsto hY1 (d := S.ε) (by
    have := (S.hεL 2).const_mul ((Cμ + 1) * √(S.Ck + 1))
    rw [mul_zero] at this
    exact this.congr fun N => by simp only [L]; ring)
  have o2 := IsBigOP.scale_tendsto hY2 (d := fun N => Cμ * (S.ε N ^ 2 * L N ^ 2)) (by
    have := (rate_ε2 S).const_mul (Cμ * √(S.Ck + 1))
    rw [mul_zero] at this
    exact this.congr fun N => by simp only [L]; ring)
  have o5 := fun j => IsBigOP.scale_tendsto (hY5 j) (d := fun _ => 1) (by
    have := (S.hρL 2).const_mul ((CH + 1) * √(S.B + 1) * √(S.Ck + 1))
    rw [mul_zero] at this
    exact this.congr fun N => by simp only [ρ, L]; ring)
  have o6 := fun j => IsBigOP.scale_tendsto (hY6 j) (d := S.ε) (by
    have := (hε.mul (S.hρL 3)).const_mul ((CH + 1) * √(S.B + 1) * √(S.Ck + 1))
    rw [mul_zero, mul_zero] at this
    exact this.congr fun N => by simp only [ρ, L]; ring)
  have o7 := fun j => IsBigOP.scale_tendsto (hY7 j) (d := fun N => CH * (S.ε N ^ 2 * L N ^ 2)) (by
    have := ((rate_ε2 S).mul (S.hρL 1)).const_mul (CH * √(S.B + 1) * √(S.Ck + 1))
    rw [mul_zero, mul_zero] at this
    exact this.congr fun N => by simp only [ρ, L]; ring)
  have habs : ∀ {X : ℕ → (Freq d → ℝ) → ℝ}, IsLittleOP (fun _ => gaussianField (spectralMeasure volume f)) atTop X 1 →
      IsLittleOP (fun _ => gaussianField (spectralMeasure volume f)) atTop (fun N ω => |X N ω|) 1 := fun h =>
    h.congr_norm (Eventually.of_forall fun N ω => by rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs])
  have hsum := isLittleOP_finset_sum (P := fun _ => gaussianField (spectralMeasure volume f)) Finset.univ
    (fun j _ => IsLittleOP.mul_real S.hU (((habs (o5 j)).add (habs (o6 j))).add (habs (o7 j))))
  refine isLittleOP_of_abs_le_on A S.hA ?_ (((habs o1).add (habs o2)).add hsum)
  -- the pointwise bound
  filter_upwards [S.good, hgood] with N hN hN' ω hω
  obtain ⟨hL1, hlR, hlRL, -, -, -, -, -, hCB⟩ := hN
  obtain ⟨-, hT, hTj, hρ, -, -, -, -, hcN, -⟩ := hN'
  have hω' : |βt N ω - β| ≤ S.ε N := hω
  have hlog : |Real.log (D.R N)| ≤ D.LN N := by rw [abs_of_nonneg hlR]; exact hlRL
  have hε0 := S.hε0 N
  set b := βt N ω
  set δ := fun j => D.muAt bF (spectralMeasure volume f) b N ω j - μ j
  set Φ := fun k => D.B0 k / D.Bb bF b 0 k * ∑ j, μ j * D.dBb bF b j k / D.Bb bF b 0 k -
    ∑ j, μ j * D.dBb bF β j k / D.Bb bF β 0 k + 2 * μ 0 * Real.log (D.R N) * (D.B0 k / D.Bb bF b 0 k - 1)
  set H := fun j k => D.B0 k / D.Bb bF b 0 k * (D.dBb bF b j k / D.Bb bF b 0 k) +
    if j = 0 then 2 * Real.log (D.R N) * (D.B0 k / D.Bb bF b 0 k) else 0
  have hjets := fun k hk => M.last_jets (N := N) (hCB b hω' k hk) hlog hL1
  rw [M.fluct_coord N ω, abs_mul, abs_of_pos (inv_pos.2 hT)]
  have hdec : ∑ k ∈ D.K N, (D.B0 k / D.Bb bF b 0 k * D.gcT bF (spectralMeasure volume f) βt N ω k (Fin.last _) -
      D.aE (D.lamC bF β μ) N k (Fin.last _)) * e k ω =
      ∑ k ∈ D.K N, Φ k * e k ω + ∑ j, δ j * ∑ k ∈ D.K N, H j k * e k ω := by
    calc _ = ∑ k ∈ D.K N, (Φ k * e k ω + ∑ j, δ j * (H j k * e k ω)) := by
          refine sum_congr rfl fun k hk => ?_
          rw [M.last_decomp (hCB b hω' k hk).pos, add_mul, sum_mul]
          congr 1
          exact sum_congr rfl fun j _ => by ring
      _ = ∑ k ∈ D.K N, Φ k * e k ω + ∑ k ∈ D.K N, ∑ j, δ j * (H j k * e k ω) := sum_add_distrib
      _ = _ := by
          congr 1
          rw [Finset.sum_comm]
          exact sum_congr rfl fun j _ => (mul_sum _ _ _).symm
  rw [hdec]
  have hp : (D.LN N * |b - β|) ^ 2 ≤ S.ε N ^ 2 * L N ^ 2 := by
    rw [mul_pow, mul_comm]; gcongr
  -- the `μ` part
  have hA1 : (T N)⁻¹ * |∑ k ∈ D.K N, Φ k * e k ω| ≤
      |S.ε N * ∑ k ∈ D.K N, (T N)⁻¹ * Φ1 N k * e k ω| +
      abs (Cμ * (S.ε N ^ 2 * L N ^ 2) * ∑ k ∈ D.K N, (T N)⁻¹ * L N * |e k ω|) := by
    have h := abs_sum_jet_le (D.K N) (e := fun k => e k ω) (inv_nonneg.2 hT.le) (fun k hk => (hjets k hk).1)
    simp only [mul_zero, zero_mul, sum_const_zero, abs_zero, zero_add] at h
    refine h.trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg hε0]; exact mul_le_mul_of_nonneg_right hω' (abs_nonneg _)
    · rw [abs_of_nonneg (mul_nonneg (mul_nonneg hCμ (by positivity))
        (sum_nonneg fun k _ => mul_nonneg (mul_nonneg (inv_nonneg.2 hT.le) (hLnn N)) (abs_nonneg (e k ω))))]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hCμ)
        (sum_nonneg fun k _ => mul_nonneg (mul_nonneg (inv_nonneg.2 hT.le) (hLnn N)) (abs_nonneg _))
  -- the `δμ` part
  have hA2 : ∀ j, |δ j| * ((T N)⁻¹ * |∑ k ∈ D.K N, H j k * e k ω|) ≤
      D.cN N * D.Uδ bF (spectralMeasure volume f) βt μ N ω *
        (|1 * ∑ k ∈ D.K N, α N j * H0 N j k * e k ω| + |S.ε N * ∑ k ∈ D.K N, α N j * H1 N j k * e k ω| +
          abs (CH * (S.ε N ^ 2 * L N ^ 2) * ∑ k ∈ D.K N, |α N j| * (G j k * L N) * |e k ω|)) := by
    intro j
    have hα : 0 < α N j := inv_pos.2 (mul_pos (mul_pos (hTj j) hT) hcN)
    have hTinv : (T N)⁻¹ = D.cN N * Tj N j * α N j := by
      have := (hTj j).ne'; have := hT.ne'; have := hcN.ne'
      simp only [α]; field_simp
    have hδ : D.cN N * (Tj N j * |δ j|) ≤ D.cN N * D.Uδ bF (spectralMeasure volume f) βt μ N ω := by
      refine mul_le_mul_of_nonneg_left ?_ hcN.le
      have := D.sqrt_mul_abs_le_Uδ bF (spectralMeasure volume f) βt μ N ω j
      simpa only [Tj, ContDesign.Td_castSucc] using this
    have h := abs_sum_jet_le (D.K N) (e := fun k => e k ω) hα.le (fun k hk => (hjets k hk).2 j)
    have hB : α N j * |∑ k ∈ D.K N, H j k * e k ω| ≤
        |1 * ∑ k ∈ D.K N, α N j * H0 N j k * e k ω| + |S.ε N * ∑ k ∈ D.K N, α N j * H1 N j k * e k ω| +
          abs (CH * (S.ε N ^ 2 * L N ^ 2) * ∑ k ∈ D.K N, |α N j| * (G j k * L N) * |e k ω|) := by
      refine h.trans (add_le_add_three (by rw [one_mul]) ?_ ?_)
      · rw [abs_mul, abs_of_nonneg hε0]; exact mul_le_mul_of_nonneg_right hω' (abs_nonneg _)
      · rw [abs_of_pos hα, abs_of_nonneg (mul_nonneg (mul_nonneg hCH (by positivity))
          (sum_nonneg fun k _ => mul_nonneg (mul_nonneg hα.le (mul_nonneg (hG0 j k) (hLnn N))) (abs_nonneg (e k ω))))]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hCH)
          (sum_nonneg fun k _ => mul_nonneg (mul_nonneg hα.le (mul_nonneg (hG0 j k) (hLnn N))) (abs_nonneg _))
    calc |δ j| * ((T N)⁻¹ * |∑ k ∈ D.K N, H j k * e k ω|) =
        D.cN N * (Tj N j * |δ j|) * (α N j * |∑ k ∈ D.K N, H j k * e k ω|) := by rw [hTinv]; ring
      _ ≤ D.cN N * D.Uδ bF (spectralMeasure volume f) βt μ N ω * (α N j * |∑ k ∈ D.K N, H j k * e k ω|) :=
          mul_le_mul_of_nonneg_right hδ (mul_nonneg hα.le (abs_nonneg _))
      _ ≤ _ := mul_le_mul_of_nonneg_left hB (mul_nonneg hcN.le (D.Uδ_nonneg _ _ _ _ _ _))
  calc (T N)⁻¹ * |∑ k ∈ D.K N, Φ k * e k ω + ∑ j, δ j * ∑ k ∈ D.K N, H j k * e k ω|
      ≤ (T N)⁻¹ * |∑ k ∈ D.K N, Φ k * e k ω| + ∑ j, |δ j| * ((T N)⁻¹ * |∑ k ∈ D.K N, H j k * e k ω|) := by
        have hS : ∑ j, |δ j| * ((T N)⁻¹ * |∑ k ∈ D.K N, H j k * e k ω|) =
            (T N)⁻¹ * ∑ j, |δ j| * |∑ k ∈ D.K N, H j k * e k ω| := by
          rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
        rw [hS, ← mul_add]
        refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add le_rfl ?_)) (inv_nonneg.2 hT.le)
        refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun j _ => ?_))
        rw [abs_mul]
    _ ≤ _ := add_le_add hA1 (sum_le_sum fun j _ => hA2 j)
/-- **The field `fluct` of `OneStepLinFacts`**. -/
theorem lin_fluct (S : OSSetup D f bF β μ γ βt) :
    IsLittleOP (fun _ => gaussianField (spectralMeasure volume f)) atTop
      (fun N ω => (WithLp.toLp 2 (invSqrtD (D.K N) (D.aE (D.lamC bF β μ) N) *ᵥ
        (∑ k ∈ D.K N, D.resT bF (spectralMeasure volume f) βt β μ N ω k •
            D.gcT bF (spectralMeasure volume f) βt N ω k -
          ∑ k ∈ D.K N, (‖D.X (spectralMeasure volume f) k ω‖ ^ 2 / D.B0 k - D.a k ⬝ᵥ μ) •
            D.aE (D.lamC bF β μ) N k)) : EuclideanSpace ℝ (Fin (J + 2)))) 1 :=
  isLittleOP_toLp_of_coord fun m => Fin.lastCases (M.fluct_last S) (fun i => M.fluct_castSucc S i) m
end ContModelD

end Microergodic
