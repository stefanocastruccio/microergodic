import Mathlib
import Microergodic.Grid.BetaDerivatives
import Microergodic.Theorem4.StepsCD

/-!
# Steps (c)–(d) on the grid: second-order Taylor bounds for the coefficients, uniformly in `β'`
(paper: proof of Proposition `prop:onestep`, (c)–(d), with the gridded bases, Section
`app:gridbeta`: "every factor `1+log|k|` in the bounds on `β`-derivatives becomes `1+log(1/h)` by
Lemma `lem:gridlambda`")

The gridded version of `CoefBounds` (`Theorem4.StepsCDTaylor`), with the logarithmic scale `Λ ≥ ℓ_N = 1 + log(1+R_N)`:

* `GridModelD.jet_iD`: the jets of `∂^r_β B^h_j(k; ·)`, `r ≤ 1` (from `abs_iteratedDeriv_Bb_le`, `Grid.BetaDerivatives`);
* `GridModelD.coef_jets`: **the coefficient bounds** `GCoefBounds` of steps (c)–(d), eventually in `N`, uniformly
  over `|b - β| < ε₀`, `k ∈ 𝒦_N`, `Λ ≥ ℓ_N`, `Λ|b - β| ≤ 1`, `(1+|k|)^{2|b-β|} ≤ 2`.
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean Finset Metric
open scoped Real Topology

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d J : ℕ}

/-- **The bounds on the coefficients** at `β' = b`, stage `N`, frequency `k`, with logarithmic scale `Λ` and
constant `C` (the gridded `CoefBounds`); `x = 1 + |k|`. -/
structure GCoefBounds (D : GridDesign d J) (bF : ℝ → Fin (J + 1) → Freq d → ℝ) (β : ℝ) (μ : Fin (J + 1) → ℝ)
    (γ : Fin (J + 1) → ℝ) (b : ℝ) (N : ℕ) (k : Fin d → ℤ) (Λ C : ℝ)
    (φ1 g1 : Fin (J + 1) → ℕ → (Fin d → ℤ) → ℝ) (lam1 ψ1 : ℕ → (Fin d → ℤ) → ℝ) : Prop where
  pos : 0 < D.Bb bF b N 0 k
  a_le : ∀ i, |D.a N k i| ≤ C * (1 + ‖freqPt D.L k‖) ^ (-γ i)
  ab_le : ∀ i, |D.ab bF b N k i| ≤ C * (1 + ‖freqPt D.L k‖) ^ (-γ i)
  ab_sub : ∀ i, |D.ab bF b N k i - D.a N k i| ≤ C * (1 + ‖freqPt D.L k‖) ^ (-γ i) * (Λ * |b - β|)
  g_le : ∀ j, |D.dBb bF b N j k / D.Bb bF b N 0 k| ≤ C * ((1 + ‖freqPt D.L k‖) ^ (-γ j) * Λ)
  g_sub : ∀ j, |D.dBb bF b N j k / D.Bb bF b N 0 k - D.dBb bF β N j k / D.Bb bF β N 0 k| ≤
    C * ((1 + ‖freqPt D.L k‖) ^ (-γ j) * Λ) * (Λ * |b - β|)
  lam0_le : |∑ j, μ j * D.dBb bF β N j k / D.Bb bF β N 0 k| ≤ C * Λ
  q_le : ∀ j, |(D.Bb bF β N j k - D.Bb bF b N j k + (b - β) * D.dBb bF b N j k) / D.Bb bF b N 0 k| ≤
    C * (1 + ‖freqPt D.L k‖) ^ (-γ j) * (Λ * |b - β|) ^ 2
  jφ : ∀ i, Jet2 (D.B0 N k / D.Bb bF b N 0 k * D.ab bF b N k i - D.a N k i) 0 (φ1 i N k) (b - β)
    ((1 + ‖freqPt D.L k‖) ^ (-γ i)) Λ C
  jlam : Jet2 (D.B0 N k / D.Bb bF b N 0 k * ∑ j, μ j * D.dBb bF b N j k / D.Bb bF b N 0 k -
    ∑ j, μ j * D.dBb bF β N j k / D.Bb bF β N 0 k) 0 (lam1 N k) (b - β) Λ Λ C
  jg : ∀ j, Jet2 (D.B0 N k / D.Bb bF b N 0 k * (D.dBb bF b N j k / D.Bb bF b N 0 k))
    (D.dBb bF β N j k / D.Bb bF β N 0 k) (g1 j N k) (b - β) ((1 + ‖freqPt D.L k‖) ^ (-γ j) * Λ) Λ C
  jψ : Jet2 (D.B0 N k / D.Bb bF b N 0 k - 1) 0 (ψ1 N k) (b - β) 1 Λ C

lemma GridDesign.one_le_LN (D : GridDesign d J) {N : ℕ} (hR : 0 ≤ D.R N) : 1 ≤ D.LN N := by
  have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + D.R N by linarith)
  simp only [GridDesign.LN]; linarith

namespace GridModelD

variable {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ}
  {𝓑 : Set ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : GridModelD D f μ bF eF ℓ 𝓑 β γ γR)
include M

lemma one_le_LN (N : ℕ) : 1 ≤ D.LN N := D.one_le_LN (M.model.toGridModelPaper.R_pos N).le

/-- **The jets of `∂^r_β B^h_j(k; ·)`**, `r ≤ 1`, in the regime `(1+|k|)^{2|b-β|} ≤ 2`, `ℓ_N ≤ Λ`. -/
theorem jet_iD : ∃ ε₀ > 0, ε₀ ≤ β / 2 ∧ (d : ℝ) < 2 * (β - ε₀) ∧ closedBall β ε₀ ⊆ 𝓑 ∧ ∃ C ≥ 0,
    ∀ᶠ N in atTop, ∀ b ∈ ball β ε₀, ∀ k ∈ D.K N, ∀ Λ : ℝ,
    D.LN N ≤ Λ → (1 + ‖freqPt D.L k‖) ^ (2 * |b - β|) ≤ 2 → ∀ r ≤ 1, ∀ j,
    Jet2 (iteratedDeriv r (fun b => D.Bb bF b N j k) b) (iteratedDeriv r (fun b => D.Bb bF b N j k) β)
      (iteratedDeriv (r + 1) (fun b => D.Bb bF b N j k) β) (b - β)
      ((1 + ‖freqPt D.L k‖) ^ (-(2 * β + γ j)) * Λ ^ r) Λ C := by
  obtain ⟨ε, hε, hεβ, hεd, hεB⟩ := M.exists_radius
  obtain ⟨C0, hC0, hC⟩ := M.abs_iteratedDeriv_Bb_le hε.le hεβ hεd hεB
  refine ⟨ε, hε, hεβ, hεd, hεB, 2 * C0, by positivity, ?_⟩
  filter_upwards [hC] with N hN b hb k hk Λ hΛ hx2 r hr j
  set x := 1 + ‖freqPt D.L k‖ with hx
  have hx1 : 1 ≤ x := by simp only [x]; linarith [norm_nonneg (freqPt D.L k)]
  have hx0 : 0 < x := by linarith
  have hL1 := M.one_le_LN N
  have hΛ0 : 0 ≤ Λ := by linarith
  have hsub : ∀ t ∈ Set.uIcc β b, t ∈ ball β ε := fun t ht => by
    rw [mem_ball, Real.dist_eq]
    exact lt_of_le_of_lt (Set.abs_sub_left_of_mem_uIcc ht) (by rw [← Real.dist_eq]; exact hb)
  set Gx := x ^ (-(2 * β + γ j))
  have hGx : 0 ≤ Gx := Real.rpow_nonneg hx0.le _
  have hbd : ∀ r' ≤ 3, ∀ t ∈ Set.uIcc β b,
      |iteratedDeriv r' (fun b => D.Bb bF b N j k) t| ≤ 2 * C0 * Gx * Λ ^ r' := by
    intro r' hr' t ht
    refine (hN r' hr' t (hsub t ht) j k hk).trans ?_
    have e : x ^ (-(2 * t + γ j)) = Gx * x ^ (2 * (β - t)) := by
      simp only [Gx]; rw [← Real.rpow_add hx0]; ring_nf
    have h2 : x ^ (2 * (β - t)) ≤ 2 := by
      refine le_trans (Real.rpow_le_rpow_of_exponent_le hx1 ?_) hx2
      have := Set.abs_sub_left_of_mem_uIcc ht
      have := neg_abs_le (t - β)
      linarith
    have hL : D.LN N ^ r' ≤ Λ ^ r' := pow_le_pow_left₀ (by linarith) hΛ r'
    rw [e]
    calc C0 * (Gx * x ^ (2 * (β - t))) * D.LN N ^ r' ≤ C0 * (Gx * 2) * Λ ^ r' := by gcongr
      _ = 2 * C0 * Gx * Λ ^ r' := by ring
  have hβm : β ∈ Set.uIcc β b := Set.left_mem_uIcc
  refine jet_of_deriv (F2 := iteratedDeriv (r + 1 + 1) (fun b => D.Bb bF b N j k))
    (fun t ht => M.hasDerivAt_iteratedDeriv_Bb hεβ hεd hεB (hsub t ht) (by omega) j N k)
    (fun t ht => M.hasDerivAt_iteratedDeriv_Bb hεβ hεd hεB (hsub t ht) (by omega) j N k) ?_ ?_ ?_
  · exact (hbd r (by omega) β hβm).trans (le_of_eq (by ring))
  · intro t ht; exact (hbd (r + 1) (by omega) t ht).trans (le_of_eq (by ring))
  · intro t ht; exact (hbd (r + 1 + 1) (by omega) t ht).trans (le_of_eq (by ring))

/-- **The coefficient bounds of steps (c)–(d) on the grid** (`GCoefBounds`), eventually in `N`, uniformly over
`|b - β| < ε₀`, `k ∈ 𝒦_N` in the regime `(1+|k|)^{2|b-β|} ≤ 2`, `ℓ_N ≤ Λ`, `Λ|b - β| ≤ 1`. -/
theorem coef_jets : ∃ ε₀ > 0, ∃ C ≥ 0, ∃ (φ1 g1 : Fin (J + 1) → ℕ → (Fin d → ℤ) → ℝ)
    (lam1 ψ1 : ℕ → (Fin d → ℤ) → ℝ), ∀ᶠ N in atTop,
    ∀ b, |b - β| < ε₀ → ∀ k ∈ D.K N, ∀ Λ : ℝ, D.LN N ≤ Λ →
    Λ * |b - β| ≤ 1 → (1 + ‖freqPt D.L k‖) ^ (2 * |b - β|) ≤ 2 →
    GCoefBounds D bF β μ γ b N k Λ C φ1 g1 lam1 ψ1 := by
  obtain ⟨ε, hε, hεβ, hεd, hεB, C, hC0, hjet⟩ := M.jet_iD
  obtain ⟨c, hc, hB0⟩ := M.B0_lower_unif hε.le hεβ hεd hεB
  have hγ0 := M.gamma_nonneg'
  have hg0 : γ 0 = 0 := M.model.gamma_zero
  set c' := c / 2 with hc'def
  have hc' : 0 < c' := by positivity
  set Ci := 1 / c' + C / c' ^ 2 + C ^ 2 / c' ^ 3 with hCi
  have hCi0 : 0 ≤ Ci := by positivity
  set Cab := 4 * (C * Ci)
  set Cψ := C * Ci
  set Cφ := 4 * (Cψ * Cab)
  set Mμ := ∑ j, |μ j|
  have hMμ : 0 ≤ Mμ := sum_nonneg fun j _ => abs_nonneg _
  set Clam := Mμ * Cφ
  set Cq := 2 * C / c'
  set Cf := 2 * Cab + Cψ + Cφ + Clam + Cq
  have hCab : 0 ≤ Cab := by positivity
  have hCψ : 0 ≤ Cψ := by positivity
  have hCφ : 0 ≤ Cφ := by positivity
  have hClam : 0 ≤ Clam := by positivity
  have hCq : 0 ≤ Cq := by positivity
  -- the slopes
  set iD2 : Fin (J + 1) → ℕ → (Fin d → ℤ) → ℝ := fun j N k => iteratedDeriv 2 (fun b => D.Bb bF b N j k) β
  set i0 : ℕ → (Fin d → ℤ) → ℝ := fun N k => 1 / D.Bb bF β N 0 k
  set i1 : ℕ → (Fin d → ℤ) → ℝ := fun N k => -(D.dBb bF β N 0 k / D.Bb bF β N 0 k ^ 2)
  set ψ1 : ℕ → (Fin d → ℤ) → ℝ := fun N k => D.B0 N k * i1 N k
  set ab1 : Fin (J + 1) → ℕ → (Fin d → ℤ) → ℝ := fun i N k =>
    D.dBb bF β N i k * i0 N k + D.Bb bF β N i k * i1 N k
  set φ1 : Fin (J + 1) → ℕ → (Fin d → ℤ) → ℝ := fun i N k =>
    ψ1 N k * (D.Bb bF β N i k * i0 N k) + D.B0 N k * i0 N k * ab1 i N k
  set gb1 : Fin (J + 1) → ℕ → (Fin d → ℤ) → ℝ := fun j N k =>
    iD2 j N k * i0 N k + D.dBb bF β N j k * i1 N k
  set g1 : Fin (J + 1) → ℕ → (Fin d → ℤ) → ℝ := fun j N k =>
    ψ1 N k * (D.dBb bF β N j k * i0 N k) + D.B0 N k * i0 N k * gb1 j N k
  set lam1 : ℕ → (Fin d → ℤ) → ℝ := fun N k => ∑ j, μ j * g1 j N k
  refine ⟨ε, hε, Cf, by positivity, φ1, g1, lam1, ψ1, ?_⟩
  filter_upwards [hjet, hB0] with N hjetN hB0N b hb k hk Λ hΛ hpL hx2
  have hbB : b ∈ ball β ε := by rw [mem_ball, Real.dist_eq]; exact hb
  set x := 1 + ‖freqPt D.L k‖ with hx
  have hx1 : 1 ≤ x := by simp only [x]; linarith [norm_nonneg (freqPt D.L k)]
  have hx0 : 0 < x := by linarith
  have hΛ0 : 0 ≤ Λ := by linarith [M.one_le_LN N]
  set s := b - β
  set p := |b - β|
  have hp0 : 0 ≤ p := abs_nonneg _
  set V := x ^ (-(2 * β))
  have hV : 0 < V := Real.rpow_pos_of_pos hx0 _
  have hxγ : ∀ i, 0 ≤ x ^ (-γ i) := fun i => Real.rpow_nonneg hx0.le _
  have hxγ1 : ∀ i, x ^ (-γ i) ≤ 1 := fun i =>
    Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith [hγ0 i])
  have hU : ∀ i, x ^ (-(2 * β + γ i)) = V * x ^ (-γ i) := fun i => by
    rw [← Real.rpow_add hx0]; ring_nf
  have hU0 : x ^ (-(2 * β + γ 0)) = V := by rw [hg0, add_zero]
  -- the base jets
  have JB : ∀ j, Jet2 (D.Bb bF b N j k) (D.Bb bF β N j k) (D.dBb bF β N j k) s (V * x ^ (-γ j)) Λ C := fun j => by
    have h := hjetN b hbB k hk Λ hΛ hx2 0 (by norm_num) j
    simp only [iteratedDeriv_zero, zero_add, iteratedDeriv_one, pow_zero, mul_one] at h
    rw [hU] at h; exact h
  have JdB : ∀ j, Jet2 (D.dBb bF b N j k) (D.dBb bF β N j k) (iD2 j N k) s (V * x ^ (-γ j) * Λ) Λ C := fun j => by
    have h := hjetN b hbB k hk Λ hΛ hx2 1 le_rfl j
    simp only [iteratedDeriv_one, pow_one] at h
    rw [hU] at h; exact h
  have JB0 : Jet2 (D.Bb bF b N 0 k) (D.Bb bF β N 0 k) (D.dBb bF β N 0 k) s V Λ C := by
    have h := JB 0; rwa [hg0, neg_zero, Real.rpow_zero, mul_one] at h
  -- lower bounds on `B_0`
  have hlowβ : c' * V ≤ D.Bb bF β N 0 k := by
    have h := hB0N β (mem_closedBall_self hε.le) k hk
    have : c' * V ≤ c * V := by simp only [c']; nlinarith
    exact this.trans h
  have hlowb : c' * V ≤ D.Bb bF b N 0 k := by
    have h := hB0N b (ball_subset_closedBall hbB) k hk
    refine le_trans ?_ h
    have e : x ^ (-(2 * b)) = V * x ^ (2 * (β - b)) := by rw [← Real.rpow_add hx0]; ring_nf
    have h1 : x ^ (-(2 * p)) ≤ x ^ (2 * (β - b)) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by have := le_abs_self (b - β); simp only [p]; linarith)
    have h2 : (1 : ℝ) / 2 ≤ x ^ (-(2 * p)) := by
      rw [Real.rpow_neg hx0.le, one_div]
      exact inv_anti₀ (Real.rpow_pos_of_pos hx0 _) hx2
    show c / 2 * V ≤ c * x ^ (-(2 * b))
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left (h2.trans h1) hV.le]
  have hBb0 : 0 < D.Bb bF b N 0 k := lt_of_lt_of_le (mul_pos hc' hV) hlowb
  have hBβ0 : 0 < D.Bb bF β N 0 k := lt_of_lt_of_le (mul_pos hc' hV) hlowβ
  have hB0eq : D.B0 N k = D.Bb bF β N 0 k := by rw [M.Bb0_true]
  have haβ : ∀ i, D.a N k i = D.Bb bF β N i k / D.Bb bF β N 0 k := fun i => by rw [← M.ab_true]; rfl
  -- `1/B_0(k; b)`
  have Jinv : Jet2 (1 / D.Bb bF b N 0 k) (i0 N k) (i1 N k) s (1 / V) Λ Ci :=
    JB0.inv hc' hV (by rw [abs_of_pos hBb0]; exact hlowb) (by rw [abs_of_pos hBβ0]; exact hlowβ) hΛ0
  -- `ψ = B_0(k)/B_0(k; b)`
  have hB0le : |D.B0 N k| ≤ C * V := by rw [hB0eq]; exact JB0.h0
  have Jψ0 : Jet2 (D.B0 N k / D.Bb bF b N 0 k) (D.B0 N k * i0 N k) (ψ1 N k) s 1 Λ Cψ := by
    have h := (Jinv.const_mul (D.B0 N k)).mono (G' := 1) (C' := Cψ) hΛ0 (by
      calc |D.B0 N k| * Ci * (1 / V) = |D.B0 N k| / V * Ci := by ring
        _ ≤ C * Ci := by
          gcongr; rw [div_le_iff₀ hV]; exact hB0le
        _ = Cψ * 1 := by ring)
    exact h.congr (by ring) rfl rfl
  have hψ0 : D.B0 N k * i0 N k = 1 := by simp only [i0]; rw [hB0eq]; field_simp
  -- `a_i(k; b)`
  have Jab : ∀ i, Jet2 (D.ab bF b N k i) (D.a N k i) (ab1 i N k) s (x ^ (-γ i)) Λ Cab := fun i => by
    have h := (JB i).mul Jinv hΛ0 hpL
    refine (h.mono hΛ0 (le_of_eq (by simp only [Cab]; field_simp))).congr ?_ ?_ rfl
    · simp only [GridDesign.ab]; ring
    · rw [haβ]; simp only [i0]; ring
  -- `∂_βB_j(k; b)/B_0(k; b)`
  have Jg : ∀ j, Jet2 (D.dBb bF b N j k / D.Bb bF b N 0 k) (D.dBb bF β N j k * i0 N k) (gb1 j N k) s
      (x ^ (-γ j) * Λ) Λ Cab := fun j => by
    have h := (JdB j).mul Jinv hΛ0 hpL
    refine (h.mono hΛ0 (le_of_eq (by simp only [Cab]; field_simp))).congr (by ring) rfl rfl
  -- `ψ · a_i(k; b)` and `ψ · ∂_βB_j/B_0`
  have Jφ : ∀ i, Jet2 (D.B0 N k / D.Bb bF b N 0 k * D.ab bF b N k i) (D.a N k i) (φ1 i N k) s (x ^ (-γ i)) Λ Cφ :=
    fun i => by
    have h := Jψ0.mul (Jab i) hΛ0 hpL
    refine (h.mono hΛ0 (le_of_eq (by ring))).congr rfl ?_ ?_
    · rw [hψ0, one_mul]
    · simp only [φ1, ab1]; rw [haβ]; simp only [i0]; ring
  have Jψg : ∀ j, Jet2 (D.B0 N k / D.Bb bF b N 0 k * (D.dBb bF b N j k / D.Bb bF b N 0 k))
      (D.dBb bF β N j k / D.Bb bF β N 0 k) (g1 j N k) s (x ^ (-γ j) * Λ) Λ Cφ := fun j => by
    have h := Jψ0.mul (Jg j) hΛ0 hpL
    refine (h.mono hΛ0 (le_of_eq (by ring))).congr rfl ?_ rfl
    rw [hψ0, one_mul]; simp only [i0]; ring
  have Jlam : Jet2 (D.B0 N k / D.Bb bF b N 0 k * ∑ j, μ j * D.dBb bF b N j k / D.Bb bF b N 0 k)
      (∑ j, μ j * D.dBb bF β N j k / D.Bb bF β N 0 k) (lam1 N k) s Λ Λ Clam := by
    have h := Jet2.sum Finset.univ (fun j _ => ((Jψg j).const_mul (μ j)).mono (G' := Λ) (C' := |μ j| * Cφ)
      hΛ0 (by
        have : x ^ (-γ j) * Λ ≤ Λ := mul_le_of_le_one_left hΛ0 (hxγ1 j)
        exact mul_le_mul_of_nonneg_left this (by positivity))) hΛ0
    refine (h.mono_C hΛ0 hΛ0 (le_of_eq (by simp only [Clam, Mμ]; rw [Finset.sum_mul]))).congr ?_ ?_ rfl
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    · exact Finset.sum_congr rfl fun j _ => by ring
  have hle : ∀ {A : ℝ}, 0 ≤ A → ∀ {C1 : ℝ}, C1 ≤ Cf → C1 * A ≤ Cf * A := fun hA _ h =>
    mul_le_mul_of_nonneg_right h hA
  refine ⟨hBb0, fun i => ?_, fun i => ?_, fun i => ?_, fun j => ?_, fun j => ?_, ?_, fun j => ?_, fun i => ?_, ?_,
    fun j => ?_, ?_⟩
  · exact (Jab i).h0.trans (hle (hxγ i) (by simp only [Cf]; linarith))
  · exact ((Jab i).abs_le hpL).trans (by rw [← mul_assoc]; exact hle (hxγ i) (by simp only [Cf]; linarith))
  · refine (Jab i).hd.trans ?_
    have : Cab ≤ Cf := by simp only [Cf]; linarith
    gcongr
  · exact ((Jg j).abs_le hpL).trans (by
      rw [← mul_assoc]; exact hle (mul_nonneg (hxγ j) hΛ0) (by simp only [Cf]; linarith))
  · have h := (Jg j).hd
    have e : D.dBb bF β N j k * i0 N k = D.dBb bF β N j k / D.Bb bF β N 0 k := by simp only [i0]; ring
    rw [e] at h
    refine h.trans ?_
    have : Cab ≤ Cf := by simp only [Cf]; linarith
    gcongr
  · exact Jlam.h0.trans (hle hΛ0 (by simp only [Cf]; linarith))
  · -- the Taylor remainder of `B_j` expanded at `b`
    have e : D.Bb bF β N j k - D.Bb bF b N j k + (b - β) * D.dBb bF b N j k =
        -(D.Bb bF b N j k - D.Bb bF β N j k - s * D.dBb bF β N j k) + s * (D.dBb bF b N j k - D.dBb bF β N j k) := by
      simp only [s]; ring
    have hnum : |D.Bb bF β N j k - D.Bb bF b N j k + (b - β) * D.dBb bF b N j k| ≤
        2 * C * (V * x ^ (-γ j)) * (Λ * p) ^ 2 := by
      rw [e]
      calc _ ≤ |D.Bb bF b N j k - D.Bb bF β N j k - s * D.dBb bF β N j k| +
            |s| * |D.dBb bF b N j k - D.dBb bF β N j k| := by
            rw [← abs_mul, ← abs_neg (D.Bb bF b N j k - _ - _)]; exact abs_add_le _ _
        _ ≤ C * (V * x ^ (-γ j)) * (Λ * p) ^ 2 + p * (C * (V * x ^ (-γ j) * Λ) * (Λ * p)) :=
            add_le_add (JB j).h2 (mul_le_mul_of_nonneg_left (JdB j).hd hp0)
        _ = 2 * C * (V * x ^ (-γ j)) * (Λ * p) ^ 2 := by ring
    rw [abs_div, abs_of_pos hBb0, div_le_iff₀ hBb0]
    refine hnum.trans ?_
    calc 2 * C * (V * x ^ (-γ j)) * (Λ * p) ^ 2 = Cq * x ^ (-γ j) * (Λ * p) ^ 2 * (c' * V) := by
          simp only [Cq]; field_simp
      _ ≤ Cf * x ^ (-γ j) * (Λ * p) ^ 2 * D.Bb bF b N 0 k := by
          gcongr
          simp only [Cf]; linarith
  · exact ((Jφ i).sub_v0).mono_C hΛ0 (hxγ i) (by simp only [Cf]; linarith)
  · exact (Jlam.sub_v0).mono_C hΛ0 hΛ0 (by simp only [Cf]; linarith)
  · exact (Jψg j).mono_C hΛ0 (mul_nonneg (hxγ j) hΛ0) (by simp only [Cf]; linarith)
  · have h := Jψ0.sub_v0
    rw [hψ0] at h
    exact h.mono_C hΛ0 zero_le_one (by simp only [Cf]; linarith)

end GridModelD

end Microergodic
