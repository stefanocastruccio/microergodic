import Mathlib
import Microergodic.Theorem4.BetaDerivatives

/-!
# Step (b) of Proposition `prop:onestep`, deterministic part: `a(k; β')` near `a(k)`, uniformly in `β'`
(paper: proof of Proposition `prop:onestep`, (b): "Here `B_0(k;β)/B_0(k;β̃) = |k|^{2δβ}…{1+…}` with
`β̄` between `β` and `β̃`, by Assumption `ass:D`"; (a): "`|k|^{±2|β'-β̃|} ≤ N^{2|δβ|} → 1` uniformly")

With `x = 1 + |k|`, `L = 1 + log x`, `p = |β' - β|`, in the regime `x^{2p} ≤ 2`, `pL ≤ 1` (which holds uniformly
over `k ∈ 𝒦_N`, `|β' - β| ≤ ε_N`, by the pilot step `Theorem4.PilotStep`):

* `ContModelD.Bb_sub_le`: **mean value theorem in `β`**, `|B_j(k;β') - B_j(k;β)| ≤ C p x^{-2β-γ_j} x^{2p} L`
  (from `abs_iteratedDeriv_Bb_le`, `Theorem4.BetaDerivatives`);
* `abs_div_sub_div_le`: perturbation of a quotient;
* `ContModelD.ab_perturb`: **the uniform bounds**
  - `|a_i(k)| ≤ K x^{-γ_i}`,
  - `|a_i(k;β') - a_i(k)| ≤ K p L x^{-γ_i}`,
  - `|a_i(k;β')B_0(k)/B_0(k;β') - a_i(k)| ≤ K p L x^{-γ_i}` (the coefficient of `Z⁰_k = |X_k|²/B_0(k)` in
    `a_i(k;β')|X_k|²/B_0(k;β')`),
  - `|a_i(k;β')a_j(k;β') - a_i(k)a_j(k)| ≤ K p L x^{-γ_i}x^{-γ_j}`.
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean Finset Metric
open scoped Real Topology

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d J : ℕ}

/-- **Perturbation of a quotient**: `|u| ≤ AU`, `|u' - u| ≤ δU`, `|v' - v| ≤ δV`, `v, v' ≥ cV` give
`|u'/v' - u/v| ≤ δ(U/V)(1/c + A/c²)`. -/
lemma abs_div_sub_div_le {u u' v v' U V A c δ : ℝ} (hV : 0 < V) (hc : 0 < c) (hv : c * V ≤ v)
    (hv' : c * V ≤ v') (hu : |u| ≤ A * U) (hu' : |u' - u| ≤ δ * U) (hvv : |v' - v| ≤ δ * V) :
    |u' / v' - u / v| ≤ δ * (U / V) * (1 / c + A / c ^ 2) := by
  have hcV : 0 < c * V := mul_pos hc hV
  have hv0 : 0 < v := lt_of_lt_of_le hcV hv
  have hv0' : 0 < v' := lt_of_lt_of_le hcV hv'
  have hAU : 0 ≤ A * U := le_trans (abs_nonneg _) hu
  have hδU : 0 ≤ δ * U := le_trans (abs_nonneg _) hu'
  have hδV : 0 ≤ δ * V := le_trans (abs_nonneg _) hvv
  have e : u' / v' - u / v = (u' - u) / v' + u * (v - v') / (v * v') := by field_simp; ring
  rw [e]
  have t1 : |(u' - u) / v'| ≤ δ * U / (c * V) := by
    rw [abs_div, abs_of_pos hv0']; exact div_le_div₀ hδU hu' hcV hv'
  have t2 : |u * (v - v') / (v * v')| ≤ A * U * (δ * V) / ((c * V) * (c * V)) := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos hv0 hv0')]
    refine div_le_div₀ (mul_nonneg hAU hδV) (mul_le_mul hu (by rw [abs_sub_comm]; exact hvv)
      (abs_nonneg _) hAU) (mul_pos hcV hcV) (mul_le_mul hv hv' hcV.le hv0.le)
  calc _ ≤ |(u' - u) / v'| + |u * (v - v') / (v * v')| := abs_add_le _ _
    _ ≤ δ * U / (c * V) + A * U * (δ * V) / ((c * V) * (c * V)) := add_le_add t1 t2
    _ = δ * (U / V) * (1 / c + A / c ^ 2) := by field_simp

namespace ContModelD

variable {D : ContDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ}
  {𝓑 : Set ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : ContModelD D f μ bF eF ℓ 𝓑 β γ γR)
include M

/-- **Mean value theorem in `β`**: `|B_j(k;b) - B_j(k;β)| ≤ C|b-β|(1+|k|)^{-2β-γ_j}(1+|k|)^{2|b-β|}(1+log(1+|k|))`,
`|b - β| < ε`. -/
theorem Bb_sub_le {ε : ℝ} (hεβ : ε ≤ β / 2) (hεB : closedBall β ε ⊆ 𝓑) :
    ∃ C ≥ 0, ∀ b ∈ ball β ε, ∀ j (k : Fin d → ℤ),
      |D.Bb bF b j k - D.Bb bF β j k| ≤ C * |b - β| * (1 + ‖freqPt D.L k‖) ^ (-(2 * β + γ j)) *
        (1 + ‖freqPt D.L k‖) ^ (2 * |b - β|) * (1 + Real.log (1 + ‖freqPt D.L k‖)) := by
  obtain ⟨C, hC0, hC⟩ := M.abs_iteratedDeriv_Bb_le hεβ hεB
  refine ⟨C, hC0, fun b hb j k => ?_⟩
  set x := 1 + ‖freqPt D.L k‖
  have hx1 : 1 ≤ x := by simp only [x]; linarith [norm_nonneg (freqPt D.L k)]
  have hx0 : 0 < x := by linarith
  have hε : 0 < ε := lt_of_le_of_lt dist_nonneg (mem_ball.1 hb)
  have hsub : ∀ t ∈ Set.uIcc β b, t ∈ ball β ε := fun t ht => by
    rw [mem_ball, Real.dist_eq]; exact lt_of_le_of_lt (Set.abs_sub_left_of_mem_uIcc ht) (by
      rw [← Real.dist_eq]; exact hb)
  set Bd := C * x ^ (-(2 * β + γ j)) * x ^ (2 * |b - β|) * (1 + Real.log x)
  have hderiv : ∀ t ∈ Set.uIcc β b, HasDerivWithinAt (fun t => D.Bb bF t j k)
      (iteratedDeriv 1 (fun t => D.Bb bF t j k) t) (Set.uIcc β b) t := fun t ht => by
    have h := M.hasDerivAt_iteratedDeriv_Bb hεB (hsub t ht) (r := 0) (by norm_num) j k
    simp only [iteratedDeriv_zero, zero_add] at h
    exact h.hasDerivWithinAt
  have hbound : ∀ t ∈ Set.uIcc β b, ‖iteratedDeriv 1 (fun t => D.Bb bF t j k) t‖ ≤ Bd := fun t ht => by
    have h := hC 1 (by norm_num) t (hsub t ht) j k
    rw [pow_one] at h
    rw [Real.norm_eq_abs]
    refine h.trans ?_
    have htb := Set.abs_sub_left_of_mem_uIcc ht
    have e : x ^ (-(2 * t + γ j)) = x ^ (-(2 * β + γ j)) * x ^ (2 * (β - t)) := by
      rw [← Real.rpow_add hx0]; ring_nf
    have hp : x ^ (2 * (β - t)) ≤ x ^ (2 * |b - β|) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by
        have := neg_abs_le (t - β); linarith)
    have hL : 0 ≤ 1 + Real.log x := by have := Real.log_nonneg hx1; linarith
    simp only [Bd]
    rw [e]
    have h0 : 0 ≤ x ^ (-(2 * β + γ j)) := Real.rpow_nonneg hx0.le _
    calc C * (x ^ (-(2 * β + γ j)) * x ^ (2 * (β - t))) * (1 + Real.log x)
        ≤ C * (x ^ (-(2 * β + γ j)) * x ^ (2 * |b - β|)) * (1 + Real.log x) := by gcongr
      _ = _ := by ring
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound (convex_uIcc β b)
    Set.left_mem_uIcc Set.right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
  refine h.trans (le_of_eq ?_)
  simp only [Bd, x]; ring
/-- **The uniform bounds of step (b)** (see the module docstring), in the regime `(1+|k|)^{2|b-β|} ≤ 2`,
`|b - β|(1 + log(1+|k|)) ≤ 1`, `|b - β| < ε`. -/
theorem ab_perturb : ∃ ε > 0, ∃ K ≥ 0, ∀ b ∈ ball β ε, ∀ k : Fin d → ℤ,
    (1 + ‖freqPt D.L k‖) ^ (2 * |b - β|) ≤ 2 → |b - β| * (1 + Real.log (1 + ‖freqPt D.L k‖)) ≤ 1 →
    0 < D.Bb bF b 0 k ∧
    (∀ i, |D.a k i| ≤ K * (1 + ‖freqPt D.L k‖) ^ (-γ i)) ∧
    (∀ i, |D.ab bF b k i - D.a k i| ≤
      K * |b - β| * (1 + Real.log (1 + ‖freqPt D.L k‖)) * (1 + ‖freqPt D.L k‖) ^ (-γ i)) ∧
    (∀ i, |D.ab bF b k i * (D.B0 k / D.Bb bF b 0 k) - D.a k i| ≤
      K * |b - β| * (1 + Real.log (1 + ‖freqPt D.L k‖)) * (1 + ‖freqPt D.L k‖) ^ (-γ i)) ∧
    (∀ i j, |D.ab bF b k i * D.ab bF b k j - D.a k i * D.a k j| ≤
      K * |b - β| * (1 + Real.log (1 + ‖freqPt D.L k‖)) *
        ((1 + ‖freqPt D.L k‖) ^ (-γ i) * (1 + ‖freqPt D.L k‖) ^ (-γ j))) := by
  obtain ⟨ε, hε, hεβ, hεB⟩ := M.exists_radius
  obtain ⟨C, hC0, hC⟩ := M.abs_iteratedDeriv_Bb_le hεβ hεB
  obtain ⟨Cl, hCl0, hCl⟩ := M.Bb_sub_le hεβ hεB
  obtain ⟨c, hc, hB0⟩ := M.B0_lower_unif hεβ hεB
  have hβ := M.model.beta_pos
  have hγ0 := M.model.gamma_nonneg
  have hg0 : γ 0 = 0 := M.model.gamma_zero
  set c' := c / 2
  have hc' : 0 < c' := by positivity
  set A := max C Cl
  have hA0 : 0 ≤ A := le_trans hC0 (le_max_left _ _)
  -- constants
  set K1 := 2 * A * (1 / c' + A / c' ^ 2)
  set Ka := A / c'
  set Kr := 2 * A / c'
  set K := Ka + K1 + (K1 * (1 + Kr) + Ka * Kr) + (K1 * (Ka + K1) + Ka * K1)
  have hK1 : 0 ≤ K1 := by positivity
  have hKa : 0 ≤ Ka := by positivity
  have hKr : 0 ≤ Kr := by positivity
  refine ⟨ε, hε, K, by positivity, fun b hb k hx2 hpL => ?_⟩
  set x := 1 + ‖freqPt D.L k‖ with hxdef
  set L := 1 + Real.log (1 + ‖freqPt D.L k‖) with hLdef
  set p := |b - β|
  have hx1 : 1 ≤ x := by simp only [x]; linarith [norm_nonneg (freqPt D.L k)]
  have hx0 : 0 < x := by linarith
  have hL1 : 1 ≤ L := by have := Real.log_nonneg hx1; simp only [L]; linarith
  have hp0 : 0 ≤ p := abs_nonneg _
  have hβB : β ∈ ball β ε := mem_ball_self hε
  set V := x ^ (-(2 * β))
  have hV : 0 < V := Real.rpow_pos_of_pos hx0 _
  have hU : ∀ i, x ^ (-(2 * β + γ i)) = V * x ^ (-γ i) := fun i => by
    rw [← Real.rpow_add hx0]; ring_nf
  have hxγ : ∀ i, 0 ≤ x ^ (-γ i) := fun i => Real.rpow_nonneg hx0.le _
  have hxγ1 : ∀ i, x ^ (-γ i) ≤ 1 := fun i =>
    Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith [hγ0 i])
  -- the basic bounds
  have hBup : ∀ i, |D.Bb bF β i k| ≤ A * (V * x ^ (-γ i)) := fun i => by
    have h := hC 0 (by norm_num) β hβB i k
    simp only [iteratedDeriv_zero, pow_zero, mul_one] at h
    rw [← hU]; exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hx0.le _))
  have hBd : ∀ i, |D.Bb bF b i k - D.Bb bF β i k| ≤ (2 * A * p * L) * (V * x ^ (-γ i)) := fun i => by
    have h := hCl b hb i k
    rw [← hU]
    refine h.trans ?_
    have h1 : 0 ≤ x ^ (-(2 * β + γ i)) := Real.rpow_nonneg hx0.le _
    calc Cl * p * x ^ (-(2 * β + γ i)) * x ^ (2 * p) * L ≤ A * p * x ^ (-(2 * β + γ i)) * 2 * L := by
          gcongr
          exact le_max_right _ _
      _ = _ := by ring
  have hlowβ : c' * V ≤ D.Bb bF β 0 k := by
    have h := hB0 β (mem_closedBall_self hε.le) (freqPt D.L k)
    have : c' * V ≤ c * V := by simp only [c']; nlinarith
    exact this.trans h
  have hlowb : c' * V ≤ D.Bb bF b 0 k := by
    have h := hB0 b (ball_subset_closedBall hb) (freqPt D.L k)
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
  have hB00 : 0 < D.Bb bF b 0 k := lt_of_lt_of_le (mul_pos hc' hV) hlowb
  have haβ : ∀ i, D.a k i = D.Bb bF β i k / D.Bb bF β 0 k := fun i => by
    rw [← M.ab_true]; rfl
  have hB0eq : D.B0 k = D.Bb bF β 0 k := (M.Bb_true 0 k).symm
  have hUV : ∀ i, V * x ^ (-γ i) / V = x ^ (-γ i) := fun i => by field_simp
  have hV0 : V * x ^ (-γ 0) = V := by rw [hg0, neg_zero, Real.rpow_zero, mul_one]
  -- `|a_i| ≤ Ka x^{-γ_i}`
  have ha : ∀ i, |D.a k i| ≤ Ka * x ^ (-γ i) := fun i => by
    rw [haβ, abs_div, abs_of_pos (lt_of_lt_of_le (mul_pos hc' hV) hlowβ)]
    rw [div_le_iff₀ (lt_of_lt_of_le (mul_pos hc' hV) hlowβ)]
    calc |D.Bb bF β i k| ≤ A * (V * x ^ (-γ i)) := hBup i
      _ = Ka * x ^ (-γ i) * (c' * V) := by simp only [Ka]; field_simp
      _ ≤ Ka * x ^ (-γ i) * D.Bb bF β 0 k := by
          gcongr
  -- `|a_i(b) - a_i| ≤ K1 p L x^{-γ_i}`
  have hda : ∀ i, |D.ab bF b k i - D.a k i| ≤ K1 * p * L * x ^ (-γ i) := fun i => by
    have h := abs_div_sub_div_le (u := D.Bb bF β i k) (u' := D.Bb bF b i k) (v := D.Bb bF β 0 k)
      (v' := D.Bb bF b 0 k) (U := V * x ^ (-γ i)) (V := V) (A := A) (c := c') (δ := 2 * A * p * L)
      hV hc' hlowβ hlowb (hBup i) (hBd i) (by have := hBd 0; rwa [hV0] at this)
    rw [hUV] at h
    rw [haβ]
    refine h.trans (le_of_eq ?_)
    simp only [K1]; ring
  have hab : ∀ i, |D.ab bF b k i| ≤ (Ka + K1) * x ^ (-γ i) := fun i => by
    have h1 := hda i
    have h2 := ha i
    have h3 : K1 * p * L * x ^ (-γ i) ≤ K1 * x ^ (-γ i) := by
      have : K1 * p * L * x ^ (-γ i) = K1 * x ^ (-γ i) * (p * L) := by ring
      rw [this]; exact mul_le_of_le_one_right (mul_nonneg hK1 (hxγ i)) hpL
    calc |D.ab bF b k i| = |(D.ab bF b k i - D.a k i) + D.a k i| := by ring_nf
      _ ≤ |D.ab bF b k i - D.a k i| + |D.a k i| := abs_add_le _ _
      _ ≤ _ := by linarith
  -- the ratio `ρ = B_0(k)/B_0(k;b)`
  have hρ1 : |D.B0 k / D.Bb bF b 0 k - 1| ≤ Kr * p * L := by
    rw [hB0eq, div_sub_one hB00.ne', abs_div, abs_of_pos hB00, div_le_iff₀ hB00, abs_sub_comm]
    have h := hBd 0
    rw [hV0] at h
    calc |D.Bb bF b 0 k - D.Bb bF β 0 k| ≤ 2 * A * p * L * V := h
      _ = Kr * p * L * (c' * V) := by simp only [Kr]; field_simp
      _ ≤ Kr * p * L * D.Bb bF b 0 k := by gcongr
  have hρ : |D.B0 k / D.Bb bF b 0 k| ≤ 1 + Kr := by
    have : Kr * p * L ≤ Kr := by
      have : Kr * p * L = Kr * (p * L) := by ring
      rw [this]; exact mul_le_of_le_one_right hKr hpL
    calc |D.B0 k / D.Bb bF b 0 k| = |(D.B0 k / D.Bb bF b 0 k - 1) + 1| := by ring_nf
      _ ≤ |D.B0 k / D.Bb bF b 0 k - 1| + |1| := abs_add_le _ _
      _ ≤ _ := by rw [abs_one]; linarith
  have hKpos : ∀ q, 0 ≤ q → q ≤ K → ∀ y, 0 ≤ y → q * y ≤ K * y := fun q _ hq y hy =>
    mul_le_mul_of_nonneg_right hq hy
  have hpLx : ∀ i, 0 ≤ p * L * x ^ (-γ i) := fun i => mul_nonneg (mul_nonneg hp0 (by linarith)) (hxγ i)
  refine ⟨hB00, fun i => (ha i).trans ?_, fun i => (hda i).trans ?_, fun i => ?_, fun i j => ?_⟩
  · exact mul_le_mul_of_nonneg_right (by simp only [K]; nlinarith) (hxγ i)
  · have : K1 * p * L * x ^ (-γ i) = K1 * (p * L * x ^ (-γ i)) := by ring
    rw [this]
    calc K1 * (p * L * x ^ (-γ i)) ≤ K * (p * L * x ^ (-γ i)) :=
          mul_le_mul_of_nonneg_right (by simp only [K]; nlinarith) (hpLx i)
      _ = _ := by ring
  · -- `g_i - a_i = (a_i(b) - a_i)ρ + a_i(ρ - 1)`
    have e : D.ab bF b k i * (D.B0 k / D.Bb bF b 0 k) - D.a k i =
        (D.ab bF b k i - D.a k i) * (D.B0 k / D.Bb bF b 0 k) + D.a k i * (D.B0 k / D.Bb bF b 0 k - 1) := by
      ring
    rw [e]
    calc _ ≤ |D.ab bF b k i - D.a k i| * |D.B0 k / D.Bb bF b 0 k| +
          |D.a k i| * |D.B0 k / D.Bb bF b 0 k - 1| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ (K1 * p * L * x ^ (-γ i)) * (1 + Kr) + (Ka * x ^ (-γ i)) * (Kr * p * L) := by
          gcongr
          · exact hda i
          · exact ha i
      _ = (K1 * (1 + Kr) + Ka * Kr) * (p * L * x ^ (-γ i)) := by ring
      _ ≤ K * (p * L * x ^ (-γ i)) :=
          mul_le_mul_of_nonneg_right (by simp only [K]; nlinarith) (hpLx i)
      _ = _ := by ring
  · have e : D.ab bF b k i * D.ab bF b k j - D.a k i * D.a k j =
        (D.ab bF b k i - D.a k i) * D.ab bF b k j + D.a k i * (D.ab bF b k j - D.a k j) := by ring
    rw [e]
    have hxx : 0 ≤ p * L * (x ^ (-γ i) * x ^ (-γ j)) := mul_nonneg (mul_nonneg hp0 (by linarith))
      (mul_nonneg (hxγ i) (hxγ j))
    calc _ ≤ |D.ab bF b k i - D.a k i| * |D.ab bF b k j| + |D.a k i| * |D.ab bF b k j - D.a k j| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ (K1 * p * L * x ^ (-γ i)) * ((Ka + K1) * x ^ (-γ j)) +
          (Ka * x ^ (-γ i)) * (K1 * p * L * x ^ (-γ j)) := by
          gcongr
          · exact hda i
          · exact hab j
          · exact ha i
          · exact hda j
      _ = (K1 * (Ka + K1) + Ka * K1) * (p * L * (x ^ (-γ i) * x ^ (-γ j))) := by ring
      _ ≤ K * (p * L * (x ^ (-γ i) * x ^ (-γ j))) :=
          mul_le_mul_of_nonneg_right (by simp only [K]; nlinarith) hxx
      _ = _ := by ring
end ContModelD

end Microergodic
