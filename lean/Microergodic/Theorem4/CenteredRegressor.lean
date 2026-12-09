import Mathlib
import Microergodic.Theorem4.Envelope
import Microergodic.Theorem3.LatticeStep2
import Microergodic.Grid.C1C3

/-!
# The refined expansion of the centered regressor `λ^c_N` (step (e) of Proposition `prop:onestep`)
(paper: Theorem `thm:unknownbeta`: "`λ_N(k) = -μ_0{2log(|k|/N) - ℓ_0(k/|k|)}`";
proof of Proposition `prop:onestep`, step (e): "`λ(k) = -μ_0{2log|k| - ℓ_0(k/|k|)} + o(1)`")

* `locVar_abs_le_two`: Peetre's inequality for a two-term bound `|g(ω)| ≤ ∑ K_i(1+|ω|)^{-s_i}(1+|ω-κ|)^{m_i}`;
* `ContModelD.commutator_c`: for `|κ| ≥ K₀` and any constant `c`,
  `|∂_βb_j(ω) + (2log|κ| - c)b_j(ω)| ≤ K(1+|c|)(1+|ω|)^{-(2β+γ_j+1)}(1+|ω-κ|)² + 1_{|ω|≥1}|b_j(ω)||ℓ_j(ω/|ω|) - c|`;
* `ContModelD.lamRem_tendsto`: **the refined expansion** `λ^c_N(k) = μ_0{2log(R_N/|k|) + ℓ_0(k/|k|)} + r(k)` with
  `r(k) → 0` as `|k| → ∞` (`r` does not depend on `N`): the `j ≥ 1` terms are `O(|k|^{-γ_j}log|k|)`, and the `j = 0`
  term is `o(1)` by the uniform continuity of `ℓ_0` on the sphere.
-/

open MeasureTheory Filter GaussianLean Metric
open scoped Real Topology

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d J : ℕ}

/-! ### Peetre with two terms -/

theorem locVar_abs_le_two {A : Freq d → ℂ} (hA : RapidDecay A) (hAc : Continuous A) {g : Freq d → ℝ}
    {K₁ K₂ s₁ s₂ m₁ m₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (κ : Freq d)
    (hg : ∀ ω, |g ω| ≤ K₁ * (1 + ‖ω‖) ^ (-s₁) * (1 + ‖ω - κ‖) ^ m₁ +
      K₂ * (1 + ‖ω‖) ^ (-s₂) * (1 + ‖ω - κ‖) ^ m₂) :
    |locVar g A κ| ≤ K₁ * (∫ η : Freq d, (1 + ‖η‖) ^ (s₁ + m₁) * ‖A η‖ ^ 2) * (1 + ‖κ‖) ^ (-s₁) +
      K₂ * (∫ η : Freq d, (1 + ‖η‖) ^ (s₂ + m₂) * ‖A η‖ ^ 2) * (1 + ‖κ‖) ^ (-s₂) := by
  set I₁ := ∫ η : Freq d, (1 + ‖η‖) ^ (s₁ + m₁) * ‖A η‖ ^ 2
  set I₂ := ∫ η : Freq d, (1 + ‖η‖) ^ (s₂ + m₂) * ‖A η‖ ^ 2
  have hint : ∀ p : ℝ, Integrable fun ω : Freq d => (1 + ‖ω - κ‖) ^ p * ‖A (ω - κ)‖ ^ 2 :=
    fun p => (integrable_weight_normSq hA hAc p).comp_sub_right κ
  have hterm : ∀ s m : ℝ, 0 ≤ s → ∀ ω, (1 + ‖ω‖) ^ (-s) * (1 + ‖ω - κ‖) ^ m * ‖A (ω - κ)‖ ^ 2 ≤
      (1 + ‖κ‖) ^ (-s) * ((1 + ‖ω - κ‖) ^ (s + m) * ‖A (ω - κ)‖ ^ 2) := by
    intro s m hs ω
    have hp := peetre_rpow ω κ hs
    have h1 : 0 < 1 + ‖ω - κ‖ := by positivity
    rw [Real.rpow_add h1]
    have hW := sq_nonneg ‖A (ω - κ)‖
    have hm : 0 ≤ (1 + ‖ω - κ‖) ^ m := Real.rpow_nonneg h1.le _
    calc (1 + ‖ω‖) ^ (-s) * (1 + ‖ω - κ‖) ^ m * ‖A (ω - κ)‖ ^ 2
        ≤ ((1 + ‖ω - κ‖) ^ s * (1 + ‖κ‖) ^ (-s)) * (1 + ‖ω - κ‖) ^ m * ‖A (ω - κ)‖ ^ 2 := by gcongr
      _ = _ := by ring
  have hpt : ∀ ω, |g ω * ‖A (ω - κ)‖ ^ 2| ≤
      K₁ * (1 + ‖κ‖) ^ (-s₁) * ((1 + ‖ω - κ‖) ^ (s₁ + m₁) * ‖A (ω - κ)‖ ^ 2) +
      K₂ * (1 + ‖κ‖) ^ (-s₂) * ((1 + ‖ω - κ‖) ^ (s₂ + m₂) * ‖A (ω - κ)‖ ^ 2) := by
    intro ω
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖A (ω - κ)‖)]
    have hW := sq_nonneg ‖A (ω - κ)‖
    have t1 := mul_le_mul_of_nonneg_left (hterm s₁ m₁ hs₁ ω) hK₁
    have t2 := mul_le_mul_of_nonneg_left (hterm s₂ m₂ hs₂ ω) hK₂
    calc |g ω| * ‖A (ω - κ)‖ ^ 2 ≤ (K₁ * (1 + ‖ω‖) ^ (-s₁) * (1 + ‖ω - κ‖) ^ m₁ +
          K₂ * (1 + ‖ω‖) ^ (-s₂) * (1 + ‖ω - κ‖) ^ m₂) * ‖A (ω - κ)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hg ω) hW
      _ = K₁ * ((1 + ‖ω‖) ^ (-s₁) * (1 + ‖ω - κ‖) ^ m₁ * ‖A (ω - κ)‖ ^ 2) +
          K₂ * ((1 + ‖ω‖) ^ (-s₂) * (1 + ‖ω - κ‖) ^ m₂ * ‖A (ω - κ)‖ ^ 2) := by ring
      _ ≤ _ := by
          have e1 : K₁ * ((1 + ‖κ‖) ^ (-s₁) * ((1 + ‖ω - κ‖) ^ (s₁ + m₁) * ‖A (ω - κ)‖ ^ 2)) =
            K₁ * (1 + ‖κ‖) ^ (-s₁) * ((1 + ‖ω - κ‖) ^ (s₁ + m₁) * ‖A (ω - κ)‖ ^ 2) := by ring
          have e2 : K₂ * ((1 + ‖κ‖) ^ (-s₂) * ((1 + ‖ω - κ‖) ^ (s₂ + m₂) * ‖A (ω - κ)‖ ^ 2)) =
            K₂ * (1 + ‖κ‖) ^ (-s₂) * ((1 + ‖ω - κ‖) ^ (s₂ + m₂) * ‖A (ω - κ)‖ ^ 2) := by ring
          rw [← e1, ← e2]; exact add_le_add t1 t2
  have i1 : Integrable fun ω : Freq d =>
      K₁ * (1 + ‖κ‖) ^ (-s₁) * ((1 + ‖ω - κ‖) ^ (s₁ + m₁) * ‖A (ω - κ)‖ ^ 2) :=
    (hint (s₁ + m₁)).const_mul (K₁ * (1 + ‖κ‖) ^ (-s₁))
  have i2 : Integrable fun ω : Freq d =>
      K₂ * (1 + ‖κ‖) ^ (-s₂) * ((1 + ‖ω - κ‖) ^ (s₂ + m₂) * ‖A (ω - κ)‖ ^ 2) :=
    (hint (s₂ + m₂)).const_mul (K₂ * (1 + ‖κ‖) ^ (-s₂))
  have hI1 : ∫ ω, (1 + ‖ω - κ‖) ^ (s₁ + m₁) * ‖A (ω - κ)‖ ^ 2 = I₁ :=
    integral_sub_right_eq_self (fun η => (1 + ‖η‖) ^ (s₁ + m₁) * ‖A η‖ ^ 2) κ
  have hI2 : ∫ ω, (1 + ‖ω - κ‖) ^ (s₂ + m₂) * ‖A (ω - κ)‖ ^ 2 = I₂ :=
    integral_sub_right_eq_self (fun η => (1 + ‖η‖) ^ (s₂ + m₂) * ‖A η‖ ^ 2) κ
  have hsum := integral_add i1 i2
  rw [integral_const_mul, integral_const_mul, hI1, hI2] at hsum
  have hmono := integral_mono_of_nonneg (μ := volume) (Eventually.of_forall fun ω => abs_nonneg _)
    (i1.add i2) (Eventually.of_forall hpt)
  have habs : |locVar g A κ| ≤ ∫ ω, |g ω * ‖A (ω - κ)‖ ^ 2| := abs_integral_le_integral_abs
  refine habs.trans (hmono.trans (le_of_eq ?_))
  simp only [Pi.add_apply]; rw [hsum]; ring

/-! ### Elementary bounds -/

/-- `|log y - log x| ≤ (2 + 1/K₀)(1+δ)²/(1+x)` for `x ≥ 1`, `y ≥ K₀ > 0`, `|x - y| ≤ δ`. -/
lemma abs_log_sub_le_bracket {x y δ K₀ : ℝ} (hK : 0 < K₀) (hx : 1 ≤ x) (hy : K₀ ≤ y) (hδ : |x - y| ≤ δ) :
    |Real.log y - Real.log x| ≤ (2 + 1 / K₀) * (1 + δ) ^ 2 / (1 + x) := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := lt_of_lt_of_le hK hy
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hδ
  have h1x : 0 < 1 + x := by linarith
  rw [le_div_iff₀ h1x]
  rcases le_total x y with h | h
  · -- `x ≤ y`: `log y - log x ≤ (y - x)/x`
    have hl : Real.log y - Real.log x ≤ (y - x) / x := by
      rw [← Real.log_div hy0.ne' hx0.ne']
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
      field_simp
    have hnn : 0 ≤ Real.log y - Real.log x := by linarith [Real.log_le_log hx0 h]
    rw [abs_of_nonneg hnn]
    have hyx : y - x ≤ δ := by rw [abs_sub_comm, abs_of_nonneg (by linarith)] at hδ; exact hδ
    have : (y - x) / x * (1 + x) ≤ 2 * δ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hx0]; nlinarith
    have h2 : 2 * δ ≤ (2 + 1 / K₀) * (1 + δ) ^ 2 := by
      have : 0 ≤ 1 / K₀ * (1 + δ) ^ 2 := by positivity
      nlinarith
    calc (Real.log y - Real.log x) * (1 + x) ≤ (y - x) / x * (1 + x) := mul_le_mul_of_nonneg_right hl h1x.le
      _ ≤ _ := this.trans h2
  · -- `y ≤ x`: `log x - log y ≤ (x - y)/y`
    have hl : Real.log x - Real.log y ≤ (x - y) / y := by
      rw [← Real.log_div hx0.ne' hy0.ne']
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
      field_simp
    have hnn : 0 ≤ Real.log x - Real.log y := by linarith [Real.log_le_log hy0 h]
    rw [abs_sub_comm, abs_of_nonneg hnn]
    have hxy : x - y ≤ δ := by rw [abs_of_nonneg (by linarith)] at hδ; exact hδ
    -- `(1 + x) ≤ (1 + y)(1 + δ)` and `(1 + y)/y ≤ 1 + 1/K₀`
    have hb : (1 + x) ≤ (1 + y) * (1 + δ) := by nlinarith
    have hc : (1 + y) / y ≤ 1 + 1 / K₀ := by
      rw [add_div, div_self hy0.ne']
      have : 1 / y ≤ 1 / K₀ := one_div_le_one_div_of_le hK hy
      linarith
    have key : (x - y) / y * (1 + x) ≤ δ * (1 + 1 / K₀) * (1 + δ) := by
      calc (x - y) / y * (1 + x) ≤ δ / y * ((1 + y) * (1 + δ)) := by
            gcongr
        _ = δ * ((1 + y) / y) * (1 + δ) := by ring
        _ ≤ δ * (1 + 1 / K₀) * (1 + δ) := by gcongr
    have h2 : δ * (1 + 1 / K₀) * (1 + δ) ≤ (2 + 1 / K₀) * (1 + δ) ^ 2 := by
      have : 0 ≤ 1 / K₀ := by positivity
      nlinarith
    calc (Real.log x - Real.log y) * (1 + x) ≤ (x - y) / y * (1 + x) := mul_le_mul_of_nonneg_right hl h1x.le
      _ ≤ _ := key.trans h2

/-- `‖ω/|ω| - κ/|κ|‖ ≤ 2‖ω - κ‖/‖κ‖`. -/
lemma norm_normalize_sub_le {ω κ : Freq d} (hω : ω ≠ 0) (hκ : κ ≠ 0) :
    ‖‖ω‖⁻¹ • ω - ‖κ‖⁻¹ • κ‖ ≤ 2 * ‖ω - κ‖ / ‖κ‖ := by
  have hω0 : 0 < ‖ω‖ := norm_pos_iff.2 hω
  have hκ0 : 0 < ‖κ‖ := norm_pos_iff.2 hκ
  have e : ‖ω‖⁻¹ • ω - ‖κ‖⁻¹ • κ = (‖ω‖⁻¹ - ‖κ‖⁻¹) • ω + ‖κ‖⁻¹ • (ω - κ) := by
    rw [sub_smul, smul_sub]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hκ0)]
  have h1 : |‖ω‖⁻¹ - ‖κ‖⁻¹| * ‖ω‖ = |‖κ‖ - ‖ω‖| / ‖κ‖ := by
    rw [inv_sub_inv hω0.ne' hκ0.ne', abs_div, abs_of_pos (mul_pos hω0 hκ0)]
    field_simp
  have h2 : |‖κ‖ - ‖ω‖| ≤ ‖ω - κ‖ := by
    rw [abs_sub_comm]; exact abs_norm_sub_norm_le ω κ
  rw [h1]
  calc |‖κ‖ - ‖ω‖| / ‖κ‖ + ‖κ‖⁻¹ * ‖ω - κ‖ ≤ ‖ω - κ‖ / ‖κ‖ + ‖ω - κ‖ / ‖κ‖ := by
        rw [inv_mul_eq_div]; gcongr
    _ = _ := by ring

namespace ContModelD

variable {D : ContDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ}
  {𝓑 : Set ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : ContModelD D f μ bF eF ℓ 𝓑 β γ γR)
include M

/-- `|b_j(ω; β)| ≤ K(1+|ω|)^{-2β-γ_j}`. -/
lemma abs_bF_le (j : Fin (J + 1)) : ∃ K, ∀ ω, |bF β j ω| ≤ K * (1 + ‖ω‖) ^ (-(2 * β + γ j)) := by
  have M0 := M.model
  obtain ⟨K, hK⟩ := AssC.abs_b_le_gamma M0.basis M0.beta_pos.le M0.gamma_nonneg M0.gamma_mono.monotone
    (fun i => (M0.gamma_le i).trans M0.gammaR.le) j
  exact ⟨K, fun ω => by rw [M.b_true]; exact hK ω⟩
/-- **The pointwise commutator bound with a constant `c`**: for `|κ| ≥ K₀`,
`|∂_βb_j(ω) + (2log|κ| - c)b_j(ω)| ≤ K(1+|c|)(1+|ω|)^{-(2β+γ_j+1)}(1+|ω-κ|)² + 1_{|ω|≥1}|b_j(ω)||ℓ_j(ω/|ω|) - c|`. -/
theorem commutator_c (j : Fin (J + 1)) : ∃ K ≥ 0, ∀ κ : Freq d, D.K₀ ≤ ‖κ‖ → ∀ (c : ℝ) (ω : Freq d),
    |deriv (fun b => bF b j ω) β + (2 * Real.log ‖κ‖ - c) * bF β j ω| ≤
      K * (1 + |c|) * (1 + ‖ω‖) ^ (-(2 * β + γ j + 1)) * (1 + ‖ω - κ‖) ^ 2 +
      (if 1 ≤ ‖ω‖ then |bF β j ω| * |ℓ β j (‖ω‖⁻¹ • ω) - c| else 0) := by
  have M0 := M.model
  have hβ0 : 0 ≤ β := M0.beta_pos.le
  have hK0 := M0.K0_pos
  set s := 2 * β + γ j
  have hs : 0 ≤ s := by have := M0.gamma_nonneg j; positivity
  obtain ⟨Kb, hKb⟩ := M.abs_bF_le j
  obtain ⟨Mb, hMb⟩ := M0.basis.bdd
  have hsing : ({β} : Set ℝ) ⊆ 𝓑 := Set.singleton_subset_iff.2 M.assD.mem
  obtain ⟨Cd, hCd⟩ := M.assD.deriv_bdd {β} hsing isCompact_singleton
  obtain ⟨Ce, hCe⟩ := M.assD.log_deriv {β} hsing isCompact_singleton
  set t : ℝ := (s + 1) / 2
  have ht : 0 ≤ t := by positivity
  have ht2 : 2 * t = s + 1 := by simp only [t]; ring
  set c2 : ℝ := 2 ^ (s + 1)
  have hc2 : 0 < c2 := by positivity
  set C0 : ℝ := 2 + 1 / D.K₀
  have hC0 : 0 < C0 := by positivity
  set K := |Ce| * c2 + 2 * C0 * |Kb| + (|Cd| + (2 * |Real.log D.K₀| + 5) * |Mb|) * c2
  refine ⟨K, by positivity, fun κ hκ c ω => ?_⟩
  set x := ‖ω‖
  set δ := ‖ω - κ‖
  have hδ : 0 ≤ δ := norm_nonneg _
  set P := (1 + x) ^ (-(s + 1))
  have hP : 0 < P := Real.rpow_pos_of_pos (by positivity) _
  set Q := (1 + δ) ^ 2
  have hQ : 1 ≤ Q := one_le_pow₀ (by linarith)
  have hC : 1 ≤ 1 + |c| := by linarith [abs_nonneg c]
  have hb : |bF β j ω| ≤ Kb * (1 + x) ^ (-s) := hKb ω
  have hbM : |bF β j ω| ≤ |Mb| := by rw [M.b_true]; exact (hMb j ω).trans (le_abs_self _)
  have hd : |deriv (fun b => bF b j ω) β| ≤ |Cd| := by
    have := hCd 1 (by norm_num) β rfl j ω
    rw [iteratedDeriv_one] at this; exact this.trans (le_abs_self _)
  have hKbn : 0 ≤ Kb := by
    have := (abs_nonneg _).trans hb
    exact nonneg_of_mul_nonneg_left this (Real.rpow_pos_of_pos (by positivity) _)
  rcases le_or_gt 1 x with hx | hx
  · rw [if_pos hx]
    have hx0 : 0 < x := by linarith
    -- the remainder `e_{j,1}`
    have he : |ejOne bF ℓ β j ω| ≤ |Ce| * c2 * P := by
      have h1 := hCe β rfl j 0 (by norm_num) ω hx
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
      have e1 : x ^ (-(2 * β + γ j) - 2 - ((0 : ℕ) : ℝ)) = x ^ (-(s + 1)) * x ^ (-(1 : ℝ)) := by
        rw [← Real.rpow_add hx0]; congr 1; push_cast; ring
      have hl : (1 + Real.log x) * x ^ (-(1 : ℝ)) ≤ 1 := by
        rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_one hx0]
        linarith [Real.log_le_sub_one_of_pos hx0]
      have hl0 : 0 ≤ 1 + Real.log x := by linarith [Real.log_nonneg hx]
      have hbr := rpow_norm_le_bracket (ω := ω) ht hx
      rw [ht2] at hbr
      have hxs : 0 ≤ x ^ (-(s + 1)) := Real.rpow_nonneg hx0.le _
      calc |ejOne bF ℓ β j ω| ≤ Ce * x ^ (-(2 * β + γ j) - 2 - ((0 : ℕ) : ℝ)) * (1 + Real.log x) := h1
        _ = Ce * (x ^ (-(s + 1)) * ((1 + Real.log x) * x ^ (-(1 : ℝ)))) := by rw [e1]; ring
        _ ≤ |Ce| * (x ^ (-(s + 1)) * ((1 + Real.log x) * x ^ (-(1 : ℝ)))) :=
            mul_le_mul_of_nonneg_right (le_abs_self _)
              (mul_nonneg hxs (mul_nonneg hl0 (Real.rpow_nonneg hx0.le _)))
        _ ≤ |Ce| * (x ^ (-(s + 1)) * 1) := by gcongr
        _ ≤ |Ce| * (c2 * P) := by rw [mul_one]; gcongr
        _ = _ := by ring
    -- the logarithm
    have hlog : |Real.log ‖κ‖ - Real.log x| ≤ C0 * Q / (1 + x) :=
      abs_log_sub_le_bracket hK0 hx hκ (by simpa [x, δ] using abs_norm_sub_norm_le ω κ)
    have hPx : (1 + x) ^ (-s) / (1 + x) = P := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add (by positivity)]; congr 1; ring
    have hlb : |Real.log ‖κ‖ - Real.log x| * |bF β j ω| ≤ C0 * |Kb| * Q * P := by
      calc |Real.log ‖κ‖ - Real.log x| * |bF β j ω| ≤ C0 * Q / (1 + x) * (Kb * (1 + x) ^ (-s)) :=
            mul_le_mul hlog hb (abs_nonneg _) (by positivity)
        _ = C0 * Kb * Q * ((1 + x) ^ (-s) / (1 + x)) := by ring
        _ = C0 * |Kb| * Q * P := by rw [hPx, abs_of_nonneg hKbn]
    have edec : deriv (fun b => bF b j ω) β + (2 * Real.log ‖κ‖ - c) * bF β j ω =
        ejOne bF ℓ β j ω + 2 * (Real.log ‖κ‖ - Real.log x) * bF β j ω +
          (ℓ β j (x⁻¹ • ω) - c) * bF β j ω := by
      simp only [ejOne, x]; ring
    rw [edec]
    have hsplit : |ejOne bF ℓ β j ω + 2 * (Real.log ‖κ‖ - Real.log x) * bF β j ω +
        (ℓ β j (x⁻¹ • ω) - c) * bF β j ω| ≤ |ejOne bF ℓ β j ω| +
        2 * (|Real.log ‖κ‖ - Real.log x| * |bF β j ω|) + |bF β j ω| * |ℓ β j (x⁻¹ • ω) - c| := by
      refine (abs_add_le _ _).trans ?_
      refine add_le_add ((abs_add_le _ _).trans (le_of_eq ?_)) (le_of_eq ?_)
      · rw [abs_mul, abs_mul, abs_two]; ring
      · rw [abs_mul, mul_comm]
    refine hsplit.trans ?_
    have hQP : 0 ≤ Q * P := by positivity
    have h3 : |Ce| * c2 * P + 2 * (C0 * |Kb| * Q * P) ≤ (|Ce| * c2 + 2 * C0 * |Kb|) * (Q * P) := by
      have : |Ce| * c2 * P ≤ |Ce| * c2 * (Q * P) := by
        have := mul_le_mul_of_nonneg_right hQ hP.le
        rw [one_mul] at this
        exact mul_le_mul_of_nonneg_left this (by positivity)
      nlinarith
    have h4 : (|Ce| * c2 + 2 * C0 * |Kb|) * (Q * P) ≤ K * (1 + |c|) * P * Q := by
      have hK1 : |Ce| * c2 + 2 * C0 * |Kb| ≤ K := by
        simp only [K]; have : 0 ≤ (|Cd| + (2 * |Real.log D.K₀| + 5) * |Mb|) * c2 := by positivity
        linarith
      have hK2 : K ≤ K * (1 + |c|) := le_mul_of_one_le_right (by positivity) hC
      calc (|Ce| * c2 + 2 * C0 * |Kb|) * (Q * P) ≤ K * (1 + |c|) * (Q * P) :=
            mul_le_mul_of_nonneg_right (hK1.trans hK2) hQP
        _ = _ := by ring
    linarith
  · rw [if_neg (not_le.2 hx), add_zero]
    have hlk : |Real.log ‖κ‖| ≤ |Real.log D.K₀| + 1 + δ := by
      have hκ0 : 0 < ‖κ‖ := lt_of_lt_of_le hK0 hκ
      rcases le_or_gt 1 ‖κ‖ with h1 | h1
      · rw [abs_of_nonneg (Real.log_nonneg h1)]
        have : ‖κ‖ ≤ x + δ := by
          have := norm_sub_le ω (ω - κ); simp at this; simpa [x, δ] using this
        linarith [Real.log_le_sub_one_of_pos hκ0, abs_nonneg (Real.log D.K₀)]
      · rw [abs_of_neg (Real.log_neg hκ0 h1)]
        linarith [Real.log_le_log hK0 hκ, neg_abs_le (Real.log D.K₀)]
    have h1 := one_le_bracket (ω := ω) ht hx.le
    rw [ht2] at h1
    have hcP : 1 ≤ c2 * P := h1
    set Z := |Cd| + (2 * |Real.log D.K₀| + 5) * |Mb|
    have hZ : 0 ≤ Z := by positivity
    have hstep : |deriv (fun b => bF b j ω) β + (2 * Real.log ‖κ‖ - c) * bF β j ω| ≤
        |Cd| + (2 * (|Real.log D.K₀| + 1 + δ) + |c|) * |Mb| := by
      refine (abs_add_le _ _).trans (add_le_add hd ?_)
      rw [abs_mul]
      refine mul_le_mul ?_ hbM (abs_nonneg _) (by positivity)
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_two]; linarith
    have hZQ : |Cd| + (2 * (|Real.log D.K₀| + 1 + δ) + |c|) * |Mb| ≤ Z * (1 + |c|) * Q := by
      have hMb0 := abs_nonneg Mb
      have hCd0 := abs_nonneg Cd
      have hL0 := abs_nonneg (Real.log D.K₀)
      have hc0 := abs_nonneg c
      have hQ' : 1 + δ ≤ Q := by simp only [Q]; nlinarith
      have e : Z * (1 + |c|) * Q = Z * Q + Z * |c| * Q := by ring
      have hZQ1 : Z ≤ Z * Q := le_mul_of_one_le_right hZ hQ
      have hcQ : |c| * |Mb| ≤ Z * |c| * Q := by
        have : |Mb| ≤ Z := by simp only [Z]; nlinarith
        have : |c| * |Mb| ≤ |c| * Z := mul_le_mul_of_nonneg_left this hc0
        nlinarith [mul_le_mul_of_nonneg_left hQ (mul_nonneg hZ hc0)]
      have hrest : |Cd| + (2 * (|Real.log D.K₀| + 1 + δ)) * |Mb| ≤ Z * Q := by
        simp only [Z]
        nlinarith [mul_le_mul_of_nonneg_left hQ hCd0, mul_le_mul_of_nonneg_left hQ' hMb0,
          mul_le_mul_of_nonneg_left hQ (mul_nonneg hL0 hMb0), mul_le_mul_of_nonneg_left hQ hMb0]
      nlinarith
    have hK3 : Z * c2 ≤ K := by
      simp only [K, Z]; have : 0 ≤ |Ce| * c2 + 2 * C0 * |Kb| := by positivity
      linarith
    calc _ ≤ Z * (1 + |c|) * Q := hstep.trans hZQ
      _ ≤ Z * (1 + |c|) * Q * (c2 * P) := le_mul_of_one_le_right (by positivity) hcP
      _ = (Z * c2) * (1 + |c|) * P * Q := by ring
      _ ≤ K * (1 + |c|) * P * Q := by gcongr
/-- `v_{∂_βb_j + t b_j}(k) = ∂_βB_j(k) + t B_j(k)`. -/
lemma locVar_g_eq' (j : Fin (J + 1)) (k : Fin d → ℤ) (t : ℝ) :
    locVar (fun ω => deriv (fun b => bF b j ω) β + t * bF β j ω) D.A (freqPt D.L k) =
      D.dBb bF β j k + t * D.Bb bF β j k := by
  have hW := M.integrable_W (freqPt D.L k)
  obtain ⟨Mb, hMb⟩ := (M.assD.basis β M.assD.mem).bdd
  have hsing : ({β} : Set ℝ) ⊆ 𝓑 := Set.singleton_subset_iff.2 M.assD.mem
  obtain ⟨Cd, hCd⟩ := M.assD.deriv_bdd {β} hsing isCompact_singleton
  have i1 : Integrable fun ω => deriv (fun b => bF b j ω) β * ‖D.A (ω - freqPt D.L k)‖ ^ 2 :=
    hW.bdd_mul (c := Cd) (M.measurable_deriv_b j).aestronglyMeasurable (Eventually.of_forall fun ω => by
      have := hCd 1 (by norm_num) β rfl j ω
      rw [iteratedDeriv_one] at this; rwa [Real.norm_eq_abs])
  have i2 : Integrable fun ω => bF β j ω * ‖D.A (ω - freqPt D.L k)‖ ^ 2 :=
    hW.bdd_mul (c := Mb) ((M.assD.basis β M.assD.mem).meas j).aestronglyMeasurable
      (Eventually.of_forall fun ω => (by rw [Real.norm_eq_abs]; exact hMb j ω : ‖bF β j ω‖ ≤ Mb))
  rw [M.dBb_eq j k, ContDesign.Bb]
  unfold locVar
  have e : (fun ω => (deriv (fun b => bF b j ω) β + t * bF β j ω) *
      ‖D.A (ω - freqPt D.L k)‖ ^ 2) = fun ω => deriv (fun b => bF b j ω) β * ‖D.A (ω - freqPt D.L k)‖ ^ 2 +
      t * (bF β j ω * ‖D.A (ω - freqPt D.L k)‖ ^ 2) := by
    funext ω; ring
  rw [e, integral_add i1 (i2.const_mul _), integral_const_mul]
/-- `B_0(k) = v_{b_0}(k) ≥ c(1+|k|)^{-2β}`. -/
lemma Bb0_lower : ∃ c > 0, ∀ k : Fin d → ℤ,
    c * (1 + ‖freqPt D.L k‖) ^ (-(2 * β)) ≤ D.Bb bF β 0 k := by
  obtain ⟨c, hc, h⟩ := M.model.B0_lower
  exact ⟨c, hc, fun k => by rw [M.Bb_true]; exact h _⟩
omit M in
/-- `(1+x)^{-(2β+γ)} = (1+x)^{-γ}(1+x)^{-2β}`. -/
lemma rpow_split {x : ℝ} (hx : 0 ≤ x) (γ' : ℝ) :
    (1 + x) ^ (-(2 * β + γ')) = (1 + x) ^ (-γ') * (1 + x) ^ (-(2 * β)) := by
  rw [← Real.rpow_add (by linarith)]; congr 1; ring
/-- **The `j`-th regressor term with `c = 0`**: `|(∂_βB_j + 2log|k| B_j)/B_0| ≤ C(1+|k|)^{-γ_j}`. -/
theorem wj_bound (j : Fin (J + 1)) : ∃ C, ∀ k : Fin d → ℤ, D.K₀ ≤ ‖freqPt D.L k‖ →
    |(D.dBb bF β j k + 2 * Real.log ‖freqPt D.L k‖ * D.Bb bF β j k) / D.Bb bF β 0 k| ≤
      C * (1 + ‖freqPt D.L k‖) ^ (-γ j) := by
  have M0 := M.model
  obtain ⟨K, hK0, hK⟩ := M.commutator_c j
  obtain ⟨Kb, hKb⟩ := M.abs_bF_le j
  have hsing : ({β} : Set ℝ) ⊆ 𝓑 := Set.singleton_subset_iff.2 M.assD.mem
  obtain ⟨Cl, hCl⟩ := M.assD.ell_unif {β} hsing isCompact_singleton
  obtain ⟨cB, hcB, hB0⟩ := M.Bb0_lower
  set s := 2 * β + γ j
  have hs : 0 ≤ s := by have := M0.gamma_nonneg j; have := M0.beta_pos; positivity
  set I₁ := ∫ η : Freq d, (1 + ‖η‖) ^ (s + 1 + (2 : ℝ)) * ‖D.A η‖ ^ 2
  set I₂ := ∫ η : Freq d, (1 + ‖η‖) ^ (s + (0 : ℝ)) * ‖D.A η‖ ^ 2
  have hI₁ : 0 ≤ I₁ := integral_nonneg fun η => by positivity
  have hI₂ : 0 ≤ I₂ := integral_nonneg fun η => by positivity
  set K₂ := |Kb| * |Cl|
  refine ⟨(K * I₁ + K₂ * I₂) / cB, fun k hk => ?_⟩
  set κ := freqPt D.L k
  have hbr : 0 < (1 + ‖κ‖) ^ (-(2 * β)) := Real.rpow_pos_of_pos (by positivity) _
  have hB0pos : 0 < D.Bb bF β 0 k := lt_of_lt_of_le (mul_pos hcB hbr) (hB0 k)
  have hpt : ∀ ω, |deriv (fun b => bF b j ω) β + 2 * Real.log ‖κ‖ * bF β j ω| ≤
      K * (1 + ‖ω‖) ^ (-(s + 1)) * (1 + ‖ω - κ‖) ^ (2 : ℝ) + K₂ * (1 + ‖ω‖) ^ (-s) * (1 + ‖ω - κ‖) ^ (0 : ℝ) := by
    intro ω
    have h := hK κ hk 0 ω
    simp only [sub_zero, abs_zero, add_zero, mul_one] at h
    rw [Real.rpow_two, Real.rpow_zero, mul_one]
    refine h.trans (add_le_add le_rfl ?_)
    split_ifs with hx
    · have hω0 : ω ≠ 0 := fun h0 => by simp [h0] at hx; linarith
      have hy := normalize_mem_sphere hω0
      have hl : |ℓ β j (‖ω‖⁻¹ • ω)| ≤ |Cl| := by
        have := hCl β rfl j 0 (by norm_num) _ hy
        rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
        have hy1 : ‖‖ω‖⁻¹ • ω‖ = 1 := by simpa using hy
        rw [hy1, inv_one, one_smul] at this
        exact this.trans (le_abs_self _)
      calc |bF β j ω| * |ℓ β j (‖ω‖⁻¹ • ω)| ≤ (|Kb| * (1 + ‖ω‖) ^ (-s)) * |Cl| :=
            mul_le_mul ((hKb ω).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))) hl
              (abs_nonneg _) (by positivity)
        _ = _ := by simp only [K₂]; ring
    · positivity
  have hw := locVar_abs_le_two M0.A_rapid M0.A_cont (by positivity) hs hK0 (by positivity) κ hpt
  rw [M.locVar_g_eq' j k] at hw
  change _ ≤ K * I₁ * (1 + ‖κ‖) ^ (-(s + 1)) + K₂ * I₂ * (1 + ‖κ‖) ^ (-s) at hw
  have hmono : (1 + ‖κ‖) ^ (-(s + 1)) ≤ (1 + ‖κ‖) ^ (-s) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg κ]) (by linarith)
  have hw2 : |D.dBb bF β j k + 2 * Real.log ‖κ‖ * D.Bb bF β j k| ≤ (K * I₁ + K₂ * I₂) * (1 + ‖κ‖) ^ (-s) := by
    refine hw.trans ?_
    have : K * I₁ * (1 + ‖κ‖) ^ (-(s + 1)) ≤ K * I₁ * (1 + ‖κ‖) ^ (-s) :=
      mul_le_mul_of_nonneg_left hmono (by positivity)
    linarith
  rw [abs_div, abs_of_pos hB0pos, div_le_iff₀ hB0pos]
  refine hw2.trans ?_
  rw [rpow_split (β := β) (norm_nonneg κ) (γ j)]
  calc (K * I₁ + K₂ * I₂) * ((1 + ‖κ‖) ^ (-γ j) * (1 + ‖κ‖) ^ (-(2 * β)))
      = (K * I₁ + K₂ * I₂) / cB * (1 + ‖κ‖) ^ (-γ j) * (cB * (1 + ‖κ‖) ^ (-(2 * β))) := by
        field_simp
    _ ≤ (K * I₁ + K₂ * I₂) / cB * (1 + ‖κ‖) ^ (-γ j) * D.Bb bF β 0 k := by
        gcongr
        exact hB0 k
omit M in
lemma rpow_succ_eq {x : ℝ} (hx : 0 ≤ x) (a : ℝ) : (1 + x) ^ (-(a + 1)) = (1 + x) ^ (-a) / (1 + x) := by
  rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add (by linarith)]; congr 1; ring
/-- **The `j = 0` term is `o(1)`**: `(∂_βB_0 + (2log|k| - ℓ_0(k/|k|))B_0)/B_0 → 0` as `|k| → ∞` (uniform continuity
of `ℓ_0` on the sphere and the commutator estimate). -/
theorem w0_small : ∀ ε > 0, ∃ X, ∀ k : Fin d → ℤ, X ≤ ‖freqPt D.L k‖ → D.K₀ ≤ ‖freqPt D.L k‖ →
    |(D.dBb bF β 0 k + (2 * Real.log ‖freqPt D.L k‖ - ℓ β 0 (‖freqPt D.L k‖⁻¹ • freqPt D.L k)) *
      D.Bb bF β 0 k) / D.Bb bF β 0 k| ≤ ε := by
  intro ε hε
  have M0 := M.model
  have hK0 := M0.K0_pos
  have hβ := M0.beta_pos
  obtain ⟨K, hK0', hK⟩ := M.commutator_c 0
  obtain ⟨Kb, hKb⟩ := M.abs_bF_le 0
  simp only [M0.gamma_zero, add_zero] at hK hKb
  have hsing : ({β} : Set ℝ) ⊆ 𝓑 := Set.singleton_subset_iff.2 M.assD.mem
  obtain ⟨Cl, hCl⟩ := M.assD.ell_unif {β} hsing isCompact_singleton
  obtain ⟨cB, hcB, hB0⟩ := M.Bb0_lower
  set h : Freq d → ℝ := fun u => ℓ β 0 (‖u‖⁻¹ • u)
  have hsph : ∀ y ∈ sphere (0 : Freq d) 1, |h y| ≤ |Cl| := by
    intro y hy
    have := hCl β rfl 0 0 (by norm_num) y hy
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    exact this.trans (le_abs_self _)
  have hidem : ∀ u : Freq d, u ≠ 0 → h (‖u‖⁻¹ • u) = h u := by
    intro u hu
    have h1 : ‖‖u‖⁻¹ • u‖ = 1 := by simpa using normalize_mem_sphere hu
    simp only [h, h1, inv_one, one_smul]
  have hbd : ∀ u : Freq d, u ≠ 0 → |h u| ≤ |Cl| := fun u hu => by
    rw [← hidem u hu]; exact hsph _ (normalize_mem_sphere hu)
  have hcont : ContinuousOn h (puncture (Freq d)) := (M.assD.ell_C2 β M.assD.mem 0).continuousOn
  have hsub : sphere (0 : Freq d) 1 ⊆ puncture (Freq d) := fun y hy => by
    have : ‖y‖ = 1 := by simpa using hy
    show y ≠ 0
    exact norm_ne_zero_iff.1 (by rw [this]; norm_num)
  have huc := (isCompact_sphere (0 : Freq d) 1).uniformContinuousOn_of_continuous (hcont.mono hsub)
  set I₀ := ∫ η : Freq d, (1 + ‖η‖) ^ (2 * β + (0 : ℝ)) * ‖D.A η‖ ^ 2
  set I₃ := ∫ η : Freq d, (1 + ‖η‖) ^ (2 * β + 1 + (2 : ℝ)) * ‖D.A η‖ ^ 2
  have hI₀ : 0 ≤ I₀ := integral_nonneg fun η => by positivity
  have hI₃ : 0 ≤ I₃ := integral_nonneg fun η => by positivity
  set ε' := ε * cB / (4 * (|Kb| * I₀ + 1))
  have hε' : 0 < ε' := by positivity
  obtain ⟨ρ, hρ, hρu⟩ := Metric.uniformContinuousOn_iff.1 huc ε' hε'
  set E := 4 * |Cl| * (1 + 1 / D.K₀) / ρ
  have hE : 0 ≤ E := by positivity
  set K' := K * (1 + |Cl|) + |Kb| * E
  have hK'0 : 0 ≤ K' := by positivity
  refine ⟨4 * K' * I₃ / (cB * ε), fun k hX hk => ?_⟩
  set κ := freqPt D.L k
  have hκ0 : 0 < ‖κ‖ := lt_of_lt_of_le hK0 hk
  have hκne : κ ≠ 0 := norm_pos_iff.1 hκ0
  set c := h κ
  have hc : |c| ≤ |Cl| := hbd κ hκne
  -- the oscillation of `ℓ_0`
  have hosc : ∀ ω : Freq d, 1 ≤ ‖ω‖ → |h ω - c| ≤ ε' + E * (1 + ‖ω - κ‖) ^ 2 / (1 + ‖ω‖) := by
    intro ω hx
    have hω0 : ω ≠ 0 := fun h0 => by simp [h0] at hx; linarith
    have hω1 := normalize_mem_sphere hω0
    have hκ1 := normalize_mem_sphere hκne
    rw [← hidem ω hω0, show c = h (‖κ‖⁻¹ • κ) from (hidem κ hκne).symm]
    set δ := ‖ω - κ‖
    have hδ : 0 ≤ δ := norm_nonneg _
    have hQ : 0 ≤ E * (1 + δ) ^ 2 / (1 + ‖ω‖) := by positivity
    by_cases hd : dist (‖ω‖⁻¹ • ω) (‖κ‖⁻¹ • κ) < ρ
    · have := hρu _ hω1 _ hκ1 hd
      rw [Real.dist_eq] at this
      linarith
    · push Not at hd
      rw [dist_eq_norm] at hd
      have h2 := norm_normalize_sub_le hω0 hκne
      have h3 : |h (‖ω‖⁻¹ • ω) - h (‖κ‖⁻¹ • κ)| ≤ 2 * |Cl| :=
        (abs_sub _ _).trans (by linarith [hsph _ hω1, hsph _ hκ1])
      -- `1 ≤ 2δ/(ρ|κ|)`
      have h4 : 1 ≤ 2 * δ / ‖κ‖ / ρ := by rw [le_div_iff₀ hρ, one_mul]; linarith
      have h5 : δ / ‖κ‖ ≤ (1 + 1 / D.K₀) * (1 + δ) ^ 2 / (1 + ‖ω‖) := by
        have hb : 1 + ‖ω‖ ≤ (1 + ‖κ‖) * (1 + δ) := by
          have : ‖ω‖ ≤ ‖κ‖ + δ := by
            have := norm_sub_le (ω - κ) (-κ); simp at this; linarith [norm_sub_rev ω κ]
          nlinarith
        have hc' : (1 + ‖κ‖) / ‖κ‖ ≤ 1 + 1 / D.K₀ := by
          rw [add_div, div_self hκ0.ne']
          have : 1 / ‖κ‖ ≤ 1 / D.K₀ := one_div_le_one_div_of_le hK0 hk
          linarith
        rw [div_le_div_iff₀ hκ0 (by positivity)]
        have hc'' : 1 + ‖κ‖ ≤ (1 + 1 / D.K₀) * ‖κ‖ := by rwa [div_le_iff₀ hκ0] at hc'
        calc δ * (1 + ‖ω‖) ≤ δ * ((1 + ‖κ‖) * (1 + δ)) := by gcongr
          _ ≤ δ * (((1 + 1 / D.K₀) * ‖κ‖) * (1 + δ)) := by gcongr
          _ = (1 + 1 / D.K₀) * (δ * (1 + δ)) * ‖κ‖ := by ring
          _ ≤ (1 + 1 / D.K₀) * (1 + δ) ^ 2 * ‖κ‖ := by gcongr; nlinarith
      calc |h (‖ω‖⁻¹ • ω) - h (‖κ‖⁻¹ • κ)| ≤ 2 * |Cl| * 1 := by rw [mul_one]; exact h3
        _ ≤ 2 * |Cl| * (2 * δ / ‖κ‖ / ρ) := by gcongr
        _ = 4 * |Cl| / ρ * (δ / ‖κ‖) := by ring
        _ ≤ 4 * |Cl| / ρ * ((1 + 1 / D.K₀) * (1 + δ) ^ 2 / (1 + ‖ω‖)) := by gcongr
        _ = E * (1 + δ) ^ 2 / (1 + ‖ω‖) := by simp only [E]; ring
        _ ≤ ε' + E * (1 + δ) ^ 2 / (1 + ‖ω‖) := by linarith
  -- the pointwise bound
  have hpt : ∀ ω, |deriv (fun b => bF b 0 ω) β + (2 * Real.log ‖κ‖ - c) * bF β 0 ω| ≤
      ε' * |Kb| * (1 + ‖ω‖) ^ (-(2 * β)) * (1 + ‖ω - κ‖) ^ (0 : ℝ) +
      K' * (1 + ‖ω‖) ^ (-(2 * β + 1)) * (1 + ‖ω - κ‖) ^ (2 : ℝ) := by
    intro ω
    have h1 := hK κ hk c ω
    rw [Real.rpow_two, Real.rpow_zero, mul_one]
    set P := (1 + ‖ω‖) ^ (-(2 * β + 1))
    set P0 := (1 + ‖ω‖) ^ (-(2 * β))
    set Q := (1 + ‖ω - κ‖) ^ 2
    have hP : 0 ≤ P := by positivity
    have hP0 : 0 ≤ P0 := by positivity
    have hQ : 0 ≤ Q := by positivity
    have hPP : P = P0 / (1 + ‖ω‖) := rpow_succ_eq (norm_nonneg ω) (2 * β)
    have hite : (if 1 ≤ ‖ω‖ then |bF β 0 ω| * |ℓ β 0 (‖ω‖⁻¹ • ω) - c| else 0) ≤
        ε' * |Kb| * P0 + |Kb| * E * P * Q := by
      split_ifs with hx
      · have hb : |bF β 0 ω| ≤ |Kb| * P0 := (hKb ω).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hP0)
        have ho := hosc ω hx
        calc |bF β 0 ω| * |ℓ β 0 (‖ω‖⁻¹ • ω) - c| ≤ (|Kb| * P0) * (ε' + E * Q / (1 + ‖ω‖)) :=
              mul_le_mul hb ho (abs_nonneg _) (by positivity)
          _ = ε' * |Kb| * P0 + |Kb| * E * (P0 / (1 + ‖ω‖)) * Q := by ring
          _ = _ := by rw [hPP]
      · positivity
    have hKc : K * (1 + |c|) * P * Q ≤ K * (1 + |Cl|) * P * Q := by gcongr
    calc _ ≤ K * (1 + |c|) * P * Q + (if 1 ≤ ‖ω‖ then |bF β 0 ω| * |ℓ β 0 (‖ω‖⁻¹ • ω) - c| else 0) := h1
      _ ≤ K * (1 + |Cl|) * P * Q + (ε' * |Kb| * P0 + |Kb| * E * P * Q) := add_le_add hKc hite
      _ = _ := by simp only [K']; ring
  have hw := locVar_abs_le_two M0.A_rapid M0.A_cont (by positivity) (by positivity) (by positivity) hK'0 κ hpt
  rw [M.locVar_g_eq' 0 k] at hw
  change _ ≤ ε' * |Kb| * I₀ * (1 + ‖κ‖) ^ (-(2 * β)) + K' * I₃ * (1 + ‖κ‖) ^ (-(2 * β + 1)) at hw
  set Pκ := (1 + ‖κ‖) ^ (-(2 * β))
  have hPκ : 0 < Pκ := Real.rpow_pos_of_pos (by positivity) _
  have hB0pos : 0 < D.Bb bF β 0 k := lt_of_lt_of_le (mul_pos hcB hPκ) (hB0 k)
  rw [rpow_succ_eq (norm_nonneg κ) (2 * β)] at hw
  rw [abs_div, abs_of_pos hB0pos, div_le_iff₀ hB0pos]
  refine hw.trans ?_
  have hκ1 : 0 < 1 + ‖κ‖ := by positivity
  -- the two pieces
  have t1 : ε' * |Kb| * I₀ ≤ ε / 4 * cB := by
    simp only [ε']
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (abs_nonneg Kb) hI₀, hε.le, hcB.le, mul_pos hε hcB]
  have t2 : K' * I₃ / (1 + ‖κ‖) ≤ ε / 4 * cB := by
    rw [div_le_iff₀ hκ1]
    have hX' : 4 * K' * I₃ / (cB * ε) ≤ 1 + ‖κ‖ := by linarith
    rw [div_le_iff₀ (by positivity)] at hX'
    nlinarith
  calc ε' * |Kb| * I₀ * Pκ + K' * I₃ * (Pκ / (1 + ‖κ‖))
      = ε' * |Kb| * I₀ * Pκ + K' * I₃ / (1 + ‖κ‖) * Pκ := by ring
    _ ≤ ε / 4 * cB * Pκ + ε / 4 * cB * Pκ := by gcongr
    _ ≤ ε * (cB * Pκ) := by nlinarith [mul_pos hcB hPκ]
    _ ≤ ε * D.Bb bF β 0 k := by gcongr; exact hB0 k
end ContModelD

/-- The remainder `r(k) = λ^c_N(k) - μ_0{2log(R_N/|k|) + ℓ_0(k/|k|)}` (independent of `N`). -/
noncomputable def lamRem (D : ContDesign d J) (bF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ) (β : ℝ) (μ : Fin (J + 1) → ℝ)
    (k : Fin d → ℤ) : ℝ :=
  ∑ j, μ j * D.dBb bF β j k / D.Bb bF β 0 k + 2 * μ 0 * Real.log ‖freqPt D.L k‖ -
    μ 0 * ℓ β 0 (‖freqPt D.L k‖⁻¹ • freqPt D.L k)

/-- `λ^c_N(k) = μ_0{2(log R_N - log|k|) + ℓ_0(k/|k|)} + r(k)`. -/
theorem lamC_eq_main_add_rem (D : ContDesign d J) (bF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ) (β : ℝ)
    (μ : Fin (J + 1) → ℝ) (N : ℕ) (k : Fin d → ℤ) :
    D.lamC bF β μ N k = μ 0 * (2 * (Real.log (D.R N) - Real.log ‖freqPt D.L k‖) +
      ℓ β 0 (‖freqPt D.L k‖⁻¹ • freqPt D.L k)) + lamRem D bF ℓ β μ k := by
  unfold ContDesign.lamC lamRem; ring

namespace ContModelD

variable {D : ContDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ}
  {𝓑 : Set ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : ContModelD D f μ bF eF ℓ 𝓑 β γ γR)
include M

lemma tendsto_norm_freqPt : Tendsto (fun k : Fin d → ℤ => ‖freqPt D.L k‖) cofinite atTop :=
  tendsto_norm_latticePt_cofinite (by have := M.model.L_pos; positivity)
/-- **The refined expansion of `λ^c_N`**: `r(k) → 0` as `|k| → ∞`. -/
theorem lamRem_tendsto : Tendsto (lamRem D bF ℓ β μ) cofinite (𝓝 0) := by
  have M0 := M.model
  have hK0 := M0.K0_pos
  have hn := M.tendsto_norm_freqPt
  set n : (Fin d → ℤ) → ℝ := fun k => ‖freqPt D.L k‖
  set T0 : (Fin d → ℤ) → ℝ := fun k => (D.dBb bF β 0 k + (2 * Real.log (n k) -
    ℓ β 0 ((n k)⁻¹ • freqPt D.L k)) * D.Bb bF β 0 k) / D.Bb bF β 0 k
  set W : Fin (J + 1) → (Fin d → ℤ) → ℝ := fun j k =>
    (D.dBb bF β j k + 2 * Real.log (n k) * D.Bb bF β j k) / D.Bb bF β 0 k
  set V : Fin (J + 1) → (Fin d → ℤ) → ℝ := fun j k => Real.log (n k) * D.a k j
  have hγpos : ∀ i : Fin J, 0 < γ i.succ := fun i => by
    rw [← M0.gamma_zero]; exact M0.gamma_mono (Fin.succ_pos i)
  -- `T0 → 0`
  have hT0 : Tendsto T0 cofinite (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨X, hX⟩ := M.w0_small (ε / 2) (by positivity)
    filter_upwards [hn.eventually_ge_atTop X, hn.eventually_ge_atTop D.K₀] with k h1 h2
    rw [Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt (hX k h1 h2) (by linarith)
  -- `W_j → 0`
  have hW : ∀ i : Fin J, Tendsto (W i.succ) cofinite (𝓝 0) := by
    intro i
    obtain ⟨C, hC⟩ := M.wj_bound i.succ
    have hlim : Tendsto (fun k => C * (1 + n k) ^ (-γ i.succ)) cofinite (𝓝 0) := by
      have := ((tendsto_rpow_neg_atTop (hγpos i)).comp (tendsto_atTop_add_const_left _ 1 hn)).const_mul C
      simpa using this
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [hn.eventually_ge_atTop D.K₀] with k hk
    exact hC k hk
  -- `log|k| a_j → 0`
  have hV : ∀ i : Fin J, Tendsto (V i.succ) cofinite (𝓝 0) := by
    intro i
    obtain ⟨C1, hC10, hC1⟩ := (M0.gramSetup (M0.smoothingFacts (M0.gradFact (M0.basisRegular M.assC2)))).C1
    have hg2 : 0 < γ i.succ / 2 := by linarith [hγpos i]
    set B := C1 * (|Real.log D.K₀| * D.K₀ ^ (-(γ i.succ / 2)) + 1 / (γ i.succ / 2))
    have hlim : Tendsto (fun k => B * n k ^ (-(γ i.succ / 2))) cofinite (𝓝 0) := by
      have := ((tendsto_rpow_neg_atTop hg2).comp hn).const_mul B
      simpa using this
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [hn.eventually_ge_atTop D.K₀] with k hk
    have hk0 : 0 < n k := lt_of_lt_of_le hK0 hk
    have ha := hC1 k hk i.succ
    have hl := abs_log_mul_rpow_le hK0 hk hg2
    have hsplit : n k ^ (-γ i.succ) = n k ^ (-(γ i.succ / 2)) * n k ^ (-(γ i.succ / 2)) := by
      rw [← Real.rpow_add hk0]; congr 1; ring
    rw [Real.norm_eq_abs, abs_mul]
    have hp : 0 ≤ n k ^ (-(γ i.succ / 2)) := Real.rpow_nonneg hk0.le _
    calc |Real.log (n k)| * |D.a k i.succ| ≤ |Real.log (n k)| * (C1 * n k ^ (-γ i.succ)) :=
          mul_le_mul_of_nonneg_left ha (abs_nonneg _)
      _ = C1 * (|Real.log (n k)| * n k ^ (-(γ i.succ / 2))) * n k ^ (-(γ i.succ / 2)) := by
          rw [hsplit]; ring
      _ ≤ C1 * (|Real.log D.K₀| * D.K₀ ^ (-(γ i.succ / 2)) + 1 / (γ i.succ / 2)) * n k ^ (-(γ i.succ / 2)) := by
          gcongr
  -- assemble
  have hsum : Tendsto (fun k => μ 0 * T0 k + ∑ i : Fin J, μ i.succ * (W i.succ k - 2 * V i.succ k))
      cofinite (𝓝 0) := by
    have h1 := hT0.const_mul (μ 0)
    have h2 := tendsto_finsetSum (Finset.univ : Finset (Fin J))
      (fun i _ => ((hW i).sub ((hV i).const_mul 2)).const_mul (μ i.succ))
    simpa using h1.add h2
  refine hsum.congr' ?_
  filter_upwards [hn.eventually_ge_atTop D.K₀] with k hk
  have hk0 : 0 < n k := lt_of_lt_of_le hK0 hk
  obtain ⟨cB, hcB, hB0⟩ := M.Bb0_lower
  have hB0pos : 0 < D.Bb bF β 0 k :=
    lt_of_lt_of_le (mul_pos hcB (Real.rpow_pos_of_pos (by positivity) _)) (hB0 k)
  have ha : ∀ j, D.a k j = D.Bb bF β j k / D.Bb bF β 0 k := fun j => by
    simp only [ContDesign.a, M.Bb_true]
  have hs : ∑ i : Fin J, μ i.succ * (W i.succ k - 2 * V i.succ k) =
      ∑ i : Fin J, μ i.succ * D.dBb bF β i.succ k / D.Bb bF β 0 k :=
    Finset.sum_congr rfl fun i _ => by simp only [W, V, ha]; field_simp; ring
  have h0 : μ 0 * T0 k = μ 0 * D.dBb bF β 0 k / D.Bb bF β 0 k + 2 * μ 0 * Real.log (n k) -
      μ 0 * ℓ β 0 ((n k)⁻¹ • freqPt D.L k) := by
    simp only [T0]; field_simp; ring
  rw [hs, h0]
  simp only [lamRem, n]
  rw [Fin.sum_univ_succ (f := fun j => μ j * D.dBb bF β j k / D.Bb bF β 0 k)]
  ring
end ContModelD

end Microergodic
