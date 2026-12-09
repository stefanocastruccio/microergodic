import Mathlib
import Microergodic.Theorem4.Envelope

/-!
# Uniform-in-`β'` bounds on `∂^r_β B_j(k; β')`, `r ≤ 3`
(paper: proof of Proposition `prop:onestep`, step (c): "By Assumption `ass:D` and Lemma `lem:smooth`,
`|∂_{β'}M_j(k;β')| ≤ C|k|^{-γ_j}(1+log|k|)` and `|∂²_{β'}M_j(k;β')| ≤ C|k|^{-γ_j}(1+log|k|)²` uniformly for `β'`
near `β`"; step (d): "`Φ''_k` involves `∂³_βB_j`; this is why Assumption `ass:D` asks for three `β`-derivatives")

With `∂^r b_j(ω; b) = iteratedDeriv r (b ↦ b_j(ω; b)) b` (`dbF`) and a radius `ε` with `[β-ε, β+ε] ⊆ 𝓑`,
`ε ≤ β/2` (`ContModelD.exists_radius`):

* `ContModelD.hasDerivAt_dbF`, `ContModelD.measurable_dbF`: `b ↦ ∂^r b_j(ω; b)` is differentiable for `r < 3` with
  derivative `∂^{r+1}b_j`, and `ω ↦ ∂^r b_j(ω; b)` is measurable, `r ≤ 3`, `b ∈ 𝓑`;
* `ContModelD.abs_dbF_le`: `|∂^r b_j(ω; b)| ≤ C(1+|ω|)^{-2b-γ_j}(1+log(1+|ω|))^r`, uniformly in `b ∈ [β-ε, β+ε]`;
* `locVar_abs_le_log`: Peetre with a logarithmic factor, `|v_g(κ)| ≤ K I (1+|κ|)^{-s}(1+log(1+|κ|))^r`;
* `ContModelD.iteratedDeriv_Bb`, `ContModelD.hasDerivAt_iteratedDeriv_Bb`: **differentiation under the integral**,
  `∂^r_β B_j(κ; b) = v_{∂^r b_j(·; b)}(κ)` for `r ≤ 3`, `|b - β| < ε`;
* `ContModelD.abs_iteratedDeriv_Bb_le`: **the uniform bound**
  `|∂^r_β B_j(κ; b)| ≤ C(1+|κ|)^{-2b-γ_j}(1+log(1+|κ|))^r`, `r ≤ 3`, `|b - β| < ε`;
* `ContModelD.B0_lower_unif`: `B_0(κ; b) ≥ c(1+|κ|)^{-2b}`, uniformly in `b ∈ [β-ε, β+ε]`;
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean Finset Metric
open scoped Real Topology

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d J : ℕ}

/-- `∂^r_β b_j(ω; b)`. -/
noncomputable def dbF (bF : ℝ → Fin (J + 1) → Freq d → ℝ) (r : ℕ) (b : ℝ) (j : Fin (J + 1)) (ω : Freq d) : ℝ :=
  iteratedDeriv r (fun b => bF b j ω) b

/-! ### Peetre with a logarithmic factor -/

/-- `1 + log(1+|ω|) ≤ (1 + log(1+|κ|))(1+|ω-κ|)`. -/
lemma one_add_log_le_mul (ω κ : Freq d) :
    1 + Real.log (1 + ‖ω‖) ≤ (1 + Real.log (1 + ‖κ‖)) * (1 + ‖ω - κ‖) := by
  have h1 : 1 + ‖ω‖ ≤ (1 + ‖κ‖) * (1 + ‖ω - κ‖) := by
    have := norm_le_norm_add_norm_sub' ω κ
    nlinarith [norm_nonneg κ, norm_nonneg (ω - κ)]
  have hl : Real.log (1 + ‖ω‖) ≤ Real.log (1 + ‖κ‖) + ‖ω - κ‖ := by
    calc Real.log (1 + ‖ω‖) ≤ Real.log ((1 + ‖κ‖) * (1 + ‖ω - κ‖)) :=
          Real.log_le_log (by positivity) h1
      _ = Real.log (1 + ‖κ‖) + Real.log (1 + ‖ω - κ‖) := Real.log_mul (by positivity) (by positivity)
      _ ≤ _ := by
          have := Real.log_le_sub_one_of_pos (show 0 < 1 + ‖ω - κ‖ by positivity)
          linarith
  have hL : 0 ≤ Real.log (1 + ‖κ‖) := Real.log_nonneg (by linarith [norm_nonneg κ])
  nlinarith [norm_nonneg (ω - κ)]

lemma one_le_one_add_log (ω : Freq d) : 1 ≤ 1 + Real.log (1 + ‖ω‖) := by
  have : 0 ≤ Real.log (1 + ‖ω‖) := Real.log_nonneg (by linarith [norm_nonneg ω])
  linarith

/-- **Peetre with a logarithmic factor**: `|g(ω)| ≤ K(1+|ω|)^{-s}(1+log(1+|ω|))^r` gives
`|v_g(κ)| ≤ K I_{s+r} (1+|κ|)^{-s}(1+log(1+|κ|))^r`. -/
theorem locVar_abs_le_log {A : Freq d → ℂ} (hA : RapidDecay A) (hAc : Continuous A)
    {g : Freq d → ℝ} {K s : ℝ} (hs : 0 ≤ s) (hK : 0 ≤ K) (r : ℕ) (κ : Freq d)
    (hg : ∀ ω, |g ω| ≤ K * (1 + ‖ω‖) ^ (-s) * (1 + Real.log (1 + ‖ω‖)) ^ r) :
    |locVar g A κ| ≤ K * (∫ η : Freq d, (1 + ‖η‖) ^ (s + r) * ‖A η‖ ^ 2) * (1 + ‖κ‖) ^ (-s) *
      (1 + Real.log (1 + ‖κ‖)) ^ r := by
  set I := ∫ η : Freq d, (1 + ‖η‖) ^ (s + r) * ‖A η‖ ^ 2
  set Lκ := 1 + Real.log (1 + ‖κ‖)
  have hLκ : 0 ≤ Lκ := le_trans zero_le_one (one_le_one_add_log κ)
  have hint : Integrable fun ω : Freq d => (1 + ‖ω - κ‖) ^ (s + r) * ‖A (ω - κ)‖ ^ 2 :=
    (integrable_weight_normSq hA hAc (s + r)).comp_sub_right κ
  have hpt : ∀ ω, |g ω * ‖A (ω - κ)‖ ^ 2| ≤
      K * (1 + ‖κ‖) ^ (-s) * Lκ ^ r * ((1 + ‖ω - κ‖) ^ (s + r) * ‖A (ω - κ)‖ ^ 2) := by
    intro ω
    have hp := GaussianLean.peetre_rpow ω κ hs
    have h1 : 0 < 1 + ‖ω - κ‖ := by positivity
    have e : (1 + ‖ω - κ‖) ^ (s + r) = (1 + ‖ω - κ‖) ^ s * (1 + ‖ω - κ‖) ^ r := by
      rw [Real.rpow_add h1, Real.rpow_natCast]
    have hlog : (1 + Real.log (1 + ‖ω‖)) ^ r ≤ Lκ ^ r * (1 + ‖ω - κ‖) ^ r := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (le_trans zero_le_one (one_le_one_add_log ω)) (one_add_log_le_mul ω κ) r
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖A (ω - κ)‖), e]
    have hW := sq_nonneg ‖A (ω - κ)‖
    have hl0 : 0 ≤ (1 + Real.log (1 + ‖ω‖)) ^ r := pow_nonneg (le_trans zero_le_one (one_le_one_add_log ω)) r
    have hq0 : 0 ≤ (1 + ‖ω‖) ^ (-s) := Real.rpow_nonneg (by positivity) _
    calc |g ω| * ‖A (ω - κ)‖ ^ 2 ≤ K * (1 + ‖ω‖) ^ (-s) * (1 + Real.log (1 + ‖ω‖)) ^ r * ‖A (ω - κ)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hg ω) hW
      _ ≤ K * ((1 + ‖ω - κ‖) ^ s * (1 + ‖κ‖) ^ (-s)) * (Lκ ^ r * (1 + ‖ω - κ‖) ^ r) * ‖A (ω - κ)‖ ^ 2 := by
          gcongr
      _ = _ := by ring
  unfold locVar
  calc |∫ ω, g ω * ‖A (ω - κ)‖ ^ 2| ≤ ∫ ω, |g ω * ‖A (ω - κ)‖ ^ 2| := abs_integral_le_integral_abs
    _ ≤ ∫ ω, K * (1 + ‖κ‖) ^ (-s) * Lκ ^ r * ((1 + ‖ω - κ‖) ^ (s + r) * ‖A (ω - κ)‖ ^ 2) :=
        integral_mono_of_nonneg (Eventually.of_forall fun ω => abs_nonneg _) (hint.const_mul _)
          (Eventually.of_forall hpt)
    _ = K * (1 + ‖κ‖) ^ (-s) * Lκ ^ r * I := by
        rw [integral_const_mul]
        congr 1
        exact integral_sub_right_eq_self (fun η => (1 + ‖η‖) ^ (s + r) * ‖A η‖ ^ 2) κ
    _ = _ := by ring

/-- The weighted window mass is monotone in the exponent. -/
lemma integral_weight_normSq_mono {A : Freq d → ℂ} (hA : RapidDecay A) (hAc : Continuous A) {p q : ℝ}
    (hpq : p ≤ q) :
    ∫ η : Freq d, (1 + ‖η‖) ^ p * ‖A η‖ ^ 2 ≤ ∫ η : Freq d, (1 + ‖η‖) ^ q * ‖A η‖ ^ 2 :=
  integral_mono (integrable_weight_normSq hA hAc p) (integrable_weight_normSq hA hAc q) fun η =>
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg η]) hpq)
      (sq_nonneg _)

/-- **Lower bound with an explicit constant**: `g(ω) ≥ c(1+|ω|)^{-s}` gives `v_g(κ) ≥ c I_{-s}(1+|κ|)^{-s}`. -/
theorem le_locVar_of_lower {A : Freq d → ℂ} {g : Freq d → ℝ} {c s : ℝ} (hs : 0 ≤ s) (hc : 0 ≤ c)
    (κ : Freq d) (hgi : Integrable fun ω => g ω * ‖A (ω - κ)‖ ^ 2)
    (hAi : Integrable fun η : Freq d => (1 + ‖η‖) ^ (-s) * ‖A η‖ ^ 2)
    (hg : ∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ g ω) :
    c * (∫ η : Freq d, (1 + ‖η‖) ^ (-s) * ‖A η‖ ^ 2) * (1 + ‖κ‖) ^ (-s) ≤ locVar g A κ := by
  have hpt : ∀ ω, c * (1 + ‖κ‖) ^ (-s) * ((1 + ‖ω - κ‖) ^ (-s) * ‖A (ω - κ)‖ ^ 2) ≤
      g ω * ‖A (ω - κ)‖ ^ 2 := by
    intro ω
    have hp := GaussianLean.peetre_rpow κ ω hs
    have h1 : 0 < 1 + ‖ω - κ‖ := by positivity
    have hκω : ‖κ - ω‖ = ‖ω - κ‖ := norm_sub_rev _ _
    rw [hκω] at hp
    have hm : (1 + ‖κ‖) ^ (-s) * (1 + ‖ω - κ‖) ^ (-s) ≤ (1 + ‖ω‖) ^ (-s) := by
      have e : (1 + ‖ω - κ‖) ^ s * (1 + ‖ω - κ‖) ^ (-s) = 1 := by
        rw [← Real.rpow_add h1]; simp
      have h0 : 0 ≤ (1 + ‖ω - κ‖) ^ (-s) := Real.rpow_nonneg h1.le _
      calc (1 + ‖κ‖) ^ (-s) * (1 + ‖ω - κ‖) ^ (-s)
          ≤ (1 + ‖ω - κ‖) ^ s * (1 + ‖ω‖) ^ (-s) * (1 + ‖ω - κ‖) ^ (-s) :=
            mul_le_mul_of_nonneg_right hp h0
        _ = _ := by rw [mul_comm ((1 + ‖ω - κ‖) ^ s), mul_assoc, e, mul_one]
    have hW := sq_nonneg ‖A (ω - κ)‖
    calc c * (1 + ‖κ‖) ^ (-s) * ((1 + ‖ω - κ‖) ^ (-s) * ‖A (ω - κ)‖ ^ 2)
        = c * ((1 + ‖κ‖) ^ (-s) * (1 + ‖ω - κ‖) ^ (-s)) * ‖A (ω - κ)‖ ^ 2 := by ring
      _ ≤ c * (1 + ‖ω‖) ^ (-s) * ‖A (ω - κ)‖ ^ 2 := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right (hg ω) hW
  unfold locVar
  calc c * (∫ η : Freq d, (1 + ‖η‖) ^ (-s) * ‖A η‖ ^ 2) * (1 + ‖κ‖) ^ (-s)
      = ∫ ω, c * (1 + ‖κ‖) ^ (-s) * ((1 + ‖ω - κ‖) ^ (-s) * ‖A (ω - κ)‖ ^ 2) := by
        rw [integral_const_mul, integral_sub_right_eq_self (fun η => (1 + ‖η‖) ^ (-s) * ‖A η‖ ^ 2) κ]
        ring
    _ ≤ _ := integral_mono ((hAi.comp_sub_right κ).const_mul _) hgi hpt

/-! ### The derivatives `∂^r_β b_j` under Assumption `ass:D` -/

namespace ContModelD

variable {D : ContDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ}
  {𝓑 : Set ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : ContModelD D f μ bF eF ℓ 𝓑 β γ γR)
include M

/-- A radius `ε ≤ β/2` with `[β-ε, β+ε] ⊆ 𝓑`. -/
lemma exists_radius : ∃ ε > 0, ε ≤ β / 2 ∧ closedBall β ε ⊆ 𝓑 := by
  obtain ⟨ε, hε, h⟩ := M.exists_closedBall
  have hβ := M.model.beta_pos
  refine ⟨min ε (β / 2), lt_min hε (by linarith), min_le_right _ _,
    (closedBall_subset_closedBall (min_le_left _ _)).trans h⟩
/-- `b ↦ ∂^r b_j(ω; b)` has derivative `∂^{r+1}b_j(ω; b)` at `b ∈ 𝓑`, `r < 3`. -/
theorem hasDerivAt_dbF {b : ℝ} (hb : b ∈ 𝓑) {r : ℕ} (hr : r < 3) (j : Fin (J + 1)) (ω : Freq d) :
    HasDerivAt (fun b => dbF bF r b j ω) (dbF bF (r + 1) b j ω) b := by
  have hs := M.assD.isOpen
  have h := (M.assD.smooth j ω).differentiableOn_iteratedDerivWithin (m := r) (by exact_mod_cast hr)
    hs.uniqueDiffOn
  have hev : iteratedDerivWithin r (fun b => bF b j ω) 𝓑 =ᶠ[𝓝 b] iteratedDeriv r (fun b => bF b j ω) :=
    Filter.eventuallyEq_of_mem (hs.mem_nhds hb) (iteratedDerivWithin_of_isOpen hs)
  have hd : DifferentiableAt ℝ (iteratedDeriv r (fun b => bF b j ω)) b :=
    ((h b hb).differentiableAt (hs.mem_nhds hb)).congr_of_eventuallyEq hev.symm
  have := hd.hasDerivAt
  simpa only [dbF, iteratedDeriv_succ] using this
/-- `ω ↦ ∂^r b_j(ω; b)` is measurable, `r ≤ 3`, `b ∈ 𝓑` (limits of difference quotients). -/
theorem measurable_dbF {r : ℕ} (hr : r ≤ 3) (j : Fin (J + 1)) :
    ∀ b ∈ 𝓑, Measurable fun ω => dbF bF r b j ω := by
  induction r with
  | zero =>
    intro b hb
    simpa [dbF] using (M.assD.basis b hb).meas j
  | succ r ih =>
    intro b hb
    obtain ⟨ε, hε, hB⟩ := Metric.isOpen_iff.1 M.assD.isOpen b hb
    set t : ℕ → ℝ := fun n => ε / (n + 2)
    have ht0 : ∀ n, 0 < t n := fun n => by positivity
    have htB : ∀ n, b + t n ∈ 𝓑 := fun n => hB (by
      rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (ht0 n)]
      exact div_lt_self hε (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]))
    have htt : Tendsto t atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall ht0⟩
      have : Tendsto (fun n : ℕ => ((n : ℝ) + 2)) atTop atTop :=
        tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      simpa [t] using (tendsto_const_nhds (x := ε)).div_atTop this
    have ih' := ih (by omega)
    refine measurable_of_tendsto_metrizable
      (f := fun n ω => (t n)⁻¹ • (dbF bF r (b + t n) j ω - dbF bF r b j ω))
      (fun n => ?_) (tendsto_pi_nhds.2 fun ω => ?_)
    · exact ((ih' _ (htB n)).sub (ih' b hb)).const_smul (t n)⁻¹
    · exact (M.hasDerivAt_dbF hb (by omega) j ω).tendsto_slope_zero_right.comp htt
/-- **The uniform symbol bound**: `|∂^r b_j(ω; b)| ≤ C(1+|ω|)^{-2b-γ_j}(1+log(1+|ω|))^r`, `r ≤ 3`,
`b ∈ [β-ε, β+ε]`. -/
theorem abs_dbF_le {ε : ℝ} (hεβ : ε ≤ β / 2) (hεB : closedBall β ε ⊆ 𝓑) :
    ∃ C ≥ 0, ∀ r ≤ 3, ∀ b ∈ closedBall β ε, ∀ j ω,
      |dbF bF r b j ω| ≤ C * (1 + ‖ω‖) ^ (-(2 * b + γ j)) * (1 + Real.log (1 + ‖ω‖)) ^ r := by
  obtain ⟨C1, hC1⟩ := M.assD.deriv_bdd _ hεB (isCompact_closedBall β ε)
  obtain ⟨C2, hC2⟩ := M.assD.deriv_symbol _ hεB (isCompact_closedBall β ε)
  have hβ := M.model.beta_pos
  set S := 2 * (β + ε) + ∑ j, γ j
  set C := (|C1| + |C2|) * (2 : ℝ) ^ S
  have hγ := M.model.gamma_nonneg
  refine ⟨C, by positivity, fun r hr b hb j ω => ?_⟩
  rw [mem_closedBall, Real.dist_eq, abs_le] at hb
  have hb0 : 0 ≤ b := by linarith
  set s := 2 * b + γ j
  have hs0 : 0 ≤ s := by have := hγ j; positivity
  have hsS : s ≤ S := by
    have : γ j ≤ ∑ j, γ j := Finset.single_le_sum (fun i _ => hγ i) (Finset.mem_univ j)
    simp only [s, S]; linarith
  have hω1 : 0 < 1 + ‖ω‖ := by positivity
  have hL1 := one_le_one_add_log ω
  have hLr : 1 ≤ (1 + Real.log (1 + ‖ω‖)) ^ r := one_le_pow₀ hL1
  have h2s : (2 : ℝ) ^ s ≤ 2 ^ S := Real.rpow_le_rpow_of_exponent_le (by norm_num) hsS
  have hbB : b ∈ closedBall β ε := by rw [mem_closedBall, Real.dist_eq, abs_le]; constructor <;> linarith
  rcases lt_or_ge ‖ω‖ 1 with hω | hω
  · -- bounded part
    have h1 : |dbF bF r b j ω| ≤ |C1| := (hC1 r hr b hbB j ω).trans (le_abs_self _)
    have hq : 1 ≤ 2 ^ s * (1 + ‖ω‖) ^ (-s) := by
      have : (1 + ‖ω‖) ^ s ≤ 2 ^ s := Real.rpow_le_rpow hω1.le (by linarith) hs0
      rw [Real.rpow_neg hω1.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
      exact this
    calc |dbF bF r b j ω| ≤ |C1| * 1 * 1 := by simpa using h1
      _ ≤ (|C1| + |C2|) * (2 ^ s * (1 + ‖ω‖) ^ (-s)) * (1 + Real.log (1 + ‖ω‖)) ^ r := by
          gcongr
          linarith [abs_nonneg C2]
      _ ≤ (|C1| + |C2|) * (2 ^ S * (1 + ‖ω‖) ^ (-s)) * (1 + Real.log (1 + ‖ω‖)) ^ r := by
          gcongr
      _ = _ := by simp only [C, s]; ring
  · -- symbol part
    have h1 := hC2 r hr b hbB j 0 (by norm_num) ω hω
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Nat.cast_zero, sub_zero] at h1
    have hω0 : 0 < ‖ω‖ := by linarith
    have hpow : ‖ω‖ ^ (-s) ≤ 2 ^ s * (1 + ‖ω‖) ^ (-s) := by
      have hx : (1 + ‖ω‖) / 2 ≤ ‖ω‖ := by linarith
      calc ‖ω‖ ^ (-s) ≤ ((1 + ‖ω‖) / 2) ^ (-s) := Real.rpow_le_rpow_of_nonpos (by positivity) hx (by linarith)
        _ = 2 ^ s * (1 + ‖ω‖) ^ (-s) := by
          rw [Real.div_rpow hω1.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
          field_simp
    have hlog : (1 + Real.log ‖ω‖) ^ r ≤ (1 + Real.log (1 + ‖ω‖)) ^ r := by
      have h0 : 0 ≤ 1 + Real.log ‖ω‖ := by have := Real.log_nonneg hω; linarith
      exact pow_le_pow_left₀ h0 (by linarith [Real.log_le_log hω0 (show ‖ω‖ ≤ 1 + ‖ω‖ by linarith)]) r
    have hp0 : 0 ≤ ‖ω‖ ^ (-s) := Real.rpow_nonneg hω0.le _
    calc |dbF bF r b j ω| ≤ C2 * ‖ω‖ ^ (-s) * (1 + Real.log ‖ω‖) ^ r := by simpa [dbF, s] using h1
      _ ≤ |C2| * ‖ω‖ ^ (-s) * (1 + Real.log ‖ω‖) ^ r := by
          gcongr
          · have := Real.log_nonneg hω; positivity
          · exact le_abs_self _
      _ ≤ (|C1| + |C2|) * (2 ^ s * (1 + ‖ω‖) ^ (-s)) * (1 + Real.log (1 + ‖ω‖)) ^ r := by
          have := Real.log_nonneg hω
          gcongr ?_ * ?_ * ?_
          · linarith [abs_nonneg C1]
      _ ≤ (|C1| + |C2|) * (2 ^ S * (1 + ‖ω‖) ^ (-s)) * (1 + Real.log (1 + ‖ω‖)) ^ r := by
          gcongr
      _ = _ := by simp only [C, s]; ring
/-- **Differentiation under the integral**: `∂_b v_{∂^r b_j(·; b)}(κ) = v_{∂^{r+1}b_j(·; b)}(κ)`, `r < 3`,
`|b - β| < ε`. -/
theorem hasDerivAt_locVar_dbF {ε : ℝ} (hεB : closedBall β ε ⊆ 𝓑) {b : ℝ} (hb : b ∈ ball β ε) {r : ℕ}
    (hr : r < 3) (j : Fin (J + 1)) (κ : Freq d) :
    HasDerivAt (fun b => locVar (dbF bF r b j) D.A κ) (locVar (dbF bF (r + 1) b j) D.A κ) b := by
  obtain ⟨C, hC⟩ := M.assD.deriv_bdd _ hεB (isCompact_closedBall β ε)
  have hW := M.integrable_W κ
  have hWm : AEStronglyMeasurable (fun ω : Freq d => ‖D.A (ω - κ)‖ ^ 2) volume := hW.aestronglyMeasurable
  have hbB : ∀ x ∈ ball β ε, x ∈ 𝓑 := fun x hx => hεB (ball_subset_closedBall hx)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := b)
    (F := fun x ω => dbF bF r x j ω * ‖D.A (ω - κ)‖ ^ 2)
    (F' := fun x ω => dbF bF (r + 1) x j ω * ‖D.A (ω - κ)‖ ^ 2)
    (bound := fun ω => C * ‖D.A (ω - κ)‖ ^ 2) (s := ball β ε) (isOpen_ball.mem_nhds hb)
    ?_ ?_ ?_ ?_ (hW.const_mul C) ?_
  · exact h.2
  · filter_upwards [isOpen_ball.mem_nhds hb] with x hx
    exact (M.measurable_dbF hr.le j x (hbB x hx)).aestronglyMeasurable.mul hWm
  · exact hW.bdd_mul (c := C) (M.measurable_dbF hr.le j b (hbB b hb)).aestronglyMeasurable
      (Eventually.of_forall fun ω => (by
        rw [Real.norm_eq_abs]; exact hC r hr.le b (ball_subset_closedBall hb) j ω))
  · exact (M.measurable_dbF (by omega) j b (hbB b hb)).aestronglyMeasurable.mul hWm
  · refine Eventually.of_forall fun ω x hx => ?_
    have h1 := hC (r + 1) (by omega) x (ball_subset_closedBall hx) j ω
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖D.A (ω - κ)‖)]
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  · refine Eventually.of_forall fun ω x hx => ?_
    exact (M.hasDerivAt_dbF (hbB x hx) hr j ω).mul_const _
/-- **`∂^r_β B_j(κ; b) = v_{∂^r b_j(·; b)}(κ)`**, `r ≤ 3`, `|b - β| < ε`. -/
theorem iteratedDeriv_locVar {ε : ℝ} (hεB : closedBall β ε ⊆ 𝓑) {r : ℕ} (hr : r ≤ 3) (j : Fin (J + 1))
    (κ : Freq d) : ∀ b ∈ ball β ε,
    iteratedDeriv r (fun b => locVar (bF b j) D.A κ) b = locVar (dbF bF r b j) D.A κ := by
  induction r with
  | zero => intro b _; congr 1
  | succ r ih =>
    intro b hb
    have hev : iteratedDeriv r (fun b => locVar (bF b j) D.A κ) =ᶠ[𝓝 b]
        fun b => locVar (dbF bF r b j) D.A κ :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hb) fun x hx => ih (by omega) x hx
    rw [iteratedDeriv_succ, hev.deriv_eq]
    exact (M.hasDerivAt_locVar_dbF hεB hb (by omega) j κ).deriv
/-- `∂^r_β B_j(k; b)` is differentiable in `b` with derivative `∂^{r+1}_β B_j(k; b)`, `r < 3`, `|b - β| < ε`. -/
theorem hasDerivAt_iteratedDeriv_Bb {ε : ℝ} (hεB : closedBall β ε ⊆ 𝓑) {b : ℝ} (hb : b ∈ ball β ε) {r : ℕ}
    (hr : r < 3) (j : Fin (J + 1)) (k : Fin d → ℤ) :
    HasDerivAt (iteratedDeriv r fun b => D.Bb bF b j k) (iteratedDeriv (r + 1) (fun b => D.Bb bF b j k) b) b := by
  have hev : (iteratedDeriv r fun b => D.Bb bF b j k) =ᶠ[𝓝 b]
      fun b => locVar (dbF bF r b j) D.A (freqPt D.L k) :=
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hb) fun x hx =>
      M.iteratedDeriv_locVar hεB hr.le j (freqPt D.L k) x hx
  rw [show (fun b => D.Bb bF b j k) = fun b => locVar (bF b j) D.A (freqPt D.L k) from rfl,
    M.iteratedDeriv_locVar hεB (by omega) j (freqPt D.L k) b hb]
  exact (M.hasDerivAt_locVar_dbF hεB hb hr j (freqPt D.L k)).congr_of_eventuallyEq hev
/-- **The uniform bound** `|∂^r_β B_j(κ; b)| ≤ C(1+|κ|)^{-2b-γ_j}(1+log(1+|κ|))^r`, `r ≤ 3`, `|b - β| < ε`. -/
theorem abs_iteratedDeriv_Bb_le {ε : ℝ} (hεβ : ε ≤ β / 2) (hεB : closedBall β ε ⊆ 𝓑) :
    ∃ C ≥ 0, ∀ r ≤ 3, ∀ b ∈ ball β ε, ∀ j (k : Fin d → ℤ),
      |iteratedDeriv r (fun b => D.Bb bF b j k) b| ≤
        C * (1 + ‖freqPt D.L k‖) ^ (-(2 * b + γ j)) * (1 + Real.log (1 + ‖freqPt D.L k‖)) ^ r := by
  obtain ⟨C, hC0, hC⟩ := M.abs_dbF_le hεβ hεB
  have hβ := M.model.beta_pos
  have hγ := M.model.gamma_nonneg
  set S := 2 * (β + ε) + ∑ j, γ j + 3
  set I := ∫ η : Freq d, (1 + ‖η‖) ^ S * ‖D.A η‖ ^ 2
  refine ⟨C * I, mul_nonneg hC0 (integral_nonneg fun η => by positivity), fun r hr b hb j k => ?_⟩
  have hb' := hb
  rw [mem_ball, Real.dist_eq, abs_lt] at hb'
  have hs0 : 0 ≤ 2 * b + γ j := by have := hγ j; linarith
  rw [show (fun b => D.Bb bF b j k) = fun b => locVar (bF b j) D.A (freqPt D.L k) from rfl,
    M.iteratedDeriv_locVar hεB hr j (freqPt D.L k) b hb]
  have h := locVar_abs_le_log M.model.A_rapid M.model.A_cont hs0 hC0 r (freqPt D.L k)
    (hC r hr b (ball_subset_closedBall hb) j)
  have hmono : ∫ η : Freq d, (1 + ‖η‖) ^ (2 * b + γ j + r) * ‖D.A η‖ ^ 2 ≤ I := by
    refine integral_weight_normSq_mono M.model.A_rapid M.model.A_cont ?_
    have : γ j ≤ ∑ j, γ j := Finset.single_le_sum (fun i _ => hγ i) (Finset.mem_univ j)
    have : (r : ℝ) ≤ 3 := by exact_mod_cast hr
    simp only [S]; linarith
  refine h.trans ?_
  have h0 : 0 ≤ (1 + ‖freqPt D.L k‖) ^ (-(2 * b + γ j)) := Real.rpow_nonneg (by positivity) _
  have h1 : 0 ≤ (1 + Real.log (1 + ‖freqPt D.L k‖)) ^ r :=
    pow_nonneg (le_trans zero_le_one (one_le_one_add_log _)) r
  calc C * (∫ η : Freq d, (1 + ‖η‖) ^ (2 * b + γ j + r) * ‖D.A η‖ ^ 2) *
        (1 + ‖freqPt D.L k‖) ^ (-(2 * b + γ j)) * (1 + Real.log (1 + ‖freqPt D.L k‖)) ^ r
      ≤ C * I * (1 + ‖freqPt D.L k‖) ^ (-(2 * b + γ j)) * (1 + Real.log (1 + ‖freqPt D.L k‖)) ^ r := by
        gcongr
    _ = _ := rfl
/-- **`B_0(κ; b) ≥ c(1+|κ|)^{-2b}`**, uniformly in `b ∈ [β-ε, β+ε]`. -/
theorem B0_lower_unif {ε : ℝ} (hεβ : ε ≤ β / 2) (hεB : closedBall β ε ⊆ 𝓑) :
    ∃ c > 0, ∀ b ∈ closedBall β ε, ∀ κ : Freq d, c * (1 + ‖κ‖) ^ (-(2 * b)) ≤ locVar (bF b 0) D.A κ := by
  obtain ⟨c₁, c₂, hc₁, h⟩ := M.assD.b0_unif _ hεB (isCompact_closedBall β ε)
  obtain ⟨Cb, hCb⟩ := M.assD.bdd_unif _ hεB (isCompact_closedBall β ε)
  have hβ := M.model.beta_pos
  obtain ⟨η₀, hη₀⟩ := M.model.chi_ne
  set S := 2 * (β + ε)
  set I := ∫ η : Freq d, (1 + ‖η‖) ^ (-S) * ‖D.A η‖ ^ 2
  have hI : 0 < I := integral_weight_normSq_pos M.model.A_rapid M.model.A_cont hη₀ _
  refine ⟨c₁ * I, mul_pos hc₁ hI, fun b hb κ => ?_⟩
  have hb' := hb
  rw [mem_closedBall, Real.dist_eq, abs_le] at hb'
  have hs0 : 0 ≤ 2 * b := by linarith
  have hgi : Integrable fun ω => bF b 0 ω * ‖D.A (ω - κ)‖ ^ 2 :=
    (M.integrable_W κ).bdd_mul (c := Cb) ((M.assD.basis b (hεB hb)).meas 0).aestronglyMeasurable
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hCb b hb 0 ω)
  have hl := le_locVar_of_lower hs0 hc₁.le κ hgi
    (integrable_weight_normSq M.model.A_rapid M.model.A_cont _) fun ω => (h b hb ω).1
  have hmono : I ≤ ∫ η : Freq d, (1 + ‖η‖) ^ (-(2 * b)) * ‖D.A η‖ ^ 2 :=
    integral_weight_normSq_mono M.model.A_rapid M.model.A_cont (by simp only [S]; linarith)
  refine le_trans ?_ hl
  have h0 : 0 ≤ (1 + ‖κ‖) ^ (-(2 * b)) := Real.rpow_nonneg (by positivity) _
  calc c₁ * I * (1 + ‖κ‖) ^ (-(2 * b)) ≤ c₁ * (∫ η : Freq d, (1 + ‖η‖) ^ (-(2 * b)) * ‖D.A η‖ ^ 2) *
      (1 + ‖κ‖) ^ (-(2 * b)) := by gcongr

end ContModelD

end Microergodic
