import Mathlib
import Microergodic.Grid.Theorem5bLemmaFacts
import Microergodic.Theorem4.BetaDerivatives
import GaussianLean.Tapers.LogWindow

/-!
# Uniform-in-`β'` bounds on `∂^r_β B^h_j(k; β')`, `r ≤ 3`, on the grid
(paper: Lemma `lem:gridlambda`, last claim: "for `r ≤ 3` and uniformly for `β'` near `β`,
`|∂^r_βB^h_j(k;β')|/B^h_0(k;β̃) ≤ C|k|^{-γ_j}{1+log(1/h)}^r`"; proof of Theorem 5(b): "In steps (a), (c) and (d),
every factor `1+log|k|` in the bounds on `β`-derivatives becomes `1+log(1/h)`")

With `∂^r b_j(ω; b) = dbF bF r b j ω` (`Theorem4.BetaDerivatives`) and a radius `ε` with `[β-ε, β+ε] ⊆ 𝓑`, `ε ≤ β/2`,
`2(β-ε) > d` (`GridModelD.exists_radius`), and `ℓ_N = 1 + log(1 + R_N)`, `R_N = cπ/h_N`:

* `AssD.hasDerivAt_dbF'`, `AssD.measurable_dbF'`, `AssD.abs_dbF_le'`: the derivatives of the basis family
  (Assumption `ass:D` only; the statements of `Theorem4.BetaDerivatives` without the continuous design);
* `GridModelD.iteratedDeriv_Bb`, `GridModelD.hasDerivAt_iteratedDeriv_Bb`: **differentiation under the integral**,
  `∂^r_β B^h_j(k; b) = B^h_{∂^r b_j(·; b)}(k)` for `r ≤ 3`, `|b - β| < ε` (the grid window is bounded and the
  derivatives decay like `(1+|ω|)^{-2(β-ε)}log³`, integrable);
* `GridModelD.abs_iteratedDeriv_Bb_le`: **the uniform bound** `|∂^r_β B^h_j(k; b)| ≤ C(1+|k|)^{-2b-γ_j}ℓ_N^r`
  on `𝒦_N`, eventually in `N` (`integral_abs_mul_window_le_log`, `tsum_peaks_log_le`: the aliased peaks carry
  `h^{2b+γ_j}(1+log(1+3π/h))^r ≤ C|k|^{-2b-γ_j}ℓ_N^r`);
* `GridModelD.B0_lower_unif`: `B^h_0(k; b) ≥ c(1+|k|)^{-2b}`, uniformly in `b ∈ [β-ε, β+ε]` (window mass at
  `β + ε`).
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean Finset Metric
open scoped Real Topology

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d J : ℕ}

/-! ### The derivatives `∂^r_β b_j` under Assumption `ass:D` -/

namespace AssD

variable {bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {𝓑 : Set ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}
  (A : AssD bF eF ℓ 𝓑 β γ γR)
include A

/-- `b ↦ ∂^r b_j(ω; b)` has derivative `∂^{r+1}b_j(ω; b)` at `b ∈ 𝓑`, `r < 3`. -/
theorem hasDerivAt_dbF' {b : ℝ} (hb : b ∈ 𝓑) {r : ℕ} (hr : r < 3) (j : Fin (J + 1)) (ω : Freq d) :
    HasDerivAt (fun b => dbF bF r b j ω) (dbF bF (r + 1) b j ω) b := by
  have hs := A.isOpen
  have h := (A.smooth j ω).differentiableOn_iteratedDerivWithin (m := r) (by exact_mod_cast hr)
    hs.uniqueDiffOn
  have hev : iteratedDerivWithin r (fun b => bF b j ω) 𝓑 =ᶠ[𝓝 b] iteratedDeriv r (fun b => bF b j ω) :=
    Filter.eventuallyEq_of_mem (hs.mem_nhds hb) (iteratedDerivWithin_of_isOpen hs)
  have hd : DifferentiableAt ℝ (iteratedDeriv r (fun b => bF b j ω)) b :=
    ((h b hb).differentiableAt (hs.mem_nhds hb)).congr_of_eventuallyEq hev.symm
  have := hd.hasDerivAt
  simpa only [dbF, iteratedDeriv_succ] using this

/-- `ω ↦ ∂^r b_j(ω; b)` is measurable, `r ≤ 3`, `b ∈ 𝓑`. -/
theorem measurable_dbF' {r : ℕ} (hr : r ≤ 3) (j : Fin (J + 1)) :
    ∀ b ∈ 𝓑, Measurable fun ω => dbF bF r b j ω := by
  induction r with
  | zero =>
    intro b hb
    simpa [dbF] using (A.basis b hb).meas j
  | succ r ih =>
    intro b hb
    obtain ⟨ε, hε, hB⟩ := Metric.isOpen_iff.1 A.isOpen b hb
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
    · exact (A.hasDerivAt_dbF' hb (by omega) j ω).tendsto_slope_zero_right.comp htt

/-- **The uniform symbol bound**: `|∂^r b_j(ω; b)| ≤ C(1+|ω|)^{-2b-γ_j}(1+log(1+|ω|))^r`, `r ≤ 3`,
`b ∈ [β-ε, β+ε]`. -/
theorem abs_dbF_le' (hβ : 0 < β) (hγ : ∀ j, 0 ≤ γ j) {ε : ℝ} (hεβ : ε ≤ β / 2) (hεB : closedBall β ε ⊆ 𝓑) :
    ∃ C ≥ 0, ∀ r ≤ 3, ∀ b ∈ closedBall β ε, ∀ j ω,
      |dbF bF r b j ω| ≤ C * (1 + ‖ω‖) ^ (-(2 * b + γ j)) * (1 + Real.log (1 + ‖ω‖)) ^ r := by
  obtain ⟨C1, hC1⟩ := A.deriv_bdd _ hεB (isCompact_closedBall β ε)
  obtain ⟨C2, hC2⟩ := A.deriv_symbol _ hεB (isCompact_closedBall β ε)
  set S := 2 * (β + ε) + ∑ j, γ j
  set C := (|C1| + |C2|) * (2 : ℝ) ^ S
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
  · have h1 : |dbF bF r b j ω| ≤ |C1| := (hC1 r hr b hbB j ω).trans (le_abs_self _)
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
  · have h1 := hC2 r hr b hbB j 0 (by norm_num) ω hω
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

end AssD

/-! ### The grid window as a function of `ω` -/

/-- `W_{N,x}(ω) = ½(|T_N(ω-x)|² + |T_N(ω+x)|²)`, so that `B^h_g(x) = ∫ g W_{N,x}`. -/
noncomputable def GridDesign.Wx (D : GridDesign d J) (N : ℕ) (x : Freq d) (ω : Freq d) : ℝ :=
  (‖D.T N (ω - x)‖ ^ 2 + ‖D.T N (ω + x)‖ ^ 2) / 2

lemma GridDesign.continuous_Wx (D : GridDesign d J) (N : ℕ) (x : Freq d) : Continuous (D.Wx N x) := by
  have hc := continuous_trigSum (fun i => D.h N ^ d * D.χ (D.t N i)) (D.t N)
  unfold GridDesign.Wx GridDesign.T
  exact (((hc.comp (continuous_id.sub continuous_const)).norm.pow 2).add
    ((hc.comp (continuous_id.add continuous_const)).norm.pow 2)).div_const 2

lemma GridDesign.Wx_nonneg (D : GridDesign d J) (N : ℕ) (x ω : Freq d) : 0 ≤ D.Wx N x ω := by
  unfold GridDesign.Wx; positivity

lemma GridDesign.Wx_le (D : GridDesign d J) (N : ℕ) (x ω : Freq d) :
    D.Wx N x ω ≤ (∑ i, |D.h N ^ d * D.χ (D.t N i)|) ^ 2 := by
  unfold GridDesign.Wx
  have h1 := norm_T_sq_le D N (ω - x)
  have h2 := norm_T_sq_le D N (ω + x)
  linarith

lemma GridDesign.gridB_eq_Wx (D : GridDesign d J) {g : Freq d → ℝ} (hg : Integrable g) (N : ℕ) (x : Freq d) :
    gridB g D.χ (D.h N) (D.t N) x = ∫ ω, g ω * D.Wx N x ω := gridB_eq_window D hg N x

lemma GridDesign.integrable_mul_Wx (D : GridDesign d J) {g : Freq d → ℝ} (hg : Integrable g) (N : ℕ)
    (x : Freq d) : Integrable fun ω => g ω * D.Wx N x ω :=
  integrable_mul_of_continuous_bdd hg (D.continuous_Wx N x)
    (fun ω => by rw [abs_of_nonneg (D.Wx_nonneg N x ω)]; exact D.Wx_le N x ω)

/-! ### Differentiation under the integral on the grid -/

/-- `ℓ_N = 1 + log(1 + R_N)`. -/
noncomputable def GridDesign.LN (D : GridDesign d J) (N : ℕ) : ℝ := 1 + Real.log (1 + D.R N)

/-- `bracketInt` is antitone in the exponent (on `(d, ∞)`). -/
lemma bracketInt_anti {a b : ℝ} (ha : (d : ℝ) < a) (hab : a ≤ b) : bracketInt d b ≤ bracketInt d a :=
  integral_mono (integrable_bracket (lt_of_lt_of_le ha hab)) (integrable_bracket ha) fun η =>
    Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg η]) (by linarith)

lemma rpow_le_max_of_mem {a s s₀ s₁ : ℝ} (ha : 0 < a) (h0 : s₀ ≤ s) (h1 : s ≤ s₁) :
    a ^ s ≤ max (a ^ s₀) (a ^ s₁) := by
  rcases le_or_gt 1 a with h | h
  · exact (Real.rpow_le_rpow_of_exponent_le h h1).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_exponent_ge ha h.le h0).trans (le_max_left _ _)

namespace GridModelD

variable {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ}
  {𝓑 : Set ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : GridModelD D f μ bF eF ℓ 𝓑 β γ γR)
include M

lemma beta_pos : 0 < β := by
  have := M.model.two_beta; have : (0 : ℝ) < d := by exact_mod_cast M.model.d_pos
  linarith

lemma gamma_nonneg' (j : Fin (J + 1)) : 0 ≤ γ j := M.model.toGridModelPaper.gamma_nonneg j

/-- A radius `ε ≤ β/2` with `2(β - ε) > d` and `[β-ε, β+ε] ⊆ 𝓑`. -/
lemma exists_radius : ∃ ε > 0, ε ≤ β / 2 ∧ (d : ℝ) < 2 * (β - ε) ∧ closedBall β ε ⊆ 𝓑 := by
  obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 M.assD.isOpen β M.assD.mem
  have hβ := M.beta_pos
  have h2 := M.model.two_beta
  set ε' := min (ε / 2) (min (β / 2) ((2 * β - d) / 4))
  have hε' : 0 < ε' := lt_min (by positivity) (lt_min (by positivity) (by linarith))
  refine ⟨ε', hε', (min_le_right _ _).trans (min_le_left _ _), ?_, ?_⟩
  · have : ε' ≤ (2 * β - d) / 4 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  · refine (closedBall_subset_ball ?_).trans h
    have : ε' ≤ ε / 2 := min_le_left _ _
    linarith

/-- The integrable envelope of the derivatives on `[β-ε, β+ε]`. -/
lemma dbF_envelope {ε : ℝ} (hεβ : ε ≤ β / 2) (hεd : (d : ℝ) < 2 * (β - ε)) (hεB : closedBall β ε ⊆ 𝓑) :
    ∃ C ≥ 0, ∀ r ≤ 3, ∀ b ∈ closedBall β ε, ∀ j ω,
      |dbF bF r b j ω| ≤ C * ((1 + ‖ω‖) ^ (-(2 * (β - ε))) * (1 + Real.log (1 + ‖ω‖)) ^ 3) := by
  obtain ⟨C, hC0, hC⟩ := M.assD.abs_dbF_le' M.beta_pos M.gamma_nonneg' hεβ hεB
  refine ⟨C, hC0, fun r hr b hb j ω => (hC r hr b hb j ω).trans ?_⟩
  rw [mem_closedBall, Real.dist_eq, abs_le] at hb
  have h1 : (1 + ‖ω‖) ^ (-(2 * b + γ j)) ≤ (1 + ‖ω‖) ^ (-(2 * (β - ε))) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg ω]) (by linarith [M.gamma_nonneg' j])
  have hL := one_le_one_add_log ω
  have h2 : (1 + Real.log (1 + ‖ω‖)) ^ r ≤ (1 + Real.log (1 + ‖ω‖)) ^ 3 := pow_le_pow_right₀ hL hr
  rw [mul_assoc]
  gcongr

lemma integrable_dbF {ε : ℝ} (hεβ : ε ≤ β / 2) (hεd : (d : ℝ) < 2 * (β - ε)) (hεB : closedBall β ε ⊆ 𝓑)
    {r : ℕ} (hr : r ≤ 3) {b : ℝ} (hb : b ∈ closedBall β ε) (j : Fin (J + 1)) :
    Integrable (fun ω => dbF bF r b j ω) := by
  obtain ⟨C, hC0, hC⟩ := M.dbF_envelope hεβ hεd hεB
  refine ((integrable_bracket_log hεd 3).const_mul C).mono'
    (M.assD.measurable_dbF' hr j b (hεB hb)).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]; exact hC r hr b hb j ω

/-- **Differentiation under the integral** on the grid: `∂_b ∫∂^r b_j(·; b)W = ∫∂^{r+1}b_j(·; b)W`. -/
theorem hasDerivAt_int_dbF {ε : ℝ} (hεβ : ε ≤ β / 2) (hεd : (d : ℝ) < 2 * (β - ε)) (hεB : closedBall β ε ⊆ 𝓑)
    {b : ℝ} (hb : b ∈ ball β ε) {r : ℕ} (hr : r < 3) (j : Fin (J + 1)) (N : ℕ) (x : Freq d) :
    HasDerivAt (fun b => ∫ ω, dbF bF r b j ω * D.Wx N x ω) (∫ ω, dbF bF (r + 1) b j ω * D.Wx N x ω) b := by
  obtain ⟨C, hC0, hC⟩ := M.dbF_envelope hεβ hεd hεB
  set Wm := (∑ i, |D.h N ^ d * D.χ (D.t N i)|) ^ 2
  have hbB : ∀ y ∈ ball β ε, y ∈ 𝓑 := fun y hy => hεB (ball_subset_closedBall hy)
  have hWm : AEStronglyMeasurable (D.Wx N x) volume := (D.continuous_Wx N x).aestronglyMeasurable
  have hbound : Integrable fun ω : Freq d => C * ((1 + ‖ω‖) ^ (-(2 * (β - ε))) * (1 + Real.log (1 + ‖ω‖)) ^ 3) * Wm :=
    ((integrable_bracket_log hεd 3).const_mul C).mul_const Wm
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := b)
    (F := fun y ω => dbF bF r y j ω * D.Wx N x ω)
    (F' := fun y ω => dbF bF (r + 1) y j ω * D.Wx N x ω)
    (bound := fun ω => C * ((1 + ‖ω‖) ^ (-(2 * (β - ε))) * (1 + Real.log (1 + ‖ω‖)) ^ 3) * Wm)
    (s := ball β ε) (isOpen_ball.mem_nhds hb) ?_ ?_ ?_ ?_ hbound ?_
  · exact h.2
  · filter_upwards [isOpen_ball.mem_nhds hb] with y hy
    exact (M.assD.measurable_dbF' hr.le j y (hbB y hy)).aestronglyMeasurable.mul hWm
  · exact D.integrable_mul_Wx (M.integrable_dbF hεβ hεd hεB hr.le (ball_subset_closedBall hb) j) N x
  · exact (M.assD.measurable_dbF' (by omega) j b (hbB b hb)).aestronglyMeasurable.mul hWm
  · refine Eventually.of_forall fun ω y hy => ?_
    have h1 := hC (r + 1) (by omega) y (ball_subset_closedBall hy) j ω
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (D.Wx_nonneg N x ω)]
    exact mul_le_mul h1 (D.Wx_le N x ω) (D.Wx_nonneg N x ω) (mul_nonneg hC0 (mul_nonneg
      (Real.rpow_nonneg (by positivity) _) (pow_nonneg (le_trans zero_le_one (one_le_one_add_log ω)) _)))
  · refine Eventually.of_forall fun ω y hy => ?_
    exact (M.assD.hasDerivAt_dbF' (hbB y hy) hr j ω).mul_const _

/-- **`∂^r_β B^h_j(k; b) = B^h_{∂^r b_j(·; b)}(k)`**, `r ≤ 3`, `|b - β| < ε`. -/
theorem iteratedDeriv_Bb {ε : ℝ} (hεβ : ε ≤ β / 2) (hεd : (d : ℝ) < 2 * (β - ε)) (hεB : closedBall β ε ⊆ 𝓑)
    {r : ℕ} (hr : r ≤ 3) (j : Fin (J + 1)) (N : ℕ) (k : Fin d → ℤ) : ∀ b ∈ ball β ε,
    iteratedDeriv r (fun b => D.Bb bF b N j k) b = ∫ ω, dbF bF r b j ω * D.Wx N (freqPt D.L k) ω := by
  induction r with
  | zero =>
    intro b hb
    have hi : Integrable (bF b j) := by
      simpa [dbF] using M.integrable_dbF hεβ hεd hεB (r := 0) (by norm_num) (ball_subset_closedBall hb) j
    simp only [iteratedDeriv_zero, GridDesign.Bb]
    rw [D.gridB_eq_Wx hi]
    simp [dbF]
  | succ r ih =>
    intro b hb
    have hev : iteratedDeriv r (fun b => D.Bb bF b N j k) =ᶠ[𝓝 b]
        fun b => ∫ ω, dbF bF r b j ω * D.Wx N (freqPt D.L k) ω :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hb) fun y hy => ih (by omega) y hy
    rw [iteratedDeriv_succ, hev.deriv_eq]
    exact (M.hasDerivAt_int_dbF hεβ hεd hεB hb (by omega) j N (freqPt D.L k)).deriv

/-- `∂^r_β B^h_j(k; b)` has derivative `∂^{r+1}_β B^h_j(k; b)` in `b`, `r < 3`, `|b - β| < ε`. -/
theorem hasDerivAt_iteratedDeriv_Bb {ε : ℝ} (hεβ : ε ≤ β / 2) (hεd : (d : ℝ) < 2 * (β - ε))
    (hεB : closedBall β ε ⊆ 𝓑) {b : ℝ} (hb : b ∈ ball β ε) {r : ℕ} (hr : r < 3) (j : Fin (J + 1)) (N : ℕ)
    (k : Fin d → ℤ) :
    HasDerivAt (iteratedDeriv r fun b => D.Bb bF b N j k)
      (iteratedDeriv (r + 1) (fun b => D.Bb bF b N j k) b) b := by
  have hev : (iteratedDeriv r fun b => D.Bb bF b N j k) =ᶠ[𝓝 b]
      fun b => ∫ ω, dbF bF r b j ω * D.Wx N (freqPt D.L k) ω :=
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hb) fun y hy =>
      M.iteratedDeriv_Bb hεβ hεd hεB hr.le j N k y hy
  rw [M.iteratedDeriv_Bb hεβ hεd hεB (by omega) j N k b hb]
  exact (M.hasDerivAt_int_dbF hεβ hεd hεB hb hr j N (freqPt D.L k)).congr_of_eventuallyEq hev

/-- `∂_β B^h_j(k; β) = B^h_{∂_β b_j(·; β)}(k)`. -/
theorem dBb_eq {ε : ℝ} (hε : 0 < ε) (hεβ : ε ≤ β / 2) (hεd : (d : ℝ) < 2 * (β - ε)) (hεB : closedBall β ε ⊆ 𝓑)
    (N : ℕ) (j : Fin (J + 1)) (k : Fin d → ℤ) :
    D.dBb bF β N j k = ∫ ω, dbF bF 1 β j ω * D.Wx N (freqPt D.L k) ω := by
  have h := M.iteratedDeriv_Bb hεβ hεd hεB (r := 1) (by norm_num) j N k β (mem_ball_self hε)
  rw [iteratedDeriv_one] at h
  exact h

/-- **The uniform bound on `𝒦_N`**: `|∂^r_β B^h_j(k; b)| ≤ C(1+|k|)^{-(2b+γ_j)}ℓ_N^r`, `r ≤ 3`, `|b - β| < ε`,
eventually in `N`. -/
theorem abs_iteratedDeriv_Bb_le {ε : ℝ} (hε : 0 ≤ ε) (hεβ : ε ≤ β / 2) (hεd : (d : ℝ) < 2 * (β - ε))
    (hεB : closedBall β ε ⊆ 𝓑) :
    ∃ C ≥ 0, ∀ᶠ N in atTop, ∀ r ≤ 3, ∀ b ∈ ball β ε, ∀ j, ∀ k ∈ D.K N,
      |iteratedDeriv r (fun b => D.Bb bF b N j k) b| ≤
        C * (1 + ‖freqPt D.L k‖) ^ (-(2 * b + γ j)) * D.LN N ^ r := by
  obtain ⟨C0, hC00, hC0⟩ := M.assD.abs_dbF_le' M.beta_pos M.gamma_nonneg' hεβ hεB
  have P := M.model.toGridModelPaper
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  set s₀ := 2 * (β - ε)
  set s₁ := 2 * (β + ε) + ∑ j, γ j
  set Mw := s₁ + 3 + d + 1
  have hγs : (0:ℝ) ≤ ∑ j, γ j := Finset.sum_nonneg fun j _ => M.gamma_nonneg' j
  have hβ0 := M.beta_pos
  have hMwd : (d : ℝ) < Mw := by simp only [Mw, s₁]; linarith
  obtain ⟨Cw, hCw0, hCw⟩ := P.gridWindowFacts.window_decay Mw hMwd
  have hc0 := P.design.c_pos
  have hc1 := P.design.c_lt_one
  have hK0 := P.design.K0_pos
  have h2c : 0 < (2 - D.c) * π := mul_pos (by linarith) Real.pi_pos
  set I₁ := bracketInt d (d + 1)
  set Mx := max (((2 - D.c) * π) ^ (-s₀)) (((2 - D.c) * π) ^ (-s₁))
  set Z := latticeZetaLog d s₀ 3
  set Mc := max ((D.c * π) ^ s₀) ((D.c * π) ^ s₁)
  set q := (1 + 1 / D.K₀)
  set Mq := max (q ^ s₀) (q ^ s₁)
  set CL := 1 + Real.log (3 / D.c)
  have hCL : 1 ≤ CL := by
    have : 0 ≤ Real.log (3 / D.c) := Real.log_nonneg (by rw [le_div_iff₀ hc0]; linarith)
    linarith
  set K := C0 * Cw * I₁ * (1 + Mx * Z * Mc * Mq * CL ^ 3)
  have hI₁ : 0 ≤ I₁ := bracketInt_nonneg _
  have hMx : 0 ≤ Mx := le_trans (Real.rpow_nonneg h2c.le _) (le_max_left _ _)
  have hZ : 0 ≤ Z := latticeZetaLog_nonneg _ _
  have hMc : 0 ≤ Mc := le_trans (Real.rpow_nonneg (by positivity) _) (le_max_left _ _)
  have hMq : 0 ≤ Mq := le_trans (Real.rpow_nonneg (by positivity) _) (le_max_left _ _)
  refine ⟨K, by positivity, ?_⟩
  filter_upwards [hCw, P.design.h_tendsto.eventually (ge_mem_nhds (lt_min h2c one_pos))] with N hTN hhN
    r hr b hb j k hk
  have hh := P.design.h_pos N
  have hh2 : D.h N ≤ (2 - D.c) * π := hhN.trans (min_le_left _ _)
  have hh1 : D.h N ≤ 1 := hhN.trans (min_le_right _ _)
  obtain ⟨hk0, hk1⟩ := norm_freq_bounds D P.design.L_pos hk
  set x := freqPt D.L k
  have hx : 0 < ‖x‖ := lt_of_lt_of_le hK0 hk0
  have hbB : b ∈ closedBall β ε := ball_subset_closedBall hb
  have hb' := hb
  rw [mem_ball, Real.dist_eq, abs_lt] at hb'
  set s := 2 * b + γ j
  have hs0 : s₀ ≤ s := by simp only [s, s₀]; linarith [M.gamma_nonneg' j]
  have hs1 : s ≤ s₁ := by
    have : γ j ≤ ∑ j, γ j := Finset.single_le_sum (fun i _ => M.gamma_nonneg' i) (Finset.mem_univ j)
    simp only [s, s₁]; linarith
  have hsd : (d : ℝ) < s := lt_of_lt_of_le hεd hs0
  have hgi := M.integrable_dbF hεβ hεd hεB hr hbB j
  have hgA : ∀ ω, |dbF bF r b j ω| ≤ C0 * (1 + ‖ω‖) ^ (-s) * (1 + Real.log (1 + ‖ω‖)) ^ r :=
    hC0 r hr b hbB j
  have hrR : (r : ℝ) ≤ 3 := by exact_mod_cast hr
  have hMr : s + r + d < Mw := by simp only [Mw]; linarith
  -- the two window integrals
  have hI : bracketInt d (Mw - s - r) ≤ I₁ := bracketInt_anti (by linarith) (by simp only [Mw]; linarith)
  have hκ : 0 < 2 * π / D.h N := by positivity
  have b1 := integral_abs_mul_window_le_log hsd hgi.aestronglyMeasurable hgA
    (continuous_trigSum _ _) hκ hMr hCw0 hTN x
  have b2 := integral_abs_mul_window_le_log hsd hgi.aestronglyMeasurable hgA
    (continuous_trigSum _ _) hκ hMr hCw0 hTN (-x)
  -- the peak sums
  have hpk := tsum_peaks_log_le (d := d) (s := s) hεd hs0 hs1 r hc0 hc1.le hh hh2 (k := -x)
    (by rw [norm_neg]; exact hk1)
  have hpk' := tsum_peaks_log_le (d := d) (s := s) hεd hs0 hs1 r hc0 hc1.le hh hh2 (k := x) hk1
  rw [norm_neg] at hpk
  simp only [neg_neg] at b2
  -- the peak bound in terms of `(1+|k|)^{-s}ℓ_N^r`
  set Lx := 1 + Real.log (1 + ‖x‖)
  set LN := D.LN N
  have hR := P.R_pos N
  have hLx1 : 1 ≤ Lx := one_le_one_add_log_one_add (norm_nonneg _)
  have hLxN : Lx ≤ LN := by
    have : Real.log (1 + ‖x‖) ≤ Real.log (1 + D.R N) := Real.log_le_log (by positivity) (by
      have : ‖x‖ ≤ D.R N := hk1
      linarith)
    simp only [Lx, LN, GridDesign.LN]; linarith
  have hLN1 : 1 ≤ LN := hLx1.trans hLxN
  have hLh : 1 + Real.log (1 + 3 * π / D.h N) ≤ CL * LN := by
    have e1 : 1 + 3 * π / D.h N ≤ 3 / D.c * (1 + D.R N) := by
      have : D.R N = D.c * π / D.h N := rfl
      rw [this, mul_add, mul_one, show 3 / D.c * (D.c * π / D.h N) = 3 * π / D.h N by field_simp]
      have : 1 ≤ 3 / D.c := by rw [le_div_iff₀ hc0]; linarith
      linarith
    have e2 : Real.log (1 + 3 * π / D.h N) ≤ Real.log (3 / D.c) + Real.log (1 + D.R N) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      exact Real.log_le_log (by positivity) e1
    have hl0 : 0 ≤ Real.log (1 + D.R N) := Real.log_nonneg (by linarith)
    have hl3 : 0 ≤ Real.log (3 / D.c) := by linarith
    simp only [CL, LN, GridDesign.LN]
    nlinarith
  have hhs : D.h N ^ s ≤ Mc * ‖x‖ ^ (-s) := by
    have hhk : D.h N ≤ D.c * π / ‖x‖ := by
      rw [le_div_iff₀ hx]; rw [le_div_iff₀ hh] at hk1; linarith
    calc D.h N ^ s ≤ (D.c * π / ‖x‖) ^ s := Real.rpow_le_rpow hh.le hhk (by linarith)
      _ = (D.c * π) ^ s * ‖x‖ ^ (-s) := by
          rw [Real.div_rpow (by positivity) hx.le, Real.rpow_neg hx.le, div_eq_mul_inv]
      _ ≤ Mc * ‖x‖ ^ (-s) := by
          gcongr; exact rpow_le_max_of_mem (by positivity) hs0 hs1
  have hxq : ‖x‖ ^ (-s) ≤ Mq * (1 + ‖x‖) ^ (-s) := by
    have e : 1 + ‖x‖ ≤ q * ‖x‖ := by
      simp only [q]
      rw [add_mul, one_mul, one_div, inv_mul_eq_div, add_comm]
      have : 1 ≤ ‖x‖ / D.K₀ := by rw [le_div_iff₀ hK0]; linarith
      linarith
    have hq : 0 < q := by positivity
    calc ‖x‖ ^ (-s) = q ^ s * (q * ‖x‖) ^ (-s) := by
          rw [Real.mul_rpow hq.le hx.le, ← mul_assoc, ← Real.rpow_add hq, add_neg_cancel, Real.rpow_zero,
            one_mul]
      _ ≤ q ^ s * (1 + ‖x‖) ^ (-s) := by
          have hsn : -s ≤ 0 := by linarith
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) e hsn)
            (Real.rpow_nonneg hq.le _)
      _ ≤ Mq * (1 + ‖x‖) ^ (-s) := by
          gcongr; exact rpow_le_max_of_mem (by positivity) hs0 hs1
  have hxs0 : 0 ≤ (1 + ‖x‖) ^ (-s) := Real.rpow_nonneg (by positivity) _
  have hpeak : (1 + ‖x‖) ^ (-s) * Lx ^ r + Mx * Z * D.h N ^ s * (1 + Real.log (1 + 3 * π / D.h N)) ^ r ≤
      (1 + Mx * Z * Mc * Mq * CL ^ 3) * ((1 + ‖x‖) ^ (-s) * LN ^ r) := by
    have h1 : Lx ^ r ≤ LN ^ r := pow_le_pow_left₀ (by linarith) hLxN r
    have h2 : (1 + Real.log (1 + 3 * π / D.h N)) ^ r ≤ CL ^ 3 * LN ^ r := by
      calc (1 + Real.log (1 + 3 * π / D.h N)) ^ r ≤ (CL * LN) ^ r :=
            pow_le_pow_left₀ (le_trans zero_le_one (one_le_one_add_log_one_add (by positivity))) hLh r
        _ = CL ^ r * LN ^ r := mul_pow _ _ _
        _ ≤ CL ^ 3 * LN ^ r := by gcongr
    have hLNr : 0 ≤ LN ^ r := pow_nonneg (by linarith) _
    have h3 : D.h N ^ s ≤ Mc * Mq * (1 + ‖x‖) ^ (-s) :=
      hhs.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hxq hMc)
    calc (1 + ‖x‖) ^ (-s) * Lx ^ r + Mx * Z * D.h N ^ s * (1 + Real.log (1 + 3 * π / D.h N)) ^ r
        ≤ (1 + ‖x‖) ^ (-s) * LN ^ r + Mx * Z * (Mc * Mq * (1 + ‖x‖) ^ (-s)) * (CL ^ 3 * LN ^ r) := by
          have hl3 : 0 ≤ (1 + Real.log (1 + 3 * π / D.h N)) ^ r :=
            pow_nonneg (le_trans zero_le_one (one_le_one_add_log_one_add (by positivity))) _
          have hMZ : 0 ≤ Mx * Z := mul_nonneg hMx hZ
          have hhs0 : 0 ≤ D.h N ^ s := Real.rpow_nonneg hh.le _
          have t1 := mul_le_mul_of_nonneg_left h1 hxs0
          have t2 : Mx * Z * D.h N ^ s * (1 + Real.log (1 + 3 * π / D.h N)) ^ r ≤
              Mx * Z * (Mc * Mq * (1 + ‖x‖) ^ (-s)) * (CL ^ 3 * LN ^ r) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h3 hMZ) h2 hl3 (mul_nonneg hMZ (by positivity))
          linarith
      _ = (1 + Mx * Z * Mc * Mq * CL ^ 3) * ((1 + ‖x‖) ^ (-s) * LN ^ r) := by ring
  have hAC : 0 ≤ C0 * Cw * bracketInt d (Mw - s - r) := mul_nonneg (mul_nonneg hC00 hCw0) (bracketInt_nonneg _)
  have key : ∀ y : Freq d, ‖y‖ = ‖x‖ →
      ∑' p : Fin d → ℤ, (1 + ‖y + latticePt d (2 * π / D.h N) p‖) ^ (-s) *
        (1 + Real.log (1 + ‖y + latticePt d (2 * π / D.h N) p‖)) ^ r ≤
      (1 + ‖x‖) ^ (-s) * Lx ^ r + Mx * Z * D.h N ^ s * (1 + Real.log (1 + 3 * π / D.h N)) ^ r →
      C0 * Cw * bracketInt d (Mw - s - r) * ∑' p : Fin d → ℤ, (1 + ‖y + latticePt d (2 * π / D.h N) p‖) ^ (-s) *
        (1 + Real.log (1 + ‖y + latticePt d (2 * π / D.h N) p‖)) ^ r ≤ K * ((1 + ‖x‖) ^ (-s) * LN ^ r) := by
    intro y _ hy
    calc _ ≤ C0 * Cw * bracketInt d (Mw - s - r) * ((1 + Mx * Z * Mc * Mq * CL ^ 3) * ((1 + ‖x‖) ^ (-s) * LN ^ r)) :=
          mul_le_mul_of_nonneg_left (hy.trans hpeak) hAC
      _ ≤ C0 * Cw * I₁ * ((1 + Mx * Z * Mc * Mq * CL ^ 3) * ((1 + ‖x‖) ^ (-s) * LN ^ r)) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hI (mul_nonneg hC00 hCw0)) ?_
          exact mul_nonneg (by positivity) (mul_nonneg hxs0 (pow_nonneg (by linarith) _))
      _ = K * ((1 + ‖x‖) ^ (-s) * LN ^ r) := by simp only [K]; ring
  have hZr : latticeZetaLog d s₀ r ≤ Z :=
    (summable_latticeZetaLog hεd r).tsum_le_tsum (fun p => mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (one_le_one_add_log_one_add (norm_nonneg _)) hr) (Real.rpow_nonneg (norm_nonneg _) _))
      (summable_latticeZetaLog hεd 3)
  have hZ' : Mx * latticeZetaLog d s₀ r * D.h N ^ s * (1 + Real.log (1 + 3 * π / D.h N)) ^ r ≤
      Mx * Z * D.h N ^ s * (1 + Real.log (1 + 3 * π / D.h N)) ^ r := by
    have hl3 : 0 ≤ (1 + Real.log (1 + 3 * π / D.h N)) ^ r :=
      pow_nonneg (le_trans zero_le_one (one_le_one_add_log_one_add (by positivity))) _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZr hMx)
      (Real.rpow_nonneg hh.le _)) hl3
  have i1 := b1.trans (key (-x) (norm_neg x) (hpk.trans (by linarith)))
  have i2 := b2.trans (key x rfl (hpk'.trans (by linarith)))
  rw [M.iteratedDeriv_Bb hεβ hεd hεB hr j N k b hb]
  have habs := abs_gridB_le_window D hgi N x
  rw [D.gridB_eq_Wx hgi N x] at habs
  have hfin : (∫ ω, |dbF bF r b j ω| * ‖D.T N (ω - x)‖ ^ 2) / 2 +
        (∫ ω, |dbF bF r b j ω| * ‖D.T N (ω - -x)‖ ^ 2) / 2 ≤ K * (1 + ‖x‖) ^ (-s) * LN ^ r := by
    have e : K * (1 + ‖x‖) ^ (-s) * LN ^ r = K * ((1 + ‖x‖) ^ (-s) * LN ^ r) / 2 +
        K * ((1 + ‖x‖) ^ (-s) * LN ^ r) / 2 := by ring
    rw [e]
    exact add_le_add (div_le_div_of_nonneg_right i1 (by norm_num)) (div_le_div_of_nonneg_right i2 (by norm_num))
  exact habs.trans hfin

/-- **`B^h_0(k; b) ≥ c(1+|k|)^{-2b}`**, uniformly in `b ∈ [β-ε, β+ε]`, on `𝒦_N`, eventually in `N`. -/
theorem B0_lower_unif {ε : ℝ} (hε : 0 ≤ ε) (hεβ : ε ≤ β / 2) (hεd : (d : ℝ) < 2 * (β - ε))
    (hεB : closedBall β ε ⊆ 𝓑) :
    ∃ c > 0, ∀ᶠ N in atTop, ∀ b ∈ closedBall β ε, ∀ k ∈ D.K N,
      c * (1 + ‖freqPt D.L k‖) ^ (-(2 * b)) ≤ D.Bb bF b N 0 k := by
  obtain ⟨c₁, c₂, hc₁, hb0⟩ := M.assD.b0_unif _ hεB (isCompact_closedBall β ε)
  have P := M.model.toGridModelPaper
  have hβ := M.beta_pos
  have hne : ∃ x, D.χ x ≠ 0 := by
    obtain ⟨m, hm⟩ := P.design.chi_hit 0; exact ⟨_, hm⟩
  obtain ⟨cm, hcm, h₀, hh₀, hmass⟩ := windowMass_lower P.design.chi_smooth P.design.chi_compact hne
    (s := 2 * (β + ε)) (by linarith)
  refine ⟨c₁ / 2 * cm, by positivity, ?_⟩
  filter_upwards [P.design.h_tendsto.eventually (ge_mem_nhds hh₀)] with N hN b hb k hk
  have hmN : cm ≤ ∫ η, (1 + ‖η‖) ^ (-(2 * (β + ε))) * ‖D.T N η‖ ^ 2 := by
    have e : (fun η => (1 + ‖η‖) ^ (-(2 * (β + ε))) * ‖D.T N η‖ ^ 2) =
        fun η => (1 + ‖η‖) ^ (-(2 * (β + ε))) * ‖latticeFT D.χ (D.h N) η‖ ^ 2 := by
      funext η; rw [GridDesign.T_eq_latticeFT P.design N]
    rw [e]; exact hmass (D.h N) (P.design.h_pos N) hN
  set x := freqPt D.L k
  have hb' := hb
  rw [mem_closedBall, Real.dist_eq, abs_le] at hb'
  have hb0' : 0 ≤ 2 * b := by linarith
  have hgi : Integrable (bF b 0) := by
    have := M.integrable_dbF hεβ hεd hεB (r := 0) (by norm_num) hb 0
    simpa [dbF] using this
  have hw : Integrable fun η : Freq d => (1 + ‖η‖) ^ (-(2 * (β + ε))) :=
    integrable_bracket (by linarith)
  -- `B_0 ≥ ½ ∫ b_0 |T(ω-k)|²`
  have h1 : (∫ ω, bF b 0 ω * ‖D.T N (ω - x)‖ ^ 2) / 2 ≤ D.Bb bF b N 0 k := by
    simp only [GridDesign.Bb]
    rw [gridB_eq_window D hgi N x, ← integral_div]
    refine integral_mono (integrable_bdd_cont D hgi N x |>.div_const _) ?_ fun ω => ?_
    · have i2 := integrable_bdd_cont D hgi N (-x)
      refine ((integrable_bdd_cont D hgi N x).add i2).div_const 2 |>.congr
        (Eventually.of_forall fun ω => ?_)
      simp only [sub_neg_eq_add, Pi.add_apply]; ring
    · have hbpos : 0 ≤ bF b 0 ω := le_trans (by positivity) (hb0 b hb ω).1
      simp only
      have : 0 ≤ bF b 0 ω * ‖D.T N (ω + x)‖ ^ 2 := by positivity
      nlinarith
  have h2 : c₁ * (1 + ‖x‖) ^ (-(2 * b)) * (∫ η, (1 + ‖η‖) ^ (-(2 * (β + ε))) * ‖D.T N η‖ ^ 2) ≤
      ∫ ω, bF b 0 ω * ‖D.T N (ω - x)‖ ^ 2 := by
    have e : (∫ η, (1 + ‖η‖) ^ (-(2 * (β + ε))) * ‖D.T N η‖ ^ 2) =
        ∫ ω, (1 + ‖ω - x‖) ^ (-(2 * (β + ε))) * ‖D.T N (ω - x)‖ ^ 2 :=
      (integral_sub_right_eq_self (fun η => (1 + ‖η‖) ^ (-(2 * (β + ε))) * ‖D.T N η‖ ^ 2) x).symm
    rw [e, ← integral_const_mul]
    refine integral_mono ((integrable_bdd_cont D (hw.comp_sub_right x) N x).const_mul _)
      (integrable_bdd_cont D hgi N x) fun ω => ?_
    have hp := peetre_rpow_abs x ω (2 * b)
    rw [abs_of_nonneg hb0', norm_sub_rev] at hp
    have hlow := (hb0 b hb ω).1
    have hT : 0 ≤ ‖D.T N (ω - x)‖ ^ 2 := by positivity
    have hpos : 0 < (1 + ‖ω - x‖) ^ (2 * b) := Real.rpow_pos_of_pos (by positivity) _
    have hinv : (1 + ‖ω - x‖) ^ (-(2 * b)) = ((1 + ‖ω - x‖) ^ (2 * b))⁻¹ :=
      Real.rpow_neg (by positivity) _
    have key : (1 + ‖x‖) ^ (-(2 * b)) * (1 + ‖ω - x‖) ^ (-(2 * b)) ≤ (1 + ‖ω‖) ^ (-(2 * b)) := by
      rw [hinv, ← div_eq_mul_inv, div_le_iff₀ hpos]
      linarith [mul_comm ((1 + ‖ω - x‖) ^ (2 * b)) ((1 + ‖ω‖) ^ (-(2 * b)))]
    have hmono : (1 + ‖ω - x‖) ^ (-(2 * (β + ε))) ≤ (1 + ‖ω - x‖) ^ (-(2 * b)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg (ω - x)]) (by linarith)
    simp only
    calc c₁ * (1 + ‖x‖) ^ (-(2 * b)) * ((1 + ‖ω - x‖) ^ (-(2 * (β + ε))) * ‖D.T N (ω - x)‖ ^ 2)
        ≤ c₁ * ((1 + ‖x‖) ^ (-(2 * b)) * (1 + ‖ω - x‖) ^ (-(2 * b))) * ‖D.T N (ω - x)‖ ^ 2 := by
          have : 0 ≤ (1 + ‖x‖) ^ (-(2 * b)) := Real.rpow_nonneg (by positivity) _
          calc _ = c₁ * (1 + ‖x‖) ^ (-(2 * b)) * (1 + ‖ω - x‖) ^ (-(2 * (β + ε))) * ‖D.T N (ω - x)‖ ^ 2 := by ring
            _ ≤ c₁ * (1 + ‖x‖) ^ (-(2 * b)) * (1 + ‖ω - x‖) ^ (-(2 * b)) * ‖D.T N (ω - x)‖ ^ 2 := by gcongr
            _ = _ := by ring
      _ ≤ c₁ * (1 + ‖ω‖) ^ (-(2 * b)) * ‖D.T N (ω - x)‖ ^ 2 := by gcongr
      _ ≤ bF b 0 ω * ‖D.T N (ω - x)‖ ^ 2 := mul_le_mul_of_nonneg_right hlow hT
  have hp1 : 0 ≤ (1 + ‖x‖) ^ (-(2 * b)) := (Real.rpow_pos_of_pos (by positivity) _).le
  calc c₁ / 2 * cm * (1 + ‖x‖) ^ (-(2 * b))
      ≤ c₁ / 2 * (∫ η, (1 + ‖η‖) ^ (-(2 * (β + ε))) * ‖D.T N η‖ ^ 2) * (1 + ‖x‖) ^ (-(2 * b)) := by gcongr
    _ = (c₁ * (1 + ‖x‖) ^ (-(2 * b)) * (∫ η, (1 + ‖η‖) ^ (-(2 * (β + ε))) * ‖D.T N η‖ ^ 2)) / 2 := by ring
    _ ≤ (∫ ω, bF b 0 ω * ‖D.T N (ω - x)‖ ^ 2) / 2 := by gcongr
    _ ≤ D.Bb bF b N 0 k := h1

end GridModelD

end Microergodic
