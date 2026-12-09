import Mathlib
import Microergodic.Theorem4.AssumptionD
import GaussianLean.Lattice.PeetreNonneg

/-!
# The field `env` of `ExtRegressorCore` from Assumption `ass:D`
(paper: proof of Proposition `prop:onestep`, step (e): "By Assumption `ass:D` and the logarithmic
version of Lemma `lem:smooth`, including its commutator estimate applied to `∂_βb_j = {-2log|ω| + ℓ_j}b_j + e_{j,1}`,
we have `v_{∂_βb_j}(k) = -2log|k| B_j(k) + O(…)`"; "Weights: `|λ_N| ≤ λ̄_N`")

* `ContModelD.hasDerivAt_Bb`: `∂_βB_j(k; β) = v_{∂_βb_j}(k)` (differentiation under the integral, with the bound on
  `∂_βb_j` of `ass:D`);
* `locVar_abs_le_bracket_mul`: `|g(ω)| ≤ K(1+|ω|)^{-s}(1+|ω-κ|)` gives `|v_g(κ)| ≤ K I_s (1+|κ|)^{-s}` (Peetre);
* `ContModelD.commutator`: the commutator estimate in the crude form `|v_{∂_βb_j}(κ) + 2log|κ| B_j(κ)| ≤ C(1+|κ|)^{-2β}`
  for `|κ| ≥ K₀`, from `|log|ω| - log|κ|| ≤ |ω-κ|/min(1, K₀)`;
* `ContModelD.lamC_sub_log`: `λ^c_N(k) = 2μ_0 log(R_N/|k|) + O(1)` on `𝒦_N` (with (C1) for `a_j`, `j ≥ 1`);
* `ContModelD.env`: **the field `env`**, `|λ^c_N(k)| ≤ C(1 + |log(|k|/R_N)|)` on `𝒦_N`;
* `ContModelD.diag_lower`: **the field `diag_lower`**, `∑_k λ^c_N(k)² ≥ cR_N^d` (`λ^c_N ≥ 1` on `{|k| < tR_N}`,
  counted by `card_annulus_lower`).
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean Finset Metric
open scoped Real Topology

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d J : ℕ}

/-! ### Peetre with an extra linear weight -/

theorem locVar_abs_le_bracket_mul {A : Freq d → ℂ} (hA : RapidDecay A) (hAc : Continuous A)
    {g : Freq d → ℝ} (_hgm : AEStronglyMeasurable g) {K s : ℝ} (hs : 0 ≤ s) (hK : 0 ≤ K) (κ : Freq d)
    (hg : ∀ ω, |g ω| ≤ K * (1 + ‖ω‖) ^ (-s) * (1 + ‖ω - κ‖)) :
    |locVar g A κ| ≤ K * (∫ η : Freq d, (1 + ‖η‖) ^ (s + 1) * ‖A η‖ ^ 2) * (1 + ‖κ‖) ^ (-s) := by
  set I := ∫ η : Freq d, (1 + ‖η‖) ^ (s + 1) * ‖A η‖ ^ 2
  have hint : Integrable fun ω : Freq d => (1 + ‖ω - κ‖) ^ (s + 1) * ‖A (ω - κ)‖ ^ 2 :=
    (integrable_weight_normSq hA hAc (s + 1)).comp_sub_right κ
  have hpt : ∀ ω, |g ω * ‖A (ω - κ)‖ ^ 2| ≤
      K * (1 + ‖κ‖) ^ (-s) * ((1 + ‖ω - κ‖) ^ (s + 1) * ‖A (ω - κ)‖ ^ 2) := by
    intro ω
    have hp := GaussianLean.peetre_rpow ω κ hs
    have h1 : 0 < 1 + ‖ω - κ‖ := by positivity
    have e : (1 + ‖ω - κ‖) ^ (s + 1) = (1 + ‖ω - κ‖) ^ s * (1 + ‖ω - κ‖) := by
      rw [Real.rpow_add h1, Real.rpow_one]
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖A (ω - κ)‖), e]
    have hW := sq_nonneg ‖A (ω - κ)‖
    calc |g ω| * ‖A (ω - κ)‖ ^ 2 ≤ K * (1 + ‖ω‖) ^ (-s) * (1 + ‖ω - κ‖) * ‖A (ω - κ)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hg ω) hW
      _ ≤ K * ((1 + ‖ω - κ‖) ^ s * (1 + ‖κ‖) ^ (-s)) * (1 + ‖ω - κ‖) * ‖A (ω - κ)‖ ^ 2 := by
          gcongr
      _ = _ := by ring
  unfold locVar
  calc |∫ ω, g ω * ‖A (ω - κ)‖ ^ 2| ≤ ∫ ω, |g ω * ‖A (ω - κ)‖ ^ 2| := abs_integral_le_integral_abs
    _ ≤ ∫ ω, K * (1 + ‖κ‖) ^ (-s) * ((1 + ‖ω - κ‖) ^ (s + 1) * ‖A (ω - κ)‖ ^ 2) :=
        integral_mono_of_nonneg (Eventually.of_forall fun ω => abs_nonneg _) (hint.const_mul _)
          (Eventually.of_forall hpt)
    _ = K * (1 + ‖κ‖) ^ (-s) * I := by
        rw [integral_const_mul]
        congr 1
        exact integral_sub_right_eq_self (fun η => (1 + ‖η‖) ^ (s + 1) * ‖A η‖ ^ 2) κ
    _ = _ := by ring

/-! ### Elementary bounds -/

/-- `|log x - log y| ≤ |x - y|/m` for `x, y ≥ m > 0`. -/
lemma abs_log_sub_log_le {x y m : ℝ} (hm : 0 < m) (hx : m ≤ x) (hy : m ≤ y) :
    |Real.log x - Real.log y| ≤ |x - y| / m := by
  have hx0 : 0 < x := lt_of_lt_of_le hm hx
  have hy0 : 0 < y := lt_of_lt_of_le hm hy
  have key : ∀ a b : ℝ, m ≤ a → m ≤ b → b ≤ a → Real.log a - Real.log b ≤ (a - b) / m := by
    intro a b ha hb hab
    have ha0 : 0 < a := lt_of_lt_of_le hm ha
    have hb0 : 0 < b := lt_of_lt_of_le hm hb
    rw [← Real.log_div ha0.ne' hb0.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [div_sub_one hb0.ne']
    exact div_le_div_of_nonneg_left (by linarith) hm hb
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (by linarith [Real.log_le_log hy0 h]), abs_of_nonneg (by linarith)]
    exact key x y hx hy h
  · rw [abs_of_nonpos (by linarith [Real.log_le_log hx0 h]), abs_of_nonpos (by linarith)]
    have := key y x hy hx h
    linarith [show -(x - y) / m = (y - x) / m by ring]

/-- `|log x| ≤ |log K₀| + x^γ/γ` for `x ≥ K₀ > 0`, `γ > 0`. -/
lemma abs_log_le_of_ge {x K₀ γ : ℝ} (hK : 0 < K₀) (hx : K₀ ≤ x) (hγ : 0 < γ) :
    |Real.log x| ≤ |Real.log K₀| + x ^ γ / γ := by
  have hx0 : 0 < x := lt_of_lt_of_le hK hx
  have hp : 0 ≤ x ^ γ / γ := by positivity
  rcases le_or_gt 1 x with h | h
  · rw [abs_of_nonneg (Real.log_nonneg h)]
    linarith [Real.log_le_rpow_div hx0.le hγ, abs_nonneg (Real.log K₀)]
  · rw [abs_of_neg (Real.log_neg hx0 h)]
    have := Real.log_le_log hK hx
    linarith [neg_abs_le (Real.log K₀)]

/-- `|log x| x^{-γ} ≤ |log K₀| K₀^{-γ} + 1/γ` for `x ≥ K₀ > 0`, `γ > 0`. -/
lemma abs_log_mul_rpow_le {x K₀ γ : ℝ} (hK : 0 < K₀) (hx : K₀ ≤ x) (hγ : 0 < γ) :
    |Real.log x| * x ^ (-γ) ≤ |Real.log K₀| * K₀ ^ (-γ) + 1 / γ := by
  have hx0 : 0 < x := lt_of_lt_of_le hK hx
  have h1 := abs_log_le_of_ge hK hx hγ
  have hp : 0 < x ^ (-γ) := Real.rpow_pos_of_pos hx0 _
  have h2 : x ^ (-γ) ≤ K₀ ^ (-γ) := Real.rpow_le_rpow_of_nonpos hK hx (by linarith)
  have h3 : x ^ γ * x ^ (-γ) = 1 := by rw [← Real.rpow_add hx0]; simp
  calc |Real.log x| * x ^ (-γ) ≤ (|Real.log K₀| + x ^ γ / γ) * x ^ (-γ) := mul_le_mul_of_nonneg_right h1 hp.le
    _ = |Real.log K₀| * x ^ (-γ) + 1 / γ := by
        rw [add_mul, div_mul_eq_mul_div, h3]
    _ ≤ _ := by gcongr

/-- `(1 + log x)x^{-2} ≤ 1` for `x ≥ 1`. -/
lemma one_add_log_mul_le {x : ℝ} (hx : 1 ≤ x) : (1 + Real.log x) * x ^ (-(2 : ℝ)) ≤ 1 := by
  have hx0 : 0 < x := by linarith
  have h1 : 1 + Real.log x ≤ x := by linarith [Real.log_le_sub_one_of_pos hx0]
  have h2 : x ^ (-(2 : ℝ)) = (x ^ 2)⁻¹ := by rw [Real.rpow_neg hx0.le]; norm_cast
  rw [h2, ← div_eq_mul_inv, div_le_one (by positivity)]
  nlinarith

namespace ContModelD

variable {D : ContDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ}
  {𝓑 : Set ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : ContModelD D f μ bF eF ℓ 𝓑 β γ γR)
include M

lemma exists_closedBall : ∃ ε > 0, closedBall β ε ⊆ 𝓑 := by
  obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 M.assD.isOpen β M.assD.mem
  exact ⟨ε / 2, by positivity, (closedBall_subset_ball (by linarith)).trans h⟩
lemma hasDerivAt_b {b : ℝ} (hb : b ∈ 𝓑) (j : Fin (J + 1)) (ω : Freq d) :
    HasDerivAt (fun b => bF b j ω) (deriv (fun b => bF b j ω) b) b :=
  (((M.assD.smooth j ω).differentiableOn (by norm_num)) b hb).differentiableAt
    (M.assD.isOpen.mem_nhds hb) |>.hasDerivAt
/-- `ω ↦ ∂_βb_j(ω; β)` is measurable (a limit of difference quotients). -/
lemma measurable_deriv_b (j : Fin (J + 1)) : Measurable fun ω => deriv (fun b => bF b j ω) β := by
  obtain ⟨ε, hε, hB⟩ := M.exists_closedBall
  set t : ℕ → ℝ := fun n => ε / (n + 2)
  have ht0 : ∀ n, 0 < t n := fun n => by positivity
  have htB : ∀ n, β + t n ∈ 𝓑 := fun n => hB (by
    rw [mem_closedBall, Real.dist_eq, add_sub_cancel_left, abs_of_pos (ht0 n)]
    exact div_le_self hε.le (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]))
  have htt : Tendsto t atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall ht0⟩
    have : Tendsto (fun n : ℕ => ((n : ℝ) + 2)) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simpa [t] using (tendsto_const_nhds (x := ε)).div_atTop this
  refine measurable_of_tendsto_metrizable (f := fun n ω => (t n)⁻¹ • (bF (β + t n) j ω - bF β j ω))
    (fun n => ?_) (tendsto_pi_nhds.2 fun ω => ?_)
  · exact (((M.assD.basis _ (htB n)).meas j).sub ((M.assD.basis _ M.assD.mem).meas j)).const_smul (t n)⁻¹
  · exact (M.hasDerivAt_b M.assD.mem j ω).tendsto_slope_zero_right.comp htt
lemma integrable_W (κ : Freq d) : Integrable fun ω : Freq d => ‖D.A (ω - κ)‖ ^ 2 := by
  have := (integrable_weight_normSq M.model.A_rapid M.model.A_cont 0).comp_sub_right κ
  simpa using this
lemma b_true (j : Fin (J + 1)) (ω : Freq d) : bF β j ω = D.b j ω := by rw [M.compat]
/-- **`∂_βB_j(k; β) = v_{∂_βb_j}(k)`** (differentiation under the integral sign). -/
theorem hasDerivAt_Bb (j : Fin (J + 1)) (κ : Freq d) :
    HasDerivAt (fun b => locVar (bF b j) D.A κ)
      (locVar (fun ω => deriv (fun b => bF b j ω) β) D.A κ) β := by
  obtain ⟨ε, hε, hB⟩ := M.exists_closedBall
  obtain ⟨C, hC⟩ := M.assD.deriv_bdd (closedBall β ε) hB (isCompact_closedBall β ε)
  have hW := M.integrable_W κ
  have hWm : AEStronglyMeasurable (fun ω : Freq d => ‖D.A (ω - κ)‖ ^ 2) volume := hW.aestronglyMeasurable
  obtain ⟨Mb, hMb⟩ := (M.assD.basis β M.assD.mem).bdd
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := β)
    (F := fun b ω => bF b j ω * ‖D.A (ω - κ)‖ ^ 2)
    (F' := fun b ω => deriv (fun b => bF b j ω) b * ‖D.A (ω - κ)‖ ^ 2)
    (bound := fun ω => C * ‖D.A (ω - κ)‖ ^ 2) (s := ball β ε) (ball_mem_nhds β hε)
    ?_ ?_ ?_ ?_ (hW.const_mul C) ?_
  · exact h.2
  · filter_upwards [M.assD.isOpen.mem_nhds M.assD.mem] with x hx
    exact ((M.assD.basis x hx).meas j).aestronglyMeasurable.mul hWm
  · exact hW.bdd_mul (c := Mb) ((M.assD.basis β M.assD.mem).meas j).aestronglyMeasurable
      (Eventually.of_forall fun ω => (by rw [Real.norm_eq_abs]; exact hMb j ω : ‖bF β j ω‖ ≤ Mb))
  · exact (M.measurable_deriv_b j).aestronglyMeasurable.mul hWm
  · refine Eventually.of_forall fun ω x hx => ?_
    have h1 := hC 1 (by norm_num) x (ball_subset_closedBall hx) j ω
    rw [iteratedDeriv_one] at h1
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖D.A (ω - κ)‖)]
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  · refine Eventually.of_forall fun ω x hx => ?_
    exact (M.hasDerivAt_b (hB (ball_subset_closedBall hx)) j ω).mul_const _
/-- `∂_βB_j(k; β)` (`dBb`) is `v_{∂_βb_j}(k)`. -/
theorem dBb_eq (j : Fin (J + 1)) (k : Fin d → ℤ) :
    D.dBb bF β j k = locVar (fun ω => deriv (fun b => bF b j ω) β) D.A (freqPt D.L k) :=
  (M.hasDerivAt_Bb j (freqPt D.L k)).deriv
/-- **The pointwise commutator bound**: for `|κ| ≥ K₀`,
`|∂_βb_j(ω) + 2log|κ| b_j(ω)| ≤ K(1+|ω|)^{-2β}(1+|ω-κ|)`. -/
theorem commutator_pt (j : Fin (J + 1)) : ∃ K ≥ 0, ∀ κ : Freq d, D.K₀ ≤ ‖κ‖ → ∀ ω,
    |deriv (fun b => bF b j ω) β + 2 * Real.log ‖κ‖ * bF β j ω| ≤
      K * (1 + ‖ω‖) ^ (-(2 * β)) * (1 + ‖ω - κ‖) := by
  have M0 := M.model
  have hβ0 : 0 ≤ β := M0.beta_pos.le
  have hK0 := M0.K0_pos
  obtain ⟨Kb, hKb⟩ := M0.basis.abs_b_le hβ0 M0.gamma_nonneg M0.gammaR_pos.le
  obtain ⟨Mb, hMb⟩ := M0.basis.bdd
  have hsing : ({β} : Set ℝ) ⊆ 𝓑 := Set.singleton_subset_iff.2 M.assD.mem
  obtain ⟨Cd, hCd⟩ := M.assD.deriv_bdd {β} hsing isCompact_singleton
  obtain ⟨Cl, hCl⟩ := M.assD.ell_unif {β} hsing isCompact_singleton
  obtain ⟨Ce, hCe⟩ := M.assD.log_deriv {β} hsing isCompact_singleton
  set m₀ := min 1 D.K₀
  have hm₀ : 0 < m₀ := lt_min one_pos hK0
  set c2 : ℝ := 2 ^ (2 * β)
  have hc2 : 0 < c2 := by positivity
  refine ⟨|Ce| * c2 + (2 / m₀ + |Cl|) * |Kb| + (|Cd| + 2 * (|Real.log D.K₀| + 2) * |Mb|) * c2,
    by positivity, fun κ hκ ω => ?_⟩
  set x := ‖ω‖
  set δ := ‖ω - κ‖
  have hδ : 0 ≤ δ := norm_nonneg _
  have hbr : 0 < (1 + x) ^ (-(2 * β)) := Real.rpow_pos_of_pos (by positivity) _
  have hd : |deriv (fun b => bF b j ω) β| ≤ |Cd| := by
    have := hCd 1 (by norm_num) β rfl j ω
    rw [iteratedDeriv_one] at this; exact this.trans (le_abs_self _)
  have hb : |bF β j ω| ≤ Kb * (1 + x) ^ (-(2 * β)) := by rw [M.b_true]; exact hKb j ω
  have hbM : |bF β j ω| ≤ |Mb| := by rw [M.b_true]; exact (hMb j ω).trans (le_abs_self _)
  have hKbn : 0 ≤ Kb := by
    have := (abs_nonneg _).trans hb
    exact nonneg_of_mul_nonneg_left this hbr
  -- the target is at least each of the three pieces
  set P := (1 + x) ^ (-(2 * β)) * (1 + δ)
  have hP : 0 ≤ P := by positivity
  have hPge : (1 + x) ^ (-(2 * β)) ≤ P := le_mul_of_one_le_right hbr.le (by linarith)
  rw [show (|Ce| * c2 + (2 / m₀ + |Cl|) * |Kb| + (|Cd| + 2 * (|Real.log D.K₀| + 2) * |Mb|) * c2) *
      (1 + x) ^ (-(2 * β)) * (1 + δ) = (|Ce| * c2 + (2 / m₀ + |Cl|) * |Kb| +
      (|Cd| + 2 * (|Real.log D.K₀| + 2) * |Mb|) * c2) * P by simp only [P]; ring]
  rcases le_or_gt 1 x with hx | hx
  · -- `|ω| ≥ 1`
    have hω0 : ω ≠ 0 := fun h => by simp [x, h] at hx; linarith
    have hx0 : 0 < x := by linarith
    set y := ‖ω‖⁻¹ • ω
    have hy : y ∈ sphere (0 : Freq d) 1 := by
      rw [mem_sphere_zero_iff_norm]; exact norm_smul_inv_norm hω0
    have hl : |ℓ β j y| ≤ |Cl| := by
      have := hCl β rfl j 0 (by norm_num) y hy
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
      have hy1 : ‖y‖ = 1 := by simpa using hy
      rw [hy1, inv_one, one_smul] at this
      exact this.trans (le_abs_self _)
    have he : |ejOne bF ℓ β j ω| ≤ |Ce| * c2 * (1 + x) ^ (-(2 * β)) := by
      have h1 := hCe β rfl j 0 (by norm_num) ω hx
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
      have e1 : x ^ (-(2 * β + γ j) - 2 - ((0 : ℕ) : ℝ)) =
          x ^ (-(2 * β)) * x ^ (-γ j) * x ^ (-(2 : ℝ)) := by
        rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; congr 1; push_cast; ring
      have h2 : x ^ (-γ j) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith [M0.gamma_nonneg j])
      have h3 := one_add_log_mul_le hx
      have h4 := rpow_norm_le_bracket hβ0 hx
      have hl0 : 0 ≤ 1 + Real.log x := by linarith [Real.log_nonneg hx]
      have hxp : 0 < x ^ (-(2 * β)) := Real.rpow_pos_of_pos hx0 _
      have hQ : 0 ≤ x ^ (-(2 * β + γ j) - 2 - ((0 : ℕ) : ℝ)) * (1 + Real.log x) :=
        mul_nonneg (Real.rpow_nonneg hx0.le _) hl0
      have hx2 : 0 ≤ x ^ (-(2 : ℝ)) := Real.rpow_nonneg hx0.le _
      have hγp : 0 ≤ x ^ (-γ j) := Real.rpow_nonneg hx0.le _
      calc |ejOne bF ℓ β j ω| ≤ Ce * x ^ (-(2 * β + γ j) - 2 - ((0 : ℕ) : ℝ)) * (1 + Real.log x) := h1
        _ = Ce * (x ^ (-(2 * β + γ j) - 2 - ((0 : ℕ) : ℝ)) * (1 + Real.log x)) := by ring
        _ ≤ |Ce| * (x ^ (-(2 * β + γ j) - 2 - ((0 : ℕ) : ℝ)) * (1 + Real.log x)) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) hQ
        _ = |Ce| * (x ^ (-(2 * β)) * x ^ (-γ j) * ((1 + Real.log x) * x ^ (-(2 : ℝ)))) := by
            rw [e1]; ring
        _ ≤ |Ce| * (x ^ (-(2 * β)) * 1 * 1) := by
            gcongr
        _ ≤ |Ce| * (c2 * (1 + x) ^ (-(2 * β))) := by rw [mul_one, mul_one]; gcongr
        _ = _ := by ring
    have hlog : |Real.log ‖κ‖ - Real.log x| ≤ δ / m₀ := by
      refine (abs_log_sub_log_le hm₀ (min_le_right _ _ |>.trans hκ) (min_le_left _ _ |>.trans hx)).trans ?_
      gcongr
      rw [abs_sub_comm]; simpa [x, δ] using abs_norm_sub_norm_le ω κ
    have edec : deriv (fun b => bF b j ω) β + 2 * Real.log ‖κ‖ * bF β j ω =
        ejOne bF ℓ β j ω + (2 * (Real.log ‖κ‖ - Real.log x) + ℓ β j y) * bF β j ω := by
      simp only [ejOne, y, x]; ring
    rw [edec]
    calc |ejOne bF ℓ β j ω + (2 * (Real.log ‖κ‖ - Real.log x) + ℓ β j y) * bF β j ω|
        ≤ |ejOne bF ℓ β j ω| + (2 * |Real.log ‖κ‖ - Real.log x| + |ℓ β j y|) * |bF β j ω| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul]
          gcongr
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_two]
      _ ≤ |Ce| * c2 * (1 + x) ^ (-(2 * β)) + (2 * (δ / m₀) + |Cl|) * (Kb * (1 + x) ^ (-(2 * β))) := by
          gcongr
      _ ≤ |Ce| * c2 * P + (2 / m₀ + |Cl|) * |Kb| * P := by
          rw [abs_of_nonneg hKbn]
          have h1 : |Ce| * c2 * (1 + x) ^ (-(2 * β)) ≤ |Ce| * c2 * P := by gcongr
          have h2 : (2 * (δ / m₀) + |Cl|) * (Kb * (1 + x) ^ (-(2 * β))) ≤ (2 / m₀ + |Cl|) * Kb * P := by
            simp only [P]
            have : 2 * (δ / m₀) + |Cl| ≤ (2 / m₀ + |Cl|) * (1 + δ) := by
              have : 0 ≤ |Cl| * δ := by positivity
              have e : 2 * (δ / m₀) = 2 / m₀ * δ := by ring
              nlinarith [div_pos two_pos hm₀]
            calc (2 * (δ / m₀) + |Cl|) * (Kb * (1 + x) ^ (-(2 * β)))
                ≤ ((2 / m₀ + |Cl|) * (1 + δ)) * (Kb * (1 + x) ^ (-(2 * β))) := by gcongr
              _ = _ := by ring
          linarith
      _ ≤ _ := by
          have : 0 ≤ (|Cd| + 2 * (|Real.log D.K₀| + 2) * |Mb|) * c2 * P := by positivity
          rw [add_mul, add_mul]; linarith
  · -- `|ω| < 1`
    have hlk : |Real.log ‖κ‖| ≤ |Real.log D.K₀| + 1 + δ := by
      have hκ0 : 0 < ‖κ‖ := lt_of_lt_of_le hK0 hκ
      rcases le_or_gt 1 ‖κ‖ with h1 | h1
      · rw [abs_of_nonneg (Real.log_nonneg h1)]
        have : ‖κ‖ ≤ x + δ := by
          have := norm_sub_le ω (ω - κ); simp at this; simpa [x, δ] using this
        linarith [Real.log_le_sub_one_of_pos hκ0, abs_nonneg (Real.log D.K₀)]
      · rw [abs_of_neg (Real.log_neg hκ0 h1)]
        linarith [Real.log_le_log hK0 hκ, neg_abs_le (Real.log D.K₀)]
    have h1 := one_le_bracket hβ0 hx.le
    have hP1 : 1 + δ ≤ c2 * P := by
      simp only [P]
      calc 1 + δ = 1 * (1 + δ) := (one_mul _).symm
        _ ≤ (c2 * (1 + x) ^ (-(2 * β))) * (1 + δ) := by gcongr
        _ = _ := by ring
    calc |deriv (fun b => bF b j ω) β + 2 * Real.log ‖κ‖ * bF β j ω|
        ≤ |Cd| + 2 * (|Real.log D.K₀| + 1 + δ) * |Mb| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_two]
          gcongr
      _ ≤ (|Cd| + 2 * (|Real.log D.K₀| + 2) * |Mb|) * (1 + δ) := by
          have key : (|Cd| + 2 * (|Real.log D.K₀| + 2) * |Mb|) * (1 + δ) -
              (|Cd| + 2 * (|Real.log D.K₀| + 1 + δ) * |Mb|) =
              |Cd| * δ + 2 * |Mb| + 2 * (|Real.log D.K₀| + 1) * |Mb| * δ := by ring
          have : 0 ≤ |Cd| * δ + 2 * |Mb| + 2 * (|Real.log D.K₀| + 1) * |Mb| * δ := by positivity
          linarith
      _ ≤ (|Cd| + 2 * (|Real.log D.K₀| + 2) * |Mb|) * (c2 * P) := by gcongr
      _ ≤ _ := by
          have : 0 ≤ |Ce| * c2 * P := by positivity
          have : 0 ≤ (2 / m₀ + |Cl|) * |Kb| * P := by positivity
          rw [add_mul, add_mul]; linarith
/-- `v_{∂_βb_j + 2log|κ| b_j}(κ) = ∂_βB_j(κ) + 2log|κ| B_j(κ)`. -/
lemma locVar_g_eq (j : Fin (J + 1)) (k : Fin d → ℤ) :
    locVar (fun ω => deriv (fun b => bF b j ω) β + 2 * Real.log ‖freqPt D.L k‖ * bF β j ω) D.A (freqPt D.L k) =
      D.dBb bF β j k + 2 * Real.log ‖freqPt D.L k‖ * D.Bb bF β j k := by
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
  have e : (fun ω => (deriv (fun b => bF b j ω) β + 2 * Real.log ‖freqPt D.L k‖ * bF β j ω) *
      ‖D.A (ω - freqPt D.L k)‖ ^ 2) = fun ω => deriv (fun b => bF b j ω) β * ‖D.A (ω - freqPt D.L k)‖ ^ 2 +
      2 * Real.log ‖freqPt D.L k‖ * (bF β j ω * ‖D.A (ω - freqPt D.L k)‖ ^ 2) := by
    funext ω; ring
  rw [e, integral_add i1 (i2.const_mul _), integral_const_mul]
/-- **The centered regressor**: `λ^c_N(k) = 2μ_0 log(R_N/|k|) + O(1)` on `𝒦_N` (step (e): "`λ(k) = -μ_0{2log|k| -
ℓ_0(k/|k|)} + O(|k|^{-δ_*}log|k|)`", in the crude form needed for `env` and `diag_lower`). -/
theorem lamC_sub_log : ∃ A ≥ 0, ∀ N, ∀ k ∈ D.K N,
    |D.lamC bF β μ N k - 2 * μ 0 * (Real.log (D.R N) - Real.log ‖freqPt D.L k‖)| ≤ A := by
  have M0 := M.model
  choose K hK0 hK using M.commutator_pt
  set I := ∫ η : Freq d, (1 + ‖η‖) ^ (2 * β + 1) * ‖D.A η‖ ^ 2
  have hI : 0 ≤ I := integral_nonneg fun η => by positivity
  obtain ⟨c, hc, hB0⟩ := M0.B0_lower
  obtain ⟨C1, hC1⟩ := M0.C1_K (M0.smoothingFacts (M0.gradFact (M0.basisRegular M.assC2)))
  have hγpos : ∀ i : Fin J, 0 < γ i.succ := fun i => by
    rw [← M0.gamma_zero]; exact M0.gamma_mono (Fin.succ_pos i)
  set A1 := ∑ j, |μ j| * (K j * I / c)
  set A2 := ∑ i : Fin J, 2 * |μ i.succ| * (|C1| * (|Real.log D.K₀| * D.K₀ ^ (-γ i.succ) + 1 / γ i.succ))
  have hA1 : 0 ≤ A1 := Finset.sum_nonneg fun j _ =>
    mul_nonneg (abs_nonneg _) (div_nonneg (mul_nonneg (hK0 j) hI) hc.le)
  have hA2 : 0 ≤ A2 := Finset.sum_nonneg fun i _ =>
    mul_nonneg (by positivity) (mul_nonneg (abs_nonneg _) (add_nonneg (mul_nonneg (abs_nonneg _)
      (Real.rpow_nonneg M0.K0_pos.le _)) (one_div_nonneg.2 (hγpos i).le)))
  refine ⟨A1 + A2, add_nonneg hA1 hA2, fun N k hk => ?_⟩
  set κ := freqPt D.L k
  have hκ : D.K₀ ≤ ‖κ‖ := M0.mem_K hk
  have hκ0 : 0 < ‖κ‖ := lt_of_lt_of_le M0.K0_pos hκ
  have hR := M0.R_pos N
  set Lκ := Real.log ‖κ‖
  set B0 := D.Bb bF β 0 k
  have hB0e : B0 = locVar (D.b 0) D.A κ := by simp only [B0]; rw [M.Bb_true]; rfl
  have hbr : 0 < (1 + ‖κ‖) ^ (-(2 * β)) := Real.rpow_pos_of_pos (by positivity) _
  have hB0pos : 0 < B0 := by rw [hB0e]; exact lt_of_lt_of_le (mul_pos hc hbr) (hB0 κ)
  set v : Fin (J + 1) → ℝ := fun j =>
    locVar (fun ω => deriv (fun b => bF b j ω) β + 2 * Lκ * bF β j ω) D.A κ
  -- the bound on `v_j/B_0`
  have hv : ∀ j, |v j / B0| ≤ K j * I / c := by
    intro j
    have hgm : AEStronglyMeasurable (fun ω => deriv (fun b => bF b j ω) β + 2 * Lκ * bF β j ω) volume :=
      ((M.measurable_deriv_b j).add (((M.assD.basis β M.assD.mem).meas j).const_mul _)).aestronglyMeasurable
    have h1 := locVar_abs_le_bracket_mul M0.A_rapid M0.A_cont hgm (by linarith [M0.beta_pos]) (hK0 j) κ
      (hK j κ hκ)
    rw [abs_div, abs_of_pos hB0pos, div_le_iff₀ hB0pos]
    calc |v j| ≤ K j * I * (1 + ‖κ‖) ^ (-(2 * β)) := h1
      _ = K j * I / c * (c * (1 + ‖κ‖) ^ (-(2 * β))) := by field_simp
      _ ≤ K j * I / c * B0 := by
          gcongr
          · exact div_nonneg (mul_nonneg (hK0 j) hI) hc.le
          · rw [hB0e]; exact hB0 κ
  -- the algebra
  have hlin : ∀ j, D.dBb bF β j k = v j - 2 * Lκ * D.Bb bF β j k := fun j => by
    have := M.locVar_g_eq j k; simp only [v]; linarith
  have ha0 : D.a k 0 = 1 := by
    simp only [ContDesign.a]; rw [← M.Bb_true 0 k]; exact div_self hB0pos.ne'
  have e1 : D.lamC bF β μ N k = ∑ j, μ j * v j / B0 - 2 * Lκ * ∑ i : Fin J, μ i.succ * D.a k i.succ +
      2 * μ 0 * (Real.log (D.R N) - Lκ) := by
    unfold ContDesign.lamC
    have e2 : ∀ j, μ j * D.dBb bF β j k / D.Bb bF β 0 k = μ j * v j / B0 - 2 * Lκ * (μ j * D.a k j) := by
      intro j
      rw [hlin j]
      simp only [ContDesign.a]
      rw [← M.Bb_true j k, ← M.Bb_true 0 k]
      change μ j * (v j - 2 * Lκ * D.Bb bF β j k) / B0 = μ j * v j / B0 - 2 * Lκ * (μ j * (D.Bb bF β j k / B0))
      have := hB0pos.ne'
      field_simp
    simp_rw [e2]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Fin.sum_univ_succ (f := fun j => μ j * D.a k j), ha0]
    ring
  rw [e1]
  have hS1 : |∑ j, μ j * v j / B0| ≤ A1 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [mul_div_assoc, abs_mul]
    exact mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)
  have hS2 : |2 * Lκ * ∑ i : Fin J, μ i.succ * D.a k i.succ| ≤ A2 := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have ha := hC1 N k hk i.succ
    have hl := abs_log_mul_rpow_le M0.K0_pos hκ (hγpos i)
    rw [show 2 * Lκ * (μ i.succ * D.a k i.succ) = 2 * μ i.succ * (Lκ * D.a k i.succ) by ring, abs_mul,
      abs_mul 2 (μ i.succ), abs_two]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [abs_mul]
    calc |Lκ| * |D.a k i.succ| ≤ |Lκ| * (|C1| * ‖κ‖ ^ (-γ i.succ)) :=
          mul_le_mul_of_nonneg_left (ha.trans (mul_le_mul_of_nonneg_right (le_abs_self _)
            (Real.rpow_nonneg hκ0.le _))) (abs_nonneg _)
      _ = |C1| * (|Lκ| * ‖κ‖ ^ (-γ i.succ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (abs_nonneg _)
  calc |∑ j, μ j * v j / B0 - 2 * Lκ * ∑ i : Fin J, μ i.succ * D.a k i.succ +
        2 * μ 0 * (Real.log (D.R N) - Lκ) - 2 * μ 0 * (Real.log (D.R N) - Lκ)|
      = |∑ j, μ j * v j / B0 - 2 * Lκ * ∑ i : Fin J, μ i.succ * D.a k i.succ| := by
        congr 1; ring
    _ ≤ |∑ j, μ j * v j / B0| + |2 * Lκ * ∑ i : Fin J, μ i.succ * D.a k i.succ| := abs_sub _ _
    _ ≤ A1 + A2 := add_le_add hS1 hS2
/-- **The field `env` of `ExtRegressorCore`**: `|λ^c_N(k)| ≤ C(1 + |log(|k|/R_N)|)` on `𝒦_N`. -/
theorem env : ∃ C, ∀ N, ∀ k ∈ D.K N, |D.lamC bF β μ N k| ≤ C * D.logEnv N k := by
  obtain ⟨A, hA0, hA⟩ := M.lamC_sub_log
  refine ⟨A + 2 * |μ 0|, fun N k hk => ?_⟩
  have hκ0 : 0 < ‖freqPt D.L k‖ := lt_of_lt_of_le M.model.K0_pos (M.model.mem_K hk)
  have hR := M.model.R_pos N
  have hS3 : |2 * μ 0 * (Real.log (D.R N) - Real.log ‖freqPt D.L k‖)| =
      2 * |μ 0| * |Real.log (‖freqPt D.L k‖ / D.R N)| := by
    rw [Real.log_div hκ0.ne' hR.ne', abs_mul, abs_mul, abs_two, ← abs_neg (Real.log ‖freqPt D.L k‖ - _)]
    ring_nf
  have hlog := abs_nonneg (Real.log (‖freqPt D.L k‖ / D.R N))
  have henv : D.logEnv N k = 1 + |Real.log (‖freqPt D.L k‖ / D.R N)| := rfl
  rw [henv]
  have h1 := hA N k hk
  calc |D.lamC bF β μ N k| ≤ |D.lamC bF β μ N k - 2 * μ 0 * (Real.log (D.R N) - Real.log ‖freqPt D.L k‖)| +
        |2 * μ 0 * (Real.log (D.R N) - Real.log ‖freqPt D.L k‖)| := by
        have := abs_add_le (D.lamC bF β μ N k - 2 * μ 0 * (Real.log (D.R N) - Real.log ‖freqPt D.L k‖))
          (2 * μ 0 * (Real.log (D.R N) - Real.log ‖freqPt D.L k‖))
        rwa [sub_add_cancel] at this
    _ ≤ A + 2 * |μ 0| * |Real.log (‖freqPt D.L k‖ / D.R N)| := by rw [hS3]; gcongr
    _ ≤ (A + 2 * |μ 0|) * (1 + |Real.log (‖freqPt D.L k‖ / D.R N)|) := by
        have : 0 ≤ A * |Real.log (‖freqPt D.L k‖ / D.R N)| := by positivity
        have : 0 ≤ 2 * |μ 0| := by positivity
        nlinarith
/-- **The field `diag_lower` of `ExtRegressorCore`**: `D^e_{N,ββ} = ∑_k λ^c_N(k)² ≥ cR_N^d` (`λ^c_N ≥ 1` on
`{|k| < tR_N}`, `t = e^{-(A+1)/(2μ_0)}`, which has `≥ cR_N^d` points). -/
theorem diag_lower : ∃ c > 0, ∀ᶠ N in atTop, c * D.R N ^ d ≤ ∑ k ∈ D.K N, D.lamC bF β μ N k ^ 2 := by
  classical
  have M0 := M.model
  obtain ⟨A, hA0, hA⟩ := M.lamC_sub_log
  have hμ0 : 0 < μ 0 := M0.density.mu0_pos
  set t := Real.exp (-((A + 1) / (2 * μ 0)))
  have ht0 : 0 < t := Real.exp_pos _
  have ht1 : t ≤ 1 := Real.exp_le_one_iff.2 (by
    have : 0 ≤ (A + 1) / (2 * μ 0) := by positivity
    linarith)
  obtain ⟨c, hc, hN⟩ := card_annulus_lower M0.d_pos M0.L_pos M0.K0_pos M0.R_pos M0.R_tendsto
    (a := 0) (b := t) le_rfl ht0 ht1
  refine ⟨c, hc, hN.mono fun N hcard => hcard.trans ?_⟩
  set F := (D.K N).filter fun k => 0 * D.R N < ‖freqPt D.L k‖ ∧ ‖freqPt D.L k‖ < t * D.R N
  have hR := M0.R_pos N
  have hone : ∀ k ∈ F, 1 ≤ D.lamC bF β μ N k ^ 2 := by
    intro k hk
    obtain ⟨hkK, -, hlt⟩ := Finset.mem_filter.1 hk
    have hκ0 : 0 < ‖freqPt D.L k‖ := lt_of_lt_of_le M0.K0_pos (M0.mem_K hkK)
    have hlog : (A + 1) / (2 * μ 0) < Real.log (D.R N) - Real.log ‖freqPt D.L k‖ := by
      have h0 : ‖freqPt D.L k‖ / D.R N < t := (div_lt_iff₀ hR).2 hlt
      have hl := Real.log_lt_log (div_pos hκ0 hR) h0
      rw [Real.log_exp, Real.log_div hκ0.ne' hR.ne'] at hl
      linarith
    have h2 : 2 * μ 0 * ((A + 1) / (2 * μ 0)) = A + 1 := by field_simp
    have h3 : A + 1 < 2 * μ 0 * (Real.log (D.R N) - Real.log ‖freqPt D.L k‖) := by
      rw [← h2]; exact mul_lt_mul_of_pos_left hlog (by positivity)
    have h4 := hA N k hkK
    have h5 : 1 ≤ D.lamC bF β μ N k := by
      have := (abs_le.1 h4).1
      linarith
    nlinarith
  calc ((F.card : ℕ) : ℝ) = ∑ k ∈ F, (1 : ℝ) := by simp
    _ ≤ ∑ k ∈ F, D.lamC bF β μ N k ^ 2 := Finset.sum_le_sum hone
    _ ≤ ∑ k ∈ D.K N, D.lamC bF β μ N k ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
end ContModelD

end Microergodic
