import Mathlib
import Microergodic.Grid.PilotMean

/-!
# `GridLogVarRatio` for the model, with rate `m ≤ 1`
(paper: proof of Lemma `lem:gridpilot`: "`v^h_k = ‖χ̂‖²|k|^{-2β}{c_0(θ,k/|k|) + |u|^{2β}Ψ^c_0(u)}
{1 + O(|k|^{-min(γ₁,2)})}` … `log(v^h_{2k}/v^h_k) = -2β log 2 + O(|u|^{2β}) + O(|k|^{-min(γ₁,2)})`")

With `F = (f + f(-·))/2` and its periodization `F_h = ∑_pF(· + 2πp/h)`:

* `GridModelD.symDen_main`: `|F(κ) - μ_0e_0(κ/|κ|)|κ|^{-2β}| ≤ C|κ|^{-2β-m}` for `|κ| ≥ 1`,
  `m ≤ min(γ_{J+1}, γ_j (j ≥ 1))` (Assumption `ass:C`, `(C2)`/`(C3)` pointwise);
* `GridModelD.perSum_alias`: `0 ≤ F_h(κ) - F(κ) ≤ Ch^{2β}` on `|κ| ≤ cπ/h` (Lemma `lem:alias`);

The rate `|k|^{-1}` of the first-order smoothing limits `m` to `m ≤ 1`; the paper's `m = min(γ₁, 2)` needs the
second-order smoothing (`∫_{Q_0}η|T_N(η)|²dη = 0` and a Hessian bound on `F_h`), which is not formalized.
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean Finset Metric Asymptotics
open scoped Real Topology ENNReal ComplexConjugate

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d J : ℕ}

namespace GridModelD

variable {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ}
  {𝓑 : Set ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : GridModelD D f μ bF eF ℓ 𝓑 β γ γR)
include M

/-- `|e_i| ≤ M_e` on the sphere. -/
lemma e_bound : ∃ Me ≥ 0, ∀ i, ∀ y ∈ sphere (0 : Freq d) 1, |eF β i y| ≤ Me := by
  choose E hE using fun i => (isCompact_sphere (0 : Freq d) 1).exists_bound_of_continuousOn
    (M.P.basis.e_cont i)
  refine ⟨∑ i, |E i|, by positivity, fun i y hy => ?_⟩
  have := hE i y hy
  rw [Real.norm_eq_abs] at this
  exact this.trans ((le_abs_self _).trans (single_le_sum (f := fun i => |E i|) (fun _ _ => abs_nonneg _)
    (mem_univ i)))

/-- **The pointwise expansion of the symmetrized density**. -/
lemma symDen_main {m : ℝ} (hm0 : 0 ≤ m) (hmR : m ≤ γR) (hmj : ∀ j, j ≠ 0 → m ≤ γ j) :
    ∃ C, ∀ κ : Freq d, 1 ≤ ‖κ‖ →
      |symDen f κ - μ 0 * jetTerm (eF β 0) (2 * β) κ| ≤ C * ‖κ‖ ^ (-(2 * β + m)) := by
  have P := M.P
  have hβ := M.beta_pos
  have hγ := M.gamma_nonneg'
  obtain ⟨T, Cx, hT1, hT0, hexp⟩ := P.basis.expansion
  obtain ⟨Me, hMe0, hMe⟩ := M.e_bound
  have hγRj : ∀ j, γ j ≤ γR := fun j => by linarith [P.gamma_le j, P.gammaR]
  choose KB hKB using fun j => P.basis.abs_b_le_gamma P.beta_nonneg hγ P.gamma_mono.monotone hγRj j
  obtain ⟨KR, hKR⟩ := P.density.abs_rem_le (by linarith [P.gammaR_nonneg])
  set Cb : ℝ := |Cx| + ∑ i : Fin J, |T 0 i.succ| * Me
  set Cst := |μ 0| * Cb + ∑ j : Fin J, |μ j.succ| * |KB j.succ| + |KR|
  have hf : ∀ κ' : Freq d, 1 ≤ ‖κ'‖ → |f κ' - μ 0 * jetTerm (eF β 0) (2 * β) κ'| ≤
      Cst * ‖κ'‖ ^ (-(2 * β + m)) := by
    intro κ' hx1
    have hx0 : 0 < ‖κ'‖ := by linarith
    have hκ0 : κ' ≠ 0 := norm_pos_iff.1 hx0
    have hP : 0 ≤ ‖κ'‖ ^ (-(2 * β + m)) := Real.rpow_nonneg hx0.le _
    have cmp : ∀ a : ℝ, 2 * β + m ≤ a → (1 + ‖κ'‖) ^ (-a) ≤ ‖κ'‖ ^ (-(2 * β + m)) := fun a ha =>
      (Real.rpow_le_rpow_of_nonpos hx0 (by linarith) (by linarith)).trans
        (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
    have cmp' : ∀ a : ℝ, 2 * β + m ≤ a → ‖κ'‖ ^ (-a) ≤ ‖κ'‖ ^ (-(2 * β + m)) := fun a ha =>
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have hb := hexp 0 0 (by norm_num) κ' hx1
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Fin.sum_univ_succ, hT1 0, one_mul] at hb
    have hg0 : γ 0 = 0 := P.gamma_zero
    rw [hg0, add_zero] at hb
    have hjet : |∑ i : Fin J, T 0 i.succ * jetTerm (eF β i.succ) (2 * β + γ i.succ) κ'| ≤
        (∑ i : Fin J, |T 0 i.succ| * Me) * ‖κ'‖ ^ (-(2 * β + m)) := by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have h1 : |jetTerm (eF β i.succ) (2 * β + γ i.succ) κ'| ≤ Me * ‖κ'‖ ^ (-(2 * β + γ i.succ)) := by
        unfold jetTerm
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
        exact mul_le_mul_of_nonneg_right (hMe _ _ (normalize_mem_sphere hκ0)) (Real.rpow_nonneg hx0.le _)
      exact h1.trans (mul_le_mul_of_nonneg_left (cmp' _ (by linarith [hmj i.succ (Fin.succ_ne_zero i)])) hMe0)
    have E2 : |D.b 0 κ' - jetTerm (eF β 0) (2 * β) κ'| ≤ Cb * ‖κ'‖ ^ (-(2 * β + m)) := by
      have h2 : Cx * ‖κ'‖ ^ (-(2 * β + γR) - ((0 : ℕ) : ℝ)) ≤ |Cx| * ‖κ'‖ ^ (-(2 * β + m)) := by
        simp only [Nat.cast_zero, sub_zero]
        exact mul_le_mul (le_abs_self _) (cmp' _ (by linarith)) (Real.rpow_nonneg hx0.le _) (abs_nonneg _)
      have h3 : D.b 0 κ' - jetTerm (eF β 0) (2 * β) κ' =
          (D.b 0 κ' - (jetTerm (eF β 0) (2 * β) κ' + ∑ i : Fin J, T 0 i.succ *
            jetTerm (eF β i.succ) (2 * β + γ i.succ) κ')) +
            ∑ i : Fin J, T 0 i.succ * jetTerm (eF β i.succ) (2 * β + γ i.succ) κ' := by ring
      rw [h3]
      refine (abs_add_le _ _).trans ?_
      simp only [Cb]; rw [add_mul]
      exact add_le_add (hb.trans h2) hjet
    have E3 : |∑ j : Fin J, μ j.succ * D.b j.succ κ'| ≤
        (∑ j : Fin J, |μ j.succ| * |KB j.succ|) * ‖κ'‖ ^ (-(2 * β + m)) := by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((hKB j.succ κ').trans ?_) (abs_nonneg _)
      exact mul_le_mul (le_abs_self _) (cmp _ (by linarith [hmj j.succ (Fin.succ_ne_zero j)]))
        (Real.rpow_nonneg (by positivity) _) (abs_nonneg _)
    have E4 : |(f - ∑ j, μ j • D.b j) κ'| ≤ |KR| * ‖κ'‖ ^ (-(2 * β + m)) :=
      (hKR κ').trans (mul_le_mul (le_abs_self _) (cmp _ (by linarith)) (Real.rpow_nonneg (by positivity) _)
        (abs_nonneg _))
    have hdec : f κ' - μ 0 * jetTerm (eF β 0) (2 * β) κ' = μ 0 * (D.b 0 κ' - jetTerm (eF β 0) (2 * β) κ') +
        ∑ j : Fin J, μ j.succ * D.b j.succ κ' + (f - ∑ j, μ j • D.b j) κ' := by
      simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_succ]
      ring
    rw [hdec]
    have E1 : |μ 0 * (D.b 0 κ' - jetTerm (eF β 0) (2 * β) κ')| ≤ |μ 0| * (Cb * ‖κ'‖ ^ (-(2 * β + m))) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left E2 (abs_nonneg _)
    have t1 := abs_add_le (μ 0 * (D.b 0 κ' - jetTerm (eF β 0) (2 * β) κ') +
      ∑ j : Fin J, μ j.succ * D.b j.succ κ') ((f - ∑ j, μ j • D.b j) κ')
    have t2 := abs_add_le (μ 0 * (D.b 0 κ' - jetTerm (eF β 0) (2 * β) κ')) (∑ j : Fin J, μ j.succ * D.b j.succ κ')
    have : Cst * ‖κ'‖ ^ (-(2 * β + m)) = |μ 0| * (Cb * ‖κ'‖ ^ (-(2 * β + m))) +
        (∑ j : Fin J, |μ j.succ| * |KB j.succ|) * ‖κ'‖ ^ (-(2 * β + m)) + |KR| * ‖κ'‖ ^ (-(2 * β + m)) := by
      simp only [Cst]; ring
    linarith
  refine ⟨Cst, fun κ hκ => ?_⟩
  have h1 := hf κ hκ
  have h2 := hf (-κ) (by rwa [norm_neg])
  have hj : jetTerm (eF β 0) (2 * β) (-κ) = jetTerm (eF β 0) (2 * β) κ := by
    unfold jetTerm; rw [norm_neg, smul_neg, P.basis.e_even]
  rw [hj, norm_neg] at h2
  have e : symDen f κ - μ 0 * jetTerm (eF β 0) (2 * β) κ =
      ((f κ - μ 0 * jetTerm (eF β 0) (2 * β) κ) + (f (-κ) - μ 0 * jetTerm (eF β 0) (2 * β) κ)) / 2 := by
    unfold symDen; ring
  rw [e, abs_div, abs_two]
  have := abs_add_le (f κ - μ 0 * jetTerm (eF β 0) (2 * β) κ) (f (-κ) - μ 0 * jetTerm (eF β 0) (2 * β) κ)
  linarith

/-- **The alias part of the periodized density**: `0 ≤ F_h(κ) - F(κ) ≤ Ch^{2β}` on `|κ| ≤ cπ/h`. -/
lemma perSum_alias : ∃ CA ≥ 0, ∀ᶠ N in atTop, ∀ κ : Freq d, ‖κ‖ ≤ D.c * π / D.h N →
    0 ≤ perSum (symDen f) (2 * π / D.h N) κ - symDen f κ ∧
      perSum (symDen f) (2 * π / D.h N) κ - symDen f κ ≤ CA * D.h N ^ (2 * β) := by
  classical
  have P := M.P
  obtain ⟨c₁, c₂, hc₁, hb⟩ := P.symDen_bounds
  have hc0 := P.design.c_pos
  have hc1 := P.design.c_lt_one
  have hs : (d : ℝ) < 2 * β := P.two_beta
  have hc₂ : 0 ≤ c₂ := by
    have := (le_trans (by positivity) (hb 0).1).trans (hb 0).2
    exact nonneg_of_mul_nonneg_left this (Real.rpow_pos_of_pos (by positivity) _)
  have h2c : 0 < (2 - D.c) * π := mul_pos (by linarith) Real.pi_pos
  set Z := ((2 - D.c) * π) ^ (-(2 * β)) * latticeZeta d (2 * β)
  have hZ : 0 ≤ Z := mul_nonneg (Real.rpow_nonneg h2c.le _)
    (tsum_nonneg fun p => Real.rpow_nonneg (norm_nonneg _) _)
  refine ⟨c₂ * Z, mul_nonneg hc₂ hZ, ?_⟩
  filter_upwards [P.design.h_tendsto.eventually (ge_mem_nhds h2c)] with N hN κ hκ
  have hh := P.design.h_pos N
  set κN := 2 * π / D.h N
  have hF0 : ∀ ω, 0 ≤ symDen f ω := fun ω => le_trans (by positivity) (hb ω).1
  obtain ⟨hsumB, hpeak⟩ := tsum_peaks_le (d := d) hs (show D.c < 2 by linarith) hh hN hκ
  have hsumF : Summable fun p : Fin d → ℤ => symDen f (κ + latticePt d κN p) :=
    Summable.of_nonneg_of_le (fun p => hF0 _) (fun p => (hb _).2) (hsumB.mul_left c₂)
  have hsplit : perSum (symDen f) κN κ = symDen f κ + ∑' p, (if p = 0 then 0 else symDen f (κ + latticePt d κN p)) := by
    unfold perSum
    rw [hsumF.tsum_eq_add_tsum_ite 0]
    simp [latticePt_zero']
  have hsplitB : ∑' p : Fin d → ℤ, (1 + ‖κ + latticePt d κN p‖) ^ (-(2 * β)) = (1 + ‖κ‖) ^ (-(2 * β)) +
      ∑' p, (if p = 0 then 0 else (1 + ‖κ + latticePt d κN p‖) ^ (-(2 * β))) := by
    rw [hsumB.tsum_eq_add_tsum_ite 0]
    simp [latticePt_zero']
    rfl
  have hsumT : Summable fun p : Fin d → ℤ => if p = 0 then (0 : ℝ) else (1 + ‖κ + latticePt d κN p‖) ^ (-(2 * β)) :=
    hsumB.of_norm_bounded (g := fun p => (1 + ‖κ + latticePt d κN p‖) ^ (-(2 * β))) fun p => by
      split_ifs
      · simp; positivity
      · rw [Real.norm_of_nonneg (by positivity)]
  rw [hsplit, add_sub_cancel_left]
  refine ⟨tsum_nonneg fun p => by split_ifs; exacts [le_rfl, hF0 _], ?_⟩
  have hle : ∑' p, (if p = 0 then 0 else symDen f (κ + latticePt d κN p)) ≤
      c₂ * ∑' p, (if p = 0 then (0 : ℝ) else (1 + ‖κ + latticePt d κN p‖) ^ (-(2 * β))) := by
    rw [← tsum_mul_left]
    refine (hsumF.of_norm_bounded (g := fun p => symDen f (κ + latticePt d κN p)) fun p => by
      split_ifs
      · simp; exact hF0 _
      · rw [Real.norm_of_nonneg (hF0 _)]).tsum_le_tsum (fun p => ?_) (hsumT.mul_left c₂)
    split_ifs
    · simp
    · exact (hb _).2
  refine hle.trans ?_
  have : ∑' p, (if p = 0 then (0 : ℝ) else (1 + ‖κ + latticePt d κN p‖) ^ (-(2 * β))) ≤ Z * D.h N ^ (2 * β) := by
    have := hpeak; rw [hsplitB] at this; simp only [Z]; linarith
  calc c₂ * ∑' p, (if p = 0 then (0 : ℝ) else (1 + ‖κ + latticePt d κN p‖) ^ (-(2 * β)))
      ≤ c₂ * (Z * D.h N ^ (2 * β)) := mul_le_mul_of_nonneg_left this hc₂
    _ = c₂ * Z * D.h N ^ (2 * β) := by ring

end GridModelD

end Microergodic
