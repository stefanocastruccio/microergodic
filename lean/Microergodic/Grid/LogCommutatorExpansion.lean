import Mathlib
import Microergodic.Grid.LambdaJ0
import Microergodic.Grid.GecPositive
import Microergodic.Grid.LogWeightedLipschitz

/-!
# The `j = 0` log-commutator expansion of Lemma `lem:gridlambda` (`GridLambda0.expansion0`)
(paper: Section `app:gridbeta`, proof of Lemma `lem:gridlambda`)

With `c = 2log|k| - L_c(hk)`: `∂_βB^h_0(k) + cB^h_0(k) = B^h_{R⁰}(k) + cB^h_{R¹}(k) + B^h_{H_c}(k)`, where
`H_c = logJet e_0 ℓ_0 (2β) c` is the homogeneous main term, `R⁰ = ∂_βb_0 - H_0` and `R¹ = b_0 - (H_1 - H_0)` decay
like `|ω|^{-2β-δ}`. The periodization of `H_c` vanishes at `k` (`perSum_logJet_eq_zero`) and is Lipschitz at
scale `|k|` (`perSum_logF_lip`), so `B^h_{H_c}(k) = O((1+|c|+|log h|)|k|^{-2β-1})`; with `B^h_0 ≳ |k|^{-2β}` and
`|c| ≲ 1 + |log h|` this gives `expansion0`.
-/

open MeasureTheory Filter Metric Set GaussianLean
open scoped Real Topology

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d J : ℕ}

section LogJet

variable {e ℓ : Freq d → ℝ} {s : ℝ}

/-- The homogeneous term `ℓ(ω/|ω|)e(ω/|ω|)|ω|^{-s}`. -/
noncomputable def lJetA (e ℓ : Freq d → ℝ) (s : ℝ) : Freq d → ℝ :=
  homogTerm (fun ω => eHom ℓ ω * eHom e ω) s

lemma logJet_eq_ind (c : ℝ) : logJet e ℓ s c =
    {ω : Freq d | 1 ≤ ‖ω‖}.indicator fun ω =>
      lJetA e ℓ s ω + (c - 2 * Real.log ‖ω‖) * homogTerm (eHom e) s ω := by
  funext ω
  simp only [logJet, lJetA, homogTerm, eHom, jetTerm]
  congr 1; funext ω; ring

lemma logJet_eq_of_one_le (c : ℝ) {ω : Freq d} (h : 1 ≤ ‖ω‖) :
    logJet e ℓ s c ω = lJetA e ℓ s ω + (c - 2 * Real.log ‖ω‖) * homogTerm (eHom e) s ω := by
  rw [logJet_eq_ind, Set.indicator_of_mem (show ω ∈ {ω : Freq d | 1 ≤ ‖ω‖} from h)]

lemma logJet_eq_zero (c : ℝ) {ω : Freq d} (h : ‖ω‖ < 1) : logJet e ℓ s c ω = 0 := by
  rw [logJet, Set.indicator_of_notMem (show ω ∉ {ω : Freq d | 1 ≤ ‖ω‖} from fun h' => by
    simp only [Set.mem_ofPred_eq] at h'; linarith)]

lemma logJet_lin (c : ℝ) (ω : Freq d) :
    logJet e ℓ s c ω = logJet e ℓ s 0 ω + c * (logJet e ℓ s 1 ω - logJet e ℓ s 0 ω) := by
  by_cases h : 1 ≤ ‖ω‖
  · simp only [logJet_eq_of_one_le _ h]; ring
  · push Not at h; simp only [logJet_eq_zero _ h]; ring

lemma logJet_neg (he : ∀ y, e (-y) = e y) (hl : ∀ y, ℓ (-y) = ℓ y) (c : ℝ) (ω : Freq d) :
    logJet e ℓ s c (-ω) = logJet e ℓ s c ω := by
  simp only [logJet, Set.indicator, Set.mem_ofPred_eq, norm_neg, jetTerm, smul_neg, he, hl]

lemma continuousOn_logJet_fun {c : ℝ} {CA CE : ℝ} (hA : HomogB (lJetA e ℓ s) s CA)
    (hE : HomogB (homogTerm (eHom e) s) s CE) :
    ContinuousOn (fun ω : Freq d => lJetA e ℓ s ω + (c - 2 * Real.log ‖ω‖) * homogTerm (eHom e) s ω)
      {ω : Freq d | 1 ≤ ‖ω‖} := by
  intro ω hω
  have h0 : ω ≠ 0 := fun h => by simp only [Set.mem_ofPred_eq, h, norm_zero] at hω; linarith
  have hn : ‖ω‖ ≠ 0 := norm_ne_zero_iff.2 h0
  refine ContinuousAt.continuousWithinAt ?_
  exact (hA ω h0).1.continuousAt.add ((continuousAt_const.sub (continuousAt_const.mul
    ((Real.continuousAt_log hn).comp continuous_norm.continuousAt))).mul (hE ω h0).1.continuousAt)

lemma integrable_logJet {c C : ℝ} (hA : HomogB (lJetA e ℓ s) s C) (hE : HomogB (homogTerm (eHom e) s) s C)
    (hC : 0 ≤ C) (hds : (d : ℝ) < s) : Integrable (logJet e ℓ s c) := by
  set ε := (s - d) / 2
  have hε : 0 < ε := by simp only [ε]; linarith
  have hεs : ε ≤ s := by simp only [ε]; linarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)]
  have hb := abs_logF_le (F := fun c => logJet e ℓ s c) (fun c ω h => logJet_eq_of_one_le c h)
    (fun c ω h => logJet_eq_zero c h) hA hE hC hε hεs c
  have hi : Integrable (fun ω : Freq d => (1 + ‖ω‖) ^ (-(s - ε))) := integrable_bracket (by simp only [ε]; linarith)
  have hm : AEStronglyMeasurable (logJet e ℓ s c) volume := by
    rw [logJet_eq_ind]
    exact (aestronglyMeasurable_indicator_iff measurableSet_ge_one).2
      ((continuousOn_logJet_fun hA hE).aestronglyMeasurable measurableSet_ge_one)
  refine (hi.const_mul (C * (1 + |c| + 2 / ε) * 2 ^ (s - ε))).mono' hm (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]; exact hb ω

end LogJet

namespace GridModelD

variable {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ}
  {𝓑 : Set ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : GridModelD D f μ bF eF ℓ 𝓑 β γ γR)
include M

lemma H2 : AssC2 (bF β) (eF β) β γ γR := M.assD.basis β M.assD.mem

/-- The homogeneous data of `e_0`, `ℓ_0`. -/
lemma exists_homogB : ∃ C, 0 ≤ C ∧ HomogB (lJetA (eF β 0) (ℓ β 0) (2 * β)) (2 * β) C ∧
    HomogB (homogTerm (eHom (eF β 0)) (2 * β)) (2 * β) C := by
  have he : ContDiffOn ℝ 2 (eHom (eF β 0)) (puncture (Freq d)) := M.H2.e_C2 0
  have hl : ContDiffOn ℝ 2 (eHom (ℓ β 0)) (puncture (Freq d)) := M.assD.ell_C2 β M.assD.mem 0
  obtain ⟨C1, hC1, h1⟩ := homogB_of (g := fun ω => eHom (ℓ β 0) ω * eHom (eF β 0) ω)
    (fun t ht x => by simp only [eHom_smul _ ht]) (hl.mul he) (2 * β)
  obtain ⟨C2, hC2, h2⟩ := homogB_of (g := eHom (eF β 0)) (fun t ht x => eHom_smul _ ht x) he (2 * β)
  exact ⟨max C1 C2, le_max_of_le_left hC1, h1.mono (le_max_left _ _), h2.mono (le_max_right _ _)⟩

/-- `|2log|k| - L_c(hk)| ≤ K(1 + |log h|)` on `𝒦_N`. -/
lemma exists_c_bound : ∃ Kc, 0 ≤ Kc ∧ ∀ N, ∀ k ∈ D.K N,
    |2 * Real.log ‖freqPt D.L k‖ - Lc (eF β 0) (ℓ β 0) β (D.h N • freqPt D.L k)| ≤
      Kc * (1 + |Real.log (D.h N)|) := by
  obtain ⟨CL, hCL, hL⟩ := M.lcHyp.Lc_bdd
  have hK := M.model.design.K0_pos
  have hcπ : 0 < D.c * π := mul_pos M.model.design.c_pos Real.pi_pos
  refine ⟨2 * (|Real.log D.K₀| + |Real.log (D.c * π)| + 1) + CL, by positivity, fun N k hk => ?_⟩
  have hh := M.model.design.h_pos N
  obtain ⟨hk0, hk1⟩ := norm_freq_bounds D M.model.design.L_pos hk
  have hx : 0 < ‖freqPt D.L k‖ := lt_of_lt_of_le hK hk0
  have l1 : Real.log D.K₀ ≤ Real.log ‖freqPt D.L k‖ := Real.log_le_log hK hk0
  have l2 : Real.log ‖freqPt D.L k‖ ≤ Real.log (D.c * π) - Real.log (D.h N) := by
    rw [← Real.log_div hcπ.ne' hh.ne']; exact Real.log_le_log hx hk1
  have hLk := hL _ (M.P.smul_freq_mem_punc hk)
  have a1 : |Real.log ‖freqPt D.L k‖| ≤ |Real.log D.K₀| + |Real.log (D.c * π)| + |Real.log (D.h N)| := by
    rw [abs_le]; constructor
    · linarith [neg_abs_le (Real.log D.K₀), abs_nonneg (Real.log (D.c * π)), abs_nonneg (Real.log (D.h N))]
    · linarith [le_abs_self (Real.log (D.c * π)), neg_abs_le (Real.log (D.h N)), abs_nonneg (Real.log D.K₀)]
  have := abs_sub (2 * Real.log ‖freqPt D.L k‖) (Lc (eF β 0) (ℓ β 0) β (D.h N • freqPt D.L k))
  rw [abs_mul, abs_two] at this
  have hl0 : 0 ≤ |Real.log (D.h N)| := abs_nonneg _
  have hA0 : 0 ≤ |Real.log D.K₀| + |Real.log (D.c * π)| := by positivity
  nlinarith

/-- **The main term** `B^h_{H_c}(k) = O((1+|c|+|log h|)|k|^{-2β-1})` at `c = 2log|k| - L_c(hk)`. -/
theorem gridB_logJet_le : ∃ K, ∀ᶠ N in atTop, ∀ k ∈ D.K N, 4 ≤ ‖freqPt D.L k‖ →
    |gridB (logJet (eF β 0) (ℓ β 0) (2 * β)
        (2 * Real.log ‖freqPt D.L k‖ - Lc (eF β 0) (ℓ β 0) β (D.h N • freqPt D.L k)))
      D.χ (D.h N) (D.t N) (freqPt D.L k)| ≤
    K * (1 + |2 * Real.log ‖freqPt D.L k‖ - Lc (eF β 0) (ℓ β 0) β (D.h N • freqPt D.L k)| +
      |Real.log (D.h N)|) * ‖freqPt D.L k‖ ^ (-(2 * β + 1)) := by
  have P := M.P
  have hd := P.d_pos
  have hβ2 := P.two_beta
  obtain ⟨C, hC, hA, hE⟩ := M.exists_homogB
  have HL := M.lcHyp
  obtain ⟨K, h₀, hh₀, hlip⟩ := perSum_logF_lip (F := fun c => logJet (eF β 0) (ℓ β 0) (2 * β) c) hd
    (fun c ω h => logJet_eq_of_one_le c h) (fun c ω h => logJet_eq_zero c h) hA hE hC hβ2 HL.c_pos HL.c_lt_one
  set s := 2 * β with hs_def
  set Mw := s + 1 + d + 1
  obtain ⟨Cw, hCw, hT⟩ := P.gridWindowFacts.window_decay Mw (by simp only [Mw]; linarith)
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
  set Z := (π / √d) ^ (-Mw) * latticeZeta d Mw * (1 + √d * π) ^ Mw
  have hZ : 0 ≤ Z := by
    have : 0 ≤ latticeZeta d Mw := tsum_nonneg fun p => Real.rpow_nonneg (norm_nonneg _) _
    positivity
  set C₁ := Cw * (1 + Z)
  have hC₁ : 0 ≤ C₁ := by positivity
  set I := bracketInt d (d + 1)
  have hI : 0 ≤ I := bracketInt_nonneg _
  set K' := max K 0
  refine ⟨K' * C₁ * I, ?_⟩
  filter_upwards [hT, M.model.design.h_tendsto.eventually (ge_mem_nhds
    (lt_min hh₀ (lt_min one_pos (lt_min (div_pos Real.pi_pos hsd) Real.pi_pos))))] with N hTN hhN k hk hx4
  have hh := M.model.design.h_pos N
  have hh0 : D.h N ≤ h₀ := hhN.trans (min_le_left _ _)
  have hh1 : D.h N ≤ 1 := hhN.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hhd : D.h N ≤ π / √d := hhN.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hhπ : D.h N ≤ π := hhN.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨hk0, hk1⟩ := norm_freq_bounds D M.model.design.L_pos hk
  set x := freqPt D.L k
  set c := 2 * Real.log ‖x‖ - Lc (eF β 0) (ℓ β 0) β (D.h N • x)
  set H := logJet (eF β 0) (ℓ β 0) s c
  have hHi : Integrable H := integrable_logJet hA hE hC hβ2
  have hHe : ∀ ω, H (-ω) = H ω := logJet_neg (M.H2.e_even 0) (M.assD.ell_even β M.assD.mem 0) c
  rw [gridB_eq_cell D hHi hHe hh x]
  have hxπ : ‖x‖ ≤ π / D.h N :=
    hk1.trans (div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos, HL.c_lt_one]) hh.le)
  have hzero : perSum H (2 * π / D.h N) x = 0 :=
    perSum_logJet_eq_zero (M.H2.e_cont 0) HL.ell_cont HL.e_pos hβ2 hh hhπ (by linarith) hxπ
  set Q := latticeCell d (2 * π / D.h N) 0
  set Lh := 1 + |c| + |Real.log (D.h N)|
  have hLh : 0 ≤ Lh := by positivity
  have hX : 0 < ‖x‖ := by linarith
  set g : Freq d → ℝ := fun η => K' * Lh * ‖x‖ ^ (-(s + 1)) * C₁ * (1 + ‖η‖) ^ (-((d : ℝ) + 1))
  have hbound : ∀ η ∈ Q, ‖perSum H (2 * π / D.h N) (x + η) * ‖D.T N η‖ ^ 2‖ ≤ g η := by
    intro η hη
    have h1 := hlip (D.h N) hh hh0 c x η hx4 hk1
    rw [hzero, sub_zero] at h1
    have h1' : |perSum H (2 * π / D.h N) (x + η)| ≤ K' * Lh * (1 + ‖η‖) ^ (s + 1) * ‖x‖ ^ (-(s + 1)) := by
      have hn : 0 ≤ Lh * (1 + ‖η‖) ^ (s + 1) * ‖x‖ ^ (-(s + 1)) := by positivity
      have := mul_le_mul_of_nonneg_right (le_max_left K 0) hn
      calc _ ≤ K * Lh * (1 + ‖η‖) ^ (s + 1) * ‖x‖ ^ (-(s + 1)) := h1
        _ = K * (Lh * (1 + ‖η‖) ^ (s + 1) * ‖x‖ ^ (-(s + 1))) := by ring
        _ ≤ K' * (Lh * (1 + ‖η‖) ^ (s + 1) * ‖x‖ ^ (-(s + 1))) := this
        _ = _ := by ring
    have hw := window_cell_le hd (by simp only [Mw]; linarith) hCw hTN hh hhd hh1 hη
    have hnn : 0 ≤ K' * Lh * (1 + ‖η‖) ^ (s + 1) * ‖x‖ ^ (-(s + 1)) := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ ‖D.T N η‖ ^ 2)]
    have e : (1 + ‖η‖) ^ (s + 1) * (1 + ‖η‖) ^ (-Mw) = (1 + ‖η‖) ^ (-((d : ℝ) + 1)) := by
      rw [← Real.rpow_add (by positivity)]; congr 1; simp only [Mw]; ring
    calc _ ≤ (K' * Lh * (1 + ‖η‖) ^ (s + 1) * ‖x‖ ^ (-(s + 1))) * (C₁ * (1 + ‖η‖) ^ (-Mw)) :=
          mul_le_mul h1' hw (by positivity) hnn
      _ = K' * Lh * ‖x‖ ^ (-(s + 1)) * C₁ * ((1 + ‖η‖) ^ (s + 1) * (1 + ‖η‖) ^ (-Mw)) := by ring
      _ = g η := by rw [e]
  have hgi : Integrable g := (integrable_bracket (d := d) (by linarith)).const_mul _
  have hg0 : ∀ η, 0 ≤ g η := fun η => by simp only [g]; positivity
  calc |∫ η in Q, perSum H (2 * π / D.h N) (x + η) * ‖D.T N η‖ ^ 2| =
        ‖∫ η in Q, perSum H (2 * π / D.h N) (x + η) * ‖D.T N η‖ ^ 2‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ η in Q, g η := norm_integral_le_of_norm_le hgi.integrableOn
        (ae_restrict_of_forall_mem (latticeCell_measurableSet _ _) hbound)
    _ ≤ ∫ η, g η := setIntegral_le_integral hgi (Eventually.of_forall hg0)
    _ = K' * Lh * ‖x‖ ^ (-(s + 1)) * C₁ * I := by simp only [g]; rw [integral_const_mul]; rfl
    _ = _ := by simp only [Lh, s]; ring

/-- A positive exponent below `1`, `γ_{J+1}` and every `γ_j`, `j ≥ 1`. -/
lemma exists_delta : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ ≤ γR ∧ ∀ i : Fin J, δ ≤ γ i.succ := by
  set g1 : ℝ := if hJ : 0 < J then γ ⟨1, by omega⟩ else 1
  have hg1 : 0 < g1 := by
    simp only [g1]; split_ifs with hJ
    · rw [← M.model.gamma_zero]; exact M.model.gamma_mono (Fin.mk_lt_mk.2 (by norm_num))
    · exact one_pos
  have hg1j : ∀ i : Fin J, g1 ≤ γ i.succ := fun i => by
    have hJ : 0 < J := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
    simp only [g1, hJ, ↓reduceDIte]
    exact M.model.gamma_mono.monotone (Fin.mk_le_mk.2 (by simp))
  have hR : 0 < γR := lt_of_le_of_lt (by positivity) M.model.gammaR
  refine ⟨min (min g1 1) γR, lt_min (lt_min hg1 one_pos) hR, (min_le_left _ _).trans (min_le_right _ _),
    min_le_right _ _, fun i => (min_le_left _ _).trans ((min_le_left _ _).trans (hg1j i))⟩

/-- The tail of `R¹ = b_0 - (H_1 - H_0)`: `|R¹(ω)| ≤ K|ω|^{-2β-δ}` on `|ω| ≥ 1`. -/
lemma R1_tail {δ : ℝ} (hδ0 : 0 < δ) (hδR : δ ≤ γR) (hδj : ∀ i : Fin J, δ ≤ γ i.succ) :
    ∃ K, 0 ≤ K ∧ ∀ ω : Freq d, 1 ≤ ‖ω‖ →
      |bF β 0 ω - (logJet (eF β 0) (ℓ β 0) (2 * β) 1 ω - logJet (eF β 0) (ℓ β 0) (2 * β) 0 ω)| ≤
        K * ‖ω‖ ^ (-(2 * β + δ)) := by
  obtain ⟨T, Cx, hTd, _, hexp⟩ := M.H2.expansion
  obtain ⟨Me, hMe0, hMe⟩ := M.P.exists_e_bound
  have hγ0 := M.model.gamma_zero
  refine ⟨|Cx| + ∑ i : Fin J, |T 0 i.succ| * Me, by positivity, fun ω hω => ?_⟩
  have hω0 : 0 < ‖ω‖ := by linarith
  have hsph := normalize_mem_sphere (norm_pos_iff.1 hω0)
  have h := hexp 0 0 (by norm_num) ω hω
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Fin.sum_univ_succ, hTd, one_mul] at h
  have hj : logJet (eF β 0) (ℓ β 0) (2 * β) 1 ω - logJet (eF β 0) (ℓ β 0) (2 * β) 0 ω =
      jetTerm (eF β 0) (2 * β + γ 0) ω := by
    rw [logJet_eq_of_one_le _ hω, logJet_eq_of_one_le _ hω, hγ0, add_zero, jetTerm_eq_homogTerm]; ring
  rw [hj]
  have hpow : ∀ a : ℝ, δ ≤ a → ‖ω‖ ^ (-(2 * β + a)) ≤ ‖ω‖ ^ (-(2 * β + δ)) := fun a ha =>
    Real.rpow_le_rpow_of_exponent_le hω (by linarith)
  have hterm : ∀ i : Fin J, |T 0 i.succ * jetTerm (eF β i.succ) (2 * β + γ i.succ) ω| ≤
      |T 0 i.succ| * Me * ‖ω‖ ^ (-(2 * β + δ)) := by
    intro i
    rw [abs_mul, jetTerm, abs_mul, abs_of_nonneg (Real.rpow_nonneg hω0.le _), mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hMe _ _ hsph) (hpow _ (hδj i)) (by positivity) hMe0)
      (abs_nonneg _)
  have hs := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans (Finset.sum_le_sum fun i _ => hterm i)
  rw [← Finset.sum_mul] at hs
  have hq : |Cx| * ‖ω‖ ^ (-(2 * β + γR) - ((0 : ℕ) : ℝ)) ≤ |Cx| * ‖ω‖ ^ (-(2 * β + δ)) := by
    rw [Nat.cast_zero, sub_zero]; exact mul_le_mul_of_nonneg_left (hpow _ hδR) (abs_nonneg _)
  have h' := h.trans (mul_le_mul_of_nonneg_right (le_abs_self Cx) (Real.rpow_nonneg hω0.le _))
  have e : bF β 0 ω - jetTerm (eF β 0) (2 * β + γ 0) ω =
      (bF β 0 ω - (jetTerm (eF β 0) (2 * β + γ 0) ω +
        ∑ i : Fin J, T 0 i.succ * jetTerm (eF β i.succ) (2 * β + γ i.succ) ω)) +
      ∑ i : Fin J, T 0 i.succ * jetTerm (eF β i.succ) (2 * β + γ i.succ) ω := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have := add_le_add (h'.trans hq) hs
  linarith

/-- The tail of `R⁰ = ∂_βb_0 - H_0`: `|R⁰(ω)| ≤ K|ω|^{-2β-δ/2}` on `|ω| ≥ 1`. -/
lemma R0_tail {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {K₁ : ℝ} (hK₁ : 0 ≤ K₁) (hR1 : ∀ ω : Freq d, 1 ≤ ‖ω‖ →
      |bF β 0 ω - (logJet (eF β 0) (ℓ β 0) (2 * β) 1 ω - logJet (eF β 0) (ℓ β 0) (2 * β) 0 ω)| ≤
        K₁ * ‖ω‖ ^ (-(2 * β + δ))) :
    ∃ K, 0 ≤ K ∧ ∀ ω : Freq d, 1 ≤ ‖ω‖ →
      |dbF bF 1 β 0 ω - logJet (eF β 0) (ℓ β 0) (2 * β) 0 ω| ≤ K * ‖ω‖ ^ (-(2 * β + δ / 2)) := by
  obtain ⟨Cl, hCl⟩ := M.assD.log_deriv {β} (Set.singleton_subset_iff.2 M.assD.mem) isCompact_singleton
  obtain ⟨Cℓ, hCℓ⟩ := (isCompact_sphere (0 : Freq d) 1).exists_bound_of_continuousOn M.lcHyp.ell_cont
  have hγ0 := M.model.gamma_zero
  refine ⟨|Cl| + |Cℓ| * K₁ + (|Cl| + 2 * K₁) * (2 / δ), by positivity, fun ω hω => ?_⟩
  have hω0 : 0 < ‖ω‖ := by linarith
  have hsph := normalize_mem_sphere (norm_pos_iff.1 hω0)
  have hE := hCl β rfl 0 0 (by norm_num) ω hω
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, hγ0, add_zero, Nat.cast_zero, sub_zero] at hE
  have hl := hCℓ _ hsph
  rw [Real.norm_eq_abs] at hl
  set R1 := bF β 0 ω - (logJet (eF β 0) (ℓ β 0) (2 * β) 1 ω - logJet (eF β 0) (ℓ β 0) (2 * β) 0 ω)
  have hid : dbF bF 1 β 0 ω - logJet (eF β 0) (ℓ β 0) (2 * β) 0 ω =
      ejOne bF ℓ β 0 ω + (ℓ β 0 (‖ω‖⁻¹ • ω) - 2 * Real.log ‖ω‖) * R1 := by
    simp only [R1, logJet_eq_of_one_le _ hω, lJetA, homogTerm, eHom, ejOne, dbF, iteratedDeriv_one]; ring
  rw [hid]
  set L := Real.log ‖ω‖
  have hL0 : 0 ≤ L := Real.log_nonneg hω
  set u := ‖ω‖ ^ (-(2 * β + δ))
  set v := ‖ω‖ ^ (-(2 * β + δ / 2))
  have hu0 : 0 ≤ u := Real.rpow_nonneg hω0.le _
  have huv : u ≤ v := Real.rpow_le_rpow_of_exponent_le hω (by linarith)
  have hLu : L * u ≤ 2 / δ * v := by
    have h1 : L ≤ ‖ω‖ ^ (δ / 2) / (δ / 2) := Real.log_le_rpow_div hω0.le (by linarith)
    have h2 : ‖ω‖ ^ (δ / 2) * u = v := by simp only [u, v]; rw [← Real.rpow_add hω0]; ring_nf
    calc L * u ≤ ‖ω‖ ^ (δ / 2) / (δ / 2) * u := mul_le_mul_of_nonneg_right h1 hu0
      _ = 2 / δ * (‖ω‖ ^ (δ / 2) * u) := by field_simp
      _ = _ := by rw [h2]
  have hpow2 : ‖ω‖ ^ (-(2 * β) - 2) ≤ u := Real.rpow_le_rpow_of_exponent_le hω (by linarith)
  have t1 : |ejOne bF ℓ β 0 ω| ≤ |Cl| * (1 + L) * u := by
    refine hE.trans ?_
    have := mul_le_mul (le_abs_self Cl) hpow2 (Real.rpow_nonneg hω0.le _) (abs_nonneg _)
    nlinarith
  have t2 : |(ℓ β 0 (‖ω‖⁻¹ • ω) - 2 * L) * R1| ≤ (|Cℓ| + 2 * L) * (K₁ * u) := by
    rw [abs_mul]
    refine mul_le_mul ((abs_sub _ _).trans ?_) (hR1 ω hω) (abs_nonneg _) (by positivity)
    rw [abs_mul, abs_two, abs_of_nonneg hL0]; linarith [le_abs_self Cℓ]
  refine (abs_add_le _ _).trans ((add_le_add t1 t2).trans ?_)
  have hv0 : 0 ≤ v := hu0.trans huv
  have a1 := mul_le_mul_of_nonneg_left hLu (by positivity : (0:ℝ) ≤ |Cl| + 2 * K₁)
  have a2 := mul_le_mul_of_nonneg_left huv (by positivity : (0:ℝ) ≤ |Cl| + |Cℓ| * K₁)
  nlinarith

/-- **The decomposition** `∂_βB^h_0 + cB^h_0 = B^h_{R⁰} + cB^h_{R¹} + B^h_{H_c}`. -/
lemma dBb_add_eq {ε : ℝ} (hε : 0 < ε) (hεβ : ε ≤ β / 2) (hεd : (d : ℝ) < 2 * (β - ε))
    (hεB : closedBall β ε ⊆ 𝓑) (N : ℕ) (k : Fin d → ℤ) (c : ℝ) :
    D.dBb bF β N 0 k + c * D.Bb bF β N 0 k =
      gridB (fun ω => dbF bF 1 β 0 ω - logJet (eF β 0) (ℓ β 0) (2 * β) 0 ω) D.χ (D.h N) (D.t N) (freqPt D.L k) +
      c * gridB (fun ω => bF β 0 ω - (logJet (eF β 0) (ℓ β 0) (2 * β) 1 ω -
        logJet (eF β 0) (ℓ β 0) (2 * β) 0 ω)) D.χ (D.h N) (D.t N) (freqPt D.L k) +
      gridB (logJet (eF β 0) (ℓ β 0) (2 * β) c) D.χ (D.h N) (D.t N) (freqPt D.L k) := by
  obtain ⟨C, hC, hA, hE⟩ := M.exists_homogB
  have hβ2 := M.model.two_beta
  have iH : ∀ c', Integrable (logJet (eF β 0) (ℓ β 0) (2 * β) c') := fun c' => integrable_logJet hA hE hC hβ2
  have iD : Integrable (fun ω => dbF bF 1 β 0 ω) :=
    M.integrable_dbF hεβ hεd hεB (r := 1) (by norm_num) (mem_closedBall_self hε.le) 0
  have iB : Integrable (bF β 0) := by rw [M.compat]; exact M.P.b_int 0
  have iR0 : Integrable (fun ω => dbF bF 1 β 0 ω - logJet (eF β 0) (ℓ β 0) (2 * β) 0 ω) := iD.sub (iH 0)
  have iR1 : Integrable (fun ω => bF β 0 ω - (logJet (eF β 0) (ℓ β 0) (2 * β) 1 ω -
    logJet (eF β 0) (ℓ β 0) (2 * β) 0 ω)) := iB.sub ((iH 1).sub (iH 0))
  set x := freqPt D.L k
  rw [M.dBb_eq hε hεβ hεd hεB N 0 k, GridDesign.Bb, D.gridB_eq_Wx iB, D.gridB_eq_Wx iR0, D.gridB_eq_Wx iR1,
    D.gridB_eq_Wx (iH c)]
  have j1 := D.integrable_mul_Wx iD N x
  have j2 := D.integrable_mul_Wx iB N x
  have j3 := D.integrable_mul_Wx iR0 N x
  have j4 := D.integrable_mul_Wx iR1 N x
  have j5 := D.integrable_mul_Wx (iH c) N x
  set W := D.Wx N x
  set H := logJet (eF β 0) (ℓ β 0) (2 * β) c
  set R0 := fun ω => dbF bF 1 β 0 ω - logJet (eF β 0) (ℓ β 0) (2 * β) 0 ω
  set R1 := fun ω => bF β 0 ω - (logJet (eF β 0) (ℓ β 0) (2 * β) 1 ω - logJet (eF β 0) (ℓ β 0) (2 * β) 0 ω)
  have L1 : (∫ ω, dbF bF 1 β 0 ω * W ω) + c * ∫ ω, bF β 0 ω * W ω =
      ∫ ω, (dbF bF 1 β 0 ω * W ω + c * (bF β 0 ω * W ω)) := by
    rw [integral_add j1 (show Integrable (fun ω => c * (bF β 0 ω * W ω)) from j2.const_mul c),
      integral_const_mul]
  have L2 : (∫ ω, R0 ω * W ω) + c * (∫ ω, R1 ω * W ω) + ∫ ω, H ω * W ω =
      ∫ ω, (R0 ω * W ω + c * (R1 ω * W ω) + H ω * W ω) := by
    have k4 : Integrable (fun ω => c * (R1 ω * W ω)) := j4.const_mul c
    have k34 : Integrable (fun ω => R0 ω * W ω + c * (R1 ω * W ω)) := j3.add k4
    have k5 : Integrable (fun ω => H ω * W ω) := j5
    rw [integral_add k34 k5, integral_add j3 k4, integral_const_mul]
  rw [L1, L2]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [R0, R1, H]
  rw [logJet_lin c ω]; ring

/-- **`GridLambda0.expansion0` from the model.** -/
theorem expansion0 : ∃ δ : ℝ, 0 < δ ∧ ∃ C, ∀ N, ∀ k ∈ D.K N,
    |D.dBb bF β N 0 k / D.Bb bF β N 0 k +
        (2 * Real.log ‖freqPt D.L k‖ - Lc (eF β 0) (ℓ β 0) β (D.h N • freqPt D.L k))| ≤
      C * ‖freqPt D.L k‖ ^ (-δ) * (1 + |Real.log (D.h N)|) := by
  obtain ⟨δ₀, hδ0, hδ1, hδR, hδj⟩ := M.exists_delta
  obtain ⟨K₁, hK₁, hR1⟩ := M.R1_tail hδ0 hδR hδj
  obtain ⟨K₀, hK₀, hR0⟩ := M.R0_tail hδ0 hδ1 hK₁ hR1
  obtain ⟨ε, hε, hεβ, hεd, hεB⟩ := M.exists_radius
  obtain ⟨C, hC, hA, hE⟩ := M.exists_homogB
  have hβ2 := M.model.two_beta
  have hβ := M.beta_pos
  set δ := δ₀ / 2 with hδ_def
  have hδ : 0 < δ := by positivity
  set s₁ := 2 * β + δ
  have hs₁ : (d : ℝ) < s₁ := by simp only [s₁]; linarith
  set R0 : Freq d → ℝ := fun ω => dbF bF 1 β 0 ω - logJet (eF β 0) (ℓ β 0) (2 * β) 0 ω
  set R1 : Freq d → ℝ := fun ω => bF β 0 ω - (logJet (eF β 0) (ℓ β 0) (2 * β) 1 ω -
    logJet (eF β 0) (ℓ β 0) (2 * β) 0 ω)
  -- bracket bounds
  obtain ⟨Mb, hMb⟩ := M.H2.bdd
  obtain ⟨Cd, hCd⟩ := M.assD.deriv_bdd {β} (Set.singleton_subset_iff.2 M.assD.mem) isCompact_singleton
  have hR1b : ∃ A, ∀ ω, |R1 ω| ≤ A * (1 + ‖ω‖) ^ (-s₁) := by
    refine abs_le_bracket_of_tail (by positivity) (M := |Mb| + K₁) (C := K₁) (fun ω => ?_) (fun ω hω => ?_)
    · rcases lt_or_ge ‖ω‖ 1 with h | h
      · simp only [R1, logJet_eq_zero _ h, sub_zero]
        linarith [(hMb 0 ω).trans (le_abs_self Mb)]
      · refine (hR1 ω h).trans ?_
        have : ‖ω‖ ^ (-(2 * β + δ₀)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h (by linarith)
        nlinarith [abs_nonneg Mb]
    · refine (hR1 ω hω).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hω ?_) hK₁)
      simp only [s₁, δ]; linarith
  have hR0b : ∃ A, ∀ ω, |R0 ω| ≤ A * (1 + ‖ω‖) ^ (-s₁) := by
    refine abs_le_bracket_of_tail (by positivity) (M := |Cd| + K₀) (C := K₀) (fun ω => ?_) (fun ω hω => hR0 ω hω)
    rcases lt_or_ge ‖ω‖ 1 with h | h
    · simp only [R0, logJet_eq_zero _ h, sub_zero]
      have := hCd 1 (by norm_num) β rfl 0 ω
      simp only [dbF]; linarith [le_abs_self Cd]
    · refine (hR0 ω h).trans ?_
      have : ‖ω‖ ^ (-(2 * β + δ₀ / 2)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h (by linarith)
      nlinarith [abs_nonneg Cd]
  obtain ⟨A0, hA0⟩ := hR0b
  obtain ⟨A1, hA1⟩ := hR1b
  have iH : ∀ c', Integrable (logJet (eF β 0) (ℓ β 0) (2 * β) c') := fun c' => integrable_logJet hA hE hC hβ2
  have iD : Integrable (fun ω => dbF bF 1 β 0 ω) :=
    M.integrable_dbF hεβ hεd hεB (r := 1) (by norm_num) (mem_closedBall_self hε.le) 0
  have iB : Integrable (bF β 0) := by rw [M.compat]; exact M.P.b_int 0
  have iR0 : Integrable R0 := iD.sub (iH 0)
  have iR1 : Integrable R1 := iB.sub ((iH 1).sub (iH 0))
  obtain ⟨G0, hG0⟩ := gridB_abs_le_of_decay M.P.design M.P.gridWindowFacts iR0 hs₁ hA0
  obtain ⟨G1, hG1⟩ := gridB_abs_le_of_decay M.P.design M.P.gridWindowFacts iR1 hs₁ hA1
  obtain ⟨K3, hK3⟩ := M.gridB_logJet_le
  obtain ⟨cB, hcB, hB0⟩ := M.P.gridWindowFacts.B0_lower
  obtain ⟨Kc, hKc0, hKc⟩ := M.exists_c_bound
  obtain ⟨Cr, hCr⟩ := M.dBb_ratio_le 0
  have hK := M.model.design.K0_pos
  set Cbig := (|G0| + Kc * |G1| + |K3| * (1 + Kc)) / cB
  set Csm := (|Cr| + Kc) * 4 ^ δ
  have hw : ∀ N, ∀ k ∈ D.K N, 0 < ‖freqPt D.L k‖ ^ (-δ) * (1 + |Real.log (D.h N)|) := fun N k hk =>
    mul_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le hK (norm_freq_bounds D M.model.design.L_pos hk).1) _)
      (by positivity)
  have hev : ∀ᶠ N in atTop, ∀ k ∈ D.K N,
      |D.dBb bF β N 0 k / D.Bb bF β N 0 k +
        (2 * Real.log ‖freqPt D.L k‖ - Lc (eF β 0) (ℓ β 0) β (D.h N • freqPt D.L k))| ≤
      (Cbig + Csm) * (‖freqPt D.L k‖ ^ (-δ) * (1 + |Real.log (D.h N)|)) := by
    filter_upwards [hG0, hG1, hK3, hB0] with N h0 h1 h3 hb k hk
    obtain ⟨hk0, hk1⟩ := norm_freq_bounds D M.model.design.L_pos hk
    set x := freqPt D.L k
    set X := ‖x‖
    have hX : 0 < X := lt_of_lt_of_le hK hk0
    set c := 2 * Real.log X - Lc (eF β 0) (ℓ β 0) β (D.h N • x)
    set lh := 1 + |Real.log (D.h N)|
    have hlh : 1 ≤ lh := by simp only [lh]; linarith [abs_nonneg (Real.log (D.h N))]
    have hc := hKc N k hk
    have hXd : 0 < X ^ (-δ) := Real.rpow_pos_of_pos hX _
    have hCbig : 0 ≤ Cbig := by simp only [Cbig]; positivity
    have hCsm : 0 ≤ Csm := by simp only [Csm]; positivity
    rcases lt_or_ge X 4 with hX4 | hX4
    · -- small `|k|`
      have hr := hCr N k hk
      rw [M.model.gamma_zero, neg_zero, Real.rpow_zero, one_mul] at hr
      have h4 : 1 ≤ 4 ^ δ * X ^ (-δ) := by
        rw [Real.rpow_neg hX.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hX _)]
        exact Real.rpow_le_rpow hX.le hX4.le hδ.le
      calc _ ≤ |D.dBb bF β N 0 k / D.Bb bF β N 0 k| + |c| := abs_add_le _ _
        _ ≤ (|Cr| + Kc) * lh := by
            have := hr.trans (mul_le_mul_of_nonneg_right (le_abs_self Cr) (by positivity)); linarith
        _ ≤ (|Cr| + Kc) * lh * (4 ^ δ * X ^ (-δ)) := le_mul_of_one_le_right (by positivity) h4
        _ = Csm * (X ^ (-δ) * lh) := by simp only [Csm]; ring
        _ ≤ _ := by have : 0 ≤ X ^ (-δ) * lh := by positivity
                    nlinarith
    · -- large `|k|`
      have hBpos' := hb k hk
      rw [← M.Bb0_true N] at hBpos'
      have hXs : 0 < X ^ (-(2 * β)) := Real.rpow_pos_of_pos hX _
      have hBpos : 0 < D.Bb bF β N 0 k := lt_of_lt_of_le (mul_pos hcB hXs) hBpos'
      have hid := M.dBb_add_eq hε hεβ hεd hεB N k c
      have e1 : X ^ (-s₁) = X ^ (-(2 * β)) * X ^ (-δ) := by
        rw [← Real.rpow_add hX]; simp only [s₁]; ring_nf
      have e2 : X ^ (-(2 * β + 1)) ≤ X ^ (-(2 * β)) * X ^ (-δ) := by
        rw [← Real.rpow_add hX]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by simp only [δ]; linarith)
      have b0 := (h0 k hk).trans (mul_le_mul_of_nonneg_right (le_abs_self G0) (Real.rpow_nonneg hX.le _))
      have b1 := (h1 k hk).trans (mul_le_mul_of_nonneg_right (le_abs_self G1) (Real.rpow_nonneg hX.le _))
      have b3 := (h3 k hk hX4).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_abs_self K3) (by positivity)) (Real.rpow_nonneg hX.le _))
      rw [e1] at b0 b1
      set Y := X ^ (-(2 * β)) * X ^ (-δ)
      have hY : 0 ≤ Y := by positivity
      have hcl : 1 + |c| + |Real.log (D.h N)| ≤ (1 + Kc) * lh := by
        simp only [lh] at hc ⊢; nlinarith [abs_nonneg (Real.log (D.h N))]
      have hnum : |D.dBb bF β N 0 k + c * D.Bb bF β N 0 k| ≤ (|G0| + Kc * |G1| + |K3| * (1 + Kc)) * lh * Y := by
        rw [hid]
        have t1 : |c * gridB R1 D.χ (D.h N) (D.t N) x| ≤ Kc * lh * (|G1| * Y) := by
          rw [abs_mul]; exact mul_le_mul hc b1 (abs_nonneg _) (by positivity)
        have t3 : |K3| * (1 + |c| + |Real.log (D.h N)|) * X ^ (-(2 * β + 1)) ≤ |K3| * ((1 + Kc) * lh) * Y :=
          mul_le_mul (mul_le_mul_of_nonneg_left hcl (abs_nonneg _)) e2 (Real.rpow_nonneg hX.le _) (by positivity)
        have t0 : |G0| * Y ≤ |G0| * Y * lh := le_mul_of_one_le_right (by positivity) hlh
        have := abs_add_le (gridB R0 D.χ (D.h N) (D.t N) x + c * gridB R1 D.χ (D.h N) (D.t N) x)
          (gridB (logJet (eF β 0) (ℓ β 0) (2 * β) c) D.χ (D.h N) (D.t N) x)
        have := abs_add_le (gridB R0 D.χ (D.h N) (D.t N) x) (c * gridB R1 D.χ (D.h N) (D.t N) x)
        nlinarith
      have hdiv : D.dBb bF β N 0 k / D.Bb bF β N 0 k + c =
          (D.dBb bF β N 0 k + c * D.Bb bF β N 0 k) / D.Bb bF β N 0 k := by field_simp
      rw [hdiv, abs_div, abs_of_pos hBpos, div_le_iff₀ hBpos]
      have hlow : cB * X ^ (-(2 * β)) * (X ^ (-δ) * lh) ≤ D.Bb bF β N 0 k * (X ^ (-δ) * lh) :=
        mul_le_mul_of_nonneg_right hBpos' (by positivity)
      have e3 : Cbig * (X ^ (-δ) * lh) * (cB * X ^ (-(2 * β))) = (|G0| + Kc * |G1| + |K3| * (1 + Kc)) * lh * Y := by
        simp only [Cbig, Y]; field_simp
      have hC0 : 0 ≤ Csm * (X ^ (-δ) * lh) * D.Bb bF β N 0 k := by positivity
      calc _ ≤ (|G0| + Kc * |G1| + |K3| * (1 + Kc)) * lh * Y := hnum
        _ = Cbig * (cB * X ^ (-(2 * β)) * (X ^ (-δ) * lh)) := by rw [← e3]; ring
        _ ≤ Cbig * (D.Bb bF β N 0 k * (X ^ (-δ) * lh)) := mul_le_mul_of_nonneg_left hlow hCbig
        _ ≤ _ := by nlinarith
  obtain ⟨C', hC'⟩ := forall_of_eventually_bound_zero D.K
    (fun N k => D.dBb bF β N 0 k / D.Bb bF β N 0 k +
      (2 * Real.log ‖freqPt D.L k‖ - Lc (eF β 0) (ℓ β 0) β (D.h N • freqPt D.L k)))
    (fun N k => ‖freqPt D.L k‖ ^ (-δ) * (1 + |Real.log (D.h N)|)) (fun N k hk => (hw N k hk).le)
    (fun N k hk h0 => absurd h0 (hw N k hk).ne') hev
  exact ⟨δ, hδ, C', fun N k hk => (hC' N k hk).trans (le_of_eq (by ring))⟩

end GridModelD

end Microergodic
