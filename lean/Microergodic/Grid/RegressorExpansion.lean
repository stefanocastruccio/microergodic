import Mathlib
import Microergodic.Grid.C1C3
import GaussianLean.Tapers.DiscreteTaper

/-!
# The regressor expansion from the smoothing of the cut-off jet terms
(paper: Section `app:grid`, "Regressors and remainder": the display
`B^h_j(k) = ‖χ̂‖² ∑_{i ≥ j} T_{ji}{e_i(k/|k|)|k|^{-2β-γ_i} + h^{2β+γ_i}Ψ_i(hk)} + O(…)` and the expansion
`a^h_j(k) = |k|^{-γ_j} g_j(hk) + O(|k|^{-γ_j-δ_*})`)

* `jetCut e s = 1_{|ω| ≥ 1} e(ω/|ω|)|ω|^{-s}` (the cut-off homogeneous terms `p_i`) and
  `gNum e s u = e(u/|u|) + |u|^s Ψ(u)`, so that `g_j = gNum_j/gNum_0`.
* `GridJetSmoothing`: for every `ε > 0` there is a mass `m_N(k) ≥ 0` with
  `|B^h_{p_i}(k) - m_N(k)|k|^{-2β-γ_i} gNum_i(hk)| ≤ ε|k|^{-2β-γ_i}(m_N(k) + 1)` for large `|k|`, eventually in `N`
  (Lemma `lem:alias` for the homogeneous terms + Lemma `lem:smooth`/item 3 of "Uniform versions": the window
  concentrates, `p_{i,h}(k+η) = |k+η|^{-s} gNum_i(h(k+η))` near the peak).
* `GridModelPaper.expansion_of_smoothing`: the model, the window facts and `GridJetSmoothing` give the regressor
  expansion `|a^h_j(k) - |k|^{-γ_j} g_j(hk)| ≤ η(k)|k|^{-γ_j}`, `η → 0` (the body of `GridRegExpansion`):
  exact decomposition `b_j = ∑_i T_{ji} p_i + r_j`, `B^h_{r_j} = O(|k|^{-2β-γ_{J+1}})`, the lower bound
  `B^h_0 ≥ c|k|^{-2β}` (which bounds the mass below), and the ratio expansion.
* `eta_of_eps`: an `ε`–`R` bound with `N`-thresholds depending on `ε` gives a single `η(k) → 0`, since
  `𝒦_N ⊆ {|k| ≤ cπ/h_N}`.
-/

open MeasureTheory Filter GaussianLean Metric
open scoped Real Topology

namespace Microergodic

variable {d J : ℕ}

/-- The cut-off homogeneous term `1_{|ω| ≥ 1} e(ω/|ω|)|ω|^{-s}`. -/
noncomputable def jetCut (e : Freq d → ℝ) (s : ℝ) : Freq d → ℝ := {ω | 1 ≤ ‖ω‖}.indicator (jetTerm e s)

/-- `gNum e s u = e(u/|u|) + |u|^s Ψ(u)`, the numerator (`s = 2β + γ_j`) and denominator (`s = 2β`) of `g_j`. -/
noncomputable def gNum (e : Freq d → ℝ) (s : ℝ) (u : Freq d) : ℝ := e (‖u‖⁻¹ • u) + ‖u‖ ^ s * aliasSum e s u

lemma gDir_eq_gNum (e : Fin (J + 1) → Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (j : Fin (J + 1)) (u : Freq d) :
    gDir e β γ j u = gNum (e j) (2 * β + γ j) u / gNum (e 0) (2 * β) u := rfl

/-- **Smoothing of the cut-off jet terms on the grid** (analytic hypothesis; paper: Lemma `lem:alias` applied to
`p_i`, "for the cut-off homogeneous terms `p_i` the aliased part on `U_h` is exactly `h^{2β+γ_i}Ψ_i(hω)`", and
items 1–3 of "Uniform versions"). -/
def GridJetSmoothing (D : GridDesign d J) (e : Fin (J + 1) → Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) : Prop :=
  ∀ ε > 0, ∃ m : ℕ → (Fin d → ℤ) → ℝ, (∀ N k, 0 ≤ m N k) ∧ ∃ R, ∀ᶠ N in atTop, ∀ k ∈ D.K N,
    R ≤ ‖freqPt D.L k‖ → ∀ i,
      |gridB (jetCut (e i) (2 * β + γ i)) D.χ (D.h N) (D.t N) (freqPt D.L k) -
        m N k * ‖freqPt D.L k‖ ^ (-(2 * β + γ i)) * gNum (e i) (2 * β + γ i) (D.h N • freqPt D.L k)| ≤
        ε * ‖freqPt D.L k‖ ^ (-(2 * β + γ i)) * (m N k + 1)

/-! ### From `ε`–`R` bounds to a single `η → 0` -/

/-- **A single `η(k) → 0`**: if `|err_N(k)| ≤ C` on `𝒦_N ⊆ {|k| ≤ ρ_N}` and for every `ε` there are `R`, `N₀` with
`|err_N(k)| ≤ ε` for `N ≥ N₀`, `|k| ≥ R`, then `|err_N(k)| ≤ η(k)` for all `N` with `η → 0` (cofinite). -/
theorem eta_of_eps {L : ℝ} (hL : 0 < L) (K : ℕ → Finset (Fin d → ℤ)) (ρ : ℕ → ℝ)
    (hK : ∀ N, ∀ k ∈ K N, ‖freqPt L k‖ ≤ ρ N) (err : ℕ → (Fin d → ℤ) → ℝ) {C : ℝ}
    (hC : ∀ N, ∀ k ∈ K N, |err N k| ≤ C)
    (h : ∀ ε > 0, ∃ R, ∀ᶠ N in atTop, ∀ k ∈ K N, R ≤ ‖freqPt L k‖ → |err N k| ≤ ε) :
    ∃ η : (Fin d → ℤ) → ℝ, Tendsto η cofinite (𝓝 0) ∧ ∀ N, ∀ k ∈ K N, |err N k| ≤ η k := by
  set S : (Fin d → ℤ) → Set ℝ := fun k => {x | ∃ N, k ∈ K N ∧ x = |err N k|}
  have hbdd : ∀ k, BddAbove (S k) := fun k => ⟨C, by rintro x ⟨N, hk, rfl⟩; exact hC N k hk⟩
  have hnn : ∀ k, 0 ≤ sSup (S k) := fun k => Real.sSup_nonneg fun x ⟨N, _, hx⟩ => hx ▸ abs_nonneg _
  refine ⟨fun k => sSup (S k), ?_, fun N k hk => le_csSup (hbdd k) ⟨N, hk, rfl⟩⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R, hR⟩ := h (ε / 2) (by positivity)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hR
  set Λ := ∑ N ∈ Finset.range N₀, |ρ N|
  set X := max R Λ
  have hfin : {k : Fin d → ℤ | ‖freqPt L k‖ ≤ X}.Finite :=
    (box d ⌈X / (2 * π / L)⌉₊).finite_toSet.subset fun k hk => mem_box_of_norm_le (by positivity) hk
  refine hfin.subset fun k hk => ?_
  show ‖freqPt L k‖ ≤ X
  by_contra hX
  push Not at hX
  apply hk
  show dist (sSup (S k)) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnn k)]
  refine lt_of_le_of_lt (Real.sSup_le (a := ε / 2) (fun x hx' => ?_) (by positivity)) (by linarith)
  obtain ⟨N, hkN, hx⟩ := hx'
  rw [hx]
  rcases lt_or_ge N N₀ with hN | hN
  · exfalso
    have h1 := hK N k hkN
    have h2 : |ρ N| ≤ Λ := Finset.single_le_sum (f := fun N => |ρ N|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 hN)
    have := le_max_right R Λ
    linarith [le_abs_self (ρ N)]
  · exact hN₀ N hN k hkN (le_trans (le_max_left _ _) hX.le)

/-! ### The ratio expansion -/

/-- `|B_j/B_0 - (P/Q)(G_j/G_0)| ≤ (P/Q) θ (1 + C/μ₀)(2/μ₀)` when `B_j = P(G_j + O(θ))`, `B_0 = Q(G_0 + O(θ))`. -/
lemma ratio_close {Bj B0 Gj G0 P Q μ₀ CG θ : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hμ : 0 < μ₀) (hG0 : μ₀ ≤ G0)
    (hGj : |Gj| ≤ CG) (hθ0 : 0 ≤ θ) (hθ : θ ≤ μ₀ / 2) (h1 : |Bj - P * Gj| ≤ θ * P)
    (h0 : |B0 - Q * G0| ≤ θ * Q) :
    |Bj / B0 - P / Q * (Gj / G0)| ≤ P / Q * (θ * (1 + CG / μ₀) * (2 / μ₀)) := by
  set a := Bj / P - Gj
  set b := B0 / Q - G0
  have ha : |a| ≤ θ := by
    simp only [a]; rw [show Bj / P - Gj = (Bj - P * Gj) / P by field_simp, abs_div, abs_of_pos hP,
      div_le_iff₀ hP]; exact h1
  have hb : |b| ≤ θ := by
    simp only [b]; rw [show B0 / Q - G0 = (B0 - Q * G0) / Q by field_simp, abs_div, abs_of_pos hQ,
      div_le_iff₀ hQ]; exact h0
  have hG0p : 0 < G0 := lt_of_lt_of_le hμ hG0
  have hbl : G0 / 2 ≤ G0 + b := by have := (abs_le.1 hb).1; linarith
  have hden : 0 < G0 + b := by linarith
  have hBj : Bj = P * (Gj + a) := by simp only [a]; field_simp; ring
  have hB0 : B0 = Q * (G0 + b) := by simp only [b]; field_simp; ring
  have key : Bj / B0 - P / Q * (Gj / G0) = P / Q * ((a * G0 - Gj * b) / (G0 * (G0 + b))) := by
    rw [hBj, hB0]; field_simp; ring
  rw [key, abs_mul, abs_of_pos (div_pos hP hQ)]
  refine mul_le_mul_of_nonneg_left ?_ (div_pos hP hQ).le
  rw [abs_div, abs_of_pos (mul_pos hG0p hden), div_le_iff₀ (mul_pos hG0p hden)]
  have hn : |a * G0 - Gj * b| ≤ θ * G0 + CG * θ := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hG0p]
    exact add_le_add (mul_le_mul_of_nonneg_right ha hG0p.le) (mul_le_mul hGj hb (abs_nonneg _)
      ((abs_nonneg _).trans hGj))
  have hCG : 0 ≤ CG := (abs_nonneg _).trans hGj
  -- `θ G0 + CG θ ≤ θ(1 + CG/μ₀)(2/μ₀) G0 (G0+b)`
  have h2 : θ * G0 + CG * θ ≤ θ * (1 + CG / μ₀) * (2 / μ₀) * (G0 * (G0 / 2)) := by
    have e1 : θ * (1 + CG / μ₀) * (2 / μ₀) * (G0 * (G0 / 2)) = θ * G0 * (G0 / μ₀) + θ * CG * (G0 / μ₀) * (G0 / μ₀) := by
      field_simp
    have hr : 1 ≤ G0 / μ₀ := by rw [le_div_iff₀ hμ]; linarith
    rw [e1]
    have t1 : θ * G0 ≤ θ * G0 * (G0 / μ₀) := le_mul_of_one_le_right (by positivity) hr
    have t2 : CG * θ ≤ θ * CG * (G0 / μ₀) * (G0 / μ₀) := by
      have : 1 ≤ (G0 / μ₀) * (G0 / μ₀) := one_le_mul_of_one_le_of_one_le hr hr
      nlinarith [mul_nonneg hθ0 hCG]
    linarith
  calc |a * G0 - Gj * b| ≤ θ * G0 + CG * θ := hn
    _ ≤ θ * (1 + CG / μ₀) * (2 / μ₀) * (G0 * (G0 / 2)) := h2
    _ ≤ θ * (1 + CG / μ₀) * (2 / μ₀) * (G0 * (G0 + b)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbl hG0p.le) (by positivity)

/-! ### The cut-off jets and the remainders -/

lemma continuousOn_jetTerm {e : Freq d → ℝ} (he : ContinuousOn e (sphere 0 1)) (s : ℝ) :
    ContinuousOn (jetTerm e s) {ω : Freq d | 1 ≤ ‖ω‖} := by
  have hne : ∀ ω ∈ {ω : Freq d | 1 ≤ ‖ω‖}, ω ≠ 0 := fun ω hω h => by
    rw [Set.mem_ofPred_eq, h, norm_zero] at hω; linarith
  have hn : ContinuousOn (fun ω : Freq d => ‖ω‖⁻¹ • ω) {ω : Freq d | 1 ≤ ‖ω‖} :=
    (continuous_norm.continuousOn.inv₀ fun ω hω => norm_ne_zero_iff.2 (hne ω hω)).smul continuousOn_id
  refine (he.comp hn fun ω hω => normalize_mem_sphere (hne ω hω)).mul ?_
  exact continuous_norm.continuousOn.rpow_const fun ω hω => Or.inl (norm_ne_zero_iff.2 (hne ω hω))

lemma measurableSet_ge_one : MeasurableSet {ω : Freq d | 1 ≤ ‖ω‖} :=
  measurableSet_le measurable_const measurable_norm

lemma abs_jetCut_le {e : Freq d → ℝ} {s Me : ℝ} (hs : 0 ≤ s) (hMe0 : 0 ≤ Me)
    (hMe : ∀ y ∈ sphere (0 : Freq d) 1, |e y| ≤ Me)
    (ω : Freq d) : |jetCut e s ω| ≤ Me * 2 ^ s * (1 + ‖ω‖) ^ (-s) ∧ |jetCut e s ω| ≤ Me := by
  unfold jetCut
  by_cases hω : 1 ≤ ‖ω‖
  · rw [Set.indicator_of_mem (show ω ∈ {ω : Freq d | 1 ≤ ‖ω‖} from hω)]
    have h0 : 0 < ‖ω‖ := by linarith
    have hsph := normalize_mem_sphere (norm_pos_iff.1 h0)
    have he := hMe _ hsph
    have hp : 0 ≤ ‖ω‖ ^ (-s) := Real.rpow_nonneg h0.le _
    have hp1 : ‖ω‖ ^ (-s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hω (by linarith)
    have hb := rpow_norm_le_bracket (β := s / 2) (by linarith) hω
    rw [show 2 * (s / 2) = s by ring] at hb
    rw [jetTerm, abs_mul, abs_of_nonneg hp]
    refine ⟨?_, ?_⟩
    · calc |e (‖ω‖⁻¹ • ω)| * ‖ω‖ ^ (-s) ≤ Me * (2 ^ s * (1 + ‖ω‖) ^ (-s)) := mul_le_mul he hb hp hMe0
        _ = _ := by ring
    · calc |e (‖ω‖⁻¹ • ω)| * ‖ω‖ ^ (-s) ≤ Me * 1 := mul_le_mul he hp1 hp hMe0
        _ = Me := mul_one _
  · rw [Set.indicator_of_notMem (show ω ∉ {ω : Freq d | 1 ≤ ‖ω‖} from hω), abs_zero]
    exact ⟨by positivity, hMe0⟩

lemma integrable_jetCut {e : Freq d → ℝ} (he : ContinuousOn e (sphere 0 1)) {s Me : ℝ} (hds : (d : ℝ) < s)
    (hMe0 : 0 ≤ Me) (hMe : ∀ y ∈ sphere (0 : Freq d) 1, |e y| ≤ Me) : Integrable (jetCut e s) := by
  have hs : 0 ≤ s := (Nat.cast_nonneg d).trans hds.le
  have hfin : Module.finrank ℝ (Freq d) = d := finrank_euclideanSpace_fin
  have hi : Integrable (fun ω : Freq d => (1 + ‖ω‖) ^ (-s)) := integrable_one_add_norm (by rw [hfin]; exact hds)
  have hm : AEStronglyMeasurable (jetCut e s) volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_ge_one).2
      ((continuousOn_jetTerm he s).aestronglyMeasurable measurableSet_ge_one)
  refine (hi.const_mul (Me * 2 ^ s)).mono' hm (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]; exact (abs_jetCut_le hs hMe0 hMe ω).1

namespace GridModelPaper

variable {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : GridModelPaper D f μ e β γ γR)
include M

lemma exists_e_bound : ∃ Me, 0 ≤ Me ∧ ∀ i, ∀ y ∈ sphere (0 : Freq d) 1, |e i y| ≤ Me := by
  choose E hE using fun i => (isCompact_sphere (0 : Freq d) 1).exists_bound_of_continuousOn (M.basis.e_cont i)
  refine ⟨∑ i, |E i|, Finset.sum_nonneg fun i _ => abs_nonneg _, fun i y hy => ?_⟩
  have := hE i y hy
  rw [Real.norm_eq_abs] at this
  exact this.trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |E i|)
    (fun i _ => abs_nonneg _) (Finset.mem_univ i)))

/-- `|gNum_i| ≤ C_G` on `{0 < |u| ≤ cπ}`. -/
lemma exists_gNum_bound : ∃ CG, 0 ≤ CG ∧ ∀ i, ∀ u ∈ puncBall d (D.c * π),
    |gNum (e i) (2 * β + γ i) u| ≤ CG := by
  have H := M.gcHyp
  obtain ⟨Me, hMe0, hMe⟩ := M.exists_e_bound
  choose MΨ hMΨ using fun i => (isCompact_closedBall (0 : Freq d) (D.c * π)).exists_bound_of_continuousOn
    (H.continuousOn_alias i _ (H.s_gt i))
  refine ⟨∑ i, (Me + (D.c * π) ^ (2 * β + γ i) * |MΨ i|),
    Finset.sum_nonneg fun i _ => by have := H.r_pos; positivity, fun i u hu => ?_⟩
  obtain ⟨hu0, hur⟩ := mem_of_punc hu
  have ha : 0 ≤ 2 * β + γ i := by linarith [M.beta_nonneg, M.gamma_nonneg i]
  have h1 : |gNum (e i) (2 * β + γ i) u| ≤ Me + (D.c * π) ^ (2 * β + γ i) * |MΨ i| := by
    unfold gNum
    refine (abs_add_le _ _).trans (add_le_add (hMe i _ (normalize_mem_sphere hu0)) ?_)
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have := hMΨ i u hu.1
    rw [Real.norm_eq_abs] at this
    exact mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) hur ha) (this.trans (le_abs_self _)) (abs_nonneg _)
      (Real.rpow_nonneg H.r_pos.le _)
  refine h1.trans (Finset.single_le_sum (f := fun i => Me + (D.c * π) ^ (2 * β + γ i) * |MΨ i|)
    (fun i _ => by have := H.r_pos; positivity) (Finset.mem_univ i))

lemma smul_freq_mem_punc {N : ℕ} {k : Fin d → ℤ} (hk : k ∈ D.K N) :
    D.h N • freqPt D.L k ∈ puncBall d (D.c * π) := by
  have hh := M.design.h_pos N
  obtain ⟨hk0, hk1⟩ := norm_freq_bounds D M.design.L_pos hk
  have hx : 0 < ‖freqPt D.L k‖ := lt_of_lt_of_le M.design.K0_pos hk0
  refine ⟨mem_closedBall_zero_iff.2 ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg hh.le]; rw [le_div_iff₀ hh] at hk1; linarith
  · rw [Set.mem_singleton_iff, smul_eq_zero, not_or]; exact ⟨hh.ne', norm_pos_iff.1 hx⟩

/-- The exact decomposition `b_j = ∑_i T_{ji} p_i + r_j` and the remainder bound
`|B^h_{r_j}(k)| ≤ K|k|^{-2β-γ_{J+1}}` (Assumption `ass:C`, Lemma `lem:alias` + Peetre). -/
lemma jet_decomposition (W : GridWindowFacts D β) :
    ∃ T : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ, (∀ j, T j j = 1) ∧ (∀ i j, i < j → T j i = 0) ∧
      ∃ Kr, 0 ≤ Kr ∧ ∀ᶠ N in atTop, ∀ k ∈ D.K N, ∀ j,
        |gridB (D.b j) D.χ (D.h N) (D.t N) (freqPt D.L k) -
          ∑ i, T j i * gridB (jetCut (e i) (2 * β + γ i)) D.χ (D.h N) (D.t N) (freqPt D.L k)| ≤
          Kr * ‖freqPt D.L k‖ ^ (-(2 * β + γR)) := by
  classical
  obtain ⟨T, Cx, hTd, hTl, hexp⟩ := M.basis.expansion
  obtain ⟨Me, hMe0, hMe⟩ := M.exists_e_bound
  obtain ⟨Mb, hMb⟩ := M.basis.bdd
  set p : Fin (J + 1) → Freq d → ℝ := fun i => jetCut (e i) (2 * β + γ i)
  have hsi : ∀ i, (d : ℝ) < 2 * β + γ i := fun i => by linarith [M.two_beta, M.gamma_nonneg i]
  have hpint : ∀ i, Integrable (p i) := fun i => integrable_jetCut (M.basis.e_cont i) (hsi i) hMe0 (hMe i)
  set r : Fin (J + 1) → Freq d → ℝ := fun j => D.b j - ∑ i, T j i • p i
  have hr_apply : ∀ j ω, r j ω = D.b j ω - ∑ i, T j i * p i ω := fun j ω => by
    simp only [r, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hrint : ∀ j, Integrable (r j) := fun j =>
    (M.b_int j).sub (integrable_finsetSum' _ fun i _ => (hpint i).smul (T j i))
  have hsR : (d : ℝ) < 2 * β + γR := by linarith [M.two_beta, M.gammaR_nonneg]
  have hrb : ∀ j, ∃ A, ∀ ω, |r j ω| ≤ A * (1 + ‖ω‖) ^ (-(2 * β + γR)) := by
    intro j
    refine abs_le_bracket_of_tail (by linarith [M.beta_nonneg, M.gammaR_nonneg])
      (M := Mb + ∑ i, |T j i| * Me) (C := Cx) (fun ω => ?_) (fun ω hω => ?_)
    · rw [hr_apply]
      refine (abs_sub _ _).trans (add_le_add (hMb j ω) ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => ?_)))
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_jetCut_le (by linarith [M.beta_nonneg, M.gamma_nonneg i]) hMe0
        (hMe i) ω).2 (abs_nonneg _)
    · have h := hexp j 0 (by norm_num) ω hω
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
      rw [hr_apply]
      have e1 : ∀ i, p i ω = jetTerm (e i) (2 * β + γ i) ω := fun i => by
        simp only [p, jetCut]; rw [Set.indicator_of_mem (show ω ∈ {ω : Freq d | 1 ≤ ‖ω‖} from hω)]
      simp only [e1]
      simpa using h
  choose A hA using hrb
  have hK : ∀ j, ∃ K, ∀ᶠ N in atTop, ∀ k ∈ D.K N,
      |gridB (r j) D.χ (D.h N) (D.t N) (freqPt D.L k)| ≤ K * ‖freqPt D.L k‖ ^ (-(2 * β + γR)) :=
    fun j => gridB_abs_le_of_decay M.design W (hrint j) hsR (hA j)
  choose K hK using hK
  refine ⟨T, hTd, hTl, ∑ j, |K j|, Finset.sum_nonneg fun j _ => abs_nonneg _, ?_⟩
  filter_upwards [eventually_all.2 hK] with N hN k hk j
  have hdec : D.b j = (∑ i, T j i • p i) + r j := by simp only [r]; abel
  have hlin := gridVar_eq p hpint (T j) (r j) (hrint j) D.χ (D.h N) (D.t N) (freqPt D.L k)
  rw [← hdec] at hlin
  rw [hlin, add_sub_cancel_left]
  refine (hN j k hk).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun j => |K j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)))
    (Real.rpow_nonneg (norm_nonneg _) _))

/-- **The regressor expansion from the smoothing of the jets** ("Regressors and remainder"): uniformly in `h`,
`|a^h_j(k) - |k|^{-γ_j} g_j(hk)| ≤ η(k)|k|^{-γ_j}` with `η → 0`. -/
theorem expansion_of_smoothing (W : GridWindowFacts D β) (S : GridJetSmoothing D e β γ) :
    ∃ η : (Fin d → ℤ) → ℝ, Tendsto η cofinite (𝓝 0) ∧ ∀ᶠ N in atTop, ∀ k ∈ D.K N, ∀ j,
      |D.a N k j - ‖freqPt D.L k‖ ^ (-γ j) * gDir e β γ j (D.h N • freqPt D.L k)| ≤
        |η k| * ‖freqPt D.L k‖ ^ (-γ j) := by
  classical
  obtain ⟨T, hTd, hTl, Kr, hKr0, hdecomp⟩ := M.jet_decomposition W
  obtain ⟨cB, hcB, hB0⟩ := W.B0_lower
  obtain ⟨CG, hCG0, hCG⟩ := M.exists_gNum_bound
  obtain ⟨μ₀, hμ₀, hden⟩ := M.gcHyp.exists_den_lb
  obtain ⟨C₁, hC₁⟩ := M.C1_of_window W
  choose Cg hCg0 hCg using fun j => M.gcHyp.gDir_bdd j
  set CT := ∑ j, ∑ i, |T j i|
  have hCTr : ∀ j, ∑ i, |T j i| ≤ CT := fun j =>
    Finset.single_le_sum (f := fun j => ∑ i, |T j i|) (fun j _ => Finset.sum_nonneg fun i _ => abs_nonneg _)
      (Finset.mem_univ j)
  have hCT1 : 1 ≤ CT := by
    have h1 : |T 0 0| ≤ ∑ i, |T 0 i| := Finset.single_le_sum (f := fun i => |T 0 i|)
      (fun i _ => abs_nonneg _) (Finset.mem_univ 0)
    rw [hTd, abs_one] at h1; exact h1.trans (hCTr 0)
  have hγ0 : 2 * β + γ 0 = 2 * β := by rw [M.gamma_zero, add_zero]
  -- the error functional
  set err : ℕ → (Fin d → ℤ) → ℝ := fun N k => ∑ j,
    |D.a N k j - ‖freqPt D.L k‖ ^ (-γ j) * gDir e β γ j (D.h N • freqPt D.L k)| * ‖freqPt D.L k‖ ^ γ j
  have hxpos : ∀ N, ∀ k ∈ D.K N, 0 < ‖freqPt D.L k‖ := fun N k hk => M.freq_pos hk
  have hC : ∀ N, ∀ k ∈ D.K N, |err N k| ≤ ∑ j, (|C₁| + Cg j) := by
    intro N k hk
    have hx := hxpos N k hk
    rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => by positivity)]
    refine Finset.sum_le_sum fun j _ => ?_
    have hxx : ‖freqPt D.L k‖ ^ (-γ j) * ‖freqPt D.L k‖ ^ γ j = 1 := by
      rw [← Real.rpow_add hx]; simp
    have h1 := hC₁ N k hk j
    have h2 := hCg j _ (M.smul_freq_mem_punc hk)
    calc |D.a N k j - ‖freqPt D.L k‖ ^ (-γ j) * gDir e β γ j (D.h N • freqPt D.L k)| * ‖freqPt D.L k‖ ^ γ j
        ≤ (|C₁| * ‖freqPt D.L k‖ ^ (-γ j) + ‖freqPt D.L k‖ ^ (-γ j) * Cg j) * ‖freqPt D.L k‖ ^ γ j := by
          refine mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add (h1.trans ?_) ?_))
            (Real.rpow_nonneg hx.le _)
          · exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hx.le _)
          · rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hx.le _)]
            exact mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hx.le _)
      _ = |C₁| + Cg j := by rw [add_mul, mul_assoc, hxx, mul_comm (‖freqPt D.L k‖ ^ (-γ j)), mul_assoc, hxx]; ring
  -- the `ε`–`R` condition
  have hε : ∀ ε > 0, ∃ R, ∀ᶠ N in atTop, ∀ k ∈ D.K N, R ≤ ‖freqPt D.L k‖ → |err N k| ≤ ε := by
    intro ε'' hε''
    set θ := min (μ₀ / 2) ((ε'' / (J + 1)) / ((1 + CG / μ₀) * (2 / μ₀)))
    have hθ : 0 < θ := lt_min (by positivity) (by positivity)
    have hθ1 : θ ≤ μ₀ / 2 := min_le_left _ _
    have hθ2 : θ * ((1 + CG / μ₀) * (2 / μ₀)) ≤ ε'' / (J + 1) := by
      have := min_le_right (μ₀ / 2) ((ε'' / (J + 1)) / ((1 + CG / μ₀) * (2 / μ₀)))
      rwa [le_div_iff₀ (by positivity)] at this
    set m₀ := (cB / 2) / (CG + CT + CT * CG)
    have hm₀ : 0 < m₀ := by positivity
    set εs := min 1 (min (cB / (4 * CT)) (θ / (3 * CT * (1 + 1 / m₀))))
    have hεs : 0 < εs := lt_min one_pos (lt_min (by positivity) (by positivity))
    have hεs1 : εs ≤ 1 := min_le_left _ _
    have hεs2 : CT * εs ≤ cB / 4 := by
      have := (min_le_right _ _).trans (min_le_left _ _) |>.trans_eq' (rfl : εs = _)
      have h : εs ≤ cB / (4 * CT) := (min_le_right _ _).trans (min_le_left _ _)
      rw [le_div_iff₀ (by positivity)] at h; linarith
    have hεs3 : CT * εs * (1 + 1 / m₀) ≤ θ / 3 := by
      have h : εs ≤ θ / (3 * CT * (1 + 1 / m₀)) := (min_le_right _ _).trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h; linarith
    set τ := min 1 (min (θ / (3 * (CT * CG + 1))) (min (θ * m₀ / (3 * (Kr + 1))) (cB / (4 * (Kr + 1)))))
    have hτ : 0 < τ := lt_min one_pos (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
    have hτ1 : τ ≤ 1 := min_le_left _ _
    have hτ2 : CT * CG * τ ≤ θ / 3 := by
      have h : τ ≤ θ / (3 * (CT * CG + 1)) := (min_le_right _ _).trans (min_le_left _ _)
      rw [le_div_iff₀ (by positivity)] at h; nlinarith
    have hτ3 : Kr * τ ≤ θ * m₀ / 3 := by
      have h : τ ≤ θ * m₀ / (3 * (Kr + 1)) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      rw [le_div_iff₀ (by positivity)] at h; nlinarith
    have hτ4 : Kr * τ ≤ cB / 4 := by
      have h : τ ≤ cB / (4 * (Kr + 1)) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      rw [le_div_iff₀ (by positivity)] at h; nlinarith
    obtain ⟨mf, hmf0, Rs, hS⟩ := S εs hεs
    have hA : ∀ᶠ y : ℝ in atTop, ∀ i j : Fin (J + 1), j < i → y ^ (-(γ i - γ j)) ≤ τ := by
      rw [eventually_all]; intro i; rw [eventually_all]; intro j
      by_cases hji : j < i
      · have ha : 0 < γ i - γ j := sub_pos.2 (M.gamma_mono hji)
        filter_upwards [(tendsto_rpow_neg_atTop ha).eventually (ge_mem_nhds hτ)] with y hy using fun _ => hy
      · exact Eventually.of_forall fun y h => absurd h hji
    have hB : ∀ᶠ y : ℝ in atTop, ∀ j : Fin (J + 1), y ^ (-(γR - γ j)) ≤ τ := by
      rw [eventually_all]; intro j
      have ha : 0 < γR - γ j := by have := M.gamma_le j; have := M.gammaR; linarith
      exact (tendsto_rpow_neg_atTop ha).eventually (ge_mem_nhds hτ)
    have hev := (eventually_ge_atTop (1 : ℝ)).and (hA.and hB)
    obtain ⟨Rτ, hRτ⟩ := eventually_atTop.1 hev
    refine ⟨max Rs Rτ, ?_⟩
    filter_upwards [hS, hdecomp, hB0] with N hSN hdN hB0N k hk hxR
    set x := ‖freqPt D.L k‖
    have hx := hxpos N k hk
    obtain ⟨hx1, hgap, hgapR⟩ := hRτ x (le_trans (le_max_right _ _) hxR)
    have hSk := hSN k hk (le_trans (le_max_left _ _) hxR)
    have hdk := hdN k hk
    set m := mf N k
    have hm0 : 0 ≤ m := hmf0 N k
    set u := D.h N • freqPt D.L k
    have hu := M.smul_freq_mem_punc hk
    set G : Fin (J + 1) → ℝ := fun i => gNum (e i) (2 * β + γ i) u
    set P : Fin (J + 1) → ℝ := fun i => gridB (jetCut (e i) (2 * β + γ i)) D.χ (D.h N) (D.t N) (freqPt D.L k)
    set B : Fin (J + 1) → ℝ := fun j => gridB (D.b j) D.χ (D.h N) (D.t N) (freqPt D.L k)
    set sx : Fin (J + 1) → ℝ := fun i => x ^ (-(2 * β + γ i))
    have hsx : ∀ i, 0 < sx i := fun i => Real.rpow_pos_of_pos hx _
    have hsx_split : ∀ i j, sx i = sx j * x ^ (-(γ i - γ j)) := fun i j => by
      simp only [sx]; rw [← Real.rpow_add hx]; ring_nf; try rfl
    have hmono : ∀ i j : Fin (J + 1), j ≤ i → sx i ≤ sx j := fun i j hji => by
      rw [hsx_split i j]
      exact mul_le_of_le_one_right (hsx j).le
        (Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith [M.gamma_mono.monotone hji]))
    -- the key bound
    have hkey : ∀ j, |B j - m * sx j * G j| ≤ sx j * (CT * εs * (m + 1) + CT * CG * m * τ + Kr * τ) := by
      intro j
      have e1 : B j - m * sx j * G j = (B j - ∑ i, T j i * P i) + ∑ i, T j i * (P i - m * sx i * G i) +
          ∑ i, (T j i - if i = j then 1 else 0) * (m * sx i * G i) := by
        simp only [sub_mul, Finset.sum_sub_distrib, mul_sub, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        ring
      have t1 : |B j - ∑ i, T j i * P i| ≤ sx j * (Kr * τ) := by
        refine (hdk j).trans ?_
        have : x ^ (-(2 * β + γR)) = sx j * x ^ (-(γR - γ j)) := by
          simp only [sx]; rw [← Real.rpow_add hx]; ring_nf; try rfl
        rw [this]
        calc Kr * (sx j * x ^ (-(γR - γ j))) ≤ Kr * (sx j * τ) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hgapR j) (hsx j).le) hKr0
          _ = sx j * (Kr * τ) := by ring
      have t2 : |∑ i, T j i * (P i - m * sx i * G i)| ≤ sx j * (CT * εs * (m + 1)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ i, |T j i * (P i - m * sx i * G i)| ≤ ∑ i, |T j i| * (sx j * (εs * (m + 1))) := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [abs_mul]
              rcases lt_or_ge i j with hij | hij
              · rw [hTl i j hij, abs_zero, zero_mul, zero_mul]
              · refine mul_le_mul_of_nonneg_left ((hSk i).trans ?_) (abs_nonneg _)
                have := hmono i j hij
                calc εs * sx i * (m + 1) = sx i * (εs * (m + 1)) := by ring
                  _ ≤ sx j * (εs * (m + 1)) := mul_le_mul_of_nonneg_right this (by positivity)
          _ = (∑ i, |T j i|) * (sx j * (εs * (m + 1))) := by rw [Finset.sum_mul]
          _ ≤ CT * (sx j * (εs * (m + 1))) := mul_le_mul_of_nonneg_right (hCTr j) (by positivity)
          _ = sx j * (CT * εs * (m + 1)) := by ring
      have t3 : |∑ i, (T j i - if i = j then 1 else 0) * (m * sx i * G i)| ≤ sx j * (CT * CG * m * τ) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ i, |(T j i - if i = j then 1 else 0) * (m * sx i * G i)| ≤
              ∑ i, |T j i| * (sx j * (CG * m * τ)) := by
              refine Finset.sum_le_sum fun i _ => ?_
              rcases lt_trichotomy i j with hij | hij | hij
              · rw [hTl i j hij, if_neg hij.ne, sub_zero, zero_mul, abs_zero]; positivity
              · subst hij; rw [hTd, if_pos rfl, sub_self, zero_mul, abs_zero]; positivity
              · rw [if_neg hij.ne', sub_zero, abs_mul, abs_mul, abs_mul, abs_of_nonneg hm0,
                  abs_of_pos (hsx i)]
                refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                have hg := hCG i u hu
                have hs := hsx_split i j
                have hgp := hgap i j hij
                calc m * sx i * |G i| ≤ m * (sx j * τ) * CG := by
                      refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ hm0) hg (abs_nonneg _) (by positivity)
                      rw [hs]; exact mul_le_mul_of_nonneg_left hgp (hsx j).le
                  _ = sx j * (CG * m * τ) := by ring
          _ = (∑ i, |T j i|) * (sx j * (CG * m * τ)) := by rw [Finset.sum_mul]
          _ ≤ CT * (sx j * (CG * m * τ)) := mul_le_mul_of_nonneg_right (hCTr j) (by positivity)
          _ = sx j * (CT * CG * m * τ) := by ring
      rw [e1]
      refine (abs_add_le _ _).trans ?_
      refine (add_le_add ((abs_add_le _ _).trans (add_le_add t1 t2)) t3).trans (le_of_eq ?_)
      ring
    -- the mass is bounded below
    have hG0 : μ₀ ≤ G 0 := by
      have := hden u hu
      simp only [G, gNum, hγ0]; exact this
    have hm : m₀ ≤ m := by
      have hlow := hB0N k hk
      have hk0 := hkey 0
      have hB0le : B 0 ≤ m * sx 0 * G 0 + sx 0 * (CT * εs * (m + 1) + CT * CG * m * τ + Kr * τ) := by
        have := (abs_le.1 hk0).2; linarith
      have hsx0 : sx 0 = x ^ (-(2 * β)) := by simp only [sx, hγ0]
      have hG0le : G 0 ≤ CG := (le_abs_self _).trans (by have := hCG 0 u hu; simpa [G] using this)
      rw [hsx0] at hB0le
      have hB0eq : D.B0 N k = B 0 := rfl
      rw [hB0eq] at hlow
      have hp : 0 < x ^ (-(2 * β)) := Real.rpow_pos_of_pos hx _
      have h2 : cB ≤ m * G 0 + (CT * εs * (m + 1) + CT * CG * m * τ + Kr * τ) := by
        have := hlow.trans hB0le
        have e2 : m * x ^ (-(2 * β)) * G 0 + x ^ (-(2 * β)) * (CT * εs * (m + 1) + CT * CG * m * τ + Kr * τ) =
            x ^ (-(2 * β)) * (m * G 0 + (CT * εs * (m + 1) + CT * CG * m * τ + Kr * τ)) := by ring
        rw [e2, mul_comm cB] at this
        exact le_of_mul_le_mul_left this hp
      have h3 : cB / 2 ≤ m * (CG + CT + CT * CG) := by
        have : m * G 0 ≤ m * CG := mul_le_mul_of_nonneg_left hG0le hm0
        have : CT * εs * m ≤ CT * m := by nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ CT) hm0]
        have : CT * CG * m * τ ≤ CT * CG * m := by
          have : 0 ≤ CT * CG * m := by positivity
          nlinarith
        nlinarith
      simp only [m₀]; rw [div_le_iff₀ (by positivity)]; linarith
    have hmpos : 0 < m := lt_of_lt_of_le hm₀ hm
    have hfinal : ∀ j, |B j - m * sx j * G j| ≤ θ * (m * sx j) := by
      intro j
      refine (hkey j).trans ?_
      have h1 : CT * εs * (m + 1) ≤ θ / 3 * m := by
        have : m + 1 ≤ m * (1 + 1 / m₀) := by
          have h1 : 1 ≤ m / m₀ := by rw [le_div_iff₀ hm₀]; linarith
          have : m * (1 + 1 / m₀) = m + m / m₀ := by ring
          linarith
        calc CT * εs * (m + 1) ≤ CT * εs * (m * (1 + 1 / m₀)) := mul_le_mul_of_nonneg_left this (by positivity)
          _ = CT * εs * (1 + 1 / m₀) * m := by ring
          _ ≤ θ / 3 * m := mul_le_mul_of_nonneg_right hεs3 hmpos.le
      have h2 : CT * CG * m * τ ≤ θ / 3 * m := by nlinarith
      have h3 : Kr * τ ≤ θ / 3 * m := by
        have : θ * m₀ / 3 ≤ θ / 3 * m := by nlinarith
        linarith
      calc sx j * (CT * εs * (m + 1) + CT * CG * m * τ + Kr * τ) ≤ sx j * (θ / 3 * m + θ / 3 * m + θ / 3 * m) :=
            mul_le_mul_of_nonneg_left (by linarith) (hsx j).le
        _ = θ * (m * sx j) := by ring
    -- the ratio
    rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => by positivity)]
    have hterm : ∀ j, |D.a N k j - x ^ (-γ j) * gDir e β γ j u| * x ^ γ j ≤ ε'' / (J + 1) := by
      intro j
      have hrc := ratio_close (Bj := B j) (B0 := B 0) (Gj := G j) (G0 := G 0) (P := m * sx j) (Q := m * sx 0)
        (CG := CG) (θ := θ) (mul_pos hmpos (hsx j)) (mul_pos hmpos (hsx 0)) hμ₀ hG0 (hCG j u hu) hθ.le hθ1
        (by rw [mul_comm θ]; exact (hfinal j).trans_eq (by ring))
        (by rw [mul_comm θ]; exact (hfinal 0).trans_eq (by ring))
      have hPQ : m * sx j / (m * sx 0) = x ^ (-γ j) := by
        rw [mul_div_mul_left _ _ hmpos.ne']
        simp only [sx, hγ0]
        rw [← Real.rpow_sub hx]; ring_nf; try rfl
      have hgd : gDir e β γ j u = G j / G 0 := by
        simp only [G, gDir_eq_gNum, hγ0]
      have haj : D.a N k j = B j / B 0 := rfl
      rw [haj, hgd, ← hPQ]
      have hxp : 0 < x ^ γ j := Real.rpow_pos_of_pos hx _
      have hPQx : m * sx j / (m * sx 0) * x ^ γ j = 1 := by
        rw [hPQ, ← Real.rpow_add hx]; simp
      calc |B j / B 0 - m * sx j / (m * sx 0) * (G j / G 0)| * x ^ γ j
          ≤ m * sx j / (m * sx 0) * (θ * (1 + CG / μ₀) * (2 / μ₀)) * x ^ γ j :=
            mul_le_mul_of_nonneg_right hrc hxp.le
        _ = θ * ((1 + CG / μ₀) * (2 / μ₀)) := by
            rw [mul_comm (m * sx j / (m * sx 0)), mul_assoc, hPQx]; ring
        _ ≤ ε'' / (J + 1) := hθ2
    calc ∑ j, |D.a N k j - x ^ (-γ j) * gDir e β γ j u| * x ^ γ j ≤ ∑ _j : Fin (J + 1), ε'' / (J + 1) :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = ε'' := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; field_simp
  obtain ⟨η, hη, hηb⟩ := eta_of_eps M.design.L_pos D.K (fun N => D.c * π / D.h N)
    (fun N k hk => (norm_freq_bounds D M.design.L_pos hk).2) err hC hε
  refine ⟨η, hη, Eventually.of_forall fun N k hk j => ?_⟩
  have hx := hxpos N k hk
  have h1 := hηb N k hk
  have hle : |D.a N k j - ‖freqPt D.L k‖ ^ (-γ j) * gDir e β γ j (D.h N • freqPt D.L k)| *
      ‖freqPt D.L k‖ ^ γ j ≤ err N k :=
    Finset.single_le_sum (f := fun j => |D.a N k j - ‖freqPt D.L k‖ ^ (-γ j) *
      gDir e β γ j (D.h N • freqPt D.L k)| * ‖freqPt D.L k‖ ^ γ j) (fun j _ => by positivity)
      (Finset.mem_univ j)
  have hxx : ‖freqPt D.L k‖ ^ γ j * ‖freqPt D.L k‖ ^ (-γ j) = 1 := by rw [← Real.rpow_add hx]; simp
  calc |D.a N k j - ‖freqPt D.L k‖ ^ (-γ j) * gDir e β γ j (D.h N • freqPt D.L k)|
      = |D.a N k j - ‖freqPt D.L k‖ ^ (-γ j) * gDir e β γ j (D.h N • freqPt D.L k)| *
          ‖freqPt D.L k‖ ^ γ j * ‖freqPt D.L k‖ ^ (-γ j) := by rw [mul_assoc, hxx, mul_one]
    _ ≤ |η k| * ‖freqPt D.L k‖ ^ (-γ j) :=
        mul_le_mul_of_nonneg_right ((hle.trans (le_abs_self _)).trans (h1.trans (le_abs_self _)))
          (Real.rpow_nonneg hx.le _)

end GridModelPaper

end Microergodic
