import Mathlib
import Microergodic.Theorem2.GenuineVectors
import Microergodic.Theorem1.LocVarExpansions

/-!
# Theorem `thm:fisher` under the symbol bounds of the cut-off jet terms (final form)
(paper: proof of Theorem `thm:fisher`(a) — "the expansion of `∂_Δ f` assumed in
Theorem `thm:fisher` gives `⟨𝒜𝐞_k,𝐞_k⟩ = {∂_Δ c_{j*}(k/|k|)/c_0(k/|k|)}|k|^{-γ_{j*}} + O(|k|^{-γ_{j*}-δ'})`" — via the
computation of the singularity half of Theorem `thm:dichotomy`, l.62–75)

The hypothesis `JetFamily.FisherLocVarExpansions` of `thm_fisher_final` is derived from
* `JetFamily.CutoffSymbolBounds` — the hypothesis of Theorem `thm:dichotomy` (`Microergodic/Theorem1/LocVarExpansions.lean`): each jet term
  `c_j(θ, ω/|ω|)|ω|^{-2β-γ_j}`, cut off near `0`, is `C²`, bounded, with the global symbol bounds of Lemma
  `lem:smooth`;
* `JetFamily.FisherCutoffSymbolBounds g dc` — the same for the derivative terms `∂_Δ c_j(θ, ω/|ω|)|ω|^{-2β-γ_j}`
  (the paper assumes `∂_Δ c_j(θ,·) ∈ C²(S^{d-1})`, which is what makes these cut-off terms symbols).
Lemma `lem:smooth` (`GaussianLean.locVar_symbol`), Lemma `lem:peetre` for the remainder, the expansion of `∂_Δ f`
and the exponent conditions then give the expansions, through `locVar_jet_core` of `Microergodic/Theorem1/LocVarExpansions.lean`, with
`δ = min{2, γ_1, γ_{j*+1} - γ_{j*}}` as in the paper.

`thm_fisher_of_symbols`: **Theorem `thm:fisher`** for the genuine operator `𝒜` on the spectral space of a bounded
open `D`, under Assumption `ass:A`, (B1), measurability and evenness of `f_θ` and `∂_Δ f_θ`, `|s_Δ| ≤ C`, the
expansion of `∂_Δ f_θ` with continuous coefficients, and (for part (a) only) the two symbol-bound hypotheses.
-/

namespace Microergodic

open GaussianLean MeasureTheory Finset
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

variable {d : ℕ} {Θ : Type*} (F : JetFamily Θ d)

/-- **Symbol bounds of the cut-off derivative jet terms**: for every `j ≤ J` there is a `C²` bounded function
`q_j`, equal to `∂_Δ c_j(θ, ω/|ω|)|ω|^{-2β-γ_j}` for `|ω| ≥ 1`, with the global symbol bounds of order `2β + γ_j`
of Lemma `lem:smooth`. The Fisher counterpart of `JetFamily.CutoffSymbolBounds`. -/
def JetFamily.FisherCutoffSymbolBounds (dc : ℕ → Freq d → ℝ) : Prop :=
  ∃ q : ℕ → Freq d → ℝ, ∀ j ≤ F.J, SymbolBounds (q j) (2 * F.β + F.γ j) ∧
    ∀ ω : Freq d, 1 ≤ ‖ω‖ → q j ω = dc j (dir ω) * ‖ω‖ ^ (-2 * F.β - F.γ j)

/-- A family of coefficients continuous on the sphere is uniformly bounded there (`j ≤ J`). -/
lemma exists_coeff_bound {J : ℕ} {cc : ℕ → Freq d → ℝ}
    (hc : ∀ j ≤ J, ContinuousOn (cc j) (Metric.sphere 0 1)) :
    ∃ M, ∀ i ≤ J, ∀ y : Freq d, ‖y‖ = 1 → |cc i y| ≤ M := by
  have : ∀ i, ∃ M, i ≤ J → ∀ y : Freq d, ‖y‖ = 1 → |cc i y| ≤ M := by
    intro i
    by_cases hi : i ≤ J
    · obtain ⟨M, hM⟩ := (isCompact_sphere (0 : Freq d) 1).exists_bound_of_continuousOn (hc i hi)
      exact ⟨M, fun _ y hy => by
        have := hM y (by simpa using hy); rwa [Real.norm_eq_abs] at this⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose M hM using this
  exact ⟨∑ i ∈ range (J + 1), |M i|, fun i hi y hy => (hM i hi y hy).trans ((le_abs_self _).trans
    (single_le_sum (f := fun i => |M i|) (fun _ _ => abs_nonneg _) (mem_range.2 (by omega))))⟩

variable {F}

/-- **`FisherLocVarExpansions` from the symbol bounds of the cut-off jet terms** of `f_θ` and of `∂_Δ f_θ`. -/
theorem fisherLocVarExpansions_of_symbols (hA : F.AssumptionA) (hB : F.AssumptionB1) {θ : Θ}
    (hfm : Measurable (F.f θ)) {g : Freq d → ℝ} (hgm : Measurable g) {Ks : ℝ}
    (hg : ∀ ω, |g ω| ≤ Ks * F.f θ ω) {dc : ℕ → Freq d → ℝ} (hexp : F.IsExpansion g dc)
    (hdc : ∀ j ≤ F.J, ContinuousOn (dc j) (Metric.sphere 0 1))
    (hsym : F.CutoffSymbolBounds) (hsymg : F.FisherCutoffSymbolBounds dc) :
    F.FisherLocVarExpansions θ g dc := by
  classical
  obtain ⟨p, hp⟩ := hsym
  obtain ⟨q, hqs⟩ := hsymg
  intro χ hχ hχs hχ0 j hj hprev hdiff
  have hE := hB.exponents
  obtain ⟨hAd, hAc, -, ⟨η₀, hη₀⟩⟩ := taper_window_props hχ hχs hχ0
  set P := ∫ η, ‖taperWindow χ η‖ ^ 2
  have hP : 0 < P := by
    have := integral_weight_normSq_pos hAd hAc hη₀ 0
    simpa using this
  have hβ : 0 ≤ 2 * F.β := by
    have := hA.beta_gt; have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  set γ' : ℕ → ℝ := fun i => if i ≤ F.J + 1 then F.γ i else F.γ (F.J + 1)
  have hγ'0 : ∀ i, 0 ≤ γ' i := fun i => by
    by_cases hi : i ≤ F.J + 1
    · simp only [γ', hi, ite_true]; exact hE.gamma_nonneg i hi
    · simp only [γ', hi, ite_false]; exact hE.gamma_nonneg _ le_rfl
  have hγ'eq : ∀ i ≤ F.J + 1, γ' i = F.γ i := fun i hi => by simp [γ', hi]
  set δ := min 2 (min (F.γ 1 - F.γ 0) (F.γ (j + 1) - F.γ j))
  have hδ : 0 < δ := by
    refine lt_min (by norm_num) (lt_min ?_ ?_)
    · have := hE.gamma_lt 0 (Nat.zero_le _); linarith
    · have := hE.gamma_lt j hj; linarith
  have hδ2 : δ ≤ 2 := min_le_left _ _
  obtain ⟨M, hM⟩ := exists_coeff_bound (J := F.J) (hB.coeff_cont θ)
  obtain ⟨Mg, hMg⟩ := exists_coeff_bound (J := F.J) hdc
  obtain ⟨-, Cf, -, -, -, -, hfpos, hfb⟩ := bounds_neg hA θ
  have hfabs : ∀ ω, |F.f θ ω| ≤ Cf := fun ω => by rw [abs_of_pos (hfpos ω)]; exact hfb ω
  have hgabs : ∀ ω, |g ω| ≤ |Ks| * Cf := fun ω =>
    (hg ω).trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (hfpos ω).le).trans
      (mul_le_mul_of_nonneg_left (hfb ω) (abs_nonneg _)))
  obtain ⟨CR, hCR⟩ := hB.expansion θ
  obtain ⟨CRg, hCRg⟩ := hexp
  set t := 2 * F.β + F.γ (F.J + 1)
  have hexpo : ∀ i, -2 * F.β - F.γ i = -(2 * F.β) - F.γ i := fun i => by ring
  have hδγ : ∀ j₀ ≤ F.J, δ ≤ F.γ (j₀ + 1) - F.γ j₀ → ∀ i, j₀ < i → i ≤ F.J → δ ≤ γ' i - γ' j₀ := by
    intro j₀ hj₀ hδj i hi hiJ
    rw [hγ'eq i (by omega), hγ'eq j₀ (by omega)]
    have := hE.gamma_mono (show j₀ + 1 ≤ i by omega) (by omega)
    linarith
  have ht : ∀ j₀ ≤ F.J, δ ≤ F.γ (j₀ + 1) - F.γ j₀ → 2 * F.β + γ' j₀ + δ ≤ t := by
    intro j₀ hj₀ hδj
    rw [hγ'eq j₀ (by omega)]
    have := hE.gamma_mono (show j₀ + 1 ≤ F.J + 1 by omega) le_rfl
    simp only [t]; linarith
  have hδ0' : δ ≤ F.γ (0 + 1) - F.γ 0 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδj : δ ≤ F.γ (j + 1) - F.γ j := le_trans (min_le_right _ _) (min_le_right _ _)
  -- the jet terms of `f_θ`
  have hqeqf : ∀ i ≤ F.J, ∀ ω : Freq d, 1 ≤ ‖ω‖ →
      p θ i ω = F.c θ i (dir ω) * ‖ω‖ ^ (-(2 * F.β) - γ' i) := by
    intro i hi ω hω
    rw [(hp θ i hi).2 ω hω, hγ'eq i (by omega), hexpo]
  have hqf : ∀ i ≤ F.J, SymbolBounds (p θ i) (2 * F.β + γ' i) := by
    intro i hi; rw [hγ'eq i (by omega)]; exact (hp θ i hi).1
  -- the jet terms of `∂_Δ f_θ`
  have hqeqg : ∀ i ≤ F.J, ∀ ω : Freq d, 1 ≤ ‖ω‖ →
      q i ω = dc i (dir ω) * ‖ω‖ ^ (-(2 * F.β) - γ' i) := by
    intro i hi ω hω
    rw [(hqs i hi).2 ω hω, hγ'eq i (by omega), hexpo]
  have hqg : ∀ i ≤ F.J, SymbolBounds (q i) (2 * F.β + γ' i) := by
    intro i hi; rw [hγ'eq i (by omega)]; exact (hqs i hi).1
  -- (E2): `v_{f_θ}`
  have hS0 : (range (F.J + 1)).filter (0 ≤ ·) = range (F.J + 1) :=
    filter_true_of_mem fun i _ => Nat.zero_le i
  obtain ⟨E₂, hE₂⟩ := locVar_jet_core hχ hχs hβ (Nat.zero_le F.J) hγ'0 hδ.le hδ2
    (hδγ 0 (Nat.zero_le _) hδ0') (ht 0 (Nat.zero_le _) hδ0') (F.c θ) hM (p θ) hqf hqeqf
    hfm.aestronglyMeasurable hfabs (CR := CR)
    (fun ω hω => by
      rw [hS0]
      have hjs : F.jetSum (F.c θ) ω = ∑ i ∈ range (F.J + 1), p θ i ω :=
        sum_congr rfl fun i hi => ((hp θ i (by simp at hi; omega)).2 ω hω).symm
      rw [← hjs, show -t = -2 * F.β - F.γ (F.J + 1) by simp only [t]; ring]
      exact hCR ω hω)
  -- (E1): `v_{∂_Δ f_θ}`
  obtain ⟨E₁, hE₁⟩ := locVar_jet_core hχ hχs hβ hj hγ'0 hδ.le hδ2 (hδγ j hj hδj) (ht j hj hδj)
    dc hMg q hqg hqeqg hgm.aestronglyMeasurable hgabs (CR := CRg)
    (fun ω hω => by
      have hfil : ∑ i ∈ (range (F.J + 1)).filter (j ≤ ·), q i ω = ∑ i ∈ range (F.J + 1), q i ω := by
        rw [sum_filter]
        refine sum_congr rfl fun i hi => ?_
        split_ifs with h
        · rfl
        · have hiJ : i ≤ F.J := by simp at hi; omega
          have hdir : ‖dir ω‖ = 1 := norm_dir (norm_pos_iff.1 (by linarith))
          rw [hqeqg i hiJ ω hω, hprev i (by omega) (dir ω) hdir, zero_mul]
      have hjs : F.jetSum dc ω = ∑ i ∈ range (F.J + 1), q i ω :=
        sum_congr rfl fun i hi => ((hqs i (by simp at hi; omega)).2 ω hω).symm
      rw [hfil, ← hjs, show -t = -2 * F.β - F.γ (F.J + 1) by simp only [t]; ring]
      exact hCRg ω hω)
  refine ⟨P, δ, E₁, E₂, 1, hP, hδ, fun k hk => ?_, fun k hk => ?_⟩
  · have := hE₂ k hk
    rw [hγ'eq 0 (Nat.zero_le _), hE.gamma_zero, sub_zero] at this
    exact this
  · have := hE₁ k hk
    rw [hγ'eq j (by omega)] at this
    exact this

variable (F) [DecidableEq (Freq d)]

/-- **Theorem `thm:fisher` (Fisher information along the jet), final form.** For the genuine operator
`𝒜 = 𝓒^{-1/2}(∂_Δ𝓒)𝓒^{-1/2}` on the spectral space (≅ Gaussian space) of a bounded open set `D` and
`𝓘_∞(θ)[Δ] = fisherInfoJet F θ g D`:
(a) if `∂_Δ M_d(θ) ≠ 0` and `D ≠ ∅`, then `𝓘_∞(θ)[Δ] = ∞`;
(b) if `∂_Δ M_d(θ) = 0`, then `𝓘_∞(θ)[Δ] ≤ C_D ∫ s_Δ² dω < ∞`.
Remaining inputs (part (a) only): the symbol bounds of the cut-off jet terms of `f_θ` (`CutoffSymbolBounds`, shared
with Theorem `thm:dichotomy`) and of `∂_Δ f_θ` (`FisherCutoffSymbolBounds`). -/
theorem thm_fisher_of_symbols (hA : F.AssumptionA) (hB : F.AssumptionB1) {θ : Θ}
    (hfe : ∀ ω, F.f θ (-ω) = F.f θ ω) (hfm : Measurable (F.f θ)) {g : Freq d → ℝ} (hgm : Measurable g)
    (hge : ∀ ω, g (-ω) = g ω) {Ks : ℝ} (hg : ∀ ω, |g ω| ≤ Ks * F.f θ ω) {dc : ℕ → Freq d → ℝ}
    (hexp : F.IsExpansion g dc) (hdc : ∀ j ≤ F.J, ContinuousOn (dc j) (Metric.sphere 0 1))
    {D : Set (Freq d)} (hD : Bornology.IsBounded D) (hDo : IsOpen D) :
    ((∃ j ≤ F.J, ∃ y : Freq d, ‖y‖ = 1 ∧ dc j y ≠ 0) → D.Nonempty → F.CutoffSymbolBounds →
        F.FisherCutoffSymbolBounds dc → fisherInfoJet F θ g D = ⊤) ∧
      ((∀ j ≤ F.J, ∀ y : Freq d, ‖y‖ = 1 → dc j y = 0) →
        ∃ CD : ℝ≥0, fisherInfoJet F θ g D ≤ CD * ∫⁻ ω, ENNReal.ofReal ((g ω / F.f θ ω) ^ 2) ∧
          ∫⁻ ω, ENNReal.ofReal ((g ω / F.f θ ω) ^ 2) < ⊤) := by
  have h := thm_fisher_final F hA hB hfe hfm hgm hge hg hexp hdc hD hDo
  refine ⟨fun hjet hne hsym hsymg => h.1 hjet hne ?_, h.2⟩
  have hexp' := hexp
  exact fisherLocVarExpansions_of_symbols hA hB hfm hgm hg hexp' hdc hsym hsymg

/-- **`𝓘_∞(θ)[Δ] = ∞` exactly along the jet** (`D` bounded open nonempty, under the symbol bounds). -/
theorem thm_fisher_of_symbols_iff (hA : F.AssumptionA) (hB : F.AssumptionB1) {θ : Θ}
    (hfe : ∀ ω, F.f θ (-ω) = F.f θ ω) (hfm : Measurable (F.f θ)) {g : Freq d → ℝ} (hgm : Measurable g)
    (hge : ∀ ω, g (-ω) = g ω) {Ks : ℝ} (hg : ∀ ω, |g ω| ≤ Ks * F.f θ ω) {dc : ℕ → Freq d → ℝ}
    (hexp : F.IsExpansion g dc) (hdc : ∀ j ≤ F.J, ContinuousOn (dc j) (Metric.sphere 0 1))
    {D : Set (Freq d)} (hD : Bornology.IsBounded D) (hDo : IsOpen D) (hne : D.Nonempty)
    (hsym : F.CutoffSymbolBounds) (hsymg : F.FisherCutoffSymbolBounds dc) :
    fisherInfoJet F θ g D = ⊤ ↔ ∃ j ≤ F.J, ∃ y : Freq d, ‖y‖ = 1 ∧ dc j y ≠ 0 := by
  have h := thm_fisher_of_symbols F hA hB hfe hfm hgm hge hg hexp hdc hD hDo
  refine ⟨fun htop => ?_, fun hjet => h.1 hjet hne hsym hsymg⟩
  by_contra hno
  push Not at hno
  obtain ⟨CD, h1, h2⟩ := h.2 hno
  have := lt_of_le_of_lt h1 (ENNReal.mul_lt_top ENNReal.coe_lt_top h2)
  rw [htop] at this
  exact lt_irrefl _ this

end Microergodic
