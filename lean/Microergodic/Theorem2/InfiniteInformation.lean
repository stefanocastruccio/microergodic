import Mathlib
import Microergodic.Theorem2.FisherJet
import Microergodic.Theorem1.TaperedCosinesBessel
import GaussianLean.FisherInformation.Diagonal

/-!
# Theorem `thm:fisher` II: part (a), `𝓘_∞(θ)[Δ] = ∞` when `∂_Δ M_d(θ) ≠ 0`
(paper: proof of Theorem `thm:fisher`(a), which repeats the singularity half of
Theorem `thm:dichotomy` — *Bessel bound*, *The diagonal entries*, *Divergence* — with `∂_Δ f_θ` in place of
`f_θ' - f_θ`)

Let `j* = min{j : ∂_Δ c_j(θ,·) ≢ 0}`, so `2γ_{j*} ≤ d`. On the normalized tapered cosines `𝐞_k` (a Bessel sequence),
`⟨𝒜𝐞_k, 𝐞_k⟩ = {∂_Δ c_{j*}(k/|k|)/c_0(k/|k|)}|k|^{-γ_{j*}} + O(|k|^{-γ_{j*}-δ'})`; summing the squares over a cone on
which `|∂_Δ c_{j*}|` is bounded below diverges, while the Bessel bound gives `∑_k ⟨𝒜𝐞_k,𝐞_k⟩² ≤ B_* ‖𝒜‖²_HS`.

The inputs are collected, as in `TaperedModel` for Theorem `thm:dichotomy`, in
* `FisherTaperFrame`: unit vectors `𝐞_k` of the spectral space with the Gram matrix of the cosine form of `f_θ`, and
  the diagonal identity `⟨𝒜𝐞_k, 𝐞_k⟩ = Q_{∂_Δ f}(ψ_k)/Q_f(ψ_k)` (definition of `𝐞_k = ψ̂_k/Q_f(ψ_k)^{1/2}` and of `𝒜`);
* `FisherSymbolExpansions`: the expansions `v_f(k) = P c_0(k/|k|)|k|^{-2β} + O(|k|^{-2β-δ})` and
  `v_{∂_Δ f}(k) = P ∂_Δ c_{j*}(k/|k|)|k|^{-2β-γ_{j*}} + O(|k|^{-2β-γ_{j*}-δ})` that Lemma `lem:smooth` gives for the
  cut-off jet terms (with Lemma `lem:peetre` for the remainder) — the same input as `JetFamily.LocVarExpansions`
  of Theorem `thm:dichotomy`, with `f_θ' - f_θ` replaced by `∂_Δ f_θ`.
`Microergodic/Theorem2/GenuineVectors.lean` constructs the frame (genuine tapered cosines `taperVec`), so only the expansions remain.
Everything else is proved: the bounds of `c_0` and `∂_Δ c_{j*}` on the sphere (compactness), Lemma `lem:loc` for
the tapered cosines, the Schur test and the Bessel/Hilbert–Schmidt
step (`tapered_cosines_bessel`), the reduction of the diagonal entries to the localized variances for a `∂_Δ f` of
any sign (`fisher_diag_asymptotics`, by the perturbation `f + ε ∂_Δ f`), evenness of `∂_Δ c_{j*}`, the cone, and the
lattice divergence (`not_summable_cone`).
-/

namespace Microergodic

open GaussianLean MeasureTheory Filter Topology Real
open scoped ENNReal NNReal InnerProductSpace

set_option linter.unusedSectionVars false

variable {d : ℕ} [DecidableEq (Freq d)] {Θ : Type*} (F : JetFamily Θ d)

/-- The normalized tapered cosines in the spectral space of `f_θ` on `U`, for the window `A = χ̂` and the lattice
`k = a m`: unit vectors with the Gram matrix of the cosine form of `f_θ`, on which the diagonal entries of
`𝒜 = fisherOpJet` are `Q_{∂_Δ f}(ψ_k)/Q_f(ψ_k)`. -/
structure FisherTaperFrame {θ : Θ} {g : Freq d → ℝ} (h : F.FisherRegular θ g) (U : Set (Freq d))
    [IsFiniteMeasure (spectralMeasure volume (F.f θ))] (A : Freq d → ℂ) (a : ℝ) where
  /-- the normalized tapered cosines `𝐞_k = ψ̂_k / Q_f(ψ_k)^{1/2}`, `k = a m` -/
  e : (Fin d → ℤ) → spectralSpace (spectralMeasure volume (F.f θ)) U
  he : ∀ m, ‖e m‖ = 1
  /-- the Gram matrix of the `𝐞_k` is the normalized cosine form of `f_θ` -/
  gram : ∀ m m', |⟪e m, e m'⟫_ℝ| ≤
    ‖GaussianLean.cosForm (F.f θ) A (latticePt d a m) (latticePt d a m')‖ /
      √(GaussianLean.cosDiag (F.f θ) A (latticePt d a m) * GaussianLean.cosDiag (F.f θ) A (latticePt d a m'))
  /-- `⟨𝒜𝐞_k, 𝐞_k⟩ = Q_{∂_Δ f}(ψ_k)/Q_f(ψ_k)` -/
  diag : ∀ m, ⟪fisherOpJet F h U (e m), e m⟫_ℝ =
    GaussianLean.cosDiag g A (latticePt d a m) / GaussianLean.cosDiag (F.f θ) A (latticePt d a m)

/-- **The symbol expansions of the localized variances** for the window `A` (Lemma `lem:smooth` applied to the cut-off
jet terms of `f_θ` and of `∂_Δ f_θ`, Lemma `lem:peetre` for the remainders): at the first index `j` with
`∂_Δ c_j ≢ 0`, for `|k| ≥ K₁`,
`|v_f(k) - P c_0(k/|k|)|k|^{-2β}| ≤ E₂|k|^{-2β-δ}` and `|v_{∂_Δ f}(k) - P ∂_Δ c_j(k/|k|)|k|^{-2β-γ_j}| ≤ E₁|k|^{-2β-γ_j-δ}`.
Same shape as `JetFamily.LocVarExpansions` of Theorem `thm:dichotomy` (`Microergodic/Theorem1/GenuineField.lean`), with `f_θ' - f_θ`
replaced by `∂_Δ f_θ`. -/
def FisherSymbolExpansions (θ : Θ) (g : Freq d → ℝ) (dc : ℕ → Freq d → ℝ) (A : Freq d → ℂ) : Prop :=
  ∀ j ≤ F.J, (∀ i < j, ∀ y : Freq d, ‖y‖ = 1 → dc i y = 0) → (∃ y : Freq d, ‖y‖ = 1 ∧ dc j y ≠ 0) →
    ∃ P δ E₁ E₂ K₁ : ℝ, 0 < P ∧ 0 < δ ∧
      (∀ k, K₁ ≤ ‖k‖ → |GaussianLean.locVar (F.f θ) A k - P * F.c θ 0 (dir k) * ‖k‖ ^ (-(2 * F.β))| ≤
        E₂ * ‖k‖ ^ (-(2 * F.β) - δ)) ∧
      (∀ k, K₁ ≤ ‖k‖ → |GaussianLean.locVar g A k - P * dc j (dir k) * ‖k‖ ^ (-(2 * F.β) - F.γ j)| ≤
        E₁ * ‖k‖ ^ (-(2 * F.β) - F.γ j - δ))

omit [DecidableEq (Freq d)] in
lemma fi_hsSqWith_eq_hsNormSq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ι : Type*} (b : HilbertBasis ι ℝ H) (A : H →L[ℝ] H) : hsSqWith b A = hsNormSq A := by
  rw [hsNormSq_eq b, hsSqWith]
  refine tsum_congr fun j => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- **Theorem `thm:fisher`(a)**: if `∂_Δ M_d(θ) ≠ 0`, then `‖𝒜‖²_HS = ∞`, i.e. `𝓘_∞(θ)[Δ] = ∞`, on every bounded
`U` carrying a tapered-cosine frame and the symbol expansions. No sign condition on `∂_Δ c_{j*}` and no positivity of
`∂_Δ c_0` are needed. -/
theorem fisher_infinite (hA : F.AssumptionA) (hB : F.AssumptionB1) {θ : Θ} (hfe : ∀ ω, F.f θ (-ω) = F.f θ ω)
    {g : Freq d → ℝ} (h : F.FisherRegular θ g) (hge : ∀ ω, g (-ω) = g ω) {dc : ℕ → Freq d → ℝ}
    (hexp : F.IsExpansion g dc) (hdc : ∀ j ≤ F.J, ContinuousOn (dc j) (Metric.sphere 0 1))
    (hjet : ∃ j ≤ F.J, ∃ y : Freq d, ‖y‖ = 1 ∧ dc j y ≠ 0) {U : Set (Freq d)}
    [IsFiniteMeasure (spectralMeasure volume (F.f θ))] {A : Freq d → ℂ} (hAd : GaussianLean.RapidDecay A)
    (hAc : Continuous A) (hA0 : ∃ η, A η ≠ 0) {a : ℝ} (ha : 0 < a) (T : FisherTaperFrame F h U A a)
    (hsym : FisherSymbolExpansions F θ g dc A) :
    hsNormSq (fisherOpJet F h U) = ⊤ ∧ fisherInfoJet F θ g U = ⊤ := by
  classical
  set 𝒜 := fisherOpJet F h U
  have hfm : AEStronglyMeasurable (F.f θ) := h.2.1.aestronglyMeasurable
  have hgm : AEStronglyMeasurable g := h.2.2.1.aestronglyMeasurable
  obtain ⟨c, C, hc, hlow, hup⟩ := hA.fiBounds θ
  have hfpos := JetFamily.fi_pos_of_assumptionA hA θ
  obtain ⟨Bs, hBs⟩ := h.2.2.2.2
  have hg : ∀ ω, |g ω| ≤ Bs * F.f θ ω := fun ω => by
    have := hBs ω
    rw [abs_div, abs_of_pos (hfpos ω), div_le_iff₀ (hfpos ω)] at this
    exact this
  -- Bessel bound
  obtain ⟨K₀, B, hBes⟩ := tapered_cosines_bessel (stdHilbertBasis ℝ _) 𝒜 hc hlow hup hfm hAd hAc hA0 ha
    T.e T.he T.gram
  rw [fi_hsSqWith_eq_hsNormSq] at hBes
  -- the first index `j*` with `∂_Δ c_{j*} ≢ 0`
  have hspec := Nat.find_spec hjet
  have hmin : ∀ i < Nat.find hjet, ¬ (i ≤ F.J ∧ ∃ y : Freq d, ‖y‖ = 1 ∧ dc i y ≠ 0) :=
    fun i hi => Nat.find_min hjet hi
  generalize Nat.find hjet = js at hspec hmin
  obtain ⟨hjsJ, hjsy⟩ := hspec
  have hprev : ∀ i < js, ∀ y : Freq d, ‖y‖ = 1 → dc i y = 0 := by
    intro i hi y hy
    have := hmin i hi
    push Not at this
    exact this (by omega) y hy
  obtain ⟨P, δ, E₁, E₂, K₁, hP, hδ, hEf, hEg⟩ := hsym js hjsJ hprev hjsy
  have hβ : 0 ≤ 2 * F.β := by
    have := hA.beta_gt
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  -- bounds for `c_0` and `∂_Δ c_{j*}` on the sphere (compactness), extended to `k = 0`
  obtain ⟨y, hy, -⟩ := id hjsy
  have hsne : (Metric.sphere (0 : Freq d) 1).Nonempty := ⟨y, by simpa using hy⟩
  have hcpt := isCompact_sphere (0 : Freq d) 1
  obtain ⟨y₀', hy₀', hmin⟩ := hcpt.exists_isMinOn hsne (hB.coeff_cont θ 0 (Nat.zero_le _))
  obtain ⟨y₁, hy₁, hmax⟩ := hcpt.exists_isMaxOn hsne (hB.coeff_cont θ 0 (Nat.zero_le _))
  obtain ⟨D, hD⟩ := hcpt.exists_bound_of_continuousOn (hdc js hjsJ)
  set mm := F.c θ 0 y₀'
  have hmm : 0 < mm := hB.c0_pos θ y₀' (by simpa using hy₀')
  have hsph : ∀ k : Freq d, k ≠ 0 → dir k ∈ Metric.sphere (0 : Freq d) 1 := fun k hk => by
    simpa using norm_dir hk
  set c₀ : Freq d → ℝ := fun k => if k = 0 then mm else F.c θ 0 (dir k)
  set Δk : Freq d → ℝ := fun k => if k = 0 then 0 else dc js (dir k)
  have hc₀ : ∀ k, mm ≤ c₀ k := fun k => by
    by_cases hk : k = 0
    · simp [c₀, hk]
    · simp only [c₀, hk]; exact hmin (hsph k hk)
  have hc₀' : ∀ k, c₀ k ≤ max mm (F.c θ 0 y₁) := fun k => by
    by_cases hk : k = 0
    · simp [c₀, hk]
    · simp only [c₀, hk]; exact le_trans (hmax (hsph k hk)) (le_max_right _ _)
  have hΔ : ∀ k, |Δk k| ≤ max D 0 := fun k => by
    by_cases hk : k = 0
    · simp [Δk, hk]
    · simp only [Δk, hk]
      have := hD _ (hsph k hk)
      rw [Real.norm_eq_abs] at this
      exact le_trans this (le_max_left _ _)
  have hne0 : ∀ k : Freq d, 1 ≤ ‖k‖ → k ≠ 0 := fun k hk h0 => by
    rw [h0, norm_zero] at hk; linarith
  have hγ0 : 0 ≤ F.γ js := by
    rcases Nat.eq_zero_or_pos js with h0 | h0
    · rw [h0, hB.exponents.gamma_zero]
    · have := hB.exponents.lt_of_lt 0 js h0 (by omega)
      rw [hB.exponents.gamma_zero] at this; exact this.le
  have hEf' : ∀ k : Freq d, max K₁ 1 ≤ ‖k‖ →
      |GaussianLean.locVar (F.f θ) A k - P * c₀ k * ‖k‖ ^ (-(2 * F.β))| ≤ E₂ * ‖k‖ ^ (-(2 * F.β) - δ) := by
    intro k hk
    have hk0 := hne0 k (le_trans (le_max_right _ _) hk)
    simp only [c₀, hk0]
    exact hEf k (le_trans (le_max_left _ _) hk)
  have hEg' : ∀ k : Freq d, max K₁ 1 ≤ ‖k‖ →
      |GaussianLean.locVar g A k - P * Δk k * ‖k‖ ^ (-(2 * F.β) - F.γ js)| ≤
        E₁ * ‖k‖ ^ (-(2 * F.β) - F.γ js - δ) := by
    intro k hk
    have hk0 := hne0 k (le_trans (le_max_right _ _) hk)
    simp only [Δk, hk0]
    exact hEg k (le_trans (le_max_left _ _) hk)
  obtain ⟨Rd', Kd, hasym'⟩ := fisher_diag_asymptotics hβ hc hlow hup hfm hgm hfe hge hg hAd hAc hA0 hP hmm
    (by linarith) c₀ Δk hc₀ hc₀' hΔ hEf' hEg'
  set Rd := max Rd' 1
  have hasym : ∀ k : Freq d, Rd ≤ ‖k‖ → |GaussianLean.cosDiag g A k / GaussianLean.cosDiag (F.f θ) A k -
      dc js (dir k) / F.c θ 0 (dir k) * ‖k‖ ^ (-F.γ js)| ≤ Kd * ‖k‖ ^ (-F.γ js - δ) := by
    intro k hk
    have hk0 := hne0 k (le_trans (le_max_right _ _) hk)
    have := hasym' k (le_trans (le_max_left _ _) hk)
    simp only [c₀, Δk, hk0] at this
    exact this
  set t : (Fin d → ℤ) → ℝ := fun m => ⟪𝒜 (T.e m), T.e m⟫_ℝ
  -- `2 γ_{j*} ≤ d`
  have hγ : 2 * F.γ js ≤ d := by
    rcases Nat.lt_or_eq_of_le hjsJ with hlt | heq
    · have := hB.exponents.lt_of_lt js F.J hlt (by omega)
      linarith [hB.exponents.gamma_J_le]
    · rw [heq]; exact hB.exponents.gamma_J_le
  -- `d ≥ 1`
  obtain ⟨y₀, hy₀, -⟩ := id hjsy
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · subst h0
      have : y₀ = 0 := Subsingleton.elim _ _
      rw [this, norm_zero] at hy₀; exact absurd hy₀ zero_ne_one
    · exact h0
  set i₀ : Fin d := ⟨0, hd⟩
  -- the cone
  set Δ : Freq d → ℝ := dc js
  have hΔcont : ContinuousOn Δ (Metric.sphere 0 1) := hdc js hjsJ
  have hΔeven : ∀ y : Freq d, ‖y‖ = 1 → Δ (-y) = Δ y :=
    F.coeff_even hB.exponents hge hexp js hjsJ
  obtain ⟨V, hVo, hVcone, ⟨v, hvV, hv0⟩, c', hc', hV⟩ :=
    exists_cone i₀ hΔcont (hB.coeff_cont θ 0 (Nat.zero_le _)) (hB.c0_pos θ) hΔeven hjsy
  -- the cutoff where the error term is at most half the leading term
  have hev : ∀ᶠ x : ℝ in atTop, (|Kd| + 1) * x ^ (-δ) < c' / 2 := by
    have := (tendsto_rpow_neg_atTop hδ).const_mul (|Kd| + 1)
    rw [mul_zero] at this
    exact this.eventually (gt_mem_nhds (by positivity))
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.1 hev
  set R := max (max K₀ Rd) (max R₁ 1)
  set S : Set (Fin d → ℤ) := {m | K₀ ≤ ‖latticePt d a m‖}
  have hSmem : ∀ m, latticePt d a m ∈ V → R ≤ ‖latticePt d a m‖ → m ∈ S := fun m _ hR =>
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR
  have hlow' : ∀ m, latticePt d a m ∈ V → R ≤ ‖latticePt d a m‖ →
      c' / 2 * ‖latticePt d a m‖ ^ (-F.γ js) ≤ |t m| := by
    intro m hm hR
    set k := latticePt d a m
    have hKd : Rd ≤ ‖k‖ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR
    have hR₁' : R₁ ≤ ‖k‖ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hR
    have h1 : 1 ≤ ‖k‖ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hR
    have hkpos : 0 < ‖k‖ := by linarith
    have ha' := hasym k hKd
    have htm : t m = GaussianLean.cosDiag g A k / GaussianLean.cosDiag (F.f θ) A k := T.diag m
    rw [← htm] at ha'
    have hG := (hV k hm).2.2
    have hpow : 0 < ‖k‖ ^ (-F.γ js) := Real.rpow_pos_of_pos hkpos _
    have hsplit : ‖k‖ ^ (-F.γ js - δ) = ‖k‖ ^ (-F.γ js) * ‖k‖ ^ (-δ) := by
      rw [sub_eq_add_neg, Real.rpow_add hkpos]
    have herr : Kd * ‖k‖ ^ (-F.γ js - δ) ≤ c' / 2 * ‖k‖ ^ (-F.γ js) := by
      rw [hsplit]
      have := hR₁ ‖k‖ hR₁'
      have hCabs : Kd ≤ |Kd| + 1 := by linarith [le_abs_self Kd]
      have hδpos : 0 < ‖k‖ ^ (-δ) := Real.rpow_pos_of_pos hkpos _
      calc Kd * (‖k‖ ^ (-F.γ js) * ‖k‖ ^ (-δ)) ≤ (|Kd| + 1) * (‖k‖ ^ (-F.γ js) * ‖k‖ ^ (-δ)) :=
            mul_le_mul_of_nonneg_right hCabs (by positivity)
        _ = ‖k‖ ^ (-F.γ js) * ((|Kd| + 1) * ‖k‖ ^ (-δ)) := by ring
        _ ≤ ‖k‖ ^ (-F.γ js) * (c' / 2) := mul_le_mul_of_nonneg_left this.le hpow.le
        _ = c' / 2 * ‖k‖ ^ (-F.γ js) := by ring
    set L := Δ (dir k) / F.c θ 0 (dir k) * ‖k‖ ^ (-F.γ js)
    have hL : c' * ‖k‖ ^ (-F.γ js) ≤ |L| := by
      simp only [L, abs_mul, abs_of_pos hpow]
      exact mul_le_mul_of_nonneg_right hG hpow.le
    have := abs_sub_abs_le_abs_sub L (t m)
    rw [abs_sub_comm] at this
    linarith
  have hdiv := not_summable_cone ha hVo hVcone hvV hv0 hγ R S hSmem t (by positivity : 0 < c' / 2) hlow'
  -- the Hilbert–Schmidt norm is infinite
  have hHS : hsNormSq 𝒜 = ⊤ := by
    by_contra hfin
    apply hdiv
    have hBfin : (B : ℝ≥0∞) * hsNormSq 𝒜 ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top hfin
    apply summable_of_sum_le (c := ((B : ℝ≥0∞) * hsNormSq 𝒜).toReal)
    · intro m
      by_cases hm : m ∈ S
      · rw [Set.indicator_of_mem hm]; positivity
      · rw [Set.indicator_of_notMem hm]; exact le_rfl
    · intro u
      have hfil : ∑ m ∈ u, S.indicator (fun m => t m ^ 2) m = ∑ m ∈ u.filter (· ∈ S), t m ^ 2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases hm : m ∈ S
        · rw [Set.indicator_of_mem hm, ite_eq_left hm]
        · rw [Set.indicator_of_notMem hm, ite_eq_right hm]
      rw [hfil]
      have hb := hBes (u.filter (· ∈ S)) (fun m hm => (Finset.mem_filter.1 hm).2)
      rw [← ENNReal.ofReal_sum_of_nonneg (fun m _ => sq_nonneg (t m))] at hb
      exact (ENNReal.ofReal_le_iff_le_toReal hBfin).1 hb
  refine ⟨hHS, ?_⟩
  rw [fisherInfoJet_eq F h U, hHS]
  exact ENNReal.mul_top (by norm_num)

end Microergodic
