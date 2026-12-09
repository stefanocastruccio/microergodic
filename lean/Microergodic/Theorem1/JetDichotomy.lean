import Mathlib
import Microergodic.Theorem1.LocVarExpansions
import GaussianLean.Fourier.HomogeneousSymbols

/-!
# Theorem `thm:dichotomy` from the paper's hypotheses: `C²` jet coefficients give the symbol bounds
(paper: Assumption `ass:B`: "the coefficients `c_j(θ, ·)` are twice continuously
differentiable functions on the unit sphere"; the paper)

* `JetFamily.CoeffC2`: the regularity of Assumption `ass:B` — `ω ↦ c_j(θ, ω/|ω|)` is `C²` on `{ω ≠ 0}`.
* `JetFamily.AssumptionB_paper`: Assumption `ass:B` with (B1), exactly as in the paper (`C²` coefficients, `c_0 > 0`,
  exponents, (B1)); `AssumptionB_paper.toB1` (continuity of the coefficients follows from `C²`).
* `cutoffSymbolBounds_of_coeffC2`: `CoeffC2 → CutoffSymbolBounds`, via `GaussianLean.symbolBounds_cutoffTerm`.
* `thm_dichotomy_complete`, `thm_dichotomy_complete_iff`, `isMicroergodic_iff_factorsThrough_jet_complete`:
  Theorem `thm:dichotomy` and its microergodic corollary under Assumption `ass:A`, (B1), `C²` coefficients and
  measurable even spectral densities — no remaining analytic hypothesis (integrability of the densities is derived
  from Assumption `ass:A`, `integrable_of_assumptionA`). The `_paper` variants take `AssumptionB_paper`.
-/

namespace Microergodic

open GaussianLean MeasureTheory Bornology Metric Filter Topology
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

variable {d : ℕ} {Θ : Type*}

/-- **`C²` coefficients on the sphere** (Assumption `ass:B`): for every `θ` and `j ≤ J`,
the `0`-homogeneous extension `ω ↦ c_j(θ, ω/|ω|)` is `C²` on `ℝ^d ∖ {0}`.

This is equivalent to `c_j(θ, ·) ∈ C²(S^{d-1})` in the manifold sense. The map `dir : ω ↦ ω/|ω|` is a smooth
submersion of `ℝ^d ∖ {0}` onto `S^{d-1}` with smooth right inverse the inclusion `ι : S^{d-1} ↪ ℝ^d ∖ {0}`
(`dir ∘ ι = id`). Hence if `c ∈ C²(S^{d-1})` then `c ∘ dir` is `C²` (composition with a smooth map), and conversely
if `c ∘ dir` is `C²` then `c = (c ∘ dir) ∘ ι` is `C²` on the embedded submanifold `S^{d-1}`. Since the coefficients are
only ever evaluated at directions (`jetSum`, `jetMap`), this is the cleanest faithful statement in `ℝ^d`.
`coeffC2_of_contDiffOn_nhds` gives the other usual formulation (a `C²` extension to an open neighbourhood). -/
def JetFamily.CoeffC2 (F : JetFamily Θ d) : Prop :=
  ∀ θ, ∀ j ≤ F.J, ContDiffOn ℝ 2 (fun ω => F.c θ j (dir ω)) (puncture (Freq d))

/-- `dir` is smooth on `{ω ≠ 0}`. -/
lemma contDiffOn_dir : ContDiffOn ℝ 2 (dir (d := d)) (puncture (Freq d)) := by
  intro x hx
  have hx' : x ≠ 0 := hx
  have hn : ContDiffAt ℝ 2 (fun ω : Freq d => ‖ω‖⁻¹) x :=
    (contDiffAt_norm ℝ hx').inv (norm_ne_zero_iff.2 hx')
  exact (hn.smul contDiffAt_id).contDiffWithinAt

/-- **Assumption `ass:B` with (B1), as stated in the paper** (the paper): exponents
`0 = γ_0 < ⋯ < γ_J ≤ d/2 < γ_{J+1}`, coefficients `c_j(θ, ·) ∈ C²(S^{d-1})`, `c_0 > 0`, and the expansion with
remainder bound (B1). -/
structure JetFamily.AssumptionB_paper (F : JetFamily Θ d) : Prop where
  exponents : F.Exponents
  coeff_C2 : F.CoeffC2
  c0_pos : ∀ θ, ∀ y : Freq d, ‖y‖ = 1 → 0 < F.c θ 0 y
  expansion : ∀ θ, F.IsExpansion (F.f θ) (F.c θ)

/-- `C²` coefficients are continuous on the sphere. -/
theorem JetFamily.CoeffC2.continuousOn {F : JetFamily Θ d} (hC : F.CoeffC2) (θ : Θ) {j : ℕ} (hj : j ≤ F.J) :
    ContinuousOn (F.c θ j) (sphere 0 1) := by
  refine ((hC θ j hj).continuousOn.mono sphere_subset_puncture).congr fun y hy => ?_
  have : ‖y‖ = 1 := by simpa using hy
  simp only [dir_of_norm_one this]

/-- The paper's Assumption `ass:B` implies the (weaker) `AssumptionB1` used in the formalization. -/
theorem JetFamily.AssumptionB_paper.toB1 {F : JetFamily Θ d} (hB : F.AssumptionB_paper) : F.AssumptionB1 :=
  ⟨hB.exponents, fun θ _ hj => hB.coeff_C2.continuousOn θ hj, hB.c0_pos, hB.expansion⟩

/-- **The symbol bounds of the cut-off jet terms from `C²` coefficients** (the paper):
`p_{θ,j} = (1 - η₀) c_j(θ, ω/|ω|) |ω|^{-2β-γ_j}`. -/
theorem cutoffSymbolBounds_of_coeffC2 {F : JetFamily Θ d} (hA : F.AssumptionA) (hE : F.Exponents)
    (hC : F.CoeffC2) : F.CutoffSymbolBounds := by
  refine ⟨fun θ j => cutoffTerm (fun ω => F.c θ j (dir ω)) (2 * F.β + F.γ j), fun θ j hj => ?_⟩
  have ha : 0 ≤ 2 * F.β + F.γ j := by
    have h1 := hA.beta_gt
    have h2 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have h3 := hE.gamma_nonneg j (by omega)
    linarith
  obtain ⟨h1, -, h3⟩ := symbolBounds_cutoffTerm (g := fun ω : Freq d => F.c θ j (dir ω))
    (fun t ht x => by simp only [dir_smul ht]) (hC θ j hj) ha
  refine ⟨h1, fun ω hω => ?_⟩
  show cutoffTerm _ _ ω = _
  rw [h3 ω (by linarith), show -2 * F.β - F.γ j = -(2 * F.β + F.γ j) by ring]

/-! ### Theorem `thm:dichotomy` under the paper's hypotheses -/

variable {F : JetFamily Θ d}

/-- **Theorem `thm:dichotomy` (Jet dichotomy), complete form.** Under Assumption `ass:A`, (B1), `C²` jet
coefficients on the sphere (Assumption `ass:B`), and measurable even spectral densities (integrability is derived
from `ass:A`): for bounded `D`, equal `d`-jets give equivalent restricted laws of the genuine stationary Gaussian
fields, and different `d`-jets give mutually singular restricted laws when `D` has nonempty interior. -/
theorem thm_dichotomy_complete (hA : F.AssumptionA) (hB : F.AssumptionB1) (hC : F.CoeffC2)
    (heven : ∀ θ ω, F.f θ (-ω) = F.f θ ω) (hmeas : ∀ θ, Measurable (F.f θ))
    (θ θ' : Θ) {D : Set (Freq d)} (hD : IsBounded D) :
    (F.jetMap θ = F.jetMap θ' → LawEquiv (fieldLawOfDensity F.f
        (integrable_of_assumptionA F hA fun θ => (hmeas θ).aestronglyMeasurable)) θ θ' D) ∧
      (F.jetMap θ ≠ F.jetMap θ' → (interior D).Nonempty →
        LawSingular (fieldLawOfDensity F.f
          (integrable_of_assumptionA F hA fun θ => (hmeas θ).aestronglyMeasurable)) θ θ' D) :=
  thm_dichotomy_of_symbols hA hB heven hmeas _ (cutoffSymbolBounds_of_coeffC2 hA hB.exponents hC) θ θ' hD

/-- Theorem `thm:dichotomy`, complete form, as two equivalences (`D` bounded with nonempty interior). -/
theorem thm_dichotomy_complete_iff (hA : F.AssumptionA) (hB : F.AssumptionB1) (hC : F.CoeffC2)
    (heven : ∀ θ ω, F.f θ (-ω) = F.f θ ω) (hmeas : ∀ θ, Measurable (F.f θ))
    (θ θ' : Θ) {D : Set (Freq d)} (hD : IsBounded D) (hDi : (interior D).Nonempty) :
    (LawEquiv (fieldLawOfDensity F.f
        (integrable_of_assumptionA F hA fun θ => (hmeas θ).aestronglyMeasurable)) θ θ' D ↔
          F.jetMap θ = F.jetMap θ') ∧
      (LawSingular (fieldLawOfDensity F.f
        (integrable_of_assumptionA F hA fun θ => (hmeas θ).aestronglyMeasurable)) θ θ' D ↔
          F.jetMap θ ≠ F.jetMap θ') :=
  thm_dichotomy_of_symbols_iff hA hB heven hmeas _ (cutoffSymbolBounds_of_coeffC2 hA hB.exponents hC)
    θ θ' hD hDi

/-- **Microergodic ⇔ function of the `d`-jet** (corollary of Theorem `thm:dichotomy`), complete form. -/
theorem isMicroergodic_iff_factorsThrough_jet_complete {α : Type*} (hA : F.AssumptionA) (hB : F.AssumptionB1)
    (hC : F.CoeffC2) (heven : ∀ θ ω, F.f θ (-ω) = F.f θ ω) (hmeas : ∀ θ, Measurable (F.f θ))
    {D : Set (Freq d)} (hD : IsBounded D) (hDi : (interior D).Nonempty) (g : Θ → α) :
    IsMicroergodic (fieldLawOfDensity F.f
        (integrable_of_assumptionA F hA fun θ => (hmeas θ).aestronglyMeasurable)) D g ↔
      Function.FactorsThrough g F.jetMap :=
  isMicroergodic_iff_factorsThrough_jet_of_symbols hA hB heven hmeas _
    (cutoffSymbolBounds_of_coeffC2 hA hB.exponents hC) hD hDi g

/-- Theorem `thm:dichotomy` with the paper's Assumption `ass:B` bundled (`AssumptionB_paper`). -/
theorem thm_dichotomy_paper (hA : F.AssumptionA) (hB : F.AssumptionB_paper)
    (heven : ∀ θ ω, F.f θ (-ω) = F.f θ ω) (hmeas : ∀ θ, Measurable (F.f θ))
    (θ θ' : Θ) {D : Set (Freq d)} (hD : IsBounded D) :
    (F.jetMap θ = F.jetMap θ' → LawEquiv (fieldLawOfDensity F.f
        (integrable_of_assumptionA F hA fun θ => (hmeas θ).aestronglyMeasurable)) θ θ' D) ∧
      (F.jetMap θ ≠ F.jetMap θ' → (interior D).Nonempty →
        LawSingular (fieldLawOfDensity F.f
          (integrable_of_assumptionA F hA fun θ => (hmeas θ).aestronglyMeasurable)) θ θ' D) :=
  thm_dichotomy_complete hA hB.toB1 hB.coeff_C2 heven hmeas θ θ' hD

/-- `thm_dichotomy_paper` as two equivalences. -/
theorem thm_dichotomy_paper_iff (hA : F.AssumptionA) (hB : F.AssumptionB_paper)
    (heven : ∀ θ ω, F.f θ (-ω) = F.f θ ω) (hmeas : ∀ θ, Measurable (F.f θ))
    (θ θ' : Θ) {D : Set (Freq d)} (hD : IsBounded D) (hDi : (interior D).Nonempty) :
    (LawEquiv (fieldLawOfDensity F.f
        (integrable_of_assumptionA F hA fun θ => (hmeas θ).aestronglyMeasurable)) θ θ' D ↔
          F.jetMap θ = F.jetMap θ') ∧
      (LawSingular (fieldLawOfDensity F.f
        (integrable_of_assumptionA F hA fun θ => (hmeas θ).aestronglyMeasurable)) θ θ' D ↔
          F.jetMap θ ≠ F.jetMap θ') :=
  thm_dichotomy_complete_iff hA hB.toB1 hB.coeff_C2 heven hmeas θ θ' hD hDi

/-- Microergodic corollary with the paper's Assumption `ass:B` bundled. -/
theorem isMicroergodic_iff_factorsThrough_jet_paper {α : Type*} (hA : F.AssumptionA)
    (hB : F.AssumptionB_paper) (heven : ∀ θ ω, F.f θ (-ω) = F.f θ ω) (hmeas : ∀ θ, Measurable (F.f θ))
    {D : Set (Freq d)} (hD : IsBounded D) (hDi : (interior D).Nonempty) (g : Θ → α) :
    IsMicroergodic (fieldLawOfDensity F.f
        (integrable_of_assumptionA F hA fun θ => (hmeas θ).aestronglyMeasurable)) D g ↔
      Function.FactorsThrough g F.jetMap :=
  isMicroergodic_iff_factorsThrough_jet_complete hA hB.toB1 hB.coeff_C2 heven hmeas hD hDi g

end Microergodic
