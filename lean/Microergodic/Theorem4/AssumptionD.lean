import Mathlib
import Microergodic.Theorem4.DischargedFacts

/-!
# Assumption `ass:D` (smoothness dependence) and the compatibility of the basis family
(paper: Assumption `ass:D`; Proposition `prop:onestep`: "with a basis compatible with `θ`")

**Assumption `ass:D`** (`AssD bF eF ℓ 𝓑 β γ γR`), clause by clause:
* "`β` ranges over an open interval `𝓑` containing the true value" (`isOpen`, `ordConnected`, `mem`);
* "for each `β' ∈ 𝓑` the basis `b_j(·; β')` satisfies Assumption `ass:C` with exponent `2β'` (the direction
  functions `e_i` may depend on `β'`)" (`basis`, with the paper's `C²` direction functions, `AssC2`);
* "with constants uniform on compact subsets of `𝓑`" (`bdd_unif`, `b0_unif`, `expansion_unif`: the constants of
  `ass:C` — the bound on `b_j`, the two-sided bound on `b_0`, the remainder constant of the expansion);
* "`‖ℓ_j(·; β')‖_{C²}` … locally uniform in `β'`" (`ell_unif`);
* "`β' ↦ b_j(ω; β')` is `C³`" (`smooth`);
* "the derivatives `∂^r_β b_j`, `r ≤ 3`, are bounded on `ℝ^d`, locally uniformly in `β`" (`deriv_bdd`);
* "`|∂^a_ω∂^r_β b_j(ω)| ≤ C|ω|^{-2β-γ_j-|a|}(1+log|ω|)^r` for `|ω| ≥ 1`, `|a| ≤ 2`" (`deriv_symbol`);
* "even functions `ℓ_j(·; β) ∈ C²(S^{d-1})`" (`ell_even`, `ell_C2`) "such that
  `∂_β b_j = {-2log|ω| + ℓ_j(ω/|ω|)}b_j + e_{j,1}` (`|ω| ≥ 1`), where
  `|∂^a_ω e_{j,1}(ω)| ≤ C|ω|^{-2β-γ_j-2-|a|}(1+log|ω|)` for `|ω| ≥ 1`, `|a| ≤ 2`" (`log_deriv`, with `e_{j,1}` the
  difference `ejOne`).

`C²(S^{d-1})` is formalized as in `AssC2` (`ω ↦ ℓ(ω/|ω|)` is `C²` on `{ω ≠ 0}`), and its norm as the supremum over the
sphere of the first three iterated derivatives of that `0`-homogeneous extension.

**Compatibility** (`ContModelD`): the family passes through the model's basis at the truth, `b_j(·; β) = b_j`
(`compat`), with direction functions `e_i(·; β) = e_i`; the density satisfies Assumptions `ass:A`–`ass:B` at the true
`β` for this basis (`ContModelPaper`). Consequences: `B_j(k; β) = B_j(k)`, `a_j(k; β) = a_j(k)` (`Bb_true`, `ab_true`),
`AssC2` at the truth (`ContModelD.assC2`).
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean Finset Metric
open scoped Real Topology

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d J : ℕ}

/-- `e_{j,1}(ω; β') = ∂_β b_j(ω; β') - {-2log|ω| + ℓ_j(ω/|ω|; β')}b_j(ω; β')`. -/
noncomputable def ejOne (bF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ) (β' : ℝ) (j : Fin (J + 1)) (ω : Freq d) : ℝ :=
  deriv (fun b => bF b j ω) β' - (-2 * Real.log ‖ω‖ + ℓ β' j (‖ω‖⁻¹ • ω)) * bF β' j ω

/-- **Assumption `ass:D`** (see the module docstring). -/
structure AssD (bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ) (𝓑 : Set ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ)
    (γR : ℝ) : Prop where
  isOpen : IsOpen 𝓑
  ordConnected : 𝓑.OrdConnected
  mem : β ∈ 𝓑
  /-- Assumption `ass:C` (with `C²` direction functions) at every `β' ∈ 𝓑`, exponent `2β'` -/
  basis : ∀ β' ∈ 𝓑, AssC2 (bF β') (eF β') β' γ γR
  /-- the bound on `b_j` of `ass:C`, locally uniform -/
  bdd_unif : ∀ Kc ⊆ 𝓑, IsCompact Kc → ∃ C, ∀ β' ∈ Kc, ∀ j ω, |bF β' j ω| ≤ C
  /-- the two-sided bound on `b_0` of `ass:C`, locally uniform -/
  b0_unif : ∀ Kc ⊆ 𝓑, IsCompact Kc → ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ ∀ β' ∈ Kc, ∀ ω,
    c₁ * (1 + ‖ω‖) ^ (-(2 * β')) ≤ bF β' 0 ω ∧ bF β' 0 ω ≤ c₂ * (1 + ‖ω‖) ^ (-(2 * β'))
  /-- the remainder constant of the expansion of `ass:C`, locally uniform -/
  expansion_unif : ∀ Kc ⊆ 𝓑, IsCompact Kc → ∃ C, ∀ β' ∈ Kc,
    ∃ T : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ, (∀ j, T j j = 1) ∧ (∀ i j, i < j → T j i = 0) ∧
      ∀ j, ∀ k ≤ 2, ∀ ω : Freq d, 1 ≤ ‖ω‖ →
        ‖iteratedFDeriv ℝ k (fun ω => bF β' j ω - ∑ i, T j i * jetTerm (eF β' i) (2 * β' + γ i) ω) ω‖ ≤
          C * ‖ω‖ ^ (-(2 * β' + γR) - k)
  /-- `β' ↦ b_j(ω; β')` is `C³` on `𝓑` -/
  smooth : ∀ j ω, ContDiffOn ℝ 3 (fun b => bF b j ω) 𝓑
  /-- `∂^r_β b_j`, `r ≤ 3`, bounded on `ℝ^d`, locally uniformly in `β` -/
  deriv_bdd : ∀ Kc ⊆ 𝓑, IsCompact Kc → ∃ C, ∀ r ≤ 3, ∀ β' ∈ Kc, ∀ j ω,
    |iteratedDeriv r (fun b => bF b j ω) β'| ≤ C
  /-- `|∂^a_ω∂^r_β b_j(ω)| ≤ C|ω|^{-2β-γ_j-|a|}(1+log|ω|)^r`, `|ω| ≥ 1`, `|a| ≤ 2`, `r ≤ 3` -/
  deriv_symbol : ∀ Kc ⊆ 𝓑, IsCompact Kc → ∃ C, ∀ r ≤ 3, ∀ β' ∈ Kc, ∀ j, ∀ a ≤ 2, ∀ ω : Freq d, 1 ≤ ‖ω‖ →
    ‖iteratedFDeriv ℝ a (fun ω => iteratedDeriv r (fun b => bF b j ω) β') ω‖ ≤
      C * ‖ω‖ ^ (-(2 * β' + γ j) - a) * (1 + Real.log ‖ω‖) ^ r
  /-- `ℓ_j(·; β')` is even -/
  ell_even : ∀ β' ∈ 𝓑, ∀ j y, ℓ β' j (-y) = ℓ β' j y
  /-- `ℓ_j(·; β') ∈ C²(S^{d-1})` -/
  ell_C2 : ∀ β' ∈ 𝓑, ∀ j, ContDiffOn ℝ 2 (fun ω => ℓ β' j (‖ω‖⁻¹ • ω)) (puncture (Freq d))
  /-- `‖ℓ_j(·; β')‖_{C²}` locally uniform -/
  ell_unif : ∀ Kc ⊆ 𝓑, IsCompact Kc → ∃ C, ∀ β' ∈ Kc, ∀ j, ∀ a ≤ 2, ∀ y ∈ sphere (0 : Freq d) 1,
    ‖iteratedFDeriv ℝ a (fun ω => ℓ β' j (‖ω‖⁻¹ • ω)) y‖ ≤ C
  /-- `∂_β b_j = {-2log|ω| + ℓ_j}b_j + e_{j,1}` with `|∂^a_ω e_{j,1}| ≤ C|ω|^{-2β-γ_j-2-|a|}(1+log|ω|)` -/
  log_deriv : ∀ Kc ⊆ 𝓑, IsCompact Kc → ∃ C, ∀ β' ∈ Kc, ∀ j, ∀ a ≤ 2, ∀ ω : Freq d, 1 ≤ ‖ω‖ →
    ‖iteratedFDeriv ℝ a (ejOne bF ℓ β' j) ω‖ ≤ C * ‖ω‖ ^ (-(2 * β' + γ j) - 2 - a) * (1 + Real.log ‖ω‖)

/-- **The model of Theorem `thm:unknownbeta`**: Assumptions `ass:A`–`ass:C` at the true `β` for the model basis
`D.b` (`ContModelPaper`, `C²` directions `AssC2`), Assumption `ass:D` for the family `bF`, and the
**compatibility** of the family with the model: `b_j(·; β) = b_j`, `e_i(·; β) = e_i`. -/
structure ContModelD (D : ContDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ) (𝓑 : Set ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ) : Prop where
  model : ContModelPaper D f μ (eF β) β γ γR
  assD : AssD bF eF ℓ 𝓑 β γ γR
  /-- **compatibility**: the family passes through the model basis at the truth -/
  compat : bF β = D.b
namespace ContModelD

variable {D : ContDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ}
  {𝓑 : Set ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : ContModelD D f μ bF eF ℓ 𝓑 β γ γR)
include M

/-- Assumption `ass:C` with `C²` directions at the truth, from `ass:D` and compatibility. -/
theorem assC2 : AssC2 D.b (eF β) β γ γR := M.compat ▸ M.assD.basis β M.assD.mem
/-- `B_j(k; β) = B_j(k)`. -/
theorem Bb_true (j : Fin (J + 1)) (k : Fin d → ℤ) : D.Bb bF β j k = D.B j k := by
  simp [ContDesign.Bb, ContDesign.B, M.compat]
/-- `a_j(k; β) = a_j(k)`. -/
theorem ab_true (k : Fin d → ℤ) : D.ab bF β k = D.a k := by
  funext j; simp [ContDesign.ab, ContDesign.a, M.Bb_true]
end ContModelD

end Microergodic
