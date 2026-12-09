import Mathlib
import Microergodic.Grid.Theorem5bReduction
import Microergodic.Theorem4.AssumptionD
import Microergodic.Theorem4.GramGe

/-!
# Theorem `thm:grid`(b): the model, the matrix `G_{e,c}`, and the statement with grid hypotheses
(paper: Section `sec:grid` (definitions of `Ψ^L_0`, `L_c`) and Theorem `thm:grid`(b);
Section `app:gridbeta`)

* `aliasSumL`, `Lc`: `Ψ^L_0(u) = ∑_{p≠0}{ℓ_0(y_p) - 2log(|u+2πp|/|u|)}e_0(y_p)|u+2πp|^{-2β}` and
  `L_c(u) = {ℓ_0(u/|u|)e_0(u/|u|) + |u|^{2β}Ψ^L_0(u)}/{e_0(u/|u|) + |u|^{2β}Ψ_0(u)}`;
* `gridGe`: **`G_{e,c}`**, the normalized Gram matrix in `L²(|u| ≤ cπ)` of `|u|^{-γ_i}g_i(u)` (`γ_i < d/2`) and
  `Φ_β(u) = -{2log(|u|/cπ) - L_c(u)}`, with a unit block at a boundary coordinate;
* `GridModelD`: **the model of Theorem `thm:grid`(b)**: the model of part (a) with the `C²` regularity
  (`GridModelPaperC2`), Assumption `ass:D` for the basis family (`AssD`), and compatibility `b_j(·; β) = b_j`;
  consequences `Bb_true`, `ab_true`, `muAt_true` (at the true `β` the gridded family objects are those of part (a));
* `GridBInputs`: the grid-specific facts of the proof of Theorem `thm:grid`(b) derived from the model in later files:
  Lemma `lem:gridlambda` with the Gram limit (`GridExtRegressorCore` for `λ^h_N`, with `G_{e,c}`), Lemma
  `lem:gridpilot` for the gridded ratio pilot (its bound `GridPilotBound`), and steps (a)–(d) (`GridOneStepFacts`
  given the pilot rate);
* `thm_grid_b`: **Theorem `thm:grid`(b), gridded ratio pilot**, for `GridModelD` and `GridBInputs`, whenever
  `d/(8β) < η < min{1/2, 1 - d/(4min(γ₁,2))}`.
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean Finset Metric
open scoped Real Topology

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d J : ℕ}

/-- `Ψ^L_0(u) = ∑_{p ≠ 0} {ℓ_0(y_p) - 2log(|u+2πp|/|u|)} e_0(y_p) |u+2πp|^{-2β}`, `y_p = (u+2πp)/|u+2πp|`. -/
noncomputable def aliasSumL (e₀ ℓ₀ : Freq d → ℝ) (β : ℝ) (u : Freq d) : ℝ :=
  ∑' p : {p : Fin d → ℤ // p ≠ 0},
    (ℓ₀ (‖u + latticePt d (2 * π) p‖⁻¹ • (u + latticePt d (2 * π) p)) -
        2 * Real.log (‖u + latticePt d (2 * π) p‖ / ‖u‖)) *
      e₀ (‖u + latticePt d (2 * π) p‖⁻¹ • (u + latticePt d (2 * π) p)) *
        ‖u + latticePt d (2 * π) p‖ ^ (-(2 * β))

/-- `L_c(u) = {ℓ_0(u/|u|)e_0(u/|u|) + |u|^{2β}Ψ^L_0(u)}/{e_0(u/|u|) + |u|^{2β}Ψ_0(u)}`. -/
noncomputable def Lc (e₀ ℓ₀ : Freq d → ℝ) (β : ℝ) (u : Freq d) : ℝ :=
  (ℓ₀ (‖u‖⁻¹ • u) * e₀ (‖u‖⁻¹ • u) + ‖u‖ ^ (2 * β) * aliasSumL e₀ ℓ₀ β u) /
    (e₀ (‖u‖⁻¹ • u) + ‖u‖ ^ (2 * β) * aliasSum e₀ (2 * β) u)

/-- `Φ_β(u) = -{2log(|u|/cπ) - L_c(u)}`. -/
noncomputable def phiBetaC (e₀ ℓ₀ : Freq d → ℝ) (β c : ℝ) (u : Freq d) : ℝ :=
  -(2 * Real.log (‖u‖ / (c * π)) - Lc e₀ ℓ₀ β u)

/-- The functions `Φ_0, …, Φ_J, Φ_β` of `L²(|u| ≤ cπ)`, `Φ_i(u) = |u|^{-γ_i}g_i(u)`. -/
noncomputable def PsiGc (e : Fin (J + 1) → Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (ℓ₀ : Freq d → ℝ) (c : ℝ) :
    Fin (J + 2) → Freq d → ℝ :=
  Fin.snoc (α := fun _ => Freq d → ℝ) (fun i u => ‖u‖ ^ (-γ i) * gDir e β γ i u) (phiBetaC (e 0) ℓ₀ β c)

/-- **The matrix `G_{e,c}` of Theorem `thm:grid`(b)**. -/
noncomputable def gridGe (e : Fin (J + 1) → Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (ℓ₀ : Freq d → ℝ)
    (c : ℝ) : Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ := by
  classical
  exact Matrix.of fun i j => if bdE (d := d) γ i ∨ bdE (d := d) γ j then (if i = j then 1 else 0) else
    (∫ u in closedBall (0 : Freq d) (c * π), PsiGc e β γ ℓ₀ c i u * PsiGc e β γ ℓ₀ c j u) /
      √((∫ u in closedBall (0 : Freq d) (c * π), PsiGc e β γ ℓ₀ c i u ^ 2) *
        ∫ u in closedBall (0 : Freq d) (c * π), PsiGc e β γ ℓ₀ c j u ^ 2)

/-- **The model of Theorem `thm:grid`(b)**: the grid model of part (a) with the `C²` regularity at the true `β`,
Assumption `ass:D` for the basis family `bF`, and compatibility `b_j(·; β) = b_j`. -/
structure GridModelD (D : GridDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ) (𝓑 : Set ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ) : Prop where
  model : GridModelPaperC2 D f μ (eF β) β γ γR
  assD : AssD bF eF ℓ 𝓑 β γ γR
  /-- **compatibility**: the family passes through the model basis at the truth -/
  compat : bF β = D.b

namespace GridModelD

variable {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ}
  {𝓑 : Set ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : GridModelD D f μ bF eF ℓ 𝓑 β γ γR)
include M

/-- `B^h_j(k; β) = B^h_j(k)`. -/
theorem Bb_true (N : ℕ) (j : Fin (J + 1)) (k : Fin d → ℤ) :
    D.Bb bF β N j k = gridB (D.b j) D.χ (D.h N) (D.t N) (freqPt D.L k) := by
  simp [GridDesign.Bb, M.compat]

/-- `B^h_0(k; β) = B^h_0(k)`. -/
theorem Bb0_true (N : ℕ) : D.Bb bF β N 0 = D.B0 N := by
  funext k; rw [M.Bb_true]; rfl

/-- `a^h(k; β) = a^h(k)`. -/
theorem ab_true (N : ℕ) : D.ab bF β N = D.a N := by
  funext k j; simp only [GridDesign.ab, M.Bb_true, GridDesign.a, GridDesign.B0]

end GridModelD

/-- **The grid-specific facts of the proof of Theorem `thm:grid`(b)** derived from the model in later files, for the
gridded ratio pilot with exponent `η` and `m = min(γ₁, 2)`. -/
structure GridBInputs (D : GridDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (m η : ℝ)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} (P : (N : ℕ) → Measure (Ω N))
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N))) : Prop where
  /-- Lemma `lem:gridlambda` and the items "In step (e)", "Gram limit", "`G_{e,c}` is positive definite" -/
  lam : GridExtRegressorCore D (D.lamC bF β μ) (gridGe (eF β) β γ (ℓ β 0) D.c)
  /-- Lemma `lem:gridpilot`: `β̃ - β = O_P(M^{-d/2}) + O(M^{-m}) + O((hM)^{2β})` -/
  pilot : GridPilotBound D (D.pilotRatio η) β m η P ξ
  /-- steps (a)–(d) of the proof of Proposition `prop:onestep` on the grid, given the pilot rate -/
  onestep : IsLittleOP P atTop (fun N ω => D.pilotRatio η N (ξ N ω).ofLp - β) (fun N => gridRate d (D.h N)) →
    GridOneStepFacts D bF (D.pilotRatio η) β μ P ξ

/-- **Theorem `thm:grid`(b)** (gridded data, unknown smoothness, gridded ratio pilot): for the model
`GridModelD` and the grid facts `GridBInputs`, if `d/(8β) < η < min{1/2, 1 - d/(4m)}`, `m = min(γ₁, 2) > 0`, then
`G_{e,c} ≻ 0` and `D^{e1/2}_N(μ̂^c_0 - μ_0, μ̂_1 - μ_1, …, μ̂_J - μ_J, β̂ - β) ⇒ N(0, μ₀²κ_χG_{e,c}⁻¹)`. -/
theorem thm_grid_b (D : GridDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ) (𝓑 : Set ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ)
    (M : GridModelD D f μ bF eF ℓ 𝓑 β γ γR) {m η : ℝ} (hm : 0 < m)
    (hw : (d : ℝ) / (8 * β) < η ∧ η < min (1 / 2) (1 - d / (4 * m)))
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N))
    (I : GridBInputs D f μ bF eF ℓ β γ m η P ξ)
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 2))}
    (hY : HasLaw Y (multivariateGaussian 0
      ((μ 0 ^ 2 * kappaChi D.χ D.L) • (gridGe (eF β) β γ (ℓ β 0) D.c)⁻¹)) P') :
    (gridGe (eF β) β γ (ℓ β 0) D.c).PosDef ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.aE (D.lamC bF β μ) N))
        (WithLp.toLp 2 (D.errE bF (D.pilotRatio η) β μ N (ξ N ω).ofLp)))
      atTop Y P P' :=
  thm_grid_b_reduction D f μ (eF β) β γ γR M.model bF _ I.lam (D.pilotRatio η) hm hw ξ hξ I.pilot
    I.onestep hY

end Microergodic
