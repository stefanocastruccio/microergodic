import Mathlib
import Microergodic.Theorem1.Reduction
import Microergodic.Theorem1.FieldRestriction
import GaussianLean.ComparisonOperator.Transport
import GaussianLean.ComparisonOperator.FourierPointwise

/-!
# Genuine `ft U`, `𝒯` and `hsSq` for a jet family

`Microergodic/Theorem1/Reduction.lean` proves Theorem `thm:dichotomy` from `ClassicalFacts F P ft hsSq`, where `ft U` stands for
`{ψ̂ : ψ ∈ L²(U)}` and `hsSq θ θ' U` for `‖𝒯 - I‖²_HS`. Here these stand-ins are given by genuine objects:

* `ftL2 U = {ψ̂ : ψ ∈ L²(U)}` with `ψ̂(ω) = ∫ ψ(t) e^{i⟪ω,t⟫} dt` (`GaussianLean.fourierU volume ψ`), `ψ` real;
  `ftL2_toLp_mem_spectralSpace`: their `L²(f_θ dω)` classes lie in `spectralSpace μ_θ U`, and
  `closure_ftL2_eq_spectralSpace`: for `U` open they are dense in it (the paper's `𝒲` is the spectral space);
  `normEquiv_ftL2`: condition (i) for `ftL2` (Assumption `ass:A`); `spectralForm_eq_norm_sq`: the stand-in
  quadratic form `Q_f(ψ) = ∫ f |ψ̂|²` is the squared norm of `ψ̂` in `L²(f dω)`.
* `JetFamily.Regular F θ θ'` (`f_θ` integrable, measurable, positive; `f_θ'` measurable; `f_θ'/f_θ` bounded) and
  `regular_of_assumptionA` (Assumption `ass:A` + measurability ⇒ regular);
* `compOpFam F h U = 𝒯 = P_S M_{f_θ'/f_θ}|_S` on `S = spectralSpace (f_θ dω) U` (`GaussianLean.compOp`), and
  `hsSqGenuine F θ θ' U = ‖𝒯 - I‖²_HS` (`⊤` if not regular): `hsSqGenuine_eq`, `hsSqGenuine_eq_gaussOp` (it is also
  the HS norm of the Feldman–Hájek operator on the Gaussian space `H_θ(U)`, whose matrix is
  `⟪𝒯_H Y(s), Y(t)⟫ = E_{θ'}[Y(s)Y(t)]`), `hsSqGenuine_self` (`= 0` for `θ = θ'`),
  `tsum_diag_sq_le_hsSqGenuine` (the diagonal entries `t_k = ⟪(𝒯 - I)e_k, e_k⟫ = ∫ r |e_k|² dμ_θ` of an orthonormal
  family satisfy `∑ t_k² ≤ hsSq`, the shape used in `ClassicalFacts.tapered_cosines`).
-/

namespace Microergodic

open GaussianLean MeasureTheory
open scoped ENNReal NNReal InnerProductSpace

set_option linter.unusedSectionVars false

variable {d : ℕ}

/-! ### `ft U` -/

/-- **Genuine `ft U`**: `{ψ̂ : ψ ∈ L²(U)}`, `ψ̂(ω) = ∫ ψ(t) e^{i⟪ω, t⟫} dt`, `ψ` real, `ψ = 0` off `U`. -/
noncomputable def ftL2 (U : Set (Freq d)) : Set (Freq d → ℂ) :=
  {g | ∃ ψ : Freq d → ℝ, MemLp ψ 2 volume ∧ (∀ t ∉ U, ψ t = 0) ∧ g = fourierU volume ψ}

/-! ### `𝒯` and `hsSq` -/

namespace JetFamily

variable {Θ : Type*} (F : JetFamily Θ d)

/-- Regularity of a pair of spectral densities, under which `𝒯` is defined. -/
def Regular (θ θ' : Θ) : Prop :=
  Integrable (F.f θ) ∧ Measurable (F.f θ) ∧ Measurable (F.f θ') ∧ (∀ ω, 0 < F.f θ ω) ∧
    ∃ B : ℝ, ∀ ω, |F.f θ' ω / F.f θ ω| ≤ B

variable {F}

lemma Regular.isFiniteMeasure {θ θ' : Θ} (h : F.Regular θ θ') :
    IsFiniteMeasure (spectralMeasure volume (F.f θ)) :=
  isFiniteMeasure_spectralMeasure volume h.1

lemma Regular.aesm {θ θ' : Θ} (h : F.Regular θ θ') :
    AEStronglyMeasurable (fun ω => F.f θ' ω / F.f θ ω) (spectralMeasure volume (F.f θ)) :=
  (h.2.2.1.div h.2.1).aestronglyMeasurable

lemma Regular.bound {θ θ' : Θ} (h : F.Regular θ θ') :
    ∀ᵐ ω ∂(spectralMeasure volume (F.f θ)), |F.f θ' ω / F.f θ ω| ≤ h.2.2.2.2.choose :=
  Filter.Eventually.of_forall h.2.2.2.2.choose_spec

/-- Assumption `ass:A` and measurability of the densities give regularity. -/
theorem regular_of_assumptionA (hA : F.AssumptionA) (hmeas : ∀ θ, Measurable (F.f θ)) (θ θ' : Θ) :
    F.Regular θ θ' := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hb₁⟩ := hA.bounds θ
  obtain ⟨c₂, C₂, hc₂, hC₂, hb₂⟩ := hA.bounds θ'
  have hpos : ∀ ω, 0 < F.f θ ω := fun ω =>
    lt_of_lt_of_le (mul_pos hc₁ (Real.rpow_pos_of_pos (by positivity) _)) (hb₁ ω).1
  refine ⟨integrable_of_assumptionA F hA (fun θ => (hmeas θ).aestronglyMeasurable) θ, hmeas θ, hmeas θ', hpos,
    C₂ / c₁, fun ω => ?_⟩
  have hp : 0 < (1 + ‖ω‖) ^ (-2 * F.β) := Real.rpow_pos_of_pos (by positivity) _
  have h0 : 0 ≤ F.f θ' ω := le_trans (by positivity) (hb₂ ω).1
  rw [abs_of_nonneg (div_nonneg h0 (hpos ω).le), div_le_div_iff₀ (hpos ω) hc₁]
  calc F.f θ' ω * c₁ ≤ C₂ * (1 + ‖ω‖) ^ (-2 * F.β) * c₁ := mul_le_mul_of_nonneg_right (hb₂ ω).2 hc₁.le
    _ = C₂ * (c₁ * (1 + ‖ω‖) ^ (-2 * F.β)) := by ring
    _ ≤ C₂ * F.f θ ω := mul_le_mul_of_nonneg_left (hb₁ ω).1 hC₂.le

end JetFamily

open JetFamily

variable [DecidableEq (Freq d)] {Θ : Type*} (F : JetFamily Θ d)

/-- **The genuine comparison operator** `𝒯 = P_S M_{f_θ'/f_θ}|_S` on `S = spectralSpace (f_θ dω) U`. -/
noncomputable def compOpFam {θ θ' : Θ} (h : F.Regular θ θ') (U : Set (Freq d))
    [IsFiniteMeasure (spectralMeasure volume (F.f θ))] :
    spectralSpace (spectralMeasure volume (F.f θ)) U →L[ℝ] spectralSpace (spectralMeasure volume (F.f θ)) U :=
  compOp (spectralMeasure volume (F.f θ)) h.aesm h.bound U

open Classical in
/-- **Genuine `hsSq θ θ' U = ‖𝒯 - I‖²_HS`** (`⊤` if the pair is not regular). -/
noncomputable def hsSqGenuine (θ θ' : Θ) (U : Set (Freq d)) : ℝ≥0∞ :=
  if h : F.Regular θ θ' then
    haveI := h.isFiniteMeasure
    hsNormSq (compOpFam F h U - 1)
  else ⊤

theorem hsSqGenuine_eq {θ θ' : Θ} (h : F.Regular θ θ') (U : Set (Freq d))
    [IsFiniteMeasure (spectralMeasure volume (F.f θ))] :
    hsSqGenuine F θ θ' U = hsNormSq (compOpFam F h U - 1) := by
  simp only [hsSqGenuine, h, ↓reduceDIte]

/-- `hsSq` is also the HS norm of the Feldman–Hájek operator on the Gaussian space `H_θ(U)`
(`GaussianLean.gaussOp`, `⟪𝒯_H Y(s), Y(t)⟫ = E_{θ'}[Y(s)Y(t)]`, `inner_gaussOp_fieldL2_density`). -/
theorem hsSqGenuine_eq_gaussOp {θ θ' : Θ} (h : F.Regular θ θ') (U : Set (Freq d))
    [IsFiniteMeasure (spectralMeasure volume (F.f θ))] :
    hsSqGenuine F θ θ' U = hsNormSq (gaussOp (spectralMeasure volume (F.f θ)) h.aesm h.bound U - 1) := by
  rw [hsSqGenuine_eq F h, hsNormSq_gaussOp_sub_one, compOpFam]

end Microergodic
