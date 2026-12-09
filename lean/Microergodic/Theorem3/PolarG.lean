import Mathlib
import Microergodic.Theorem3.GrowthOfD

/-!
# Lemma `lem:G`: the polar form of `G` and the exact interior constants of `D_{N,jj}`
(paper: Lemma `lem:G` and its proof)

`contG e γ` (`Theorem3.GramLimit`) is written with ball integrals `cInt e γ i j = ∫_{|u|≤1}|u|^{-γ_i-γ_j}ẽ_iẽ_j`. Here, by
polar coordinates for non-radial integrands (Mathlib's `measurePreserving_homeomorphUnitSphereProd`: Lebesgue
measure on `ℝ^d∖{0}` is `σ ⊗ r^{d-1}dr`, `σ = volume.toSphere` the surface measure, `σ(S^{d-1}) = d|B₁|`):
* `integral_polar_mul`: `∫ ψ(x/|x|) g(|x|) dx = (∫_{S^{d-1}} ψ dσ)(∫_0^∞ g(r) r^{d-1} dr)`;
* `cInt_polar`: `cInt e γ i j = ⟨ẽ_i, ẽ_j⟩_σ / (d - γ_i - γ_j)` (`γ_i + γ_j < d`);
* `contG_polar`: for `γ_i, γ_j < d/2`, `G_ij = Υ_ij √((d-2γ_i)(d-2γ_j))/(d-γ_i-γ_j)` with
  `Υ_ij = ⟨ẽ_i,ẽ_j⟩_σ/√(‖ẽ_i‖_σ²‖ẽ_j‖_σ²)` (the paper's polar form);
* `diag_scaled_tendsto_polar`: `N^{-(d-2γ_j)} D_{N,jj} → ½(L/2π)^d‖ẽ_j‖_σ²/(d-2γ_j)` (`γ_j < d/2`), i.e. the
  paper's `D_{N,jj} ∼ ½(L/2π)^d‖ẽ_j‖²∫_{K₀}^N r^{d-1-2γ_j}dr`.
The anisotropic boundary case `2γ_j = d`, `D_{N,jj}/log N → ½(L/2π)^d‖ẽ_j‖_σ²`, is
`ContGramSetup.diag_boundary_tendsto_polar` (`Theorem3.BoundaryLogConstant`); model-level forms of both limits are in `Theorem3.DiagonalConstants`.
-/

open MeasureTheory Filter Matrix GaussianLean Metric Set
open scoped Real Topology

noncomputable section

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d J : ℕ}

/-- **Polar coordinates** for `ψ(x/|x|) g(|x|)` (any `ψ`, `g`; no integrability needed). -/
theorem integral_polar_mul (hd : 0 < d) (ψ : Freq d → ℝ) (g : ℝ → ℝ) :
    ∫ x : Freq d, ψ (‖x‖⁻¹ • x) * g ‖x‖ =
      (∫ y : sphere (0 : Freq d) 1, ψ y ∂(volume : Measure (Freq d)).toSphere) *
        ∫ r : Ioi (0 : ℝ), g r ∂(Measure.volumeIoiPow (Module.finrank ℝ (Freq d) - 1)) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  calc ∫ x : Freq d, ψ (‖x‖⁻¹ • x) * g ‖x‖
      = ∫ x : ({(0 : Freq d)}ᶜ : Set (Freq d)), ψ (‖x.val‖⁻¹ • x.val) * g ‖x.val‖
          ∂((volume : Measure (Freq d)).comap (↑)) := by
        rw [integral_subtype_comap (measurableSet_singleton _).compl
          (fun x : Freq d => ψ (‖x‖⁻¹ • x) * g ‖x‖), restrict_compl_singleton]
    _ = ∫ p, ψ p.1 * g p.2 ∂((volume : Measure (Freq d)).toSphere.prod
          (Measure.volumeIoiPow (Module.finrank ℝ (Freq d) - 1))) := by
        rw [← ((volume : Measure (Freq d)).measurePreserving_homeomorphUnitSphereProd).integral_comp
          (Homeomorph.measurableEmbedding _)]
        simp
    _ = _ := integral_prod_mul (fun y : sphere (0 : Freq d) 1 => ψ y) (fun r : Ioi (0 : ℝ) => g r)

/-- `∫_{S^{d-1}} ψ dσ`. -/
def sphInt (ψ : Freq d → ℝ) : ℝ :=
  ∫ y : sphere (0 : Freq d) 1, ψ y ∂(volume : Measure (Freq d)).toSphere

/-- The radial factor `∫_0^1 r^{-a} r^{d-1} dr`. -/
def radJ (d : ℕ) (a : ℝ) : ℝ :=
  ∫ r : Ioi (0 : ℝ), (if (r : ℝ) ≤ 1 then (r : ℝ) ^ (-a) else 0)
    ∂(Measure.volumeIoiPow (Module.finrank ℝ (Freq d) - 1))

lemma ball_polar (hd : 0 < d) (ψ : Freq d → ℝ) (a : ℝ) :
    ∫ u in closedBall (0 : Freq d) 1, ‖u‖ ^ (-a) * ψ (‖u‖⁻¹ • u) = sphInt ψ * radJ d a := by
  rw [← integral_indicator measurableSet_closedBall, sphInt, radJ,
    ← integral_polar_mul hd ψ (fun r => if r ≤ 1 then r ^ (-a) else 0)]
  congr 1; funext x
  by_cases hx : ‖x‖ ≤ 1
  · rw [indicator_of_mem (by simpa using hx), if_pos hx, mul_comm]
  · rw [indicator_of_notMem (by simpa using hx), if_neg hx, mul_zero]

lemma radJ_eq (hd : 0 < d) {a : ℝ} (ha : a < d) : radJ d a = 1 / (d - a) := by
  have h1 := ball_polar hd (fun _ => 1) a
  simp only [mul_one] at h1
  rw [setIntegral_closedBall_rpow hd ha, sphInt, integral_const, smul_eq_mul, mul_one,
    Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin] at h1
  have hV := volBall_pos d
  have hda : (0 : ℝ) < d - a := by linarith
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  field_simp at h1 ⊢
  nlinarith [mul_pos hd' hV]

/-- **`cInt` in polar form**: `∫_{|u|≤1}|u|^{-γ_i-γ_j}ẽ_iẽ_j = ⟨ẽ_i,ẽ_j⟩_σ/(d-γ_i-γ_j)`. -/
theorem cInt_polar (hd : 0 < d) (e : Fin (J + 1) → Freq d → ℝ) (γ : Fin (J + 1) → ℝ) (i j : Fin (J + 1))
    (hij : γ i + γ j < d) :
    cInt e γ i j = sphInt (fun y => dirC e i y * dirC e j y) / (d - (γ i + γ j)) := by
  have h := ball_polar hd (fun y => dirC e i y * dirC e j y) (γ i + γ j)
  rw [radJ_eq hd hij] at h
  unfold cInt
  rw [div_eq_mul_one_div, ← h]
  refine setIntegral_congr_fun measurableSet_closedBall fun u _ => ?_
  by_cases hu : u = 0
  · simp [hu, mul_assoc]
  · have ht : 0 < ‖u‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hu)
    simp only [dirC_smul e _ ht]; ring

/-- `Υ_ij = ⟨ẽ_i,ẽ_j⟩_σ / (‖ẽ_i‖_σ‖ẽ_j‖_σ)`. -/
def upsilon (e : Fin (J + 1) → Freq d → ℝ) (i j : Fin (J + 1)) : ℝ :=
  sphInt (fun y => dirC e i y * dirC e j y) /
    √(sphInt (fun y => dirC e i y * dirC e i y) * sphInt (fun y => dirC e j y * dirC e j y))

lemma sphInt_sq_nonneg (e : Fin (J + 1) → Freq d → ℝ) (i : Fin (J + 1)) :
    0 ≤ sphInt (fun y => dirC e i y * dirC e i y) :=
  integral_nonneg fun _ => mul_self_nonneg _

/-- **The polar form of `G`** (paper, proof of `lem:G`): for `γ_i, γ_j < d/2`,
`G_ij = Υ_ij √((d-2γ_i)(d-2γ_j))/(d-γ_i-γ_j)`. -/
theorem contG_polar (hd : 0 < d) (e : Fin (J + 1) → Freq d → ℝ) (γ : Fin (J + 1) → ℝ) {i j : Fin (J + 1)}
    (hi : γ i < d / 2) (hj : γ j < d / 2) :
    contG e γ i j = upsilon e i j * √((d - 2 * γ i) * (d - 2 * γ j)) / (d - γ i - γ j) := by
  have hi' : γ i ≠ d / 2 := hi.ne
  have hj' : γ j ≠ d / 2 := hj.ne
  simp only [contG, hi', hj', or_self, ite_false]
  rw [cInt_polar hd e γ i j (by linarith), cInt_polar hd e γ i i (by linarith),
    cInt_polar hd e γ j j (by linarith), upsilon]
  set a := sphInt (fun y => dirC e i y * dirC e j y)
  set A := sphInt (fun y => dirC e i y * dirC e i y)
  set B := sphInt (fun y => dirC e j y * dirC e j y)
  have hA := sphInt_sq_nonneg e i
  have hB := sphInt_sq_nonneg e j
  have h1 : (0 : ℝ) < d - (γ i + γ i) := by linarith
  have h2 : (0 : ℝ) < d - (γ j + γ j) := by linarith
  have e1 : A / (d - (γ i + γ i)) * (B / (d - (γ j + γ j))) =
      (A * B) / ((d - 2 * γ i) * (d - 2 * γ j)) := by
    rw [show (d : ℝ) - (γ i + γ i) = d - 2 * γ i by ring, show (d : ℝ) - (γ j + γ j) = d - 2 * γ j by ring]
    field_simp
  rw [e1, Real.sqrt_div (mul_nonneg hA hB), show (d : ℝ) - (γ i + γ j) = d - γ i - γ j by ring]
  have hP : 0 < √((d - 2 * γ i) * (d - 2 * γ j)) :=
    Real.sqrt_pos.2 (mul_pos (by linarith) (by linarith))
  rw [div_div_eq_mul_div]
  ring

/-- **Exact interior constant of `D_{N,jj}`**: `R_N^{-(d-2γ_j)} D_{N,jj} → ½(L/2π)^d ‖ẽ_j‖_σ²/(d-2γ_j)`. -/
theorem diag_scaled_tendsto_polar {L K₀ : ℝ} {R : ℕ → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
    {γ : Fin (J + 1) → ℝ} {a : (Fin d → ℤ) → Fin (J + 1) → ℝ} (H : ContGramSetup L K₀ R e γ a)
    {j : Fin (J + 1)} (hj : γ j < d / 2) :
    Tendsto (fun N => (R N)⁻¹ ^ ((d : ℝ) - 2 * γ j) * gramDiag (freqSet d L K₀ (R N)) a j) atTop
      (𝓝 ((L / (2 * π)) ^ d * sphInt (fun y => dirC e j y * dirC e j y) / (d - 2 * γ j) / 2)) := by
  have h := H.diag_scaled_tendsto hj
  rw [cInt_polar H.d_pos e γ j j (by linarith), show (d : ℝ) - (γ j + γ j) = d - 2 * γ j by ring,
    ← mul_div_assoc] at h
  exact h

end Microergodic
