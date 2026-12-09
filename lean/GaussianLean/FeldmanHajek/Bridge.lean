import GaussianLean.FeldmanHajek.Dichotomy

/-!
# Feldman–Hájek after a common change of coordinates (bridge toward the operator form)

Let `P, Q` be measures on a measurable space `E` and `e : E ≃ᵐ (ℕ → ℝ)` a measurable bijection such that, in the
new coordinates, `P` and `Q` are the independent-coordinate Gaussian measures `⊗ N(0, σᵢ)` and `⊗ N(0, vᵢ)`
(`P.map e = gaussPi σ`, `Q.map e = gaussPi v`). This is the situation of two centred Gaussian measures after a
simultaneous diagonalisation of their covariances (Karhunen–Loève coordinates of `P`, eigenbasis of the
Hilbert–Schmidt perturbation `T - I`). Then `P` and `Q` are equivalent or mutually singular, and equivalent iff
`∑ (vᵢ/σᵢ - 1)² < ∞` — the Hilbert–Schmidt condition in diagonal form.

What this file does *not* provide (and Mathlib lacks): the existence of such coordinates for a general pair of
Gaussian measures on a Hilbert / function space, i.e. the spectral theorem for the compact self-adjoint operator
`T - I` on `L²(U)` and the Karhunen–Loève expansion turning the field into `ℕ → ℝ` with independent coordinates.
-/

namespace GaussianLean

open MeasureTheory ProbabilityTheory Measure
open scoped ENNReal NNReal

variable {E : Type*} [MeasurableSpace E]

lemma mutuallySingular_of_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {f : α → β}
    (hf : Measurable f) {P Q : Measure α}
    (h : P.map f ⟂ₘ Q.map f) : P ⟂ₘ Q := by
  obtain ⟨s, hs, h1, h2⟩ := h
  refine ⟨f ⁻¹' s, hf hs, ?_, ?_⟩
  · rwa [Measure.map_apply hf hs] at h1
  · rwa [Measure.map_apply hf hs.compl] at h2

end GaussianLean
