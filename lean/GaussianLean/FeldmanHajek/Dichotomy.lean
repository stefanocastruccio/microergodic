import GaussianLean.FeldmanHajek.Singular

/-!
# Feldman–Hájek dichotomy for Gaussian product measures (diagonal case of Kakutani's theorem)

For variances `σ v : ℕ → ℝ≥0` (nonzero) with bounded ratios `vᵢ/σᵢ ≤ B`, the centred Gaussian product measures
`gaussPi v = ⊗ N(0, vᵢ)` and `gaussPi σ = ⊗ N(0, σᵢ)` on `ℕ → ℝ` are either equivalent or mutually singular, and

* equivalent `⇔ ∑ (vᵢ/σᵢ - 1)² < ∞` (`⇔` even one-sided absolute continuity `gaussPi v ≪ gaussPi σ`);
* mutually singular `⇔ ∑ (vᵢ/σᵢ - 1)² = ∞`.

The standard-reference version (`σ ≡ 1`, `λᵢ ∈ [a, b]`, `0 < a`) is `gaussPi_dichotomy_one`: the diagonal form of
the hypotheses H1 (dichotomy), H2 (Hilbert–Schmidt ⇒ equivalence) and H3 (equivalence ⇒ Hilbert–Schmidt).
-/

namespace GaussianLean

open MeasureTheory ProbabilityTheory Filter Topology Measure
open scoped ENNReal NNReal

variable (σ v : ℕ → ℝ≥0)

/-- **Equivalence ⇒ Hilbert–Schmidt** (bounded ratios): one-sided absolute continuity already forces
`∑ (vᵢ/σᵢ - 1)² < ∞`. -/
theorem summable_of_gaussPi_absolutelyContinuous (hσ : ∀ i, σ i ≠ 0) (B : ℝ)
    (hB : ∀ i, (v i : ℝ) / σ i ≤ B) (hac : gaussPi v ≪ gaussPi σ) :
    Summable fun i => ((v i : ℝ) / σ i - 1) ^ 2 := by
  by_contra hns
  have h0 := eq_zero_of_absolutelyContinuous_of_mutuallySingular hac
    (gaussPi_mutuallySingular σ v hσ B hB hns)
  have : gaussPi v Set.univ = 1 := measure_univ
  rw [h0] at this; simp at this

/-- **Feldman–Hájek dichotomy** (diagonal, general reference variances). -/
theorem gaussPi_dichotomy (hσ : ∀ i, σ i ≠ 0) (hv : ∀ i, v i ≠ 0) (B : ℝ)
    (hB : ∀ i, (v i : ℝ) / σ i ≤ B) :
    ((gaussPi v ≪ gaussPi σ ∧ gaussPi σ ≪ gaussPi v) ∨ gaussPi v ⟂ₘ gaussPi σ) ∧
    ((gaussPi v ≪ gaussPi σ ∧ gaussPi σ ≪ gaussPi v) ↔ Summable fun i => ((v i : ℝ) / σ i - 1) ^ 2) ∧
    (gaussPi v ⟂ₘ gaussPi σ ↔ ¬ Summable fun i => ((v i : ℝ) / σ i - 1) ^ 2) := by
  have hiff : (gaussPi v ≪ gaussPi σ ∧ gaussPi σ ≪ gaussPi v) ↔
      Summable fun i => ((v i : ℝ) / σ i - 1) ^ 2 :=
    ⟨fun h => summable_of_gaussPi_absolutelyContinuous σ v hσ B hB h.1,
      gaussPi_equivalent σ v hσ hv⟩
  refine ⟨?_, hiff, ⟨fun hs hsum => ?_, gaussPi_mutuallySingular σ v hσ B hB⟩⟩
  · by_cases hsum : Summable fun i => ((v i : ℝ) / σ i - 1) ^ 2
    · exact Or.inl (hiff.2 hsum)
    · exact Or.inr (gaussPi_mutuallySingular σ v hσ B hB hsum)
  · have h0 := eq_zero_of_absolutelyContinuous_of_mutuallySingular (hiff.2 hsum).1 hs
    have : gaussPi v Set.univ = 1 := measure_univ
    rw [h0] at this; simp at this

/-- **Feldman–Hájek dichotomy, standard reference** (the setting of the paper after whitening):
for variances `λᵢ ∈ [a, b]` with `0 < a`, `⊗ N(0, λᵢ)` and `⊗ N(0, 1)` are equivalent iff
`∑ (λᵢ - 1)² < ∞`, and mutually singular otherwise. -/
theorem gaussPi_dichotomy_one (lam : ℕ → ℝ≥0) {a b : ℝ} (ha : 0 < a)
    (hab : ∀ i, a ≤ (lam i : ℝ) ∧ (lam i : ℝ) ≤ b) :
    ((gaussPi lam ≪ gaussPi (fun _ => 1) ∧ gaussPi (fun _ => 1) ≪ gaussPi lam) ∨
        gaussPi lam ⟂ₘ gaussPi (fun _ => 1)) ∧
    ((gaussPi lam ≪ gaussPi (fun _ => 1) ∧ gaussPi (fun _ => 1) ≪ gaussPi lam) ↔
        Summable fun i => ((lam i : ℝ) - 1) ^ 2) ∧
    (gaussPi lam ⟂ₘ gaussPi (fun _ => 1) ↔ ¬ Summable fun i => ((lam i : ℝ) - 1) ^ 2) := by
  have hlam : ∀ i, lam i ≠ 0 := fun i h => by
    have := (hab i).1; rw [h] at this; simp at this; linarith
  have := gaussPi_dichotomy (fun _ => 1) lam (fun _ => one_ne_zero) hlam b (by simpa using fun i => (hab i).2)
  simpa using this

end GaussianLean
