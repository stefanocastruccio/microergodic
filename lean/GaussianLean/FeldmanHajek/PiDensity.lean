import Mathlib

/-!
# Densities of finite product measures (Feldman–Hájek, layer 0)

Tonelli for a product of one-variable functions under `Measure.pi` (lower Lebesgue integral version of
Mathlib's `integral_fintype_prod_eq_prod`), and its consequence: a finite product of measures with densities
`hᵢ` has density `x ↦ ∏ hᵢ (xᵢ)` with respect to the product of the reference measures.
These are used for the cylinder (finite-dimensional) likelihood ratios of infinite product measures.
-/

namespace GaussianLean

open MeasureTheory
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false in
/-- Tonelli in `n` variables, for a product of one-variable functions. -/
theorem lintegral_fin_nat_prod_eq_prod {n : ℕ} {E : Fin n → Type*}
    {mE : ∀ i, MeasurableSpace (E i)} {μ : (i : Fin n) → Measure (E i)} [∀ i, SigmaFinite (μ i)]
    (f : (i : Fin n) → E i → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : (i : Fin n) → E i, ∏ i, f i (x i) ∂(Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂(μ i) := by
  induction n with
  | zero => simp
  | succ n n_ih =>
      calc
        _ = ∫⁻ x : E 0 × ((i : Fin n) → E (Fin.succ i)),
            f 0 x.1 * ∏ i : Fin n, f (Fin.succ i) (x.2 i)
            ∂((μ 0).prod (Measure.pi (fun i ↦ μ i.succ))) := by
          rw [← ((measurePreserving_piFinSuccAbove μ 0).symm).lintegral_comp_emb
            (MeasurableEquiv.measurableEmbedding _)]
          simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
            Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ,
            Fin.zero_succAbove, cast_eq, Fin.cons_zero]
        _ = (∫⁻ x, f 0 x ∂μ 0)
            * ∏ i : Fin n, ∫⁻ (x : E (Fin.succ i)), f (Fin.succ i) x ∂(μ i.succ) := by
          have hg : Measurable fun y : ((i : Fin n) → E i.succ) => ∏ i : Fin n, f i.succ (y i) :=
            Finset.measurable_prod _ fun i _ => (hf i.succ).comp (measurable_pi_apply i)
          have := lintegral_prod_mul (μ := μ 0) (ν := Measure.pi (fun i => μ i.succ)) (f := f 0)
            (g := fun y : ((i : Fin n) → E i.succ) => ∏ i : Fin n, f i.succ (y i)) (hf 0).aemeasurable
            hg.aemeasurable
          rw [← n_ih (fun i => f i.succ) (fun i => hf _), ← this]
        _ = ∏ i, ∫⁻ x, f i x ∂(μ i) := by rw [Fin.prod_univ_succ]

/-- Tonelli for a product of one-variable functions, indexed by a finite type. -/
theorem lintegral_fintype_prod_eq_prod {ι : Type*} [Fintype ι] {E : ι → Type*}
    {mE : ∀ i, MeasurableSpace (E i)} {μ : (i : ι) → Measure (E i)} [∀ i, SigmaFinite (μ i)]
    (f : (i : ι) → E i → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : (i : ι) → E i, ∏ i, f i (x i) ∂(Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂(μ i) := by
  let e := (Fintype.equivFin ι).symm
  rw [← (measurePreserving_piCongrLeft _ e).lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  simp_rw [← e.prod_comp, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  exact lintegral_fin_nat_prod_eq_prod (fun i => f (e i)) (fun i => hf _)

/-- A finite product of measures with densities is the product reference measure with the product density. -/
theorem pi_withDensity {ι : Type*} [Fintype ι] {E : ι → Type*}
    {mE : ∀ i, MeasurableSpace (E i)} (μ : (i : ι) → Measure (E i)) [∀ i, SigmaFinite (μ i)]
    (h : (i : ι) → E i → ℝ≥0∞) (hh : ∀ i, Measurable (h i))
    [∀ i, SigmaFinite ((μ i).withDensity (h i))] :
    Measure.pi (fun i => (μ i).withDensity (h i)) =
      (Measure.pi μ).withDensity (fun x => ∏ i, h i (x i)) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hpt : (Set.univ.pi s).indicator (fun x => ∏ i, h i (x i)) =
      fun x => ∏ i, (s i).indicator (h i) (x i) := by
    funext x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (hx i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  rw [hpt, lintegral_fintype_prod_eq_prod _ (fun i => (hh i).indicator (hs i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [lintegral_indicator (hs i), withDensity_apply _ (hs i)]

end GaussianLean
