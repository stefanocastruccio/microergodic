import Mathlib
import Microergodic.Families.GeneralizedCauchy

/-!
# Generalized Cauchy: Assumptions `ass:A`, `ass:B` and Theorem `thm:dichotomy`, conditional on (A)/(B) of
the proof of `prop:gc`
(paper: Proposition `prop:gc`, Corollary `cor:familiesfull`(1); Corollary
`cor:families`(1))

* `assumptionA_of_pos_expansion`: for a jet family with direction-free coefficients, `c₀ > 0`, continuous
  positive densities and the expansion (B1), Assumption `ass:A` holds (compactness on a ball, leading
  term at infinity).
* `gcFam_assumptionA`, `gcFam_assumptionB_paper` (under `GCPos`, `GCB1`).
* `cor_families_gc`: equivalence iff all jet coefficients `c^{(j)}` (`GCJet d δ j`) agree, singular otherwise;
  `cor_families_gc_microergodic`: `θ = (σ², a)` is microergodic iff `SepMicro d δ`;
  `cor_families_gc_product`: `σ² a^{-δ}` is always microergodic.
-/

namespace Microergodic

open GaussianLean MeasureTheory Bornology Metric Finset Real Filter

set_option linter.unusedSectionVars false

/-- **Assumption `ass:A` from positivity and the expansion.** -/
theorem assumptionA_of_pos_expansion {Θ : Type*} {d : ℕ} (F : JetFamily Θ d) (hE : F.Exponents)
    (hβ : (d : ℝ) / 2 < F.β) (a : Θ → ℕ → ℝ) (hc : ∀ θ j y, F.c θ j y = a θ j) (ha0 : ∀ θ, 0 < a θ 0)
    (hcont : ∀ θ, Continuous (F.f θ)) (hpos : ∀ θ ω, 0 < F.f θ ω)
    (hexp : ∀ θ, F.IsExpansion (F.f θ) (F.c θ)) : F.AssumptionA := by
  refine ⟨hβ, fun θ => ?_⟩
  obtain ⟨C, hC⟩ := hexp θ
  set β := F.β
  set γ := F.γ
  set J := F.J
  set f := F.f θ
  have hb0 : 0 ≤ 2 * β := by have := Nat.cast_nonneg (α := ℝ) d; linarith
  have hγ0 : γ 0 = 0 := hE.gamma_zero
  have hγ1 : 0 < γ 1 := by
    have := hE.gamma_lt 0 (Nat.zero_le _); simp only [zero_add] at this
    show 0 < F.γ 1; rw [← hE.gamma_zero]; exact this
  have hge : ∀ k, 1 ≤ k → k ≤ J + 1 → γ 1 ≤ γ k := by
    intro k h1 hk
    rcases eq_or_lt_of_le h1 with h | h
    · rw [h]
    · exact (hE.lt_of_lt 1 k h hk).le
  set A := ∑ k ∈ range J, |a θ (k + 1)| + |C| with hA
  have hA0 : 0 ≤ A := add_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _)
  set c0 := a θ 0
  have hc0 : 0 < c0 := ha0 θ
  -- the main estimate `|f - c₀ r^{-2β}| ≤ A r^{-2β-γ₁}` for `r ≥ 1`
  have key : ∀ ω, 1 ≤ ‖ω‖ → |f ω - c0 * ‖ω‖ ^ (-2 * β)| ≤ A * ‖ω‖ ^ (-2 * β - γ 1) := by
    intro ω hω
    have hP : ∀ x, γ 1 ≤ x → ‖ω‖ ^ (-2 * β - x) ≤ ‖ω‖ ^ (-2 * β - γ 1) := fun x hx =>
      rpow_le_rpow_of_exponent_le hω (by linarith)
    have hjs : F.jetSum (F.c θ) ω = ∑ k ∈ range J, a θ (k + 1) * ‖ω‖ ^ (-2 * β - γ (k + 1)) +
        c0 * ‖ω‖ ^ (-2 * β) := by
      rw [JetFamily.jetSum, sum_range_succ']
      simp only [hc]; rw [show F.γ 0 = 0 from hE.gamma_zero, sub_zero]
    have h1 := hC ω hω
    rw [hjs] at h1
    have h2 : |∑ k ∈ range J, a θ (k + 1) * ‖ω‖ ^ (-2 * β - γ (k + 1))| ≤
        (∑ k ∈ range J, |a θ (k + 1)|) * ‖ω‖ ^ (-2 * β - γ 1) := by
      rw [sum_mul]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
      rw [abs_mul, abs_of_nonneg (rpow_nonneg (norm_nonneg _) _)]
      exact mul_le_mul_of_nonneg_left (hP _ (hge _ (by omega) (by simp at hk; omega))) (abs_nonneg _)
    have h3 : C * ‖ω‖ ^ (-2 * β - γ (J + 1)) ≤ |C| * ‖ω‖ ^ (-2 * β - γ 1) :=
      (mul_le_mul_of_nonneg_right (le_abs_self C) (rpow_nonneg (norm_nonneg _) _)).trans
        (mul_le_mul_of_nonneg_left (hP _ (hge _ (by omega) le_rfl)) (abs_nonneg _))
    calc |f ω - c0 * ‖ω‖ ^ (-2 * β)|
        = |(f ω - (∑ k ∈ range J, a θ (k + 1) * ‖ω‖ ^ (-2 * β - γ (k + 1)) + c0 * ‖ω‖ ^ (-2 * β))) +
            ∑ k ∈ range J, a θ (k + 1) * ‖ω‖ ^ (-2 * β - γ (k + 1))| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ A * ‖ω‖ ^ (-2 * β - γ 1) := by rw [hA, add_mul]; linarith
  have hsplit : ∀ ω : Freq d, 1 ≤ ‖ω‖ → ‖ω‖ ^ (-2 * β - γ 1) = ‖ω‖ ^ (-2 * β) * ‖ω‖ ^ (-γ 1) := by
    intro ω hω; rw [← rpow_add (by linarith)]; ring_nf
  -- comparison with `(1 + r)^{-2β}`
  have hcmp1 : ∀ r : ℝ, 0 < r → (1 + r) ^ (-2 * β) ≤ r ^ (-2 * β) := fun r hr =>
    rpow_le_rpow_of_nonpos hr (by linarith) (by linarith)
  have hcmp2 : ∀ r : ℝ, 1 ≤ r → r ^ (-2 * β) ≤ 2 ^ (2 * β) * (1 + r) ^ (-2 * β) := by
    intro r hr
    have : (2 * r) ^ (-2 * β) ≤ (1 + r) ^ (-2 * β) :=
      rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
    rw [mul_rpow (by norm_num) (by linarith)] at this
    have e : (2 : ℝ) ^ (2 * β) * 2 ^ (-2 * β) = 1 := by
      rw [← rpow_add (by norm_num)]; simp
    calc r ^ (-2 * β) = 2 ^ (2 * β) * (2 ^ (-2 * β) * r ^ (-2 * β)) := by rw [← mul_assoc, e, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
  have hle1 : ∀ ω : Freq d, (1 + ‖ω‖) ^ (-2 * β) ≤ 1 := fun ω =>
    rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith)
  -- the radius beyond which the leading term dominates
  obtain ⟨R, hR⟩ := (eventually_atTop.1 ((tendsto_rpow_neg_atTop hγ1).eventually
    (eventually_le_nhds (show (0 : ℝ) < c0 / (2 * (A + 1)) by positivity))))
  set R' := max R 1
  -- compactness on the ball
  have hK : IsCompact (closedBall (0 : Freq d) R') := isCompact_closedBall _ _
  obtain ⟨ω0, -, hω0⟩ := hK.exists_isMinOn (nonempty_closedBall.2 (by positivity))
    (hcont θ).continuousOn
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Freq d) 1).exists_bound_of_continuousOn
    (hcont θ).continuousOn
  set m := f ω0
  have hm : 0 < m := hpos θ ω0
  refine ⟨min m (c0 / 2), (max B (c0 + A) + 1) * 2 ^ (2 * β), lt_min hm (by positivity),
    by have := le_max_right B (c0 + A); positivity, fun ω => ⟨?_, ?_⟩⟩
  · rcases le_or_gt ‖ω‖ R' with h | h
    · have := hω0 (mem_closedBall_zero_iff.2 h)
      calc min m (c0 / 2) * (1 + ‖ω‖) ^ (-2 * β) ≤ m * 1 :=
            mul_le_mul (min_le_left _ _) (hle1 ω) (by positivity) hm.le
        _ ≤ f ω := by rw [mul_one]; exact this
    · have h1 : 1 ≤ ‖ω‖ := (le_max_right R 1).trans h.le
      have hr : 0 < ‖ω‖ := by linarith
      have hk := key ω h1
      rw [hsplit ω h1] at hk
      have hsmall : ‖ω‖ ^ (-γ 1) ≤ c0 / (2 * (A + 1)) := hR _ ((le_max_left R 1).trans h.le)
      have hAs : A * ‖ω‖ ^ (-γ 1) ≤ c0 / 2 := by
        calc A * ‖ω‖ ^ (-γ 1) ≤ (A + 1) * (c0 / (2 * (A + 1))) :=
              mul_le_mul (by linarith) hsmall (rpow_nonneg hr.le _) (by linarith)
          _ = c0 / 2 := by field_simp
      have hP0 := rpow_pos_of_pos hr (-2 * β)
      have : c0 / 2 * ‖ω‖ ^ (-2 * β) ≤ f ω := by
        have := (abs_le.1 hk).1
        nlinarith
      calc min m (c0 / 2) * (1 + ‖ω‖) ^ (-2 * β) ≤ c0 / 2 * ‖ω‖ ^ (-2 * β) :=
            mul_le_mul (min_le_right _ _) (hcmp1 _ hr) (by positivity) (by positivity)
        _ ≤ f ω := this
  · have hM1 := le_max_left B (c0 + A)
    have hM2 := le_max_right B (c0 + A)
    rcases le_or_gt ‖ω‖ 1 with h | h
    · have hb := hB ω (mem_closedBall_zero_iff.2 h)
      rw [Real.norm_eq_abs] at hb
      have : (2 : ℝ) ^ (2 * β) * (1 + ‖ω‖) ^ (-2 * β) ≥ 1 := by
        have h2 : 1 + ‖ω‖ ≤ 2 := by linarith
        have : (2 : ℝ) ^ (-2 * β) ≤ (1 + ‖ω‖) ^ (-2 * β) :=
          rpow_le_rpow_of_nonpos (by positivity) h2 (by linarith)
        have e : (2 : ℝ) ^ (2 * β) * 2 ^ (-2 * β) = 1 := by rw [← rpow_add (by norm_num)]; simp
        nlinarith [rpow_pos_of_pos (two_pos : (0:ℝ) < 2) (2 * β)]
      have hpos' : 0 ≤ max B (c0 + A) + 1 := by linarith [hb.trans hM1, abs_nonneg (f ω)]
      calc f ω ≤ max B (c0 + A) + 1 := by linarith [le_abs_self (f ω)]
        _ ≤ (max B (c0 + A) + 1) * (2 ^ (2 * β) * (1 + ‖ω‖) ^ (-2 * β)) := le_mul_of_one_le_right hpos' this
        _ = _ := by ring
    · have h1 : 1 ≤ ‖ω‖ := h.le
      have hk := key ω h1
      have hP : ‖ω‖ ^ (-2 * β - γ 1) ≤ ‖ω‖ ^ (-2 * β) :=
        rpow_le_rpow_of_exponent_le h1 (by linarith)
      have hP0 := rpow_pos_of_pos (by linarith : (0:ℝ) < ‖ω‖) (-2 * β)
      have : f ω ≤ (c0 + A) * ‖ω‖ ^ (-2 * β) := by
        have := (abs_le.1 hk).2
        nlinarith [mul_le_mul_of_nonneg_left hP hA0]
      calc f ω ≤ (c0 + A) * ‖ω‖ ^ (-2 * β) := this
        _ ≤ (max B (c0 + A) + 1) * (2 ^ (2 * β) * (1 + ‖ω‖) ^ (-2 * β)) :=
          mul_le_mul (by linarith) (hcmp2 _ h1) hP0.le (by linarith)
        _ = _ := by ring

variable {d : ℕ} {δ βc : ℝ} (hd : 0 < d) (hδ : 0 < δ) (h2 : δ < 2) (hβd : (d : ℝ) < βc)
include hd hδ h2 hβd

lemma gcβc_pos : 0 < βc := lt_of_le_of_lt (Nat.cast_nonneg d) hβd

theorem gcFam_assumptionA (hpos : GCPos d δ βc) (hB : GCB1 d δ βc) : (gcFam d δ βc).AssumptionA :=
  assumptionA_of_pos_expansion _ (gcFam_exponents hδ h2) (by simp only [gcFam]; linarith)
    (gcJet d δ βc) (fun _ _ _ => rfl) (gcFam_c0_pos hδ h2 hd (gcβc_pos hd hδ h2 hβd))
    (gcF_continuous hδ hβd) hpos hB

theorem gcFam_assumptionB_paper (hB : GCB1 d δ βc) : (gcFam d δ βc).AssumptionB_paper where
  exponents := gcFam_exponents hδ h2
  coeff_C2 := fun _ _ _ => contDiffOn_const
  c0_pos := fun θ _ _ => gcFam_c0_pos hδ h2 hd (gcβc_pos hd hδ h2 hβd) θ
  expansion := hB

theorem gcFam_even : ∀ θ ω, (gcFam d δ βc).f θ (-ω) = (gcFam d δ βc).f θ ω := fun θ ω => gcF_even θ ω

theorem gcFam_measurable : ∀ θ, Measurable ((gcFam d δ βc).f θ) := fun θ =>
  (gcF_continuous hδ hβd θ).measurable

/-- The laws of the generalized Cauchy fields: the Gaussian fields with spectral density
`f_θ = (2π)^{-d} K̂_θ` (integrable by Assumption `ass:A`). -/
noncomputable def gcLaw (hpos : GCPos d δ βc) (hB : GCB1 d δ βc) : GCParam → Measure (Path d) :=
  fieldLawOfDensity (gcFam d δ βc).f (integrable_of_assumptionA _ (gcFam_assumptionA hd hδ h2 hβd hpos hB)
    fun θ => (gcFam_measurable hd hδ h2 hβd θ).aestronglyMeasurable)

/-- **Corollary `cor:families`(1) / `cor:familiesfull`(1), identification** (Theorem `thm:dichotomy` for the
generalized Cauchy family), given (A) `f_θ > 0` and (B) the expansion (B1): on a bounded domain with nonempty
interior the laws are equivalent iff all jet coefficients `c^{(j)} = σ² a^{-jδ} binom(-β_c/δ,j) c_{d,jδ}`
(`(j-1)δ ≤ d/2`, `jδ ∉ 2ℕ`) agree, and mutually singular otherwise. -/
theorem cor_families_gc (hpos : GCPos d δ βc) (hB : GCB1 d δ βc) (θ θ' : GCParam)
    {D : Set (Freq d)} (hD : IsBounded D) (hDi : (interior D).Nonempty) :
    (LawEquiv (gcLaw hd hδ h2 hβd hpos hB) θ θ' D ↔
        ∀ j, GCJet d δ j → gcCoef d δ βc θ j = gcCoef d δ βc θ' j) ∧
      (LawSingular (gcLaw hd hδ h2 hβd hpos hB) θ θ' D ↔
        ¬ ∀ j, GCJet d δ j → gcCoef d δ βc θ j = gcCoef d δ βc θ' j) := by
  have h := thm_dichotomy_paper_iff (gcFam_assumptionA hd hδ h2 hβd hpos hB)
    (gcFam_assumptionB_paper hd hδ h2 hβd hB) (gcFam_even hd hδ h2 hβd)
    (gcFam_measurable hd hδ h2 hβd) θ θ' hD hDi
  simp only [ne_eq, gcFam_jetMap_iff hδ h2 hd] at h
  exact h

/-- Microergodic parameter functions are exactly the functions of the jet `(c^{(j)})_{GCJet j}`. -/
theorem cor_families_gc_microergodic_iff (hpos : GCPos d δ βc) (hB : GCB1 d δ βc)
    {D : Set (Freq d)} (hD : IsBounded D) (hDi : (interior D).Nonempty) {X : Type*} (g : GCParam → X) :
    IsMicroergodic (gcLaw hd hδ h2 hβd hpos hB) D g ↔
      ∀ θ θ' : GCParam, (∀ j, GCJet d δ j → gcCoef d δ βc θ j = gcCoef d δ βc θ' j) → g θ = g θ' := by
  rw [gcLaw, isMicroergodic_iff_factorsThrough_jet_paper (gcFam_assumptionA hd hδ h2 hβd hpos hB)
    (gcFam_assumptionB_paper hd hδ h2 hβd hB) (gcFam_even hd hδ h2 hβd) (gcFam_measurable hd hδ h2 hβd)
    hD hDi g]
  simp only [Function.FactorsThrough, gcFam_jetMap_iff hδ h2 hd]

/-- **`prop:gc`, microergodicity**: `σ²` and `a` are separately microergodic (i.e. `θ ↦ θ` is) iff some `j ≥ 2`
has `(j-1)δ ≤ d/2` and `jδ ∉ 2ℕ`. -/
theorem cor_families_gc_microergodic (hpos : GCPos d δ βc) (hB : GCB1 d δ βc)
    {D : Set (Freq d)} (hD : IsBounded D) (hDi : (interior D).Nonempty) :
    IsMicroergodic (gcLaw hd hδ h2 hβd hpos hB) D (fun θ => θ) ↔
      SepMicro d δ := by
  rw [cor_families_gc_microergodic_iff hd hδ h2 hβd hpos hB hD hDi,
    ← gc_microergodic_iff (Nat.cast_pos.2 hd) hδ h2 (gcβc_pos hd hδ h2 hβd)]
  constructor
  · intro H σ2 a σ2' a' hσ ha hσ' ha' hj
    have := H (⟨σ2, hσ⟩, ⟨a, ha⟩) (⟨σ2', hσ'⟩, ⟨a', ha'⟩) hj
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at this
    exact this
  · intro H θ θ' hj
    obtain ⟨h1, h2'⟩ := H θ.1.1 θ.2.1 θ'.1.1 θ'.2.1 θ.1.2 θ.2.2 θ'.1.2 θ'.2.2 hj
    exact Prod.ext (Subtype.ext h1) (Subtype.ext h2')

/-- `σ² a^{-δ}` is always microergodic (it is a multiple of the leading coefficient `c^{(1)}`). -/
theorem cor_families_gc_product (hpos : GCPos d δ βc) (hB : GCB1 d δ βc)
    {D : Set (Freq d)} (hD : IsBounded D) (hDi : (interior D).Nonempty) :
    IsMicroergodic (gcLaw hd hδ h2 hβd hpos hB) D
      (fun θ => θ.1.1 * θ.2.1 ^ (-δ)) := by
  rw [cor_families_gc_microergodic_iff hd hδ h2 hβd hpos hB hD hDi]
  intro θ θ' hj
  have h := hj 1 (gcJet_one (Nat.cast_nonneg d) hδ h2)
  have hK : Ring.choose (-(βc / δ)) 1 * cds d (1 * δ) ≠ 0 :=
    gc_K_ne_zero (Nat.cast_pos.2 hd) hδ (gcβc_pos hd hδ h2 hβd) 1 (gcJet_one (Nat.cast_nonneg d) hδ h2)
  simp only [gcCoef, gcJetMap, Nat.cast_one, one_mul] at h hK
  exact mul_right_cancel₀ hK h

end Microergodic
