import Mathlib
import Microergodic.Families.GeneralizedCauchyAB
import Microergodic.Families.GeneralizedCauchyPositivity
import GaussianLean.CovarianceModels.GeneralizedCauchy
import GaussianLean.Fourier.WindowAutocorrelation

/-!
# The expansion (B1) for the generalized Cauchy family, and `prop:gc` / `cor:families`(1) unconditionally
(paper: Proposition `prop:gc`, part (B); Corollary `cor:familiesfull`(1))

* `gcB1`: `GCB1 d δ βc` (from `GaussianLean.gce_expansion` with `N = gcN d δ`, `V = ℝ^d`).
* `cor_families_gc_uncond`, `cor_families_gc_microergodic_iff_uncond`, `cor_families_gc_microergodic_uncond`,
  `cor_families_gc_product_uncond`: the generalized Cauchy corollaries with both analytic hypotheses
  discharged (`gcPos` from `Microergodic/Families/GeneralizedCauchyPositivity.lean`, `gcB1` here), for the laws `gcLawU`.
-/

namespace Microergodic

open GaussianLean MeasureTheory Finset Real Bornology Metric

set_option linter.unusedSectionVars false

variable {d : ℕ} {δ βc : ℝ}

lemma gcE_dimR : dimR (Freq d) = d := by simp [dimR]

/-- Indices `j ≤ N` outside the jet carry a zero coefficient (`j = 0` or `jδ ∈ 2ℕ`). -/
lemma gcE_coef_zero (hd : 0 < d) (hδ : 0 < δ) {j : ℕ} (hj : j ≤ gcN d δ) (hn : ¬ GCJet d δ j)
    (θ : GCParam) : gcCoef d δ βc θ j = 0 := by
  have hcds : cds d (j * δ) = 0 := by
    have hpos : (0 : ℝ) < d + j * δ := by
      have : (0 : ℝ) < d := by exact_mod_cast hd
      positivity
    rw [cds_eq_zero_iff hpos]
    by_contra hm
    apply hn
    refine ⟨?_, hm, ?_⟩
    · by_contra h0
      have : j = 0 := by omega
      subst this
      exact hm ⟨0, by simp⟩
    · have hj1 : (j : ℝ) - 1 ≤ ⌊(d : ℝ) / (2 * δ)⌋₊ := by
        unfold gcN at hj
        have : (j : ℝ) ≤ (⌊(d : ℝ) / (2 * δ)⌋₊ : ℕ) + 1 := by exact_mod_cast hj
        linarith
      have h3 : (j : ℝ) - 1 ≤ d / (2 * δ) :=
        hj1.trans (Nat.floor_le (div_nonneg (Nat.cast_nonneg d) (by positivity)))
      rw [le_div_iff₀ (by positivity)] at h3
      linarith
  simp [gcCoef, gcJetMap, hcds]

/-- The jet sum of `gcFam` is the full sum `∑_{j ≤ N} c^{(j)} |ω|^{-d-jδ}`. -/
lemma gcE_jetSum (hd : 0 < d) (hδ : 0 < δ) (h2 : δ < 2) (θ : GCParam) (ω : Freq d) :
    (gcFam d δ βc).jetSum ((gcFam d δ βc).c θ) ω =
      ∑ j ∈ range (gcN d δ + 1), gcCoef d δ βc θ j * ‖ω‖ ^ (-((d : ℝ) + j * δ)) := by
  have hc := gcS_card_pos (d := d) hδ h2
  have hsub : gcP d δ ⊆ range (gcN d δ + 1) := fun j hj =>
    mem_range.2 (Nat.lt_succ_of_le (gcJet_le_N ((mem_gcP hδ).1 hj) hδ))
  rw [← sum_subset hsub fun j hj hn => by
    rw [gcE_coef_zero hd hδ (Nat.lt_succ_iff.1 (mem_range.1 hj)) (fun h => hn ((mem_gcP hδ).2 h)) θ,
      zero_mul]]
  simp only [JetFamily.jetSum, gcFam]
  rw [Nat.sub_add_cancel hc]
  symm
  refine sum_bij (fun j hj => Classical.choose (gcGamma_surj hδ h2 hj)) ?_ ?_ ?_ ?_
  · intro j hj; exact mem_range.2 (Classical.choose_spec (gcGamma_surj hδ h2 hj)).1
  · intro j1 hj1 j2 hj2 h
    have e1 := (Classical.choose_spec (gcGamma_surj hδ h2 hj1)).2
    have e2 := (Classical.choose_spec (gcGamma_surj hδ h2 hj2)).2
    rw [h] at e1
    exact gcO_inj hδ h2 (e1.symm.trans e2)
  · intro k hk
    have hk' := mem_range.1 hk
    obtain ⟨j, hj, hjk⟩ := mem_image.1 (gcGamma_mem (d := d) (δ := δ) hk')
    refine ⟨j, hj, ?_⟩
    obtain ⟨hlt, e⟩ := Classical.choose_spec (gcGamma_surj hδ h2 hj)
    have h' := e.trans hjk
    rw [gcGamma_of_lt hlt, gcGamma_of_lt hk'] at h'
    exact congrArg Fin.val (((gcS d δ).orderEmbOfFin rfl).injective h')
  · intro j hj
    obtain ⟨-, e⟩ := Classical.choose_spec (gcGamma_surj hδ h2 hj)
    rw [gcJet_of_mem hδ h2 θ hj e, e]
    congr 1
    simp only [gcO]
    ring_nf

/-- **(B1) for the generalized Cauchy family.** -/
theorem gcB1 (hd : 0 < d) (hδ : 0 < δ) (h2 : δ < 2) (hβd : (d : ℝ) < βc) : GCB1 d δ βc := by
  intro θ
  have hfr : 0 < Module.finrank ℝ (Freq d) := by simpa using hd
  obtain ⟨C, hC⟩ := gce_expansion (V := Freq d) hfr θ.2.2 hδ (by rw [gcE_dimR]; exact hβd) (gcN d δ)
  simp only [gcE_dimR] at hC
  have hσ := θ.1.2
  refine ⟨θ.1.1 * C, fun ω hω => ?_⟩
  have hc := gcS_card_pos (d := d) hδ h2
  have hexp : -2 * (gcFam d δ βc).β - (gcFam d δ βc).γ ((gcFam d δ βc).J + 1) =
      -((d : ℝ) + (gcN d δ + 1) * δ) := by
    simp only [gcFam]; rw [Nat.sub_add_cancel hc, gcGamma_card]; ring
  rw [hexp, gcE_jetSum hd hδ h2]
  have hK : (fun x => ((gcK d δ βc θ x : ℝ) : ℂ)) =
      fun x => (θ.1.1 : ℂ) * (((1 + (‖x‖ / θ.2.1) ^ δ) ^ (-(βc / δ)) : ℝ) : ℂ) := by
    funext x; simp [gcK]
  show |gcF d δ βc θ ω - _| ≤ _
  unfold gcF
  rw [hK, paperFT_const_mul']
  set P := paperFT (fun x : Freq d => (((1 + (‖x‖ / θ.2.1) ^ δ) ^ (-(βc / δ)) : ℝ) : ℂ)) ω
  set S := ∑ j ∈ range (gcN d δ + 1), ((θ.2.1 ^ (-(j * δ)) * Ring.choose (-(βc / δ)) j *
    cPow (d : ℝ) (j * δ) * ‖ω‖ ^ (-((d : ℝ) + j * δ)) : ℝ) : ℂ)
  have hb := hC ω hω
  have hre : (((2 * π) ^ (-(d : ℝ)) : ℝ) : ℂ) * P - S =
      ((((2 * π) ^ (-(d : ℝ)) * P.re -
        ∑ j ∈ range (gcN d δ + 1), θ.2.1 ^ (-(j * δ)) * Ring.choose (-(βc / δ)) j *
          cPow (d : ℝ) (j * δ) * ‖ω‖ ^ (-((d : ℝ) + j * δ))) : ℝ) : ℂ) +
        (((2 * π) ^ (-(d : ℝ)) : ℝ) : ℂ) * (P.im : ℂ) * Complex.I := by
    simp only [S]
    push_cast
    conv_lhs => rw [← Complex.re_add_im P]
    ring
  have hkey : (2 * π) ^ (-(d : ℝ)) * ((θ.1.1 : ℂ) * P).re -
      ∑ j ∈ range (gcN d δ + 1), gcCoef d δ βc θ j * ‖ω‖ ^ (-((d : ℝ) + j * δ)) =
      θ.1.1 * ((((2 * π) ^ (-(d : ℝ)) : ℝ) : ℂ) * P - S).re := by
    rw [hre]
    simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, gcCoef, gcJetMap, cds, cPow, mul_assoc]
    rw [← mul_sum]
    ring
  rw [hkey, abs_mul, abs_of_pos hσ, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hb) hσ.le

variable (hd : 0 < d) (hδ : 0 < δ) (h2 : δ < 2) (hβd : (d : ℝ) < βc)
include hd hδ h2 hβd

/-- The generalized Cauchy field laws (both analytic hypotheses discharged). -/
noncomputable def gcLawU : GCParam → Measure (Path d) :=
  gcLaw hd hδ h2 hβd (gcPos hδ h2 hβd) (gcB1 hd hδ h2 hβd)

/-- **Corollary `cor:families`(1) / `cor:familiesfull`(1), identification, unconditional.** -/
theorem cor_families_gc_uncond (θ θ' : GCParam) {D : Set (Freq d)} (hD : IsBounded D)
    (hDi : (interior D).Nonempty) :
    (LawEquiv (gcLawU hd hδ h2 hβd) θ θ' D ↔
        ∀ j, GCJet d δ j → gcCoef d δ βc θ j = gcCoef d δ βc θ' j) ∧
      (LawSingular (gcLawU hd hδ h2 hβd) θ θ' D ↔
        ¬ ∀ j, GCJet d δ j → gcCoef d δ βc θ j = gcCoef d δ βc θ' j) :=
  cor_families_gc hd hδ h2 hβd _ _ θ θ' hD hDi

theorem cor_families_gc_microergodic_iff_uncond {D : Set (Freq d)} (hD : IsBounded D)
    (hDi : (interior D).Nonempty) {X : Type*} (g : GCParam → X) :
    IsMicroergodic (gcLawU hd hδ h2 hβd) D g ↔
      ∀ θ θ' : GCParam, (∀ j, GCJet d δ j → gcCoef d δ βc θ j = gcCoef d δ βc θ' j) → g θ = g θ' :=
  cor_families_gc_microergodic_iff hd hδ h2 hβd _ _ hD hDi g

/-- **`prop:gc`, unconditional**: `(σ², a)` separately microergodic iff `SepMicro d δ`. -/
theorem cor_families_gc_microergodic_uncond {D : Set (Freq d)} (hD : IsBounded D)
    (hDi : (interior D).Nonempty) :
    IsMicroergodic (gcLawU hd hδ h2 hβd) D (fun θ => θ) ↔ SepMicro d δ :=
  cor_families_gc_microergodic hd hδ h2 hβd _ _ hD hDi

theorem cor_families_gc_product_uncond {D : Set (Freq d)} (hD : IsBounded D)
    (hDi : (interior D).Nonempty) :
    IsMicroergodic (gcLawU hd hδ h2 hβd) D (fun θ => θ.1.1 * θ.2.1 ^ (-δ)) :=
  cor_families_gc_product hd hδ h2 hβd _ _ hD hDi

end Microergodic
