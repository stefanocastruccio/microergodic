import Mathlib
import Microergodic.Theorem1.JetDichotomy
import Microergodic.Families.GeneralizedCauchyJet
import Microergodic.Theorem1.Witness
import Microergodic.Families.MaternBasis
import GaussianLean.PowerTerms.GaussianTests

/-!
# Generalized Cauchy as a `JetFamily`: reduction of Proposition `prop:gc` / Corollary `cor:families`(1)
to two analytic facts about its spectral density
(paper: Proposition `prop:gc`, Corollary `cor:familiesfull`(1); Corollary
`cor:families`(1))

`K_θ(x) = σ² (1 + (|x|/a)^δ)^{-β_c/δ}`, `θ = (σ², a) ∈ (0,∞)²`, known `0 < δ < 2`, `β_c > d`,
spectral density `f_θ = (2π)^{-d} K̂_θ` (`gcF`, with `paperFT`), `2β = d + δ`.

* `gcK_integrable`: `K_θ ∈ L¹` (`β_c > d`), hence `f_θ` is continuous (`gcF_continuous`); `gcF_even`.
* `gcFam`: the `JetFamily`: jet indices `j ∈ gcP` (`GCJet`: `j ≥ 1`, `jδ ∉ 2ℕ`, `(j-1)δ ≤ d/2`), exponents the
  orders `(j-1)δ` in increasing order, `γ_{J+1} = Nδ` with `N = ⌊d/(2δ)⌋ + 1` (`> d/2`), coefficients
  `c^{(j)} = σ² a^{-jδ} binom(-β_c/δ, j) c_{d,jδ}` (`gcCoef`). `gcFam_exponents`, `gcFam_c0_pos`.
* `gcFam_assumptionA`: Assumption `ass:A` **from** (i) `f_θ > 0` everywhere and (ii) the expansion (B1)
  (two-sided bounds: compactness on a ball, leading term `c^{(1)} > 0` at infinity).
* `cor_families_gc`, `cor_families_gc_microergodic`: Theorem `thm:dichotomy` for the generalized Cauchy family,
  and `(σ², a)` separately microergodic ⇔ `SepMicro d δ`, under the hypotheses (i), (ii) (`GCPos`, `GCB1`).

The hypotheses (i) (`GCPos`) and (ii) (`GCB1`) are the analytic parts (A) and (B) of the proof of `prop:gc`
not formalized here.
-/

namespace Microergodic

open GaussianLean MeasureTheory Bornology Metric Finset Real

set_option linter.unusedSectionVars false

/-- Parameters `θ = (σ², a)`. -/
abbrev GCParam := PosReal × PosReal

variable (d : ℕ) (δ βc : ℝ)

/-- The covariance `K_θ(x) = σ² (1 + (|x|/a)^δ)^{-β_c/δ}`. -/
noncomputable def gcK (θ : GCParam) (x : Freq d) : ℝ :=
  θ.1.1 * (1 + (‖x‖ / θ.2.1) ^ δ) ^ (-(βc / δ))

/-- The spectral density `f_θ = (2π)^{-d} K̂_θ` (real part; `K_θ` is even and real). -/
noncomputable def gcF (θ : GCParam) (ω : Freq d) : ℝ :=
  (2 * π) ^ (-(d : ℝ)) * (paperFT (fun x => ((gcK d δ βc θ x : ℝ) : ℂ)) ω).re

/-- `N = ⌊d/(2δ)⌋ + 1`: the jet indices satisfy `j ≤ N` and `Nδ > d/2`. -/
noncomputable def gcN : ℕ := ⌊(d : ℝ) / (2 * δ)⌋₊ + 1

open Classical in
/-- The jet indices `{j : GCJet d δ j}`. -/
noncomputable def gcP : Finset ℕ := (range (gcN d δ + 1)).filter (fun j => GCJet d δ j)

/-- Relative order `(j - 1) δ` of the `|x|^{jδ}` term. -/
def gcO (j : ℕ) : ℝ := ((j : ℝ) - 1) * δ

/-- The set of jet orders. -/
noncomputable def gcS : Finset ℝ := (gcP d δ).image (gcO δ)

/-- Exponents: jet orders increasing, then `γ_{J+1} = Nδ`. -/
noncomputable def gcGamma (i : ℕ) : ℝ :=
  if h : i < (gcS d δ).card then (gcS d δ).orderEmbOfFin rfl ⟨i, h⟩
  else gcN d δ * δ + ((i - (gcS d δ).card : ℕ) : ℝ)

/-- `c^{(j)} = σ² a^{-jδ} binom(-β_c/δ, j) c_{d,jδ}` (the paper's coefficient). -/
noncomputable def gcCoef (θ : GCParam) (j : ℕ) : ℝ :=
  gcJetMap δ (fun j => Ring.choose (-(βc / δ)) j * cds d (j * δ)) θ.1.1 θ.2.1 j

/-- The jet coefficient of order `γ_k`. -/
noncomputable def gcJet (θ : GCParam) (k : ℕ) : ℝ :=
  ∑ j ∈ (gcP d δ).filter (fun j => gcO δ j = gcGamma d δ k), gcCoef d δ βc θ j

/-- **The generalized Cauchy jet family.** -/
noncomputable def gcFam : JetFamily GCParam d where
  β := (d + δ) / 2
  J := (gcS d δ).card - 1
  γ := gcGamma d δ
  f := gcF d δ βc
  c := fun θ k _ => gcJet d δ βc θ k

/-- (i) of the proof of `prop:gc` (A): `f_θ > 0` everywhere. -/
def GCPos : Prop := ∀ θ ω, 0 < gcF d δ βc θ ω

/-- (ii) of the proof of `prop:gc` (B): the expansion (B1). -/
def GCB1 : Prop := ∀ θ, (gcFam d δ βc).IsExpansion ((gcFam d δ βc).f θ) ((gcFam d δ βc).c θ)

variable {d δ βc}

/-! ### Elementary properties of `K` and `f` -/

lemma one_add_rpow_le (hδ : 0 < δ) {s : ℝ} (hs : 0 ≤ s) : (1 + s) ^ δ ≤ 2 ^ δ * (1 + s ^ δ) := by
  rcases le_total s 1 with h | h
  · calc (1 + s) ^ δ ≤ 2 ^ δ := rpow_le_rpow (by positivity) (by linarith) hδ.le
      _ ≤ 2 ^ δ * (1 + s ^ δ) := le_mul_of_one_le_right (by positivity)
          (by have := rpow_nonneg hs δ; linarith)
  · calc (1 + s) ^ δ ≤ (2 * s) ^ δ := rpow_le_rpow (by positivity) (by linarith) hδ.le
      _ = 2 ^ δ * s ^ δ := mul_rpow (by norm_num) hs
      _ ≤ 2 ^ δ * (1 + s ^ δ) := by gcongr; linarith

lemma gcK_le (hδ : 0 < δ) (hβ : 0 < βc) (θ : GCParam) (x : Freq d) :
    |gcK d δ βc θ x| ≤ θ.1.1 * 2 ^ βc * (1 + ‖θ.2.1⁻¹ • x‖) ^ (-βc) := by
  have hs : 0 ≤ ‖x‖ / θ.2.1 := div_nonneg (norm_nonneg _) θ.2.2.le
  have e : ‖θ.2.1⁻¹ • x‖ = ‖x‖ / θ.2.1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos θ.2.2]; ring
  rw [e]
  set s := ‖x‖ / θ.2.1
  have h1 : 0 < 1 + s ^ δ := by have := rpow_nonneg hs δ; linarith
  have hpos : 0 ≤ gcK d δ βc θ x := mul_nonneg θ.1.2.le (rpow_nonneg h1.le _)
  rw [abs_of_nonneg hpos, gcK, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ θ.1.2.le
  -- `(1 + s^δ)^{-β_c/δ} ≤ 2^{β_c} (1 + s)^{-β_c}`
  have key := one_add_rpow_le hδ hs
  have hl : (1 + s ^ δ) ^ (-(βc / δ)) ≤ ((1 + s) ^ δ / 2 ^ δ) ^ (-(βc / δ)) := by
    apply rpow_le_rpow_of_nonpos (by positivity) _ (by have := div_pos hβ hδ; linarith)
    rw [div_le_iff₀ (by positivity)]; linarith
  refine hl.trans (le_of_eq ?_)
  rw [div_rpow (by positivity) (by positivity), ← rpow_mul (by positivity), ← rpow_mul (by norm_num),
    show δ * -(βc / δ) = -βc by field_simp, rpow_neg (by norm_num : (0:ℝ) ≤ 2), div_inv_eq_mul, mul_comm]

lemma gcK_continuous (hδ : 0 < δ) (θ : GCParam) : Continuous (gcK d δ βc θ) := by
  unfold gcK
  refine continuous_const.mul (Continuous.rpow_const ?_ fun x => Or.inl ?_)
  · exact continuous_const.add ((continuous_norm.div_const _).rpow_const fun _ => Or.inr hδ.le)
  · have := rpow_nonneg (div_nonneg (norm_nonneg x) θ.2.2.le) δ; linarith

lemma gcK_integrable (hδ : 0 < δ) (hβd : (d : ℝ) < βc) (θ : GCParam) :
    Integrable (fun x => ((gcK d δ βc θ x : ℝ) : ℂ)) := by
  have hβ : 0 < βc := lt_of_le_of_lt (Nat.cast_nonneg d) hβd
  have hI : Integrable (fun x : Freq d => (1 + ‖x‖) ^ (-βc)) :=
    integrable_one_add_norm (by simpa using hβd)
  have hI' : Integrable (fun x : Freq d => θ.1.1 * 2 ^ βc * (1 + ‖θ.2.1⁻¹ • x‖) ^ (-βc)) :=
    (hI.comp_smul (inv_ne_zero θ.2.2.ne')).const_mul _
  refine (hI'.mono' (gcK_continuous hδ θ).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simpa using gcK_le hδ hβ θ x)).ofReal

lemma gcF_continuous (hδ : 0 < δ) (hβd : (d : ℝ) < βc) (θ : GCParam) : Continuous (gcF d δ βc θ) :=
  continuous_const.mul (Complex.continuous_re.comp (continuous_paperFT (gcK_integrable hδ hβd θ)))

lemma gcF_even (θ : GCParam) (ω : Freq d) : gcF d δ βc θ (-ω) = gcF d δ βc θ ω := by
  have h : paperFT (fun x => ((gcK d δ βc θ x : ℝ) : ℂ)) (-ω) =
      paperFT (fun x => ((gcK d δ βc θ x : ℝ) : ℂ)) ω := by
    unfold paperFT
    rw [← integral_neg_eq_self (fun t : Freq d => Complex.exp (-((inner ℝ t (-ω) : ℝ) : ℂ) * Complex.I) *
      ((gcK d δ βc θ t : ℝ) : ℂ))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only [inner_neg_left, inner_neg_right, neg_neg, gcK, norm_neg]
  unfold gcF; rw [h]

/-! ### Exponents -/

lemma gcJet_le_N {j : ℕ} (hj : GCJet d δ j) (hδ : 0 < δ) : j ≤ gcN d δ := by
  have h := hj.2.2
  have hx : ((j : ℝ) - 1) ≤ (d : ℝ) / (2 * δ) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have : j - 1 ≤ ⌊(d : ℝ) / (2 * δ)⌋₊ := by
    apply Nat.le_floor
    have := hj.1
    push_cast [this]; linarith
  unfold gcN; omega

lemma mem_gcP (hδ : 0 < δ) {j : ℕ} : j ∈ gcP d δ ↔ GCJet d δ j := by
  classical
  simp only [gcP, mem_filter, mem_range]
  exact ⟨fun h => h.2, fun h => ⟨Nat.lt_succ_of_le (gcJet_le_N h hδ), h⟩⟩

lemma gcN_gt (hδ : 0 < δ) : (d : ℝ) < 2 * (gcN d δ * δ) := by
  have := Nat.lt_floor_add_one ((d : ℝ) / (2 * δ))
  rw [div_lt_iff₀ (by positivity)] at this
  unfold gcN; push_cast; linarith

lemma gcS_bounds (hδ : 0 < δ) {s : ℝ} (hs : s ∈ gcS d δ) : 0 ≤ s ∧ 2 * s ≤ d := by
  obtain ⟨j, hj, rfl⟩ := mem_image.1 hs
  have hj' := (mem_gcP hδ).1 hj
  have : (1 : ℝ) ≤ j := by exact_mod_cast hj'.1
  exact ⟨mul_nonneg (by linarith) hδ.le, hj'.2.2⟩

lemma one_mem_gcP (hδ : 0 < δ) (h2 : δ < 2) : 1 ∈ gcP d δ :=
  (mem_gcP hδ).2 (gcJet_one (Nat.cast_nonneg d) hδ h2)

lemma gcS_card_pos (hδ : 0 < δ) (h2 : δ < 2) : 0 < (gcS d δ).card :=
  card_pos.2 ⟨_, mem_image_of_mem _ (one_mem_gcP (d := d) hδ h2)⟩

lemma gcGamma_of_lt {i : ℕ} (h : i < (gcS d δ).card) :
    gcGamma d δ i = (gcS d δ).orderEmbOfFin rfl ⟨i, h⟩ := by
  unfold gcGamma; simp [h]

lemma gcGamma_card : gcGamma d δ (gcS d δ).card = gcN d δ * δ := by
  simp [gcGamma]

lemma gcGamma_mem {i : ℕ} (h : i < (gcS d δ).card) : gcGamma d δ i ∈ gcS d δ := by
  rw [gcGamma_of_lt h]; exact orderEmbOfFin_mem _ _ _

variable (hδ : 0 < δ) (h2 : δ < 2)
include hδ h2

lemma gcGamma_zero : gcGamma d δ 0 = 0 := by
  have hc := gcS_card_pos (d := d) hδ h2
  rw [gcGamma_of_lt hc, orderEmbOfFin_zero rfl hc]
  have hz : (0 : ℝ) ∈ gcS d δ := by
    have e : gcO δ 1 = 0 := by simp [gcO]
    rw [← e]; exact mem_image_of_mem _ (one_mem_gcP hδ h2)
  exact le_antisymm (min'_le _ _ hz) ((le_min'_iff _ _).2 fun s hs => (gcS_bounds hδ hs).1)

theorem gcFam_exponents : (gcFam d δ βc).Exponents where
  gamma_zero := gcGamma_zero hδ h2
  gamma_lt := by
    intro i hi
    have hc := gcS_card_pos (d := d) hδ h2
    show gcGamma d δ i < gcGamma d δ (i + 1)
    have hi' : i < (gcS d δ).card := by simp only [gcFam] at hi; omega
    rcases Nat.lt_or_ge (i + 1) (gcS d δ).card with h | h
    · rw [gcGamma_of_lt hi', gcGamma_of_lt h]
      exact (gcS d δ).orderEmbOfFin rfl |>.strictMono (by simp [Fin.lt_def])
    · have he : i + 1 = (gcS d δ).card := by omega
      rw [he, gcGamma_card]
      have := (gcS_bounds hδ (gcGamma_mem hi')).2
      linarith [gcN_gt (d := d) hδ]
  gamma_J_le := by
    have hc := gcS_card_pos (d := d) hδ h2
    show 2 * gcGamma d δ ((gcS d δ).card - 1) ≤ d
    exact (gcS_bounds hδ (gcGamma_mem (by omega))).2
  gamma_J1_gt := by
    show (d : ℝ) < 2 * gcGamma d δ ((gcS d δ).card - 1 + 1)
    have hc := gcS_card_pos (d := d) hδ h2
    rw [Nat.sub_add_cancel hc, gcGamma_card]
    exact gcN_gt hδ

/-- The filter defining `gcJet θ k` is the singleton of the unique index of order `γ_k`. -/
lemma gcO_inj {i j : ℕ} (h : gcO δ i = gcO δ j) : i = j := by
  unfold gcO at h
  have := mul_right_cancel₀ hδ.ne' h
  exact_mod_cast (by linarith : (i : ℝ) = j)

lemma gcJet_of_mem (θ : GCParam) {j : ℕ} (hj : j ∈ gcP d δ) {k : ℕ} (hk : gcGamma d δ k = gcO δ j) :
    gcJet d δ βc θ k = gcCoef d δ βc θ j := by
  unfold gcJet
  rw [show (gcP d δ).filter (fun i => gcO δ i = gcGamma d δ k) = {j} by
    ext i; simp only [mem_filter, mem_singleton, hk]
    exact ⟨fun h => gcO_inj hδ h2 h.2, fun h => by subst h; exact ⟨hj, rfl⟩⟩, sum_singleton]

theorem gcFam_c0_pos (hd : 0 < d) (hβ : 0 < βc) (θ : GCParam) : 0 < gcJet d δ βc θ 0 := by
  rw [gcJet_of_mem hδ h2 θ (one_mem_gcP hδ h2) (by rw [gcGamma_zero hδ h2]; simp [gcO])]
  have := gc_c1_pos (d := d) (Nat.cast_pos.2 hd) hδ h2 hβ θ.1.2 θ.2.2
  simpa [gcCoef, gcJetMap, mul_assoc] using this

/-- Each index `k ≤ J` has its index `j ∈ gcP` of order `γ_k`, and every `j ∈ gcP` occurs. -/
lemma gcGamma_surj {j : ℕ} (hj : j ∈ gcP d δ) : ∃ k < (gcS d δ).card, gcGamma d δ k = gcO δ j := by
  have hm : gcO δ j ∈ gcS d δ := mem_image_of_mem _ hj
  obtain ⟨k, hk⟩ : gcO δ j ∈ Set.range ((gcS d δ).orderEmbOfFin rfl) := by
    rw [range_orderEmbOfFin]; exact hm
  exact ⟨k, k.2, by rw [gcGamma_of_lt k.2]; exact hk⟩

lemma gcFam_jetMap_iff (hd : 0 < d) (θ θ' : GCParam) :
    (gcFam d δ βc).jetMap θ = (gcFam d δ βc).jetMap θ' ↔
      ∀ j, GCJet d δ j → gcCoef d δ βc θ j = gcCoef d δ βc θ' j := by
  rw [JetFamily.jetMap_eq_iff]
  obtain ⟨y, hy, -⟩ := exists_unit hd
  constructor
  · intro h j hj
    obtain ⟨k, hk, hkj⟩ := gcGamma_surj hδ h2 ((mem_gcP hδ).2 hj)
    have := h k (by simp only [gcFam]; omega) y (by simpa using hy)
    simp only [gcFam] at this
    rwa [gcJet_of_mem hδ h2 θ ((mem_gcP hδ).2 hj) hkj, gcJet_of_mem hδ h2 θ' ((mem_gcP hδ).2 hj) hkj] at this
  · intro h k hk _ _
    simp only [gcFam]
    unfold gcJet
    exact sum_congr rfl fun j hj => h j ((mem_gcP hδ).1 (mem_filter.1 hj).1)

end Microergodic
