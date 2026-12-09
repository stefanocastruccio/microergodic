import Mathlib
import Microergodic.Families.MaternAllDimensions
import Microergodic.Families.MaternMixtures

/-!
# Corollary `cor:families`(2) / `cor:familiesfull`(2): Matérn mixtures satisfy Assumptions A–B
(paper: the paper Corollary `cor:families`(2); the paper Corollary `cor:familiesfull`(2) and paragraph
"Matérn mixtures" of Section `app:families`)

`f_θ = ∑_{l=0}^{L} w_l C_{ν_l} σ_l² α_l^{2ν_l} (α_l² + |ω|²)^{-ν_l-d/2}` with `w_l, σ_l², α_l > 0`, known
`ν_l > 0`, `ν_0 = min_l ν_l` (the paper's `ν_1`), `β = ν_0 + d/2`.

* The relative orders are `o(l, j) = 2(ν_l - ν_0) + 2j` (`mixOrder`); the jet keeps the pairs with `2o(l,j) ≤ d`
  (`mixP`, `lt_mixN_iff`), the exponents `γ_0 < ⋯ < γ_J` are the distinct such orders in increasing order
  (`mixS`, `mixGamma`: coinciding orders merged), `γ_{J+1} = min_l o(l, n_l) > d/2`, and the merged coefficient of
  order `γ_k` is `∑_{o(l,j) = γ_k} C_{ν_l} w_l σ_l² α_l^{2ν_l} binom(-ν_l-d/2, j) α_l^{2j}` (`mixJet`).
* `mixFam_assumptionA`, `mixFam_assumptionB_paper`: **Assumptions `ass:A` and `ass:B`** (with (B1)).
* `cor_families_mixture`: Theorem `thm:dichotomy` for the mixture: equivalent iff all merged jet coefficients
  agree, singular otherwise; `cor_families_mixture_microergodic`: microergodic ⇔ function of the merged jet.
* `mixJet_single`: if no other pair has the order of `(l, 0)`, its coefficient is `C_{ν_l} w_l σ_l² α_l^{2ν_l}`;
  `mixJet_prod`: the jet depends on `(w_l, σ_l²)` only through `w_lσ_l²`.
-/

namespace Microergodic

open GaussianLean MeasureTheory Bornology Metric Finset Real

set_option linter.unusedSectionVars false

/-- Mixture parameters `θ = (w_l, σ_l², α_l)_{l ≤ L}`. -/
structure MixParam (L : ℕ) where
  w : Fin (L + 1) → ℝ
  σ2 : Fin (L + 1) → ℝ
  α : Fin (L + 1) → ℝ
  w_pos : ∀ l, 0 < w l
  σ2_pos : ∀ l, 0 < σ2 l
  α_pos : ∀ l, 0 < α l

variable {L : ℕ} (d : ℕ) (ν : Fin (L + 1) → ℝ)

/-- `K_l = C_{ν_l} w_l σ_l² α_l^{2ν_l}`. -/
noncomputable def mixK (θ : MixParam L) (l : Fin (L + 1)) : ℝ :=
  maternCnu d (ν l) * (θ.w l * θ.σ2 l * θ.α l ^ (2 * ν l))

/-- The number of jet terms of component `l`: `j < n_l ↔ 2 o(l, j) ≤ d`. -/
noncomputable def mixN (l : Fin (L + 1)) : ℕ :=
  if 4 * (ν l - ν 0) ≤ d then ⌊((d : ℝ) - 4 * (ν l - ν 0)) / 4⌋₊ + 1 else 0

/-- The kept pairs `(l, j)`. -/
noncomputable def mixP : Finset (Σ _ : Fin (L + 1), ℕ) := univ.sigma fun l => range (mixN d ν l)

/-- The order of a pair. -/
def mixO (p : Σ _ : Fin (L + 1), ℕ) : ℝ := mixOrder (ν p.1) (ν 0) p.2

/-- The set of distinct kept orders. -/
noncomputable def mixS : Finset ℝ := (mixP d ν).image (mixO ν)

/-- `γ_{J+1} = min_l o(l, n_l)`. -/
noncomputable def mixGR : ℝ := univ.inf' univ_nonempty fun l => mixOrder (ν l) (ν 0) (mixN d ν l)

/-- The exponents: the kept orders in increasing order, then `γ_{J+1} = mixGR`. -/
noncomputable def mixGamma (i : ℕ) : ℝ :=
  if h : i < (mixS d ν).card then (mixS d ν).orderEmbOfFin rfl ⟨i, h⟩ else mixGR d ν + ((i - (mixS d ν).card : ℕ) : ℝ)

/-- The coefficient of the pair `(l, j)`: `K_l binom(-β_l, j) α_l^{2j}`. -/
noncomputable def mixCoef (θ : MixParam L) (p : Σ _ : Fin (L + 1), ℕ) : ℝ :=
  mixK d ν θ p.1 * mwc p.2 (ν p.1 + d / 2) * (θ.α p.1 ^ 2) ^ p.2

/-- The merged jet coefficient of order `γ_k`. -/
noncomputable def mixJet (θ : MixParam L) (k : ℕ) : ℝ :=
  ∑ p ∈ (mixP d ν).filter (fun p => mixO ν p = mixGamma d ν k), mixCoef d ν θ p

/-- **The Matérn mixture jet family.** -/
noncomputable def mixFam : JetFamily (MixParam L) d where
  β := ν 0 + d / 2
  J := (mixS d ν).card - 1
  γ := mixGamma d ν
  f := fun θ ω => ∑ l, mixK d ν θ l * (θ.α l ^ 2 + ‖ω‖ ^ 2) ^ (-(ν l + d / 2))
  c := fun θ k _ => mixJet d ν θ k

variable {d ν}
variable (hν : ∀ l, 0 < ν l) (h0 : ∀ l, ν 0 ≤ ν l)
include hν h0

lemma lt_mixN_iff (l : Fin (L + 1)) (j : ℕ) : j < mixN d ν l ↔ 2 * mixOrder (ν l) (ν 0) j ≤ d := by
  unfold mixN mixOrder
  split_ifs with h
  · have hx : (0 : ℝ) ≤ ((d : ℝ) - 4 * (ν l - ν 0)) / 4 := by linarith
    rw [Nat.lt_succ_iff, Nat.le_floor_iff hx]
    constructor <;> intro h' <;> linarith
  · simp only [Nat.not_lt_zero, false_iff]
    intro h'; have : (0 : ℝ) ≤ j := j.cast_nonneg; exact h (by linarith)

lemma mem_mixP {p : Σ _ : Fin (L + 1), ℕ} : p ∈ mixP d ν ↔ 2 * mixO ν p ≤ d := by
  simp only [mixP, mem_sigma, mem_univ, mem_range, true_and]; exact lt_mixN_iff hν h0 p.1 p.2

lemma mixS_bounds {s : ℝ} (hs : s ∈ mixS d ν) : 0 ≤ s ∧ 2 * s ≤ d := by
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hs
  exact ⟨mix_order_nonneg (h0 p.1) p.2, (mem_mixP hν h0).1 hp⟩

lemma zero_mem_mixP : (⟨0, 0⟩ : Σ _ : Fin (L + 1), ℕ) ∈ mixP d ν := by
  rw [mem_mixP hν h0]; simp [mixO, mixOrder]

lemma mixS_card_pos : 0 < (mixS d ν).card :=
  card_pos.2 ⟨_, mem_image_of_mem _ (zero_mem_mixP (d := d) hν h0)⟩

lemma mixGR_gt : (d : ℝ) < 2 * mixGR d ν := by
  have : (d : ℝ) / 2 < mixGR d ν := by
    rw [mixGR, lt_inf'_iff]
    intro l _
    have := (lt_mixN_iff hν h0 l (mixN d ν l)).not.1 (lt_irrefl _)
    linarith
  linarith

lemma mixGamma_of_lt {i : ℕ} (h : i < (mixS d ν).card) :
    mixGamma d ν i = (mixS d ν).orderEmbOfFin rfl ⟨i, h⟩ := by
  unfold mixGamma; simp [h]

lemma mixGamma_card : mixGamma d ν (mixS d ν).card = mixGR d ν := by
  simp [mixGamma]

lemma mixGamma_mem {i : ℕ} (h : i < (mixS d ν).card) : mixGamma d ν i ∈ mixS d ν := by
  rw [mixGamma_of_lt hν h0 h]; exact orderEmbOfFin_mem _ _ _

lemma mixFam_J : (mixFam d ν).J + 1 = (mixS d ν).card := by
  have := mixS_card_pos (d := d) hν h0; simp only [mixFam]; omega

theorem mixFam_exponents : (mixFam d ν).Exponents where
  gamma_zero := by
    have hc := mixS_card_pos (d := d) hν h0
    show mixGamma d ν 0 = 0
    rw [mixGamma_of_lt hν h0 hc, orderEmbOfFin_zero rfl hc]
    have hz : (0 : ℝ) ∈ mixS d ν := by
      have e : mixO ν ⟨0, 0⟩ = 0 := by simp [mixO, mixOrder]
      rw [← e]; exact mem_image_of_mem (mixO ν) (zero_mem_mixP (d := d) hν h0)
    refine le_antisymm (min'_le _ _ hz) ?_
    exact (le_min'_iff _ _).2 fun s hs => (mixS_bounds hν h0 hs).1
  gamma_lt := by
    intro i hi
    have hJ := mixFam_J (d := d) hν h0
    show mixGamma d ν i < mixGamma d ν (i + 1)
    have hi' : i < (mixS d ν).card := by simp only [mixFam] at hi; omega
    rcases Nat.lt_or_ge (i + 1) (mixS d ν).card with h | h
    · rw [mixGamma_of_lt hν h0 hi', mixGamma_of_lt hν h0 h]
      exact (mixS d ν).orderEmbOfFin rfl |>.strictMono (by simp [Fin.lt_def])
    · have he : i + 1 = (mixS d ν).card := by omega
      rw [he, mixGamma_card (d := d) hν h0]
      have := (mixS_bounds hν h0 (mixGamma_mem hν h0 hi')).2
      linarith [mixGR_gt (d := d) hν h0]
  gamma_J_le := by
    have hc := mixS_card_pos (d := d) hν h0
    show 2 * mixGamma d ν ((mixS d ν).card - 1) ≤ d
    exact (mixS_bounds hν h0 (mixGamma_mem hν h0 (by omega))).2
  gamma_J1_gt := by
    show (d : ℝ) < 2 * mixGamma d ν ((mixS d ν).card - 1 + 1)
    have hc := mixS_card_pos (d := d) hν h0
    rw [Nat.sub_add_cancel hc, mixGamma_card (d := d) hν h0]
    exact mixGR_gt (d := d) hν h0

lemma mixK_pos (θ : MixParam L) (l : Fin (L + 1)) : 0 < mixK d ν θ l :=
  mul_pos (maternCnu_pos d (hν l)) (mul_pos (mul_pos (θ.w_pos l) (θ.σ2_pos l)) (rpow_pos_of_pos (θ.α_pos l) _))

theorem mixFam_assumptionA : (mixFam d ν).AssumptionA := by
  have hd : (0 : ℝ) ≤ d / 2 := by positivity
  refine ⟨by simp only [mixFam]; linarith [hν 0], fun θ => ?_⟩
  set β := ν 0 + (d : ℝ) / 2
  have hβl : ∀ l, β ≤ ν l + d / 2 := fun l => by simp only [β]; linarith [h0 l]
  have hβ0 : ∀ l, 0 ≤ ν l + d / 2 := fun l => by linarith [hν l]
  have ha : ∀ l, 0 < θ.α l ^ 2 := fun l => pow_pos (θ.α_pos l) 2
  set B : Fin (L + 1) → ℝ := fun l => (min (θ.α l ^ 2) 1 / 2) ^ (-(ν l + d / 2))
  have hB : ∀ l, 0 ≤ B l := fun l => by
    have := lt_min (ha l) one_pos; positivity
  refine ⟨mixK d ν θ 0 * (θ.α 0 ^ 2 + 1) ^ (-β), ∑ l, mixK d ν θ l * B l + 1,
    mul_pos (mixK_pos (d := d) hν h0 θ 0) (by have := ha 0; positivity), by
      have : 0 ≤ ∑ l, mixK d ν θ l * B l := sum_nonneg fun l _ => mul_nonneg (mixK_pos (d := d) hν h0 θ l).le (hB l)
      linarith, fun ω => ?_⟩
  have e : -2 * (mixFam d ν).β = -(2 * β) := by simp only [mixFam, β]; ring
  rw [e]
  show _ ≤ ∑ l, mixK d ν θ l * (θ.α l ^ 2 + ‖ω‖ ^ 2) ^ (-(ν l + d / 2)) ∧
    ∑ l, mixK d ν θ l * (θ.α l ^ 2 + ‖ω‖ ^ 2) ^ (-(ν l + d / 2)) ≤ _
  have hX : 0 ≤ (1 + ‖ω‖) ^ (-(2 * β)) := by positivity
  have hterm : ∀ l, 0 ≤ mixK d ν θ l * (θ.α l ^ 2 + ‖ω‖ ^ 2) ^ (-(ν l + d / 2)) := fun l =>
    mul_nonneg (mixK_pos (d := d) hν h0 θ l).le (by have := ha l; positivity)
  constructor
  · have h1 := (mw_bracket (ha 0) (hβ0 0) le_rfl (norm_nonneg ω)).1
    have h2 : mixK d ν θ 0 * (θ.α 0 ^ 2 + ‖ω‖ ^ 2) ^ (-(ν 0 + d / 2)) ≤
        ∑ l, mixK d ν θ l * (θ.α l ^ 2 + ‖ω‖ ^ 2) ^ (-(ν l + d / 2)) :=
      single_le_sum (fun l _ => hterm l) (mem_univ 0)
    have h3 := mul_le_mul_of_nonneg_left h1 (mixK_pos (d := d) hν h0 θ 0).le
    simp only [β] at *
    nlinarith
  · have hbd : ∀ l, mixK d ν θ l * (θ.α l ^ 2 + ‖ω‖ ^ 2) ^ (-(ν l + d / 2)) ≤
        mixK d ν θ l * B l * (1 + ‖ω‖) ^ (-(2 * β)) := by
      intro l
      have h1 := (mw_bracket (ha l) (hβ0 l) le_rfl (norm_nonneg ω)).2
      have h2 : (1 + ‖ω‖) ^ (-(2 * (ν l + d / 2))) ≤ (1 + ‖ω‖) ^ (-(2 * β)) :=
        rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg ω]) (by linarith [hβl l])
      have h3 : (θ.α l ^ 2 + ‖ω‖ ^ 2) ^ (-(ν l + d / 2)) ≤ B l * (1 + ‖ω‖) ^ (-(2 * β)) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (hB l))
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h3 (mixK_pos (d := d) hν h0 θ l).le
    calc ∑ l, mixK d ν θ l * (θ.α l ^ 2 + ‖ω‖ ^ 2) ^ (-(ν l + d / 2))
        ≤ ∑ l, mixK d ν θ l * B l * (1 + ‖ω‖) ^ (-(2 * β)) := sum_le_sum fun l _ => hbd l
      _ = (∑ l, mixK d ν θ l * B l) * (1 + ‖ω‖) ^ (-(2 * β)) := by rw [sum_mul]
      _ ≤ (∑ l, mixK d ν θ l * B l + 1) * (1 + ‖ω‖) ^ (-(2 * β)) := by nlinarith

/-- Regrouping the merged jet: `∑_{k ≤ J} (∑_{o(p) = γ_k} g p) = ∑_{p} g p`. -/
lemma mix_regroup (g : (Σ _ : Fin (L + 1), ℕ) → ℝ) (G : ℝ → ℝ)
    (hG : ∀ p ∈ mixP d ν, g p = G (mixO ν p)) (F : ℕ → ℝ) (hF : ∀ k, F k = G (mixGamma d ν k)) :
    ∑ k ∈ range ((mixFam d ν).J + 1), (∑ p ∈ (mixP d ν).filter (fun p => mixO ν p = mixGamma d ν k),
      mixCoef d ν θ' p) * F k = ∑ p ∈ mixP d ν, mixCoef d ν θ' p * g p := by
  rw [mixFam_J (d := d) hν h0]
  have hmaps : ∀ p ∈ mixP d ν, mixO ν p ∈ mixS d ν := fun p hp => mem_image_of_mem _ hp
  rw [← sum_fiberwise_of_maps_to hmaps]
  set oe := (mixS d ν).orderEmbOfFin rfl
  have hS : mixS d ν = univ.image oe := (image_orderEmbOfFin_univ _ rfl).symm
  conv_rhs => rw [hS]
  rw [sum_image (fun a _ b _ h => oe.injective h), ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun k _ => ?_
  rw [hF, mixGamma_of_lt hν h0 k.isLt, sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [mem_filter] at hp
  rw [hG p hp.1, hp.2]

theorem mixFam_expansion (θ : MixParam L) :
    (mixFam d ν).IsExpansion ((mixFam d ν).f θ) ((mixFam d ν).c θ) := by
  set β := ν 0 + (d : ℝ) / 2
  have hβl : ∀ l, 0 ≤ ν l + (d : ℝ) / 2 := fun l => by have := hν l; positivity
  set n := mixN d ν
  set Bl : Fin (L + 1) → ℝ := fun l => mixK d ν θ l *
    (2 ^ ((ν l + d / 2) + n l) * ((ν l + d / 2) + n l) ^ n l * |θ.α l ^ 2| ^ n l)
  refine ⟨∑ l, Bl l, fun ω hω => ?_⟩
  set r := ‖ω‖
  have hr : 0 < r := by linarith
  have hE : -2 * (mixFam d ν).β - (mixFam d ν).γ ((mixFam d ν).J + 1) = -2 * β - mixGR d ν := by
    rw [mixFam_J (d := d) hν h0]; simp only [mixFam]; rw [mixGamma_card (d := d) hν h0]
  rw [hE]
  -- the jet sum
  have hjet : (mixFam d ν).jetSum ((mixFam d ν).c θ) ω =
      ∑ p ∈ mixP d ν, mixCoef d ν θ p * r ^ (-2 * β - mixO ν p) := by
    simp only [JetFamily.jetSum]
    exact mix_regroup hν h0 (θ' := θ) (fun p => r ^ (-2 * β - mixO ν p)) (fun s => r ^ (-2 * β - s))
      (fun _ _ => rfl) _ (fun k => rfl)
  have hkey : (mixFam d ν).f θ ω - (mixFam d ν).jetSum ((mixFam d ν).c θ) ω =
      ∑ l, mixK d ν θ l * mwR (n l) (ν l + d / 2) (θ.α l ^ 2) (0 + r ^ 2) := by
    rw [hjet, mixP, sum_sigma]
    show ∑ l, mixK d ν θ l * (θ.α l ^ 2 + ‖ω‖ ^ 2) ^ (-(ν l + d / 2)) - _ = _
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun l _ => ?_
    rw [mwR, zero_add, mul_sub, mul_sum]
    refine congrArg₂ (· - ·) rfl (sum_congr rfl fun j _ => ?_)
    have : r ^ (-2 * β - mixO ν ⟨l, j⟩) = (r ^ 2) ^ (-(ν l + d / 2) - (j : ℝ)) := by
      rw [← rpow_natCast, ← rpow_mul hr.le]; simp only [mixO, mixOrder, β]; push_cast; ring_nf
    rw [this, mixCoef]; ring
  rw [hkey]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun l _ => ?_
  have hb := mwR_val_le (n l) (hβl l) le_rfl hr (A := θ.α l ^ 2) (by nlinarith [sq_nonneg (θ.α l), sq_nonneg r])
  have hK := mixK_pos (d := d) hν h0 θ l
  have hexp : -(2 * (ν l + d / 2) + 2 * (n l : ℝ)) ≤ -2 * β - mixGR d ν := by
    have : mixGR d ν ≤ mixOrder (ν l) (ν 0) (n l) := inf'_le _ (mem_univ l)
    simp only [mixOrder] at this; simp only [β]; linarith
  have hrr : r ^ (-(2 * (ν l + d / 2) + 2 * (n l : ℝ))) ≤ r ^ (-2 * β - mixGR d ν) :=
    rpow_le_rpow_of_exponent_le hω hexp
  rw [abs_mul, abs_of_pos hK]
  have hQ : 0 ≤ 2 ^ ((ν l + d / 2) + n l) * ((ν l + d / 2) + n l) ^ n l * |θ.α l ^ 2| ^ n l := by
    have := hβl l; positivity
  calc mixK d ν θ l * |mwR (n l) (ν l + d / 2) (θ.α l ^ 2) (0 + r ^ 2)|
      ≤ mixK d ν θ l * (2 ^ ((ν l + d / 2) + n l) * ((ν l + d / 2) + n l) ^ n l * |θ.α l ^ 2| ^ n l *
          r ^ (-(2 * (ν l + d / 2) + 2 * (n l : ℝ)))) := mul_le_mul_of_nonneg_left hb hK.le
    _ ≤ mixK d ν θ l * (2 ^ ((ν l + d / 2) + n l) * ((ν l + d / 2) + n l) ^ n l * |θ.α l ^ 2| ^ n l *
          r ^ (-2 * β - mixGR d ν)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrr hQ) hK.le
    _ = Bl l * r ^ (-2 * β - mixGR d ν) := by simp only [Bl]; ring

theorem mixFam_assumptionB_paper : (mixFam d ν).AssumptionB_paper where
  exponents := mixFam_exponents hν h0
  coeff_C2 := fun _ _ _ => contDiffOn_const
  c0_pos := fun θ _ _ => by
    show 0 < mixJet d ν θ 0
    have hg0 : mixGamma d ν 0 = 0 := (mixFam_exponents hν h0).gamma_zero
    unfold mixJet
    refine sum_pos (fun p hp => ?_) ⟨⟨0, 0⟩, mem_filter.2 ⟨zero_mem_mixP (d := d) hν h0, by
      rw [hg0]; simp [mixO, mixOrder]⟩⟩
    rw [mem_filter, hg0] at hp
    have hj : p.2 = 0 := ((mix_order_eq_zero_iff (h0 p.1) p.2).1 hp.2).2
    rw [mixCoef, hj, mwc_zero, pow_zero, mul_one, mul_one]
    exact mixK_pos (d := d) hν h0 θ p.1
  expansion := mixFam_expansion hν h0

theorem mixFam_even : ∀ θ ω, (mixFam d ν).f θ (-ω) = (mixFam d ν).f θ ω := by
  intro θ ω; simp [mixFam]

theorem mixFam_measurable : ∀ θ, Measurable ((mixFam d ν).f θ) := fun θ => by
  show Measurable fun ω : Freq d => ∑ l, mixK d ν θ l * (θ.α l ^ 2 + ‖ω‖ ^ 2) ^ (-(ν l + d / 2))
  refine Finset.measurable_sum _ fun l _ => (continuous_const.mul ?_).measurable
  exact (continuous_const.add (continuous_norm.pow 2)).rpow_const fun ω =>
    Or.inl (by have := pow_pos (θ.α_pos l) 2; have := sq_nonneg ‖ω‖; exact (show (0:ℝ) < θ.α l ^ 2 + ‖ω‖ ^ 2 by linarith).ne')

omit hν h0 in
/-- The laws of the mixture fields. -/
noncomputable def mixLaw (d : ℕ) (ν : Fin (L + 1) → ℝ) (hν : ∀ l, 0 < ν l) (h0 : ∀ l, ν 0 ≤ ν l) :
    MixParam L → Measure (Path d) :=
  fieldLawOfDensity (mixFam d ν).f
    (integrable_of_assumptionA _ (mixFam_assumptionA hν h0) fun θ => (mixFam_measurable hν h0 θ).aestronglyMeasurable)

lemma mixFam_jetMap_iff (hd : 0 < d) (θ θ' : MixParam L) :
    (mixFam d ν).jetMap θ = (mixFam d ν).jetMap θ' ↔
      ∀ k ≤ (mixS d ν).card - 1, mixJet d ν θ k = mixJet d ν θ' k := by
  rw [JetFamily.jetMap_eq_iff]
  obtain ⟨y, hy, -⟩ := exists_unit hd
  exact ⟨fun h k hk => h k hk y (by simpa using hy), fun h k hk _ _ => h k hk⟩

/-- **Corollary `cor:families`(2) (Matérn mixtures), identification** from Theorem `thm:dichotomy`: on a bounded
domain with nonempty interior, the laws are equivalent iff all merged jet coefficients (orders `≤ d/2`) agree, and
mutually singular otherwise. -/
theorem cor_families_mixture (hd : 0 < d) (θ θ' : MixParam L)
    {D : Set (Freq d)} (hD : IsBounded D) (hDi : (interior D).Nonempty) :
    (LawEquiv (mixLaw d ν hν h0) θ θ' D ↔ ∀ k ≤ (mixS d ν).card - 1, mixJet d ν θ k = mixJet d ν θ' k) ∧
      (LawSingular (mixLaw d ν hν h0) θ θ' D ↔
        ¬ ∀ k ≤ (mixS d ν).card - 1, mixJet d ν θ k = mixJet d ν θ' k) := by
  have h := thm_dichotomy_paper_iff (mixFam_assumptionA hν h0) (mixFam_assumptionB_paper hν h0)
    (mixFam_even hν h0) (mixFam_measurable hν h0) θ θ' hD hDi
  simp only [ne_eq, mixFam_jetMap_iff hν h0 hd] at h
  exact h

/-- Microergodic parameter functions are exactly the functions of the merged jet. -/
theorem cor_families_mixture_microergodic (hd : 0 < d) {D : Set (Freq d)} (hD : IsBounded D)
    (hDi : (interior D).Nonempty) {X : Type*} (g : MixParam L → X) :
    IsMicroergodic (mixLaw d ν hν h0) D g ↔
      ∀ θ θ' : MixParam L, (∀ k ≤ (mixS d ν).card - 1, mixJet d ν θ k = mixJet d ν θ' k) → g θ = g θ' := by
  rw [mixLaw, isMicroergodic_iff_factorsThrough_jet_paper (mixFam_assumptionA hν h0)
    (mixFam_assumptionB_paper hν h0) (mixFam_even hν h0) (mixFam_measurable hν h0) hD hDi g]
  simp only [Function.FactorsThrough, mixFam_jetMap_iff hν h0 hd]

omit hν h0 in
/-- If `(l, 0)` is the only kept pair of its order `γ_k`, the merged coefficient is
`C_{ν_l} w_l σ_l² α_l^{2ν_l}`. -/
theorem mixJet_single (θ : MixParam L) {k : ℕ} {l : Fin (L + 1)}
    (huniq : (mixP d ν).filter (fun p => mixO ν p = mixGamma d ν k) = {⟨l, 0⟩}) :
    mixJet d ν θ k = maternCnu d (ν l) * (θ.w l * θ.σ2 l * θ.α l ^ (2 * ν l)) := by
  rw [mixJet, huniq, sum_singleton, mixCoef, mwc_zero, pow_zero, mul_one, mul_one, mixK]

omit hν h0 in
/-- The jet depends on `(w_l, σ_l²)` only through the products `w_lσ_l²` (weights and variances are not
separately identifiable). -/
theorem mixJet_prod (θ θ' : MixParam L) (hw : ∀ l, θ.w l * θ.σ2 l = θ'.w l * θ'.σ2 l) (ha : θ.α = θ'.α)
    (k : ℕ) : mixJet d ν θ k = mixJet d ν θ' k := by
  unfold mixJet mixCoef mixK
  refine sum_congr rfl fun p _ => ?_
  rw [hw, ha]

end Microergodic
