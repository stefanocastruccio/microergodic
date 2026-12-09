import Mathlib
import Microergodic.Theorem1.GenuineField
import GaussianLean.Dichotomy.Expansions

/-!
# Theorem `thm:dichotomy`: `LocVarExpansions` from the symbol bounds of the cut-off jet terms
(paper: *The diagonal entries*)

The hypothesis `JetFamily.LocVarExpansions` of `thm_dichotomy_final` is derived here from
`JetFamily.CutoffSymbolBounds`: each jet term `c_j(θ, ω/|ω|) |ω|^{-2β-γ_j}`, cut off near the origin, is a `C²`
bounded function with the global symbol bounds of Lemma `lem:smooth`. Lemma `lem:smooth`
(`GaussianLean.locVar_symbol`), Lemma `lem:peetre` for the remainder (`GaussianLean.abs_locVar_le_of_weight`),
(B1), continuity of the coefficients on the sphere and the exponent conditions give the expansions, with
`δ = min{2, γ_1, γ_{j*+1} - γ_{j*}}` as in the paper and `P = ‖χ̂‖²`.

`thm_dichotomy_of_symbols` is Theorem `thm:dichotomy` for the genuine field under Assumption `ass:A`, (B1),
measurability and evenness of the densities, and `CutoffSymbolBounds` only;
`isMicroergodic_iff_factorsThrough_jet_of_symbols` is the identification corollary.
-/

namespace Microergodic

open GaussianLean MeasureTheory Bornology Finset
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

variable {d : ℕ} {Θ : Type*} (F : JetFamily Θ d)

/-- **Symbol bounds of the cut-off jet terms** (paper: "Multiply each homogeneous
term by `1 - η₀` … since the angular factors are `C²`, [the results] satisfy the symbol bounds of Lemma
`lem:smooth`"; Assumption `ass:B` asks `c_j(θ, ·) ∈ C²(S^{d-1})`). For every `θ` and `j ≤ J` there is a `C²` bounded
function `p_{θ,j}` equal to `c_j(θ, ω/|ω|) |ω|^{-2β-γ_j}` for `|ω| ≥ 1`, with
`‖Dp(ω)‖ ≤ C(1+|ω|)^{-2β-γ_j-1}` and `‖D²p(ω)‖ ≤ C(1+|ω|)^{-2β-γ_j-2}`. -/
def JetFamily.CutoffSymbolBounds : Prop :=
  ∃ p : Θ → ℕ → Freq d → ℝ, ∀ θ, ∀ j ≤ F.J, SymbolBounds (p θ j) (2 * F.β + F.γ j) ∧
    ∀ ω : Freq d, 1 ≤ ‖ω‖ → p θ j ω = F.c θ j (dir ω) * ‖ω‖ ^ (-2 * F.β - F.γ j)

/-! ### Elementary lemmas -/

lemma symbolBounds_zero (s : ℝ) : SymbolBounds (fun _ : Freq d => (0 : ℝ)) s := by
  refine ⟨contDiff_const, ⟨0, fun _ => by simp⟩, ⟨0, fun ω => ?_⟩, ⟨0, fun ω => ?_⟩⟩
  · simp
  · have : fderiv ℝ (fun _ : Freq d => (0 : ℝ)) = fun _ => 0 := by funext x; simp
    rw [this, zero_mul]
    have h2 : fderiv ℝ (fun _ : Freq d => (0 : Freq d →L[ℝ] ℝ)) ω = 0 := fderiv_const_apply _
    rw [h2]; exact (ContinuousLinearMap.opNorm_zero).le

lemma symbolBounds_sub {p q : Freq d → ℝ} {s : ℝ} (hp : SymbolBounds p s) (hq : SymbolBounds q s) :
    SymbolBounds (fun ω => p ω - q ω) s := by
  obtain ⟨hp2, ⟨P₀, hP₀⟩, ⟨P₁, hP₁⟩, ⟨P₂, hP₂⟩⟩ := hp
  obtain ⟨hq2, ⟨Q₀, hQ₀⟩, ⟨Q₁, hQ₁⟩, ⟨Q₂, hQ₂⟩⟩ := hq
  have hpd : Differentiable ℝ p := hp2.differentiable (by norm_num)
  have hqd : Differentiable ℝ q := hq2.differentiable (by norm_num)
  have hpd' : Differentiable ℝ (fderiv ℝ p) :=
    (hp2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hqd' : Differentiable ℝ (fderiv ℝ q) :=
    (hq2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have e1 : fderiv ℝ (fun ω => p ω - q ω) = fun ω => fderiv ℝ p ω - fderiv ℝ q ω := by
    funext ω; exact fderiv_sub (hpd ω) (hqd ω)
  have e2 : fderiv ℝ (fderiv ℝ (fun ω => p ω - q ω)) =
      fun ω => fderiv ℝ (fderiv ℝ p) ω - fderiv ℝ (fderiv ℝ q) ω := by
    rw [e1]; funext ω; exact fderiv_sub (hpd' ω) (hqd' ω)
  refine ⟨hp2.sub hq2, ⟨P₀ + Q₀, fun ω => (abs_sub _ _).trans (add_le_add (hP₀ ω) (hQ₀ ω))⟩,
    ⟨P₁ + Q₁, fun ω => ?_⟩, ⟨P₂ + Q₂, fun ω => ?_⟩⟩
  · rw [e1, add_mul]; exact (norm_sub_le _ _).trans (add_le_add (hP₁ ω) (hQ₁ ω))
  · rw [e2, add_mul]
    exact le_trans (norm_sub_le (fderiv ℝ (fderiv ℝ p) ω) (fderiv ℝ (fderiv ℝ q) ω))
      (add_le_add (hP₂ ω) (hQ₂ ω))

/-- A function bounded by `M` and by `C|ω|^{-t}` for `|ω| ≥ 1` is `O((1+|ω|)^{-t})`. -/
lemma weight_bound {g : Freq d → ℝ} {M CR t : ℝ} (ht : 0 ≤ t) (hM : ∀ ω, |g ω| ≤ M)
    (hR : ∀ ω, 1 ≤ ‖ω‖ → |g ω| ≤ CR * ‖ω‖ ^ (-t)) :
    ∃ K : ℝ, ∀ ω, |g ω| ≤ K * (1 + ‖ω‖) ^ (-t) := by
  refine ⟨(|M| + |CR|) * 2 ^ t, fun ω => ?_⟩
  have h1 : 0 < 1 + ‖ω‖ := by positivity
  have hw : 0 < (1 + ‖ω‖) ^ (-t) := Real.rpow_pos_of_pos h1 _
  have h2t : 0 < (2 : ℝ) ^ t := Real.rpow_pos_of_pos (by norm_num) _
  rcases le_or_gt 1 ‖ω‖ with hω | hω
  · have hk : 0 < ‖ω‖ := by linarith
    have e : ‖ω‖ ^ (-t) ≤ 2 ^ t * (1 + ‖ω‖) ^ (-t) := by
      have h3 : (2 * ‖ω‖) ^ (-t) ≤ (1 + ‖ω‖) ^ (-t) :=
        Real.rpow_le_rpow_of_nonpos h1 (by linarith) (by linarith)
      rw [Real.mul_rpow (by norm_num) hk.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at h3
      have : ‖ω‖ ^ (-t) = 2 ^ t * ((2 ^ t)⁻¹ * ‖ω‖ ^ (-t)) := by field_simp
      rw [this]; exact mul_le_mul_of_nonneg_left h3 h2t.le
    calc |g ω| ≤ CR * ‖ω‖ ^ (-t) := hR ω hω
      _ ≤ |CR| * ‖ω‖ ^ (-t) := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |CR| * (2 ^ t * (1 + ‖ω‖) ^ (-t)) := mul_le_mul_of_nonneg_left e (abs_nonneg _)
      _ ≤ (|M| + |CR|) * 2 ^ t * (1 + ‖ω‖) ^ (-t) := by
          have := mul_nonneg (abs_nonneg M) (mul_nonneg h2t.le hw.le)
          rw [show (|M| + |CR|) * 2 ^ t * (1 + ‖ω‖) ^ (-t) =
            |M| * (2 ^ t * (1 + ‖ω‖) ^ (-t)) + |CR| * (2 ^ t * (1 + ‖ω‖) ^ (-t)) by ring]
          linarith
  · have e : 1 ≤ 2 ^ t * (1 + ‖ω‖) ^ (-t) := by
      have h3 : (2 : ℝ) ^ (-t) ≤ (1 + ‖ω‖) ^ (-t) :=
        Real.rpow_le_rpow_of_nonpos h1 (by linarith) (by linarith)
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at h3
      have := mul_le_mul_of_nonneg_left h3 h2t.le
      rwa [mul_inv_cancel₀ h2t.ne'] at this
    calc |g ω| ≤ M := hM ω
      _ ≤ |M| := le_abs_self _
      _ ≤ |M| * (2 ^ t * (1 + ‖ω‖) ^ (-t)) := le_mul_of_one_le_right (abs_nonneg _) e
      _ ≤ (|M| + |CR|) * 2 ^ t * (1 + ‖ω‖) ^ (-t) := by
          have := mul_nonneg (abs_nonneg CR) (mul_nonneg h2t.le hw.le)
          rw [show (|M| + |CR|) * 2 ^ t * (1 + ‖ω‖) ^ (-t) =
            |M| * (2 ^ t * (1 + ‖ω‖) ^ (-t)) + |CR| * (2 ^ t * (1 + ‖ω‖) ^ (-t)) by ring]
          linarith

/-! ### The core expansion -/

/-- **The expansion of `v_g` for a jet-type `g`.** Let `S = {i ≤ J : i ≥ j}`, `q_i` (`i ≤ J`) with symbol bounds of
order `b + γ_i` and `q_i(ω) = e_i(ω/|ω|)|ω|^{-b-γ_i}` for `|ω| ≥ 1` (`|e_i| ≤ M` on the sphere), and
`g - ∑_{i ∈ S} q_i = O(|ω|^{-t})` at infinity, `g` bounded measurable. If `δ ≤ 2`, `δ ≤ γ_i - γ_j` for `j < i ≤ J`
and `b + γ_j + δ ≤ t`, then `|v_g(k) - P e_j(k/|k|)|k|^{-b-γ_j}| ≤ E |k|^{-b-γ_j-δ}` for `|k| ≥ 1`. -/
theorem locVar_jet_core {χ : Freq d → ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ)))
    (hχs : HasCompactSupport (fun t => (χ t : ℂ))) {b : ℝ} (hb : 0 ≤ b) {γ : ℕ → ℝ} {J j : ℕ} (hjJ : j ≤ J)
    (hγ0 : ∀ i, 0 ≤ γ i) {δ t : ℝ} (hδ0 : 0 ≤ δ) (hδ2 : δ ≤ 2) (hδγ : ∀ i, j < i → i ≤ J → δ ≤ γ i - γ j)
    (ht : b + γ j + δ ≤ t) (e : ℕ → Freq d → ℝ) {M : ℝ} (he : ∀ i ≤ J, ∀ y : Freq d, ‖y‖ = 1 → |e i y| ≤ M)
    (q : ℕ → Freq d → ℝ) (hq : ∀ i ≤ J, SymbolBounds (q i) (b + γ i))
    (hqeq : ∀ i ≤ J, ∀ ω : Freq d, 1 ≤ ‖ω‖ → q i ω = e i (dir ω) * ‖ω‖ ^ (-b - γ i))
    {g : Freq d → ℝ} (hgm : AEStronglyMeasurable g) {Mg : ℝ} (hgb : ∀ ω, |g ω| ≤ Mg) {CR : ℝ}
    (hR : ∀ ω : Freq d, 1 ≤ ‖ω‖ →
      |g ω - ∑ i ∈ (range (J + 1)).filter (j ≤ ·), q i ω| ≤ CR * ‖ω‖ ^ (-t)) :
    ∃ E : ℝ, ∀ k : Freq d, 1 ≤ ‖k‖ →
      |locVar g (taperWindow χ) k - (∫ η, ‖taperWindow χ η‖ ^ 2) * e j (dir k) * ‖k‖ ^ (-b - γ j)| ≤
        E * ‖k‖ ^ (-b - γ j - δ) := by
  classical
  set S := (range (J + 1)).filter (j ≤ ·)
  set q' : ℕ → Freq d → ℝ := fun i => if i ≤ J then q i else fun _ => 0
  have hq' : ∀ i, SymbolBounds (q' i) (b + γ i) := fun i => by
    by_cases hi : i ≤ J
    · simp only [q', hi, ite_true]; exact hq i hi
    · simp only [q', hi, ite_false]; exact symbolBounds_zero _
  have hσ : ∀ i, 0 ≤ (b + γ i) + 1 := fun i => by linarith [hγ0 i]
  have hS : ∀ i ∈ S, i ≤ J ∧ j ≤ i := fun i hi => by
    simp only [S, mem_filter, mem_range] at hi; exact ⟨by omega, hi.2⟩
  have hqq : ∀ i ∈ S, q' i = q i := fun i hi => by simp [q', (hS i hi).1]
  have hsumq : ∀ ω, ∑ i ∈ S, (1 : ℝ) * q' i ω = ∑ i ∈ S, q i ω := fun ω =>
    sum_congr rfl fun i hi => by rw [one_mul, hqq i hi]
  -- the remainder is `O((1+|ω|)^{-t})`
  have hbdd : ∀ i, ∃ C, ∀ ω, |q' i ω| ≤ C := fun i => (hq' i).2.1
  choose Cq hCq using hbdd
  have ht0 : 0 ≤ t := by linarith [hγ0 j]
  obtain ⟨Kr0, hKr0⟩ := weight_bound (g := fun ω => g ω - ∑ i ∈ S, (1 : ℝ) * q' i ω)
    (M := Mg + ∑ i ∈ S, Cq i) ht0
    (fun ω => (abs_sub _ _).trans (add_le_add (hgb ω) ((abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun i _ => by rw [one_mul]; exact hCq i ω))))
    (fun ω hω => by rw [hsumq]; exact hR ω hω)
  obtain ⟨Kq, Kr, hK⟩ := locVar_expansion hχ hχs S (fun _ => 1) q' (fun i => b + γ i) hσ hq' hgm hKr0
  set P := ∫ η, ‖taperWindow χ η‖ ^ 2
  have hP0 : 0 ≤ P := integral_nonneg fun η => sq_nonneg _
  have hjS : j ∈ S := by simp only [S, mem_filter, mem_range]; constructor <;> omega
  refine ⟨∑ i ∈ S, |Kq i| + |Kr| + P * ∑ _i ∈ S, |M|, fun k hk => ?_⟩
  have hk0 : 0 < ‖k‖ := by linarith
  have hkne : k ≠ 0 := norm_pos_iff.1 hk0
  set w := ‖k‖ ^ (-b - γ j - δ)
  have hw0 : 0 ≤ w := by positivity
  -- elementary weight comparisons
  have hpw : ∀ a : ℝ, b + γ j + δ ≤ a → (1 + ‖k‖) ^ (-a) ≤ w := by
    intro a ha
    have ha0 : 0 ≤ a := by linarith [hγ0 j]
    calc (1 + ‖k‖) ^ (-a) ≤ ‖k‖ ^ (-a) := Real.rpow_le_rpow_of_nonpos hk0 (by linarith) (by linarith)
      _ ≤ w := Real.rpow_le_rpow_of_exponent_le hk (by linarith)
  have hγS : ∀ i ∈ S, γ j ≤ γ i := fun i hi => by
    rcases eq_or_lt_of_le (hS i hi).2 with h | h
    · rw [h]
    · linarith [hδγ i h (hS i hi).1]
  have hmain := hK k hk0
  rw [hsumq] at hmain
  -- the jet part
  have hjet : ∑ i ∈ S, q i k = e j (dir k) * ‖k‖ ^ (-b - γ j) +
      ∑ i ∈ S.erase j, e i (dir k) * ‖k‖ ^ (-b - γ i) := by
    rw [← add_sum_erase S _ hjS]
    rw [hqeq j (hS j hjS).1 k hk]
    congr 1
    exact sum_congr rfl fun i hi => hqeq i (hS i (mem_of_mem_erase hi)).1 k hk
  have htail : |∑ i ∈ S.erase j, e i (dir k) * ‖k‖ ^ (-b - γ i)| ≤ ∑ _i ∈ S, |M| * w := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i hi => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (erase_subset j S) fun _ _ _ => by positivity))
    have hiS := mem_of_mem_erase hi
    have hij : j < i := lt_of_le_of_ne (hS i hiS).2 (Ne.symm (ne_of_mem_erase hi))
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hk0 _)]
    have h1 := (he i (hS i hiS).1 (dir k) (norm_dir hkne)).trans (le_abs_self M)
    have h2 : ‖k‖ ^ (-b - γ i) ≤ w :=
      Real.rpow_le_rpow_of_exponent_le hk (by linarith [hδγ i hij (hS i hiS).1])
    exact mul_le_mul h1 h2 (by positivity) (abs_nonneg _)
  have herr : ∑ i ∈ S, Kq i * (1 + ‖k‖) ^ (-(b + γ i + 2)) + Kr * (1 + ‖k‖) ^ (-t) ≤
      (∑ i ∈ S, |Kq i| + |Kr|) * w := by
    rw [add_mul, sum_mul]
    refine add_le_add (sum_le_sum fun i hi => ?_) ?_
    · exact mul_le_mul (le_abs_self _) (hpw _ (by linarith [hγS i hi])) (by positivity) (abs_nonneg _)
    · exact mul_le_mul (le_abs_self _) (hpw _ ht) (by positivity) (abs_nonneg _)
  rw [hjet] at hmain
  have hsplit : locVar g (taperWindow χ) k - P * e j (dir k) * ‖k‖ ^ (-b - γ j) =
      (locVar g (taperWindow χ) k - P * (e j (dir k) * ‖k‖ ^ (-b - γ j) +
        ∑ i ∈ S.erase j, e i (dir k) * ‖k‖ ^ (-b - γ i))) +
      P * ∑ i ∈ S.erase j, e i (dir k) * ‖k‖ ^ (-b - γ i) := by ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hP0]
  have := mul_le_mul_of_nonneg_left htail hP0
  rw [← sum_mul] at this
  calc _ ≤ (∑ i ∈ S, |Kq i| + |Kr|) * w + P * ((∑ _i ∈ S, |M|) * w) := add_le_add (hmain.trans herr) this
    _ = _ := by ring

/-! ### `LocVarExpansions` from the symbol bounds -/

variable {F}

lemma JetFamily.Exponents.gamma_nonneg {F : JetFamily Θ d} (hE : F.Exponents) (i : ℕ) (hi : i ≤ F.J + 1) :
    0 ≤ F.γ i := by
  rcases Nat.eq_zero_or_pos i with h | h
  · rw [h, hE.gamma_zero]
  · have := hE.lt_of_lt 0 i h hi; rw [hE.gamma_zero] at this; exact this.le

lemma JetFamily.Exponents.gamma_mono {F : JetFamily Θ d} (hE : F.Exponents) {i k : ℕ} (hik : i ≤ k)
    (hk : k ≤ F.J + 1) : F.γ i ≤ F.γ k := by
  rcases eq_or_lt_of_le hik with h | h
  · rw [h]
  · exact (hE.lt_of_lt i k h hk).le

/-- **`LocVarExpansions` from the symbol bounds of the cut-off jet terms** (Lemma `lem:smooth` + Lemma `lem:peetre`
+ (B1)), with `δ = min{2, γ_1, γ_{j+1} - γ_j}`. -/
theorem locVarExpansions_of_cutoffSymbolBounds (hA : F.AssumptionA) (hB : F.AssumptionB1)
    (hmeas : ∀ θ, Measurable (F.f θ)) (hsym : F.CutoffSymbolBounds) : F.LocVarExpansions := by
  classical
  obtain ⟨p, hp⟩ := hsym
  intro χ hχ hχs hχ0 θ θ' j hj hprev hdiff
  have hE := hB.exponents
  obtain ⟨hAd, hAc, -, ⟨η₀, hη₀⟩⟩ := taper_window_props hχ hχs hχ0
  set P := ∫ η, ‖taperWindow χ η‖ ^ 2
  have hP : 0 < P := by
    have := integral_weight_normSq_pos hAd hAc hη₀ 0
    simpa using this
  have hβ : 0 ≤ 2 * F.β := by
    have := hA.beta_gt; have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  -- `γ` is extended by `γ_{J+1}` beyond `J + 1` only through the indices we use
  set γ' : ℕ → ℝ := fun i => if i ≤ F.J + 1 then F.γ i else F.γ (F.J + 1)
  have hγ'0 : ∀ i, 0 ≤ γ' i := fun i => by
    by_cases hi : i ≤ F.J + 1
    · simp only [γ', hi, ite_true]; exact hE.gamma_nonneg i hi
    · simp only [γ', hi, ite_false]; exact hE.gamma_nonneg _ le_rfl
  have hγ'eq : ∀ i ≤ F.J + 1, γ' i = F.γ i := fun i hi => by simp [γ', hi]
  set δ := min 2 (min (F.γ 1 - F.γ 0) (F.γ (j + 1) - F.γ j))
  have hδ : 0 < δ := by
    refine lt_min (by norm_num) (lt_min ?_ ?_)
    · have := hE.gamma_lt 0 (Nat.zero_le _); linarith
    · have := hE.gamma_lt j hj; linarith
  have hδ2 : δ ≤ 2 := min_le_left _ _
  -- coefficient bounds on the sphere
  have hsne : (Metric.sphere (0 : Freq d) 1).Nonempty := by
    obtain ⟨y, hy, -⟩ := hdiff; exact ⟨y, by simpa using hy⟩
  have hcb : ∀ θ'' : Θ, ∃ M, ∀ i ≤ F.J, ∀ y : Freq d, ‖y‖ = 1 → |F.c θ'' i y| ≤ M := by
    intro θ''
    have : ∀ i, ∃ M, i ≤ F.J → ∀ y : Freq d, ‖y‖ = 1 → |F.c θ'' i y| ≤ M := by
      intro i
      by_cases hi : i ≤ F.J
      · obtain ⟨M, hM⟩ := (isCompact_sphere (0 : Freq d) 1).exists_bound_of_continuousOn
          (hB.coeff_cont θ'' i hi)
        exact ⟨M, fun _ y hy => by
          have := hM y (by simpa using hy); rwa [Real.norm_eq_abs] at this⟩
      · exact ⟨0, fun h => absurd h hi⟩
    choose M hM using this
    exact ⟨∑ i ∈ range (F.J + 1), |M i|, fun i hi y hy => (hM i hi y hy).trans ((le_abs_self _).trans
      (single_le_sum (f := fun i => |M i|) (fun _ _ => abs_nonneg _) (mem_range.2 (by omega))))⟩
  obtain ⟨M, hM⟩ := hcb θ
  obtain ⟨M', hM'⟩ := hcb θ'
  -- densities: bounds
  obtain ⟨-, Cf, -, -, -, -, hfpos, hfb⟩ := bounds_neg hA θ
  obtain ⟨-, Cf', -, -, -, -, hfpos', hfb'⟩ := bounds_neg hA θ'
  obtain ⟨CR, hCR⟩ := hB.expansion θ
  obtain ⟨CR', hCR'⟩ := hB.expansion θ'
  have hjetsum : ∀ θ'' : Θ, ∀ ω : Freq d, 1 ≤ ‖ω‖ →
      F.jetSum (F.c θ'') ω = ∑ i ∈ range (F.J + 1), p θ'' i ω := fun θ'' ω hω =>
    sum_congr rfl fun i hi => ((hp θ'' i (by simp at hi; omega)).2 ω hω).symm
  have hexpo : ∀ i, -2 * F.β - F.γ i = -(2 * F.β) - F.γ i := fun i => by ring
  set t := 2 * F.β + F.γ (F.J + 1)
  have hR_of : ∀ θ'' : Θ, ∀ C, (∀ ω : Freq d, 1 ≤ ‖ω‖ →
      |F.f θ'' ω - F.jetSum (F.c θ'') ω| ≤ C * ‖ω‖ ^ (-2 * F.β - F.γ (F.J + 1))) →
      ∀ ω : Freq d, 1 ≤ ‖ω‖ → |F.f θ'' ω - ∑ i ∈ range (F.J + 1), p θ'' i ω| ≤ C * ‖ω‖ ^ (-t) := by
    intro θ'' C hC ω hω
    rw [← hjetsum θ'' ω hω, show -t = -2 * F.β - F.γ (F.J + 1) by simp only [t]; ring]
    exact hC ω hω
  have hδγ : ∀ j₀ ≤ F.J, δ ≤ F.γ (j₀ + 1) - F.γ j₀ → ∀ i, j₀ < i → i ≤ F.J → δ ≤ γ' i - γ' j₀ := by
    intro j₀ hj₀ hδj i hi hiJ
    rw [hγ'eq i (by omega), hγ'eq j₀ (by omega)]
    have := hE.gamma_mono (show j₀ + 1 ≤ i by omega) (by omega)
    linarith
  have ht : ∀ j₀ ≤ F.J, δ ≤ F.γ (j₀ + 1) - F.γ j₀ → 2 * F.β + γ' j₀ + δ ≤ t := by
    intro j₀ hj₀ hδj
    rw [hγ'eq j₀ (by omega)]
    have := hE.gamma_mono (show j₀ + 1 ≤ F.J + 1 by omega) le_rfl
    simp only [t]; linarith
  have hδ0' : δ ≤ F.γ (0 + 1) - F.γ 0 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδj : δ ≤ F.γ (j + 1) - F.γ j := le_trans (min_le_right _ _) (min_le_right _ _)
  have hqeq : ∀ θ'' : Θ, ∀ i ≤ F.J, ∀ ω : Freq d, 1 ≤ ‖ω‖ →
      p θ'' i ω = F.c θ'' i (dir ω) * ‖ω‖ ^ (-(2 * F.β) - γ' i) := by
    intro θ'' i hi ω hω
    rw [(hp θ'' i hi).2 ω hω, hγ'eq i (by omega), hexpo]
  have hq : ∀ θ'' : Θ, ∀ i ≤ F.J, SymbolBounds (p θ'' i) (2 * F.β + γ' i) := by
    intro θ'' i hi
    rw [hγ'eq i (by omega)]; exact (hp θ'' i hi).1
  have hfabs : ∀ ω, |F.f θ ω| ≤ Cf := fun ω => by rw [abs_of_pos (hfpos ω)]; exact hfb ω
  have hfabs' : ∀ ω, |F.f θ' ω| ≤ Cf' := fun ω => by rw [abs_of_pos (hfpos' ω)]; exact hfb' ω
  -- (E2): the expansion of `v_{f_θ}`
  have hS0 : (range (F.J + 1)).filter (0 ≤ ·) = range (F.J + 1) := filter_true_of_mem fun i _ => Nat.zero_le i
  obtain ⟨E₂, hE₂⟩ := locVar_jet_core hχ hχs hβ (Nat.zero_le F.J) hγ'0 hδ.le hδ2
    (hδγ 0 (Nat.zero_le _) hδ0') (ht 0 (Nat.zero_le _) hδ0') (F.c θ) hM (p θ) (hq θ) (hqeq θ)
    (hmeas θ).aestronglyMeasurable hfabs (CR := CR)
    (fun ω hω => by rw [hS0]; exact hR_of θ CR hCR ω hω)
  -- (E1): the expansion of `v_{f_θ'} - v_{f_θ}`
  have hSj : ∀ ω : Freq d, 1 ≤ ‖ω‖ → ∑ i ∈ (range (F.J + 1)).filter (j ≤ ·), (p θ' i ω - p θ i ω) =
      ∑ i ∈ range (F.J + 1), (p θ' i ω - p θ i ω) := by
    intro ω hω
    rw [sum_filter]
    refine sum_congr rfl fun i hi => ?_
    split_ifs with h
    · rfl
    · have hiJ : i ≤ F.J := by simp at hi; omega
      have hdir : ‖dir ω‖ = 1 := norm_dir (norm_pos_iff.1 (by linarith))
      rw [hqeq θ' i hiJ ω hω, hqeq θ i hiJ ω hω, hprev i (by omega) (dir ω) hdir]; ring
  obtain ⟨E₁, hE₁⟩ := locVar_jet_core hχ hχs hβ hj hγ'0 hδ.le hδ2 (hδγ j hj hδj) (ht j hj hδj)
    (fun i y => F.c θ' i y - F.c θ i y) (M := M' + M)
    (fun i hi y hy => (abs_sub _ _).trans (add_le_add (hM' i hi y hy) (hM i hi y hy)))
    (fun i ω => p θ' i ω - p θ i ω) (fun i hi => symbolBounds_sub (hq θ' i hi) (hq θ i hi))
    (fun i hi ω hω => by rw [hqeq θ' i hi ω hω, hqeq θ i hi ω hω]; ring)
    ((hmeas θ').aestronglyMeasurable.sub (hmeas θ).aestronglyMeasurable)
    (fun ω => (abs_sub _ _).trans (add_le_add (hfabs' ω) (hfabs ω))) (CR := CR' + CR)
    (fun ω hω => by
      rw [hSj ω hω, sum_sub_distrib]
      have h1 := hR_of θ' CR' hCR' ω hω
      have h2 := hR_of θ CR hCR ω hω
      calc |F.f θ' ω - F.f θ ω - (∑ i ∈ range (F.J + 1), p θ' i ω - ∑ i ∈ range (F.J + 1), p θ i ω)|
          = |(F.f θ' ω - ∑ i ∈ range (F.J + 1), p θ' i ω) - (F.f θ ω - ∑ i ∈ range (F.J + 1), p θ i ω)| := by
            ring_nf
        _ ≤ _ := (abs_sub _ _).trans (add_le_add h1 h2)
        _ = _ := by ring)
  refine ⟨P, δ, E₁, E₂, 1, hP, hδ, fun k hk => ?_, fun k hk => ?_⟩
  · have := hE₂ k hk
    rw [hγ'eq 0 (Nat.zero_le _), hE.gamma_zero, sub_zero] at this
    exact this
  · have := hE₁ k hk
    rw [hγ'eq j (by omega)] at this
    have hlin : locVar (F.f θ' - F.f θ) (taperWindow χ) k =
        locVar (F.f θ') (taperWindow χ) k - locVar (F.f θ) (taperWindow χ) k := by
      have hA2 : Integrable (fun ω => ‖taperWindow χ (ω - k)‖ ^ 2) := by
        have h := integrable_weight_normSq hAd hAc 0
        simp only [Real.rpow_zero, one_mul] at h
        exact h.comp_sub_right k
      have i1 : Integrable (fun ω => F.f θ' ω * ‖taperWindow χ (ω - k)‖ ^ 2) :=
        hA2.bdd_mul (c := Cf') (hmeas θ').aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hfabs' ω)
      have i2 : Integrable (fun ω => F.f θ ω * ‖taperWindow χ (ω - k)‖ ^ 2) :=
        hA2.bdd_mul (c := Cf) (hmeas θ).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hfabs ω)
      unfold locVar
      rw [← integral_sub i1 i2]
      congr 1; funext ω; simp only [Pi.sub_apply]; ring
    rw [hlin] at this
    exact this

/-! ### Theorem `thm:dichotomy` under the symbol bounds -/

/-- **Theorem `thm:dichotomy` (Jet dichotomy) for the genuine stationary Gaussian field.** Under Assumption
`ass:A`, (B1), measurable even spectral densities, and the symbol bounds of the cut-off jet terms
(`CutoffSymbolBounds`, the input of Lemma `lem:smooth`): for bounded `D`, equal `d`-jets give equivalent restricted
laws, and different `d`-jets give mutually singular restricted laws when `D` has nonempty interior. -/
theorem thm_dichotomy_of_symbols (hA : F.AssumptionA) (hB : F.AssumptionB1)
    (heven : ∀ θ ω, F.f θ (-ω) = F.f θ ω) (hmeas : ∀ θ, Measurable (F.f θ))
    (hint : ∀ θ, Integrable (F.f θ)) (hsym : F.CutoffSymbolBounds)
    (θ θ' : Θ) {D : Set (Freq d)} (hD : IsBounded D) :
    (F.jetMap θ = F.jetMap θ' → LawEquiv (fieldLawOfDensity F.f hint) θ θ' D) ∧
      (F.jetMap θ ≠ F.jetMap θ' → (interior D).Nonempty →
        LawSingular (fieldLawOfDensity F.f hint) θ θ' D) :=
  thm_dichotomy_final hA hB heven hmeas hint
    (locVarExpansions_of_cutoffSymbolBounds hA hB hmeas hsym) θ θ' hD

/-- Theorem `thm:dichotomy` under the symbol bounds, as two equivalences (`D` bounded, nonempty interior). -/
theorem thm_dichotomy_of_symbols_iff (hA : F.AssumptionA) (hB : F.AssumptionB1)
    (heven : ∀ θ ω, F.f θ (-ω) = F.f θ ω) (hmeas : ∀ θ, Measurable (F.f θ))
    (hint : ∀ θ, Integrable (F.f θ)) (hsym : F.CutoffSymbolBounds)
    (θ θ' : Θ) {D : Set (Freq d)} (hD : IsBounded D) (hDi : (interior D).Nonempty) :
    (LawEquiv (fieldLawOfDensity F.f hint) θ θ' D ↔ F.jetMap θ = F.jetMap θ') ∧
      (LawSingular (fieldLawOfDensity F.f hint) θ θ' D ↔ F.jetMap θ ≠ F.jetMap θ') :=
  thm_dichotomy_final_iff hA hB heven hmeas hint
    (locVarExpansions_of_cutoffSymbolBounds hA hB hmeas hsym) θ θ' hD hDi

/-- **Microergodic ⇔ function of the `d`-jet** for the genuine field, under the symbol bounds. -/
theorem isMicroergodic_iff_factorsThrough_jet_of_symbols {α : Type*} (hA : F.AssumptionA)
    (hB : F.AssumptionB1) (heven : ∀ θ ω, F.f θ (-ω) = F.f θ ω) (hmeas : ∀ θ, Measurable (F.f θ))
    (hint : ∀ θ, Integrable (F.f θ)) (hsym : F.CutoffSymbolBounds)
    {D : Set (Freq d)} (hD : IsBounded D) (hDi : (interior D).Nonempty) (g : Θ → α) :
    IsMicroergodic (fieldLawOfDensity F.f hint) D g ↔ Function.FactorsThrough g F.jetMap :=
  isMicroergodic_iff_factorsThrough_jet_final hA hB heven hmeas hint
    (locVarExpansions_of_cutoffSymbolBounds hA hB hmeas hsym) hD hDi g

end Microergodic
