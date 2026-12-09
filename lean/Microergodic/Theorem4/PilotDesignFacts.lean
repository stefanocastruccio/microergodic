import Mathlib
import Microergodic.Theorem4.Pilots
import Microergodic.Theorem3.GramLimit
import GaussianLean.Lattice.Counting

/-!
# The pilots: the design facts of Lemmas `lem:pilot` and `lem:ratiopilot`
(paper: proof of Lemma `lem:pilot`: "`∑_k w_k = 0`, `∑_k w_k log|k| = 1`, and `∑_k |w_k| = O(1)`
because the centered regressor is of order `1` on `𝓡_N`", "`∑_k w_k² ≍ N^{-d}`"; proof of Lemma `lem:ratiopilot`:
"variance `O(#𝓡'_N)` for the sum, hence `O(N^{-d})` for the average")

* `olsW_design_abstract`: if `x` takes values in `(lo, hi]` on `𝓡`, and two subsets `A, B ⊆ 𝓡` of size `≥ c'` are
  separated by a gap (`x < u` on `A`, `x > v` on `B`, `u < v`), then `∑(x - x̄)² ≥ c'(v-u)²/4`,
  `∑|w_k| ≤ #𝓡 (hi - lo)/∑(x - x̄)²` and `∑ w_k² = 1/∑(x - x̄)²`.
* `pilot_design`: the field `design` of `PilotFacts` (with `A`, `B` the annuli `(R/2, 3R/5)`, `(9R/10, R)` of
  `card_annulus_lower`, the gap `log(3/2)`, and `#𝓡_N ≤ CR_N^d` from `card_ball_le`).
* `ratio_card`: the field `card` of `RatioPilotFacts`.
* `PilotCore`, `RatioPilotCore`: the remaining (probabilistic and analytic) facts, `memLp`, `arcones`, `mean`;
  `PilotCore.toFacts`, `RatioPilotCore.toFacts`.
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean Finset
open scoped Real Topology

namespace Microergodic

set_option linter.unusedSectionVars false

section Abstract

variable {ι : Type*}

lemma sum_sq_sub_ge (P A B : Finset ι) (x : ι → ℝ) (m : ℝ) {u v : ℝ} (huv : u < v) (hA : A ⊆ P) (hB : B ⊆ P)
    (hxA : ∀ k ∈ A, x k < u) (hxB : ∀ k ∈ B, v < x k) :
    (min A.card B.card : ℝ) * ((v - u) / 2) ^ 2 ≤ ∑ k ∈ P, (x k - m) ^ 2 := by
  have hg : 0 ≤ (v - u) / 2 := by linarith
  by_cases hm : m ≤ (u + v) / 2
  · calc (min A.card B.card : ℝ) * ((v - u) / 2) ^ 2 ≤ (B.card : ℝ) * ((v - u) / 2) ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
      _ = ∑ k ∈ B, ((v - u) / 2) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ B, (x k - m) ^ 2 := Finset.sum_le_sum fun k hk =>
          pow_le_pow_left₀ hg (by linarith [hxB k hk]) 2
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hB fun _ _ _ => sq_nonneg _
  · calc (min A.card B.card : ℝ) * ((v - u) / 2) ^ 2 ≤ (A.card : ℝ) * ((v - u) / 2) ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
      _ = ∑ k ∈ A, ((v - u) / 2) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ A, (x k - m) ^ 2 := Finset.sum_le_sum fun k hk => by
          calc ((v - u) / 2) ^ 2 ≤ (m - x k) ^ 2 := pow_le_pow_left₀ hg (by linarith [hxA k hk]) 2
            _ = (x k - m) ^ 2 := by ring
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hA fun _ _ _ => sq_nonneg _

lemma abs_sub_mean_le (P : Finset ι) (x : ι → ℝ) {lo hi : ℝ} (hP : P.Nonempty)
    (hx : ∀ k ∈ P, lo ≤ x k ∧ x k ≤ hi) {k : ι} (hk : k ∈ P) :
    |x k - (∑ l ∈ P, x l) / P.card| ≤ hi - lo := by
  have hc : (0 : ℝ) < P.card := by exact_mod_cast hP.card_pos
  have h1 : (P.card : ℝ) * lo ≤ ∑ l ∈ P, x l := by
    have := Finset.card_nsmul_le_sum P x lo fun l hl => (hx l hl).1
    rwa [nsmul_eq_mul] at this
  have h2 : ∑ l ∈ P, x l ≤ (P.card : ℝ) * hi := by
    have := Finset.sum_le_card_nsmul P x hi fun l hl => (hx l hl).2
    rwa [nsmul_eq_mul] at this
  have m1 : lo ≤ (∑ l ∈ P, x l) / P.card := by rw [le_div_iff₀ hc]; linarith
  have m2 : (∑ l ∈ P, x l) / P.card ≤ hi := by rw [div_le_iff₀ hc]; linarith
  rw [abs_le]; constructor <;> linarith [(hx k hk).1, (hx k hk).2]

lemma sum_olsW_sq (P : Finset ι) (x : ι → ℝ) :
    ∑ k ∈ P, olsW P x k ^ 2 = (∑ l ∈ P, (x l - (∑ i ∈ P, x i) / P.card) ^ 2)⁻¹ := by
  have key : ∀ (y : ι → ℝ) (T : ℝ), T = ∑ k ∈ P, y k ^ 2 → ∑ k ∈ P, (y k / T) ^ 2 = T⁻¹ := by
    intro y T hT
    simp_rw [div_pow]
    rw [← Finset.sum_div, ← hT]
    rcases eq_or_ne T 0 with h | h
    · simp [h]
    · field_simp
  simp only [olsW]
  exact key (fun k => x k - (∑ i ∈ P, x i) / P.card) _ rfl

lemma sum_abs_olsW_le (P : Finset ι) (x : ι → ℝ) {lo hi : ℝ} (hP : P.Nonempty)
    (hx : ∀ k ∈ P, lo ≤ x k ∧ x k ≤ hi) :
    ∑ k ∈ P, |olsW P x k| ≤ P.card * (hi - lo) / ∑ l ∈ P, (x l - (∑ i ∈ P, x i) / P.card) ^ 2 := by
  have hS : 0 ≤ ∑ l ∈ P, (x l - (∑ i ∈ P, x i) / P.card) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp only [olsW, abs_div]
  rw [abs_of_nonneg hS, ← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ hS
  calc ∑ k ∈ P, |x k - (∑ i ∈ P, x i) / P.card| ≤ ∑ k ∈ P, (hi - lo) :=
        Finset.sum_le_sum fun k hk => abs_sub_mean_le P x hP hx hk
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

end Abstract

variable {d J : ℕ}

namespace ContModelPaper

variable {D : ContDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : ContModelPaper D f μ e β γ γR)
include M

/-- `#𝒦_N ≤ C R_N^d`. -/
lemma card_K_le : ∃ C, 0 ≤ C ∧ ∀ N, ((D.K N).card : ℝ) ≤ C * D.R N ^ d := by
  obtain ⟨C, hC0, hC⟩ := card_ball_le M.d_pos (a := 2 * π / D.L) (by have := M.L_pos; positivity)
  refine ⟨C, hC0, fun N => hC _ (M.R_pos N).le _ fun m hm => ?_⟩
  obtain ⟨-, h1, h2⟩ := (mem_freqSet M.L_pos).1 hm
  exact ⟨ne_zero_of_norm_ge M.K0_pos h1, h2⟩
/-- The annulus of `𝒦_N` between `aR_N` and `bR_N`. -/
lemma annulus_lower {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ c > 0, ∀ᶠ N in atTop, c * D.R N ^ d ≤
      (((D.K N).filter fun k => a * D.R N < ‖freqPt D.L k‖ ∧ ‖freqPt D.L k‖ < b * D.R N).card : ℝ) :=
  card_annulus_lower M.d_pos M.L_pos M.K0_pos M.R_pos M.R_tendsto ha hab hb
/-- **`design` of `PilotFacts`**: `∑_{𝓡_N}(log|k| - mean)² ≠ 0`, `∑|w_k| = O(1)`, `∑w_k² = O(R_N^{-d})`. -/
theorem pilot_design : ∃ C, ∀ᶠ N in atTop, (∑ l ∈ D.pilotSet N, (D.logK l - (∑ i ∈ D.pilotSet N, D.logK i) /
      (D.pilotSet N).card) ^ 2 ≠ 0) ∧
    ∑ k ∈ D.pilotSet N, |olsW (D.pilotSet N) D.logK k| ≤ C ∧
    ∑ k ∈ D.pilotSet N, olsW (D.pilotSet N) D.logK k ^ 2 ≤ C * D.R N ^ (-(d : ℝ)) := by
  classical
  obtain ⟨cA, hcA, hA⟩ := M.annulus_lower (a := 1 / 2) (b := 3 / 5) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨cB, hcB, hB⟩ := M.annulus_lower (a := 9 / 10) (b := 1) (by norm_num) (by norm_num) le_rfl
  obtain ⟨C0, hC00, hC0⟩ := M.card_K_le
  set δ : ℝ := Real.log (3 / 2)
  have hδ : 0 < δ := Real.log_pos (by norm_num)
  set c' : ℝ := min cA cB
  have hc' : 0 < c' := lt_min hcA hcB
  set κ : ℝ := c' * (δ / 2) ^ 2
  have hκ : 0 < κ := by positivity
  refine ⟨max (C0 * Real.log 2 / κ) κ⁻¹, ?_⟩
  filter_upwards [hA, hB] with N hAN hBN
  have hR := M.R_pos N
  have hRd : 0 < D.R N ^ d := by positivity
  set P := D.pilotSet N
  set x := D.logK
  set A := (D.K N).filter fun k => 1 / 2 * D.R N < ‖freqPt D.L k‖ ∧ ‖freqPt D.L k‖ < 3 / 5 * D.R N
  set B := (D.K N).filter fun k => 9 / 10 * D.R N < ‖freqPt D.L k‖ ∧ ‖freqPt D.L k‖ < 1 * D.R N
  have hPmem : ∀ k, k ∈ P ↔ k ∈ D.K N ∧ D.R N / 2 < ‖freqPt D.L k‖ := by
    intro k; simp only [P, ContDesign.pilotSet, Finset.mem_filter]
  have hAP : A ⊆ P := fun k hk => by
    obtain ⟨h1, h2, -⟩ := Finset.mem_filter.1 hk
    exact (hPmem k).2 ⟨h1, by linarith⟩
  have hBP : B ⊆ P := fun k hk => by
    obtain ⟨h1, h2, -⟩ := Finset.mem_filter.1 hk
    exact (hPmem k).2 ⟨h1, by linarith⟩
  have hxP : ∀ k ∈ P, Real.log (D.R N / 2) ≤ x k ∧ x k ≤ Real.log (D.R N) := by
    intro k hk
    obtain ⟨hkK, hk2⟩ := (hPmem k).1 hk
    obtain ⟨-, -, hk3⟩ := (mem_freqSet M.L_pos).1 hkK
    exact ⟨Real.log_le_log (by positivity) hk2.le, Real.log_le_log (by linarith [hR]) hk3⟩
  have hxA : ∀ k ∈ A, x k < Real.log (3 / 5 * D.R N) := by
    intro k hk
    obtain ⟨-, h2, h3⟩ := Finset.mem_filter.1 hk
    exact Real.log_lt_log (by linarith [hR]) h3
  have hxB : ∀ k ∈ B, Real.log (9 / 10 * D.R N) < x k := by
    intro k hk
    obtain ⟨-, h2, -⟩ := Finset.mem_filter.1 hk
    exact Real.log_lt_log (by positivity) h2
  have hgap : Real.log (9 / 10 * D.R N) - Real.log (3 / 5 * D.R N) = δ := by
    rw [← Real.log_div (by positivity) (by positivity)]
    simp only [δ]
    congr 1
    field_simp
    norm_num
  have hlt : Real.log (3 / 5 * D.R N) < Real.log (9 / 10 * D.R N) := by linarith
  set S := ∑ l ∈ P, (x l - (∑ i ∈ P, x i) / P.card) ^ 2
  have hS := sum_sq_sub_ge P A B x ((∑ i ∈ P, x i) / P.card) hlt hAP hBP hxA hxB
  rw [hgap] at hS
  have hmin : c' * D.R N ^ d ≤ (min A.card B.card : ℝ) := by
    exact le_min ((mul_le_mul_of_nonneg_right (min_le_left _ _) hRd.le).trans hAN)
      ((mul_le_mul_of_nonneg_right (min_le_right _ _) hRd.le).trans hBN)
  have hSlow : κ * D.R N ^ d ≤ S := by
    calc κ * D.R N ^ d = (c' * D.R N ^ d) * (δ / 2) ^ 2 := by ring
      _ ≤ (min A.card B.card : ℝ) * (δ / 2) ^ 2 := mul_le_mul_of_nonneg_right hmin (sq_nonneg _)
      _ ≤ S := hS
  have hSpos : 0 < S := lt_of_lt_of_le (by positivity) hSlow
  have hPne : P.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [S, h] at hSpos
  refine ⟨hSpos.ne', ?_, ?_⟩
  · have h1 := sum_abs_olsW_le P x hPne hxP
    have hdiff : Real.log (D.R N) - Real.log (D.R N / 2) = Real.log 2 := by
      rw [Real.log_div hR.ne' (by norm_num)]; ring
    rw [hdiff] at h1
    refine h1.trans ((div_le_div_of_nonneg_left (by positivity) (by positivity) hSlow).trans ?_)
    refine le_trans ?_ (le_max_left _ _)
    have hcard : (P.card : ℝ) ≤ C0 * D.R N ^ d :=
      (Nat.cast_le.2 (Finset.card_le_card (ContModelPaper.pilotSet_subset M N))).trans (hC0 N)
    rw [div_le_div_iff₀ (by positivity) hκ]
    have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    calc (P.card : ℝ) * Real.log 2 * κ ≤ C0 * D.R N ^ d * Real.log 2 * κ := by gcongr
      _ = C0 * Real.log 2 * (κ * D.R N ^ d) := by ring
  · rw [sum_olsW_sq]
    have e : D.R N ^ (-(d : ℝ)) = (D.R N ^ d)⁻¹ := by rw [Real.rpow_neg hR.le, Real.rpow_natCast]
    rw [e]
    calc S⁻¹ ≤ (κ * D.R N ^ d)⁻¹ := inv_anti₀ (by positivity) hSlow
      _ = κ⁻¹ * (D.R N ^ d)⁻¹ := mul_inv _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
/-- **`card` of `RatioPilotFacts`**: `#𝓡'_N ≥ cR_N^d`. -/
theorem ratio_card : ∃ c > 0, ∀ᶠ N in atTop, c * D.R N ^ d ≤ (D.ratioSet N).card := by
  classical
  obtain ⟨c, hc, h⟩ := M.annulus_lower (a := 3 / 10) (b := 9 / 20) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨c, hc, h.mono fun N hN => hN.trans (Nat.cast_le.2 (Finset.card_le_card fun k hk => ?_))⟩
  obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hk
  have hR := M.R_pos N
  unfold ContDesign.ratioSet
  exact Finset.mem_filter.2 ⟨h1, by linarith, by linarith⟩
end ContModelPaper

/-- **The remaining facts of Lemma `lem:pilot`** (see `PilotFacts`; `design` is `pilot_design`). -/
structure PilotCore (D : ContDesign d J) (f : Freq d → ℝ) (β m : ℝ)
    [IsFiniteMeasure (spectralMeasure volume f)] : Prop where
  /-- `log|X_k|² ∈ L²` -/
  memLp : ∀ k, MemLp (D.logX (spectralMeasure volume f) k) 2 (gaussianField (spectralMeasure volume f))
  /-- Arcones' inequality: `|Cov(log E_k, log E_ℓ)| ≤ C(|r_{kℓ}| + |p_{kℓ}|)²` -/
  arcones : ∃ C, ∀ N, ∀ k ∈ D.K N, ∀ l ∈ D.K N,
    |cov[D.logX (spectralMeasure volume f) k, D.logX (spectralMeasure volume f) l;
      gaussianField (spectralMeasure volume f)]| ≤
      C * (Real.sqrt (rSq (D.S (spectralMeasure volume f) N) (D.w N) k l) +
        Real.sqrt (pSq (D.S (spectralMeasure volume f) N) (D.w N) k l)) ^ 2
  /-- "Mean" and "Deterministic part": `E log|X_k|² = c - 2β log|k| + O(|k|^{-m})` -/
  mean : ∃ c C, ∀ k, D.K₀ ≤ ‖freqPt D.L k‖ →
    |∫ ω, D.logX (spectralMeasure volume f) k ω ∂(gaussianField (spectralMeasure volume f)) -
      (c - 2 * β * D.logK k)| ≤ C * ‖freqPt D.L k‖ ^ (-m)

/-- **The remaining facts of Lemma `lem:ratiopilot`** (see `RatioPilotFacts`; `card` is `ratio_card`). -/
structure RatioPilotCore (D : ContDesign d J) (f : Freq d → ℝ) (β m : ℝ)
    [IsFiniteMeasure (spectralMeasure volume f)] : Prop where
  memLp : ∀ k, MemLp (D.logX (spectralMeasure volume f) k) 2 (gaussianField (spectralMeasure volume f))
  arcones : ∃ C, ∀ N, ∀ k ∈ D.K N, ∀ l ∈ D.K N,
    |cov[D.logX (spectralMeasure volume f) k, D.logX (spectralMeasure volume f) l;
      gaussianField (spectralMeasure volume f)]| ≤
      C * (Real.sqrt (rSq (D.S (spectralMeasure volume f) N) (D.w N) k l) +
        Real.sqrt (pSq (D.S (spectralMeasure volume f) N) (D.w N) k l)) ^ 2
  mean : ∃ C, ∀ k, D.K₀ ≤ ‖freqPt D.L k‖ →
    |∫ ω, D.logX (spectralMeasure volume f) (k + k) ω ∂(gaussianField (spectralMeasure volume f)) -
      ∫ ω, D.logX (spectralMeasure volume f) k ω ∂(gaussianField (spectralMeasure volume f)) +
        2 * β * Real.log 2| ≤ C * ‖freqPt D.L k‖ ^ (-m)

theorem PilotCore.toFacts {D : ContDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ}
    {e : Fin (J + 1) → Freq d → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : ContModelPaper D f μ e β γ γR)
    [IsFiniteMeasure (spectralMeasure volume f)] {m : ℝ} (Fp : PilotCore D f β m) : PilotFacts D f β m where
  memLp := Fp.memLp
  arcones := Fp.arcones
  mean := Fp.mean
  design := M.pilot_design
theorem RatioPilotCore.toFacts {D : ContDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ}
    {e : Fin (J + 1) → Freq d → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : ContModelPaper D f μ e β γ γR)
    [IsFiniteMeasure (spectralMeasure volume f)] {m : ℝ} (Fp : RatioPilotCore D f β m) :
    RatioPilotFacts D f β m where
  memLp := Fp.memLp
  arcones := Fp.arcones
  mean := Fp.mean
  card := M.ratio_card
end Microergodic
