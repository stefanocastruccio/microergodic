import Mathlib
import Microergodic.Grid.SlowVariation
import Microergodic.Grid.LogAliasIdentity

/-!
# The periodized log-weighted jet term is Lipschitz at scale `|k|`
(paper: Section `app:gridbeta`, proof of Lemma `lem:gridlambda`, step (b))

For `F_c(ω) = 1_{|ω|≥1}{A(ω) + (c - 2log|ω|)E(ω)}` with `A, E` homogeneous of degree `-s` (symbol bounds
`HomogB`), the periodization `F_{c,h} = ∑_p F_c(· + 2πp/h)` satisfies, for `4 ≤ |x| ≤ c₀π/h`, `h` small,
`|F_{c,h}(x+η) - F_{c,h}(x)| ≤ K(1 + |c| + |log h|)(1+|η|)^{s+1}|x|^{-s-1}` (`perSum_logF_lip`): termwise mean value
theorem on the aliased segments (`logF_seg`), and the crude bound `perSum_bound` for `|η| > |x|/2`.
-/

open MeasureTheory Filter Metric Set GaussianLean
open scoped Real Topology

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d : ℕ}

/-- Symbol bounds of a homogeneous term of degree `-s` on `{ω ≠ 0}`. -/
def HomogB (F : Freq d → ℝ) (s C : ℝ) : Prop :=
  ∀ ω : Freq d, ω ≠ 0 → DifferentiableAt ℝ F ω ∧ |F ω| ≤ C * ‖ω‖ ^ (-s) ∧ ‖fderiv ℝ F ω‖ ≤ C * ‖ω‖ ^ (-s - 1)

lemma homogB_of {g : Freq d → ℝ} (hg0 : ∀ t : ℝ, 0 < t → ∀ x : Freq d, g (t • x) = g x)
    (hg : ContDiffOn ℝ 2 g (puncture (Freq d))) (s : ℝ) : ∃ C, 0 ≤ C ∧ HomogB (homogTerm g s) s C := by
  obtain ⟨C, hC, h⟩ := homog_term_bounds (a := s) hg0 hg
  exact ⟨C, hC, fun ω hω => ⟨homog_term_differentiableAt hg hω, (h ω hω).1, (h ω hω).2.1⟩⟩

lemma HomogB.mono {F : Freq d → ℝ} {s C C' : ℝ} (h : HomogB F s C) (hC : C ≤ C') : HomogB F s C' :=
  fun ω hω => ⟨(h ω hω).1, (h ω hω).2.1.trans (by gcongr),
    (h ω hω).2.2.trans (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (norm_nonneg _) _))⟩

/-- The mean value step for a homogeneous term on a segment staying in `{|ω| ≥ ρ}`. -/
lemma HomogB.seg {F : Freq d → ℝ} {s C ρ : ℝ} (h : HomogB F s C) (hs : 0 ≤ s) (hC : 0 ≤ C) (hρ : 0 < ρ)
    {z u : Freq d} (hseg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ρ ≤ ‖z + t • u‖) :
    |F (z + u) - F z| ≤ C * ρ ^ (-(s + 1)) * ‖u‖ :=
  abs_sub_le_of_seg (R := 0) (by linarith) le_rfl
    (fun ω hω => (h ω (norm_pos_iff.1 hω)).1)
    (fun ω hω => by rw [show -(s + 1) = -s - 1 by ring]; exact (h ω (norm_pos_iff.1 hω)).2.2) hC hρ hseg

lemma abs_log_sub_log_le_r {a b ρ r : ℝ} (hρ : 0 < ρ) (ha : ρ ≤ a) (hb : ρ ≤ b) (hab : |a - b| ≤ r) :
    |Real.log a - Real.log b| ≤ r / ρ := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have k1 : Real.log a - Real.log b ≤ (a - b) / b := by
    rw [← Real.log_div ha0.ne' hb0.ne']
    have := Real.log_le_sub_one_of_pos (div_pos ha0 hb0)
    rw [sub_div, div_self hb0.ne'] at *; linarith
  have k2 : Real.log b - Real.log a ≤ (b - a) / a := by
    rw [← Real.log_div hb0.ne' ha0.ne']
    have := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
    rw [sub_div, div_self ha0.ne'] at *; linarith
  have hr : 0 ≤ r := (abs_nonneg _).trans hab
  have q1 : (a - b) / b ≤ r / ρ := by
    rw [div_le_div_iff₀ hb0 hρ]
    have := (le_abs_self (a - b)).trans hab
    nlinarith [abs_nonneg (a - b)]
  have q2 : (b - a) / a ≤ r / ρ := by
    rw [div_le_div_iff₀ ha0 hρ]
    have := (neg_abs_le (a - b)).trans' (le_refl _)
    have : b - a ≤ r := by linarith [neg_le_abs (a - b)]
    nlinarith
  rw [abs_le]; constructor <;> linarith

section LogF

variable {F : ℝ → Freq d → ℝ} {A E : Freq d → ℝ} {s C : ℝ}

/-- **The segment bound** for `F_c = A + (c - 2log|ω|)E` on `{|ω| ≥ 1}`. -/
lemma logF_seg (hF : ∀ c ω, 1 ≤ ‖ω‖ → F c ω = A ω + (c - 2 * Real.log ‖ω‖) * E ω)
    (hA : HomogB A s C) (hE : HomogB E s C) (hs : 0 ≤ s) (hC : 0 ≤ C) (c : ℝ) {ρ Λ : ℝ} (hρ : 1 ≤ ρ)
    {z u : Freq d} (hseg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ρ ≤ ‖z + t • u‖) (hΛ : ‖z + u‖ ≤ Λ) :
    |F c (z + u) - F c z| ≤ C * (3 + |c| + 2 * Real.log Λ) * ρ ^ (-(s + 1)) * ‖u‖ := by
  have hρ0 : 0 < ρ := by linarith
  have hz : ρ ≤ ‖z‖ := by simpa using hseg 0 le_rfl zero_le_one
  have hzu : ρ ≤ ‖z + u‖ := by simpa using hseg 1 zero_le_one le_rfl
  have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
  have dA := hA.seg hs hC hρ0 hseg
  have dE := hE.seg hs hC hρ0 hseg
  have hEz := (hE z hz0).2.1
  have hEz' : |E z| ≤ C * ρ ^ (-s) :=
    hEz.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hρ0 hz (by linarith)) hC)
  have hlog := abs_log_sub_log_le_r hρ0 hzu hz (r := ‖u‖) (by
    have := abs_norm_sub_norm_le (z + u) z; rwa [add_sub_cancel_left] at this)
  have hL0 : 0 ≤ Real.log ‖z + u‖ := Real.log_nonneg (by linarith)
  have hLΛ : Real.log ‖z + u‖ ≤ Real.log Λ := Real.log_le_log (by linarith) hΛ
  rw [hF c _ (by linarith), hF c _ (by linarith)]
  have e : A (z + u) + (c - 2 * Real.log ‖z + u‖) * E (z + u) - (A z + (c - 2 * Real.log ‖z‖) * E z) =
      (A (z + u) - A z) + c * (E (z + u) - E z) - 2 * (Real.log ‖z + u‖ * (E (z + u) - E z)) -
        2 * ((Real.log ‖z + u‖ - Real.log ‖z‖) * E z) := by ring
  rw [e]
  have hρs : ρ ^ (-s) * (‖u‖ / ρ) = ρ ^ (-(s + 1)) * ‖u‖ := by
    rw [show -(s + 1) = -s + -1 by ring, Real.rpow_add hρ0, Real.rpow_neg_one]; ring
  have t3 : |Real.log ‖z + u‖ * (E (z + u) - E z)| ≤ Real.log Λ * (C * ρ ^ (-(s + 1)) * ‖u‖) := by
    rw [abs_mul, abs_of_nonneg hL0]; exact mul_le_mul hLΛ dE (abs_nonneg _) (hL0.trans hLΛ)
  have t4 : |(Real.log ‖z + u‖ - Real.log ‖z‖) * E z| ≤ C * ρ ^ (-(s + 1)) * ‖u‖ := by
    rw [abs_mul, mul_assoc, ← hρs]
    calc |Real.log ‖z + u‖ - Real.log ‖z‖| * |E z| ≤ (‖u‖ / ρ) * (C * ρ ^ (-s)) :=
          mul_le_mul hlog hEz' (abs_nonneg _) (by positivity)
      _ = C * (ρ ^ (-s) * (‖u‖ / ρ)) := by ring
  have t2 : |c * (E (z + u) - E z)| ≤ |c| * (C * ρ ^ (-(s + 1)) * ‖u‖) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left dE (abs_nonneg _)
  have h1 := abs_sub (A (z + u) - A z + c * (E (z + u) - E z) - 2 * (Real.log ‖z + u‖ * (E (z + u) - E z)))
    (2 * ((Real.log ‖z + u‖ - Real.log ‖z‖) * E z))
  have h2 := abs_sub (A (z + u) - A z + c * (E (z + u) - E z)) (2 * (Real.log ‖z + u‖ * (E (z + u) - E z)))
  have h3 := abs_add_le (A (z + u) - A z) (c * (E (z + u) - E z))
  rw [abs_mul, abs_two] at h1 h2
  have hX : 0 ≤ C * ρ ^ (-(s + 1)) * ‖u‖ := by positivity
  nlinarith

/-- `|F_c(ω)| ≤ C(1 + |c| + 2/ε)2^{s-ε}(1+|ω|)^{-(s-ε)}`. -/
lemma abs_logF_le (hF : ∀ c ω, 1 ≤ ‖ω‖ → F c ω = A ω + (c - 2 * Real.log ‖ω‖) * E ω)
    (hF0 : ∀ c ω, ‖ω‖ < 1 → F c ω = 0)
    (hA : HomogB A s C) (hE : HomogB E s C) (hC : 0 ≤ C) {ε : ℝ} (hε : 0 < ε) (hεs : ε ≤ s) (c : ℝ)
    (ω : Freq d) : |F c ω| ≤ C * (1 + |c| + 2 / ε) * 2 ^ (s - ε) * (1 + ‖ω‖) ^ (-(s - ε)) := by
  have hK : 0 ≤ C * (1 + |c| + 2 / ε) * 2 ^ (s - ε) * (1 + ‖ω‖) ^ (-(s - ε)) := by positivity
  rcases lt_or_ge ‖ω‖ 1 with h1 | h1
  · rw [hF0 c ω h1, abs_zero]; exact hK
  have hω0 : 0 < ‖ω‖ := by linarith
  have hω : ω ≠ 0 := norm_pos_iff.1 hω0
  rw [hF c ω h1]
  have hAω := (hA ω hω).2.1
  have hEω := (hE ω hω).2.1
  have hL0 : 0 ≤ Real.log ‖ω‖ := Real.log_nonneg h1
  have hlog : Real.log ‖ω‖ ≤ ‖ω‖ ^ ε / ε := Real.log_le_rpow_div hω0.le hε
  have p1 : ‖ω‖ ^ (-s) ≤ ‖ω‖ ^ (-(s - ε)) := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  have p2 : ‖ω‖ ^ ε * ‖ω‖ ^ (-s) = ‖ω‖ ^ (-(s - ε)) := by rw [← Real.rpow_add hω0]; ring_nf
  have p3 : ‖ω‖ ^ (-(s - ε)) ≤ 2 ^ (s - ε) * (1 + ‖ω‖) ^ (-(s - ε)) := by
    have : (1 + ‖ω‖) / 2 ≤ ‖ω‖ := by linarith
    calc ‖ω‖ ^ (-(s - ε)) ≤ ((1 + ‖ω‖) / 2) ^ (-(s - ε)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) this (by linarith)
      _ = _ := by
          rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
            div_eq_mul_inv, inv_inv, mul_comm]
  have hP : 0 ≤ ‖ω‖ ^ (-s) := Real.rpow_nonneg hω0.le _
  have hP' : 0 ≤ ‖ω‖ ^ (-(s - ε)) := Real.rpow_nonneg hω0.le _
  have hlogP : Real.log ‖ω‖ * ‖ω‖ ^ (-s) ≤ ‖ω‖ ^ (-(s - ε)) / ε := by
    rw [← p2]; have := mul_le_mul_of_nonneg_right hlog hP; rw [div_mul_eq_mul_div] at this; exact this
  have key : |A ω + (c - 2 * Real.log ‖ω‖) * E ω| ≤ C * (1 + |c| + 2 / ε) * ‖ω‖ ^ (-(s - ε)) := by
    have e1 : |(c - 2 * Real.log ‖ω‖) * E ω| ≤ (|c| + 2 * Real.log ‖ω‖) * (C * ‖ω‖ ^ (-s)) := by
      rw [abs_mul]
      refine mul_le_mul ((abs_sub _ _).trans (by rw [abs_mul, abs_two, abs_of_nonneg hL0])) hEω
        (abs_nonneg _) (by positivity)
    have := abs_add_le (A ω) ((c - 2 * Real.log ‖ω‖) * E ω)
    have hlogP' := mul_le_mul_of_nonneg_left hlogP hC
    have e2 : 2 / ε * ‖ω‖ ^ (-(s - ε)) = 2 * (‖ω‖ ^ (-(s - ε)) / ε) := by ring
    have hc1 := mul_le_mul_of_nonneg_left p1 (mul_nonneg hC (abs_nonneg c))
    have hc0 := mul_le_mul_of_nonneg_left p1 hC
    nlinarith
  refine key.trans ?_
  have : 0 ≤ C * (1 + |c| + 2 / ε) := by positivity
  calc C * (1 + |c| + 2 / ε) * ‖ω‖ ^ (-(s - ε)) ≤ C * (1 + |c| + 2 / ε) * (2 ^ (s - ε) * (1 + ‖ω‖) ^ (-(s - ε))) :=
        mul_le_mul_of_nonneg_left p3 this
    _ = _ := by ring

/-- `log x ≤ 2√x`, in the form `log x ≤ 2 x^{1/2}`. -/
lemma log_le_two_rpow_half {x : ℝ} (hx : 0 ≤ x) : Real.log x ≤ 2 * x ^ (1 / 2 : ℝ) := by
  have := Real.log_le_rpow_div hx (by norm_num : (0 : ℝ) < 1 / 2)
  rw [div_eq_mul_inv, show ((1 : ℝ) / 2)⁻¹ = 2 by norm_num] at this; linarith

set_option maxHeartbeats 1000000 in
/-- **The periodized `F_c` is Lipschitz at scale `|x|`**, uniformly in `c` and small `h`. -/
theorem perSum_logF_lip (hd : 0 < d) (hF : ∀ c ω, 1 ≤ ‖ω‖ → F c ω = A ω + (c - 2 * Real.log ‖ω‖) * E ω)
    (hF0 : ∀ c ω, ‖ω‖ < 1 → F c ω = 0) (hA : HomogB A s C) (hE : HomogB E s C) (hC : 0 ≤ C)
    (hs : (d : ℝ) < s) {c₀ : ℝ} (hc0 : 0 < c₀) (hc1 : c₀ < 1) :
    ∃ K h₀, 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ → ∀ (c : ℝ) (x η : Freq d), 4 ≤ ‖x‖ → ‖x‖ ≤ c₀ * π / h →
      |perSum (F c) (2 * π / h) (x + η) - perSum (F c) (2 * π / h) x| ≤
        K * (1 + |c| + |Real.log h|) * (1 + ‖η‖) ^ (s + 1) * ‖x‖ ^ (-(s + 1)) := by
  have hs0 : 0 ≤ s := (Nat.cast_nonneg d).trans hs.le
  set ε := (s - d) / 2 with hε_def
  have hε : 0 < ε := by simp only [ε]; linarith
  have hεs : ε ≤ s := by simp only [ε]; linarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)]
  set s' := s - ε
  have hs' : (d : ℝ) < s' := by simp only [s', ε]; linarith
  set c' := 3 / 2 * c₀ with hc'
  have hc'2 : c' < 2 := by simp only [c']; linarith
  have hκ' : 0 < (2 - c') * π := mul_pos (by linarith) Real.pi_pos
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
  set h₀ := min 1 (min (π / √d) ((2 - c') * π / 2))
  have hh₀ : 0 < h₀ := lt_min one_pos (lt_min (by positivity) (by positivity))
  set S := ∑' p : Fin d → ℤ, ‖latticePt d 1 p‖ ^ (-(s + 1 / 2))
  have hSs : Summable fun p : Fin d → ℤ => ‖latticePt d 1 p‖ ^ (-(s + 1 / 2)) :=
    summable_lattice_rpow_all one_pos (by linarith)
  have hS : 0 ≤ S := tsum_nonneg fun p => Real.rpow_nonneg (norm_nonneg _) _
  set Z := (π / √d) ^ (-s') * latticeZeta d s'
  have hZ : 0 ≤ Z := mul_nonneg (Real.rpow_nonneg (by positivity) _)
    (tsum_nonneg fun p => Real.rpow_nonneg (norm_nonneg _) _)
  set G := 11 + 2 * Real.log (7 * π / 2)
  have hlog7 : 0 ≤ Real.log (7 * π / 2) := Real.log_nonneg (by nlinarith [Real.pi_gt_three])
  have hlog3 : Real.log (3 * π / 2) ≤ Real.log (7 * π / 2) :=
    Real.log_le_log (by positivity) (by nlinarith [Real.pi_pos])
  have hG : 0 ≤ G := by positivity
  set W := C * G * (2 ^ (s + 1) + ((2 - c') * π) ^ (-(s + 1)) * S * (c₀ * π) ^ (s + 1))
  have hW : 0 ≤ W := by positivity
  set KB := 2 * (C * (1 + 2 / ε) * 2 ^ s' * (1 + Z)) * 2 ^ (s + 1)
  have hKB : 0 ≤ KB := by positivity
  refine ⟨W + KB, h₀, hh₀, fun h hh hhh c x η hx4 hx1 => ?_⟩
  have hh1 : h ≤ 1 := hhh.trans (min_le_left _ _)
  have hhd : h ≤ π / √d := hhh.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hh2 : h ≤ (2 - c') * π / 2 := hhh.trans ((min_le_right _ _).trans (min_le_right _ _))
  set κ := 2 * π / h
  set X := ‖x‖
  have hX : 0 < X := by linarith
  set Lh := 1 + |c| + |Real.log h|
  have hLh : 1 ≤ Lh := by simp only [Lh]; linarith [abs_nonneg c, abs_nonneg (Real.log h)]
  have hu1 : ‖η‖ ≤ (1 + ‖η‖) ^ (s + 1) := by
    calc ‖η‖ ≤ 1 + ‖η‖ := by linarith
      _ = (1 + ‖η‖) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg η]) (by linarith)
  have hXp : 0 ≤ X ^ (-(s + 1)) := Real.rpow_nonneg hX.le _
  -- the uniform bound
  set Ac := C * (1 + |c| + 2 / ε) * 2 ^ s'
  have hFb : ∀ ω, |F c ω| ≤ Ac * (1 + ‖ω‖) ^ (-s') := abs_logF_le hF hF0 hA hE hC hε hεs c
  have hbd : ∀ ω, Summable (fun p => F c (ω + latticePt d κ p)) ∧ |perSum (F c) κ ω| ≤ Ac * (1 + Z) := by
    intro ω
    obtain ⟨h1, h2⟩ := perSum_bound hd hs' hFb hh hhd ω
    refine ⟨h1, h2.trans ?_⟩
    have : h ^ s' ≤ 1 := Real.rpow_le_one hh.le hh1 (by linarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)])
    have hA0 : 0 ≤ Ac := by positivity
    exact mul_le_mul_of_nonneg_left (by simp only [Z]; nlinarith) hA0
  by_cases hcase : ‖η‖ ≤ X / 2
  · -- the termwise mean value theorem
    have hs1 := (hbd (x + η)).1
    have hs2 := (hbd x).1
    have hdiff : perSum (F c) κ (x + η) - perSum (F c) κ x =
        ∑' p, (F c (x + latticePt d κ p + η) - F c (x + latticePt d κ p)) := by
      simp only [perSum]
      rw [← hs1.tsum_sub hs2]
      refine tsum_congr fun p => ?_
      rw [show x + η + latticePt d κ p = x + latticePt d κ p + η by abel]
    set A0 := C * G * Lh * 2 ^ (s + 1) * X ^ (-(s + 1)) * ‖η‖
    set A1 := C * G * Lh * ((2 - c') * π / h) ^ (-(s + 1)) * ‖η‖
    set b : (Fin d → ℤ) → ℝ := fun p => (if p = 0 then A0 else 0) + A1 * ‖latticePt d 1 p‖ ^ (-(s + 1 / 2))
    have hbs : Summable b := (summable_of_ne_finset_zero (s := {0}) (fun p hp => by
      simp only [Finset.mem_singleton] at hp; simp [hp])).add (hSs.mul_left A1)
    have hA1 : 0 ≤ A1 := by simp only [A1]; positivity
    have hlogh : Real.log (1 / h) ≤ |Real.log h| := by
      rw [one_div, Real.log_inv]; exact neg_le_abs _
    have hterm : ∀ p, |F c (x + latticePt d κ p + η) - F c (x + latticePt d κ p)| ≤ b p := by
      intro p
      by_cases hp : p = 0
      · subst hp
        simp only [latticePt_zero', add_zero, b, ↓reduceIte]
        have hΛ : ‖x + η‖ ≤ 3 * π / 2 * (1 / h) := by
          have := norm_add_le x η
          have e : 3 * π / 2 * (1 / h) = 3 / 2 * (π / h) := by ring
          have : X ≤ π / h := hx1.trans (div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hh.le)
          rw [e]; linarith
        have key := logF_seg hF hA hE hs0 hC c (ρ := X / 2) (by linarith) (z := x) (u := η)
          (fun t ht0 ht1 => by
            have h1 : ‖t • η‖ ≤ X / 2 := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
              nlinarith [norm_nonneg η]
            have := norm_sub_norm_le x (-(t • η))
            rw [sub_neg_eq_add, norm_neg] at this
            linarith) hΛ
        have e : (X / 2) ^ (-(s + 1)) = 2 ^ (s + 1) * X ^ (-(s + 1)) := by
          rw [Real.div_rpow hX.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), div_eq_mul_inv,
            inv_inv, mul_comm]
        have hL : 3 + |c| + 2 * Real.log (3 * π / 2 * (1 / h)) ≤ G * Lh := by
          rw [Real.log_mul (by positivity) (by positivity)]
          simp only [G, Lh]; nlinarith [abs_nonneg c, abs_nonneg (Real.log h)]
        have h0 : (0 : ℝ) ≤ A1 * ‖(0 : Freq d)‖ ^ (-(s + 1 / 2)) := by positivity
        rw [e] at key
        refine (key.trans ?_).trans (le_add_of_nonneg_right h0)
        simp only [A0]
        have : 0 ≤ 2 ^ (s + 1) * X ^ (-(s + 1)) * ‖η‖ := by positivity
        calc C * (3 + |c| + 2 * Real.log (3 * π / 2 * (1 / h))) * (2 ^ (s + 1) * X ^ (-(s + 1))) * ‖η‖
            = C * (3 + |c| + 2 * Real.log (3 * π / 2 * (1 / h))) * (2 ^ (s + 1) * X ^ (-(s + 1)) * ‖η‖) := by
              ring
          _ ≤ C * (G * Lh) * (2 ^ (s + 1) * X ^ (-(s + 1)) * ‖η‖) := by gcongr
          _ = _ := by ring
      · simp only [hp, ↓reduceIte, zero_add, b]
        have hp1 := one_le_norm_latticePt hp
        set P := ‖latticePt d 1 p‖
        have hP0 : 0 < P := by linarith
        set ρ := (2 - c') * π * P / h
        have hρ1 : (2 - c') * π / h ≤ ρ := by
          simp only [ρ]
          rw [div_le_div_iff_of_pos_right hh]
          exact le_mul_of_one_le_right hκ'.le hp1
        have hρ2 : 2 ≤ (2 - c') * π / h := by rw [le_div_iff₀ hh]; linarith
        have hXc : X ≤ c' * π / h * (2 / 3) := by
          have : c' * π / h * (2 / 3) = c₀ * π / h := by simp only [c']; ring
          linarith
        have hnorm : ‖latticePt d κ p‖ = 2 * π / h * P := by
          rw [show κ = 2 * π / h * 1 by ring, latticePt_mul_smul, norm_smul,
            Real.norm_of_nonneg (by positivity)]
        have hΛ : ‖x + latticePt d κ p + η‖ ≤ 7 * π / 2 * P * (1 / h) := by
          have h1 := norm_add_le (x + latticePt d κ p) η
          have h2 := norm_add_le x (latticePt d κ p)
          have h3 : X ≤ π / h * P := by
            have : X ≤ π / h := hx1.trans (div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hh.le)
            exact this.trans (le_mul_of_one_le_right (by positivity) hp1)
          have e : 7 * π / 2 * P * (1 / h) = 3 / 2 * (π / h * P) + 2 * π / h * P := by ring
          rw [e]; rw [hnorm] at h2; linarith
        have key := logF_seg hF hA hE hs0 hC c (ρ := ρ) (by linarith) (z := x + latticePt d κ p) (u := η)
          (fun t ht0 ht1 => by
            have h1 : ‖x + t • η‖ ≤ c' * π / h := by
              have : ‖t • η‖ ≤ X / 2 := by
                rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
                nlinarith [norm_nonneg η]
              have h2 := norm_add_le x (t • η)
              linarith
            have := sep_ball hh h1 hp
            rw [show x + latticePt d κ p + t • η = x + t • η + latticePt d (2 * π / h) p by abel]
            exact this) hΛ
        refine key.trans ?_
        have hL : 3 + |c| + 2 * Real.log (7 * π / 2 * P * (1 / h)) ≤ G * Lh * P ^ (1 / 2 : ℝ) := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hP0.ne']
          have hlP := log_le_two_rpow_half hP0.le
          have hP1 : 1 ≤ P ^ (1 / 2 : ℝ) := Real.one_le_rpow hp1 (by norm_num)
          have : 3 + |c| + 2 * (Real.log (7 * π / 2) + Real.log P + Real.log (1 / h)) ≤
              (G * Lh) * P ^ (1 / 2 : ℝ) := by
            have q1 : 3 + |c| + 2 * Real.log (7 * π / 2) + 2 * |Real.log h| ≤
                (7 + 2 * Real.log (7 * π / 2)) * Lh := by
              simp only [Lh]; nlinarith [abs_nonneg c, abs_nonneg (Real.log h)]
            have r1 : (7 + 2 * Real.log (7 * π / 2)) * Lh ≤ (7 + 2 * Real.log (7 * π / 2)) * Lh * P ^ (1 / 2 : ℝ) :=
              le_mul_of_one_le_right (by positivity) hP1
            have r2 : 4 * P ^ (1 / 2 : ℝ) ≤ 4 * Lh * P ^ (1 / 2 : ℝ) := by
              have := mul_le_mul_of_nonneg_right hLh (by positivity : (0:ℝ) ≤ 4 * P ^ (1 / 2 : ℝ)); linarith
            have eG : G * Lh * P ^ (1 / 2 : ℝ) = (7 + 2 * Real.log (7 * π / 2)) * Lh * P ^ (1 / 2 : ℝ) +
                4 * Lh * P ^ (1 / 2 : ℝ) := by simp only [G]; ring
            linarith
          linarith
        have eρ : ρ ^ (-(s + 1)) = ((2 - c') * π / h) ^ (-(s + 1)) * P ^ (-(s + 1)) := by
          simp only [ρ]
          rw [show (2 - c') * π * P / h = (2 - c') * π / h * P by ring, Real.mul_rpow (by positivity) hP0.le]
        have eP : P ^ (1 / 2 : ℝ) * P ^ (-(s + 1)) = P ^ (-(s + 1 / 2)) := by
          rw [← Real.rpow_add hP0]; ring_nf
        rw [eρ]
        simp only [A1]
        have hpos : 0 ≤ ((2 - c') * π / h) ^ (-(s + 1)) * P ^ (-(s + 1)) * ‖η‖ := by positivity
        calc C * (3 + |c| + 2 * Real.log (7 * π / 2 * P * (1 / h))) *
              (((2 - c') * π / h) ^ (-(s + 1)) * P ^ (-(s + 1))) * ‖η‖
            = C * (3 + |c| + 2 * Real.log (7 * π / 2 * P * (1 / h))) *
              (((2 - c') * π / h) ^ (-(s + 1)) * P ^ (-(s + 1)) * ‖η‖) := by ring
          _ ≤ C * (G * Lh * P ^ (1 / 2 : ℝ)) * (((2 - c') * π / h) ^ (-(s + 1)) * P ^ (-(s + 1)) * ‖η‖) := by
              gcongr
          _ = C * G * Lh * ((2 - c') * π / h) ^ (-(s + 1)) * ‖η‖ * (P ^ (1 / 2 : ℝ) * P ^ (-(s + 1))) := by
              ring
          _ = _ := by rw [eP]
    have hsumb : ∑' p, b p = A0 + A1 * S := by
      simp only [b]
      rw [(summable_of_ne_finset_zero (s := {0}) (fun p hp => by
        simp only [Finset.mem_singleton] at hp; simp [hp])).tsum_add (hSs.mul_left A1), tsum_ite_eq, tsum_mul_left]
    have hsd' : Summable fun p => F c (x + latticePt d κ p + η) - F c (x + latticePt d κ p) := by
      refine (hs1.sub hs2).congr fun p => ?_
      rw [show x + η + latticePt d κ p = x + latticePt d κ p + η by abel]
    have hmain : |perSum (F c) κ (x + η) - perSum (F c) κ x| ≤ A0 + A1 * S := by
      rw [hdiff, ← hsumb]
      refine (norm_tsum_le_tsum_norm (f := fun p => F c (x + latticePt d κ p + η) - F c (x + latticePt d κ p))
        (hsd'.abs.congr fun p => by simp [Real.norm_eq_abs])).trans ?_ |>.trans' (le_of_eq (by rw [Real.norm_eq_abs]))
      exact (hsd'.abs.congr fun p => by simp [Real.norm_eq_abs]).tsum_le_tsum
        (fun p => by rw [Real.norm_eq_abs]; exact hterm p) hbs
    have hhX : h ≤ c₀ * π / X := by rw [le_div_iff₀ hX]; rw [le_div_iff₀ hh] at hx1; linarith
    have hA1' : A1 ≤ C * G * Lh * ((2 - c') * π) ^ (-(s + 1)) * (c₀ * π) ^ (s + 1) * X ^ (-(s + 1)) * ‖η‖ := by
      simp only [A1]
      rw [Real.div_rpow hκ'.le hh.le, Real.rpow_neg hh.le, div_eq_mul_inv, inv_inv]
      have : h ^ (s + 1) ≤ (c₀ * π) ^ (s + 1) * X ^ (-(s + 1)) := by
        calc h ^ (s + 1) ≤ (c₀ * π / X) ^ (s + 1) := Real.rpow_le_rpow hh.le hhX (by linarith)
          _ = _ := by rw [Real.div_rpow (by positivity) hX.le, Real.rpow_neg hX.le, div_eq_mul_inv]
      have h0 : 0 ≤ C * G * Lh * ((2 - c') * π) ^ (-(s + 1)) * ‖η‖ := by positivity
      nlinarith [mul_le_mul_of_nonneg_left this h0]
    refine hmain.trans ?_
    have h1 : A0 + A1 * S ≤ W * Lh * X ^ (-(s + 1)) * ‖η‖ := by
      have := mul_le_mul_of_nonneg_right hA1' hS
      simp only [A0, W] at this ⊢
      nlinarith [this]
    refine h1.trans ?_
    have : W * Lh * X ^ (-(s + 1)) * ‖η‖ ≤ (W + KB) * Lh * X ^ (-(s + 1)) * (1 + ‖η‖) ^ (s + 1) := by
      have : 0 ≤ Lh * X ^ (-(s + 1)) := by positivity
      have := mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hKB : W ≤ W + KB) this) hu1
        (norm_nonneg _) (by positivity)
      linarith
    refine this.trans (le_of_eq ?_); ring
  · -- the crude bound
    push Not at hcase
    have hU := (hbd (x + η)).2
    have hU' := (hbd x).2
    have hcr : |perSum (F c) κ (x + η) - perSum (F c) κ x| ≤ 2 * (Ac * (1 + Z)) := by
      calc _ ≤ |perSum (F c) κ (x + η)| + |perSum (F c) κ x| := abs_sub _ _
        _ ≤ _ := by linarith
    have hAc : Ac * (1 + Z) ≤ C * (1 + 2 / ε) * 2 ^ s' * (1 + Z) * Lh := by
      simp only [Ac]
      have : 1 + |c| + 2 / ε ≤ (1 + 2 / ε) * Lh := by
        simp only [Lh]; nlinarith [abs_nonneg c, abs_nonneg (Real.log h), show 0 ≤ 2 / ε by positivity]
      have h0 : 0 ≤ C * 2 ^ s' * (1 + Z) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left this h0]
    have hpow : 1 ≤ 2 ^ (s + 1) * ((1 + ‖η‖) ^ (s + 1) * X ^ (-(s + 1))) := by
      have h1 : X / 2 ≤ 1 + ‖η‖ := by linarith
      have h2 : (X / 2) ^ (s + 1) ≤ (1 + ‖η‖) ^ (s + 1) := Real.rpow_le_rpow (by positivity) h1 (by linarith)
      have e : 2 ^ (s + 1) * ((X / 2) ^ (s + 1) * X ^ (-(s + 1))) = 1 := by
        rw [Real.div_rpow hX.le (by norm_num), Real.rpow_neg hX.le]
        have : (0:ℝ) < 2 ^ (s + 1) := by positivity
        have : (0:ℝ) < X ^ (s + 1) := by positivity
        field_simp
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hXp) (by positivity : (0:ℝ) ≤ 2 ^ (s + 1))
      linarith
    refine hcr.trans ?_
    have hK : 2 * (Ac * (1 + Z)) ≤ KB * Lh * ((1 + ‖η‖) ^ (s + 1) * X ^ (-(s + 1))) := by
      have h0 : 0 ≤ 2 * (C * (1 + 2 / ε) * 2 ^ s' * (1 + Z) * Lh) := by positivity
      calc 2 * (Ac * (1 + Z)) ≤ 2 * (C * (1 + 2 / ε) * 2 ^ s' * (1 + Z) * Lh) := by linarith
        _ ≤ 2 * (C * (1 + 2 / ε) * 2 ^ s' * (1 + Z) * Lh) *
            (2 ^ (s + 1) * ((1 + ‖η‖) ^ (s + 1) * X ^ (-(s + 1)))) := le_mul_of_one_le_right h0 hpow
        _ = _ := by simp only [KB]; ring
    refine hK.trans ?_
    have : KB * Lh * ((1 + ‖η‖) ^ (s + 1) * X ^ (-(s + 1))) ≤
        (W + KB) * Lh * ((1 + ‖η‖) ^ (s + 1) * X ^ (-(s + 1))) := by
      have : 0 ≤ Lh * ((1 + ‖η‖) ^ (s + 1) * X ^ (-(s + 1))) := by positivity
      nlinarith
    refine this.trans (le_of_eq ?_); ring

end LogF

end Microergodic
