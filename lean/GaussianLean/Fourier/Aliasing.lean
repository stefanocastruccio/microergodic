import Mathlib
import GaussianLean.Lattice.PSeries
import GaussianLean.Fourier.FourierDecay

/-!
# Localized Fourier analysis X: Lemma `lem:alias` (Aliased symbols) and Lemma `lem:disctaper` (Discrete taper)
(paper: Section `app:grid`, Lemmas `lem:disctaper` and `lem:alias` and their proofs)

Both lemmas bound the *alias tail* `∑_{p ≠ 0} φ(ω + 2πp/h)` of a periodization by a lattice sum. We prove one
abstract estimate (`alias_tail_le`) and two separation lemmas:
* `sep_ball` (for `lem:alias`): if `|ω| ≤ c'π/h`, then `|ω + 2πp/h| ≥ (2-c')π|p|/h` for `p ≠ 0`;
* `sep_cube` (for `lem:disctaper`): if `|ξ|_∞ ≤ π/h`, then `|ξ + 2πp/h| ≥ π|p|/(√d h)` for `p ≠ 0`.

## Main results
* `alias_tail_le`: if `|φ(ξ)| ≤ C|ξ|^{-t}` for `|ξ| ≥ 1`, `t > d`, and `|ω + 2πp/h| ≥ κ|p|/h` with `h ≤ κ`, then the
  alias tail converges absolutely and is at most `C κ^{-t} S_t h^t`, `S_t = ∑_{p ∈ ℤ^d} |p|^{-t}`.
* `lem_alias`: Lemma `lem:alias` (value part): on `U_h = {|ω| ≤ c'π/h}` and for `h ≤ (2-c')π`,
  `g_h = g + gt_h` with `|gt_h(ω)| ≤ C h^s`. The derivative bounds `|∂^a gt_h| ≤ C h^{s+|a|}` are the same estimate
  applied to `φ = ∂^a g` (with `t = s + |a|`), once the series is differentiated termwise (not formalized).
* `lem_disctaper`: Lemma `lem:disctaper`, first claim: for `|ξ|_∞ ≤ π/h`, `h ≤ π/√d` (an artifact of using the
  decay bound only on `|ξ| ≥ 1`) and every `t > d`,
  `|χ̂_h(ξ) - χ̂(ξ)| ≤ C_t h^t`, where `χ̂_h = ∑_p χ̂(· + 2πp/h)` (the right-hand side of the Poisson summation
  formula, which is how `χ̂_h` is used in the paper; Poisson summation itself is not formalized here).
-/

open Real Finset

noncomputable section

namespace GaussianLean

variable {d : ℕ}

lemma latticePt_smul (a : ℝ) (p : Fin d → ℤ) : latticePt d a p = a • latticePt d 1 p := by
  ext i; simp [latticePt]

lemma one_le_norm_latticePt {p : Fin d → ℤ} (hp : p ≠ 0) : 1 ≤ ‖latticePt d 1 p‖ := by
  obtain ⟨i, hi⟩ : ∃ i, p i ≠ 0 := by
    by_contra h; push Not at h; exact hp (funext h)
  have h1 : (1 : ℝ) ≤ |(p i : ℝ)| := by
    have : (1 : ℤ) ≤ |p i| := Int.one_le_abs hi
    exact_mod_cast this
  calc (1 : ℝ) ≤ |(p i : ℝ)| := h1
    _ = |latticePt d 1 p i| := by simp [latticePt]
    _ ≤ ‖latticePt d 1 p‖ := abs_apply_le_norm _ i

/-- The lattice constant `S_t = ∑_{p ∈ ℤ^d} |p|^{-t}` (the term `p = 0` is `0^{-t} = 0`). -/
def latticeZeta (d : ℕ) (t : ℝ) : ℝ := ∑' p : Fin d → ℤ, ‖latticePt d 1 p‖ ^ (-t)

/-- **Alias tail estimate.** -/
theorem alias_tail_le {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {φ : Freq d → E} {t C κ h : ℝ} (ht : (d : ℝ) < t) (hC : 0 ≤ C)
    (hφ : ∀ ξ, 1 ≤ ‖ξ‖ → ‖φ ξ‖ ≤ C * ‖ξ‖ ^ (-t)) (hκ : 0 < κ) (hh : 0 < h) (hhκ : h ≤ κ)
    (ω : Freq d) (hsep : ∀ p, p ≠ 0 → κ * ‖latticePt d 1 p‖ / h ≤ ‖ω + latticePt d (2 * π / h) p‖) :
    Summable (fun p => ‖if p = 0 then (0 : E) else φ (ω + latticePt d (2 * π / h) p)‖) ∧
    ‖∑' p, (if p = 0 then (0 : E) else φ (ω + latticePt d (2 * π / h) p))‖ ≤
      C * κ ^ (-t) * latticeZeta d t * h ^ t := by
  have ht0 : 0 < t := lt_of_le_of_lt (Nat.cast_nonneg d) ht
  have hS : Summable (fun p : Fin d → ℤ => ‖latticePt d 1 p‖ ^ (-t)) :=
    summable_lattice_rpow_all one_pos (by linarith)
  set K := C * κ ^ (-t) * h ^ t
  have hK : 0 ≤ K := by positivity
  have hpt : ∀ p, ‖if p = 0 then (0 : E) else φ (ω + latticePt d (2 * π / h) p)‖ ≤
      K * ‖latticePt d 1 p‖ ^ (-t) := by
    intro p
    by_cases hp : p = 0
    · simp only [hp, ↓reduceIte, norm_zero]
      exact mul_nonneg hK (rpow_nonneg (norm_nonneg _) _)
    · simp only [hp, ↓reduceIte]
      have hp1 := one_le_norm_latticePt hp
      have hs := hsep p hp
      have hlow : 1 ≤ κ * ‖latticePt d 1 p‖ / h := by
        rw [le_div_iff₀ hh]; nlinarith
      have hpos : 0 < κ * ‖latticePt d 1 p‖ / h := by linarith
      calc ‖φ (ω + latticePt d (2 * π / h) p)‖
          ≤ C * ‖ω + latticePt d (2 * π / h) p‖ ^ (-t) := hφ _ (hlow.trans hs)
        _ ≤ C * (κ * ‖latticePt d 1 p‖ / h) ^ (-t) :=
            mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hpos hs (by linarith)) hC
        _ = K * ‖latticePt d 1 p‖ ^ (-t) := by
            rw [div_rpow (by positivity) hh.le, mul_rpow hκ.le (norm_nonneg _), rpow_neg hh.le t]
            simp only [K]
            field_simp
  have hsum : Summable (fun p => ‖if p = 0 then (0 : E) else φ (ω + latticePt d (2 * π / h) p)‖) :=
    Summable.of_nonneg_of_le (fun p => norm_nonneg _) hpt (hS.mul_left K)
  refine ⟨hsum, ?_⟩
  calc ‖∑' p, (if p = 0 then (0 : E) else φ (ω + latticePt d (2 * π / h) p))‖
      ≤ ∑' p, ‖if p = 0 then (0 : E) else φ (ω + latticePt d (2 * π / h) p)‖ :=
        norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' p, K * ‖latticePt d 1 p‖ ^ (-t) := hsum.tsum_le_tsum hpt (hS.mul_left K)
    _ = K * latticeZeta d t := by rw [tsum_mul_left]; rfl
    _ = C * κ ^ (-t) * latticeZeta d t * h ^ t := by simp only [K]; ring

/-- **Separation on the ball `U_h`** (proof of Lemma `lem:alias`). -/
theorem sep_ball {c' h : ℝ} (hh : 0 < h) {ω : Freq d} (hω : ‖ω‖ ≤ c' * π / h)
    {p : Fin d → ℤ} (hp : p ≠ 0) :
    (2 - c') * π * ‖latticePt d 1 p‖ / h ≤ ‖ω + latticePt d (2 * π / h) p‖ := by
  have hp1 := one_le_norm_latticePt hp
  have hnorm : ‖latticePt d (2 * π / h) p‖ = 2 * π / h * ‖latticePt d 1 p‖ := by
    rw [latticePt_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have h1 : ‖latticePt d (2 * π / h) p‖ - ‖ω‖ ≤ ‖ω + latticePt d (2 * π / h) p‖ := by
    have := norm_sub_norm_le (latticePt d (2 * π / h) p) (-ω)
    rw [norm_neg, sub_neg_eq_add, add_comm] at this
    linarith
  have hc0 : c' * π / h ≤ c' * π * ‖latticePt d 1 p‖ / h ∨ c' < 0 := by
    rcases le_or_gt 0 c' with hc | hc
    · left
      rw [div_le_div_iff_of_pos_right hh]
      exact le_mul_of_one_le_right (by positivity) hp1
    · right; exact hc
  rcases hc0 with hc0 | hc0
  · calc (2 - c') * π * ‖latticePt d 1 p‖ / h
        = 2 * π / h * ‖latticePt d 1 p‖ - c' * π * ‖latticePt d 1 p‖ / h := by ring
      _ ≤ 2 * π / h * ‖latticePt d 1 p‖ - ‖ω‖ := by linarith
      _ ≤ _ := by rw [← hnorm]; exact h1
  · -- `c' < 0`: then `‖ω‖ ≤ c'π/h < 0` is impossible
    exfalso
    have : c' * π / h < 0 := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hc0 pi_pos) hh
    linarith [norm_nonneg ω]

/-- **Separation on the fundamental cube** (proof of Lemma `lem:disctaper`). -/
theorem sep_cube {h : ℝ} (hh : 0 < h) {ξ : Freq d} (hξ : ∀ i, |ξ i| ≤ π / h)
    {p : Fin d → ℤ} (hp : p ≠ 0) :
    π / √d * ‖latticePt d 1 p‖ / h ≤ ‖ξ + latticePt d (2 * π / h) p‖ := by
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · subst h0; exact absurd (funext fun i => i.elim0) hp
    · exact h0
  -- a coordinate of maximal modulus
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => |(p j : ℝ)|)
    ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have hpi : 1 ≤ |(p i : ℝ)| := by
    have := one_le_norm_latticePt hp
    by_contra hlt; push Not at hlt
    have hall : ∀ j, |latticePt d 1 p j| ≤ |(p i : ℝ)| := fun j => by
      simpa [latticePt] using hi j (Finset.mem_univ _)
    have := norm_le_of_abs_le (latticePt d 1 p) (abs_nonneg _) hall
    have hpi0 : (p i : ℝ) = 0 := by
      have : |(p i : ℝ)| < 1 := hlt
      have hint : |p i| < 1 := by exact_mod_cast this
      have := abs_lt.1 hint
      have : p i = 0 := by omega
      exact_mod_cast this
    have : ‖latticePt d 1 p‖ ≤ 0 := by simpa [hpi0] using this
    linarith
  have hnorm2 : ‖latticePt d 1 p‖ ≤ √d * |(p i : ℝ)| :=
    norm_le_of_abs_le _ (abs_nonneg _) fun j => by simpa [latticePt] using hi j (Finset.mem_univ _)
  -- the `i`-th coordinate
  have hcoord : π / h * |(p i : ℝ)| ≤ |(ξ + latticePt d (2 * π / h) p) i| := by
    have e : (ξ + latticePt d (2 * π / h) p) i = ξ i + 2 * π / h * (p i : ℝ) := by
      simp [latticePt]
    rw [e]
    have h1 := abs_sub_abs_le_abs_sub (2 * π / h * (p i : ℝ)) (-ξ i)
    rw [abs_neg, sub_neg_eq_add, add_comm, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π / h)] at h1
    have h2 := hξ i
    have h3 : π / h ≤ π / h * |(p i : ℝ)| := le_mul_of_one_le_right (by positivity) hpi
    have h4 : 2 * π / h * |(p i : ℝ)| = 2 * (π / h * |(p i : ℝ)|) := by ring
    linarith
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
  calc π / √d * ‖latticePt d 1 p‖ / h ≤ π / √d * (√d * |(p i : ℝ)|) / h := by
        gcongr
    _ = π / h * |(p i : ℝ)| := by field_simp
    _ ≤ |(ξ + latticePt d (2 * π / h) p) i| := hcoord
    _ ≤ ‖ξ + latticePt d (2 * π / h) p‖ := abs_apply_le_norm _ i

/-- The periodization `φ_h(ω) = ∑_p φ(ω + 2πp/h)` splits as `φ(ω) + (alias tail)` when the tail converges
absolutely. -/
lemma periodization_split {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (φ : Freq d → E) (h : ℝ) (ω : Freq d)
    (hsum : Summable (fun p => ‖if p = 0 then (0 : E) else φ (ω + latticePt d (2 * π / h) p)‖)) :
    ∑' p, φ (ω + latticePt d (2 * π / h) p) =
      φ ω + ∑' p, (if p = 0 then (0 : E) else φ (ω + latticePt d (2 * π / h) p)) := by
  have hs : Summable (fun p => if p = 0 then (0 : E) else φ (ω + latticePt d (2 * π / h) p)) :=
    hsum.of_norm
  have h0 : latticePt d (2 * π / h) 0 = 0 := by ext i; simp [latticePt]
  have e : (fun p => φ (ω + latticePt d (2 * π / h) p)) =
      fun p => (if p = 0 then φ ω else 0) + (if p = 0 then (0 : E) else φ (ω + latticePt d (2 * π / h) p)) := by
    funext p
    by_cases hp : p = 0
    · subst hp; simp [h0]
    · simp [hp]
  rw [e, (hasSum_ite_eq (0 : Fin d → ℤ) (φ ω)).summable.tsum_add hs, tsum_ite_eq]

/-- **Lemma `lem:alias` (value part).** Let `|g(ω)| ≤ C|ω|^{-s}` for `|ω| ≥ 1` with `s > d`, `c' < 2`,
`0 < h ≤ (2-c')π`. Then for `|ω| ≤ c'π/h`, the periodization `g_h(ω) = ∑_p g(ω + 2πp/h)` satisfies
`g_h(ω) = g(ω) + gt_h(ω)` with `|gt_h(ω)| ≤ C' h^s`, `C' = C ((2-c')π)^{-s} S_s`. -/
theorem lem_alias {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {g : Freq d → E}
    {s C c' h : ℝ} (hs : (d : ℝ) < s) (hC : 0 ≤ C) (hg : ∀ ξ, 1 ≤ ‖ξ‖ → ‖g ξ‖ ≤ C * ‖ξ‖ ^ (-s))
    (hc' : c' < 2) (hh : 0 < h) (hh2 : h ≤ (2 - c') * π) {ω : Freq d} (hω : ‖ω‖ ≤ c' * π / h) :
    ∃ gt : E, ∑' p, g (ω + latticePt d (2 * π / h) p) = g ω + gt ∧
      ‖gt‖ ≤ C * ((2 - c') * π) ^ (-s) * latticeZeta d s * h ^ s := by
  have hκ : 0 < (2 - c') * π := mul_pos (by linarith) pi_pos
  obtain ⟨hsum, hbound⟩ := alias_tail_le hs hC hg hκ hh hh2 ω
    (fun p hp => sep_ball hh hω hp)
  exact ⟨_, periodization_split g h ω hsum, hbound⟩

/-- **Lemma `lem:disctaper` (first claim).** Let `A` (`= χ̂`) be rapidly decreasing, `0 < h ≤ π/√d`, and
`|ξ|_∞ ≤ π/h`. Then for every `t > d` there is `C_t` (independent of `h` and `ξ`) with
`χ̂_h(ξ) = χ̂(ξ) + e`, `|e| ≤ C_t h^t`, where `χ̂_h(ξ) = ∑_p χ̂(ξ + 2πp/h)`. -/
theorem lem_disctaper (hd : 0 < d) {A : Freq d → ℂ} (hA : RapidDecay A) {t : ℝ} (ht : (d : ℝ) < t) :
    ∃ Ct : ℝ, ∀ h : ℝ, 0 < h → h ≤ π / √d → ∀ ξ : Freq d, (∀ i, |ξ i| ≤ π / h) →
      ∃ e : ℂ, ∑' p, A (ξ + latticePt d (2 * π / h) p) = A ξ + e ∧ ‖e‖ ≤ Ct * h ^ t := by
  have ht0 : 0 < t := lt_of_le_of_lt (Nat.cast_nonneg d) ht
  obtain ⟨C, hC0, hC⟩ := hA.nonneg_const t
  have hφ : ∀ ξ : Freq d, 1 ≤ ‖ξ‖ → ‖A ξ‖ ≤ C * ‖ξ‖ ^ (-t) := by
    intro ξ hξ
    refine (hC ξ).trans (mul_le_mul_of_nonneg_left ?_ hC0)
    exact rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
  refine ⟨C * (π / √d) ^ (-t) * latticeZeta d t, fun h hh hhd ξ hξ => ?_⟩
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
  have hκ : 0 < π / √d := div_pos pi_pos hsd
  obtain ⟨hsum, hbound⟩ := alias_tail_le ht hC0 hφ hκ hh hhd ξ (fun p hp => sep_cube hh hξ hp)
  exact ⟨_, periodization_split A h ξ hsum, hbound⟩

end GaussianLean
