import Mathlib
import GaussianLean.Fourier.Aliasing
import GaussianLean.Tapers.DiscreteTaper

/-!
# Lemma `lem:disctaper` (Discrete taper), both claims, as stated in the paper
(paper: Section `app:grid`, Lemma `lem:disctaper`)

The paper defines, for the grid spacing `h`, the discrete taper transform through the Poisson summation formula
`h^d ∑_{t ∈ hℤ^d} χ(t) e^{-iξ·t} = χ̂_h(ξ) := ∑_{p ∈ ℤ^d} χ̂(ξ + 2πp/h)`; we take the right-hand side as the
definition (`perHat`). The lemma states: for `|ξ|_∞ ≤ π/h` and every `M`, `|χ̂_h(ξ) - χ̂(ξ)| ≤ C_M h^M`; for all
`ξ`, `|χ̂_h(ξ)| ≤ C_M {1 + dist_h(ξ, 0)}^{-M}`, with `dist_h` the distance modulo `(2π/h)ℤ^d` (`distH`).

The constants are uniform in `h ∈ (0, h₀]` for any fixed `h₀` (the paper's grid has `h → 0`; for `M < d` the first
claim fails as `h → ∞`, since then `χ̂_h ~ h^d χ(0)`, so some bound on `h` is implicit in the paper).

Derived from `alias_tail_le`-type summation (`sl_alias_tail`, a version of `alias_tail_le` that uses the global
decay of `χ̂` and so needs no upper bound on `h`), `sep_cube` and the rounding `cellShift` of `Tapers.DiscreteTaper`.
-/

open Real

noncomputable section

namespace GaussianLean

variable {d : ℕ}

/-- The periodization `χ̂_h(ξ) = ∑_p A(ξ + 2πp/h)` (the paper's `χ̂_h` for `A = χ̂`). -/
def perHat (A : Freq d → ℂ) (h : ℝ) (ξ : Freq d) : ℂ := ∑' p : Fin d → ℤ, A (ξ + latticePt d (2 * π / h) p)

/-- The distance `dist_h(ξ, 0)` of `ξ` to the lattice `(2π/h)ℤ^d`. -/
def distH (h : ℝ) (ξ : Freq d) : ℝ := ⨅ p : Fin d → ℤ, ‖ξ + latticePt d (2 * π / h) p‖

lemma distH_le (h : ℝ) (ξ : Freq d) (p : Fin d → ℤ) : distH h ξ ≤ ‖ξ + latticePt d (2 * π / h) p‖ :=
  ciInf_le ⟨0, by rintro _ ⟨q, rfl⟩; exact norm_nonneg _⟩ p

lemma distH_nonneg (h : ℝ) (ξ : Freq d) : 0 ≤ distH h ξ :=
  Real.iInf_nonneg fun _ => norm_nonneg _

/-- `χ̂_h` is `(2π/h)ℤ^d`-periodic. -/
lemma perHat_shift (A : Freq d → ℂ) (h : ℝ) (ξ : Freq d) (q : Fin d → ℤ) :
    perHat A h (ξ + latticePt d (2 * π / h) q) = perHat A h ξ := by
  unfold perHat
  have := (Equiv.addLeft q).tsum_eq (fun p => A (ξ + latticePt d (2 * π / h) p))
  rw [← this]
  congr 1; funext p
  simp only [Equiv.coe_addLeft]
  rw [← latticePt_add, add_assoc]

/-- Alias tail for a globally decaying function: no upper bound on `h` is needed. -/
theorem sl_alias_tail {φ : Freq d → ℂ} {t C κ h : ℝ} (ht : (d : ℝ) < t) (hC : 0 ≤ C)
    (hφ : ∀ ξ, ‖φ ξ‖ ≤ C * (1 + ‖ξ‖) ^ (-t)) (hκ : 0 < κ) (hh : 0 < h)
    (ω : Freq d) (hsep : ∀ p, p ≠ 0 → κ * ‖latticePt d 1 p‖ / h ≤ ‖ω + latticePt d (2 * π / h) p‖) :
    ∃ e : ℂ, ∑' p, φ (ω + latticePt d (2 * π / h) p) = φ ω + e ∧
      ‖e‖ ≤ C * κ ^ (-t) * latticeZeta d t * h ^ t := by
  have ht0 : 0 < t := lt_of_le_of_lt (Nat.cast_nonneg d) ht
  have hS : Summable (fun p : Fin d → ℤ => ‖latticePt d 1 p‖ ^ (-t)) :=
    summable_lattice_rpow_all one_pos (by linarith)
  set K := C * κ ^ (-t) * h ^ t
  have hK : 0 ≤ K := by positivity
  have hpt : ∀ p, ‖if p = 0 then (0 : ℂ) else φ (ω + latticePt d (2 * π / h) p)‖ ≤
      K * ‖latticePt d 1 p‖ ^ (-t) := by
    intro p
    by_cases hp : p = 0
    · simp only [hp, ↓reduceIte, norm_zero]
      exact mul_nonneg hK (rpow_nonneg (norm_nonneg _) _)
    · simp only [hp, ↓reduceIte]
      have hp1 := one_le_norm_latticePt hp
      have hs := hsep p hp
      have hpos : 0 < κ * ‖latticePt d 1 p‖ / h := by positivity
      calc ‖φ (ω + latticePt d (2 * π / h) p)‖
          ≤ C * (1 + ‖ω + latticePt d (2 * π / h) p‖) ^ (-t) := hφ _
        _ ≤ C * (κ * ‖latticePt d 1 p‖ / h) ^ (-t) :=
            mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hpos (by linarith) (by linarith)) hC
        _ = K * ‖latticePt d 1 p‖ ^ (-t) := by
            rw [div_rpow (by positivity) hh.le, mul_rpow hκ.le (norm_nonneg _), rpow_neg hh.le t]
            simp only [K]
            field_simp
  have hsum : Summable (fun p => ‖if p = 0 then (0 : ℂ) else φ (ω + latticePt d (2 * π / h) p)‖) :=
    Summable.of_nonneg_of_le (fun p => norm_nonneg _) hpt (hS.mul_left K)
  refine ⟨_, periodization_split φ h ω hsum, ?_⟩
  calc ‖∑' p, (if p = 0 then (0 : ℂ) else φ (ω + latticePt d (2 * π / h) p))‖
      ≤ ∑' p, ‖if p = 0 then (0 : ℂ) else φ (ω + latticePt d (2 * π / h) p)‖ :=
        norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' p, K * ‖latticePt d 1 p‖ ^ (-t) := hsum.tsum_le_tsum hpt (hS.mul_left K)
    _ = K * latticeZeta d t := by rw [tsum_mul_left]; rfl
    _ = C * κ ^ (-t) * latticeZeta d t * h ^ t := by simp only [K]; ring

/-- **Lemma `lem:disctaper`** for a rapidly decreasing `A` (abstract form). -/
theorem disctaper_of_rapidDecay (hd : 0 < d) {A : Freq d → ℂ} (hA : RapidDecay A) {h₀ : ℝ} (hh₀ : 0 < h₀)
    (M : ℝ) : ∃ C : ℝ, ∀ h : ℝ, 0 < h → h ≤ h₀ →
      (∀ ξ : Freq d, (∀ i, |ξ i| ≤ π / h) → ‖perHat A h ξ - A ξ‖ ≤ C * h ^ M) ∧
      (∀ ξ : Freq d, ‖perHat A h ξ‖ ≤ C * (1 + distH h ξ) ^ (-M)) := by
  set t : ℝ := max M 0 + d + 1
  have ht : (d : ℝ) < t := by simp only [t]; linarith [le_max_right M 0]
  have htM : M ≤ t := by simp only [t]; linarith [le_max_left M 0, (Nat.cast_nonneg d : (0:ℝ) ≤ d)]
  have ht0 : 0 ≤ t := by simp only [t]; positivity
  obtain ⟨CA, hCA0, hCA⟩ := hA.nonneg_const t
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
  set κ := π / √d
  have hκ : 0 < κ := div_pos pi_pos hsd
  have hZ : 0 ≤ latticeZeta d t := tsum_nonneg fun _ => rpow_nonneg (norm_nonneg _) _
  set C1 := CA * κ ^ (-t) * latticeZeta d t
  have hC1 : 0 ≤ C1 := by positivity
  -- first claim with `h^t`
  have first : ∀ h : ℝ, 0 < h → ∀ ξ : Freq d, (∀ i, |ξ i| ≤ π / h) → ‖perHat A h ξ - A ξ‖ ≤ C1 * h ^ t := by
    intro h hh ξ hξ
    obtain ⟨e, he, hel⟩ := sl_alias_tail ht hCA0 hCA hκ hh ξ (fun p hp => sep_cube hh hξ hp)
    unfold perHat; rw [he, add_sub_cancel_left]; exact hel
  set B := h₀ + √d * π
  have hB : 0 < B := by positivity
  set C2 := CA + C1 * B ^ t
  refine ⟨max (C1 * h₀ ^ (t - M)) C2, fun h hh hhh => ⟨fun ξ hξ => ?_, fun ξ => ?_⟩⟩
  · calc ‖perHat A h ξ - A ξ‖ ≤ C1 * h ^ t := first h hh ξ hξ
      _ = C1 * h ^ (t - M) * h ^ M := by
          rw [mul_assoc C1, ← rpow_add hh]; ring_nf
      _ ≤ C1 * h₀ ^ (t - M) * h ^ M := by
          gcongr
      _ ≤ max (C1 * h₀ ^ (t - M)) C2 * h ^ M :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg hh.le _)
  · -- reduce to the period cell
    set q := cellShift h ξ
    set ξ' := ξ + latticePt d (2 * π / h) q
    have hξ' : ∀ i, |ξ' i| ≤ π / h := fun i => by
      have := abs_cell_le hh ξ i
      rw [le_div_iff₀ hh, mul_comm]
      rw [abs_mul, abs_of_pos hh] at this; exact this
    have hper : perHat A h ξ = perHat A h ξ' := (perHat_shift A h ξ q).symm
    have hn : ‖ξ'‖ ≤ √d * (π / h) := norm_le_of_abs_le ξ' (by positivity) hξ'
    have h1 : 1 + ‖ξ'‖ ≤ B / h := by
      rw [le_div_iff₀ hh]
      have : ‖ξ'‖ * h ≤ √d * π := by
        calc ‖ξ'‖ * h ≤ √d * (π / h) * h := by gcongr
          _ = √d * π := by field_simp
      nlinarith
    have hp1 : 0 < 1 + ‖ξ'‖ := by positivity
    have hht : h ^ t ≤ B ^ t * (1 + ‖ξ'‖) ^ (-t) := by
      have : h ≤ B * (1 + ‖ξ'‖)⁻¹ := by
        rw [le_mul_inv_iff₀ hp1]; rw [le_div_iff₀ hh] at h1; linarith
      calc h ^ t ≤ (B * (1 + ‖ξ'‖)⁻¹) ^ t := rpow_le_rpow hh.le this ht0
        _ = B ^ t * (1 + ‖ξ'‖) ^ (-t) := by
            rw [mul_rpow hB.le (by positivity), inv_rpow hp1.le, rpow_neg hp1.le]
    have hdist : (1 + ‖ξ'‖) ^ (-t) ≤ (1 + distH h ξ) ^ (-M) := by
      have hd1 : 1 ≤ 1 + distH h ξ := by linarith [distH_nonneg h ξ]
      calc (1 + ‖ξ'‖) ^ (-t) ≤ (1 + distH h ξ) ^ (-t) :=
            rpow_le_rpow_of_nonpos (by linarith) (by linarith [distH_le h ξ q]) (by linarith)
        _ ≤ (1 + distH h ξ) ^ (-M) := rpow_le_rpow_of_exponent_le hd1 (by linarith)
    calc ‖perHat A h ξ‖ = ‖A ξ' + (perHat A h ξ' - A ξ')‖ := by rw [hper]; ring_nf
      _ ≤ ‖A ξ'‖ + ‖perHat A h ξ' - A ξ'‖ := norm_add_le _ _
      _ ≤ CA * (1 + ‖ξ'‖) ^ (-t) + C1 * h ^ t := add_le_add (hCA ξ') (first h hh ξ' hξ')
      _ ≤ CA * (1 + ‖ξ'‖) ^ (-t) + C1 * (B ^ t * (1 + ‖ξ'‖) ^ (-t)) := by gcongr
      _ = C2 * (1 + ‖ξ'‖) ^ (-t) := by simp only [C2]; ring
      _ ≤ C2 * (1 + distH h ξ) ^ (-M) := by gcongr
      _ ≤ max (C1 * h₀ ^ (t - M)) C2 * (1 + distH h ξ) ^ (-M) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (rpow_nonneg (by linarith [distH_nonneg h ξ]) _)

/-- **Lemma `lem:disctaper` (Discrete taper)**, as in the paper. Let `χ ∈ C_c^∞(ℝ^d)` be real, `χ̂` its transform
(`χ̂(ξ) = ∫ χ(t) e^{-iξ·t} dt`) and `χ̂_h = ∑_p χ̂(· + 2πp/h)`. For every `M` (and every bound `h₀` on the grid
spacing) there is `C_M` such that for all `0 < h ≤ h₀`:
* for `|ξ|_∞ ≤ π/h`, `|χ̂_h(ξ) - χ̂(ξ)| ≤ C_M h^M`;
* for all `ξ`, `|χ̂_h(ξ)| ≤ C_M {1 + dist_h(ξ, 0)}^{-M}`. -/
theorem lem_disctaper_paper (hd : 0 < d) {χ : Freq d → ℝ}
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hs : HasCompactSupport χ) {h₀ : ℝ} (hh₀ : 0 < h₀) (M : ℝ) :
    ∃ C : ℝ, ∀ h : ℝ, 0 < h → h ≤ h₀ →
      (∀ ξ : Freq d, (∀ i, |ξ i| ≤ π / h) →
        ‖perHat (paperFT fun t => (χ t : ℂ)) h ξ - paperFT (fun t => (χ t : ℂ)) ξ‖ ≤ C * h ^ M) ∧
      (∀ ξ : Freq d, ‖perHat (paperFT fun t => (χ t : ℂ)) h ξ‖ ≤ C * (1 + distH h ξ) ^ (-M)) := by
  have hχc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ)) := Complex.ofRealCLM.contDiff.comp hχ
  have hsc : HasCompactSupport (fun t => (χ t : ℂ)) := hs.comp_left Complex.ofReal_zero
  exact disctaper_of_rapidDecay hd (paperFT_rapidDecay hχc hsc) hh₀ M

end GaussianLean
