import Mathlib
import GaussianLean.Fourier.Aliasing

/-!
# Lemma `lem:alias` (Aliased symbols), with the derivative bounds and the two-sided bound
(paper: Section `app:grid`, Lemma `lem:alias`)

The paper: let `|g(ω)| ≤ C(1+|ω|)^{-s}`, `s > d`, and `|∂^a g(ω)| ≤ C|ω|^{-s-|a|}` for `|ω| ≥ 1`, `|a| ≤ 2`.
Then `g_h = ∑_p g(· + 2πp/h)` satisfies, uniformly in `h`, `g_h = g + g̃_h` on `U_h = {|ω| ≤ c'π/h}` with
`|g̃_h| ≤ Ch^s`, `|∂^a g̃_h| ≤ Ch^{s+|a|}` (`|a| ≤ 2`). In particular `|∂^a g_h(ω)| ≤ C|ω|^{-s-|a|}` for
`1 ≤ |ω|`, `ω ∈ U_h`, and if `g ≍ (1+|ω|)^{-s}` then `g_h ≍ (1+|ω|)^{-s}` on `U_h`.

Formalization:
* `aliasTail φ h ω = ∑'_{p ≠ 0} φ(ω + 2πp/h)` is `g̃_h` (for `φ = g`) and, for `φ = Dg, D²g`, the termwise
  derivatives.
* `lem_alias_two_sided`: `g ≍ (1+|ω|)^{-s}` implies `g_h ≍ (1+|ω|)^{-s}` on `U_h` (`h ≤ 1`).
Differences in form: derivatives are Fréchet derivatives `D g, D² g` (given as functions `g1`, `g2` with
`HasFDerivAt`) instead of partials `∂^a`; only the bound on `|ω| ≥ 1` is used for `g` itself. The range of `h` is
`2h ≤ (2-c')π` (any fixed fraction of the paper's `h ≤ (2-c')π` works, with other constants): termwise
differentiation needs an open neighbourhood of `U_h` on which all shifted terms stay in `{|ξ| ≥ 1}`.
-/

open Real Filter Topology Metric

noncomputable section

namespace GaussianLean

variable {d : ℕ}

/-- The alias tail `∑'_{p ≠ 0} φ(ω + 2πp/h)`. -/
def aliasTail {E : Type*} [NormedAddCommGroup E] (φ : Freq d → E) (h : ℝ) (ω : Freq d) : E :=
  ∑' p : Fin d → ℤ, if p = 0 then (0 : E) else φ (ω + latticePt d (2 * π / h) p)

/-- Separation: for `‖y‖ ≤ c₁π/h`, `p ≠ 0`, `h ≤ (2-c₁)π`, the shifted point has norm `≥ (2-c₁)π‖p‖/h ≥ 1`. -/
lemma sl_shift_ge {c₁ h : ℝ} (hc₁ : c₁ < 2) (hh : 0 < h) (hh2 : h ≤ (2 - c₁) * π) {y : Freq d}
    (hy : ‖y‖ ≤ c₁ * π / h) {p : Fin d → ℤ} (hp : p ≠ 0) :
    (2 - c₁) * π * ‖latticePt d 1 p‖ / h ≤ ‖y + latticePt d (2 * π / h) p‖ ∧
      1 ≤ (2 - c₁) * π * ‖latticePt d 1 p‖ / h := by
  refine ⟨sep_ball hh hy hp, ?_⟩
  have hp1 := one_le_norm_latticePt hp
  have hκ : 0 < (2 - c₁) * π := mul_pos (by linarith) pi_pos
  rw [le_div_iff₀ hh, one_mul]
  exact hh2.trans (le_mul_of_one_le_right hκ.le hp1)

/-- `h^t ≤ (c'π)^t |ω|^{-t}` when `|ω| ≤ c'π/h`. -/
lemma sl_h_rpow_le {h c' x t : ℝ} (hh : 0 < h) (hx : 0 < x) (hω : x ≤ c' * π / h) (ht : 0 ≤ t) :
    h ^ t ≤ (c' * π) ^ t * x ^ (-t) := by
  have hcp : 0 < c' * π := by
    have : 0 < c' * π / h := hx.trans_le hω
    exact (div_pos_iff_of_pos_right hh).1 this
  have h1 : h ≤ c' * π / x := by
    rw [le_div_iff₀ hx]; rw [le_div_iff₀ hh] at hω; linarith
  calc h ^ t ≤ (c' * π / x) ^ t := Real.rpow_le_rpow hh.le h1 ht
    _ = (c' * π) ^ t * x ^ (-t) := by
      rw [Real.div_rpow hcp.le hx.le, Real.rpow_neg hx.le, div_eq_mul_inv]

/-- **Lemma `lem:alias`, two-sided bound**: if `c(1+|ω|)^{-s} ≤ g ≤ C(1+|ω|)^{-s}` (`s > d`), then on `U_h`
(`c' < 2`, `0 < h ≤ min 1 ((2-c')π)`), `c(1+|ω|)^{-s} ≤ g_h(ω) ≤ C'(1+|ω|)^{-s}` with `C'` independent of `h`. -/
theorem lem_alias_two_sided {g : Freq d → ℝ} {s c C c' h : ℝ} (hs : (d : ℝ) < s) (hc : 0 < c)
    (hlow : ∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ g ω) (hup : ∀ ω, g ω ≤ C * (1 + ‖ω‖) ^ (-s))
    (hc'0 : 0 ≤ c') (hc' : c' < 2) (hh : 0 < h) (hh1 : h ≤ 1) (hh2 : h ≤ (2 - c') * π)
    {ω : Freq d} (hω : ‖ω‖ ≤ c' * π / h) :
    c * (1 + ‖ω‖) ^ (-s) ≤ ∑' p, g (ω + latticePt d (2 * π / h) p) ∧
      ∑' p, g (ω + latticePt d (2 * π / h) p) ≤
        (C + C * ((2 - c') * π) ^ (-s) * latticeZeta d s * (1 + c' * π) ^ s) * (1 + ‖ω‖) ^ (-s) := by
  have hs0 : 0 ≤ s := (Nat.cast_nonneg d).trans hs.le
  have hg0 : ∀ ω, 0 ≤ g ω := fun ω => le_trans (by positivity) (hlow ω)
  have hC : 0 ≤ C := by
    have := (hg0 0).trans (hup 0)
    exact nonneg_of_mul_nonneg_left this (Real.rpow_pos_of_pos (by positivity) _)
  have hgξ : ∀ ξ : Freq d, 1 ≤ ‖ξ‖ → ‖g ξ‖ ≤ C * ‖ξ‖ ^ (-s) := by
    intro ξ hξ
    rw [Real.norm_of_nonneg (hg0 ξ)]
    refine (hup ξ).trans (mul_le_mul_of_nonneg_left ?_ hC)
    exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
  obtain ⟨gt, hsplit, hgt⟩ := lem_alias hs hC hgξ hc' hh hh2 hω
  have hκ : 0 < (2 - c') * π := mul_pos (by linarith) pi_pos
  obtain ⟨hsum, -⟩ := alias_tail_le hs hC hgξ hκ hh hh2 ω fun p hp => sep_ball hh hω hp
  -- the tail is nonnegative
  have hgt_eq : gt = ∑' p, (if p = 0 then (0 : ℝ) else g (ω + latticePt d (2 * π / h) p)) := by
    have := periodization_split g h ω hsum
    rw [hsplit] at this; linarith
  have hgt0 : 0 ≤ gt := by
    rw [hgt_eq]; exact tsum_nonneg fun p => by by_cases hp : p = 0 <;> simp [hp, hg0]
  have hgtle : gt ≤ C * ((2 - c') * π) ^ (-s) * latticeZeta d s * h ^ s := by
    have := hgt; rwa [Real.norm_of_nonneg hgt0] at this
  refine ⟨by rw [hsplit]; linarith [hlow ω], ?_⟩
  rw [hsplit]
  have hr : 1 + ‖ω‖ ≤ (1 + c' * π) / h := by
    rw [le_div_iff₀ hh]; rw [le_div_iff₀ hh] at hω; nlinarith [norm_nonneg ω]
  have hhs : h ^ s ≤ (1 + c' * π) ^ s * (1 + ‖ω‖) ^ (-s) := by
    have h1 : h ≤ (1 + c' * π) / (1 + ‖ω‖) := by
      rw [le_div_iff₀ (by positivity)]; rw [le_div_iff₀ hh] at hr; linarith
    calc h ^ s ≤ ((1 + c' * π) / (1 + ‖ω‖)) ^ s := Real.rpow_le_rpow hh.le h1 hs0
      _ = _ := by rw [Real.div_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity),
          div_eq_mul_inv]
  have hZ : 0 ≤ C * ((2 - c') * π) ^ (-s) * latticeZeta d s :=
    mul_nonneg (mul_nonneg hC (Real.rpow_nonneg hκ.le _))
      (tsum_nonneg fun p => Real.rpow_nonneg (norm_nonneg _) _)
  have := mul_le_mul_of_nonneg_left hhs hZ
  nlinarith [hup ω]

end GaussianLean
