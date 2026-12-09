import Mathlib
import Microergodic.Grid.LogAliasedProfile
import Microergodic.Grid.JetSmoothing

/-!
# The log-weighted alias identity of Lemma `lem:gridlambda`
(paper: Section `app:gridbeta`, proof of Lemma `lem:gridlambda`: "Write
`-2log(|u+2πp|/h) = -2log|k| - 2log(|u+2πp|/|u|)` … Collecting the `p = 0` and `p ≠ 0` parts of the `j = 0` term …
gives `μ_0{-2log|k| + L_c(u)}`")

The homogeneous main term of the commutator `∂_βb_0 + c b_0` is
`H_c(ω) = 1_{|ω|≥1}{ℓ_0(ω/|ω|) + c - 2log|ω|}e_0(ω/|ω|)|ω|^{-2β}` (`logJet`). Its periodization
`H_{c,h}(ω) = ∑_p H_c(ω + 2πp/h)` **vanishes at `ω = x`** for the constant `c = 2log|x| - L_c(hx)`
(`perSum_logJet_eq_zero`), for `1 ≤ |x| ≤ π/h`: the aliased copies are
`h^{2β}{ℓ_0(y_p) - 2log|u+2πp| + 2log|u| - L_c(u)}e_0(y_p)|u+2πp|^{-2β}`, `u = hx` (the extension of
`perSum_jetCut_eq` to the weight `log|u+2πp|`), they sum to `h^{2β}{Ψ^L_0(u) - L_c(u)Ψ_0(u)}` (`aliasSumL_eq`), and
with the `p = 0` term the total is `|x|^{-2β}{Num(u) - L_c(u)Den(u)} = 0`.
-/

open MeasureTheory Filter Metric Set GaussianLean
open scoped Real Topology

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d : ℕ}

/-- `H_c(ω) = 1_{|ω|≥1}{ℓ(ω/|ω|) + c - 2log|ω|}e(ω/|ω|)|ω|^{-s}`. -/
noncomputable def logJet (e ℓ : Freq d → ℝ) (s c : ℝ) : Freq d → ℝ :=
  {ω : Freq d | 1 ≤ ‖ω‖}.indicator fun ω => (ℓ (‖ω‖⁻¹ • ω) + c - 2 * Real.log ‖ω‖) * jetTerm e s ω

/-- **The log-weighted alias identity**: `∑_p H_c(x + 2πp/h) = 0` for `c = 2log|x| - L_c(hx)`. -/
theorem perSum_logJet_eq_zero {e ℓ : Freq d → ℝ} (he : ContinuousOn e (sphere 0 1))
    (hl : ContinuousOn ℓ (sphere 0 1)) (hpos : ∀ y ∈ sphere (0 : Freq d) 1, 0 < e y) {β h : ℝ}
    (hβ : (d : ℝ) < 2 * β) (hh : 0 < h) (hhπ : h ≤ π) {x : Freq d} (hx1 : 1 ≤ ‖x‖) (hx : ‖x‖ ≤ π / h) :
    perSum (logJet e ℓ (2 * β) (2 * Real.log ‖x‖ - Lc e ℓ β (h • x))) (2 * π / h) x = 0 := by
  classical
  set s := 2 * β with hs
  set u := h • x with hu_def
  set L := Lc e ℓ β u
  set c := 2 * Real.log ‖x‖ - L
  have hx0 : 0 < ‖x‖ := by linarith
  have hnu : ‖u‖ = h * ‖x‖ := by rw [hu_def, norm_smul, Real.norm_of_nonneg hh.le]
  have hu : ‖u‖ ≤ π := by rw [hnu]; rw [le_div_iff₀ hh] at hx; linarith
  have hu0' : 0 < ‖u‖ := by rw [hnu]; positivity
  have hu0 : u ≠ 0 := norm_pos_iff.1 hu0'
  have hle : ContinuousOn (fun y => ℓ y * e y) (sphere (0 : Freq d) 1) := hl.mul he
  set F : {p : Fin d → ℤ // p ≠ 0} → ℝ := fun p => aliasTerm (fun y => ℓ y * e y) s p u -
    2 * aliasLogTerm e s p u + (2 * Real.log ‖u‖ - L) * aliasTerm e s p u
  have s1 := summable_aliasTerm hle hβ hu
  have s2 := summable_aliasLogTerm he hβ hu
  have s3 := summable_aliasTerm he hβ hu
  have hF : HasSum F (aliasSum (fun y => ℓ y * e y) s u - 2 * aliasLog e s u +
      (2 * Real.log ‖u‖ - L) * aliasSum e s u) :=
    ((s1.hasSum.sub (s2.hasSum.mul_left 2)).add (s3.hasSum.mul_left _))
  -- the aliased terms
  have hterm : ∀ p : {p : Fin d → ℤ // p ≠ 0},
      logJet e ℓ s c (x + latticePt d (2 * π / h) p) = h ^ s * F p := by
    intro p
    set w := x + latticePt d (2 * π / h) p
    have hw1 : 1 ≤ ‖w‖ := one_le_norm_add_lattice (c' := 1) (by norm_num) hh (by linarith)
      (by rw [one_mul]; exact hx) p.2
    have hw0 : 0 < ‖w‖ := by linarith
    have e1 : u + latticePt d (2 * π) p = h • w := by
      rw [smul_add, ← latticePt_mul_smul, mul_div_cancel₀ _ hh.ne']
    have hnv : ‖h • w‖ = h * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg hh.le]
    simp only [F, aliasTerm, aliasLogTerm, logJet, jetTerm]
    rw [Set.indicator_of_mem (show w ∈ {ω : Freq d | 1 ≤ ‖ω‖} from hw1), e1, normalize_smul_pos hh, hnv,
      Real.mul_rpow hh.le hw0.le, Real.log_mul hh.ne' hw0.ne', hnu, Real.log_mul hh.ne' hx0.ne']
    have : h ^ s * h ^ (-s) = 1 := by rw [← Real.rpow_add hh]; simp
    simp only [c]
    calc (ℓ (‖w‖⁻¹ • w) + (2 * Real.log ‖x‖ - L) - 2 * Real.log ‖w‖) * (e (‖w‖⁻¹ • w) * ‖w‖ ^ (-s))
        = (h ^ s * h ^ (-s)) * ((ℓ (‖w‖⁻¹ • w) + (2 * Real.log ‖x‖ - L) - 2 * Real.log ‖w‖) *
            (e (‖w‖⁻¹ • w) * ‖w‖ ^ (-s))) := by rw [this, one_mul]
      _ = _ := by ring
  -- assemble the periodization
  have hsub : HasSum (fun p : {p : Fin d → ℤ // p ≠ 0} => logJet e ℓ s c (x + latticePt d (2 * π / h) p))
      (h ^ s * (aliasSum (fun y => ℓ y * e y) s u - 2 * aliasLog e s u +
        (2 * Real.log ‖u‖ - L) * aliasSum e s u)) := by
    rw [show (fun p : {p : Fin d → ℤ // p ≠ 0} => logJet e ℓ s c (x + latticePt d (2 * π / h) p)) =
      fun p => h ^ s * F p from funext hterm]
    exact hF.mul_left _
  have hind := (hasSum_subtype_iff_indicator (f := fun p : Fin d → ℤ => logJet e ℓ s c (x + latticePt d (2 * π / h) p))
    (s := {p : Fin d → ℤ | p ≠ 0})).1 hsub
  have h0 : HasSum (fun p : Fin d → ℤ => if p = 0 then logJet e ℓ s c x else 0) (logJet e ℓ s c x) :=
    hasSum_ite_eq 0 _
  have htot := hind.add h0
  have hfun : (fun p : Fin d → ℤ => ({p : Fin d → ℤ | p ≠ 0} : Set (Fin d → ℤ)).indicator
      (fun p => logJet e ℓ s c (x + latticePt d (2 * π / h) p)) p +
      if p = 0 then logJet e ℓ s c x else 0) =
      fun p => logJet e ℓ s c (x + latticePt d (2 * π / h) p) := by
    funext p
    by_cases hp : p = 0
    · subst hp; simp [latticePt_zero']
    · simp [Set.indicator_of_mem (show p ∈ {p : Fin d → ℤ | p ≠ 0} from hp), hp]
  rw [hfun] at htot
  unfold perSum
  rw [htot.tsum_eq]
  -- the value
  have hx_mem : x ∈ {ω : Freq d | 1 ≤ ‖ω‖} := hx1
  have hLc := aliasSumL_eq he hl hβ hu0 hu
  have hdir : ‖u‖⁻¹ • u = ‖x‖⁻¹ • x := normalize_smul_pos hh x
  have hx2 : ‖x‖⁻¹ • x ∈ sphere (0 : Freq d) 1 := normalize_mem_sphere (norm_pos_iff.1 hx0)
  have hden : 0 < e (‖u‖⁻¹ • u) + ‖u‖ ^ (2 * β) * aliasSum e (2 * β) u := by
    have := aliasSum_nonneg (fun y hy => (hpos y hy).le) (2 * β) hu
    rw [hdir]; have := hpos _ hx2; positivity
  have hLdef : L * (e (‖u‖⁻¹ • u) + ‖u‖ ^ (2 * β) * aliasSum e (2 * β) u) =
      ℓ (‖u‖⁻¹ • u) * e (‖u‖⁻¹ • u) + ‖u‖ ^ (2 * β) * aliasSumL e ℓ β u := by
    simp only [L, Lc]; exact div_mul_cancel₀ _ hden.ne'
  rw [hdir] at hLdef
  have hhs : h ^ s = ‖x‖ ^ (-s) * ‖u‖ ^ s := by
    rw [hnu, Real.mul_rpow hh.le hx0.le, ← mul_assoc, mul_comm (‖x‖ ^ (-s)), mul_assoc,
      ← Real.rpow_add hx0]; simp
  simp only [logJet, Set.indicator_of_mem hx_mem, jetTerm, c]
  rw [hhs, ← hs] at *
  rw [hLc] at hLdef
  linear_combination (-‖x‖ ^ (-s)) * hLdef
end Microergodic
