import Mathlib
import Microergodic.Families.MaternAB

/-!
# Non-vacuity, part 3: the Matérn basis family satisfies Assumption `ass:D`
(paper: Assumption `ass:D`, "In the isotropic case one can take `ℓ_j = 0`"; Corollary `cor:materbeta`)

The family `b_j(ω; β') = (α_b² + |ω|²)^{-β'-j}` on `𝓑 = (0, ∞)`, `e_i(·; β') = 1`, `ℓ_j = 0`. Here
`∂^r_β b_j = (-log(α_b² + |ω|²))^r b_j` and `e_{j,1} = ∂_β b_j + 2log|ω| b_j = -log(1 + α_b²|ω|^{-2}) b_j`.
Main result: `mFamily_assD`.
-/

open MeasureTheory GaussianLean Metric Finset Real
open scoped Topology

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d : ℕ}

/-- The Matérn basis family `b_j(·; β')`. -/
noncomputable def mFam (A : ℝ) (J : ℕ) : ℝ → Fin (J + 1) → Freq d → ℝ := fun b => mBasis A J b

/-- The direction family `e_i(·; β') = 1`. -/
def mDirF (J : ℕ) : ℝ → Fin (J + 1) → Freq d → ℝ := fun _ => mDir J

/-- `ℓ_j = 0`. -/
def mEll (J : ℕ) : ℝ → Fin (J + 1) → Freq d → ℝ := fun _ _ _ => 0

/-- A compact subset of `(0, ∞)` lies in some `[lo, S]`, `lo > 0`. -/
lemma compact_Ioi_bounds {Kc : Set ℝ} (hK : IsCompact Kc) (hsub : Kc ⊆ Set.Ioi 0) :
    ∃ lo S : ℝ, 0 < lo ∧ ∀ b ∈ Kc, lo ≤ b ∧ b ≤ S := by
  rcases Kc.eq_empty_or_nonempty with h | hne
  · exact ⟨1, 0, one_pos, fun b hb => by simp [h] at hb⟩
  obtain ⟨m, hm, hmin⟩ := hK.exists_isMinOn hne continuousOn_id
  obtain ⟨S, hS⟩ := hK.bddAbove
  exact ⟨m, S, hsub hm, fun b hb => ⟨hmin hb, hS hb⟩⟩

lemma mFam_fun (A : ℝ) (J : ℕ) (j : Fin (J + 1)) (ω : Freq d) :
    (fun b => mFam A J b j ω) = fun b => (A + ‖ω‖ ^ 2) ^ (-b - ((j : ℕ) : ℝ)) :=
  funext fun b => by simp only [mFam, mBasis, neg_add']

lemma mFam_iteratedDeriv {A : ℝ} (hA : 0 < A) (J : ℕ) (j : Fin (J + 1)) (ω : Freq d) (r : ℕ) (b : ℝ) :
    iteratedDeriv r (fun b => mFam A J b j ω) b =
      (-log (A + ‖ω‖ ^ 2)) ^ r * (A + ‖ω‖ ^ 2) ^ (-(b + ((j : ℕ) : ℝ))) := by
  rw [mFam_fun, mw_iteratedDeriv_rpow (by positivity), neg_add']

/-- **Assumption `ass:D` for the Matérn family** on `𝓑 = (0, ∞)`. -/
theorem mFamily_assD (hd : 0 < d) {A : ℝ} (hA : 0 < A) (J : ℕ) {β : ℝ} (hβ : 0 < β) :
    AssD (mFam (d := d) A J) (mDirF J) (mEll J) (Set.Ioi 0) β (mGamma J) (mGammaR J) where
  isOpen := isOpen_Ioi
  ordConnected := Set.ordConnected_Ioi
  mem := hβ
  basis b hb := mBasis_assC2 hd hA J hb
  bdd_unif Kc hsub hK := by
    obtain ⟨lo, S, hlo, hb⟩ := compact_Ioi_bounds hK hsub
    exact ⟨_, fun b hbK j ω => mBasis_abs_le hA J (hlo.le.trans (hb b hbK).1) (hb b hbK).2 j ω⟩
  b0_unif Kc hsub hK := by
    obtain ⟨lo, S, hlo, hb⟩ := compact_Ioi_bounds hK hsub
    exact ⟨_, _, by positivity, fun b hbK ω =>
      mBasis0_bracket hA J (hlo.le.trans (hb b hbK).1) (hb b hbK).2 ω⟩
  expansion_unif Kc hsub hK := by
    obtain ⟨lo, S, hlo, hb⟩ := compact_Ioi_bounds hK hsub
    exact ⟨mExpC A J S, fun b hbK => ⟨mT A J b, mT_diag A J b, fun i j h => mT_lower A J b i j h,
      fun j k hk ω hω => mBasis_expansion hA J (hlo.le.trans (hb b hbK).1) (hb b hbK).2 j k hk ω hω⟩⟩
  smooth j ω := by
    rw [mFam_fun]; exact (mw_contDiff_rpow_exp (by positivity) _).contDiffOn
  deriv_bdd Kc hsub hK := by
    obtain ⟨lo, S, hlo, hb⟩ := compact_Ioi_bounds hK hsub
    choose C hC using fun r : ℕ => mw_log_pow_rpow_bdd hA hlo (S := S + J) r
    refine ⟨∑ r ∈ range 4, |C r|, fun r hr b hbK j ω => ?_⟩
    have hj : ((j : ℕ) : ℝ) ≤ J := by exact_mod_cast Nat.lt_succ_iff.1 j.2
    rw [mFam_iteratedDeriv hA]
    refine (hC r (b + (j : ℕ)) (by linarith [(hb b hbK).1, (Nat.cast_nonneg (j : ℕ) : (0:ℝ) ≤ _)])
      (by linarith [(hb b hbK).2]) _ (by nlinarith [sq_nonneg ‖ω‖])).trans ((le_abs_self _).trans ?_)
    exact Finset.single_le_sum (f := fun r => |C r|) (fun i _ => abs_nonneg _)
      (Finset.mem_range.2 (by omega))
  deriv_symbol Kc hsub hK := by
    obtain ⟨lo, S, hlo, hb⟩ := compact_Ioi_bounds hK hsub
    have hL : 1 ≤ log (A + 1) + 2 := by have := log_nonneg (show 1 ≤ A + 1 by linarith); linarith
    refine ⟨3 * (4 * (91 * (log (A + 1) + 2) ^ 3) * mwK 0 (S + J) A),
      fun r hr b hbK j a ha ω hω => ?_⟩
    have hj : ((j : ℕ) : ℝ) ≤ J := by exact_mod_cast Nat.lt_succ_iff.1 j.2
    have hb0 : 0 ≤ b := hlo.le.trans (hb b hbK).1
    have hfun : (fun ω : Freq d => iteratedDeriv r (fun b => mFam A J b j ω) b) =
        fun ω => (-log (A + ‖ω‖ ^ 2)) ^ r * (A + ‖ω‖ ^ 2) ^ (-(b + ((j : ℕ) : ℝ))) :=
      funext fun ω => mFam_iteratedDeriv hA J j ω r b
    rw [hfun]
    have := mw_logpow_symbol (V := Freq d) hA (s := b + (j : ℕ)) (S := S + J) (by positivity)
      (by linarith [(hb b hbK).2]) r (fun y _ => rfl) a ha ω hω
    rw [show -(2 * b + mGamma J j) - (a : ℝ) = -(2 * (b + ((j : ℕ) : ℝ))) - a by simp only [mGamma]; ring]
    refine this.trans ?_
    have hK0 : 0 ≤ mwK 0 (S + J) A :=
      mwK_nonneg 0 (by linarith [(hb b hbK).2, (Nat.cast_nonneg J : (0:ℝ) ≤ J)]) A
    have hr' : (r : ℝ) ≤ 3 := by exact_mod_cast hr
    have h1 : (1 + 10 * (r : ℝ) ^ 2) * (log (A + 1) + 2) ^ r ≤ 91 * (log (A + 1) + 2) ^ 3 := by
      have : (1 + 10 * (r : ℝ) ^ 2) ≤ 91 := by nlinarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)]
      exact mul_le_mul this (pow_le_pow_right₀ hL hr) (by positivity) (by norm_num)
    have hp : 0 ≤ ‖ω‖ ^ (-(2 * (b + ((j : ℕ) : ℝ))) - a) * (1 + log ‖ω‖) ^ r := by
      have := log_nonneg hω; positivity
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 4)) hK0) (by norm_num : (0:ℝ) ≤ 3)
    calc _ = 3 * (4 * ((1 + 10 * (r : ℝ) ^ 2) * (log (A + 1) + 2) ^ r) * mwK 0 (S + J) A) *
          (‖ω‖ ^ (-(2 * (b + ((j : ℕ) : ℝ))) - a) * (1 + log ‖ω‖) ^ r) := by ring
      _ ≤ 3 * (4 * (91 * (log (A + 1) + 2) ^ 3) * mwK 0 (S + J) A) *
          (‖ω‖ ^ (-(2 * (b + ((j : ℕ) : ℝ))) - a) * (1 + log ‖ω‖) ^ r) :=
          mul_le_mul_of_nonneg_right (by linarith) hp
      _ = _ := by ring
  ell_even _ _ _ _ := rfl
  ell_C2 _ _ _ := contDiffOn_const
  ell_unif Kc _ _ := ⟨0, fun b _ j a _ y _ => by
    have : iteratedFDeriv ℝ a (fun ω : Freq d => mEll J b j (‖ω‖⁻¹ • ω)) y = 0 := by
      have h := iteratedFDeriv_zero (𝕜 := ℝ) (E := Freq d) (F := ℝ) (n := a)
      exact congrFun h y
    rw [this, norm_zero]⟩
  log_deriv Kc hsub hK := by
    obtain ⟨lo, S, hlo, hb⟩ := compact_Ioi_bounds hK hsub
    refine ⟨3 * (4 * (6 * A) * mwK 0 (S + J) A), fun b hbK j a ha ω hω => ?_⟩
    have hj : ((j : ℕ) : ℝ) ≤ J := by exact_mod_cast Nat.lt_succ_iff.1 j.2
    have hb0 : 0 ≤ b := hlo.le.trans (hb b hbK).1
    have hfun : ejOne (mFam A J) (mEll J) b j = fun ω : Freq d =>
        (-log (A + ‖ω‖ ^ 2) + 2 * log ‖ω‖) * (A + ‖ω‖ ^ 2) ^ (-(b + ((j : ℕ) : ℝ))) := by
      funext ω
      have h1 := mFam_iteratedDeriv hA J j ω 1 b
      rw [iteratedDeriv_one] at h1
      rw [ejOne, h1]
      simp only [mEll, mFam, mBasis]
      ring
    rw [hfun]
    have := mw_ejone_symbol (V := Freq d) hA (s := b + (j : ℕ)) (S := S + J) (by positivity)
      (by linarith [(hb b hbK).2]) (fun y _ => rfl) a ha ω hω
    have hl : 1 ≤ 1 + log ‖ω‖ := by have := log_nonneg hω; linarith
    have hK0 : 0 ≤ 3 * (4 * (6 * A) * mwK 0 (S + J) A) * ‖ω‖ ^ (-(2 * (b + ((j : ℕ) : ℝ))) - 2 - a) := by
      have := mwK_nonneg 0 (show 0 ≤ S + J by linarith [(hb b hbK).2]) A
      have : 0 < ‖ω‖ := by linarith
      positivity
    refine this.trans (le_of_le_of_eq (le_mul_of_one_le_right hK0 hl) ?_)
    simp only [mGamma]; congr 3; ring

end Microergodic
