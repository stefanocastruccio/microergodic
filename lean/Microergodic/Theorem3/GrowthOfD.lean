import Mathlib
import Microergodic.Theorem4.GramGe
import GaussianLean.Lattice.PolarPowerSums

/-!
# Secondary claims of Theorems `thm:clt` and `thm:unknownbeta`: the growth of `D_N`, `D^e_{N,ββ}` and the closed form of `G_e`
(paper: Theorem `thm:clt` (the display for `D_{N,jj}`) and Theorem `thm:unknownbeta`
(the display for `D^e_{N,ββ}` and the isotropic entries of `G_e`))

Stated in the regression settings `ContGramSetup` (Lemma `lem:G`) and `ExtGramSetup` (step (e) of `prop:onestep`), which
the models build (`ContModelPaper.gramSetup`, `ContModelD.extGramSetup`); `Microergodic/Theorem3/SecondaryClaims.lean` gives the model-level wrappers.

Theorem `thm:clt`, `D_{N,jj} ∼ ½‖ẽ_j‖²(L/2π)^d × {N^{d-2γ_j}/(d-2γ_j) | log N}`:
* `ContGramSetup.diag_scaled_tendsto` (`γ_j < d/2`, any direction functions): `R^{-(d-2γ_j)} D_{N,jj} → ½(L/2π)^d cInt_{jj}`,
  `cInt_{jj} = ∫_{|u| ≤ 1}|u|^{-2γ_j}ẽ_j(u)²du` (`= ‖ẽ_j‖²/(d-2γ_j)` in polar coordinates);
* `ContGramSetup.diag_iso_interior` (`γ_j < d/2`, `ẽ_j ≡ 1`): `D_{N,jj}/R^{d-2γ_j} → ½(L/2π)^d|S^{d-1}|/(d-2γ_j)`;
* `ContGramSetup.diag_iso_boundary` (`γ_j = d/2`, `ẽ_j ≡ 1`): `D_{N,jj}/log R → ½(L/2π)^d|S^{d-1}|`
  (`|S^{d-1}| = d|B₁|`).

Theorem `thm:unknownbeta`:
* `ExtGramSetup.diag_beta_tendsto`: `R^{-d} D^e_{N,ββ} → μ_0²·½(L/2π)^d ∫_{|u| ≤ 1} ψ(u)²du`,
  `ψ = -2log|u| + ℓ_0(u/|u|)` (the paper's `∫_S∫_0^1{2log ρ - ℓ_0}²ρ^{d-1}`, in Cartesian form);
* `integral_psiE_sq_iso`: for `ℓ_0 = 0`, `∫_{|u| ≤ 1} ψ² = 8|S^{d-1}|/d³`, so `D^e_{N,ββ}/R^d → μ_0²·4(L/2π)^d|S^{d-1}|/d³`
  (`ExtGramSetup.diag_beta_iso`);
* `extG_iso_entry`, `extG_iso_beta_beta`: **the isotropic closed form** `(G_e)_{iβ} = √((d-2γ_i)d³/2)/(d-γ_i)²`
  (`γ_i < d/2`, `ẽ_i ≡ 1`, `ℓ_0 = 0`) and `(G_e)_{ββ} = 1`, for the matrix `extG` of the formal Theorem 4.

`D_{N,jj}` at the boundary `γ_j = d/2` with non-constant `ẽ_j` is `ContGramSetup.diag_boundary_tendsto_polar`
(`Theorem3.BoundaryLogConstant`), and the polar constant `‖ẽ_j‖²_σ/(d-2γ_j)` is `diag_scaled_tendsto_polar` (`Theorem3.PolarG`); model-level
forms in `Theorem3.DiagonalConstants`.
-/

open MeasureTheory Filter Matrix GaussianLean Finset Metric
open scoped Real Topology

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d J : ℕ}

/-! ### Radial integrals over the unit ball -/

lemma volBall_pos (d : ℕ) : 0 < volume.real (ball (0 : Freq d) 1) :=
  ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne

/-- Polar coordinates with the real exponent `ρ^{d-1}` and an integrand that is radial off `0`. -/
lemma setIntegral_closedBall_radial' (hd : 0 < d) {F : Freq d → ℝ} (g : ℝ → ℝ) (hF : ∀ u, u ≠ 0 → F u = g ‖u‖) :
    ∫ u in closedBall (0 : Freq d) 1, F u =
      d * volume.real (ball (0 : Freq d) 1) * ∫ x in (0 : ℝ)..1, x ^ ((d : ℝ) - 1) * g x := by
  have h1 : ∫ u in closedBall (0 : Freq d) 1, F u = ∫ u in closedBall (0 : Freq d) 1, g ‖u‖ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (ae_ne_zero_freq' hd)] with u hu
    exact hF u hu
  rw [h1, setIntegral_closedBall_radial hd]
  congr 2
  funext x
  rw [← Real.rpow_natCast, Nat.cast_sub (by omega), Nat.cast_one]

lemma dirC_eq_one_of_iso {e : Fin (J + 1) → Freq d → ℝ} {j : Fin (J + 1)}
    (he : ∀ y ∈ sphere (0 : Freq d) 1, e j y = e 0 y) (he0 : ∀ y ∈ sphere (0 : Freq d) 1, 0 < e 0 y)
    {u : Freq d} (hu : u ≠ 0) : dirC e j u = 1 := by
  have hs := normalize_mem_sphere hu
  rw [dirC, he _ hs, div_self (he0 _ hs).ne']

/-- `cInt_{jj} = |S^{d-1}|/(d-2γ)` for `ẽ_j ≡ 1`. -/
lemma cInt_iso (hd : 0 < d) {e : Fin (J + 1) → Freq d → ℝ} {γ : Fin (J + 1) → ℝ} {j : Fin (J + 1)}
    (hdir : ∀ u : Freq d, u ≠ 0 → dirC e j u = 1) (hj : γ j < d / 2) :
    cInt e γ j j = d * volume.real (ball (0 : Freq d) 1) / (d - 2 * γ j) := by
  rw [cInt]
  have h := setIntegral_closedBall_rpow hd (s := γ j + γ j) (by linarith)
  rw [show (d : ℝ) - (γ j + γ j) = d - 2 * γ j by ring] at h
  rw [← h]
  refine setIntegral_congr_ae measurableSet_closedBall ?_
  filter_upwards [ae_ne_zero_freq' hd] with u hu _
  rw [hdir u hu, mul_one, mul_one]

lemma div_rpow_eq {R x s : ℝ} (hR : 0 < R) : x / R ^ s = R⁻¹ ^ s * x := by
  rw [Real.inv_rpow hR.le, div_eq_inv_mul]

/-- `|a² - p²| ≤ |η|(2+|η|)p²` from `|a - p·1| ≤ |η|p`, `p ≥ 0`. -/
lemma sq_sub_le_of_abs_sub_le' {a p η : ℝ} (hp : 0 ≤ p) (h : |a - p * 1| ≤ |η| * p) :
    |a ^ 2 - p ^ 2| ≤ |η| * (2 + |η|) * p ^ 2 := by
  rw [mul_one] at h
  set r := a - p
  have ha : a = p + r := by simp only [r]; ring
  rw [ha, show (p + r) ^ 2 - p ^ 2 = r * (2 * p + r) by ring, abs_mul]
  have h2 : |2 * p + r| ≤ (2 + |η|) * p := by
    calc |2 * p + r| ≤ |2 * p| + |r| := abs_add_le _ _
      _ ≤ 2 * p + |η| * p := by rw [abs_of_nonneg (by linarith)]; linarith
      _ = _ := by ring
  calc |r| * |2 * p + r| ≤ (|η| * p) * ((2 + |η|) * p) :=
        mul_le_mul h h2 (abs_nonneg _) (by positivity)
    _ = _ := by ring

namespace ContGramSetup

variable {L K₀ : ℝ} {R : ℕ → ℝ} {e : Fin (J + 1) → Freq d → ℝ} {γ : Fin (J + 1) → ℝ}
  {a : (Fin d → ℤ) → Fin (J + 1) → ℝ} (H : ContGramSetup L K₀ R e γ a)
include H

/-- **`D_{N,jj}`, `γ_j < d/2`**: `R^{-(d-2γ_j)} D_{N,jj} → ½(L/2π)^d ∫_{|u| ≤ 1}|u|^{-2γ_j}ẽ_j²`. -/
theorem diag_scaled_tendsto {j : Fin (J + 1)} (hj : γ j < d / 2) :
    Tendsto (fun N => (R N)⁻¹ ^ ((d : ℝ) - 2 * γ j) * gramDiag (freqSet d L K₀ (R N)) a j) atTop
      (𝓝 ((L / (2 * π)) ^ d * cInt e γ j j / 2)) := by
  have h := H.gram_scaled_tendsto j j (by linarith)
  refine h.congr fun N => ?_
  rw [gramOn_apply_diag, show γ j + γ j = 2 * γ j by ring]

/-- **`D_{N,jj}`, `γ_j < d/2`, isotropic (`ẽ_j ≡ 1`)**: `D_{N,jj}/R^{d-2γ_j} → ½(L/2π)^d|S^{d-1}|/(d-2γ_j)`. -/
theorem diag_iso_interior {j : Fin (J + 1)} (hj : γ j < d / 2)
    (hiso : ∀ y ∈ sphere (0 : Freq d) 1, e j y = e 0 y) :
    Tendsto (fun N => gramDiag (freqSet d L K₀ (R N)) a j / (R N) ^ ((d : ℝ) - 2 * γ j)) atTop
      (𝓝 ((L / (2 * π)) ^ d * (d * volume.real (ball (0 : Freq d) 1)) / (d - 2 * γ j) / 2)) := by
  have h := H.diag_scaled_tendsto hj
  rw [cInt_iso H.d_pos (fun u hu => dirC_eq_one_of_iso hiso H.e0_pos hu) hj, ← mul_div_assoc] at h
  exact h.congr fun N => (div_rpow_eq (H.R_pos N)).symm

/-- **`D_{N,jj}`, boundary `γ_j = d/2`, isotropic (`ẽ_j ≡ 1`)**: `D_{N,jj}/log R → ½(L/2π)^d|S^{d-1}|`. -/
theorem diag_iso_boundary {j : Fin (J + 1)} (hj : γ j = d / 2)
    (hiso : ∀ y ∈ sphere (0 : Freq d) 1, e j y = e 0 y) :
    Tendsto (fun N => gramDiag (freqSet d L K₀ (R N)) a j / Real.log (R N)) atTop
      (𝓝 ((L / (2 * π)) ^ d * (d * volume.real (ball (0 : Freq d) 1)) / 2)) := by
  obtain ⟨η, hη, hX⟩ := H.expansion
  have hlogR : Tendsto (fun N => Real.log (R N)) atTop atTop := Real.tendsto_log_atTop.comp H.R_tendsto
  have hmain := (tendsto_sum_freqSet_inv_dim_div_log H.d_pos H.L_pos H.K0_pos).comp H.R_tendsto
  set w : (Fin d → ℤ) → ℝ := fun k => ‖freqPt L k‖ ^ (-(d : ℝ))
  set η' : (Fin d → ℤ) → ℝ := fun k => |η k| * (2 + |η k|)
  have hη' : Tendsto η' cofinite (𝓝 0) := by
    have := hη.abs.mul (tendsto_const_nhds (x := (2 : ℝ)).add hη.abs)
    simpa [η'] using this
  have herr := tendsto_sum_abs_mul_div_of_cofinite hη' (w := w) (fun k => Real.rpow_nonneg (norm_nonneg _) _)
    (S := fun N => freqSet d L K₀ (R N)) hlogR hmain
  have hdiff : Tendsto (fun N => (gramDiag (freqSet d L K₀ (R N)) a j - ∑ k ∈ freqSet d L K₀ (R N), w k) /
      Real.log (R N)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ herr
    filter_upwards [hlogR.eventually_gt_atTop 0] with N hl
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hl]
    refine div_le_div_of_nonneg_right ?_ hl.le
    rw [gramDiag, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    have hk : K₀ ≤ ‖freqPt L k‖ := ((mem_freqSet H.L_pos).1 hk).2.1
    have hx : 0 < ‖freqPt L k‖ := lt_of_lt_of_le H.K0_pos hk
    have h1 := hX k hk j
    rw [dirC_eq_one_of_iso hiso H.e0_pos (norm_pos_iff.1 hx)] at h1
    have h2 := sq_sub_le_of_abs_sub_le' (Real.rpow_nonneg hx.le _) h1
    have hp : (‖freqPt L k‖ ^ (-γ j)) ^ 2 = w k := by
      simp only [w]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, hj]; norm_num
    rw [hp] at h2
    simp only [η']
    rwa [abs_of_nonneg (by positivity : 0 ≤ |η k| * (2 + |η k|))]
  have h := hdiff.add hmain
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [hlogR.eventually_gt_atTop 0] with N hl
  simp only [Function.comp_apply]
  ring

end ContGramSetup

/-! ### `D^e_{N,ββ}` -/

/-- `∫_{|u| ≤ 1} ψ² = 8|S^{d-1}|/d³` for `ℓ_0 = 0`. -/
theorem integral_psiE_sq_iso (hd : 0 < d) :
    ∫ u in closedBall (0 : Freq d) 1, psiE (fun _ => 0) u ^ 2 =
      d * volume.real (ball (0 : Freq d) 1) * (8 / (d : ℝ) ^ 3) := by
  rw [setIntegral_closedBall_radial' hd (fun x => (-(2 * Real.log x)) ^ 2)
    (fun u _ => by simp only [psiE]; ring), norm_sq_phi_beta (by exact_mod_cast hd)]

namespace ExtGramSetup

variable {L K₀ : ℝ} {R : ℕ → ℝ} {e : Fin (J + 1) → Freq d → ℝ} {γ : Fin (J + 1) → ℝ}
  {a : (Fin d → ℤ) → Fin (J + 1) → ℝ} {ℓ₀ : Freq d → ℝ} {μ₀ : ℝ} {lam : ℕ → (Fin d → ℤ) → ℝ}
  (H : ExtGramSetup L K₀ R e γ a ℓ₀ μ₀ lam)
include H

/-- **`D^e_{N,ββ}`** (Theorem `thm:unknownbeta`): `R^{-d} D^e_{N,ββ} → μ_0²·½(L/2π)^d ∫_{|u| ≤ 1} ψ²`. -/
theorem diag_beta_tendsto :
    Tendsto (fun N => (R N)⁻¹ ^ (d : ℝ) * gramDiag (freqSet d L K₀ (R N)) (extReg a lam N) (Fin.last _)) atTop
      (𝓝 (μ₀ ^ 2 * ((L / (2 * π)) ^ d * (∫ u in closedBall (0 : Freq d) 1, psiE ℓ₀ u ^ 2) / 2))) := by
  obtain ⟨A, η, hA, hη, hc, hb, he, hg⟩ := H.lam_profile
  have hd' : (0 : ℝ) < d := by exact_mod_cast H.d_pos
  have h := cross_tendsto H.d_pos H.L_pos H.K0_pos H.R_pos H.R_tendsto hA hA (by positivity) (by positivity)
    (by linarith) hc hc hb hb he he hη hη hg hg
  have hint : ∫ u in closedBall (0 : Freq d) 1, μ₀ * psiE ℓ₀ u * (μ₀ * psiE ℓ₀ u) =
      μ₀ ^ 2 * ∫ u in closedBall (0 : Freq d) 1, psiE ℓ₀ u ^ 2 := by
    rw [← integral_const_mul]; congr 1; funext u; ring
  rw [hint] at h
  convert h using 2 with N
  · simp [gramDiag, extReg, sq]
  · ring

/-- **`D^e_{N,ββ}`, isotropic (`ℓ_0 = 0`)**: `R^{-d} D^e_{N,ββ} → μ_0²·4(L/2π)^d|S^{d-1}|/d³`. -/
theorem diag_beta_iso (h0 : ℓ₀ = fun _ => 0) :
    Tendsto (fun N => (R N)⁻¹ ^ (d : ℝ) * gramDiag (freqSet d L K₀ (R N)) (extReg a lam N) (Fin.last _)) atTop
      (𝓝 (μ₀ ^ 2 * ((L / (2 * π)) ^ d * (d * volume.real (ball (0 : Freq d) 1)) * 4 / (d : ℝ) ^ 3))) := by
  have h := H.diag_beta_tendsto
  subst h0
  rw [integral_psiE_sq_iso H.d_pos] at h
  convert h using 2; ring

end ExtGramSetup

/-! ### The isotropic closed form of `G_e` -/

/-- **`(G_e)_{iβ} = √((d-2γ_i)d³/2)/(d-γ_i)²`** for `γ_i < d/2`, `ẽ_i ≡ 1` (off `0`) and `ℓ_0 = 0`. -/
theorem extG_iso_entry (hd : 0 < d) {e : Fin (J + 1) → Freq d → ℝ} {γ : Fin (J + 1) → ℝ} {i : Fin (J + 1)}
    (hdir : ∀ u : Freq d, u ≠ 0 → dirC e i u = 1) (hi : γ i < d / 2) :
    extG e γ (fun _ => 0) i.castSucc (Fin.last _) =
      √(((d : ℝ) - 2 * γ i) * (d : ℝ) ^ 3 / 2) / ((d : ℝ) - γ i) ^ 2 := by
  have hne : ¬ (bdE (d := d) γ i.castSucc ∨ bdE (d := d) γ (Fin.last _)) := by
    rw [bdE_castSucc]; simp only [bdE_last, or_false]; exact hi.ne
  rw [extG, Matrix.of_apply, ite_cond_eq_false _ _ (eq_false hne), PsiE_castSucc, PsiE_last]
  set c := (d : ℝ) * volume.real (ball (0 : Freq d) 1)
  have hc : 0 < c := mul_pos (by exact_mod_cast hd) (volBall_pos d)
  have hP : ∀ u : Freq d, u ≠ 0 → ContGramSetup.PhiC e γ i u = ‖u‖ ^ (-γ i) := fun u hu => by
    rw [ContGramSetup.PhiC, hdir u hu, mul_one]
  rw [setIntegral_closedBall_radial' hd (fun x => x ^ (-γ i) * (-(2 * Real.log x)))
      (fun u hu => by rw [hP u hu, psiE]; ring),
    setIntegral_closedBall_radial' hd (fun x => (x ^ (-γ i)) ^ 2) (fun u hu => by rw [hP u hu]),
    setIntegral_closedBall_radial' hd (fun x => (-(2 * Real.log x)) ^ 2) (fun u _ => by rw [psiE]; ring)]
  rw [← Ge_entry_isotropic (by exact_mod_cast hd) hi]
  have e1 : ∫ x in (0 : ℝ)..1, x ^ ((d : ℝ) - 1) * (x ^ (-γ i) * (-(2 * Real.log x))) =
      ∫ x in (0 : ℝ)..1, x ^ ((d : ℝ) - 1) * x ^ (-γ i) * (-(2 * Real.log x)) := by
    congr 1; funext x; ring
  rw [e1]
  set A := ∫ x in (0 : ℝ)..1, x ^ ((d : ℝ) - 1) * x ^ (-γ i) * (-(2 * Real.log x))
  set B := ∫ x in (0 : ℝ)..1, x ^ ((d : ℝ) - 1) * (x ^ (-γ i)) ^ 2
  set C := ∫ x in (0 : ℝ)..1, x ^ ((d : ℝ) - 1) * (-(2 * Real.log x)) ^ 2
  rw [show c * B * (c * C) = c ^ 2 * (B * C) by ring, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le,
    mul_div_mul_left _ _ hc.ne']

/-- `(G_e)_{ββ} = 1` (for `ℓ_0 = 0`). -/
theorem extG_iso_beta_beta (hd : 0 < d) (e : Fin (J + 1) → Freq d → ℝ) (γ : Fin (J + 1) → ℝ) :
    extG e γ (fun _ => 0) (Fin.last _) (Fin.last _) = 1 := by
  have hne : ¬ (bdE (d := d) γ (Fin.last J.succ) ∨ bdE (d := d) γ (Fin.last _)) := by simp [bdE_last]
  rw [extG, Matrix.of_apply, ite_cond_eq_false _ _ (eq_false hne), PsiE_last]
  have e2 : (fun u : Freq d => psiE (fun _ => (0 : ℝ)) u * psiE (fun _ => 0) u) = fun u => psiE (fun _ => 0) u ^ 2 := by
    funext u; ring
  rw [e2, integral_psiE_sq_iso hd]
  have hp : 0 < (d : ℝ) * volume.real (ball (0 : Freq d) 1) * (8 / (d : ℝ) ^ 3) := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    have := volBall_pos d
    positivity
  rw [Real.sqrt_mul_self hp.le, div_self hp.ne']

end Microergodic
