import Mathlib
import Microergodic.Grid.GecPositive
import Microergodic.Theorem4.Envelope
import GaussianLean.Lattice.ShellRiemannSums

/-!
# The field `lam` of `GridBInputs`: Lemma `lem:gridlambda` and the Gram limit `G_{e,c}`
(paper: Section `app:gridbeta`, Lemma `lem:gridlambda` and the proof of Theorem 5(b), items
"In step (e)", "Gram limit", "`G_{e,c}` is positive definite")

**Hypothesis** (`GridLambdaFacts`): Lemma `lem:gridlambda`, its display and gradient claim, for
`λ^h(k) = ∑_j μ_j∂_βB^h_j(k;β)/B^h_0(k;β)` (`GridDesign.lamH`):
* `expansion`: `|λ^h(k) + μ_0{2log|k| - L_c(hk)}| ≤ C|k|^{-δ}{1 + |log h|}` on `𝒦_N` (the paper has
  `1 + log(1/h)`, which is the same for `h ≤ 1`);
* `grad`: `|∇_kλ^h(k)| ≤ C|k|^{-1}`, integrated along `[k, ℓ]` for `|k - ℓ| ≤ |k|/2`.

**Proved here** under `GridModelD` and `GridLambdaFacts` (`GridModelD.gridExtRegressorCore`), for
`λ^h_N = λ^h + 2μ_0log N` (`GridDesign.lamC`), `N = R_N = cπ/h`:
* `env`: `|λ^h_N(k)| ≤ C{1 + |log(|k|/N)|}` ("Weights", `λ̄_N` dominates `λ^h_N`);
* `grad`: from the named gradient bound;
* `normGram_tendsto`: `H̃^e_N → G_{e,c}` ("Gram limit"): Riemann sums in `u = hk` with logarithmic weights
  (`cross_tendsto` of `Theorem4.GramGe`, the profiles `|u|^{-γ_i}g_i(u)` and `μ_0Φ_β(u)`, `Φ_β = -2log(|u|/cπ) + L_c(u)`, and
  the change of variables `u = cπv`), the block of part (a) (`normGram_tendsto_of_expansion`), and the decoupling of
  a boundary coordinate (`∑_k|k|^{-d/2}|λ^h_N(k)| = O(N^{d/2})`);
* `diag_lower`: `∑_kλ^h_N(k)² ≥ cN^d`;
* `posDef`: `G_{e,c} ≻ 0` (`Grid.GecPositive`).

The Riemann sums `cross_tendsto_ev`, `clampB`, `profS`, `ratio_alg` are general and live in `GaussianLean/Lattice/ShellRiemannSums.lean`.
-/

open MeasureTheory Filter Metric Set GaussianLean Matrix Finset
open scoped Real Topology

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d J : ℕ}

namespace GridDesign

variable (D : GridDesign d J) (bF : ℝ → Fin (J + 1) → Freq d → ℝ)

/-- `λ^h(k) = ∑_j μ_j ∂_βB^h_j(k;β)/B^h_0(k;β)` (Lemma `lem:gridlambda`). -/
noncomputable def lamH (β : ℝ) (μ : Fin (J + 1) → ℝ) (N : ℕ) (k : Fin d → ℤ) : ℝ :=
  ∑ j, μ j * D.dBb bF β N j k / D.Bb bF β N 0 k

lemma lamC_eq (β : ℝ) (μ : Fin (J + 1) → ℝ) (N : ℕ) (k : Fin d → ℤ) :
    D.lamC bF β μ N k = D.lamH bF β μ N k + 2 * μ 0 * Real.log (D.R N) := rfl

end GridDesign

/-- **Lemma `lem:gridlambda`** (analytic hypothesis): the expansion of `λ^h` and its gradient bound. -/
structure GridLambdaFacts (D : GridDesign d J) (bF : ℝ → Fin (J + 1) → Freq d → ℝ) (e₀ ℓ₀ : Freq d → ℝ)
    (β : ℝ) (μ : Fin (J + 1) → ℝ) : Prop where
  /-- `λ^h(k) = -μ_0{2log|k| - L_c(hk)} + r^h_k`, `|r^h_k| ≤ C|k|^{-δ_*}{1 + log(1/h)}` -/
  expansion : ∃ δ : ℝ, 0 < δ ∧ ∃ C, ∀ N, ∀ k ∈ D.K N,
    |D.lamH bF β μ N k + μ 0 * (2 * Real.log ‖freqPt D.L k‖ - Lc e₀ ℓ₀ β (D.h N • freqPt D.L k))| ≤
      C * ‖freqPt D.L k‖ ^ (-δ) * (1 + |Real.log (D.h N)|)
  /-- `|∇_kλ^h(k)| ≤ C|k|^{-1}`, integrated along `[k, ℓ]` -/
  grad : ∃ C, ∀ N, ∀ k ∈ D.K N, ∀ l ∈ D.K N,
    ‖latticePt d (2 * π / D.L) (k - l)‖ ≤ ‖latticePt d (2 * π / D.L) k‖ / 2 →
    |D.lamH bF β μ N k - D.lamH bF β μ N l| ≤
      C * ‖latticePt d (2 * π / D.L) (k - l)‖ * (1 + ‖latticePt d (2 * π / D.L) k‖)⁻¹

/-! ### The envelope and the gradient of `λ^h_N` -/

namespace GridModelD

variable {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ}
  {𝓑 : Set ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : GridModelD D f μ bF eF ℓ 𝓑 β γ γR)
include M

lemma P : GridModelPaper D f μ (eF β) β γ γR := M.model.toGridModelPaper

lemma R_eq (N : ℕ) : D.R N = D.c * π / D.h N := rfl

/-- `λ^h_N(k) - μ_0Φ_β(hk) = λ^h(k) + μ_0{2log|k| - L_c(hk)}`. -/
lemma lamC_sub_main (N : ℕ) {k : Fin d → ℤ} (hk : k ∈ D.K N) :
    D.lamC bF β μ N k - μ 0 * phiBetaC (eF β 0) (ℓ β 0) β D.c (D.h N • freqPt D.L k) =
      D.lamH bF β μ N k + μ 0 * (2 * Real.log ‖freqPt D.L k‖ - Lc (eF β 0) (ℓ β 0) β (D.h N • freqPt D.L k)) := by
  have hh := M.model.design.h_pos N
  have hc := M.model.design.c_pos
  obtain ⟨hk0, -⟩ := norm_freq_bounds D M.model.design.L_pos hk
  have hx : 0 < ‖freqPt D.L k‖ := lt_of_lt_of_le M.model.design.K0_pos hk0
  have hR := M.P.R_pos N
  have e1 : ‖D.h N • freqPt D.L k‖ / (D.c * π) = ‖freqPt D.L k‖ / D.R N := by
    rw [norm_smul, Real.norm_of_nonneg hh.le, M.R_eq]; field_simp
  rw [GridDesign.lamC_eq, phiBetaC, e1, Real.log_div hx.ne' hR.ne']
  ring

/-- The remainder bound of Lemma `lem:gridlambda` on `λ^h_N - μ_0Φ_β(hk)`. -/
lemma lam_main_bound (Λ : GridLambdaFacts D bF (eF β 0) (ℓ β 0) β μ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C, ∀ N, ∀ k ∈ D.K N,
      |D.lamC bF β μ N k - μ 0 * phiBetaC (eF β 0) (ℓ β 0) β D.c (D.h N • freqPt D.L k)| ≤
        C * ‖freqPt D.L k‖ ^ (-δ) * (1 + |Real.log (D.h N)|) := by
  obtain ⟨δ, hδ, C, hC⟩ := Λ.expansion
  exact ⟨δ, hδ, C, fun N k hk => by rw [M.lamC_sub_main N hk]; exact hC N k hk⟩

/-- **The field `env`**: `|λ^h_N(k)| ≤ C{1 + |log(|k|/N)|}`. -/
theorem env (Λ : GridLambdaFacts D bF (eF β 0) (ℓ β 0) β μ) :
    ∃ C, ∀ N, ∀ k ∈ D.K N, |D.lamC bF β μ N k| ≤ C * D.logEnv N k := by
  obtain ⟨δ, hδ, C, hC⟩ := M.lam_main_bound Λ
  obtain ⟨CL, hCL0, hCL⟩ := M.lcHyp.Lc_bdd
  have hK := M.model.design.K0_pos
  have hc := M.model.design.c_pos
  have hcπ : 0 < D.c * π := mul_pos hc Real.pi_pos
  set B₁ := |Real.log D.K₀| * D.K₀ ^ (-δ) + 1 / δ
  set C' := |C| * (D.K₀ ^ (-δ) * (2 + |Real.log (D.c * π)|) + B₁) + |μ 0| * (2 + CL)
  refine ⟨C', fun N k hk => ?_⟩
  obtain ⟨hk0, hk1⟩ := norm_freq_bounds D M.model.design.L_pos hk
  have hh := M.model.design.h_pos N
  have hR := M.P.R_pos N
  set x := ‖freqPt D.L k‖
  have hx : 0 < x := lt_of_lt_of_le hK hk0
  have hxp : 0 < x ^ (-δ) := Real.rpow_pos_of_pos hx _
  have hxK : x ^ (-δ) ≤ D.K₀ ^ (-δ) := Real.rpow_le_rpow_of_nonpos hK hk0 (by linarith)
  have hlx : |Real.log x| * x ^ (-δ) ≤ B₁ := abs_log_mul_rpow_le hK hk0 hδ
  set ℓN := |Real.log (x / D.R N)|
  have hlogEnv : D.logEnv N k = 1 + ℓN := rfl
  have hℓN : 0 ≤ ℓN := abs_nonneg _
  -- `|log h| ≤ |log cπ| + |log(x/R)| + |log x|`
  have hlogh : |Real.log (D.h N)| ≤ |Real.log (D.c * π)| + ℓN + |Real.log x| := by
    have e : Real.log (D.h N) = Real.log (D.c * π) + Real.log (x / D.R N) - Real.log x := by
      rw [Real.log_div hx.ne' hR.ne', M.R_eq, Real.log_div hcπ.ne' hh.ne']; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    linarith [abs_add_le (Real.log (D.c * π)) (Real.log (x / D.R N))]
  have h1 : |C * x ^ (-δ) * (1 + |Real.log (D.h N)|)| ≤
      |C| * (D.K₀ ^ (-δ) * (2 + |Real.log (D.c * π)|) + B₁) * (1 + ℓN) := by
    rw [abs_mul, abs_mul, abs_of_pos hxp, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + |Real.log (D.h N)|)]
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc x ^ (-δ) * (1 + |Real.log (D.h N)|) ≤ x ^ (-δ) * (1 + |Real.log (D.c * π)| + ℓN) + |Real.log x| * x ^ (-δ) := by
          nlinarith
      _ ≤ D.K₀ ^ (-δ) * (1 + |Real.log (D.c * π)| + ℓN) + B₁ := by
          refine add_le_add (mul_le_mul_of_nonneg_right hxK (by positivity)) hlx
      _ ≤ (D.K₀ ^ (-δ) * (2 + |Real.log (D.c * π)|) + B₁) * (1 + ℓN) := by
          have hK0 : 0 ≤ D.K₀ ^ (-δ) := (Real.rpow_pos_of_pos hK _).le
          have hB : 0 ≤ B₁ := by positivity
          nlinarith [mul_nonneg hK0 hℓN, mul_nonneg hB hℓN, mul_nonneg hK0 (abs_nonneg (Real.log (D.c * π))),
            mul_nonneg (mul_nonneg hK0 (abs_nonneg (Real.log (D.c * π)))) hℓN]
  -- the main term
  have hmain : |μ 0 * phiBetaC (eF β 0) (ℓ β 0) β D.c (D.h N • freqPt D.L k)| ≤ |μ 0| * (2 + CL) * (1 + ℓN) := by
    have hpunc := M.P.smul_freq_mem_punc hk
    have hL := hCL _ hpunc
    have e1 : ‖D.h N • freqPt D.L k‖ / (D.c * π) = x / D.R N := by
      rw [norm_smul, Real.norm_of_nonneg hh.le, M.R_eq]; field_simp; rfl
    rw [abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    unfold phiBetaC
    rw [abs_neg, e1]
    calc |2 * Real.log (x / D.R N) - Lc (eF β 0) (ℓ β 0) β (D.h N • freqPt D.L k)| ≤ 2 * ℓN + CL := by
          refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_two]; linarith
      _ ≤ (2 + CL) * (1 + ℓN) := by nlinarith
  have hsplit : D.lamC bF β μ N k = (D.lamC bF β μ N k - μ 0 * phiBetaC (eF β 0) (ℓ β 0) β D.c
      (D.h N • freqPt D.L k)) + μ 0 * phiBetaC (eF β 0) (ℓ β 0) β D.c (D.h N • freqPt D.L k) := by ring
  rw [hsplit, hlogEnv]
  refine (abs_add_le _ _).trans ?_
  have := (hC N k hk).trans (le_abs_self _)
  have : |D.lamC bF β μ N k - μ 0 * phiBetaC (eF β 0) (ℓ β 0) β D.c (D.h N • freqPt D.L k)| ≤
      |C| * (D.K₀ ^ (-δ) * (2 + |Real.log (D.c * π)|) + B₁) * (1 + ℓN) := this.trans h1
  simp only [C']
  nlinarith

/-- **The field `grad`** from the gradient claim of Lemma `lem:gridlambda`. -/
theorem grad (Λ : GridLambdaFacts D bF (eF β 0) (ℓ β 0) β μ) :
    ∃ C, ∀ N, ∀ k ∈ D.K N, ∀ l ∈ D.K N,
      ‖latticePt d (2 * π / D.L) (k - l)‖ ≤ ‖latticePt d (2 * π / D.L) k‖ / 2 →
      |D.lamC bF β μ N k - D.lamC bF β μ N l| ≤
        C * ‖latticePt d (2 * π / D.L) (k - l)‖ * (1 + ‖latticePt d (2 * π / D.L) k‖)⁻¹ := by
  obtain ⟨C, hC⟩ := Λ.grad
  refine ⟨C, fun N k hk l hl hkl => ?_⟩
  rw [GridDesign.lamC_eq, GridDesign.lamC_eq, add_sub_add_right_eq_sub]
  exact hC N k hk l hl hkl

/-! ### The Gram limit `G_{e,c}` -/

lemma smul_smul_R (N : ℕ) (k : Fin d → ℤ) :
    (D.c * π) • ((D.R N)⁻¹ • freqPt D.L k) = D.h N • freqPt D.L k := by
  have hh := M.model.design.h_pos N
  have hc : 0 < D.c * π := mul_pos M.model.design.c_pos Real.pi_pos
  have hc0 : D.c ≠ 0 := M.model.design.c_pos.ne'
  rw [smul_smul, M.R_eq]; congr 1; field_simp

lemma norm_R_smul_le {N : ℕ} {k : Fin d → ℤ} (hk : k ∈ D.K N) : ‖(D.R N)⁻¹ • freqPt D.L k‖ ≤ 1 := by
  obtain ⟨-, hk1⟩ := norm_freq_bounds D M.model.design.L_pos hk
  have hR := M.P.R_pos N
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hR).le, inv_mul_le_one₀ hR]
  exact hk1

/-- The error of `λ^h_N` in the form required by the Riemann sums: `|λ^h_N(k) - μ_0Φ_β(hk)| ≤ η(k)|k|^{-a}N^a`. -/
lemma exists_lam_err (Λ : GridLambdaFacts D bF (eF β 0) (ℓ β 0) β μ) :
    ∃ a : ℝ, 0 < a ∧ a ≤ (d : ℝ) / 4 ∧ ∃ η : (Fin d → ℤ) → ℝ, Tendsto η cofinite (𝓝 0) ∧
      ∀ᶠ N in atTop, ∀ m ∈ D.K N,
        |D.lamC bF β μ N m - (D.R N)⁻¹ ^ (0 : ℝ) * (μ 0 * phiBetaC (eF β 0) (ℓ β 0) β D.c (D.h N • freqPt D.L m))| ≤
          |η m| * ‖freqPt D.L m‖ ^ (-a) * (D.R N)⁻¹ ^ ((0 : ℝ) - a) := by
  obtain ⟨δ, hδ, C, hC⟩ := M.lam_main_bound Λ
  have hd : (0 : ℝ) < d := by exact_mod_cast M.model.d_pos
  have hK := M.model.design.K0_pos
  have hcπ : 0 < D.c * π := mul_pos M.model.design.c_pos Real.pi_pos
  set a := min δ ((d : ℝ) / 2) / 2
  have ha : 0 < a := by positivity
  have ha4 : a ≤ (d : ℝ) / 4 := by
    have := min_le_right δ ((d : ℝ) / 2); simp only [a]; linarith
  have h2a : 2 * a ≤ δ := by have := min_le_left δ ((d : ℝ) / 2); simp only [a]; linarith
  set B := |C| * D.K₀ ^ (-(δ - 2 * a)) * (1 + 1 / a) * (D.c * π) ^ (-a)
  have hB : 0 ≤ B := by positivity
  refine ⟨a, ha, ha4, fun m => B * ‖freqPt D.L m‖ ^ (-a), ?_, ?_⟩
  · have := ((tendsto_rpow_neg_atTop ha).comp
      (tendsto_norm_latticePt_cofinite (d := d) (a := 2 * π / D.L) (by
        have := M.model.design.L_pos; positivity))).const_mul B
    simpa using this
  · filter_upwards [M.model.design.h_tendsto.eventually (gt_mem_nhds one_pos)] with N hN m hm
    obtain ⟨hk0, -⟩ := norm_freq_bounds D M.model.design.L_pos hm
    have hh := M.model.design.h_pos N
    have hR := M.P.R_pos N
    set x := ‖freqPt D.L m‖
    have hx : 0 < x := lt_of_lt_of_le hK hk0
    rw [Real.rpow_zero, one_mul]
    refine (hC N m hm).trans ?_
    -- `|m|^{-δ} ≤ K₀^{-(δ-2a)}|m|^{-2a}`
    have e1 : x ^ (-δ) = x ^ (-(2 * a)) * x ^ (-(δ - 2 * a)) := by
      rw [← Real.rpow_add hx]; ring_nf
    have h1 : x ^ (-(δ - 2 * a)) ≤ D.K₀ ^ (-(δ - 2 * a)) :=
      Real.rpow_le_rpow_of_nonpos hK hk0 (by linarith)
    -- `1 + |log h| ≤ (1 + 1/a)(cπ)^{-a}N^a`
    have hinv : 1 ≤ (D.h N)⁻¹ := one_le_inv₀ hh |>.2 hN.le
    have h2 : 1 + |Real.log (D.h N)| ≤ (1 + 1 / a) * (D.h N)⁻¹ ^ a := by
      have hl : |Real.log (D.h N)| = Real.log (D.h N)⁻¹ := by
        rw [Real.log_inv, abs_of_nonpos (Real.log_nonpos hh.le hN.le)]
      have h3 : Real.log (D.h N)⁻¹ ≤ (D.h N)⁻¹ ^ a / a := Real.log_le_rpow_div (by positivity) ha
      have h4 : 1 ≤ (D.h N)⁻¹ ^ a := Real.one_le_rpow hinv ha.le
      rw [hl, add_mul, one_mul, div_mul_eq_mul_div, one_mul]; linarith
    have e2 : (D.h N)⁻¹ ^ a = (D.c * π) ^ (-a) * (D.R N)⁻¹ ^ ((0 : ℝ) - a) := by
      have hp : (D.c * π) ^ (-a) ≠ 0 := (Real.rpow_pos_of_pos hcπ _).ne'
      rw [zero_sub, M.R_eq, inv_div, Real.div_rpow hh.le hcπ.le, Real.inv_rpow hh.le, Real.rpow_neg hh.le]
      field_simp
    have e3 : x ^ (-(2 * a)) = x ^ (-a) * x ^ (-a) := by rw [← Real.rpow_add hx]; ring_nf
    have hxa : 0 ≤ x ^ (-a) := (Real.rpow_pos_of_pos hx _).le
    rw [abs_of_nonneg (mul_nonneg hB hxa)]
    calc C * x ^ (-δ) * (1 + |Real.log (D.h N)|) ≤ |C| * x ^ (-δ) * (1 + |Real.log (D.h N)|) := by
          gcongr; exact le_abs_self C
      _ ≤ |C| * (x ^ (-(2 * a)) * D.K₀ ^ (-(δ - 2 * a))) * ((1 + 1 / a) * (D.h N)⁻¹ ^ a) := by
          rw [e1]; gcongr
      _ = B * x ^ (-a) * x ^ (-a) * (D.R N)⁻¹ ^ ((0 : ℝ) - a) := by
          rw [e2, e3]; simp only [B]; ring

/-- Scale factors `s_i = (cπ)^{γ_i}`, `s_β = μ_0`. -/
noncomputable def sF (c μ0 : ℝ) (γ : Fin (J + 1) → ℝ) : Fin (J + 2) → ℝ :=
  Fin.snoc (α := fun _ => ℝ) (fun i => (c * π) ^ γ i) μ0

/-- The scaling exponents `α_i = γ_i`, `α_β = 0`. -/
noncomputable def alE (γ : Fin (J + 1) → ℝ) : Fin (J + 2) → ℝ := Fin.snoc (α := fun _ => ℝ) γ 0

/-- The error exponents `a_i = γ_i`, `a_β = a`. -/
noncomputable def aEr (γ : Fin (J + 1) → ℝ) (a : ℝ) : Fin (J + 2) → ℝ := Fin.snoc (α := fun _ => ℝ) γ a

/-- The profiles in `v = k/N`: `F_j(v) = s_jΨ_j(cπ·clamp(v))`. -/
noncomputable def profE (e : Fin (J + 1) → Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (ℓ₀ : Freq d → ℝ)
    (c μ0 : ℝ) (j : Fin (J + 2)) (v : Freq d) : ℝ :=
  sF c μ0 γ j * profS (c * π) (PsiGc e β γ ℓ₀ c j) v

lemma sF_pos (j : Fin (J + 2)) : 0 < sF D.c (μ 0) γ j := by
  have hcπ : 0 < D.c * π := mul_pos M.model.design.c_pos Real.pi_pos
  induction j using Fin.lastCases with
  | last => simp only [sF, Fin.snoc_last]; exact M.model.density.mu0_pos
  | cast i => simp only [sF, Fin.snoc_castSucc]; exact Real.rpow_pos_of_pos hcπ _

/-- **The regressor errors**, uniformly over the extended coordinates. -/
lemma reg_err (Λ : GridLambdaFacts D bF (eF β 0) (ℓ β 0) β μ) :
    ∃ a : ℝ, 0 < a ∧ a ≤ (d : ℝ) / 4 ∧ ∀ j : Fin (J + 2), ∃ η : (Fin d → ℤ) → ℝ, Tendsto η cofinite (𝓝 0) ∧
      ∀ᶠ N in atTop, ∀ m ∈ D.K N,
        |D.aE (D.lamC bF β μ) N m j - (D.R N)⁻¹ ^ alE γ j * profE (eF β) β γ (ℓ β 0) D.c (μ 0) j
          ((D.R N)⁻¹ • freqPt D.L m)| ≤ |η m| * ‖freqPt D.L m‖ ^ (-aEr γ a j) * (D.R N)⁻¹ ^ (alE γ j - aEr γ a j) := by
  obtain ⟨a, ha, ha4, ηl, hηl, hl⟩ := M.exists_lam_err Λ
  obtain ⟨η, hη, hX⟩ := M.P.expansion_of_smoothing M.P.gridWindowFacts M.P.gridJetSmoothing
  have hcπ : 0 < D.c * π := mul_pos M.model.design.c_pos Real.pi_pos
  refine ⟨a, ha, ha4, fun j => ?_⟩
  induction j using Fin.lastCases with
  | last =>
    refine ⟨ηl, hηl, ?_⟩
    filter_upwards [hl] with N hN m hm
    simp only [GridDesign.aE, Fin.snoc_last, alE, aEr, profE, sF]
    rw [profS_of_le (M.norm_R_smul_le hm), M.smul_smul_R, PsiGc_last]
    exact hN m hm
  | cast i =>
    refine ⟨η, hη, ?_⟩
    filter_upwards [hX] with N hN m hm
    simp only [GridDesign.aE, Fin.snoc_castSucc, alE, aEr, profE, sF, sub_self, Real.rpow_zero, mul_one]
    rw [profS_of_le (M.norm_R_smul_le hm), M.smul_smul_R, PsiGc_castSucc]
    have hh := M.model.design.h_pos N
    have hR := M.P.R_pos N
    obtain ⟨hk0, -⟩ := norm_freq_bounds D M.model.design.L_pos hm
    have hx : 0 < ‖freqPt D.L m‖ := lt_of_lt_of_le M.model.design.K0_pos hk0
    have key : (D.R N)⁻¹ ^ γ i * ((D.c * π) ^ γ i * PhiG (eF β) β γ i (D.h N • freqPt D.L m)) =
        ‖freqPt D.L m‖ ^ (-γ i) * gDir (eF β) β γ i (D.h N • freqPt D.L m) := by
      simp only [PhiG]
      rw [norm_smul, Real.norm_of_nonneg hh.le, Real.mul_rpow hh.le hx.le, M.R_eq, inv_div,
        Real.div_rpow hh.le hcπ.le, Real.rpow_neg hh.le]
      have : (D.c * π) ^ γ i ≠ 0 := (Real.rpow_pos_of_pos hcπ _).ne'
      have : D.h N ^ γ i ≠ 0 := (Real.rpow_pos_of_pos hh _).ne'
      field_simp
    rw [key]
    exact hN m hm i

lemma PhiG_neg (i : Fin (J + 1)) (u : Freq d) : PhiG (eF β) β γ i (-u) = PhiG (eF β) β γ i u := by
  simp only [PhiG, norm_neg, gDir_neg M.model.basis.e_even]

lemma PsiGc_neg (j : Fin (J + 2)) (u : Freq d) :
    PsiGc (eF β) β γ (ℓ β 0) D.c j (-u) = PsiGc (eF β) β γ (ℓ β 0) D.c j u := by
  induction j using Fin.lastCases with
  | last => rw [PsiGc_last]; exact phiBetaC_neg (M.model.basis.e_even 0) (M.assD.ell_even β M.assD.mem 0) _ _ _
  | cast i => rw [PsiGc_castSucc]; exact M.PhiG_neg i u

/-- The profiles `Ψ_j` on `{0 < |u| ≤ cπ}`: continuity and the power bound with exponent `a_j`. -/
lemma psi_props {a : ℝ} (ha : 0 < a) (j : Fin (J + 2)) (hj : ¬ bdE (d := d) γ j) :
    ∃ A ≥ 0, ContinuousOn (PsiGc (eF β) β γ (ℓ β 0) D.c j) (puncBall d (D.c * π)) ∧
      ∀ u ∈ puncBall d (D.c * π), |PsiGc (eF β) β γ (ℓ β 0) D.c j u| ≤ A * ‖u‖ ^ (-aEr γ a j) := by
  induction j using Fin.lastCases with
  | last =>
    obtain ⟨A, hA0, hA⟩ := M.lcHyp.phiBetaC_bound ha
    refine ⟨A, hA0, ?_, fun u hu => ?_⟩
    · rw [PsiGc_last]; exact M.lcHyp.continuousOn_phiBetaC
    · rw [PsiGc_last]; simpa [aEr] using hA u hu
  | cast i =>
    obtain ⟨C, hC0, hC⟩ := M.P.gcHyp.gDir_bdd i
    refine ⟨C, hC0, ?_, fun u hu => ?_⟩
    · rw [PsiGc_castSucc]; exact M.P.gcHyp.continuousOn_Phi i
    · rw [PsiGc_castSucc, PhiG, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), mul_comm]
      simp only [aEr, Fin.snoc_castSucc]
      exact mul_le_mul_of_nonneg_right (hC u hu) (Real.rpow_nonneg (norm_nonneg _) _)

lemma aEr_bounds {a : ℝ} (ha : 0 < a) (ha4 : a ≤ (d : ℝ) / 4) (j : Fin (J + 2)) (hj : ¬ bdE (d := d) γ j) :
    0 ≤ aEr γ a j ∧ aEr γ a j < (d : ℝ) / 2 := by
  have hd : (0 : ℝ) < d := by exact_mod_cast M.model.d_pos
  induction j using Fin.lastCases with
  | last => simp only [aEr, Fin.snoc_last]; exact ⟨ha.le, by linarith⟩
  | cast i =>
    rw [bdE_castSucc] at hj
    simp only [aEr, Fin.snoc_castSucc]
    exact ⟨M.P.gamma_nonneg i, lt_of_le_of_ne (M.model.gamma_le i) hj⟩

/-- The profiles `F_j` on `{0 < |v| ≤ 2}`. -/
lemma prof_props {a : ℝ} (ha : 0 < a) (j : Fin (J + 2)) (hj : ¬ bdE (d := d) γ j) :
    ∃ A ≥ 0, ContinuousOn (profE (eF β) β γ (ℓ β 0) D.c (μ 0) j) (closedBall 0 2 \ {0}) ∧
      (∀ v ∈ closedBall (0 : Freq d) 2 \ {0}, |profE (eF β) β γ (ℓ β 0) D.c (μ 0) j v| ≤ A * ‖v‖ ^ (-aEr γ a j)) ∧
      ∀ v, profE (eF β) β γ (ℓ β 0) D.c (μ 0) j (-v) = profE (eF β) β γ (ℓ β 0) D.c (μ 0) j v := by
  obtain ⟨A, hA0, hc, hb⟩ := M.psi_props ha j hj
  have hcπ : 0 < D.c * π := mul_pos M.model.design.c_pos Real.pi_pos
  have ha0 : 0 ≤ aEr γ a j := by
    induction j using Fin.lastCases with
    | last => simp only [aEr, Fin.snoc_last]; exact ha.le
    | cast i => simp only [aEr, Fin.snoc_castSucc]; exact M.P.gamma_nonneg i
  obtain ⟨hpc, hpb⟩ := profS_props hcπ hA0 ha0 hc hb
  have hs := M.sF_pos j
  refine ⟨sF D.c (μ 0) γ j * (A * (D.c * π) ^ (-aEr γ a j) * 2 ^ aEr γ a j), by positivity,
    continuousOn_const.mul hpc, fun v hv => ?_, fun v => ?_⟩
  · rw [profE, abs_mul, abs_of_pos hs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hpb v hv) hs.le
  · simp only [profE, profS_neg (M.PsiGc_neg j)]

/-- **Riemann sums for the extended Gram entries**. -/
theorem cross (Λ : GridLambdaFacts D bF (eF β 0) (ℓ β 0) β μ) :
    ∀ x y : Fin (J + 2), ¬ bdE (d := d) γ x → ¬ bdE (d := d) γ y →
      Tendsto (fun N => (D.R N)⁻¹ ^ ((d : ℝ) - (alE γ x + alE γ y)) * gramOn (D.K N) (D.aE (D.lamC bF β μ) N) x y)
        atTop (𝓝 ((D.L / (2 * π)) ^ d * (∫ v in closedBall (0 : Freq d) 1,
          profE (eF β) β γ (ℓ β 0) D.c (μ 0) x v * profE (eF β) β γ (ℓ β 0) D.c (μ 0) y v) / 2)) := by
  obtain ⟨a, ha, ha4, hE⟩ := M.reg_err Λ
  intro x y hx hy
  obtain ⟨Ax, hAx, hcx, hbx, hex⟩ := M.prof_props ha x hx
  obtain ⟨Ay, hAy, hcy, hby, hey⟩ := M.prof_props ha y hy
  obtain ⟨ηx, hηx, hgx⟩ := hE x
  obtain ⟨ηy, hηy, hgy⟩ := hE y
  obtain ⟨hx0, hx1⟩ := M.aEr_bounds ha ha4 x hx
  obtain ⟨hy0, hy1⟩ := M.aEr_bounds ha ha4 y hy
  have h := cross_tendsto_ev M.model.d_pos M.model.design.L_pos M.model.design.K0_pos M.P.R_pos M.P.R_tendsto
    (g₁ := fun N m => D.aE (D.lamC bF β μ) N m x) (g₂ := fun N m => D.aE (D.lamC bF β μ) N m y)
    hAx hAy hx0 hy0 (by linarith) hcx hcy hbx hby hex hey hηx hηy hgx hgy
  refine h.congr fun N => ?_
  rw [gramOn_apply', D.K_eq_R]

/-- `∫_{|v| ≤ 1} F_xF_y = s_xs_y (cπ)^{-d} ∫_{|u| ≤ cπ} Ψ_xΨ_y`. -/
lemma int_profE (x y : Fin (J + 2)) :
    ∫ v in closedBall (0 : Freq d) 1, profE (eF β) β γ (ℓ β 0) D.c (μ 0) x v * profE (eF β) β γ (ℓ β 0) D.c (μ 0) y v =
      sF D.c (μ 0) γ x * sF D.c (μ 0) γ y * (((D.c * π) ^ d)⁻¹ * ∫ u in closedBall (0 : Freq d) (D.c * π),
        PsiGc (eF β) β γ (ℓ β 0) D.c x u * PsiGc (eF β) β γ (ℓ β 0) D.c y u) := by
  have hcπ : 0 < D.c * π := mul_pos M.model.design.c_pos Real.pi_pos
  rw [setIntegral_congr_fun measurableSet_closedBall (g := fun v => sF D.c (μ 0) γ x * sF D.c (μ 0) γ y *
    (PsiGc (eF β) β γ (ℓ β 0) D.c x ((D.c * π) • v) * PsiGc (eF β) β γ (ℓ β 0) D.c y ((D.c * π) • v))),
    integral_const_mul, setIntegral_closedBall_comp_smul hcπ
      (fun u => PsiGc (eF β) β γ (ℓ β 0) D.c x u * PsiGc (eF β) β γ (ℓ β 0) D.c y u)]
  intro v hv
  have hv' : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.1 hv
  simp only [profE, profS_of_le hv']
  ring

lemma int_sq_pos (j : Fin (J + 2)) (hj : ¬ bdE (d := d) γ j) :
    0 < ∫ u in closedBall (0 : Freq d) (D.c * π), PsiGc (eF β) β γ (ℓ β 0) D.c j u ^ 2 := by
  classical
  have hpos := M.gridGe_posDef.diag_pos (i := j)
  have hnn : 0 ≤ ∫ u in closedBall (0 : Freq d) (D.c * π), PsiGc (eF β) β γ (ℓ β 0) D.c j u ^ 2 :=
    integral_nonneg fun u => sq_nonneg _
  refine lt_of_le_of_ne hnn fun h0 => ?_
  have hG : gridGe (eF β) β γ (ℓ β 0) D.c j j = 0 := by
    simp only [gridGe, Matrix.of_apply, hj, or_self, ite_false]
    have : (fun u => PsiGc (eF β) β γ (ℓ β 0) D.c j u * PsiGc (eF β) β γ (ℓ β 0) D.c j u) =
        fun u => PsiGc (eF β) β γ (ℓ β 0) D.c j u ^ 2 := funext fun u => (sq _).symm
    rw [this, ← h0, zero_div]
  rw [hG] at hpos; exact lt_irrefl _ hpos

/-- **The non-boundary entries** of `H̃^e_N` converge to those of `G_{e,c}`. -/
theorem entry_interior (Λ : GridLambdaFacts D bF (eF β 0) (ℓ β 0) β μ) {x y : Fin (J + 2)}
    (hx : ¬ bdE (d := d) γ x) (hy : ¬ bdE (d := d) γ y) :
    Tendsto (fun N => normGram (D.K N) (D.aE (D.lamC bF β μ) N) x y) atTop
      (𝓝 (gridGe (eF β) β γ (ℓ β 0) D.c x y)) := by
  classical
  have hcπ : 0 < D.c * π := mul_pos M.model.design.c_pos Real.pi_pos
  have hL := M.model.design.L_pos
  set ρ := ((D.c * π) ^ d)⁻¹
  set κ := (D.L / (2 * π)) ^ d * ρ / 2
  have hκ : 0 < κ := by positivity
  set I : Fin (J + 2) → Fin (J + 2) → ℝ := fun x y => ∫ u in closedBall (0 : Freq d) (D.c * π),
    PsiGc (eF β) β γ (ℓ β 0) D.c x u * PsiGc (eF β) β γ (ℓ β 0) D.c y u
  have hc : ∀ x y, (D.L / (2 * π)) ^ d * (∫ v in closedBall (0 : Freq d) 1,
      profE (eF β) β γ (ℓ β 0) D.c (μ 0) x v * profE (eF β) β γ (ℓ β 0) D.c (μ 0) y v) / 2 =
      κ * (sF D.c (μ 0) γ x * sF D.c (μ 0) γ y * I x y) := by
    intro x y; rw [M.int_profE x y]; simp only [κ, I]; ring
  have hIsq : ∀ x, I x x = ∫ u in closedBall (0 : Freq d) (D.c * π), PsiGc (eF β) β γ (ℓ β 0) D.c x u ^ 2 := by
    intro x; simp only [I, sq]
  have hIpos : ∀ x, ¬ bdE (d := d) γ x → 0 < I x x := fun x hx => by rw [hIsq]; exact M.int_sq_pos x hx
  have h12 := M.cross Λ x y hx hy
  have h11 := M.cross Λ x x hx hx
  have h22 := M.cross Λ y y hy hy
  rw [hc] at h12 h11 h22
  have hR : ∀ N, 0 < (D.R N)⁻¹ := fun N => inv_pos.2 (M.P.R_pos N)
  have hlim := ratio_tendsto hR h12 h11 h22 (by have := M.sF_pos x; have := hIpos x hx; positivity)
    (by have := M.sF_pos y; have := hIpos y hy; positivity)
    (fun N => by rw [gramOn_apply_diag]; exact Finset.sum_nonneg fun k _ => sq_nonneg _)
  rw [ratio_alg hκ (M.sF_pos x) (M.sF_pos y) (hIpos x hx).le (hIpos y hy).le] at hlim
  have hG : gridGe (eF β) β γ (ℓ β 0) D.c x y = I x y / √(I x x * I y y) := by
    simp only [gridGe, Matrix.of_apply, hx, hy, or_self, ite_false, hIsq]; rfl
  rw [hG]
  refine hlim.congr fun N => ?_
  rw [normGram_apply', gramOn_apply_diag, gramOn_apply_diag]

lemma normGram_cs (lam : ℕ → (Fin d → ℤ) → ℝ) (N : ℕ) (i j : Fin (J + 1)) :
    normGram (D.K N) (D.aE lam N) i.castSucc j.castSucc = normGram (D.K N) (D.a N) i j := by
  simp only [normGram_apply', gramOn_apply', gramDiag, GridDesign.aE, Fin.snoc_castSucc]

lemma gramDiag_last (lam : ℕ → (Fin d → ℤ) → ℝ) (N : ℕ) :
    gramDiag (D.K N) (D.aE lam N) (Fin.last _) = ∑ k ∈ D.K N, lam N k ^ 2 := by
  simp only [gramDiag, GridDesign.aE, Fin.snoc_last]

/-- On the `a`-block, `G_{e,c}` is `G_c`. -/
lemma gridGe_cs (i j : Fin (J + 1)) :
    gridGe (eF β) β γ (ℓ β 0) D.c i.castSucc j.castSucc = gridGc (eF β) β γ D.c i j := by
  classical
  have hd := M.model.d_pos
  have hprod : ∀ i j, ∫ u in closedBall (0 : Freq d) (D.c * π), PhiG (eF β) β γ i u * PhiG (eF β) β γ j u =
      ∫ u in closedBall (0 : Freq d) (D.c * π), ‖u‖ ^ (-(γ i + γ j)) * gDir (eF β) β γ i u * gDir (eF β) β γ j u := by
    intro i j
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (ae_ne_zero_freq hd)] with u hu
    have hu0 : 0 < ‖u‖ := norm_pos_iff.2 hu
    simp only [PhiG]
    rw [neg_add, Real.rpow_add hu0]; ring
  have hsq : ∀ i, ∫ u in closedBall (0 : Freq d) (D.c * π), PhiG (eF β) β γ i u ^ 2 =
      ∫ u in closedBall (0 : Freq d) (D.c * π), ‖u‖ ^ (-(2 * γ i)) * gDir (eF β) β γ i u ^ 2 := by
    intro i
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (ae_ne_zero_freq hd)] with u hu
    have hu0 : 0 < ‖u‖ := norm_pos_iff.2 hu
    simp only [PhiG]
    rw [show -(2 * γ i) = -γ i + -γ i by ring, Real.rpow_add hu0]; ring
  simp only [gridGe, gridGc, Matrix.of_apply, bdE_castSucc, PsiGc_castSucc, Fin.castSucc_inj, hprod, hsq]

lemma sum_rpow_le {s : ℝ} (hs0 : 0 ≤ s) (hs : s < d) : ∃ B ≥ 0, ∀ N,
    ∑ k ∈ D.K N, ‖freqPt D.L k‖ ^ (-s) ≤ B * D.R N ^ ((d : ℝ) - s) := by
  obtain ⟨C, hC0, hC⟩ := lattice_rpow_sum_le (d := d) hs0 hs
  have hL := M.model.design.L_pos
  have hδ : 0 < 2 * π / D.L := by positivity
  refine ⟨((2 * π / D.L) ^ d)⁻¹ * C, by positivity, fun N => ?_⟩
  have h := hC (2 * π / D.L) hδ (D.R N) (M.P.R_pos N).le (D.K N) fun m hm => by
    obtain ⟨hk0, hk1⟩ := norm_freq_bounds D hL hm
    refine ⟨fun h0 => ?_, hk1⟩
    subst h0
    have : ‖freqPt D.L (0 : Fin d → ℤ)‖ = 0 := by
      rw [show freqPt D.L (0 : Fin d → ℤ) = 0 by ext i; simp [freqPt], norm_zero]
    linarith [M.model.design.K0_pos]
  have hp : 0 < (2 * π / D.L) ^ d := by positivity
  rw [mul_assoc, le_inv_mul_iff₀ hp]; exact h

/-- `∑_k |k|^{-d/2}{1 + |log(|k|/N)|} = O(N^{d/2})`. -/
lemma sum_bd_logEnv : ∃ B ≥ 0, ∀ N,
    ∑ k ∈ D.K N, ‖freqPt D.L k‖ ^ (-((d : ℝ) / 2)) * D.logEnv N k ≤ B * √(D.R N ^ d) := by
  have hd : (0 : ℝ) < d := by exact_mod_cast M.model.d_pos
  obtain ⟨B₁, hB₁, h₁⟩ := M.sum_rpow_le (s := (d : ℝ) / 2) (by positivity) (by linarith)
  obtain ⟨B₂, hB₂, h₂⟩ := M.sum_rpow_le (s := 3 * (d : ℝ) / 4) (by positivity) (by linarith)
  refine ⟨B₁ + 4 / d * B₂, by positivity, fun N => ?_⟩
  have hR := M.P.R_pos N
  have hsq : √(D.R N ^ d) = D.R N ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hR.le]; ring_nf
  have hpt : ∀ k ∈ D.K N, ‖freqPt D.L k‖ ^ (-((d : ℝ) / 2)) * D.logEnv N k ≤
      ‖freqPt D.L k‖ ^ (-((d : ℝ) / 2)) + 4 / d * (D.R N ^ ((d : ℝ) / 4) * ‖freqPt D.L k‖ ^ (-(3 * (d : ℝ) / 4))) := by
    intro k hk
    obtain ⟨hk0, hk1⟩ := norm_freq_bounds D M.model.design.L_pos hk
    set x := ‖freqPt D.L k‖
    have hx : 0 < x := lt_of_lt_of_le M.model.design.K0_pos hk0
    have hxR : x ≤ D.R N := hk1
    have hl : |Real.log (x / D.R N)| = Real.log (D.R N / x) := by
      rw [abs_of_nonpos (Real.log_nonpos (by positivity) ((div_le_one hR).2 hxR)), ← Real.log_inv, inv_div]
    have hlog : Real.log (D.R N / x) ≤ (D.R N / x) ^ ((d : ℝ) / 4) / ((d : ℝ) / 4) :=
      Real.log_le_rpow_div (by positivity) (by positivity)
    have e : (D.R N / x) ^ ((d : ℝ) / 4) * x ^ (-((d : ℝ) / 2)) = D.R N ^ ((d : ℝ) / 4) * x ^ (-(3 * (d : ℝ) / 4)) := by
      rw [Real.div_rpow hR.le hx.le, div_mul_eq_mul_div, div_eq_mul_inv, mul_assoc, ← Real.rpow_neg hx.le,
        ← Real.rpow_add hx]; ring_nf
    have hxp : 0 < x ^ (-((d : ℝ) / 2)) := Real.rpow_pos_of_pos hx _
    unfold GridDesign.logEnv
    rw [hl, mul_add, mul_one]
    refine add_le_add le_rfl ?_
    calc x ^ (-((d : ℝ) / 2)) * Real.log (D.R N / x) ≤ x ^ (-((d : ℝ) / 2)) *
          ((D.R N / x) ^ ((d : ℝ) / 4) / ((d : ℝ) / 4)) := mul_le_mul_of_nonneg_left hlog hxp.le
      _ = 4 / d * ((D.R N / x) ^ ((d : ℝ) / 4) * x ^ (-((d : ℝ) / 2))) := by field_simp
      _ = _ := by rw [e]
  calc ∑ k ∈ D.K N, ‖freqPt D.L k‖ ^ (-((d : ℝ) / 2)) * D.logEnv N k
      ≤ ∑ k ∈ D.K N, (‖freqPt D.L k‖ ^ (-((d : ℝ) / 2)) +
          4 / d * (D.R N ^ ((d : ℝ) / 4) * ‖freqPt D.L k‖ ^ (-(3 * (d : ℝ) / 4)))) := Finset.sum_le_sum hpt
    _ = ∑ k ∈ D.K N, ‖freqPt D.L k‖ ^ (-((d : ℝ) / 2)) +
          4 / d * D.R N ^ ((d : ℝ) / 4) * ∑ k ∈ D.K N, ‖freqPt D.L k‖ ^ (-(3 * (d : ℝ) / 4)) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun k _ => by ring
    _ ≤ B₁ * D.R N ^ ((d : ℝ) - (d : ℝ) / 2) +
          4 / d * D.R N ^ ((d : ℝ) / 4) * (B₂ * D.R N ^ ((d : ℝ) - 3 * (d : ℝ) / 4)) := by
        gcongr
        · exact h₁ N
        · exact h₂ N
    _ = (B₁ + 4 / d * B₂) * √(D.R N ^ d) := by
        rw [hsq, show (d : ℝ) - (d : ℝ) / 2 = (d : ℝ) / 2 by ring,
          show (d : ℝ) - 3 * (d : ℝ) / 4 = (d : ℝ) / 4 by ring]
        have : D.R N ^ ((d : ℝ) / 4) * D.R N ^ ((d : ℝ) / 4) = D.R N ^ ((d : ℝ) / 2) := by
          rw [← Real.rpow_add hR]; ring_nf
        linear_combination (4 / d * B₂) * this

/-- `D^e_{N,ββ} = ∑_kλ^h_N(k)² ≥ cN^d` (from the Riemann sum of `F_β²`). -/
theorem diag_lower (Λ : GridLambdaFacts D bF (eF β 0) (ℓ β 0) β μ) :
    ∃ c > 0, ∀ᶠ N in atTop, c * D.R N ^ d ≤ ∑ k ∈ D.K N, D.lamC bF β μ N k ^ 2 := by
  have hb : ¬ bdE (d := d) γ (Fin.last (J + 1)) := bdE_last γ
  have h := M.cross Λ _ _ hb hb
  rw [M.int_profE] at h
  have hI := M.int_sq_pos _ hb
  have hs := M.sF_pos (Fin.last (J + 1))
  have hcπ : 0 < D.c * π := mul_pos M.model.design.c_pos Real.pi_pos
  have hL := M.model.design.L_pos
  set I := ∫ u in closedBall (0 : Freq d) (D.c * π),
    PsiGc (eF β) β γ (ℓ β 0) D.c (Fin.last (J + 1)) u * PsiGc (eF β) β γ (ℓ β 0) D.c (Fin.last (J + 1)) u
  have hI' : 0 < I := by
    have : I = ∫ u in closedBall (0 : Freq d) (D.c * π), PsiGc (eF β) β γ (ℓ β 0) D.c (Fin.last (J + 1)) u ^ 2 := by
      simp only [I, sq]
    rw [this]; exact hI
  set c₀ := (D.L / (2 * π)) ^ d * (sF D.c (μ 0) γ (Fin.last (J + 1)) * sF D.c (μ 0) γ (Fin.last (J + 1)) *
    (((D.c * π) ^ d)⁻¹ * I)) / 2
  have hc₀ : 0 < c₀ := by positivity
  refine ⟨c₀ / 2, by positivity, ?_⟩
  filter_upwards [h.eventually (lt_mem_nhds (half_lt_self hc₀))] with N hN
  have hR := M.P.R_pos N
  simp only [alE, Fin.snoc_last, add_zero, sub_zero] at hN
  rw [gramOn_apply_diag, M.gramDiag_last] at hN
  rw [Real.rpow_natCast, inv_pow] at hN
  have hRd : 0 < D.R N ^ d := pow_pos hR d
  rw [inv_mul_eq_div, lt_div_iff₀ hRd] at hN
  exact hN.le

/-- **A boundary coordinate decouples from `λ^h_N`**: `(H̃^e_N)_{Jβ} → 0` when `γ_J = d/2`. -/
theorem offdiag_bd_last (Λ : GridLambdaFacts D bF (eF β 0) (ℓ β 0) β μ) {i : Fin (J + 1)}
    (hi : γ i = (d : ℝ) / 2) :
    Tendsto (fun N => normGram (D.K N) (D.aE (D.lamC bF β μ) N) i.castSucc (Fin.last _)) atTop (𝓝 0) := by
  have W := M.P.gridWindowFacts
  have X := M.P.expansion_of_smoothing W M.P.gridJetSmoothing
  obtain ⟨C₁, hC₁⟩ := M.P.C1_of_window W
  obtain ⟨Ce, hCe⟩ := M.env Λ
  obtain ⟨B, hB0, hB⟩ := M.sum_bd_logEnv
  obtain ⟨c₁, hc₁, hD₁⟩ := M.P.diag_rate_of_expansion W X i
  obtain ⟨c₂, hc₂, hD₂⟩ := M.diag_lower Λ
  have hnot : ¬ γ i < (d : ℝ) / 2 := by rw [hi]; exact lt_irrefl _
  simp only [hnot, ite_false] at hD₁
  set K₁ := |C₁| * |Ce| * B / √(c₁ * c₂)
  have hlim : Tendsto (fun N => K₁ / √(Real.log (1 / D.h N))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp M.P.log_inv_h_tendsto)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hD₁, hD₂, M.P.log_inv_h_tendsto.eventually_gt_atTop 0] with N h1 h2 hlog
  have hR := M.P.R_pos N
  have hRd : 0 < D.R N ^ d := pow_pos hR d
  have hDi : 0 < gramDiag (D.K N) (D.a N) i := lt_of_lt_of_le (mul_pos hc₁ hlog) h1
  have hDβ : 0 < ∑ k ∈ D.K N, D.lamC bF β μ N k ^ 2 := lt_of_lt_of_le (mul_pos hc₂ hRd) h2
  rw [normGram_apply', Real.norm_eq_abs, abs_div, gramOn_apply', M.gramDiag_last]
  have hcs : gramDiag (D.K N) (D.aE (D.lamC bF β μ) N) i.castSucc = gramDiag (D.K N) (D.a N) i := by
    simp only [gramDiag, GridDesign.aE, Fin.snoc_castSucc]
  rw [hcs]
  simp only [GridDesign.aE, Fin.snoc_castSucc, Fin.snoc_last]
  have hnum : |∑ k ∈ D.K N, D.a N k i * D.lamC bF β μ N k| ≤ |C₁| * |Ce| * (B * √(D.R N ^ d)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k ∈ D.K N, |D.a N k i * D.lamC bF β μ N k|
        ≤ ∑ k ∈ D.K N, |C₁| * |Ce| * (‖freqPt D.L k‖ ^ (-((d : ℝ) / 2)) * D.logEnv N k) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [abs_mul]
          have ha := (hC₁ N k hk i).trans (mul_le_mul_of_nonneg_right (le_abs_self C₁)
            (Real.rpow_nonneg (norm_nonneg _) _))
          have hl := (hCe N k hk).trans (mul_le_mul_of_nonneg_right (le_abs_self Ce)
            (by unfold GridDesign.logEnv; positivity))
          rw [hi] at ha
          calc |D.a N k i| * |D.lamC bF β μ N k| ≤ (|C₁| * ‖freqPt D.L k‖ ^ (-((d : ℝ) / 2))) *
              (|Ce| * D.logEnv N k) := mul_le_mul ha hl (abs_nonneg _) (by positivity)
            _ = _ := by ring
      _ = |C₁| * |Ce| * ∑ k ∈ D.K N, ‖freqPt D.L k‖ ^ (-((d : ℝ) / 2)) * D.logEnv N k := by
          rw [Finset.mul_sum]
      _ ≤ |C₁| * |Ce| * (B * √(D.R N ^ d)) := mul_le_mul_of_nonneg_left (hB N) (by positivity)
  have hden : √(c₁ * c₂) * √(Real.log (1 / D.h N)) * √(D.R N ^ d) ≤
      √(gramDiag (D.K N) (D.a N) i) * √(∑ k ∈ D.K N, D.lamC bF β μ N k ^ 2) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    calc c₁ * c₂ * Real.log (1 / D.h N) * D.R N ^ d = (c₁ * Real.log (1 / D.h N)) * (c₂ * D.R N ^ d) := by ring
      _ ≤ _ := mul_le_mul h1 h2 (by positivity) hDi.le
  have hS : 0 < √(D.R N ^ d) := Real.sqrt_pos.2 hRd
  have hc : 0 < √(c₁ * c₂) := Real.sqrt_pos.2 (by positivity)
  have hl : 0 < √(Real.log (1 / D.h N)) := Real.sqrt_pos.2 hlog
  rw [abs_of_pos (mul_pos (Real.sqrt_pos.2 hDi) (Real.sqrt_pos.2 hDβ)), div_le_div_iff₀
    (mul_pos (Real.sqrt_pos.2 hDi) (Real.sqrt_pos.2 hDβ)) hl]
  calc |∑ k ∈ D.K N, D.a N k i * D.lamC bF β μ N k| * √(Real.log (1 / D.h N))
      ≤ |C₁| * |Ce| * (B * √(D.R N ^ d)) * √(Real.log (1 / D.h N)) := mul_le_mul_of_nonneg_right hnum hl.le
    _ = K₁ * (√(c₁ * c₂) * √(Real.log (1 / D.h N)) * √(D.R N ^ d)) := by
        simp only [K₁]; field_simp
    _ ≤ K₁ * (√(gramDiag (D.K N) (D.a N) i) * √(∑ k ∈ D.K N, D.lamC bF β μ N k ^ 2)) :=
        mul_le_mul_of_nonneg_left hden (by positivity)

lemma gridGe_bd_last {i : Fin (J + 1)} (hi : γ i = (d : ℝ) / 2) :
    gridGe (eF β) β γ (ℓ β 0) D.c i.castSucc (Fin.last _) = 0 ∧
      gridGe (eF β) β γ (ℓ β 0) D.c (Fin.last _) i.castSucc = 0 := by
  classical
  have hb : bdE (d := d) γ i.castSucc := (bdE_castSucc γ i).2 hi
  have hne : i.castSucc ≠ Fin.last (J + 1) := Fin.castSucc_ne_last i
  simp only [gridGe, Matrix.of_apply, hb, true_or, or_true, ite_true, hne, hne.symm, ite_false, and_self]

/-- **The Gram limit**: `H̃^e_N → G_{e,c}`. -/
theorem normGram_tendsto (Λ : GridLambdaFacts D bF (eF β 0) (ℓ β 0) β μ) :
    Tendsto (fun N => normGram (D.K N) (D.aE (D.lamC bF β μ) N)) atTop (𝓝 (gridGe (eF β) β γ (ℓ β 0) D.c)) := by
  have W := M.P.gridWindowFacts
  have X := M.P.expansion_of_smoothing W M.P.gridJetSmoothing
  have hA := M.P.normGram_tendsto_of_expansion W X
  refine tendsto_pi_nhds.2 fun x => tendsto_pi_nhds.2 fun y => ?_
  induction x using Fin.lastCases with
  | last =>
    induction y using Fin.lastCases with
    | last => exact M.entry_interior Λ (bdE_last γ) (bdE_last γ)
    | cast j =>
      by_cases hj : γ j = (d : ℝ) / 2
      · rw [(M.gridGe_bd_last hj).2]
        exact (M.offdiag_bd_last Λ hj).congr fun N => M.P.normGram_symm _ _ _ _
      · exact M.entry_interior Λ (bdE_last γ) (by rwa [bdE_castSucc])
  | cast i =>
    induction y using Fin.lastCases with
    | last =>
      by_cases hi : γ i = (d : ℝ) / 2
      · rw [(M.gridGe_bd_last hi).1]; exact M.offdiag_bd_last Λ hi
      · exact M.entry_interior Λ (by rwa [bdE_castSucc]) (bdE_last γ)
    | cast j =>
      rw [M.gridGe_cs]
      exact (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hA i) j).congr fun N => (M.normGram_cs _ N i j).symm

/-- **The field `lam` of `GridBInputs`** (Lemma `lem:gridlambda` with the Gram limit and `G_{e,c} ≻ 0`), from the
model and the hypothesis `GridLambdaFacts`. -/
theorem gridExtRegressorCore (Λ : GridLambdaFacts D bF (eF β 0) (ℓ β 0) β μ) :
    GridExtRegressorCore D (D.lamC bF β μ) (gridGe (eF β) β γ (ℓ β 0) D.c) where
  env := M.env Λ
  grad := M.grad Λ
  diag_lower := M.diag_lower Λ
  normGram_tendsto := M.normGram_tendsto Λ
  posDef := M.gridGe_posDef

end GridModelD

end Microergodic
