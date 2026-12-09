import Mathlib
import Microergodic.Grid.QuadFormBounds

/-!
# (C1) and (C3) on the grid from the window facts
(paper: Section `app:grid`, "Regressors and remainder": "`|a^h_j(k)| ≤ C|k|^{-γ_j}`" and
"`ϱ^h_k = v^h_{R̃}(k)/B^h_0(k) = O(|k|^{-γ_{J+1}})`, by Lemma `lem:alias` with `s = 2β+γ_{J+1}`, together with
Lemma `lem:peetre` on `Q_k'` and item 2 off `Q_k'`")

* `AssC.abs_b_le_gamma`: Assumption `ass:C` (unit upper triangular `T`, `γ` increasing, `γ_j ≤ γ_{J+1}`) gives
  `|b_j(ω)| ≤ K(1+|ω|)^{-2β-γ_j}`; `AssAB.abs_rem_le`: `|R̃(ω)| ≤ K(1+|ω|)^{-2β-γ_{J+1}}`.
* `GridModelPaper.C1_of_window`, `GridModelPaper.C3_of_window`: the fields `C1`, `C3` of `GridAnalyticInputs`
  from `GridWindowFacts` (discrete-taper decay and the lower bound `B^h_0(k) ≥ c|k|^{-2β}`).
-/

open MeasureTheory Filter GaussianLean Metric
open scoped Real Topology

namespace Microergodic

variable {d J : ℕ}

/-- `|g| ≤ M` and `|g(ω)| ≤ C|ω|^{-s}` on `|ω| ≥ 1` give `|g| ≤ K(1+|ω|)^{-s}`. -/
lemma abs_le_bracket_of_tail {g : Freq d → ℝ} {s M C : ℝ} (hs : 0 ≤ s) (hM : ∀ ω, |g ω| ≤ M)
    (hR : ∀ ω : Freq d, 1 ≤ ‖ω‖ → |g ω| ≤ C * ‖ω‖ ^ (-s)) :
    ∃ K, ∀ ω, |g ω| ≤ K * (1 + ‖ω‖) ^ (-s) := by
  have e : 2 * (s / 2) = s := by ring
  have := abs_le_bracket_of_expansion (P := fun _ => (0 : ℝ)) (β := s / 2) (γR := 0) (A := 0)
    (by linarith) le_rfl hM (fun ω _ => by simp) (fun ω h => by
      simpa [e] using hR ω h)
  exact ⟨_, fun ω => by simpa [e] using this ω⟩

namespace AssC

variable {b e : Fin (J + 1) → Freq d → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}

/-- `|b_j(ω)| ≤ K(1+|ω|)^{-2β-γ_j}`. -/
theorem abs_b_le_gamma (H : AssC b e β γ γR) (hβ : 0 ≤ β) (hγ : ∀ i, 0 ≤ γ i) (hmono : Monotone γ)
    (hγR : ∀ j, γ j ≤ γR) (j : Fin (J + 1)) :
    ∃ K, ∀ ω, |b j ω| ≤ K * (1 + ‖ω‖) ^ (-(2 * β + γ j)) := by
  obtain ⟨M, hM⟩ := H.bdd
  obtain ⟨T, C, -, hT0, hexp⟩ := H.expansion
  have hEb : ∃ E, ∀ i, ∀ y ∈ sphere (0 : Freq d) 1, |e i y| ≤ E := by
    choose E hE using fun i => (isCompact_sphere (0 : Freq d) 1).exists_bound_of_continuousOn (H.e_cont i)
    exact ⟨∑ i, |E i|, fun i y hy => by
      have := hE i y hy
      rw [Real.norm_eq_abs] at this
      exact this.trans ((le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (E i))
        (Finset.mem_univ i)))⟩
  obtain ⟨E, hE⟩ := hEb
  refine abs_le_bracket_of_tail (by linarith [hγ j]) (hM j) (C := (∑ i, |T j i| * |E|) + |C|)
    (fun ω h => ?_)
  have h0 : 0 < ‖ω‖ := by linarith
  have hsph := normalize_mem_sphere (norm_pos_iff.1 h0)
  have hpw : 0 ≤ ‖ω‖ ^ (-(2 * β + γ j)) := Real.rpow_nonneg h0.le _
  have hR := hexp j 0 (by norm_num) ω h
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hR
  simp only [CharP.cast_eq_zero, sub_zero] at hR
  have hR' : |b j ω - ∑ i, T j i * jetTerm (e i) (2 * β + γ i) ω| ≤ |C| * ‖ω‖ ^ (-(2 * β + γ j)) := by
    refine hR.trans ?_
    refine mul_le_mul (le_abs_self _) (Real.rpow_le_rpow_of_exponent_le h ?_)
      (Real.rpow_nonneg h0.le _) (abs_nonneg _)
    linarith [hγR j]
  have hP : |∑ i, T j i * jetTerm (e i) (2 * β + γ i) ω| ≤
      (∑ i, |T j i| * |E|) * ‖ω‖ ^ (-(2 * β + γ j)) := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rcases lt_or_ge i j with hij | hij
    · rw [hT0 i j hij]; simp only [zero_mul, abs_zero, abs_zero]; positivity
    · rw [jetTerm, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg h0.le _), mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul ((hE i _ hsph).trans (le_abs_self _))
        (Real.rpow_le_rpow_of_exponent_le h (by linarith [hmono hij])) (Real.rpow_nonneg h0.le _)
        (abs_nonneg _)) (abs_nonneg _)
  have := abs_sub_abs_le_abs_sub (b j ω) (∑ i, T j i * jetTerm (e i) (2 * β + γ i) ω)
  nlinarith

end AssC

/-- `|R̃(ω)| ≤ K(1+|ω|)^{-2β-γ_{J+1}}`. -/
theorem AssAB.abs_rem_le {f : Freq d → ℝ} {b : Fin (J + 1) → Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {β γR : ℝ}
    (H : AssAB f b μ β γR) (hs : 0 ≤ 2 * β + γR) :
    ∃ K, ∀ ω, |(f - ∑ j, μ j • b j) ω| ≤ K * (1 + ‖ω‖) ^ (-(2 * β + γR)) := by
  obtain ⟨M, hM⟩ := H.rem_bdd
  obtain ⟨C, hC⟩ := H.rem_symbol
  have e : ∀ ω, (f - ∑ j, μ j • b j) ω = f ω - ∑ j, μ j * b j ω := fun ω => by
    simp [Finset.sum_apply]
  simp_rw [e]
  refine abs_le_bracket_of_tail hs hM (C := C) fun ω h => ?_
  have := hC 0 (by norm_num) ω h
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
  simpa using this

namespace GridModelPaper

variable {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : GridModelPaper D f μ e β γ γR)
include M

lemma freq_pos {N : ℕ} {k : Fin d → ℤ} (hk : k ∈ D.K N) : 0 < ‖freqPt D.L k‖ :=
  lt_of_lt_of_le M.design.K0_pos (norm_freq_bounds D M.design.L_pos hk).1

/-- A numerator bound `|num| ≤ K|k|^{-2β-γ'}` and `B^h_0 ≥ c|k|^{-2β}` give `|num/B^h_0| ≤ C|k|^{-γ'}` for all `N`. -/
theorem ratio_bound (W : GridWindowFacts D β) (num : ℕ → (Fin d → ℤ) → ℝ) {γ' K : ℝ}
    (hnum : ∀ᶠ N in atTop, ∀ k ∈ D.K N, |num N k| ≤ K * ‖freqPt D.L k‖ ^ (-(2 * β + γ'))) :
    ∃ C, ∀ N, ∀ k ∈ D.K N, |num N k / D.B0 N k| ≤ C * ‖freqPt D.L k‖ ^ (-γ') := by
  obtain ⟨c, hc, hB⟩ := W.B0_lower
  refine forall_of_eventually_bound D.K (fun N k => num N k / D.B0 N k) (fun k => ‖freqPt D.L k‖ ^ (-γ'))
    (fun N k hk => Real.rpow_pos_of_pos (M.freq_pos hk) _) (C := K / c) ?_
  filter_upwards [hnum, hB] with N h1 h2 k hk
  have hx := M.freq_pos hk
  have hp : 0 < ‖freqPt D.L k‖ ^ (-(2 * β)) := Real.rpow_pos_of_pos hx _
  have hB0 : 0 < D.B0 N k := M.positivity.B0_pos N k
  have hlow := h2 k hk
  rw [abs_div, abs_of_pos hB0, div_le_iff₀ hB0]
  have e : ‖freqPt D.L k‖ ^ (-(2 * β + γ')) = ‖freqPt D.L k‖ ^ (-(2 * β)) * ‖freqPt D.L k‖ ^ (-γ') := by
    rw [← Real.rpow_add hx]; ring_nf
  have hK : 0 ≤ K := by
    have := (abs_nonneg _).trans (h1 k hk)
    exact nonneg_of_mul_nonneg_left this (Real.rpow_pos_of_pos hx _)
  have hq : 0 < ‖freqPt D.L k‖ ^ (-γ') := Real.rpow_pos_of_pos hx _
  calc |num N k| ≤ K * ‖freqPt D.L k‖ ^ (-(2 * β + γ')) := h1 k hk
    _ = K / c * ‖freqPt D.L k‖ ^ (-γ') * (c * ‖freqPt D.L k‖ ^ (-(2 * β))) := by
        rw [e]; field_simp
    _ ≤ K / c * ‖freqPt D.L k‖ ^ (-γ') * D.B0 N k :=
        mul_le_mul_of_nonneg_left hlow (by positivity)

/-- **(C3)** from the window facts. -/
theorem C3_of_window (W : GridWindowFacts D β) : ∃ C, ∀ N, ∀ k ∈ D.K N,
    |gridB (f - ∑ j, μ j • D.b j) D.χ (D.h N) (D.t N) (freqPt D.L k) / D.B0 N k| ≤
      C * ‖freqPt D.L k‖ ^ (-γR) := by
  have hs : (d : ℝ) < 2 * β + γR := by linarith [M.two_beta, M.gammaR_nonneg]
  obtain ⟨A, hA⟩ := M.density.abs_rem_le (by linarith [M.beta_nonneg, M.gammaR_nonneg])
  have hRi : Integrable (f - ∑ j, μ j • D.b j) :=
    (M.density.integrable M.two_beta).sub (integrable_finsetSum' _ fun j _ => (M.b_int j).smul (μ j))
  obtain ⟨K, hK⟩ := gridB_abs_le_of_decay M.design W hRi hs hA
  exact M.ratio_bound W _ hK

/-- **(C1)** from the window facts. -/
theorem C1_of_window (W : GridWindowFacts D β) :
    ∃ C, ∀ N, ∀ k ∈ D.K N, ∀ j, |D.a N k j| ≤ C * ‖freqPt D.L k‖ ^ (-γ j) := by
  have hj : ∀ j, ∃ C, ∀ N, ∀ k ∈ D.K N, |D.a N k j| ≤ C * ‖freqPt D.L k‖ ^ (-γ j) := by
    intro j
    have hs : (d : ℝ) < 2 * β + γ j := by linarith [M.two_beta, M.gamma_nonneg j]
    obtain ⟨A, hA⟩ := M.basis.abs_b_le_gamma M.beta_nonneg M.gamma_nonneg M.gamma_mono.monotone
      (fun j => by linarith [M.gamma_le j, M.gammaR]) j
    obtain ⟨K, hK⟩ := gridB_abs_le_of_decay M.design W (M.b_int j) hs hA
    exact M.ratio_bound W _ hK
  choose C hC using hj
  refine ⟨∑ j, |C j|, fun N k hk j => (hC j N k hk).trans ?_⟩
  refine mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_) (Real.rpow_nonneg (norm_nonneg _) _)
  exact Finset.single_le_sum (f := fun j => |C j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)

end GridModelPaper

end Microergodic
