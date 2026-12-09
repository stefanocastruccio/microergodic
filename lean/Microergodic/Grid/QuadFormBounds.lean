import Mathlib
import Microergodic.Grid.Theorem5aPaperModel
import GaussianLean.Tapers.ModulatedWindow
import GaussianLean.Tapers.AliasedWindows

/-!
# Upper bounds for gridded quadratic forms from the discrete-taper decay
(paper: Section `app:grid`, "Representation", Lemma `lem:disctaper` (second claim), Lemma
`lem:alias`, "Regressors and remainder")

The grid window. For the design `D` at stage `N`, `T_N(ξ) = ∑_i h^d χ(t_i) e^{iξ·t_i}` (`GridDesign.T`; this is the
paper's `χ̂_h(-ξ)` restricted to observed points, which by `pts_cover` are all grid points with `χ ≠ 0`). By
`wQ_modulated`, `B^h(k) = ∫ b(ω) ½(|T_N(ω-k)|² + |T_N(ω+k)|²) dω` for every integrable `b` (`gridB_eq_window`).

**Hypotheses** (`GridWindowFacts`), stated for the model objects:
* `window_decay` — Lemma `lem:disctaper`, second claim, in summed form:
  `|T_N(ξ)|² ≤ C_M ∑_p (1+|ξ + 2πp/h_N|)^{-M}` for every `M > d`, eventually in `N`;
* `B0_lower` — item 2 of "Uniform versions": `B^h_0(k) ≥ c|k|^{-2β}` on `𝒦_N`, eventually in `N`.

**Proved here:** if `|g(ω)| ≤ A(1+|ω|)^{-s}`, `s > d`, then `|B^h_g(k)| ≤ K|k|^{-s}` on `𝒦_N` eventually
(`gridB_abs_le_of_decay`), and an "eventually in `N`" bound on `𝒦_N` upgrades to one for all `N`
(`forall_of_eventually_bound`).
-/

open MeasureTheory Filter GaussianLean
open scoped Real Topology

namespace Microergodic

variable {d J : ℕ}

/-- The grid window `T_N(ξ) = ∑_i h^d χ(t_i) e^{iξ·t_i}`. -/
noncomputable def GridDesign.T (D : GridDesign d J) (N : ℕ) : Freq d → ℂ :=
  trigSum (fun i => D.h N ^ d * D.χ (D.t N i)) (D.t N)

/-- The analytic hypotheses behind (C1) and (C3). -/
structure GridWindowFacts (D : GridDesign d J) (β : ℝ) : Prop where
  /-- Lemma `lem:disctaper` (second claim, decay in `dist_h`), summed over the period lattice -/
  window_decay : ∀ M : ℝ, (d : ℝ) < M → ∃ C ≥ 0, ∀ᶠ N in atTop, ∀ ξ : Freq d,
    ‖D.T N ξ‖ ^ 2 ≤ C * perWeight d (2 * π / D.h N) M ξ
  /-- item 2 of "Uniform versions": `B^h_0(k) ≥ c|k|^{-2β}` -/
  B0_lower : ∃ c > 0, ∀ᶠ N in atTop, ∀ k ∈ D.K N, c * ‖freqPt D.L k‖ ^ (-(2 * β)) ≤ D.B0 N k

lemma gridWeights_eq_modW (χ : Freq d → ℝ) (h : ℝ) {n : ℕ} (t : Fin n → Freq d) (k : Freq d) :
    gridWeights χ h t k = modW (fun i => h ^ d * χ (t i)) t k := rfl

/-- `B^h(k) = ∫ b ½(|T(ω-k)|² + |T(ω+k)|²)`. -/
theorem gridB_eq_window (D : GridDesign d J) {b : Freq d → ℝ} (hb : Integrable b) (N : ℕ) (k : Freq d) :
    gridB b D.χ (D.h N) (D.t N) k = ∫ ω, b ω * ((‖D.T N (ω - k)‖ ^ 2 + ‖D.T N (ω + k)‖ ^ 2) / 2) := by
  rw [gridB_eq_integral hb, gridWeights_eq_modW]
  simp_rw [wQ_modulated]; rfl

lemma norm_T_sq_le (D : GridDesign d J) (N : ℕ) (ξ : Freq d) :
    ‖D.T N ξ‖ ^ 2 ≤ (∑ i, |D.h N ^ d * D.χ (D.t N i)|) ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) (norm_trigSum_le _ _ _) 2

/-- `|B_g(k)| ≤ ½(∫|g||T(ω-k)|² + ∫|g||T(ω+k)|²)`. -/
theorem abs_gridB_le_window (D : GridDesign d J) {g : Freq d → ℝ} (hg : Integrable g) (N : ℕ) (k : Freq d) :
    |gridB g D.χ (D.h N) (D.t N) k| ≤
      (∫ ω, |g ω| * ‖D.T N (ω - k)‖ ^ 2) / 2 + (∫ ω, |g ω| * ‖D.T N (ω - -k)‖ ^ 2) / 2 := by
  set B := (∑ i, |D.h N ^ d * D.χ (D.t N i)|) ^ 2
  have hc := continuous_trigSum (fun i => D.h N ^ d * D.χ (D.t N i)) (D.t N)
  have i1 : Integrable fun ω => |g ω| * ‖D.T N (ω - k)‖ ^ 2 :=
    integrable_mul_of_continuous_bdd hg.abs ((hc.comp (continuous_id.sub continuous_const)).norm.pow 2)
      (fun ω => by rw [abs_of_nonneg (by positivity)]; exact norm_T_sq_le D N _)
  have i2 : Integrable fun ω => |g ω| * ‖D.T N (ω - -k)‖ ^ 2 :=
    integrable_mul_of_continuous_bdd hg.abs ((hc.comp (continuous_id.sub continuous_const)).norm.pow 2)
      (fun ω => by rw [abs_of_nonneg (by positivity)]; exact norm_T_sq_le D N _)
  rw [gridB_eq_window D hg]
  refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
  rw [← integral_div, ← integral_div, ← integral_add (i1.div_const _) (i2.div_const _)]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [sub_neg_eq_add]
  rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (‖D.T N (ω - k)‖ ^ 2 + ‖D.T N (ω + k)‖ ^ 2) / 2)]
  ring

/-- Frequencies of `𝒦_N` lie in `K₀ ≤ |k| ≤ cπ/h_N`. -/
lemma norm_freq_bounds (D : GridDesign d J) (hL : 0 < D.L) {N : ℕ} {k : Fin d → ℤ} (hk : k ∈ D.K N) :
    D.K₀ ≤ ‖freqPt D.L k‖ ∧ ‖freqPt D.L k‖ ≤ D.c * π / D.h N := by
  have := (mem_freqSet hL).1 hk
  exact ⟨this.2.1, this.2.2⟩

/-- **Decay of gridded quadratic forms**: `|g| ≤ A(1+|ω|)^{-s}`, `s > d` give `|B^h_g(k)| ≤ K|k|^{-s}` on `𝒦_N`. -/
theorem gridB_abs_le_of_decay {D : GridDesign d J} {β : ℝ} (P : GridDesignPaper D) (W : GridWindowFacts D β)
    {g : Freq d → ℝ} (hgi : Integrable g) {A s : ℝ} (hs : (d : ℝ) < s)
    (hgA : ∀ ω, |g ω| ≤ A * (1 + ‖ω‖) ^ (-s)) :
    ∃ K, ∀ᶠ N in atTop, ∀ k ∈ D.K N,
      |gridB g D.χ (D.h N) (D.t N) (freqPt D.L k)| ≤ K * ‖freqPt D.L k‖ ^ (-s) := by
  obtain ⟨C, hC, hT⟩ := W.window_decay (s + d + 1) (by linarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)])
  have hc2 : D.c < 2 := by linarith [P.c_lt_one]
  have hκ : 0 < (2 - D.c) * π := mul_pos (by linarith) Real.pi_pos
  have hs0 : 0 ≤ s := (Nat.cast_nonneg d).trans hs.le
  have hsmall : ∀ᶠ N in atTop, D.h N ≤ (2 - D.c) * π :=
    P.h_tendsto.eventually (ge_mem_nhds hκ)
  set I := bracketInt d (s + d + 1 - s)
  set Z := ((2 - D.c) * π) ^ (-s) * latticeZeta d s * (D.c * π) ^ s
  refine ⟨A * C * I * (1 + Z), ?_⟩
  filter_upwards [hT, hsmall] with N hTN hhN k hk
  have hh := P.h_pos N
  obtain ⟨hk0, hk1⟩ := norm_freq_bounds D P.L_pos hk
  set x := freqPt D.L k
  have hx : 0 < ‖x‖ := lt_of_lt_of_le P.K0_pos hk0
  have hM : s + d < s + d + 1 := by linarith
  have b1 := integral_abs_mul_window_le hs hgi.aestronglyMeasurable hgA
    (continuous_trigSum _ _) hM hC hTN hh hc2 hhN hk1
  have b2 := integral_abs_mul_window_le (k := -x) hs hgi.aestronglyMeasurable hgA
    (continuous_trigSum _ _) hM hC hTN hh hc2 hhN (by rwa [norm_neg])
  rw [norm_neg] at b2
  -- `(1+|k|)^{-s} ≤ |k|^{-s}` and `h^s ≤ (cπ)^s |k|^{-s}`
  have e1 : (1 + ‖x‖) ^ (-s) ≤ ‖x‖ ^ (-s) :=
    Real.rpow_le_rpow_of_nonpos hx (by linarith) (by linarith)
  have hhk : D.h N ≤ D.c * π / ‖x‖ := by
    rw [le_div_iff₀ hx]; rw [le_div_iff₀ hh] at hk1; linarith
  have e2 : D.h N ^ s ≤ (D.c * π) ^ s * ‖x‖ ^ (-s) := by
    calc D.h N ^ s ≤ (D.c * π / ‖x‖) ^ s := Real.rpow_le_rpow hh.le hhk hs0
      _ = (D.c * π) ^ s * ‖x‖ ^ (-s) := by
        rw [Real.div_rpow (by nlinarith [P.c_pos, Real.pi_pos]) hx.le, Real.rpow_neg hx.le, div_eq_mul_inv]
  have hZ0 : 0 ≤ ((2 - D.c) * π) ^ (-s) * latticeZeta d s :=
    mul_nonneg (Real.rpow_nonneg hκ.le _) (tsum_nonneg fun p => Real.rpow_nonneg (norm_nonneg _) _)
  have hA : 0 ≤ A := by
    have := (abs_nonneg _).trans (hgA 0)
    exact nonneg_of_mul_nonneg_left this (Real.rpow_pos_of_pos (by positivity) _)
  have hI : 0 ≤ I := bracketInt_nonneg _
  have key : A * C * I * ((1 + ‖x‖) ^ (-s) + ((2 - D.c) * π) ^ (-s) * latticeZeta d s * D.h N ^ s) ≤
      A * C * I * (1 + Z) * ‖x‖ ^ (-s) := by
    have : (1 + ‖x‖) ^ (-s) + ((2 - D.c) * π) ^ (-s) * latticeZeta d s * D.h N ^ s ≤
        (1 + Z) * ‖x‖ ^ (-s) := by
      have := mul_le_mul_of_nonneg_left e2 hZ0
      simp only [Z]; nlinarith
    calc _ ≤ A * C * I * ((1 + Z) * ‖x‖ ^ (-s)) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  calc |gridB g D.χ (D.h N) (D.t N) x|
      ≤ (∫ ω, |g ω| * ‖D.T N (ω - x)‖ ^ 2) / 2 + (∫ ω, |g ω| * ‖D.T N (ω - -x)‖ ^ 2) / 2 :=
        abs_gridB_le_window D hgi N x
    _ ≤ (A * C * I * (1 + Z) * ‖x‖ ^ (-s)) / 2 + (A * C * I * (1 + Z) * ‖x‖ ^ (-s)) / 2 := by
        gcongr
        · exact b1.trans key
        · exact b2.trans key
    _ = A * C * I * (1 + Z) * ‖x‖ ^ (-s) := by ring

/-- **From "eventually in `N`" to "for all `N`"** on the finite sets `𝒦_N`, for a positive weight. -/
theorem forall_of_eventually_bound {ι : Type*} (K : ℕ → Finset ι) (F : ℕ → ι → ℝ) (w : ι → ℝ)
    (hw : ∀ N, ∀ k ∈ K N, 0 < w k) {C : ℝ} (hev : ∀ᶠ N in atTop, ∀ k ∈ K N, |F N k| ≤ C * w k) :
    ∃ C', ∀ N, ∀ k ∈ K N, |F N k| ≤ C' * w k := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hev
  set S := ∑ N ∈ Finset.range N₀, ∑ k ∈ K N, |F N k| / w k
  have hS : ∀ N, ∀ k ∈ K N, N < N₀ → |F N k| / w k ≤ S := by
    intro N k hk hN
    have h1 : |F N k| / w k ≤ ∑ k ∈ K N, |F N k| / w k :=
      Finset.single_le_sum (f := fun k => |F N k| / w k)
        (fun k hk => div_nonneg (abs_nonneg _) (hw N k hk).le) hk
    refine h1.trans (Finset.single_le_sum (f := fun N => ∑ k ∈ K N, |F N k| / w k)
      (fun N _ => Finset.sum_nonneg fun k hk => div_nonneg (abs_nonneg _) (hw N k hk).le)
      (Finset.mem_range.2 hN))
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun N _ => Finset.sum_nonneg fun k hk =>
    div_nonneg (abs_nonneg _) (hw N k hk).le
  refine ⟨|C| + S, fun N k hk => ?_⟩
  have hwk := hw N k hk
  rcases lt_or_ge N N₀ with hN | hN
  · have := hS N k hk hN
    rw [div_le_iff₀ hwk] at this
    nlinarith [abs_nonneg C]
  · exact (hN₀ N hN k hk).trans (mul_le_mul_of_nonneg_right ((le_abs_self C).trans (by linarith)) hwk.le)

end Microergodic
