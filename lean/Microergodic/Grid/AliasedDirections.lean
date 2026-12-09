import Mathlib
import Microergodic.Grid.LimitObjects
import GaussianLean.Lattice.AliasedPowerSums

/-!
# The aliased direction functions `g_j`: continuity, boundedness and the limit at the origin
(paper: Section `app:grid`, "Regressors and remainder" — "The brackets are bounded on `0<|u|≤cπ`,
and for `i=0` bounded below, since `e_0>0` and `Ψ_0>0`" — and "Riemann sums", last paragraph —
"`g_j(ty) → ẽ_j(y)` as `t ↓ 0`", `ẽ_j = e_j/e_0`)

Hypotheses (`GcHyp`): `0 < c < 1`, `2β > d`, `γ_j ≥ 0`, the `e_j` continuous on the sphere with `e_0 > 0` and
`e_j ≢ 0` (Assumption `ass:C`), `γ` strictly increasing with `γ_j ≤ d/2` (Assumption `ass:B`, the jet exponents
`γ_0 = 0 < γ_1 < … < γ_J ≤ d/2`). On `V = {0 < |u| ≤ cπ}`:
* `GcHyp.continuousOn_gDir`: `g_j` is continuous;
* `GcHyp.gDir_bdd`: `|g_j| ≤ C`;
* `GcHyp.tendsto_gDir`: `g_j(s y) → e_j(y)/e_0(y)` as `s ↓ 0`, for `|y| = 1`.
-/

open MeasureTheory GaussianLean Metric Filter Set
open scoped Real Topology

namespace Microergodic

variable {d J : ℕ}

/-- Hypotheses on the limit objects of `thm:grid`(a) (Assumptions `ass:B`, `ass:C`; `c ∈ (0,1)`). -/
structure GcHyp (e : Fin (J + 1) → Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (c : ℝ) : Prop where
  d_pos : 0 < d
  c_pos : 0 < c
  c_lt_one : c < 1
  two_beta : (d : ℝ) < 2 * β
  gamma_nonneg : ∀ j, 0 ≤ γ j
  gamma_mono : StrictMono γ
  gamma_le : ∀ j, γ j ≤ d / 2
  e_cont : ∀ j, ContinuousOn (e j) (sphere 0 1)
  e0_pos : ∀ y ∈ sphere (0 : Freq d) 1, 0 < e 0 y
  e_ne : ∀ j, ∃ y ∈ sphere (0 : Freq d) 1, e j y ≠ 0

/-- The punctured closed ball `{0 < |u| ≤ cπ}`. -/
noncomputable def puncBall (d : ℕ) (r : ℝ) : Set (Freq d) := closedBall 0 r \ {0}

lemma mem_of_punc {c : ℝ} {u : Freq d} (hu : u ∈ puncBall d (c * π)) : u ≠ 0 ∧ ‖u‖ ≤ c * π :=
  ⟨hu.2, mem_closedBall_zero_iff.1 hu.1⟩

lemma continuousOn_normRpow (c a : ℝ) :
    ContinuousOn (fun u : Freq d => ‖u‖ ^ a) (puncBall d (c * π)) :=
  continuous_norm.continuousOn.rpow_const fun _ hu => Or.inl (norm_ne_zero_iff.2 hu.2)

lemma tendsto_rpow_zero {a : ℝ} (ha : 0 < a) : Tendsto (fun s : ℝ => s ^ a) (𝓝[>] 0) (𝓝 0) := by
  have := (Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto
  rw [Real.zero_rpow ha.ne'] at this
  exact this.mono_left nhdsWithin_le_nhds

namespace GcHyp

variable {e : Fin (J + 1) → Freq d → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {c : ℝ} (H : GcHyp e β γ c)
include H

lemma r_le_pi : c * π ≤ π := by nlinarith [Real.pi_pos, H.c_lt_one]

lemma r_pos : 0 < c * π := mul_pos H.c_pos Real.pi_pos

lemma beta_pos : 0 < β := by
  have := H.two_beta; have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith

lemma s_gt (j : Fin (J + 1)) : (d : ℝ) < 2 * β + γ j := by linarith [H.two_beta, H.gamma_nonneg j]

lemma continuousOn_alias (j : Fin (J + 1)) (s : ℝ) (hs : (d : ℝ) < s) :
    ContinuousOn (aliasSum (e j) s) (closedBall 0 (c * π)) :=
  continuousOn_aliasSum (H.e_cont j) hs H.r_le_pi

lemma continuousOn_dir (j : Fin (J + 1)) :
    ContinuousOn (fun u : Freq d => e j (‖u‖⁻¹ • u)) (puncBall d (c * π)) := by
  have hn : ContinuousOn (fun u : Freq d => ‖u‖⁻¹) (puncBall d (c * π)) :=
    continuous_norm.continuousOn.inv₀ fun u hu => norm_ne_zero_iff.2 hu.2
  exact ContinuousOn.comp (g := e j) (H.e_cont j) (hn.smul continuousOn_id)
    fun u hu => normalize_mem_sphere hu.2

/-- The denominator of `g_j` is bounded below by `min e_0 > 0`. -/
lemma exists_den_lb : ∃ m > 0, ∀ u ∈ puncBall d (c * π),
    m ≤ e 0 (‖u‖⁻¹ • u) + ‖u‖ ^ (2 * β) * aliasSum (e 0) (2 * β) u := by
  obtain ⟨y0, hy0, -⟩ := H.e_ne 0
  obtain ⟨y, hy, hmin⟩ := (isCompact_sphere (0 : Freq d) 1).exists_isMinOn ⟨y0, hy0⟩ (H.e_cont 0)
  refine ⟨e 0 y, H.e0_pos y hy, fun u hu => ?_⟩
  obtain ⟨hu0, hur⟩ := mem_of_punc hu
  have h1 : e 0 y ≤ e 0 (‖u‖⁻¹ • u) := hmin (normalize_mem_sphere hu0)
  have h2 : 0 ≤ aliasSum (e 0) (2 * β) u :=
    aliasSum_nonneg (fun y hy => (H.e0_pos y hy).le) _ (hur.trans H.r_le_pi)
  have h3 : 0 ≤ ‖u‖ ^ (2 * β) := Real.rpow_nonneg (norm_nonneg _) _
  nlinarith

/-- `g_j` is continuous on `{0 < |u| ≤ cπ}`. -/
theorem continuousOn_gDir (j : Fin (J + 1)) : ContinuousOn (gDir e β γ j) (puncBall d (c * π)) := by
  obtain ⟨m, hm, hden⟩ := H.exists_den_lb
  have hsub : puncBall d (c * π) ⊆ closedBall 0 (c * π) := sdiff_subset
  have hnum := (H.continuousOn_dir j).add ((continuousOn_normRpow c (2 * β + γ j)).mul
    ((H.continuousOn_alias j _ (H.s_gt j)).mono hsub))
  have hd := (H.continuousOn_dir 0).add ((continuousOn_normRpow c (2 * β)).mul
    ((H.continuousOn_alias 0 _ H.two_beta).mono hsub))
  exact (hnum.div hd fun u hu => (lt_of_lt_of_le hm (hden u hu)).ne').congr fun u _ => rfl

/-- `g_j` is bounded on `{0 < |u| ≤ cπ}`. -/
theorem gDir_bdd (j : Fin (J + 1)) : ∃ C ≥ 0, ∀ u ∈ puncBall d (c * π), |gDir e β γ j u| ≤ C := by
  obtain ⟨m, hm, hden⟩ := H.exists_den_lb
  obtain ⟨Me, hMe⟩ := (isCompact_sphere (0 : Freq d) 1).exists_bound_of_continuousOn (H.e_cont j)
  obtain ⟨MΨ, hMΨ⟩ := (isCompact_closedBall (0 : Freq d) (c * π)).exists_bound_of_continuousOn
    (H.continuousOn_alias j _ (H.s_gt j))
  have ha : 0 ≤ 2 * β + γ j := by linarith [H.beta_pos, H.gamma_nonneg j]
  have hMe0 : 0 ≤ Me := by
    obtain ⟨y, hy, -⟩ := H.e_ne j; exact (norm_nonneg _).trans (hMe y hy)
  have hMΨ0 : 0 ≤ MΨ := (norm_nonneg _).trans (hMΨ 0 (mem_closedBall_self H.r_pos.le))
  have hX : 0 ≤ Me + (c * π) ^ (2 * β + γ j) * MΨ :=
    add_nonneg hMe0 (mul_nonneg (Real.rpow_nonneg H.r_pos.le _) hMΨ0)
  refine ⟨(Me + (c * π) ^ (2 * β + γ j) * MΨ) / m, div_nonneg hX hm.le, fun u hu => ?_⟩
  obtain ⟨hu0, hur⟩ := mem_of_punc hu
  have hD := hden u hu
  have hDpos : 0 < e 0 (‖u‖⁻¹ • u) + ‖u‖ ^ (2 * β) * aliasSum (e 0) (2 * β) u := lt_of_lt_of_le hm hD
  unfold gDir
  rw [abs_div, abs_of_pos hDpos, div_le_div_iff₀ hDpos hm]
  have hn1 : |e j (‖u‖⁻¹ • u)| ≤ Me := by
    have := hMe _ (normalize_mem_sphere hu0); rwa [Real.norm_eq_abs] at this
  have hn2 : |aliasSum (e j) (2 * β + γ j) u| ≤ MΨ := by
    have := hMΨ u hu.1; rwa [Real.norm_eq_abs] at this
  have hn3 : ‖u‖ ^ (2 * β + γ j) ≤ (c * π) ^ (2 * β + γ j) :=
    Real.rpow_le_rpow (norm_nonneg _) hur ha
  have hn4 : 0 ≤ ‖u‖ ^ (2 * β + γ j) := Real.rpow_nonneg (norm_nonneg _) _
  have hnum : |e j (‖u‖⁻¹ • u) + ‖u‖ ^ (2 * β + γ j) * aliasSum (e j) (2 * β + γ j) u| ≤
      Me + (c * π) ^ (2 * β + γ j) * MΨ := by
    refine (abs_add_le _ _).trans (add_le_add hn1 ?_)
    rw [abs_mul, abs_of_nonneg hn4]
    exact mul_le_mul hn3 hn2 (abs_nonneg _) (Real.rpow_nonneg H.r_pos.le _)
  calc |e j (‖u‖⁻¹ • u) + ‖u‖ ^ (2 * β + γ j) * aliasSum (e j) (2 * β + γ j) u| * m
      ≤ (Me + (c * π) ^ (2 * β + γ j) * MΨ) * m := mul_le_mul_of_nonneg_right hnum hm.le
    _ ≤ (Me + (c * π) ^ (2 * β + γ j) * MΨ) *
        (e 0 (‖u‖⁻¹ • u) + ‖u‖ ^ (2 * β) * aliasSum (e 0) (2 * β) u) :=
      mul_le_mul_of_nonneg_left hD hX

lemma tendsto_smul_ball {y : Freq d} (hy : y ∈ sphere (0 : Freq d) 1) :
    Tendsto (fun s : ℝ => s • y) (𝓝[>] 0) (𝓝[closedBall 0 (c * π)] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have : Tendsto (fun s : ℝ => s • y) (𝓝 0) (𝓝 ((0 : ℝ) • y)) :=
      (continuous_id.smul continuous_const).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsGT H.r_pos] with s hs
    rw [mem_closedBall_zero_iff, norm_smul, mem_sphere_zero_iff_norm.1 hy, mul_one,
      Real.norm_of_nonneg hs.1.le]
    exact hs.2.le

/-- **`g_j(s y) → e_j(y)/e_0(y)` as `s ↓ 0`.** -/
theorem tendsto_gDir (j : Fin (J + 1)) {y : Freq d} (hy : y ∈ sphere (0 : Freq d) 1) :
    Tendsto (fun s : ℝ => gDir e β γ j (s • y)) (𝓝[>] 0) (𝓝 (e j y / e 0 y)) := by
  have hy1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.1 hy
  have hΨ : ∀ i (s : ℝ), (d : ℝ) < s → Tendsto (fun t : ℝ => aliasSum (e i) s (t • y)) (𝓝[>] 0)
      (𝓝 (aliasSum (e i) s 0)) := fun i s hs =>
    ((H.continuousOn_alias i s hs) 0 (mem_closedBall_self H.r_pos.le)).tendsto.comp (H.tendsto_smul_ball hy)
  have ha : 0 < 2 * β + γ j := by linarith [H.beta_pos, H.gamma_nonneg j]
  have hnum : Tendsto (fun s : ℝ => e j y + s ^ (2 * β + γ j) * aliasSum (e j) (2 * β + γ j) (s • y))
      (𝓝[>] 0) (𝓝 (e j y + 0 * aliasSum (e j) (2 * β + γ j) 0)) :=
    tendsto_const_nhds.add ((tendsto_rpow_zero ha).mul (hΨ j _ (H.s_gt j)))
  have hs0 : (d : ℝ) < 2 * β := H.two_beta
  have hden : Tendsto (fun s : ℝ => e 0 y + s ^ (2 * β) * aliasSum (e 0) (2 * β) (s • y))
      (𝓝[>] 0) (𝓝 (e 0 y + 0 * aliasSum (e 0) (2 * β) 0)) :=
    tendsto_const_nhds.add ((tendsto_rpow_zero (by linarith [H.beta_pos])).mul (hΨ 0 _ hs0))
  simp only [zero_mul, add_zero] at hnum hden
  refine (hnum.div hden (H.e0_pos y hy).ne').congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  have hn : ‖s • y‖ = s := by rw [norm_smul, hy1, mul_one, Real.norm_of_nonneg hs.le]
  have hv : s⁻¹ • (s • y) = y := by rw [smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  simp only [gDir, hn, hv, Pi.div_apply]

end GcHyp

end Microergodic
