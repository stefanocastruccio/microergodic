import Mathlib
import GaussianLean.Lattice.HalfLattice
import GaussianLean.Lattice.RiemannCells
import GaussianLean.PeriodogramRegression.Factors

/-!
# Riemann sums over lattice shells with an integrable singularity

With `k = (2π/L)m` and the shells `fullSet`, `freqSet` (`GaussianLean/Lattice/HalfLattice.lean`):

* `tendsto_err_sum`: `h^{d-s} ∑_{K₀ ≤ |k| ≤ cπ/h} |η(k)||k|^{-s} → 0` when `η → 0` cofinitely (`0 ≤ s < d`);
* `tendsto_main_sum`: `h^{d-s} ∑_{K₀ ≤ |k| ≤ cπ/h} |k|^{-s}φ(hk) → (L/2π)^d ∫_{|u| ≤ cπ} |u|^{-s}φ(u) du` for `φ` bounded and
  continuous off `0`;
* `riemann_ball`, `cross_tendsto`, `cross_tendsto_ev`: the same for `R^{-d}∑ F(k/R)` and for Gram entries
  `∑_{𝒦_N} g₁g₂` of two scaled families with error bounds (only on `𝒦_N`, only eventually, in `cross_tendsto_ev`);
* `ratio_tendsto`, `ratio_alg`: from the scaled Gram entries to the normalized ones;
* `clampB`, `profS`: radial clamp onto the unit ball and the profile `G(r·clampB v)`.
-/

open MeasureTheory Filter Finset Metric Asymptotics
open scoped Real Topology

namespace GaussianLean

set_option linter.unusedSectionVars false

variable {d : ℕ}

lemma pi_inv_mul_pi_div_inv (R' : ℝ) (hR : 0 < R') : π⁻¹ * π / R'⁻¹ = R' := by
  field_simp

/-! ### Sums over the full shell: errors and main terms -/

lemma freqPt_ne_zero_of_mem {L K₀ R : ℝ} (hL : 0 < L) (hK : 0 < K₀) {m : Fin d → ℤ}
    (hm : m ∈ fullSet d L K₀ R) : m ≠ 0 := by
  rintro rfl; exact zero_not_mem_fullSet hL hK hm

lemma rpow_d_sub_tendsto_zero {s : ℝ} (hs : s < d) {h : ℕ → ℝ} (hh0 : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun N => h N ^ ((d : ℝ) - s)) atTop (𝓝 0) := by
  have hc := (Real.continuousAt_rpow_const 0 ((d : ℝ) - s) (Or.inr (by linarith))).tendsto.comp hh0
  rwa [Real.zero_rpow (by linarith)] at hc

/-- `h^{d-s} (cπ/h)^{d-s} = (cπ)^{d-s}`. -/
lemma rpow_mul_div_rpow {h x e : ℝ} (hh : 0 < h) (hx : 0 ≤ x) : h ^ e * (x / h) ^ e = x ^ e := by
  rw [Real.div_rpow hx hh.le, mul_div_assoc', mul_comm, mul_div_assoc, div_self (Real.rpow_pos_of_pos hh e).ne',
    mul_one]

/-- **Error sums vanish**: if `η(k) → 0` along the cofinite filter, then
`h^{d-s} ∑_{K₀ ≤ |k| ≤ cπ/h} |η(k)| |k|^{-s} → 0` (`0 ≤ s < d`). -/
theorem tendsto_err_sum {L K₀ c : ℝ} (hL : 0 < L) (hK : 0 < K₀) (hc : 0 < c) {s : ℝ} (hs0 : 0 ≤ s) (hs : s < d)
    {η : (Fin d → ℤ) → ℝ} (hη : Tendsto η cofinite (𝓝 0)) {h : ℕ → ℝ} (hh : ∀ N, 0 < h N)
    (hh0 : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun N => h N ^ ((d : ℝ) - s) *
      ∑ m ∈ fullSet d L K₀ (c * π / h N), |η m| * ‖freqPt L m‖ ^ (-s)) atTop (𝓝 0) := by
  classical
  set a := 2 * π / L
  have ha : 0 < a := by positivity
  obtain ⟨C₃, hC₃0, hC₃⟩ := lattice_rpow_sum_le (d := d) hs0 hs
  set B := (a ^ d)⁻¹ * C₃ * (c * π) ^ ((d : ℝ) - s)
  have hB : 0 ≤ B := by positivity
  have hsum_le : ∀ N, ∑ m ∈ fullSet d L K₀ (c * π / h N), ‖freqPt L m‖ ^ (-s) ≤
      (a ^ d)⁻¹ * C₃ * (c * π / h N) ^ ((d : ℝ) - s) := by
    intro N
    have := hC₃ a ha (c * π / h N) (by have := hh N; positivity) (fullSet d L K₀ (c * π / h N))
      fun m hm => ⟨freqPt_ne_zero_of_mem hL hK hm, ((mem_fullSet hL).1 hm).2⟩
    have hpos : 0 < a ^ d := by positivity
    calc ∑ m ∈ fullSet d L K₀ (c * π / h N), ‖freqPt L m‖ ^ (-s)
        = (a ^ d)⁻¹ * (a ^ d * ∑ m ∈ fullSet d L K₀ (c * π / h N), ‖freqPt L m‖ ^ (-s)) := by
          field_simp
      _ ≤ (a ^ d)⁻¹ * (C₃ * (c * π / h N) ^ ((d : ℝ) - s)) :=
          mul_le_mul_of_nonneg_left this (inv_nonneg.2 hpos.le)
      _ = _ := by ring
  rw [Metric.tendsto_nhds]
  intro ε hε
  set ε' := ε / (2 * (B + 1))
  have hε' : 0 < ε' := by positivity
  have hfin : {m | ¬ dist (η m) 0 < ε'}.Finite :=
    Filter.eventually_cofinite.1 (Metric.tendsto_nhds.1 hη ε' hε')
  set Fs := hfin.toFinset
  set Cf := ∑ m ∈ Fs, |η m| * ‖freqPt L m‖ ^ (-s)
  have hCf : 0 ≤ Cf := Finset.sum_nonneg fun m _ => by positivity
  have hlim := (rpow_d_sub_tendsto_zero hs hh0).mul_const Cf
  rw [zero_mul] at hlim
  filter_upwards [Metric.tendsto_nhds.1 hlim (ε / 2) (by positivity)] with N hN
  rw [Real.dist_eq, sub_zero] at hN ⊢
  have hhN := hh N
  have hp : 0 < h N ^ ((d : ℝ) - s) := Real.rpow_pos_of_pos hhN _
  set T := fullSet d L K₀ (c * π / h N)
  have hsplit : ∑ m ∈ T, |η m| * ‖freqPt L m‖ ^ (-s) ≤ Cf + ε' * ∑ m ∈ T, ‖freqPt L m‖ ^ (-s) := by
    rw [← Finset.sum_filter_add_sum_filter_not T (fun m => m ∈ Fs)]
    refine add_le_add ?_ ?_
    · refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => (Finset.mem_filter.1 hm).2)
        (fun m _ _ => by positivity)
    · rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun m hm => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun m _ _ => by positivity)
      have hm := (Finset.mem_filter.1 hm).2
      have : |η m| < ε' := by
        by_contra hc'
        apply hm
        rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq, Real.dist_eq, sub_zero]; exact hc'
      exact mul_le_mul_of_nonneg_right this.le (by positivity)
  have hnn : 0 ≤ ∑ m ∈ T, |η m| * ‖freqPt L m‖ ^ (-s) := Finset.sum_nonneg fun m _ => by positivity
  rw [abs_of_nonneg (mul_nonneg hp.le hnn)]
  rw [abs_of_nonneg (mul_nonneg hp.le hCf)] at hN
  have h2 : h N ^ ((d : ℝ) - s) * (ε' * ∑ m ∈ T, ‖freqPt L m‖ ^ (-s)) ≤ ε' * B := by
    have := mul_le_mul_of_nonneg_left (hsum_le N) hp.le
    have e : h N ^ ((d : ℝ) - s) * ((a ^ d)⁻¹ * C₃ * (c * π / h N) ^ ((d : ℝ) - s)) = B := by
      simp only [B]
      rw [← rpow_mul_div_rpow hhN (by positivity : (0:ℝ) ≤ c * π)]; ring
    rw [e] at this
    nlinarith
  have h3 : ε' * B < ε / 2 := by
    simp only [ε']
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  calc h N ^ ((d : ℝ) - s) * ∑ m ∈ T, |η m| * ‖freqPt L m‖ ^ (-s)
      ≤ h N ^ ((d : ℝ) - s) * (Cf + ε' * ∑ m ∈ T, ‖freqPt L m‖ ^ (-s)) :=
        mul_le_mul_of_nonneg_left hsplit hp.le
    _ = h N ^ ((d : ℝ) - s) * Cf + h N ^ ((d : ℝ) - s) * (ε' * ∑ m ∈ T, ‖freqPt L m‖ ^ (-s)) := by ring
    _ < ε := by linarith

/-- **Main sums (Riemann sums in `u = hk`)**: for `φ` bounded and continuous on `{0 < |u| ≤ c'π}`, `c < c'`,
`h^{d-s} ∑_{K₀ ≤ |k| ≤ cπ/h} |k|^{-s} φ(hk) → (L/2π)^d ∫_{|u| ≤ cπ} |u|^{-s} φ(u) du` (`0 ≤ s < d`). -/
theorem tendsto_main_sum {L K₀ c c' : ℝ} (hL : 0 < L) (hK : 0 < K₀) (hc : 0 < c) (hcc : c < c') (hd : 0 < d)
    {s : ℝ} (hs0 : 0 ≤ s) (hs : s < d) {φ : Freq d → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hφc : ContinuousOn φ (closedBall 0 (c' * π) \ {0}))
    (hφb : ∀ u ∈ closedBall (0 : Freq d) (c' * π) \ {0}, |φ u| ≤ A)
    {h : ℕ → ℝ} (hh : ∀ N, 0 < h N) (hh0 : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun N => h N ^ ((d : ℝ) - s) *
      ∑ m ∈ fullSet d L K₀ (c * π / h N), ‖freqPt L m‖ ^ (-s) * φ (h N • freqPt L m)) atTop
      (𝓝 ((L / (2 * π)) ^ d * ∫ u in closedBall (0 : Freq d) (c * π), ‖u‖ ^ (-s) * φ u)) := by
  set a := 2 * π / L
  have ha : 0 < a := by positivity
  set δ : ℕ → ℝ := fun N => h N * a
  have hδ : Tendsto δ atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun N => mul_pos (hh N) ha⟩
    simpa using hh0.mul_const a
  have hnorm : ∀ N m, ‖latticePt d (δ N) m‖ = h N * ‖freqPt L m‖ := by
    intro N m
    rw [show latticePt d (δ N) m = h N • freqPt L m from latticePt_mul_smul _ _ _, norm_smul,
      Real.norm_of_nonneg (hh N).le]
  have hR := tendsto_singular_riemann hd hs0 hs (by positivity : (0:ℝ) < c * π)
    (mul_lt_mul_of_pos_right hcc Real.pi_pos) hA hφc hφb hδ (t := fun N => h N * K₀)
    (Eventually.of_forall fun N => mul_pos (hh N) hK) (by simpa using hh0.mul_const K₀)
    (fun N => fullSet d L K₀ (c * π / h N)) (fun N m => by
      have hhN := hh N
      rw [mem_fullSet hL, hnorm, le_div_iff₀ hhN, mul_comm (h N) ‖freqPt L m‖]
      exact ⟨fun ⟨h1, h2⟩ => ⟨by nlinarith, h2⟩, fun ⟨h1, h2⟩ => ⟨by nlinarith, h2⟩⟩)
  have hlim := hR.const_mul ((L / (2 * π)) ^ d)
  refine hlim.congr fun N => ?_
  have hhN := hh N
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hpt : latticePt d (δ N) m = h N • freqPt L m := latticePt_mul_smul _ _ _
  rw [hpt, norm_smul, Real.norm_of_nonneg hhN.le, Real.mul_rpow hhN.le (norm_nonneg _)]
  have e1 : h N ^ ((d : ℝ) - s) * h N ^ (-s) = h N ^ (d : ℝ) * (h N ^ s)⁻¹ * h N ^ (-s) := by
    rw [Real.rpow_sub hhN, div_eq_mul_inv]
  have e2 : (h N ^ s)⁻¹ = h N ^ (-s) := (Real.rpow_neg hhN.le s).symm
  have e3 : (δ N) ^ d = h N ^ d * a ^ d := by simp only [δ, mul_pow]
  have e4 : (L / (2 * π)) ^ d * a ^ d = 1 := by
    simp only [a]; rw [← mul_pow]; field_simp; simp
  rw [e3, Real.rpow_natCast] at *
  have e5 : h N ^ (-s) * h N ^ s = 1 := by rw [← Real.rpow_add hhN]; simp
  calc (L / (2 * π)) ^ d * (h N ^ d * a ^ d * ((h N ^ (-s) * ‖freqPt L m‖ ^ (-s)) * φ (h N • freqPt L m)))
      = ((L / (2 * π)) ^ d * a ^ d) * (h N ^ d * h N ^ (-s)) * ‖freqPt L m‖ ^ (-s) * φ (h N • freqPt L m) := by
        ring
    _ = h N ^ ((d : ℝ) - s) * (‖freqPt L m‖ ^ (-s) * φ (h N • freqPt L m)) := by
        rw [e4, one_mul, Real.rpow_sub hhN, Real.rpow_natCast, Real.rpow_neg hhN.le, div_eq_mul_inv]; ring

section Riemann

variable {L K₀ : ℝ} {R : ℕ → ℝ}

lemma closedBall_two_eq : (2 * π⁻¹ * π : ℝ) = 2 := by field_simp

/-- **Riemann sums with an integrable singularity**: `R^{-d} ∑_{K₀ ≤ |k| ≤ R} F(k/R) → (L/2π)^d ∫_{|u| ≤ 1} F`. -/
theorem riemann_ball (hd : 0 < d) (hL : 0 < L) (hK : 0 < K₀) (hRp : ∀ N, 0 < R N)
    (hRt : Tendsto R atTop atTop) {s : ℝ} (hs0 : 0 ≤ s) (hs : s < d) {F : Freq d → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hFc : ContinuousOn F (closedBall 0 2 \ {0})) (hFb : ∀ u ∈ closedBall (0 : Freq d) 2 \ {0}, |F u| ≤ A * ‖u‖ ^ (-s)) :
    Tendsto (fun N => (R N)⁻¹ ^ (d : ℝ) * ∑ m ∈ fullSet d L K₀ (R N), F ((R N)⁻¹ • freqPt L m)) atTop
      (𝓝 ((L / (2 * π)) ^ d * ∫ u in closedBall (0 : Freq d) 1, F u)) := by
  have hcc : π⁻¹ < 2 * π⁻¹ := by have := Real.pi_pos; nlinarith [inv_pos.2 this]
  have hh : ∀ N, 0 < (R N)⁻¹ := fun N => inv_pos.2 (hRp N)
  have hh0 : Tendsto (fun N => (R N)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hRt
  set φ : Freq d → ℝ := fun u => ‖u‖ ^ s * F u
  have hφc : ContinuousOn φ (closedBall 0 (2 * π⁻¹ * π) \ {0}) := by
    rw [closedBall_two_eq]
    exact ((continuous_norm.continuousOn).rpow_const fun u _ => Or.inr hs0).mul hFc
  have hφb : ∀ u ∈ closedBall (0 : Freq d) (2 * π⁻¹ * π) \ {0}, |φ u| ≤ A := by
    rw [closedBall_two_eq]
    intro u hu
    have hu0 : 0 < ‖u‖ := norm_pos_iff.2 hu.2
    simp only [φ, abs_mul, abs_of_nonneg (Real.rpow_nonneg hu0.le s)]
    calc ‖u‖ ^ s * |F u| ≤ ‖u‖ ^ s * (A * ‖u‖ ^ (-s)) :=
          mul_le_mul_of_nonneg_left (hFb u hu) (Real.rpow_nonneg hu0.le s)
      _ = A * (‖u‖ ^ s * ‖u‖ ^ (-s)) := by ring
      _ = A := by rw [← Real.rpow_add hu0, add_neg_cancel, Real.rpow_zero, mul_one]
  have hT := tendsto_main_sum (d := d) hL hK (inv_pos.2 Real.pi_pos) hcc hd hs0 hs hA hφc hφb hh hh0
  have hint : ∫ u in closedBall (0 : Freq d) (π⁻¹ * π), ‖u‖ ^ (-s) * φ u = ∫ u in closedBall (0 : Freq d) 1, F u := by
    rw [inv_mul_cancel₀ Real.pi_ne_zero]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (ae_ne_zero_freq' hd)] with u hu
    have hu0 : 0 < ‖u‖ := norm_pos_iff.2 hu
    simp only [φ]
    rw [← mul_assoc, ← Real.rpow_add hu0, neg_add_cancel, Real.rpow_zero, one_mul]
  rw [hint] at hT
  refine hT.congr fun N => ?_
  rw [pi_inv_mul_pi_div_inv _ (hRp N), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm0 : 0 < ‖freqPt L m‖ :=
    norm_pos_iff.2 (by
      intro h0
      have := ((mem_fullSet hL).1 hm).1
      rw [h0, norm_zero] at this; linarith)
  have hN := hh N
  simp only [φ]
  rw [norm_smul, Real.norm_of_nonneg hN.le, Real.mul_rpow hN.le hm0.le]
  have e1 : (R N)⁻¹ ^ ((d : ℝ) - s) * (R N)⁻¹ ^ s = (R N)⁻¹ ^ (d : ℝ) := by
    rw [← Real.rpow_add hN]; ring_nf
  have e2 : ‖freqPt L m‖ ^ (-s) * ‖freqPt L m‖ ^ s = 1 := by
    rw [← Real.rpow_add hm0, neg_add_cancel, Real.rpow_zero]
  calc (R N)⁻¹ ^ ((d : ℝ) - s) * (‖freqPt L m‖ ^ (-s) * ((R N)⁻¹ ^ s * ‖freqPt L m‖ ^ s *
        F ((R N)⁻¹ • freqPt L m)))
      = ((R N)⁻¹ ^ ((d : ℝ) - s) * (R N)⁻¹ ^ s) * (‖freqPt L m‖ ^ (-s) * ‖freqPt L m‖ ^ s) *
          F ((R N)⁻¹ • freqPt L m) := by ring
    _ = _ := by rw [e1, e2, mul_one]

/-- The point `k/R` lies in the punctured ball of radius `2` for `K₀ ≤ |k| ≤ R`. -/
lemma smul_mem_punc (hL : 0 < L) (hK : 0 < K₀) {R' : ℝ} (hR : 0 < R') {m : Fin d → ℤ}
    (hm : m ∈ fullSet d L K₀ R') : R'⁻¹ • freqPt L m ∈ closedBall (0 : Freq d) 2 \ {0} := by
  obtain ⟨h1, h2⟩ := (mem_fullSet hL).1 hm
  have hm0 : 0 < ‖freqPt L m‖ := lt_of_lt_of_le hK h1
  have hn : ‖R'⁻¹ • freqPt L m‖ = R'⁻¹ * ‖freqPt L m‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hR).le]
  refine ⟨?_, ?_⟩
  · rw [mem_closedBall_zero_iff, hn, inv_mul_le_iff₀ hR]; linarith
  · intro h0
    have : ‖R'⁻¹ • freqPt L m‖ = 0 := by rw [show R'⁻¹ • freqPt L m = 0 from h0, norm_zero]
    rw [hn] at this
    have : 0 < R'⁻¹ * ‖freqPt L m‖ := mul_pos (inv_pos.2 hR) hm0
    linarith

/-- `|F(k/R)| ≤ A|k|^{-a}R^{a}`. -/
lemma abs_F_smul_le (hL : 0 < L) (hK : 0 < K₀) {R' : ℝ} (hR : 0 < R') {m : Fin d → ℤ}
    (hm : m ∈ fullSet d L K₀ R') {F : Freq d → ℝ} {A a : ℝ}
    (hFb : ∀ u ∈ closedBall (0 : Freq d) 2 \ {0}, |F u| ≤ A * ‖u‖ ^ (-a)) :
    |F (R'⁻¹ • freqPt L m)| ≤ A * ‖freqPt L m‖ ^ (-a) * R'⁻¹ ^ (-a) := by
  have h := hFb _ (smul_mem_punc hL hK hR hm)
  have hm0 : 0 < ‖freqPt L m‖ := lt_of_lt_of_le hK ((mem_fullSet hL).1 hm).1
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hR).le, Real.mul_rpow (inv_pos.2 hR).le hm0.le] at h
  linarith [show A * (R'⁻¹ ^ (-a) * ‖freqPt L m‖ ^ (-a)) = A * ‖freqPt L m‖ ^ (-a) * R'⁻¹ ^ (-a) by ring]

/-- **The Gram entries of two scaled regressor families** (see the module docstring). -/
theorem cross_tendsto (hd : 0 < d) (hL : 0 < L) (hK : 0 < K₀) (hRp : ∀ N, 0 < R N)
    (hRt : Tendsto R atTop atTop) {g₁ g₂ : ℕ → (Fin d → ℤ) → ℝ} {F₁ F₂ : Freq d → ℝ} {α₁ α₂ a₁ a₂ A₁ A₂ : ℝ}
    {η₁ η₂ : (Fin d → ℤ) → ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha : a₁ + a₂ < d)
    (hF₁c : ContinuousOn F₁ (closedBall 0 2 \ {0})) (hF₂c : ContinuousOn F₂ (closedBall 0 2 \ {0}))
    (hF₁b : ∀ u ∈ closedBall (0 : Freq d) 2 \ {0}, |F₁ u| ≤ A₁ * ‖u‖ ^ (-a₁))
    (hF₂b : ∀ u ∈ closedBall (0 : Freq d) 2 \ {0}, |F₂ u| ≤ A₂ * ‖u‖ ^ (-a₂))
    (hF₁e : ∀ u, F₁ (-u) = F₁ u) (hF₂e : ∀ u, F₂ (-u) = F₂ u)
    (hη₁ : Tendsto η₁ cofinite (𝓝 0)) (hη₂ : Tendsto η₂ cofinite (𝓝 0))
    (hg₁ : ∀ N, ∀ m ∈ fullSet d L K₀ (R N),
      |g₁ N m - (R N)⁻¹ ^ α₁ * F₁ ((R N)⁻¹ • freqPt L m)| ≤ |η₁ m| * ‖freqPt L m‖ ^ (-a₁) * (R N)⁻¹ ^ (α₁ - a₁))
    (hg₂ : ∀ N, ∀ m ∈ fullSet d L K₀ (R N),
      |g₂ N m - (R N)⁻¹ ^ α₂ * F₂ ((R N)⁻¹ • freqPt L m)| ≤ |η₂ m| * ‖freqPt L m‖ ^ (-a₂) * (R N)⁻¹ ^ (α₂ - a₂)) :
    Tendsto (fun N => (R N)⁻¹ ^ ((d : ℝ) - (α₁ + α₂)) * ∑ m ∈ freqSet d L K₀ (R N), g₁ N m * g₂ N m) atTop
      (𝓝 ((L / (2 * π)) ^ d * (∫ u in closedBall (0 : Freq d) 1, F₁ u * F₂ u) / 2)) := by
  have hh : ∀ N, 0 < (R N)⁻¹ := fun N => inv_pos.2 (hRp N)
  have hh0 : Tendsto (fun N => (R N)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hRt
  set mn : (Fin d → ℤ) → ℝ := fun m => ‖freqPt L m‖
  -- the main sums
  have hFb : ∀ u ∈ closedBall (0 : Freq d) 2 \ {0}, |F₁ u * F₂ u| ≤ A₁ * A₂ * ‖u‖ ^ (-(a₁ + a₂)) := by
    intro u hu
    have hu0 : 0 < ‖u‖ := norm_pos_iff.2 hu.2
    rw [abs_mul, neg_add, Real.rpow_add hu0]
    calc |F₁ u| * |F₂ u| ≤ (A₁ * ‖u‖ ^ (-a₁)) * (A₂ * ‖u‖ ^ (-a₂)) :=
          mul_le_mul (hF₁b u hu) (hF₂b u hu) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hmain := (riemann_ball hd hL hK hRp hRt (add_nonneg ha₁ ha₂) ha (by positivity) (hF₁c.mul hF₂c)
    hFb).div_const 2
  have hmain' : Tendsto (fun N => (R N)⁻¹ ^ ((d : ℝ) - (α₁ + α₂)) * ∑ m ∈ freqSet d L K₀ (R N),
      ((R N)⁻¹ ^ α₁ * F₁ ((R N)⁻¹ • freqPt L m)) * ((R N)⁻¹ ^ α₂ * F₂ ((R N)⁻¹ • freqPt L m))) atTop
      (𝓝 ((L / (2 * π)) ^ d * (∫ u in closedBall (0 : Freq d) 1, F₁ u * F₂ u) / 2)) := by
    simp only [Pi.mul_apply] at hmain
    refine hmain.congr fun N => ?_
    have hN := hh N
    have hs1 : ∑ m ∈ freqSet d L K₀ (R N), ((R N)⁻¹ ^ α₁ * F₁ ((R N)⁻¹ • freqPt L m)) *
        ((R N)⁻¹ ^ α₂ * F₂ ((R N)⁻¹ • freqPt L m)) = (R N)⁻¹ ^ α₁ * (R N)⁻¹ ^ α₂ *
        ∑ m ∈ freqSet d L K₀ (R N), (F₁ * F₂) ((R N)⁻¹ • freqPt L m) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by simp only [Pi.mul_apply]; ring
    have hs2 : ∑ m ∈ freqSet d L K₀ (R N), (F₁ * F₂) ((R N)⁻¹ • freqPt L m) =
        (∑ m ∈ fullSet d L K₀ (R N), (F₁ * F₂) ((R N)⁻¹ • freqPt L m)) / 2 :=
      sum_freqSet_half hL hK (F := fun m => (F₁ * F₂) ((R N)⁻¹ • freqPt L m))
        (fun m => by simp only [Pi.mul_apply, freqPt_neg, smul_neg, hF₁e, hF₂e])
    have e : (R N)⁻¹ ^ ((d : ℝ) - (α₁ + α₂)) * ((R N)⁻¹ ^ α₁ * (R N)⁻¹ ^ α₂) = (R N)⁻¹ ^ (d : ℝ) := by
      rw [← Real.rpow_add hN, ← Real.rpow_add hN]; ring_nf
    rw [hs1, hs2, ← e]; simp only [Pi.mul_apply]; ring
  -- the error sums
  obtain ⟨M₁, hM₁0, hM₁⟩ := exists_abs_le_of_tendsto_cofinite hη₁
  obtain ⟨M₂, hM₂0, hM₂⟩ := exists_abs_le_of_tendsto_cofinite hη₂
  set η : (Fin d → ℤ) → ℝ := fun m => |η₁ m| * (A₂ + M₂) + A₁ * |η₂ m|
  have hη : Tendsto η cofinite (𝓝 0) := by
    have := ((hη₁.abs.mul_const (A₂ + M₂)).add (hη₂.abs.const_mul A₁))
    simpa [η] using this
  have hE := tendsto_err_sum hL hK (inv_pos.2 Real.pi_pos) (add_nonneg ha₁ ha₂) ha hη hh hh0
  have hrad : ∀ N, π⁻¹ * π / (R N)⁻¹ = R N := fun N => pi_inv_mul_pi_div_inv _ (hRp N)
  simp only [hrad] at hE
  have herr : Tendsto (fun N => (R N)⁻¹ ^ ((d : ℝ) - (α₁ + α₂)) * ∑ m ∈ freqSet d L K₀ (R N),
      (g₁ N m * g₂ N m - ((R N)⁻¹ ^ α₁ * F₁ ((R N)⁻¹ • freqPt L m)) * ((R N)⁻¹ ^ α₂ * F₂ ((R N)⁻¹ • freqPt L m)))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (Eventually.of_forall fun N => ?_) hE
    have hN := hh N
    have hw : 0 < (R N)⁻¹ ^ ((d : ℝ) - (α₁ + α₂)) := Real.rpow_pos_of_pos hN _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw]
    have hsub := freqSet_subset_fullSet (d := d) hL (K₀ := K₀) (R := R N)
    have hpt : ∀ m ∈ fullSet d L K₀ (R N), |g₁ N m * g₂ N m - ((R N)⁻¹ ^ α₁ * F₁ ((R N)⁻¹ • freqPt L m)) *
        ((R N)⁻¹ ^ α₂ * F₂ ((R N)⁻¹ • freqPt L m))| ≤ η m * mn m ^ (-(a₁ + a₂)) * (R N)⁻¹ ^ (α₁ + α₂ - (a₁ + a₂)) := by
      intro m hm
      have hm0 : 0 < mn m := lt_of_lt_of_le hK ((mem_fullSet hL).1 hm).1
      set m₁ := (R N)⁻¹ ^ α₁ * F₁ ((R N)⁻¹ • freqPt L m)
      set m₂ := (R N)⁻¹ ^ α₂ * F₂ ((R N)⁻¹ • freqPt L m)
      set p₁ := mn m ^ (-a₁) * (R N)⁻¹ ^ (α₁ - a₁)
      set p₂ := mn m ^ (-a₂) * (R N)⁻¹ ^ (α₂ - a₂)
      have hp₁ : 0 ≤ p₁ := by positivity
      have hp₂ : 0 ≤ p₂ := by positivity
      have e1 := hg₁ N m hm
      have e2 := hg₂ N m hm
      have hm₁ : |m₁| ≤ A₁ * p₁ := by
        have := abs_F_smul_le hL hK (hRp N) hm hF₁b
        simp only [m₁, p₁, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hN α₁)]
        calc (R N)⁻¹ ^ α₁ * |F₁ ((R N)⁻¹ • freqPt L m)| ≤ (R N)⁻¹ ^ α₁ * (A₁ * mn m ^ (-a₁) * (R N)⁻¹ ^ (-a₁)) :=
              mul_le_mul_of_nonneg_left this (by positivity)
          _ = A₁ * (mn m ^ (-a₁) * ((R N)⁻¹ ^ α₁ * (R N)⁻¹ ^ (-a₁))) := by ring
          _ = _ := by rw [← Real.rpow_add hN, ← sub_eq_add_neg]
      have hm₂ : |m₂| ≤ A₂ * p₂ := by
        have := abs_F_smul_le hL hK (hRp N) hm hF₂b
        simp only [m₂, p₂, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hN α₂)]
        calc (R N)⁻¹ ^ α₂ * |F₂ ((R N)⁻¹ • freqPt L m)| ≤ (R N)⁻¹ ^ α₂ * (A₂ * mn m ^ (-a₂) * (R N)⁻¹ ^ (-a₂)) :=
              mul_le_mul_of_nonneg_left this (by positivity)
          _ = A₂ * (mn m ^ (-a₂) * ((R N)⁻¹ ^ α₂ * (R N)⁻¹ ^ (-a₂))) := by ring
          _ = _ := by rw [← Real.rpow_add hN, ← sub_eq_add_neg]
      have e1' : |g₁ N m - m₁| ≤ |η₁ m| * p₁ := by simpa only [p₁, mul_assoc] using e1
      have e2' : |g₂ N m - m₂| ≤ |η₂ m| * p₂ := by simpa only [p₂, mul_assoc] using e2
      have hg2 : |g₂ N m| ≤ (A₂ + M₂) * p₂ := by
        have := abs_sub_abs_le_abs_sub (g₂ N m) m₂
        have : |η₂ m| * p₂ ≤ M₂ * p₂ := mul_le_mul_of_nonneg_right (hM₂ m) hp₂
        nlinarith
      have hpp : p₁ * p₂ = mn m ^ (-(a₁ + a₂)) * (R N)⁻¹ ^ (α₁ + α₂ - (a₁ + a₂)) := by
        simp only [p₁, p₂]
        rw [neg_add, Real.rpow_add hm0, show α₁ + α₂ - (a₁ + a₂) = (α₁ - a₁) + (α₂ - a₂) by ring,
          Real.rpow_add hN]; ring
      have hdec : g₁ N m * g₂ N m - m₁ * m₂ = (g₁ N m - m₁) * g₂ N m + m₁ * (g₂ N m - m₂) := by ring
      rw [hdec, show η m * mn m ^ (-(a₁ + a₂)) * (R N)⁻¹ ^ (α₁ + α₂ - (a₁ + a₂)) = η m * (p₁ * p₂) by
        rw [hpp]; ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have t1 : |g₁ N m - m₁| * |g₂ N m| ≤ (|η₁ m| * p₁) * ((A₂ + M₂) * p₂) :=
        mul_le_mul e1' hg2 (abs_nonneg _) (by positivity)
      have t2 : |m₁| * |g₂ N m - m₂| ≤ (A₁ * p₁) * (|η₂ m| * p₂) :=
        mul_le_mul hm₁ e2' (abs_nonneg _) (by positivity)
      have : η m * (p₁ * p₂) = (|η₁ m| * p₁) * ((A₂ + M₂) * p₂) + (A₁ * p₁) * (|η₂ m| * p₂) := by
        simp only [η]; ring
      linarith
    have hη0 : ∀ m, 0 ≤ η m := fun m => by simp only [η]; positivity
    calc (R N)⁻¹ ^ ((d : ℝ) - (α₁ + α₂)) * |∑ m ∈ freqSet d L K₀ (R N), (g₁ N m * g₂ N m -
          ((R N)⁻¹ ^ α₁ * F₁ ((R N)⁻¹ • freqPt L m)) * ((R N)⁻¹ ^ α₂ * F₂ ((R N)⁻¹ • freqPt L m)))|
        ≤ (R N)⁻¹ ^ ((d : ℝ) - (α₁ + α₂)) * ∑ m ∈ fullSet d L K₀ (R N),
            η m * mn m ^ (-(a₁ + a₂)) * (R N)⁻¹ ^ (α₁ + α₂ - (a₁ + a₂)) := by
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            ((Finset.sum_le_sum fun m hm => hpt m (hsub hm)).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => ?_))) hw.le
          have := hη0 m; positivity
      _ = (R N)⁻¹ ^ ((d : ℝ) - (a₁ + a₂)) * ∑ m ∈ fullSet d L K₀ (R N), |η m| * mn m ^ (-(a₁ + a₂)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [abs_of_nonneg (hη0 m)]
          have e : (R N)⁻¹ ^ ((d : ℝ) - (α₁ + α₂)) * (R N)⁻¹ ^ (α₁ + α₂ - (a₁ + a₂)) = (R N)⁻¹ ^ ((d : ℝ) - (a₁ + a₂)) := by
            rw [← Real.rpow_add hN]; ring_nf
          rw [← e]; ring
      _ = _ := rfl
  have hfin := herr.add hmain'
  rw [zero_add] at hfin
  refine hfin.congr fun N => ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  simp only [sub_add_cancel]

/-- **Normalized entries**: from the scaled Gram entries to `H̃_{12} → c₁₂/√(c₁₁c₂₂)`. -/
theorem ratio_tendsto {h : ℕ → ℝ} (hh : ∀ N, 0 < h N) {G₁₁ G₁₂ G₂₂ : ℕ → ℝ} {e₁ e₂ c₁₁ c₁₂ c₂₂ D : ℝ}
    (h₁₂ : Tendsto (fun N => h N ^ (D - (e₁ + e₂)) * G₁₂ N) atTop (𝓝 c₁₂))
    (h₁₁ : Tendsto (fun N => h N ^ (D - (e₁ + e₁)) * G₁₁ N) atTop (𝓝 c₁₁))
    (h₂₂ : Tendsto (fun N => h N ^ (D - (e₂ + e₂)) * G₂₂ N) atTop (𝓝 c₂₂))
    (hc₁ : 0 < c₁₁) (hc₂ : 0 < c₂₂) (hG₁ : ∀ N, 0 ≤ G₁₁ N) :
    Tendsto (fun N => G₁₂ N / (√(G₁₁ N) * √(G₂₂ N))) atTop (𝓝 (c₁₂ / √(c₁₁ * c₂₂))) := by
  have hne : √(c₁₁ * c₂₂) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hlim := h₁₂.div (h₁₁.mul h₂₂).sqrt hne
  refine hlim.congr fun N => ?_
  have hN := hh N
  set w := h N ^ (D - (e₁ + e₂))
  set A := h N ^ (D - (e₁ + e₁))
  set B := h N ^ (D - (e₂ + e₂))
  have hw : 0 < w := Real.rpow_pos_of_pos hN _
  have hAB : A * B = w ^ 2 := by
    simp only [A, B, w]
    rw [← Real.rpow_add hN, ← Real.rpow_natCast, ← Real.rpow_mul hN.le]; congr 1; push_cast; ring
  have e2 : A * G₁₁ N * (B * G₂₂ N) = w ^ 2 * (G₁₁ N * G₂₂ N) := by rw [← hAB]; ring
  show w * G₁₂ N / √(A * G₁₁ N * (B * G₂₂ N)) = _
  rw [e2, Real.sqrt_mul (by positivity), Real.sqrt_sq hw.le, Real.sqrt_mul (hG₁ N), mul_div_mul_left _ _ hw.ne']

end Riemann

/-! ### Riemann sums with eventual, half-lattice error bounds -/

section Riemann

variable {L K₀ : ℝ} {R : ℕ → ℝ}

/-- `cross_tendsto` with the error bounds required only on `𝒦_N` and only eventually in `N`. -/
theorem cross_tendsto_ev (hd : 0 < d) (hL : 0 < L) (hK : 0 < K₀) (hRp : ∀ N, 0 < R N)
    (hRt : Tendsto R atTop atTop) {g₁ g₂ : ℕ → (Fin d → ℤ) → ℝ} {F₁ F₂ : Freq d → ℝ} {α₁ α₂ a₁ a₂ A₁ A₂ : ℝ}
    {η₁ η₂ : (Fin d → ℤ) → ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha : a₁ + a₂ < d)
    (hF₁c : ContinuousOn F₁ (closedBall 0 2 \ {0})) (hF₂c : ContinuousOn F₂ (closedBall 0 2 \ {0}))
    (hF₁b : ∀ u ∈ closedBall (0 : Freq d) 2 \ {0}, |F₁ u| ≤ A₁ * ‖u‖ ^ (-a₁))
    (hF₂b : ∀ u ∈ closedBall (0 : Freq d) 2 \ {0}, |F₂ u| ≤ A₂ * ‖u‖ ^ (-a₂))
    (hF₁e : ∀ u, F₁ (-u) = F₁ u) (hF₂e : ∀ u, F₂ (-u) = F₂ u)
    (hη₁ : Tendsto η₁ cofinite (𝓝 0)) (hη₂ : Tendsto η₂ cofinite (𝓝 0))
    (hg₁ : ∀ᶠ N in atTop, ∀ m ∈ freqSet d L K₀ (R N),
      |g₁ N m - (R N)⁻¹ ^ α₁ * F₁ ((R N)⁻¹ • freqPt L m)| ≤ |η₁ m| * ‖freqPt L m‖ ^ (-a₁) * (R N)⁻¹ ^ (α₁ - a₁))
    (hg₂ : ∀ᶠ N in atTop, ∀ m ∈ freqSet d L K₀ (R N),
      |g₂ N m - (R N)⁻¹ ^ α₂ * F₂ ((R N)⁻¹ • freqPt L m)| ≤ |η₂ m| * ‖freqPt L m‖ ^ (-a₂) * (R N)⁻¹ ^ (α₂ - a₂)) :
    Tendsto (fun N => (R N)⁻¹ ^ ((d : ℝ) - (α₁ + α₂)) * ∑ m ∈ freqSet d L K₀ (R N), g₁ N m * g₂ N m) atTop
      (𝓝 ((L / (2 * π)) ^ d * (∫ u in closedBall (0 : Freq d) 1, F₁ u * F₂ u) / 2)) := by
  classical
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hg₁.and hg₂)
  set G₁ : ℕ → (Fin d → ℤ) → ℝ := fun N m =>
    if N₀ ≤ N ∧ m ∈ freqSet d L K₀ (R N) then g₁ N m else (R N)⁻¹ ^ α₁ * F₁ ((R N)⁻¹ • freqPt L m)
  set G₂ : ℕ → (Fin d → ℤ) → ℝ := fun N m =>
    if N₀ ≤ N ∧ m ∈ freqSet d L K₀ (R N) then g₂ N m else (R N)⁻¹ ^ α₂ * F₂ ((R N)⁻¹ • freqPt L m)
  have hG₁ : ∀ N, ∀ m ∈ fullSet d L K₀ (R N),
      |G₁ N m - (R N)⁻¹ ^ α₁ * F₁ ((R N)⁻¹ • freqPt L m)| ≤ |η₁ m| * ‖freqPt L m‖ ^ (-a₁) * (R N)⁻¹ ^ (α₁ - a₁) := by
    intro N m _
    simp only [G₁]
    split_ifs with h
    · exact (hN₀ N h.1).1 m h.2
    · rw [sub_self, abs_zero]; have := hRp N; positivity
  have hG₂ : ∀ N, ∀ m ∈ fullSet d L K₀ (R N),
      |G₂ N m - (R N)⁻¹ ^ α₂ * F₂ ((R N)⁻¹ • freqPt L m)| ≤ |η₂ m| * ‖freqPt L m‖ ^ (-a₂) * (R N)⁻¹ ^ (α₂ - a₂) := by
    intro N m _
    simp only [G₂]
    split_ifs with h
    · exact (hN₀ N h.1).2 m h.2
    · rw [sub_self, abs_zero]; have := hRp N; positivity
  refine (cross_tendsto hd hL hK hRp hRt hA₁ hA₂ ha₁ ha₂ ha hF₁c hF₂c hF₁b hF₂b hF₁e hF₂e hη₁ hη₂ hG₁ hG₂).congr'
    ?_
  filter_upwards [eventually_ge_atTop N₀] with N hN
  congr 1
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [G₁, G₂, hN, hm, and_self, ite_true]

/-- The radial clamp `v ↦ min(1, |v|⁻¹)v` onto the closed unit ball. -/
noncomputable def clampB (v : Freq d) : Freq d := min 1 ‖v‖⁻¹ • v

lemma clampB_of_le {v : Freq d} (hv : ‖v‖ ≤ 1) : clampB v = v := by
  rcases eq_or_ne v 0 with rfl | h0
  · simp [clampB]
  · have : 1 ≤ ‖v‖⁻¹ := one_le_inv₀ (norm_pos_iff.2 h0) |>.2 hv
    simp [clampB, min_eq_left this]

lemma norm_clampB (v : Freq d) : ‖clampB v‖ = min ‖v‖ 1 := by
  rcases eq_or_ne v 0 with rfl | h0
  · simp [clampB]
  · have hp : 0 < ‖v‖ := norm_pos_iff.2 h0
    rw [clampB, norm_smul, Real.norm_of_nonneg (le_min zero_le_one (inv_nonneg.2 hp.le))]
    rcases le_total ‖v‖ 1 with h | h
    · rw [min_eq_left ((one_le_inv₀ hp).2 h), min_eq_left h, one_mul]
    · rw [min_eq_right (inv_le_one_of_one_le₀ h), min_eq_right h, inv_mul_cancel₀ hp.ne']

lemma clampB_ne_zero {v : Freq d} (hv : v ≠ 0) : clampB v ≠ 0 := by
  intro h
  have := norm_clampB v
  rw [h, norm_zero] at this
  have hp : 0 < ‖v‖ := norm_pos_iff.2 hv
  have : 0 < min ‖v‖ 1 := lt_min hp one_pos
  linarith

lemma clampB_neg (v : Freq d) : clampB (-v) = -clampB v := by simp [clampB]

lemma continuousOn_clampB : ContinuousOn (clampB (d := d)) {v | v ≠ 0} := by
  refine (continuous_min.comp_continuousOn (continuousOn_const.prodMk
    (continuous_norm.continuousOn.inv₀ fun v hv => norm_ne_zero_iff.2 hv))).smul
    continuousOn_id

/-- The scaled profile `v ↦ G(r·clamp(v))` on `{0 < |v| ≤ 2}`. -/
noncomputable def profS (r : ℝ) (G : Freq d → ℝ) (v : Freq d) : ℝ := G (r • clampB v)

lemma profS_of_le {r : ℝ} {G : Freq d → ℝ} {v : Freq d} (hv : ‖v‖ ≤ 1) : profS r G v = G (r • v) := by
  rw [profS, clampB_of_le hv]

/-- **The scaled profile**: continuity, power bound and evenness transfer from `G` on `{0 < |u| ≤ r}`. -/
theorem profS_props {r : ℝ} (hr : 0 < r) {G : Freq d → ℝ} {A a : ℝ} (hA : 0 ≤ A) (ha : 0 ≤ a)
    (hGc : ContinuousOn G (closedBall 0 r \ {0}))
    (hGb : ∀ u ∈ closedBall (0 : Freq d) r \ {0}, |G u| ≤ A * ‖u‖ ^ (-a)) :
    ContinuousOn (profS r G) (closedBall 0 2 \ {0}) ∧
      ∀ v ∈ closedBall (0 : Freq d) 2 \ {0}, |profS r G v| ≤ A * r ^ (-a) * 2 ^ a * ‖v‖ ^ (-a) := by
  have hmaps : ∀ v : Freq d, v ≠ 0 → r • clampB v ∈ closedBall (0 : Freq d) r \ {0} := by
    intro v hv
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr.le, norm_clampB]
      nlinarith [min_le_right ‖v‖ 1]
    · simp only [Set.mem_singleton_iff, smul_eq_zero, not_or]
      exact ⟨hr.ne', clampB_ne_zero hv⟩
  refine ⟨?_, ?_⟩
  · have hc : ContinuousOn (fun v : Freq d => r • clampB v) (closedBall 0 2 \ {0}) :=
      (continuousOn_clampB.mono fun v (hv : v ∈ closedBall (0 : Freq d) 2 \ {0}) => (show v ≠ 0 from hv.2)).const_smul r
    exact hGc.comp hc fun v hv => hmaps v hv.2
  · intro v hv
    have hv0 : v ≠ 0 := hv.2
    have hvp : 0 < ‖v‖ := norm_pos_iff.2 hv0
    have hv2 : ‖v‖ ≤ 2 := mem_closedBall_zero_iff.1 hv.1
    have h1 := hGb _ (hmaps v hv0)
    rw [norm_smul, Real.norm_of_nonneg hr.le, norm_clampB, Real.mul_rpow hr.le (le_min hvp.le zero_le_one)] at h1
    refine h1.trans ?_
    have hm : 0 < min ‖v‖ 1 := lt_min hvp one_pos
    -- `min(|v|,1)^{-a} ≤ 2^a|v|^{-a}` for `|v| ≤ 2`
    have key : min ‖v‖ 1 ^ (-a) ≤ 2 ^ a * ‖v‖ ^ (-a) := by
      rcases le_total ‖v‖ 1 with h | h
      · rw [min_eq_left h]
        have : (1 : ℝ) ≤ 2 ^ a := Real.one_le_rpow (by norm_num) ha
        nlinarith [Real.rpow_nonneg hvp.le (-a)]
      · rw [min_eq_right h, Real.one_rpow, Real.rpow_neg hvp.le, ← div_eq_mul_inv,
          le_div_iff₀ (Real.rpow_pos_of_pos hvp _), one_mul]
        exact Real.rpow_le_rpow hvp.le hv2 ha
    calc A * (r ^ (-a) * min ‖v‖ 1 ^ (-a)) ≤ A * (r ^ (-a) * (2 ^ a * ‖v‖ ^ (-a))) := by
          gcongr
      _ = A * r ^ (-a) * 2 ^ a * ‖v‖ ^ (-a) := by ring

lemma profS_neg {r : ℝ} {G : Freq d → ℝ} (hG : ∀ u, G (-u) = G u) (v : Freq d) :
    profS r G (-v) = profS r G v := by
  simp only [profS, clampB_neg, smul_neg, hG]

/-- Normalized ratios are invariant under positive rescalings. -/
lemma ratio_alg {κ sx sy I12 I11 I22 : ℝ} (hκ : 0 < κ) (hx : 0 < sx) (hy : 0 < sy) (_h11 : 0 ≤ I11)
    (_h22 : 0 ≤ I22) :
    κ * (sx * sy * I12) / √((κ * (sx * sx * I11)) * (κ * (sy * sy * I22))) = I12 / √(I11 * I22) := by
  have e : (κ * (sx * sx * I11)) * (κ * (sy * sy * I22)) = (κ * sx * sy) ^ 2 * (I11 * I22) := by ring
  rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
    show κ * (sx * sy * I12) = (κ * sx * sy) * I12 by ring, mul_div_mul_left _ _ (by positivity)]

end Riemann

end GaussianLean
