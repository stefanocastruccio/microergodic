import Mathlib
import GaussianLean.Fourier.Tiling
import GaussianLean.Lattice.HalfLattice

/-!
# Lemma `lem:lattice` (Lattice sums), first display, on the paper's `𝒦_N` and `Ω_N`
(paper: Lemma `lem:lattice`)

The paper: `ρ = √d π/L` is the half-diagonal of the cells `Q_k = k + (2π/L)[-½,½)^d`,
`Ω_N = {ω ∈ ℍ : K₀ ≤ |ω| ≤ N}`, `ℍ = {ω₁ > 0}`, `K₀ > 2ρ`, `F` is `C¹` on `{|ω| ≥ K₀ - 2ρ}`. Then
`|∑_{k ∈ 𝒦_N} F(k) - (L/2π)^d ∫_{Ω_N} F| ≤ ρ ∑_{k ∈ 𝒦_N} sup_{Q_k}|∇F| + ∑_{k : dist(k, ∂Ω_N) ≤ ρ} sup_{Q_k}|F|`.

`lem_lattice_paper` instantiates `lattice_sum_comparison_cells` (`Fourier.Tiling`) to `𝒦_N = freqSet d L K₀ N` (the
lexicographically positive half lattice) and `Ω_N = OmegaN hd K₀ N`. The work is checking the three geometric
hypotheses: cells whose ball lies in `Ω_N` are in `𝒦_N`; every `k ∈ 𝒦_N` is within `ρ` of `Ω_N` (`k₁ ≥ 0`; push `k`
off the hyperplane and rescale to the same norm, `exists_OmegaN_near`); and all cells used lie in the annulus
`{K₀ - 2ρ ≤ |ω| ≤ N + 2ρ}`, where `F` is differentiable, hence integrable.
Differences in form: `F` need only be differentiable (not `C¹`) on `{|ω| ≥ K₀ - 2ρ}`; the gradient bound `G_k` is
taken over the closed ball `B(k, ρ) ⊇ Q_k` (the paper: `sup_{Q_k}`); the boundary index set is the finite set `B`
of the `k` with `B(k, ρ) ∩ ∂Ω_N ≠ ∅` (i.e. `dist(k, ∂Ω_N) ≤ ρ`), given as a `Finset` with that membership criterion, and `Fs_k ≥ sup_{Q_k}|F|`.
The "in particular" rate `C A e_{d-1-s}(N)` for `F = |ω|^{-s}φ` is not restated here; its lattice counts are
`Lattice.Counting` (`sum_rpow_ball_le`, `shell_sum_le`, `slab_sum_le`).
-/

open MeasureTheory Metric Set
open scoped Real

noncomputable section

namespace GaussianLean

variable {d : ℕ}

/-- `Ω_N = {ω : ω₁ > 0, K₀ ≤ |ω| ≤ N}`. -/
def OmegaN (hd : 0 < d) (K₀ N : ℝ) : Set (Freq d) :=
  {ω | 0 < ω ⟨0, hd⟩ ∧ K₀ ≤ ‖ω‖ ∧ ‖ω‖ ≤ N}

lemma continuous_coord (i : Fin d) : Continuous fun ω : Freq d => ω i := by fun_prop

lemma measurableSet_OmegaN (hd : 0 < d) (K₀ N : ℝ) : MeasurableSet (OmegaN hd K₀ N) := by
  have h1 : IsOpen {ω : Freq d | 0 < ω ⟨0, hd⟩} := isOpen_lt continuous_const (continuous_coord _)
  have h2 : IsClosed {ω : Freq d | K₀ ≤ ‖ω‖ ∧ ‖ω‖ ≤ N} :=
    (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  have : OmegaN hd K₀ N = {ω : Freq d | 0 < ω ⟨0, hd⟩} ∩ {ω : Freq d | K₀ ≤ ‖ω‖ ∧ ‖ω‖ ≤ N} := by
    ext ω; simp [OmegaN]
  rw [this]; exact h1.measurableSet.inter h2.measurableSet

lemma closure_OmegaN_subset (hd : 0 < d) (K₀ N : ℝ) :
    closure (OmegaN hd K₀ N) ⊆ {ω : Freq d | K₀ ≤ ‖ω‖ ∧ ‖ω‖ ≤ N} :=
  closure_minimal (fun _ hω => ⟨hω.2.1, hω.2.2⟩)
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))

/-- A point `k` with `k₁ ≥ 0`, `K₀ ≤ |k| ≤ N` lies within `ρ > 0` of `Ω_N`. -/
lemma exists_OmegaN_near (hd : 0 < d) {K₀ N ρ : ℝ} (hρ : 0 < ρ) (hK : 0 < K₀) {k : Freq d}
    (hk0 : 0 ≤ k ⟨0, hd⟩) (hk1 : K₀ ≤ ‖k‖) (hk2 : ‖k‖ ≤ N) :
    ∃ p ∈ OmegaN hd K₀ N, dist p k ≤ ρ := by
  set i0 : Fin d := ⟨0, hd⟩
  set t := ρ / 2 with ht
  have ht0 : 0 < t := by positivity
  set e : Freq d := EuclideanSpace.single i0 (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  have he0 : e i0 = 1 := by simp [e]
  set v := k + t • e
  have hv0 : v i0 = k i0 + t := by simp [v, he0]
  have hvpos : 0 < ‖v‖ := lt_of_lt_of_le (by linarith : 0 < v i0) ((le_abs_self _).trans (abs_apply_le_norm v i0))
  have hkv : |‖k‖ - ‖v‖| ≤ t := by
    have := abs_norm_sub_norm_le k v
    have e2 : k - v = -(t • e) := by simp [v]
    rw [e2, norm_neg, norm_smul, he, Real.norm_of_nonneg ht0.le, mul_one] at this
    exact this
  have hk0' : 0 < ‖k‖ := hK.trans_le hk1
  set lam := ‖k‖ / ‖v‖
  have hlam : 0 < lam := div_pos hk0' hvpos
  refine ⟨lam • v, ⟨?_, ?_, ?_⟩, ?_⟩
  · show 0 < (lam • v) i0
    simp only [PiLp.smul_apply, smul_eq_mul, hv0]
    exact mul_pos hlam (by linarith)
  · rw [norm_smul, Real.norm_of_nonneg hlam.le, div_mul_cancel₀ _ hvpos.ne']; exact hk1
  · rw [norm_smul, Real.norm_of_nonneg hlam.le, div_mul_cancel₀ _ hvpos.ne']; exact hk2
  · rw [dist_eq_norm]
    have e1 : lam • v - k = (lam • v - v) + t • e := by simp [v]; abel
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    have e3 : lam • v - v = (lam - 1) • v := by rw [sub_smul, one_smul]
    rw [e3, norm_smul, norm_smul, he, Real.norm_of_nonneg ht0.le, mul_one, Real.norm_eq_abs]
    have e4 : |lam - 1| * ‖v‖ = |‖k‖ - ‖v‖| := by
      rw [← abs_of_pos hvpos, ← abs_mul, abs_of_pos hvpos]
      congr 1; simp only [lam]; field_simp
    rw [e4]; linarith

/-- **Lemma `lem:lattice` (Lattice sums), first display.** Here `ρ = (2π/L)√d/2 = √d π/L`. -/
theorem lem_lattice_paper (hd : 0 < d) {L K₀ N : ℝ} (hL : 0 < L)
    (hK : 2 * (2 * π / L * √d / 2) < K₀) {F : Freq d → ℝ}
    (hFd : ∀ ω : Freq d, K₀ - 2 * (2 * π / L * √d / 2) ≤ ‖ω‖ → DifferentiableAt ℝ F ω)
    (G Fs : (Fin d → ℤ) → ℝ)
    (hG : ∀ m ∈ freqSet d L K₀ N, ∀ ω ∈ closedBall (freqPt L m) (2 * π / L * √d / 2), ‖fderiv ℝ F ω‖ ≤ G m)
    (B : Finset (Fin d → ℤ))
    (hB : ∀ m, (closedBall (freqPt L m) (2 * π / L * √d / 2) ∩ frontier (OmegaN hd K₀ N)).Nonempty ↔ m ∈ B)
    (hFs : ∀ m ∈ B, ∀ ω ∈ latticeCell d (2 * π / L) m, |F ω| ≤ Fs m) :
    |∑ m ∈ freqSet d L K₀ N, F (freqPt L m) - (L / (2 * π)) ^ d * ∫ ω in OmegaN hd K₀ N, F ω| ≤
      (2 * π / L * √d / 2) * ∑ m ∈ freqSet d L K₀ N, G m + ∑ m ∈ B, Fs m := by
  set a := 2 * π / L with ha_def
  have ha : 0 < a := by positivity
  set ρ := a * √d / 2 with hρ_def
  have hρ : 0 < ρ := by
    have : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
    positivity
  set Ω := OmegaN hd K₀ N
  set W : Set (Freq d) := {ω | K₀ - 2 * ρ ≤ ‖ω‖ ∧ ‖ω‖ ≤ N + 2 * ρ}
  have hK0 : 0 < K₀ := by linarith
  have hcellW : ∀ m : Fin d → ℤ, K₀ - ρ ≤ ‖freqPt L m‖ → ‖freqPt L m‖ ≤ N + ρ →
      latticeCell d a m ⊆ W := by
    intro m h1 h2 ω hω
    have hb := latticeCell_subset_closedBall ha m hω
    rw [mem_closedBall, dist_eq_norm] at hb
    have h3 := norm_sub_norm_le ω (lcPt d a m)
    have h4 := norm_sub_norm_le (lcPt d a m) ω
    rw [norm_sub_rev] at h4
    change ‖ω‖ - ‖freqPt L m‖ ≤ _ at h3
    change ‖freqPt L m‖ - ‖ω‖ ≤ _ at h4
    exact ⟨by linarith, by linarith⟩
  have hmemS : ∀ m ∈ freqSet d L K₀ N, K₀ ≤ ‖freqPt L m‖ ∧ ‖freqPt L m‖ ≤ N := fun m hm =>
    ⟨((mem_freqSet hL).1 hm).2.1, ((mem_freqSet hL).1 hm).2.2⟩
  have hWcpt : IsCompact W := by
    refine (isCompact_closedBall (0 : Freq d) (N + 2 * ρ)).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)) ?_
    intro ω hω; rw [mem_closedBall_zero_iff]; exact hω.2
  have hFint : IntegrableOn F W :=
    (ContinuousOn.integrableOn_compact hWcpt fun ω hω => (hFd ω hω.1).continuousAt.continuousWithinAt)
  have hΩW : Ω ⊆ W := fun ω hω => ⟨by linarith [hω.2.1], by linarith [hω.2.2]⟩
  have h := lattice_sum_comparison_cells ha (measurableSet_OmegaN hd K₀ N) (freqSet d L K₀ N) B
    ?_ ?_ (fun m hm => (hB m).1 hm) hFint hΩW
    (fun m hm => hcellW m (by linarith [(hmemS m hm).1]) (by linarith [(hmemS m hm).2])) ?_ G Fs ?_ hFs
  · have e : (a ^ d)⁻¹ = (L / (2 * π)) ^ d := by rw [ha_def, ← inv_pow, inv_div]
    rw [← e]; exact h
  · -- cells whose ball lies in `Ω_N` belong to `𝒦_N`
    intro m hm
    have hc : lcPt d a m ∈ Ω := hm (mem_closedBall_self hρ.le)
    obtain ⟨h0, h1, h2⟩ := hc
    rw [mem_freqSet hL]
    refine ⟨⟨⟨0, hd⟩, ?_, fun j hj => absurd (Fin.lt_def.1 hj) (Nat.not_lt_zero _)⟩, h1, h2⟩
    have : lcPt d a m ⟨0, hd⟩ = a * (m ⟨0, hd⟩ : ℝ) := rfl
    rw [this] at h0
    exact_mod_cast (pos_of_mul_pos_right h0 ha.le)
  · -- every `k ∈ 𝒦_N` is within `ρ` of `Ω_N`
    intro m hm
    obtain ⟨⟨i, hi, hj⟩, h1, h2⟩ := (mem_freqSet hL).1 hm
    have hm0 : (0 : ℤ) ≤ m ⟨0, hd⟩ := by
      by_cases hi0 : i = ⟨0, hd⟩
      · subst hi0; exact hi.le
      · have : (⟨0, hd⟩ : Fin d) < i := by
          rcases i with ⟨i, hi'⟩
          simp only [Fin.mk.injEq] at hi0
          exact Fin.mk_lt_mk.2 (Nat.pos_of_ne_zero hi0)
        rw [hj _ this]
    have hk0 : 0 ≤ (freqPt L m) ⟨0, hd⟩ := by
      have : (freqPt L m) ⟨0, hd⟩ = a * (m ⟨0, hd⟩ : ℝ) := rfl
      rw [this]; exact mul_nonneg ha.le (by exact_mod_cast hm0)
    obtain ⟨p, hp, hpd⟩ := exists_OmegaN_near hd hρ hK0 hk0 h1 h2
    exact ⟨p, mem_closedBall.2 hpd, subset_closure hp⟩
  · -- boundary cells lie in `W`
    intro m hm
    obtain ⟨x, hx1, hx2⟩ := (hB m).2 hm
    obtain ⟨hxK, hxN⟩ := closure_OmegaN_subset hd K₀ N (frontier_subset_closure hx2)
    rw [mem_closedBall, dist_eq_norm] at hx1
    have h3 := norm_sub_norm_le x (freqPt L m)
    have h4 := norm_sub_norm_le (freqPt L m) x
    rw [norm_sub_rev] at h4
    exact hcellW m (by linarith) (by linarith)
  · -- the gradient sum
    intro m hm
    have hk := hmemS m hm
    have hD : ∀ x ∈ closedBall (freqPt L m) ρ, K₀ - 2 * ρ ≤ ‖x‖ := by
      intro x hx
      rw [mem_closedBall, dist_eq_norm] at hx
      have h4 := norm_sub_norm_le (freqPt L m) x
      rw [norm_sub_rev] at h4
      linarith [hk.1]
    have hG0 : 0 ≤ G m := (norm_nonneg _).trans (hG m hm _ (mem_closedBall_self hρ.le))
    exact oscillation_le_of_fderiv (convex_closedBall _ _) (mem_closedBall_self hρ.le)
      (latticeCell_subset_closedBall ha m) (fun x hx => hFd x (hD x hx)) (hG m hm)
      (latticeCell_subset_closedBall ha m) hG0

end GaussianLean
