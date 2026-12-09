import Mathlib
import GaussianLean.Lattice.PSeries

/-!
# Localized Fourier analysis III: Schur test and the Bessel bound for almost-orthogonal families
(paper: singularity half of Theorem `thm:dichotomy`, *Bessel bound*:
"the Gram matrix `(⟨𝐞_k, 𝐞_ℓ⟩)` has entries bounded by `C_M{(1+|k-ℓ|)^{-M} + (1+|k+ℓ|)^{-M}}`. By the Schur test it
is bounded on `ℓ²(𝒦₊)`, with norm `B_*` say, so `∑_k |⟨𝐞_k, x⟩|² ≤ B_* ‖x‖²`")

## Main results
* `bessel_of_row_sum`: in a real inner product space, if the Gram matrix of `(e_k)_{k ∈ s}` has absolute row sums
  `≤ B`, then `∑_{k ∈ s} ⟨e_k, x⟩² ≤ B ‖x‖²` (Schur test + duality, proved directly).
* `summable_one_add_norm_lattice`: `∑_{m ∈ ℤ^d} (1+|a m|)^{-M} < ∞` for `M > d`.
* `row_sum_lattice_le`: lattice row sums of `(1+|a(m-m')|)^{-M} + (1+|a(m+m')|)^{-M}` are bounded by
  `2 ∑_j (1+|a j|)^{-M}`, uniformly in `m` and in the finite set.
-/

open Real Finset

noncomputable section

namespace GaussianLean

/-! ### Schur test and duality -/

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open scoped RealInnerProductSpace

/-- **Schur test + duality.** If `∑_{ℓ ∈ s} |⟨e_k, e_ℓ⟩| ≤ B` for every `k ∈ s`, then
`∑_{k ∈ s} ⟨e_k, x⟩² ≤ B ‖x‖²` for every `x`. -/
theorem bessel_of_row_sum {κ : Type*} (e : κ → H) (s : Finset κ) {B : ℝ} (hB : 0 ≤ B)
    (hrow : ∀ k ∈ s, ∑ ℓ ∈ s, |⟪e k, e ℓ⟫| ≤ B) (x : H) :
    ∑ k ∈ s, ⟪e k, x⟫ ^ 2 ≤ B * ‖x‖ ^ 2 := by
  set c : κ → ℝ := fun k => ⟪e k, x⟫
  set T := ∑ k ∈ s, c k ^ 2
  set y : H := ∑ k ∈ s, c k • e k
  have hT0 : 0 ≤ T := sum_nonneg fun k _ => sq_nonneg _
  have hyx : ⟪y, x⟫ = T := by
    simp only [y, sum_inner, inner_smul_left, conj_trivial, T, c, sq]
  have hyy : ⟪y, y⟫ = ∑ k ∈ s, ∑ ℓ ∈ s, c k * c ℓ * ⟪e k, e ℓ⟫ := by
    simp only [y, sum_inner, inner_sum, inner_smul_left, inner_smul_right, conj_trivial, mul_sum]
    refine sum_congr rfl fun k _ => sum_congr rfl fun ℓ _ => ?_
    rw [real_inner_comm (e k) (e ℓ)]; ring
  -- Schur: `∑∑ c_k c_ℓ G_kℓ ≤ B ∑ c_k²`
  have hschur : ⟪y, y⟫ ≤ B * T := by
    rw [hyy]
    have h1 : ∀ k ℓ, c k * c ℓ * ⟪e k, e ℓ⟫ ≤ (c k ^ 2 / 2) * |⟪e k, e ℓ⟫| +
        (c ℓ ^ 2 / 2) * |⟪e ℓ, e k⟫| := by
      intro k ℓ
      rw [real_inner_comm (e k) (e ℓ)]
      have := le_abs_self (c k * c ℓ * ⟪e k, e ℓ⟫)
      rw [abs_mul, abs_mul] at this
      have h2 : |c k| * |c ℓ| ≤ c k ^ 2 / 2 + c ℓ ^ 2 / 2 := by
        nlinarith [sq_nonneg (|c k| - |c ℓ|), sq_abs (c k), sq_abs (c ℓ)]
      have h3 : |c k| * |c ℓ| * |⟪e k, e ℓ⟫| ≤ (c k ^ 2 / 2 + c ℓ ^ 2 / 2) * |⟪e k, e ℓ⟫| :=
        mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
      linarith
    calc ∑ k ∈ s, ∑ ℓ ∈ s, c k * c ℓ * ⟪e k, e ℓ⟫
        ≤ ∑ k ∈ s, ∑ ℓ ∈ s, ((c k ^ 2 / 2) * |⟪e k, e ℓ⟫| + (c ℓ ^ 2 / 2) * |⟪e ℓ, e k⟫|) :=
          sum_le_sum fun k _ => sum_le_sum fun ℓ _ => h1 k ℓ
      _ = ∑ k ∈ s, (c k ^ 2 / 2) * ∑ ℓ ∈ s, |⟪e k, e ℓ⟫| +
            ∑ ℓ ∈ s, (c ℓ ^ 2 / 2) * ∑ k ∈ s, |⟪e ℓ, e k⟫| := by
          simp only [sum_add_distrib, mul_sum]
          congr 1
          exact sum_comm
      _ ≤ ∑ k ∈ s, (c k ^ 2 / 2) * B + ∑ ℓ ∈ s, (c ℓ ^ 2 / 2) * B := by
          apply add_le_add
          · exact sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hrow k hk) (by positivity)
          · exact sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hrow k hk) (by positivity)
      _ = B * T := by
          simp only [T, mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun k _ => by ring
  -- duality
  have hcs : T ^ 2 ≤ ⟪y, y⟫ * ‖x‖ ^ 2 := by
    rw [← hyx, real_inner_self_eq_norm_sq]
    have := abs_real_inner_le_norm y x
    rw [← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  rcases hT0.lt_or_eq with hT | hT
  · have : T ^ 2 ≤ B * T * ‖x‖ ^ 2 :=
      hcs.trans (mul_le_mul_of_nonneg_right hschur (sq_nonneg _))
    have h' : T * T ≤ T * (B * ‖x‖ ^ 2) := by nlinarith
    exact le_of_mul_le_mul_left h' hT
  · rw [← hT]
    exact mul_nonneg hB (sq_nonneg _)

end Hilbert

/-! ### Lattice row sums -/

lemma latticePt_sub {d : ℕ} (a : ℝ) (m m' : Fin d → ℤ) :
    latticePt d a m - latticePt d a m' = latticePt d a (m - m') := by
  ext i; simp [latticePt]; ring

lemma latticePt_add {d : ℕ} (a : ℝ) (m m' : Fin d → ℤ) :
    latticePt d a m + latticePt d a m' = latticePt d a (m + m') := by
  ext i; simp [latticePt]; ring

/-- `∑_{m ∈ ℤ^d} (1+|a m|)^{-M} < ∞` for `M > d`. -/
theorem summable_one_add_norm_lattice {d : ℕ} {a : ℝ} (ha : 0 < a) {M : ℝ} (hM : (d : ℝ) < M) :
    Summable (fun m : Fin d → ℤ => (1 + ‖latticePt d a m‖) ^ (-M)) := by
  have hs := summable_lattice_rpow_all ha (r := -M) (by linarith)
  refine Summable.of_norm_bounded_eventually hs ?_
  have : {m : Fin d → ℤ | m ≠ 0} ∈ Filter.cofinite := by
    simp [Filter.mem_cofinite]
  filter_upwards [this] with m hm
  have hpos : 0 < ‖latticePt d a m‖ := by
    apply norm_pos_iff.2
    intro h0
    apply hm
    funext i
    have := congrArg (fun v => v i) h0
    simp [latticePt] at this
    rcases this with h | h
    · exact absurd h ha.ne'
    · simpa using h
  rw [Real.norm_eq_abs, abs_of_pos (rpow_pos_of_pos (by positivity) _)]
  exact rpow_le_rpow_of_nonpos hpos (by linarith) (by linarith)

/-- The lattice constant `S_M = ∑_{j ∈ ℤ^d} (1+|a j|)^{-M}`. -/
def latticeConst (d : ℕ) (a M : ℝ) : ℝ := ∑' j : Fin d → ℤ, (1 + ‖latticePt d a j‖) ^ (-M)

/-- Row sums of `(1+|a(m-m')|)^{-M}` over any finite set are at most `S_M`. -/
lemma row_sum_sub_le {d : ℕ} {a : ℝ} (ha : 0 < a) {M : ℝ} (hM : (d : ℝ) < M)
    (s : Finset (Fin d → ℤ)) (m : Fin d → ℤ) :
    ∑ m' ∈ s, (1 + ‖latticePt d a (m - m')‖) ^ (-M) ≤ latticeConst d a M := by
  have hsum := summable_one_add_norm_lattice ha hM
  have hinj : Set.InjOn (fun m' : Fin d → ℤ => m - m') s := fun x _ y _ h => by
    simpa using h
  rw [← sum_image (f := fun j => (1 + ‖latticePt d a j‖) ^ (-M)) hinj]
  exact hsum.sum_le_tsum _ (fun j _ => rpow_nonneg (by positivity) _)

/-- Row sums of `(1+|a(m+m')|)^{-M}` over any finite set are at most `S_M`. -/
lemma row_sum_add_le {d : ℕ} {a : ℝ} (ha : 0 < a) {M : ℝ} (hM : (d : ℝ) < M)
    (s : Finset (Fin d → ℤ)) (m : Fin d → ℤ) :
    ∑ m' ∈ s, (1 + ‖latticePt d a (m + m')‖) ^ (-M) ≤ latticeConst d a M := by
  have hsum := summable_one_add_norm_lattice ha hM
  have hinj : Set.InjOn (fun m' : Fin d → ℤ => m + m') s := fun x _ y _ h => by
    simpa using h
  rw [← sum_image (f := fun j => (1 + ‖latticePt d a j‖) ^ (-M)) hinj]
  exact hsum.sum_le_tsum _ (fun j _ => rpow_nonneg (by positivity) _)

section Hilbert2

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open scoped RealInnerProductSpace

end Hilbert2

end GaussianLean
