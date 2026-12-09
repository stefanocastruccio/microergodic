import Mathlib

/-!
# Lattice sums behind the jet rule (paper: Theorem `thm:dichotomy`, singularity half, "Divergence" step; Assumption `ass:B`, the threshold `γ_J ≤ d/2 < γ_{J+1}`)

The jet rule of the paper ("a term of relative order `γ` is detectable on a bounded domain iff `2γ ≤ d`") rests on the
lattice-sum criterion
`∑_{k ∈ Λ, k ≠ 0} |k|^{-2γ} < ∞  ⟺  2γ > d`,
for the frequency lattice `Λ = a ℤ^d` (in the paper `a = 2π/L`), and on its *cone version*: the sum over the lattice
points of an open cone `𝒱` (with `|k| ≥ R`) of `|δ_k|²`, where `|δ_k| ≥ c |k|^{-γ}`, diverges when `2γ ≤ d`
(display after "Suppose `P_θ|_U ≡ P_θ'|_U`").

## Conventions
* Frequencies live in `Freq d = EuclideanSpace ℝ (Fin d)`, so `‖·‖` is the **Euclidean** norm `|·|` of the paper.
* The lattice point with integer coordinates `m : Fin d → ℤ` is `latticePt d a m = a • m ∈ ℝ^d`, `a > 0`.

## Main results
* `GaussianLean.not_summable_cone`: for an open cone `V` containing a nonzero point, any `w` with
  `|w m| ≥ c ‖a m‖^(-γ)` at the lattice points of `V` with `‖a m‖ ≥ R`, and any index set `S` containing those
  lattice points, `∑_{m ∈ S} w(m)²` diverges when `2γ ≤ d`.
* `GaussianLean.not_summable_of_boxes`: the abstract dyadic/box divergence principle used for both.

The convergence direction uses Mathlib's `ZLattice.summable_norm_rpow`; the divergence direction is proved here
by exhibiting, for every `n`, a box of `(2n+1)^d ≥ n^d` lattice points at distance `≍ n` from the origin, on which each
term is `≥ c n^{-d}` when `2γ ≤ d`, so that tails of the series never become small.
-/

open Real Finset

namespace GaussianLean

/-- Frequency space `ℝ^d` with the Euclidean norm. -/
abbrev Freq (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The lattice point `a • m` of `Λ = a ℤ^d` (paper: `Λ = (2π/L) ℤ^d`, "Localized coefficients"). -/
noncomputable def latticePt (d : ℕ) (a : ℝ) (m : Fin d → ℤ) : Freq d :=
  WithLp.toLp 2 (fun i => a * (m i : ℝ))

@[simp] lemma latticePt_apply (d : ℕ) (a : ℝ) (m : Fin d → ℤ) (i : Fin d) :
    latticePt d a m i = a * (m i : ℝ) := rfl

/-- The integer box `{j : |j_i| ≤ n for all i}`. -/
def box (d n : ℕ) : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) n

lemma card_box (d n : ℕ) : (box d n).card = (2 * n + 1) ^ d := by
  simp only [box, Fintype.card_piFinset, Int.card_Icc, prod_const, card_univ, Fintype.card_fin]
  congr 1
  omega

lemma abs_le_of_mem_box {d n : ℕ} {j : Fin d → ℤ} (hj : j ∈ box d n) (i : Fin d) : |j i| ≤ n := by
  have := (Fintype.mem_piFinset.1 hj) i
  rw [Finset.mem_Icc] at this
  exact abs_le.2 this

/-- A coordinate is bounded by the Euclidean norm. -/
lemma abs_apply_le_norm {d : ℕ} (x : Freq d) (i : Fin d) : |x i| ≤ ‖x‖ := by
  simpa using PiLp.norm_apply_le x i

/-- `|x_i| ≤ b` for all `i` gives `‖x‖ ≤ √d b`. -/
lemma norm_le_of_abs_le {d : ℕ} (x : Freq d) {b : ℝ} (hb : 0 ≤ b) (h : ∀ i, |x i| ≤ b) :
    ‖x‖ ≤ √d * b := by
  rw [EuclideanSpace.norm_eq]
  calc √(∑ i, ‖x i‖ ^ 2) ≤ √(∑ _i : Fin d, b ^ 2) := by
        apply Real.sqrt_le_sqrt
        apply sum_le_sum
        intro i _
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
    _ = √d * b := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
          Real.sqrt_sq hb]

/-- **Box divergence principle.** If for every `n ≥ max n₀ 1` the shifted box `n m₁ + box n` lies in `S` and carries
values `F ≥ c / n^d`, and `|m₁ i₀| ≥ 2` (so that the boxes escape to infinity), then `S.indicator F` is not summable. -/
theorem not_summable_of_boxes {d : ℕ} (F : (Fin d → ℤ) → ℝ) (S : Set (Fin d → ℤ))
    (m₁ : Fin d → ℤ) (i₀ : Fin d) (hm₁ : 2 ≤ |m₁ i₀|) (n₀ : ℕ) {c : ℝ} (hc : 0 < c)
    (hS : ∀ n : ℕ, n₀ ≤ n → 1 ≤ n → ∀ j ∈ box d n, (n : ℤ) • m₁ + j ∈ S)
    (hF : ∀ n : ℕ, n₀ ≤ n → 1 ≤ n → ∀ j ∈ box d n, c / (n : ℝ) ^ d ≤ F ((n : ℤ) • m₁ + j)) :
    ¬ Summable (S.indicator F) := by
  classical
  intro hsum
  obtain ⟨s, hs⟩ := hsum.vanishing (Iio_mem_nhds hc)
  set n : ℕ := n₀ + 1 + ∑ p ∈ s, (p i₀).natAbs with hn_def
  have hn1 : 1 ≤ n := by omega
  have hn0 : n₀ ≤ n := by omega
  set t := (box d n).image (fun j => (n : ℤ) • m₁ + j) with ht
  have hdisj : Disjoint t s := by
    rw [Finset.disjoint_left]
    intro p hp hps
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hp
    have hjb := abs_le_of_mem_box hj i₀
    have hle : (((n : ℤ) • m₁ + j) i₀).natAbs ≤ ∑ p ∈ s, (p i₀).natAbs :=
      Finset.single_le_sum (f := fun p => (p i₀).natAbs) (fun _ _ => Nat.zero_le _) hps
    have hge : (n : ℤ) ≤ |((n : ℤ) • m₁ + j) i₀| := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : |(n : ℤ) * m₁ i₀| = n * |m₁ i₀| := by rw [abs_mul]; simp
      have h2 := abs_sub_abs_le_abs_sub ((n : ℤ) * m₁ i₀) (-(j i₀))
      rw [abs_neg, sub_neg_eq_add] at h2
      nlinarith
    have h3 : (((((n : ℤ) • m₁ + j) i₀).natAbs : ℕ) : ℤ) = |((n : ℤ) • m₁ + j) i₀| :=
      Int.natCast_natAbs _
    have : n ≤ (((n : ℤ) • m₁ + j) i₀).natAbs := by omega
    omega
  have hin := hs t hdisj
  rw [ht, Finset.sum_image (by intro x _ y _ h; simpa using h)] at hin
  have hge : c ≤ ∑ j ∈ box d n, S.indicator F ((n : ℤ) • m₁ + j) := by
    have hnpos : (0 : ℝ) < (n : ℝ) ^ d := by positivity
    have hpow : (n : ℝ) ^ d ≤ ((2 * n + 1 : ℕ) : ℝ) ^ d := by
      apply pow_le_pow_left₀ (Nat.cast_nonneg _); exact_mod_cast (by omega : n ≤ 2 * n + 1)
    calc c = (n : ℝ) ^ d * (c / (n : ℝ) ^ d) := by field_simp
      _ ≤ ((2 * n + 1 : ℕ) : ℝ) ^ d * (c / (n : ℝ) ^ d) := by
          apply mul_le_mul_of_nonneg_right hpow; positivity
      _ = ∑ _j ∈ box d n, c / (n : ℝ) ^ d := by
          rw [sum_const, card_box, nsmul_eq_mul]; push_cast; ring
      _ ≤ _ := by
          apply sum_le_sum
          intro j hj
          rw [Set.indicator_of_mem (hS n hn0 hn1 j hj)]
          exact hF n hn0 hn1 j hj
  exact absurd hin (not_lt.2 hge)

/-- If `lo n ≤ x ≤ hi n` with `n ≥ 1` and `2γ ≤ d`, then `x^(-2γ) ≥ min(lo^(-2γ), hi^(-2γ)) / n^d`. -/
lemma rpow_neg_ge_of_two_sided {d n : ℕ} {lo hi x γ : ℝ} (hlo : 0 < lo) (hhi : 0 < hi) (hn : 1 ≤ n)
    (h1 : lo * n ≤ x) (h2 : x ≤ hi * n) (hγ : 2 * γ ≤ d) :
    min (lo ^ (-2 * γ)) (hi ^ (-2 * γ)) / (n : ℝ) ^ d ≤ x ^ (-2 * γ) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hnd : 1 / (n : ℝ) ^ d ≤ (n : ℝ) ^ (-2 * γ) := by
    have : (1 : ℝ) / (n : ℝ) ^ d = (n : ℝ) ^ (-(d : ℝ)) := by
      rw [Real.rpow_neg hnpos.le, Real.rpow_natCast, one_div]
    rw [this]
    apply Real.rpow_le_rpow_of_exponent_le hn'
    linarith
  have hx : 0 < x := lt_of_lt_of_le (by positivity) h1
  rw [div_eq_mul_one_div]
  rcases le_or_gt 0 γ with hγ0 | hγ0
  · calc min (lo ^ (-2 * γ)) (hi ^ (-2 * γ)) * (1 / (n : ℝ) ^ d)
          ≤ hi ^ (-2 * γ) * (n : ℝ) ^ (-2 * γ) := by
            apply mul_le_mul (min_le_right _ _) hnd (by positivity) (by positivity)
      _ = (hi * n) ^ (-2 * γ) := (Real.mul_rpow hhi.le hnpos.le).symm
      _ ≤ x ^ (-2 * γ) := Real.rpow_le_rpow_of_nonpos hx h2 (by linarith)
  · calc min (lo ^ (-2 * γ)) (hi ^ (-2 * γ)) * (1 / (n : ℝ) ^ d)
          ≤ lo ^ (-2 * γ) * (n : ℝ) ^ (-2 * γ) := by
            apply mul_le_mul (min_le_left _ _) hnd (by positivity) (by positivity)
      _ = (lo * n) ^ (-2 * γ) := (Real.mul_rpow hlo.le hnpos.le).symm
      _ ≤ x ^ (-2 * γ) := Real.rpow_le_rpow (by positivity) h1 (by linarith)

/-! ### The whole lattice -/

/-- Convergence half (Mathlib's `ZLattice.summable_norm_rpow`): `∑_m ‖a m‖^r` converges for `r < -d`. -/
theorem summable_lattice_rpow_all {d : ℕ} {a : ℝ} (ha : 0 < a) {r : ℝ} (hr : r < -(d : ℝ)) :
    Summable (fun m : Fin d → ℤ => ‖latticePt d a m‖ ^ r) := by
  classical
  set b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  set L := Submodule.span ℤ (Set.range b)
  set bZ := b.restrictScalars ℤ
  have hrank : Module.finrank ℤ L = d := by
    rw [Module.finrank_eq_card_basis bZ, Fintype.card_fin]
  have hL : Summable fun z : L => ‖z‖ ^ r :=
    ZLattice.summable_norm_rpow L r (by rw [hrank]; exact hr)
  have h1 := (bZ.equivFun.symm.summable_iff).2 hL
  have hpt : ∀ m : Fin d → ℤ, ((bZ.equivFun.symm m : L) : Freq d) = latticePt d 1 m := by
    intro m
    have : ((bZ.equivFun.symm m : L) : Freq d) = ∑ i, (m i : ℝ) • b i := by
      rw [Module.Basis.equivFun_symm_apply, Submodule.coe_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Submodule.coe_smul_of_tower, Module.Basis.restrictScalars_apply, Int.cast_smul_eq_zsmul]
    rw [this]
    ext i
    simp [b, latticePt, Finset.sum_apply, Pi.single_apply]
  have h2 : Summable fun m : Fin d → ℤ => ‖latticePt d 1 m‖ ^ r := by
    refine h1.congr fun m => ?_
    simp only [Function.comp_apply]
    rw [← hpt m]; rfl
  have hsc : ∀ m, latticePt d a m = a • latticePt d 1 m := by
    intro m; ext i; simp [latticePt]
  refine (h2.mul_left (a ^ r)).congr fun m => ?_
  rw [hsc, norm_smul, Real.norm_eq_abs, abs_of_pos ha, Real.mul_rpow ha.le (norm_nonneg _)]

/-! ### The cone version used in the singularity half -/

/-- **Divergence over the lattice points of a cone** (paper, "Divergence": the sum
`∑_{k ∈ Λ ∩ 𝒱, |k| ≥ R} |k|^{-2γ*}` diverges because `2γ* ≤ d`, in the weighted form in which it is used:
`|δ_k| ≥ c |k|^{-γ*}` on the cone).

Let `V ⊆ ℝ^d` be open, invariant under positive dilations, and contain a nonzero point. Let `w` satisfy
`|w m| ≥ c ‖a m‖^(-γ)` for all lattice points `a m ∈ V` with `‖a m‖ ≥ R`, and let `S` contain these lattice points.
If `2γ ≤ d`, then `∑_{m ∈ S} (w m)²` diverges. -/
theorem not_summable_cone {d : ℕ} {a : ℝ} (ha : 0 < a) {V : Set (Freq d)} (hV : IsOpen V)
    (hcone : ∀ x ∈ V, ∀ t : ℝ, 0 < t → t • x ∈ V) {v : Freq d} (hvV : v ∈ V) (hv0 : v ≠ 0)
    {γ : ℝ} (hγ : 2 * γ ≤ d) (R : ℝ) (S : Set (Fin d → ℤ))
    (hS : ∀ m, latticePt d a m ∈ V → R ≤ ‖latticePt d a m‖ → m ∈ S)
    (w : (Fin d → ℤ) → ℝ) {c : ℝ} (hc : 0 < c)
    (hw : ∀ m, latticePt d a m ∈ V → R ≤ ‖latticePt d a m‖ → c * ‖latticePt d a m‖ ^ (-γ) ≤ |w m|) :
    ¬ Summable (S.indicator fun m => w m ^ 2) := by
  classical
  -- a ball around `v` inside `V`, of radius `ε ≤ ‖v‖/2`
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.isOpen_iff.1 hV v hvV
  have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv0
  set ε := min ε₀ (‖v‖ / 2) with hε
  have hεpos : 0 < ε := lt_min hε₀ (by linarith)
  have hεv : ε ≤ ‖v‖ / 2 := min_le_right _ _
  have hballε : Metric.ball v ε ⊆ V := (Metric.ball_subset_ball (min_le_left _ _)).trans hball
  -- a coordinate where `v` is nonzero
  obtain ⟨i₀, hi₀⟩ : ∃ i, v i ≠ 0 := by
    by_contra h; push Not at h; exact hv0 (by ext i; simp [h i])
  have hvi : 0 < |v i₀| := abs_pos.2 hi₀
  -- choose the dilation factor `N`
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.2 (by rintro rfl; exact i₀.elim0)
  have hsqrt : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * a * √d / ε + 3 * a / |v i₀|)
  have hN1 : 2 * a * √d / ε < N := by
    have : 0 ≤ 3 * a / |v i₀| := by positivity
    linarith
  have hN2 : 3 * a / |v i₀| < N := by
    have : 0 ≤ 2 * a * √d / ε := by positivity
    linarith
  have hNpos : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN1
  -- the integer direction `m₁ = round(N v / a)`
  set m₁ : Fin d → ℤ := fun i => round (N * v i / a)
  have hround : ∀ i, |a * (m₁ i : ℝ) - N * v i| ≤ a / 2 := by
    intro i
    have h := abs_sub_round (N * v i / a)
    have : a * (m₁ i : ℝ) - N * v i = -(a * (N * v i / a - round (N * v i / a))) := by
      simp only [m₁]; rw [mul_sub, mul_div_cancel₀ _ ha.ne']; ring
    rw [this, abs_neg, abs_mul, abs_of_pos ha]
    calc a * |N * v i / a - round (N * v i / a)| ≤ a * (1 / 2) := by
          apply mul_le_mul_of_nonneg_left h ha.le
      _ = a / 2 := by ring
  have hm₁ : 2 ≤ |m₁ i₀| := by
    have h1 := hround i₀
    have h2 : (3 * a : ℝ) < N * |v i₀| := by
      rw [div_lt_iff₀ hvi] at hN2; linarith
    have h3 : |N * v i₀| = N * |v i₀| := by rw [abs_mul, abs_of_pos hNpos]
    have h4 : |N * v i₀| - |a * (m₁ i₀ : ℝ)| ≤ |a * (m₁ i₀ : ℝ) - N * v i₀| := by
      have := abs_sub_abs_le_abs_sub (N * v i₀) (a * (m₁ i₀ : ℝ))
      rwa [abs_sub_comm] at this
    have h5 : |a * (m₁ i₀ : ℝ)| = a * |(m₁ i₀ : ℝ)| := by rw [abs_mul, abs_of_pos ha]
    have h6 : (5 / 2 : ℝ) * a < a * |(m₁ i₀ : ℝ)| := by linarith
    have h7 : (5 / 2 : ℝ) < |(m₁ i₀ : ℝ)| := by nlinarith
    have h8 : ((1 : ℤ) : ℝ) < ((|m₁ i₀| : ℤ) : ℝ) := by rw [Int.cast_abs]; push_cast; linarith
    have : (1 : ℤ) < |m₁ i₀| := by exact_mod_cast h8
    omega
  -- geometry of the box points
  have hgeo : ∀ n : ℕ, 1 ≤ n → ∀ j ∈ box d n,
      ‖latticePt d a ((n : ℤ) • m₁ + j) - ((n : ℝ) * N) • v‖ < (n : ℝ) * N * ε := by
    intro n hn j hj
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    calc ‖latticePt d a ((n : ℤ) • m₁ + j) - ((n : ℝ) * N) • v‖ ≤ √d * (2 * a * n) := by
          apply norm_le_of_abs_le _ (by positivity)
          intro i
          have hji : |(j i : ℝ)| ≤ n := by
            have := abs_le_of_mem_box hj i
            rw [← Int.cast_abs]; exact_mod_cast this
          have : (latticePt d a ((n : ℤ) • m₁ + j) - ((n : ℝ) * N) • v) i
              = n * (a * (m₁ i : ℝ) - N * v i) + a * (j i : ℝ) := by
            simp only [PiLp.sub_apply, PiLp.smul_apply, latticePt_apply, Pi.add_apply,
              Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast]
            ring
          rw [this]
          calc |(n : ℝ) * (a * (m₁ i : ℝ) - N * v i) + a * (j i : ℝ)|
              ≤ |(n : ℝ) * (a * (m₁ i : ℝ) - N * v i)| + |a * (j i : ℝ)| := abs_add_le _ _
            _ = n * |a * (m₁ i : ℝ) - N * v i| + a * |(j i : ℝ)| := by
                rw [abs_mul, abs_mul, abs_of_pos ha, Nat.abs_cast]
            _ ≤ n * (a / 2) + a * n := by
                gcongr
                · exact hround i
            _ ≤ 2 * a * n := by nlinarith
      _ < (n : ℝ) * N * ε := by
          have h1 : 2 * a * √d < N * ε := by rwa [div_lt_iff₀ hεpos] at hN1
          have hnpos : (0 : ℝ) < n := by linarith
          nlinarith
  have hmemV : ∀ n : ℕ, 1 ≤ n → ∀ j ∈ box d n, latticePt d a ((n : ℤ) • m₁ + j) ∈ V := by
    intro n hn j hj
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have ht : (0 : ℝ) < n * N := by positivity
    set x := latticePt d a ((n : ℤ) • m₁ + j)
    have hx : ((n : ℝ) * N)⁻¹ • x ∈ V := by
      apply hballε
      rw [Metric.mem_ball, dist_eq_norm]
      have : ((n : ℝ) * N)⁻¹ • x - v = ((n : ℝ) * N)⁻¹ • (x - ((n : ℝ) * N) • v) := by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ht), inv_mul_lt_iff₀ ht]
      have := hgeo n hn j hj
      linarith
    have := hcone _ hx ((n : ℝ) * N) ht
    rwa [smul_smul, mul_inv_cancel₀ ht.ne', one_smul] at this
  have hnorm : ∀ n : ℕ, 1 ≤ n → ∀ j ∈ box d n,
      N * ‖v‖ / 2 * n ≤ ‖latticePt d a ((n : ℤ) • m₁ + j)‖ ∧
      ‖latticePt d a ((n : ℤ) • m₁ + j)‖ ≤ 3 * N * ‖v‖ / 2 * n := by
    intro n hn j hj
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h := hgeo n hn j hj
    have hnv : ‖((n : ℝ) * N) • v‖ = n * N * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have t1 := norm_sub_norm_le (latticePt d a ((n : ℤ) • m₁ + j)) (((n : ℝ) * N) • v)
    have t2 := norm_sub_norm_le (((n : ℝ) * N) • v) (latticePt d a ((n : ℤ) • m₁ + j))
    rw [norm_sub_rev] at t2
    have hεn : (n : ℝ) * N * ε ≤ n * N * (‖v‖ / 2) := by
      apply mul_le_mul_of_nonneg_left hεv (by positivity)
    constructor <;> nlinarith
  -- the cutoff `R`
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (R / (N * ‖v‖ / 2))
  have hRn : ∀ n : ℕ, n₀ ≤ n → 1 ≤ n → ∀ j ∈ box d n, R ≤ ‖latticePt d a ((n : ℤ) • m₁ + j)‖ := by
    intro n hn hn1 j hj
    have hpos : 0 < N * ‖v‖ / 2 := by positivity
    have : R ≤ N * ‖v‖ / 2 * n := by
      rw [div_lt_iff₀ hpos] at hn₀
      have : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    exact this.trans (hnorm n hn1 j hj).1
  set lo := N * ‖v‖ / 2
  set hi := 3 * N * ‖v‖ / 2
  refine not_summable_of_boxes _ S m₁ i₀ hm₁ n₀
    (c := c ^ 2 * min (lo ^ (-2 * γ)) (hi ^ (-2 * γ))) (by positivity) ?_ ?_
  · intro n hn hn1 j hj
    exact hS _ (hmemV n hn1 j hj) (hRn n hn hn1 j hj)
  · intro n hn hn1 j hj
    set x := latticePt d a ((n : ℤ) • m₁ + j)
    have hxV := hmemV n hn1 j hj
    have hxR := hRn n hn hn1 j hj
    have hw' := hw _ hxV hxR
    have hb := rpow_neg_ge_of_two_sided (x := ‖x‖) (by positivity) (by positivity) hn1
      (hnorm n hn1 j hj).1 (hnorm n hn1 j hj).2 hγ
    have hsq : (c * ‖x‖ ^ (-γ)) ^ 2 = c ^ 2 * ‖x‖ ^ (-2 * γ) := by
      rw [mul_pow, ← Real.rpow_natCast (‖x‖ ^ (-γ)), ← Real.rpow_mul (norm_nonneg _)]
      congr 2; push_cast; ring
    have hcx : 0 ≤ c * ‖x‖ ^ (-γ) := by positivity
    have h2 : (c * ‖x‖ ^ (-γ)) ^ 2 ≤ w ((n : ℤ) • m₁ + j) ^ 2 := by
      rw [← sq_abs (w _)]; exact pow_le_pow_left₀ hcx hw' 2
    calc c ^ 2 * min (lo ^ (-2 * γ)) (hi ^ (-2 * γ)) / (n : ℝ) ^ d
        = c ^ 2 * (min (lo ^ (-2 * γ)) (hi ^ (-2 * γ)) / (n : ℝ) ^ d) := by ring
      _ ≤ c ^ 2 * ‖x‖ ^ (-2 * γ) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (c * ‖x‖ ^ (-γ)) ^ 2 := hsq.symm
      _ ≤ _ := h2

end GaussianLean
