import Mathlib
import GaussianLean.Tapers.AliasedWindows

/-!
# Lemma `lem:disctaper`, second claim, by summation by parts
(paper: Section `app:grid`, Lemma `lem:disctaper`: "For all `ξ`,
`|χ̂_h(ξ)| ≤ C_M{1+dist_h(ξ,0)}^{-M}`")

The paper proves the decay through Poisson summation (`χ̂_h = ∑_p χ̂(·+2πp/h)`), which is not in Mathlib in
dimension `d`. We prove it directly on the lattice sum `T_h(ξ) = h^d ∑_{m ∈ ℤ^d} χ(hm) e^{iξ·hm}`
(`latticeFT`), by summation by parts in each coordinate:
* `latticeFT_diffOp`: with `Δ_j g(x) = g(x+he_j) - g(x)`, `T_h[Δ_j g](ξ) = (e^{-ihξ_j} - 1) T_h[g](ξ)`;
* `abs_iterate_diffOp_le`: `|Δ_j^M g| ≤ h^M sup‖D^M g‖` (mean value theorem, induction on `M`);
* `norm_latticeFT_le`: `|T_h[g]| ≤ (2ρ+3h)^d sup|g|` if `g` vanishes off the ball of radius `ρ`;
* `|e^{-iθ} - 1| ≥ (2/π)|θ'|` for the representative `θ' ∈ [-π, π]` of `θ` mod `2π`.
Together (`latticeFT_decay`): for every `M ∈ ℕ` there is `K` with `(1+|ξ+2πp/h|)^M |T_h(ξ)| ≤ K` for
`0 < h ≤ 1`, where `p` rounds `ξ` to the period cell; and `latticeFT_sq_le_perWeight`: `|T_h|² ≤ C ∑_p (1+|ξ+2πp/h|)^{-M}`
for every real `M > d`, which is the summed form used for the integral bounds.
-/

open MeasureTheory Real Complex
open scoped ContDiff RealInnerProductSpace

namespace GaussianLean

variable {d : ℕ}

/-- The unit vector `e_j`. -/
noncomputable abbrev unitVec (j : Fin d) : Freq d := EuclideanSpace.single j 1

lemma norm_unitVec (j : Fin d) : ‖unitVec j‖ = 1 := by rw [unitVec, PiLp.norm_single, norm_one]

/-- `Δ_j g(x) = g(x + h e_j) - g(x)`. -/
noncomputable def diffOp (h : ℝ) (j : Fin d) (g : Freq d → ℝ) : Freq d → ℝ :=
  fun x => g (x + h • unitVec j) - g x

/-- `g` vanishes outside the closed ball of radius `ρ`. -/
def SuppIn (g : Freq d → ℝ) (ρ : ℝ) : Prop := ∀ x, g x ≠ 0 → ‖x‖ ≤ ρ

lemma suppIn_diffOp {g : Freq d → ℝ} {ρ : ℝ} (hg : SuppIn g ρ) (h : ℝ) (j : Fin d) :
    SuppIn (diffOp h j g) (ρ + |h|) := by
  intro x hx
  have hn : ‖h • unitVec j‖ = |h| := by rw [norm_smul, norm_unitVec, mul_one, Real.norm_eq_abs]
  by_cases h1 : g x = 0
  · have h2 : g (x + h • unitVec j) ≠ 0 := by
      intro h2; apply hx; simp [diffOp, h1, h2]
    have := hg _ h2
    have h3 : ‖x‖ ≤ ‖x + h • unitVec j‖ + ‖h • unitVec j‖ := by
      have := norm_sub_le (x + h • unitVec j) (h • unitVec j); simpa using this
    linarith
  · have := hg x h1; linarith [abs_nonneg h]

lemma suppIn_iterate {g : Freq d → ℝ} {ρ h : ℝ} (hg : SuppIn g ρ) (j : Fin d) (M : ℕ) :
    SuppIn ((diffOp h j)^[M] g) (ρ + M * |h|) := by
  induction M with
  | zero => simpa using hg
  | succ M ih =>
    rw [Function.iterate_succ_apply']
    have := suppIn_diffOp ih h j
    intro x hx; have := this x hx; push_cast; linarith

lemma contDiff_diffOp {g : Freq d → ℝ} (hg : ContDiff ℝ ∞ g) (h : ℝ) (j : Fin d) :
    ContDiff ℝ ∞ (diffOp h j g) :=
  (hg.comp (contDiff_id.add contDiff_const)).sub hg

lemma nat_lt_infty (M : ℕ) : (M : WithTop ℕ∞) < ∞ := by
  exact_mod_cast ENat.natCast_lt_top M

lemma iteratedFDeriv_diffOp {g : Freq d → ℝ} (hg : ContDiff ℝ ∞ g) (h : ℝ) (j : Fin d) (M : ℕ)
    (y : Freq d) :
    iteratedFDeriv ℝ M (diffOp h j g) y =
      iteratedFDeriv ℝ M g (y + h • unitVec j) - iteratedFDeriv ℝ M g y := by
  have h1 : ContDiff ℝ M (fun x => g (x + h • unitVec j)) :=
    (hg.comp (contDiff_id.add contDiff_const)).of_le (nat_lt_infty M).le
  have h2 : ContDiff ℝ M g := hg.of_le (nat_lt_infty M).le
  have e : diffOp h j g = (fun x => g (x + h • unitVec j)) - g := rfl
  rw [e, iteratedFDeriv_sub_apply h1.contDiffAt h2.contDiffAt, iteratedFDeriv_comp_add_right]

/-- **`|Δ_j^M g| ≤ |h|^M B`** if `‖D^M g‖ ≤ B`. -/
theorem abs_iterate_diffOp_le (h : ℝ) (j : Fin d) (M : ℕ) :
    ∀ (g : Freq d → ℝ) (B : ℝ), ContDiff ℝ ∞ g → (∀ y, ‖iteratedFDeriv ℝ M g y‖ ≤ B) →
      ∀ x, |(diffOp h j)^[M] g x| ≤ |h| ^ M * B := by
  induction M with
  | zero =>
    intro g B _ hB x
    have := hB x
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    simpa using this
  | succ M ih =>
    intro g B hg hB x
    rw [Function.iterate_succ_apply]
    have hB' : ∀ y, ‖iteratedFDeriv ℝ M (diffOp h j g) y‖ ≤ |h| * B := by
      intro y
      rw [iteratedFDeriv_diffOp hg]
      have hd : Differentiable ℝ (iteratedFDeriv ℝ M g) :=
        hg.differentiable_iteratedFDeriv (nat_lt_infty M)
      have := Convex.norm_image_sub_le_of_norm_fderiv_le (f := iteratedFDeriv ℝ M g) (s := Set.univ)
        (fun z _ => hd z) (fun z _ => by rw [norm_fderiv_iteratedFDeriv]; exact hB z) convex_univ
        (Set.mem_univ y) (Set.mem_univ (y + h • unitVec j))
      rw [add_sub_cancel_left, norm_smul, norm_unitVec, mul_one, Real.norm_eq_abs] at this
      linarith [mul_comm B |h|]
    have := ih (diffOp h j g) (|h| * B) (contDiff_diffOp hg h j) hB' x
    rw [pow_succ]; linarith [mul_assoc (|h| ^ M) |h| B]

/-! ### The lattice sum -/

/-- `T_h[g](ξ) = h^d ∑_{m ∈ ℤ^d} g(hm) e^{iξ·hm}`. -/
noncomputable def latticeFT (g : Freq d → ℝ) (h : ℝ) (ξ : Freq d) : ℂ :=
  ∑' m : Fin d → ℤ, ((h ^ d * g (latticePt d h m) : ℝ) : ℂ) * Complex.exp (Complex.I * (⟪ξ, latticePt d h m⟫ : ℂ))

lemma mem_box_of_norm_le {h ρ : ℝ} (hh : 0 < h) {m : Fin d → ℤ} (hm : ‖latticePt d h m‖ ≤ ρ) :
    m ∈ box d ⌈ρ / h⌉₊ := by
  simp only [GaussianLean.box, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc, ← abs_le]
  have h1 := abs_apply_le_norm (latticePt d h m) i
  rw [latticePt_apply, abs_mul, abs_of_pos hh] at h1
  have h2 : |(m i : ℝ)| ≤ ρ / h := by rw [le_div_iff₀ hh]; linarith
  have h3 : ((|m i| : ℤ) : ℝ) ≤ (⌈ρ / h⌉₊ : ℝ) := by rw [Int.cast_abs]; exact h2.trans (Nat.le_ceil _)
  exact_mod_cast h3

lemma lattice_zero_off_box {g : Freq d → ℝ} {ρ h : ℝ} (hh : 0 < h) (hg : SuppIn g ρ) (F : (Fin d → ℤ) → ℂ)
    (m : Fin d → ℤ) (hm : m ∉ box d ⌈ρ / h⌉₊) :
    ((h ^ d * g (latticePt d h m) : ℝ) : ℂ) * F m = 0 := by
  have : g (latticePt d h m) = 0 := by
    by_contra hne; exact hm (mem_box_of_norm_le hh (hg _ hne))
  simp [this]

lemma latticeFT_eq_sum {g : Freq d → ℝ} {ρ h : ℝ} (hh : 0 < h) (hg : SuppIn g ρ) (ξ : Freq d) :
    latticeFT g h ξ = ∑ m ∈ box d ⌈ρ / h⌉₊, ((h ^ d * g (latticePt d h m) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (⟪ξ, latticePt d h m⟫ : ℂ)) :=
  tsum_eq_sum fun m hm => lattice_zero_off_box hh hg
    (fun m => Complex.exp (Complex.I * (⟪ξ, latticePt d h m⟫ : ℂ))) m hm

lemma summable_lattice {g : Freq d → ℝ} {ρ h : ℝ} (hh : 0 < h) (hg : SuppIn g ρ) (F : (Fin d → ℤ) → ℂ) :
    Summable fun m => ((h ^ d * g (latticePt d h m) : ℝ) : ℂ) * F m :=
  summable_of_ne_finset_zero fun m hm => lattice_zero_off_box hh hg F m hm

lemma norm_exp_I_ofReal (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]; simp

/-- **Size of the lattice sum**: `|T_h[g]| ≤ (2ρ+3h)^d B` if `|g| ≤ B` and `g` vanishes off `B(0,ρ)`. -/
theorem norm_latticeFT_le {g : Freq d → ℝ} {ρ h B : ℝ} (hh : 0 < h) (hρ : 0 ≤ ρ) (hg : SuppIn g ρ)
    (hB : ∀ x, |g x| ≤ B) (ξ : Freq d) : ‖latticeFT g h ξ‖ ≤ (2 * ρ + 3 * h) ^ d * B := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  rw [latticeFT_eq_sum hh hg]
  set n := ⌈ρ / h⌉₊
  have h1 : ‖∑ m ∈ box d n, ((h ^ d * g (latticePt d h m) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (⟪ξ, latticePt d h m⟫ : ℂ))‖ ≤ ∑ _m ∈ box d n, h ^ d * B := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    rw [norm_mul, norm_exp_I_ofReal, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (pow_pos hh d)]
    exact mul_le_mul_of_nonneg_left (hB _) (pow_pos hh d).le
  refine h1.trans ?_
  rw [Finset.sum_const, card_box, nsmul_eq_mul]
  have hn : (n : ℝ) ≤ ρ / h + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h2 : h * (2 * (n : ℝ) + 1) ≤ 2 * ρ + 3 * h := by
    have : h * (n : ℝ) ≤ ρ + h := by
      calc h * (n : ℝ) ≤ h * (ρ / h + 1) := mul_le_mul_of_nonneg_left hn hh.le
        _ = ρ + h := by field_simp
    nlinarith
  calc ((2 * n + 1) ^ d : ℕ) * (h ^ d * B) = (h * (2 * (n : ℝ) + 1)) ^ d * B := by
        push_cast; rw [mul_pow]; ring
    _ ≤ (2 * ρ + 3 * h) ^ d * B := by
        refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h2 d) hB0

/-! ### Summation by parts -/

lemma latticePt_add_single (h : ℝ) (m : Fin d → ℤ) (j : Fin d) :
    latticePt d h (m + Pi.single j 1) = latticePt d h m + h • unitVec j := by
  ext i
  simp only [latticePt_apply, Pi.add_apply, Int.cast_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    unitVec, PiLp.single_apply]
  by_cases hij : i = j
  · subst hij; simp; ring
  · simp [hij]

lemma inner_unitVec (ξ : Freq d) (j : Fin d) : ⟪ξ, unitVec j⟫ = ξ j := by
  simp [unitVec, EuclideanSpace.inner_single_right]

/-- **Summation by parts**: `T_h[Δ_j g](ξ) = (e^{-ihξ_j} - 1) T_h[g](ξ)`. -/
theorem latticeFT_diffOp {g : Freq d → ℝ} {ρ h : ℝ} (hh : 0 < h) (hg : SuppIn g ρ) (j : Fin d)
    (ξ : Freq d) :
    latticeFT (diffOp h j g) h ξ =
      (Complex.exp (-(Complex.I * ((h * ξ j : ℝ) : ℂ))) - 1) * latticeFT g h ξ := by
  set E : (Fin d → ℤ) → ℂ := fun m => Complex.exp (Complex.I * (⟪ξ, latticePt d h m⟫ : ℂ))
  set c : ℂ := Complex.exp (-(Complex.I * ((h * ξ j : ℝ) : ℂ)))
  have hshift : ∀ m, E m = E (m + Pi.single j 1) * c := by
    intro m
    simp only [E, c, latticePt_add_single, inner_add_right, inner_smul_right, inner_unitVec]
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hgs : SuppIn (fun x => g (x + h • unitVec j)) (ρ + |h|) := by
    intro x hx
    have := hg _ hx
    have h3 : ‖x‖ ≤ ‖x + h • unitVec j‖ + ‖h • unitVec j‖ := by
      have := norm_sub_le (x + h • unitVec j) (h • unitVec j); simpa using this
    rw [norm_smul, norm_unitVec, mul_one, Real.norm_eq_abs] at h3
    linarith
  have hs1 := summable_lattice hh hgs E
  have hs2 := summable_lattice hh hg E
  have e1 : latticeFT (diffOp h j g) h ξ =
      (∑' m, ((h ^ d * g (latticePt d h m + h • unitVec j) : ℝ) : ℂ) * E m) - latticeFT g h ξ := by
    rw [show latticeFT g h ξ = ∑' m, ((h ^ d * g (latticePt d h m) : ℝ) : ℂ) * E m from rfl,
      ← hs1.tsum_sub hs2, latticeFT]
    refine tsum_congr fun m => ?_
    simp only [diffOp]; push_cast; ring
  have e2 : ∑' m, ((h ^ d * g (latticePt d h m + h • unitVec j) : ℝ) : ℂ) * E m =
      c * latticeFT g h ξ := by
    have : ∀ m, ((h ^ d * g (latticePt d h m + h • unitVec j) : ℝ) : ℂ) * E m =
        (fun m' => ((h ^ d * g (latticePt d h m') : ℝ) : ℂ) * E m' * c) (m + Pi.single j 1) := by
      intro m
      simp only [latticePt_add_single]
      rw [hshift m]; ring
    have hF := (Equiv.addRight (Pi.single j 1 : Fin d → ℤ)).tsum_eq
      (fun m' => ((h ^ d * g (latticePt d h m') : ℝ) : ℂ) * E m' * c)
    simp only [Equiv.coe_addRight] at hF
    rw [tsum_congr this, hF, tsum_mul_right]
    rw [mul_comm]; rfl
  rw [e1, e2]; ring

theorem latticeFT_iterate_diffOp {g : Freq d → ℝ} {ρ h : ℝ} (hh : 0 < h) (hg : SuppIn g ρ) (j : Fin d)
    (M : ℕ) (ξ : Freq d) :
    latticeFT ((diffOp h j)^[M] g) h ξ =
      (Complex.exp (-(Complex.I * ((h * ξ j : ℝ) : ℂ))) - 1) ^ M * latticeFT g h ξ := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Function.iterate_succ_apply', latticeFT_diffOp hh (suppIn_iterate hg j M) j, ih]; ring

/-! ### Lower bound for the symbol of `Δ_j` and the decay -/

lemma two_div_pi_mul_le_abs_sin {x : ℝ} (hx : |x| ≤ π / 2) : 2 / π * |x| ≤ |Real.sin x| := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h] at hx ⊢
    exact (Real.mul_le_sin h hx).trans (le_abs_self _)
  · rw [abs_of_nonpos h] at hx ⊢
    have := Real.mul_le_sin (by linarith) hx
    rw [Real.sin_neg] at this
    exact this.trans (neg_le_abs _)

/-- `|e^{-iθ} - 1| ≥ (2/π)|θ|` for `|θ| ≤ π`. -/
lemma norm_exp_neg_sub_one_ge {θ : ℝ} (hθ : |θ| ≤ π) :
    2 / π * |θ| ≤ ‖Complex.exp (-(Complex.I * (θ : ℂ))) - 1‖ := by
  have e : -(Complex.I * (θ : ℂ)) = Complex.I * ((-θ : ℝ) : ℂ) := by push_cast; ring
  rw [e, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_two, neg_div, Real.sin_neg, abs_neg]
  have h1 : |θ / 2| ≤ π / 2 := by rw [abs_div, abs_two]; linarith
  have := two_div_pi_mul_le_abs_sin h1
  rw [abs_div, abs_two] at this
  linarith

lemma exp_neg_I_add_two_pi_int (θ : ℝ) (p : ℤ) :
    Complex.exp (-(Complex.I * ((θ + 2 * π * p : ℝ) : ℂ))) = Complex.exp (-(Complex.I * (θ : ℂ))) := by
  have e : -(Complex.I * ((θ + 2 * π * p : ℝ) : ℂ)) = -(Complex.I * (θ : ℂ)) + ((-p : ℤ) : ℂ) * (2 * π * Complex.I) := by
    push_cast; ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The rounding of `ξ` to the period cell: `p_j = -round(hξ_j/2π)`. -/
noncomputable def cellShift (h : ℝ) (ξ : Freq d) : Fin d → ℤ := fun j => -round (h * ξ j / (2 * π))

lemma abs_cell_le {h : ℝ} (hh : 0 < h) (ξ : Freq d) (j : Fin d) :
    |h * (ξ + latticePt d (2 * π / h) (cellShift h ξ)) j| ≤ π := by
  have e : h * (ξ + latticePt d (2 * π / h) (cellShift h ξ)) j =
      2 * π * (h * ξ j / (2 * π) - round (h * ξ j / (2 * π))) := by
    simp only [PiLp.add_apply, latticePt_apply, cellShift, Int.cast_neg]
    field_simp; ring
  rw [e, abs_mul, abs_of_pos Real.two_pi_pos]
  have := abs_sub_round (h * ξ j / (2 * π))
  nlinarith [Real.pi_pos]

lemma exp_cell (h : ℝ) (hh : 0 < h) (ξ : Freq d) (j : Fin d) :
    Complex.exp (-(Complex.I * ((h * ξ j : ℝ) : ℂ))) =
      Complex.exp (-(Complex.I * ((h * (ξ + latticePt d (2 * π / h) (cellShift h ξ)) j : ℝ) : ℂ))) := by
  have e : h * (ξ + latticePt d (2 * π / h) (cellShift h ξ)) j = h * ξ j + 2 * π * (cellShift h ξ j : ℤ) := by
    simp only [PiLp.add_apply, latticePt_apply]; field_simp
  rw [e, exp_neg_I_add_two_pi_int]

lemma suppIn_mono {g : Freq d → ℝ} {ρ ρ' : ℝ} (hg : SuppIn g ρ) (h : ρ ≤ ρ') : SuppIn g ρ' :=
  fun x hx => (hg x hx).trans h

/-- **Lemma `lem:disctaper`, second claim** (decay of the lattice sum in `dist_h`). For `χ ∈ C_c^∞` and every
`M ∈ ℕ` there is `K` with `(1 + |ξ + 2πp/h|)^M |T_h(ξ)| ≤ K` for `0 < h ≤ 1`, `p = cellShift h ξ`. -/
theorem latticeFT_decay {χ : Freq d → ℝ} (hχ : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ) (M : ℕ) :
    ∃ K, ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ ξ : Freq d,
      (1 + ‖ξ + latticePt d (2 * π / h) (cellShift h ξ)‖) ^ M * ‖latticeFT χ h ξ‖ ≤ K := by
  obtain ⟨ρ0, hρ0⟩ := hs.isCompact.isBounded.subset_closedBall 0
  set ρ := max ρ0 0
  have hρ : 0 ≤ ρ := le_max_right _ _
  have hsupp : SuppIn χ ρ := fun x hx => by
    have := hρ0 (subset_tsupport χ hx)
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact this.trans (le_max_left _ _)
  have hB : ∀ r : ℕ, ∃ B, ∀ y, ‖iteratedFDeriv ℝ r χ y‖ ≤ B := fun r =>
    (hχ.continuous_iteratedFDeriv (by exact_mod_cast (nat_lt_infty r).le)).bounded_above_of_compact_support
      (hs.iteratedFDeriv r)
  choose B hBb using hB
  have hB0 : ∀ r, 0 ≤ B r := fun r => (norm_nonneg _).trans (hBb r 0)
  set K₀ := (2 * ρ + 3) ^ d * B 0
  set KM := (2 * (ρ + M) + 3) ^ d * B M
  have hK₀ : 0 ≤ K₀ := mul_nonneg (pow_nonneg (by positivity) d) (hB0 0)
  have hKM' : 0 ≤ KM := mul_nonneg (pow_nonneg (by positivity) d) (hB0 M)
  refine ⟨(1 + √d) ^ M * 2 ^ M * (2 * K₀ + (π / 2) ^ M * KM), fun h hh hh1 ξ => ?_⟩
  set T := latticeFT χ h ξ
  set η := ξ + latticePt d (2 * π / h) (cellShift h ξ)
  -- `|T| ≤ K₀`
  have hT0 : ‖T‖ ≤ K₀ := by
    have := norm_latticeFT_le hh hρ hsupp (B := B 0) (fun x => by
      have := hBb 0 x; rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this) ξ
    refine this.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) d) (hB0 0))
  -- `|η_j|^M |T| ≤ (π/2)^M K_M`
  have hTj : ∀ j, |η j| ^ M * ‖T‖ ≤ (π / 2) ^ M * KM := by
    intro j
    have hsM : SuppIn ((diffOp h j)^[M] χ) (ρ + M) :=
      suppIn_mono (suppIn_iterate hsupp j M) (by rw [abs_of_pos hh]; nlinarith [(Nat.cast_nonneg M : (0:ℝ) ≤ M)])
    have hbd : ∀ x, |(diffOp h j)^[M] χ x| ≤ h ^ M * B M := fun x => by
      have := abs_iterate_diffOp_le h j M χ (B M) hχ (hBb M) x
      rwa [abs_of_pos hh] at this
    have h1 := norm_latticeFT_le hh (by positivity) hsM hbd ξ
    rw [latticeFT_iterate_diffOp hh hsupp j M ξ, norm_mul, norm_pow, exp_cell h hh ξ j] at h1
    have hθ := abs_cell_le hh ξ j
    have h2 := norm_exp_neg_sub_one_ge hθ
    rw [abs_mul, abs_of_pos hh] at h2
    have h3 : (2 / π * (h * |η j|)) ^ M * ‖T‖ ≤ (2 * (ρ + M) + 3 * h) ^ d * (h ^ M * B M) :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h2 M) (norm_nonneg _)).trans h1
    have h4 : (2 * (ρ + M) + 3 * h) ^ d * (h ^ M * B M) ≤ h ^ M * KM := by
      have : (2 * (ρ + M) + 3 * h) ^ d ≤ (2 * (ρ + M) + 3) ^ d :=
        pow_le_pow_left₀ (by positivity) (by linarith) d
      calc (2 * (ρ + M) + 3 * h) ^ d * (h ^ M * B M) ≤ (2 * (ρ + M) + 3) ^ d * (h ^ M * B M) :=
            mul_le_mul_of_nonneg_right this (mul_nonneg (pow_nonneg hh.le M) (hB0 M))
        _ = h ^ M * KM := by simp only [KM]; ring
    have h5 : (2 / π) ^ M * h ^ M * (|η j| ^ M * ‖T‖) ≤ (2 / π) ^ M * h ^ M * ((π / 2) ^ M * KM) := by
      have e1 : (2 / π) ^ M * h ^ M * (|η j| ^ M * ‖T‖) = (2 / π * (h * |η j|)) ^ M * ‖T‖ := by
        rw [mul_pow, mul_pow]; ring
      have e2 : (2 / π) ^ M * h ^ M * ((π / 2) ^ M * KM) = h ^ M * KM := by
        rw [show (2 / π) ^ M * h ^ M * ((π / 2) ^ M * KM) = ((2 / π) * (π / 2)) ^ M * (h ^ M * KM) by
          rw [mul_pow]; ring]
        rw [show (2 / π) * (π / 2) = 1 by field_simp, one_pow, one_mul]
      rw [e1, e2]; exact h3.trans h4
    exact le_of_mul_le_mul_left h5 (by positivity)
  -- a coordinate of maximal size
  obtain ⟨b, hb0, hbi, hbT⟩ : ∃ b : ℝ, 0 ≤ b ∧ (∀ i, |η i| ≤ b) ∧ b ^ M * ‖T‖ ≤ K₀ + (π / 2) ^ M * KM := by
    have hKM : 0 ≤ (π / 2) ^ M * KM := mul_nonneg (by positivity) hKM'
    rcases (Finset.univ : Finset (Fin d)).eq_empty_or_nonempty with he | hne
    · refine ⟨0, le_rfl, fun i => absurd (Finset.mem_univ i) (by simp [he]), ?_⟩
      rcases Nat.eq_zero_or_pos M with hM | hM
      · subst hM; simp only [pow_zero, one_mul]; linarith
      · rw [zero_pow hM.ne', zero_mul]; linarith
    · obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => |η i|) hne
      exact ⟨|η j|, abs_nonneg _, fun i => hj i (Finset.mem_univ i), (hTj j).trans (by linarith [hT0, norm_nonneg T])⟩
  have hη : ‖η‖ ≤ √d * b := norm_le_of_abs_le η hb0 hbi
  have hsd : 0 ≤ √(d : ℝ) := Real.sqrt_nonneg _
  have h1 : 1 + ‖η‖ ≤ (1 + √d) * (1 + b) := by nlinarith
  have h2 : (1 + b) ^ M ≤ 2 ^ M * (1 + b ^ M) := by
    rcases le_total b 1 with hb1 | hb1
    · calc (1 + b) ^ M ≤ 2 ^ M := pow_le_pow_left₀ (by positivity) (by linarith) M
        _ ≤ 2 ^ M * (1 + b ^ M) := le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg hb0 M])
    · calc (1 + b) ^ M ≤ (2 * b) ^ M := pow_le_pow_left₀ (by positivity) (by linarith) M
        _ = 2 ^ M * b ^ M := mul_pow _ _ _
        _ ≤ 2 ^ M * (1 + b ^ M) := by gcongr; linarith
  calc (1 + ‖η‖) ^ M * ‖T‖ ≤ ((1 + √d) * (1 + b)) ^ M * ‖T‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h1 M) (norm_nonneg _)
    _ = (1 + √d) ^ M * ((1 + b) ^ M * ‖T‖) := by rw [mul_pow]; ring
    _ ≤ (1 + √d) ^ M * (2 ^ M * (1 + b ^ M) * ‖T‖) := by gcongr
    _ = (1 + √d) ^ M * 2 ^ M * (‖T‖ + b ^ M * ‖T‖) := by ring
    _ ≤ (1 + √d) ^ M * 2 ^ M * (2 * K₀ + (π / 2) ^ M * KM) := by
        exact mul_le_mul_of_nonneg_left (by linarith [hT0, hbT]) (by positivity)

/-- **The summed form**: for every real `M > d` there is `C` with `|T_h(ξ)|² ≤ C ∑_p (1+|ξ+2πp/h|)^{-M}`,
`0 < h ≤ 1`. -/
theorem latticeFT_sq_le_perWeight {χ : Freq d → ℝ} (hχ : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ)
    {M : ℝ} (hM : (d : ℝ) < M) :
    ∃ C ≥ 0, ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ ξ : Freq d,
      ‖latticeFT χ h ξ‖ ^ 2 ≤ C * perWeight d (2 * π / h) M ξ := by
  obtain ⟨K, hK⟩ := latticeFT_decay hχ hs ⌈M⌉₊
  refine ⟨K ^ 2, sq_nonneg _, fun h hh hh1 ξ => ?_⟩
  set η := ξ + latticePt d (2 * π / h) (cellShift h ξ)
  have hpos : 0 < 1 + ‖η‖ := by positivity
  have hM0 : 0 ≤ M := (Nat.cast_nonneg d).trans hM.le
  have hK1 := hK h hh hh1 ξ
  have hK0 : 0 ≤ K := (mul_nonneg (pow_nonneg hpos.le _) (norm_nonneg _)).trans hK1
  have hpw : (1 + ‖η‖) ^ M ≤ (1 + ‖η‖) ^ ⌈M⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg η]) (Nat.le_ceil M)
  have h1 : (1 + ‖η‖) ^ M * ‖latticeFT χ h ξ‖ ≤ K :=
    (mul_le_mul_of_nonneg_right hpw (norm_nonneg _)).trans hK1
  have hpM : 0 < (1 + ‖η‖) ^ M := Real.rpow_pos_of_pos hpos M
  have h2 : ‖latticeFT χ h ξ‖ ≤ K * (1 + ‖η‖) ^ (-M) := by
    rw [Real.rpow_neg hpos.le, ← div_eq_mul_inv, le_div_iff₀ hpM]; linarith
  have h3 : ‖latticeFT χ h ξ‖ ^ 2 ≤ K ^ 2 * (1 + ‖η‖) ^ (-M) := by
    have hle : (1 + ‖η‖) ^ (-M) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg η])
      (by linarith)
    have hq : 0 ≤ (1 + ‖η‖) ^ (-M) := (Real.rpow_pos_of_pos hpos _).le
    calc ‖latticeFT χ h ξ‖ ^ 2 ≤ (K * (1 + ‖η‖) ^ (-M)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      _ = K ^ 2 * (1 + ‖η‖) ^ (-M) * (1 + ‖η‖) ^ (-M) := by ring
      _ ≤ K ^ 2 * (1 + ‖η‖) ^ (-M) * 1 := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = _ := mul_one _
  refine h3.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg K))
  exact (summable_shift_bracket (d := d) (by positivity) hM ξ).le_tsum (cellShift h ξ)
    (fun p _ => Real.rpow_nonneg (by positivity) _)

end GaussianLean
