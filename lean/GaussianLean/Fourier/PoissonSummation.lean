import Mathlib
import GaussianLean.Tapers.DiscreteTaperBounds

/-!
# Poisson summation in dimension `d` for continuous compactly supported functions
(paper: Lemma `lem:disctaper`: `χ̂_h(ξ) = h^d ∑_{t ∈ hℤ^d} χ(t) e^{-iξ·t} = ∑_p χ̂(ξ + 2πp/h)`)

Mathlib has Poisson summation only on `ℝ` (`Real.tsum_eq_tsum_fourier`). We prove the `d`-dimensional version by
Fourier series on the torus `UnitAddTorus (Fin d)` (`hasSum_mFourier_series_apply_of_summable`):

* `poisson_torus`: for `φ : ℝ^d → ℂ` continuous with compact support whose Fourier coefficients
  `c_n = ∫ φ(y) e^{-2πi n·y} dy` are summable over `ℤ^d`, `∑_{m ∈ ℤ^d} φ(m) = ∑_{n ∈ ℤ^d} c_n`.
  The periodization `∑_m φ(y + m)` is locally a finite sum, hence continuous, descends to the torus (an open
  quotient map, `IsOpenQuotientMap.piMap`), and its torus coefficients are `c_n` (tiling of `ℝ^d` by the unit
  cube, `ZSpan.isAddFundamentalDomain`).
* `poisson_lattice`: the rescaled form `h^d ∑_m χ(hm) e^{-iξ·hm} = ∑_p χ̂(ξ + 2πp/h)` for `χ` continuous, compactly
  supported, whose transform `χ̂ = paperFT χ` decays like `(1+|ξ|)^{-t}`, `t > d`.
-/

open MeasureTheory Complex Real UnitAddTorus Set
open scoped RealInnerProductSpace

namespace GaussianLean

variable {d : ℕ}

/-! ### The torus quotient and the periodization -/

/-- The quotient map `ℝ^d → 𝕋^d = (ℝ/ℤ)^d`. -/
def torusMk (y : Fin d → ℝ) : UnitAddTorus (Fin d) := fun i => (y i : UnitAddCircle)

lemma isOpenQuotientMap_torusMk : IsOpenQuotientMap (torusMk (d := d)) :=
  IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk

/-- `m ∈ ℤ^d` as a point of `ℝ^d`. -/
def intVec (m : Fin d → ℤ) : Fin d → ℝ := fun i => (m i : ℝ)

lemma intVec_add (m k : Fin d → ℤ) : intVec (m + k) = intVec m + intVec k := by
  ext i; simp [intVec]

lemma torusMk_add_intVec (y : Fin d → ℝ) (m : Fin d → ℤ) : torusMk (y + intVec m) = torusMk y := by
  funext i
  simp only [torusMk, intVec, Pi.add_apply, AddCircle.coe_add]
  have : ((m i : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_eq_zero_iff]; exact ⟨m i, by simp⟩
  rw [this, add_zero]

lemma exists_intVec_of_torusMk_eq {y y' : Fin d → ℝ} (h : torusMk y = torusMk y') :
    ∃ k : Fin d → ℤ, y' = y + intVec k := by
  have : ∀ i, ∃ k : ℤ, y' i = y i + k := by
    intro i
    have hi := congr_fun h i
    simp only [torusMk] at hi
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 hi)
    exact ⟨k, by simp at hk; linarith⟩
  choose k hk using this
  exact ⟨k, funext fun i => by simp [intVec, hk i]⟩

/-- The periodization `∑_{m ∈ ℤ^d} φ(y + m)`. -/
noncomputable def per (φ : (Fin d → ℝ) → ℂ) (y : Fin d → ℝ) : ℂ := ∑' m : Fin d → ℤ, φ (y + intVec m)

lemma per_add_intVec (φ : (Fin d → ℝ) → ℂ) (y : Fin d → ℝ) (k : Fin d → ℤ) :
    per φ (y + intVec k) = per φ y := by
  unfold per
  rw [← (Equiv.addLeft k).tsum_eq (fun m => φ (y + intVec m))]
  congr 1; funext m
  simp only [Equiv.coe_addLeft, intVec_add, add_assoc]

lemma per_eq_of_torusMk_eq (φ : (Fin d → ℝ) → ℂ) {y y' : Fin d → ℝ} (h : torusMk y = torusMk y') :
    per φ y' = per φ y := by
  obtain ⟨k, rfl⟩ := exists_intVec_of_torusMk_eq h
  exact per_add_intVec φ y k

/-- A compactly supported `φ` vanishes off a sup-norm ball. -/
lemma exists_support_bound {φ : (Fin d → ℝ) → ℂ} (hs : HasCompactSupport φ) :
    ∃ R : ℝ, ∀ y, φ y ≠ 0 → ‖y‖ ≤ R := by
  obtain ⟨R, hR⟩ := (isBounded_iff_forall_norm_le).1 hs.isCompact.isBounded
  exact ⟨R, fun y hy => hR y (subset_tsupport _ hy)⟩

/-- Local finiteness: for `‖y‖ ≤ r`, `φ(y + m) = 0` off the box `|m_i| ≤ ⌈R + r⌉`. -/
lemma eq_zero_off_box {φ : (Fin d → ℝ) → ℂ} {R r : ℝ} (hR : ∀ y, φ y ≠ 0 → ‖y‖ ≤ R) {y : Fin d → ℝ}
    (hy : ‖y‖ ≤ r) {m : Fin d → ℤ} (hm : m ∉ box d ⌈R + r⌉₊) : φ (y + intVec m) = 0 := by
  by_contra hne
  apply hm
  have h1 := hR _ hne
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc, ← abs_le]
  intro i
  have e1 : |y i + m i| ≤ R := (norm_le_pi_norm (y + intVec m) i).trans h1 |>.trans' (by simp [intVec])
  have e2 : |y i| ≤ r := (norm_le_pi_norm y i).trans hy
  have e3 : |(m i : ℝ)| ≤ R + r := by
    calc |(m i : ℝ)| = |(y i + m i) - y i| := by ring_nf
      _ ≤ |y i + m i| + |y i| := abs_sub _ _
      _ ≤ R + r := add_le_add e1 e2
  have : ((|m i| : ℤ) : ℝ) ≤ (⌈R + r⌉₊ : ℝ) := by rw [Int.cast_abs]; exact e3.trans (Nat.le_ceil _)
  exact_mod_cast this

lemma per_eq_sum {φ : (Fin d → ℝ) → ℂ} {R r : ℝ} (hR : ∀ y, φ y ≠ 0 → ‖y‖ ≤ R) {y : Fin d → ℝ}
    (hy : ‖y‖ ≤ r) : per φ y = ∑ m ∈ box d ⌈R + r⌉₊, φ (y + intVec m) :=
  tsum_eq_sum fun _ hm => eq_zero_off_box hR hy hm

lemma continuous_per {φ : (Fin d → ℝ) → ℂ} (hc : Continuous φ) (hs : HasCompactSupport φ) :
    Continuous (per φ) := by
  obtain ⟨R, hR⟩ := exists_support_bound hs
  refine continuous_iff_continuousAt.2 fun y₀ => ?_
  have hcont : Continuous fun y => ∑ m ∈ box d ⌈R + (‖y₀‖ + 1)⌉₊, φ (y + intVec m) :=
    continuous_finsetSum _ fun m _ => hc.comp (continuous_id.add continuous_const)
  refine hcont.continuousAt.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds y₀ one_pos] with y hy
  refine per_eq_sum hR ?_
  have := norm_le_norm_add_norm_sub' y y₀
  rw [Metric.mem_ball, dist_eq_norm] at hy
  linarith [norm_sub_rev y y₀]

/-- The periodization on the torus. -/
noncomputable def perT (φ : (Fin d → ℝ) → ℂ) (x : UnitAddTorus (Fin d)) : ℂ :=
  per φ (Function.surjInv isOpenQuotientMap_torusMk.surjective x)

lemma perT_torusMk (φ : (Fin d → ℝ) → ℂ) (y : Fin d → ℝ) : perT φ (torusMk y) = per φ y :=
  per_eq_of_torusMk_eq φ (Function.surjInv_eq isOpenQuotientMap_torusMk.surjective (torusMk y)).symm

lemma continuous_perT {φ : (Fin d → ℝ) → ℂ} (hc : Continuous φ) (hs : HasCompactSupport φ) :
    Continuous (perT φ) := by
  rw [isOpenQuotientMap_torusMk.isQuotientMap.continuous_iff]
  have : perT φ ∘ torusMk = per φ := funext (perT_torusMk φ)
  rw [this]; exact continuous_per hc hs

/-! ### Fourier coefficients of the periodization -/

/-- The character `y ↦ e^{-2πi n·y}` of `ℝ^d`, `ℤ^d`-periodic. -/
noncomputable def ef (n : Fin d → ℤ) (y : Fin d → ℝ) : ℂ := mFourier (-n) (torusMk y)

lemma continuous_ef (n : Fin d → ℤ) : Continuous (ef n) :=
  (mFourier (-n)).continuous.comp isOpenQuotientMap_torusMk.continuous

lemma ef_add_intVec (n : Fin d → ℤ) (y : Fin d → ℝ) (m : Fin d → ℤ) : ef n (y + intVec m) = ef n y := by
  simp only [ef, torusMk_add_intVec]

lemma ef_apply (n : Fin d → ℤ) (y : Fin d → ℝ) :
    ef n y = Complex.exp (-(2 * π * ∑ i, (n i : ℝ) * y i : ℝ) * Complex.I) := by
  simp only [ef, mFourier, ContinuousMap.coe_mk, torusMk, Pi.neg_apply, AddCircle.fourier_coe_apply,
    ← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- `ℤ^d ≃ span_ℤ {e_i}` (the lattice of `ZSpan`). -/
noncomputable def intLatticeEquiv :
    (Fin d → ℤ) ≃ (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin d)))).toAddSubgroup :=
  Equiv.ofBijective
    (fun m => ⟨intVec m, by
      rw [Submodule.mem_toAddSubgroup, Module.Basis.mem_span_iff_repr_mem]
      intro i
      exact ⟨m i, by simp [intVec]⟩⟩)
    ⟨fun m m' h => by
      funext i
      have := congr_fun (congr_arg Subtype.val h) i
      simpa [intVec] using this,
     fun g => by
      have hg := (Module.Basis.mem_span_iff_repr_mem ℤ (Pi.basisFun ℝ (Fin d)) (g : Fin d → ℝ)).1 g.2
      choose k hk using hg
      exact ⟨k, Subtype.ext (funext fun i => by simpa [intVec] using hk i)⟩⟩

lemma intLatticeEquiv_coe (m : Fin d → ℤ) : ((intLatticeEquiv m : _) : Fin d → ℝ) = intVec m := rfl

lemma norm_le_one_of_mem_cube {x : Fin d → ℝ} (hx : x ∈ Set.pi univ fun _ => Ico (0 : ℝ) 1) : ‖x‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  have := hx i (mem_univ i)
  rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [this.1, this.2]

lemma integrable_ef_mul_shift {φ : (Fin d → ℝ) → ℂ} (hc : Continuous φ) (hs : HasCompactSupport φ)
    (n : Fin d → ℤ) (c : Fin d → ℝ) : Integrable fun z => ef n z * φ (z + c) := by
  have hs' : HasCompactSupport fun z => φ (z + c) := hs.comp_homeomorph (Homeomorph.addRight c)
  exact ((continuous_ef n).mul (hc.comp (continuous_id.add continuous_const))).integrable_of_hasCompactSupport
    (hs'.mul_left)

/-- **The torus coefficients of the periodization are the Fourier transform at `ℤ^d`.** -/
theorem mFourierCoeff_perT {φ : (Fin d → ℝ) → ℂ} (hc : Continuous φ) (hs : HasCompactSupport φ)
    (n : Fin d → ℤ) : mFourierCoeff (perT φ) n = ∫ y, ef n y * φ y := by
  obtain ⟨R, hR⟩ := exists_support_bound hs
  set Q : Set (Fin d → ℝ) := Set.pi univ fun _ => Ico (0 : ℝ) 1
  -- the coefficient as an integral over the cube
  have h1 : mFourierCoeff (perT φ) n = ∫ x in Q, ef n x * per φ x := by
    rw [mFourierCoeff_eq_integral _ _ 0]
    have hset : {x : Fin d → ℝ | ∀ i, x i ∈ Ioc ((0 : Fin d → ℝ) i) ((0 : Fin d → ℝ) i + 1)} =
        Set.pi univ fun i => Ioc ((0 : Fin d → ℝ) i) ((1 : Fin d → ℝ) i) := by
      ext x; simp
    have hae : (Set.pi univ fun i => Ioc ((0 : Fin d → ℝ) i) ((1 : Fin d → ℝ) i)) =ᵐ[volume] Q :=
      (Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ => volume)).trans
        (Measure.univ_pi_Ico_ae_eq_Icc (μ := fun _ => volume)).symm
    rw [hset, setIntegral_congr_set hae]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show mFourier (-n) (torusMk x) • perT φ (torusMk x) = _
    rw [perT_torusMk, smul_eq_mul]; rfl
  -- tiling
  have hF := ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin d)) (volume : Measure (Fin d → ℝ))
  rw [ZSpan.fundamentalDomain_pi_basisFun] at hF
  have : Countable (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin d)))).toAddSubgroup :=
    Countable.of_equiv _ intLatticeEquiv
  have hint : Integrable fun y => ef n y * φ y := by
    simpa using integrable_ef_mul_shift hc hs n 0
  rw [h1, hF.integral_eq_tsum' _ hint, ← intLatticeEquiv.tsum_eq, ← (Equiv.neg _).tsum_eq]
  have hterm : ∀ m : Fin d → ℤ, (∫ x in Q, ef n (-intLatticeEquiv ((Equiv.neg _) m) +ᵥ x) *
      φ (-intLatticeEquiv ((Equiv.neg _) m) +ᵥ x)) = ∫ x in Q, ef n x * φ (x + intVec m) := by
    intro m
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have e : (-intLatticeEquiv ((Equiv.neg _) m) +ᵥ x : Fin d → ℝ) = x + intVec m := by
      rw [AddSubgroup.vadd_def, vadd_eq_add, AddSubgroup.coe_neg, intLatticeEquiv_coe]
      ext i; simp [intVec]; ring
    simp only [e, ef_add_intVec]
  rw [tsum_congr hterm, tsum_eq_sum (s := box d ⌈R + 1⌉₊) (fun m hm =>
    setIntegral_eq_zero_of_forall_eq_zero fun x hx => by
      rw [eq_zero_off_box hR (norm_le_one_of_mem_cube hx) hm, mul_zero]),
    ← integral_finsetSum _ (fun m _ => (integrable_ef_mul_shift hc hs n _).integrableOn)]
  refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ico) fun x hx => ?_
  rw [per_eq_sum hR (norm_le_one_of_mem_cube hx), Finset.mul_sum]

/-- **Poisson summation on `ℤ^d`** for a continuous compactly supported `φ` with summable Fourier coefficients
`c_n = ∫ φ(y) e^{-2πi n·y} dy`: `∑_m φ(m) = ∑_n c_n`. -/
theorem poisson_torus {φ : (Fin d → ℝ) → ℂ} (hc : Continuous φ) (hs : HasCompactSupport φ)
    (hsum : Summable fun n : Fin d → ℤ => ∫ y, ef n y * φ y) :
    ∑' m : Fin d → ℤ, φ (intVec m) = ∑' n : Fin d → ℤ, ∫ y, ef n y * φ y := by
  set f : C(UnitAddTorus (Fin d), ℂ) := ⟨perT φ, continuous_perT hc hs⟩
  have hcoef : mFourierCoeff f = fun n => ∫ y, ef n y * φ y := funext (mFourierCoeff_perT hc hs)
  have h := hasSum_mFourier_series_apply_of_summable (f := f) (by rw [hcoef]; exact hsum) (torusMk 0)
  rw [hcoef] at h
  have h0 : ∀ n : Fin d → ℤ, mFourier n (torusMk (0 : Fin d → ℝ)) = 1 := by
    intro n
    simp [mFourier, torusMk]
  simp only [h0, smul_eq_mul, mul_one] at h
  rw [h.tsum_eq]
  show _ = perT φ (torusMk 0)
  rw [perT_torusMk]
  simp [per]

/-! ### The rescaled form on `Freq d` -/

/-- **The paper's discrete taper transform** `h^d ∑_{t ∈ hℤ^d} χ(t) e^{-iξ·t}` (lattice-sum definition). -/
noncomputable def latticeHat (χ : Freq d → ℂ) (h : ℝ) (ξ : Freq d) : ℂ :=
  (h ^ d : ℝ) * ∑' m : Fin d → ℤ,
    Complex.exp (-(⟪latticePt d h m, ξ⟫ : ℂ) * Complex.I) * χ (latticePt d h m)

/-- `y ↦ h y` as a map `ℝ^d → Freq d`. -/
noncomputable def scaleLp (h : ℝ) (y : Fin d → ℝ) : Freq d := WithLp.toLp 2 (h • y)

lemma scaleLp_intVec (h : ℝ) (m : Fin d → ℤ) : scaleLp h (intVec m) = latticePt d h m := by
  ext i; simp [scaleLp, intVec, latticePt]

lemma inner_scaleLp_latticePt (h : ℝ) (hh : h ≠ 0) (y : Fin d → ℝ) (n : Fin d → ℤ) :
    ⟪scaleLp h y, latticePt d (2 * π / h) n⟫ = 2 * π * ∑ i, (n i : ℝ) * y i := by
  rw [PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [scaleLp, latticePt, PiLp.toLp_apply, Pi.smul_apply, smul_eq_mul, RCLike.inner_apply,
    conj_trivial]
  field_simp

/-- **Poisson summation, lattice form**: for `χ` continuous with compact support and `h > 0`, if the periodization
`∑_p χ̂(ξ + 2πp/h)` converges absolutely, then `h^d ∑_{t ∈ hℤ^d} χ(t) e^{-iξ·t} = ∑_p χ̂(ξ + 2πp/h)`. -/
theorem poisson_lattice {χ : Freq d → ℂ} (hc : Continuous χ) (hs : HasCompactSupport χ) {h : ℝ} (hh : 0 < h)
    (ξ : Freq d) (hsum : Summable fun p : Fin d → ℤ => paperFT χ (ξ + latticePt d (2 * π / h) p)) :
    latticeHat χ h ξ = perHat (paperFT χ) h ξ := by
  set φ : (Fin d → ℝ) → ℂ := fun y =>
    Complex.exp (-(⟪scaleLp h y, ξ⟫ : ℂ) * Complex.I) * χ (scaleLp h y)
  have hL : Continuous (scaleLp (d := d) h) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_const_smul h)
  have hφc : Continuous φ := by
    refine Continuous.mul ?_ (hc.comp hL)
    fun_prop
  set e : (Fin d → ℝ) ≃ₜ Freq d :=
    (Homeomorph.smulOfNeZero h hh.ne').trans (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toHomeomorph
  have he : ∀ y, e y = scaleLp h y := fun y => rfl
  have hφs : HasCompactSupport φ := by
    exact (hs.comp_homeomorph e).mul_left (f := fun y => Complex.exp (-(⟪scaleLp h y, ξ⟫ : ℂ) * Complex.I))
  have hcoef : ∀ n : Fin d → ℤ, ∫ y, ef n y * φ y =
      (((h ^ d)⁻¹ : ℝ) : ℂ) * paperFT χ (ξ + latticePt d (2 * π / h) n) := by
    intro n
    set G : Freq d → ℂ := fun t =>
      Complex.exp (-(⟪t, ξ + latticePt d (2 * π / h) n⟫ : ℂ) * Complex.I) * χ t
    have pt : ∀ y, ef n y * φ y = G (scaleLp h y) := by
      intro y
      simp only [G, φ, ef_apply]
      rw [inner_add_right, inner_scaleLp_latticePt h hh.ne' y n, ← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast; ring
    simp_rw [pt, scaleLp]
    rw [Measure.integral_comp_smul (μ := (volume : Measure (Fin d → ℝ))) (fun y => G (WithLp.toLp 2 y)) h,
      Module.finrank_fin_fun, (PiLp.volume_preserving_toLp (Fin d)).integral_comp
        (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding G,
      abs_of_pos (by positivity), Complex.real_smul]
    rfl
  have hsum' : Summable fun n : Fin d → ℤ => ∫ y, ef n y * φ y := by
    simp_rw [hcoef]; exact hsum.mul_left _
  have hP := poisson_torus hφc hφs hsum'
  simp_rw [hcoef, tsum_mul_left] at hP
  unfold latticeHat perHat
  have hl : ∀ m : Fin d → ℤ, φ (intVec m) =
      Complex.exp (-(⟪latticePt d h m, ξ⟫ : ℂ) * Complex.I) * χ (latticePt d h m) := by
    intro m; simp only [φ, scaleLp_intVec]
  simp_rw [← hl, hP, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (pow_pos hh d).ne',
    Complex.ofReal_one, one_mul]

/-- The periodization of a rapidly decreasing function converges absolutely. -/
theorem summable_periodization {A : Freq d → ℂ} (hA : RapidDecay A) {a : ℝ} (ha : 0 < a) (ξ : Freq d) :
    Summable fun p : Fin d → ℤ => A (ξ + latticePt d a p) := by
  set t : ℝ := d + 1
  obtain ⟨C, hC0, hC⟩ := hA.nonneg_const t
  have hS := (summable_lattice_rpow_all (d := d) ha (r := -t) (by simp [t])).mul_left
    (C * (1 + ‖ξ‖) ^ t)
  refine Summable.of_norm_bounded_eventually hS ?_
  filter_upwards [Filter.eventually_cofinite_ne 0] with p hp
  have hpos : 0 < ‖latticePt d a p‖ := by
    rw [latticePt_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    exact mul_pos ha (lt_of_lt_of_le one_pos (one_le_norm_latticePt hp))
  have hξ : 0 < 1 + ‖ξ‖ := by positivity
  have hle : ‖latticePt d a p‖ / (1 + ‖ξ‖) ≤ 1 + ‖ξ + latticePt d a p‖ := by
    rw [div_le_iff₀ hξ]
    have := norm_sub_le (ξ + latticePt d a p) ξ
    rw [add_sub_cancel_left] at this
    nlinarith [norm_nonneg ξ, norm_nonneg (ξ + latticePt d a p)]
  calc ‖A (ξ + latticePt d a p)‖ ≤ C * (1 + ‖ξ + latticePt d a p‖) ^ (-t) := hC _
    _ ≤ C * (‖latticePt d a p‖ / (1 + ‖ξ‖)) ^ (-t) :=
        mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (by positivity) hle (by simp [t]; linarith)) hC0
    _ = C * (1 + ‖ξ‖) ^ t * ‖latticePt d a p‖ ^ (-t) := by
        rw [div_rpow hpos.le hξ.le, rpow_neg hpos.le, rpow_neg hξ.le, div_eq_mul_inv, inv_inv]
        ring

/-- **Lemma `lem:disctaper` with the paper's lattice-sum definition** of the discrete taper transform,
`χ̂_h(ξ) = h^d ∑_{t ∈ hℤ^d} χ(t) e^{-iξ·t}` (`latticeHat`), for `χ ∈ C_c^∞(ℝ^d)` real: there is `C_M` such that for
all `0 < h ≤ h₀`, `|χ̂_h(ξ) - χ̂(ξ)| ≤ C_M h^M` for `|ξ|_∞ ≤ π/h`, and `|χ̂_h(ξ)| ≤ C_M {1 + dist_h(ξ, 0)}^{-M}` for
all `ξ`. By Poisson summation (`poisson_lattice`) this is `lem_disctaper_paper`, stated there for the
periodization `∑_p χ̂(ξ + 2πp/h)`. -/
theorem lem_disctaper_lattice (hd : 0 < d) {χ : Freq d → ℝ}
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hs : HasCompactSupport χ) {h₀ : ℝ} (hh₀ : 0 < h₀) (M : ℝ) :
    ∃ C : ℝ, ∀ h : ℝ, 0 < h → h ≤ h₀ →
      (∀ ξ : Freq d, (∀ i, |ξ i| ≤ π / h) →
        ‖latticeHat (fun t => (χ t : ℂ)) h ξ - paperFT (fun t => (χ t : ℂ)) ξ‖ ≤ C * h ^ M) ∧
      (∀ ξ : Freq d, ‖latticeHat (fun t => (χ t : ℂ)) h ξ‖ ≤ C * (1 + distH h ξ) ^ (-M)) := by
  have hχc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ)) := Complex.ofRealCLM.contDiff.comp hχ
  have hsc : HasCompactSupport (fun t => (χ t : ℂ)) := hs.comp_left Complex.ofReal_zero
  have hP : ∀ h : ℝ, 0 < h → ∀ ξ, latticeHat (fun t => (χ t : ℂ)) h ξ = perHat (paperFT fun t => (χ t : ℂ)) h ξ :=
    fun h hh ξ => poisson_lattice hχc.continuous hsc hh ξ
      (summable_periodization (paperFT_rapidDecay hχc hsc) (by positivity) ξ)
  obtain ⟨C, hC⟩ := lem_disctaper_paper hd hχ hs hh₀ M
  exact ⟨C, fun h hh hle => by simp_rw [hP h hh]; exact hC h hh hle⟩

end GaussianLean
