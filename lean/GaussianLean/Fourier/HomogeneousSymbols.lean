import Mathlib
import GaussianLean.Dichotomy.Expansions

/-!
# Symbol calculus for homogeneous terms with a `C²` angular factor
(paper: "Multiply each homogeneous term by `1 - η₀` … since the angular factors are
`C²`, [the results] satisfy the symbol bounds of Lemma `lem:smooth`"; Assumption `ass:B`, `c_j(θ, ·) ∈ C²(S^{d-1})`)

Let `g : V → ℝ` be `0`-homogeneous (`g(tω) = g(ω)` for `t > 0`) and `C²` on `{ω ≠ 0}` — e.g. `g(ω) = c(ω/|ω|)` for
`c ∈ C²(S^{d-1})` — and `h(ω) = g(ω) |ω|^{-a}`, `a ≥ 0`.

* `fderiv_homog`: a function homogeneous of degree `s` on `{ω ≠ 0}` has a derivative homogeneous of degree `s - 1`.
* `homog_term_contDiffOn`, `homog_term_homog`, `homog_term_fderiv_homog`, `homog_term_fderiv2_homog`:
  `h` is `C²` on `{ω ≠ 0}` and `D^m h(tω) = t^{-a-m} D^m h(ω)` for `t > 0`, `m = 0, 1, 2`.
* `homog_term_bounds`: `|h(ω)| ≤ C₀|ω|^{-a}`, `‖Dh(ω)‖ ≤ C₁|ω|^{-a-1}`, `‖D²h(ω)‖ ≤ C₂|ω|^{-a-2}` for `ω ≠ 0`
  (compactness of the unit sphere, `bound_of_homog`).
* `cutoffBump`: the smooth bump `η₀` (a `ContDiffBump` at `0`, `η₀ = 1` on `|ω| ≤ 1/4`, `η₀ = 0` on `|ω| ≥ 1/2`).
* `symbolBounds_cutoff_homog`: `p = (1 - η₀) h` is `C²` on `V`, bounded, with `‖D^m p(ω)‖ ≤ C(1+|ω|)^{-a-m}`
  (`m = 0, 1, 2`), i.e. `SymbolBounds p a`, and `p = h` on `|ω| > 1/2` (in particular on `|ω| ≥ 1`).

No Leibniz rule is needed: `p` is `C²` on all of `V`, so its derivatives are bounded on the compact ball
`|ω| ≤ 1`, and `p = h` on the open set `|ω| > 1/2` gives the decay outside.
-/

open Real Filter Topology Metric

noncomputable section

set_option linter.unusedSectionVars false

namespace GaussianLean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The punctured space `{ω ≠ 0}`. -/
def puncture (V : Type*) [NormedAddCommGroup V] : Set V := {x | x ≠ 0}

lemma isOpen_puncture : IsOpen (puncture V) := isOpen_ne

lemma sphere_subset_puncture : sphere (0 : V) 1 ⊆ puncture V := fun x hx => by
  have : ‖x‖ = 1 := by simpa using hx
  exact fun h => by rw [h, norm_zero] at this; exact zero_ne_one this

/-! ### Homogeneity of derivatives -/

/-- **Derivative of a homogeneous function.** If `G(t x) = t^s G(x)` for all `x ≠ 0`, then
`DG(tω) = t^{s-1} DG(ω)` (for `ω ≠ 0`, `G` differentiable at `ω` and `tω`). -/
theorem fderiv_homog {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : V → F} {s t : ℝ} (ht : 0 < t)
    {ω : V} (hω : ω ≠ 0) (hG : ∀ x : V, x ≠ 0 → G (t • x) = t ^ s • G x)
    (hd : DifferentiableAt ℝ G (t • ω)) (hd' : DifferentiableAt ℝ G ω) :
    fderiv ℝ G (t • ω) = t ^ (s - 1) • fderiv ℝ G ω := by
  have h1 : HasFDerivAt (fun x => G (t • x)) ((fderiv ℝ G (t • ω)).comp (t • ContinuousLinearMap.id ℝ V)) ω :=
    hd.hasFDerivAt.comp ω ((hasFDerivAt_id ω).const_smul t)
  have hev : (fun x => G (t • x)) =ᶠ[𝓝 ω] (fun x => t ^ s • G x) :=
    Filter.eventually_of_mem (isOpen_ne.mem_nhds hω) fun x hx => hG x hx
  have h2 : HasFDerivAt (fun x => G (t • x)) (t ^ s • fderiv ℝ G ω) ω :=
    (hd'.hasFDerivAt.const_smul (t ^ s)).congr_of_eventuallyEq hev
  have h3 := h1.unique h2
  have h4 : (fderiv ℝ G (t • ω)).comp (t • ContinuousLinearMap.id ℝ V) = t • fderiv ℝ G (t • ω) := by
    ext v; simp
  rw [h4] at h3
  have := congrArg (fun L => t⁻¹ • L) h3
  simp only [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at this
  rw [this, Real.rpow_sub_one ht.ne', div_eq_inv_mul]

/-- Norm form of `fderiv_homog`: `‖DG(tω)‖ = t^{s-1} ‖DG(ω)‖`. -/
theorem norm_fderiv_homog {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : V → F} {s t : ℝ}
    (ht : 0 < t) {ω : V} (hω : ω ≠ 0) (hG : ∀ x : V, x ≠ 0 → G (t • x) = t ^ s • G x)
    (hd : DifferentiableAt ℝ G (t • ω)) (hd' : DifferentiableAt ℝ G ω) :
    ‖fderiv ℝ G (t • ω)‖ = t ^ (s - 1) * ‖fderiv ℝ G ω‖ := by
  rw [fderiv_homog ht hω hG hd hd', norm_smul, Real.norm_of_nonneg (Real.rpow_pos_of_pos ht _).le]

/-- **Bound of a homogeneous function by compactness of the sphere.** If `G` is continuous on `{x ≠ 0}` and
`G(tx) = t^s G(x)` for `t > 0`, `x ≠ 0`, then `‖G(ω)‖ ≤ C |ω|^s` for `ω ≠ 0`. -/
theorem bound_of_homog {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : V → F} {s : ℝ}
    (hc : ContinuousOn G (puncture V)) (hG : ∀ t : ℝ, 0 < t → ∀ x : V, x ≠ 0 → ‖G (t • x)‖ = t ^ s * ‖G x‖) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ω : V, ω ≠ 0 → ‖G ω‖ ≤ C * ‖ω‖ ^ s := by
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : V) 1).exists_bound_of_continuousOn
    (hc.mono sphere_subset_puncture)
  refine ⟨max M 0, le_max_right _ _, fun ω hω => ?_⟩
  have hn : 0 < ‖ω‖ := norm_pos_iff.2 hω
  set y := ‖ω‖⁻¹ • ω
  have hy : ‖y‖ = 1 := by
    simp only [y, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have hy0 : y ≠ 0 := fun h => by rw [h, norm_zero] at hy; exact zero_ne_one hy
  have hωy : ω = ‖ω‖ • y := by simp only [y, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  have hny : ‖ω‖ • y = ω := hωy.symm
  have := hG _ hn y hy0
  rw [hny] at this
  rw [this, mul_comm]
  exact mul_le_mul_of_nonneg_right ((hM y (by simpa using hy)).trans (le_max_left _ _))
    (Real.rpow_pos_of_pos hn _).le

/-! ### The homogeneous term `h(ω) = g(ω)|ω|^{-a}` -/

/-- The homogeneous term `h(ω) = g(ω)|ω|^{-a}`. -/
def homogTerm (g : V → ℝ) (a : ℝ) (ω : V) : ℝ := g ω * ‖ω‖ ^ (-a)

variable {g : V → ℝ} {a : ℝ}

theorem homog_term_contDiffOn (hg : ContDiffOn ℝ 2 g (puncture V)) :
    ContDiffOn ℝ 2 (homogTerm g a) (puncture V) := by
  refine hg.mul fun x hx => ?_
  exact ((Real.contDiffAt_rpow_const_of_ne (norm_ne_zero_iff.2 hx)).comp x
    (contDiffAt_norm ℝ hx)).contDiffWithinAt

/-- `h(tω) = t^{-a} h(ω)`. -/
theorem homog_term_homog (hg0 : ∀ t : ℝ, 0 < t → ∀ x : V, g (t • x) = g x) {t : ℝ} (ht : 0 < t) (x : V) :
    homogTerm g a (t • x) = t ^ (-a) • homogTerm g a x := by
  simp only [homogTerm, hg0 t ht, norm_smul, Real.norm_eq_abs, abs_of_pos ht, smul_eq_mul,
    Real.mul_rpow ht.le (norm_nonneg _)]
  ring

lemma homog_term_differentiableAt (hg : ContDiffOn ℝ 2 g (puncture V)) {x : V} (hx : x ≠ 0) :
    DifferentiableAt ℝ (homogTerm g a) x :=
  ((homog_term_contDiffOn (a := a) hg).differentiableOn (by norm_num)).differentiableAt
    (isOpen_puncture.mem_nhds hx)

lemma homog_term_fderiv_contDiffOn (hg : ContDiffOn ℝ 2 g (puncture V)) :
    ContDiffOn ℝ 1 (fderiv ℝ (homogTerm g a)) (puncture V) :=
  (homog_term_contDiffOn hg).fderiv_of_isOpen isOpen_puncture (by norm_num)

lemma homog_term_fderiv_differentiableAt (hg : ContDiffOn ℝ 2 g (puncture V)) {x : V} (hx : x ≠ 0) :
    DifferentiableAt ℝ (fderiv ℝ (homogTerm g a)) x :=
  ((homog_term_fderiv_contDiffOn (a := a) hg).differentiableOn (by norm_num)).differentiableAt
    (isOpen_puncture.mem_nhds hx)

lemma smul_ne_zero' {t : ℝ} (ht : 0 < t) {x : V} (hx : x ≠ 0) : t • x ≠ 0 := smul_ne_zero ht.ne' hx

/-- `Dh(tω) = t^{-a-1} Dh(ω)`. -/
theorem homog_term_fderiv_homog (hg0 : ∀ t : ℝ, 0 < t → ∀ x : V, g (t • x) = g x)
    (hg : ContDiffOn ℝ 2 g (puncture V)) {t : ℝ} (ht : 0 < t) {x : V} (hx : x ≠ 0) :
    fderiv ℝ (homogTerm g a) (t • x) = t ^ (-a - 1) • fderiv ℝ (homogTerm g a) x :=
  fderiv_homog ht hx (fun y _ => homog_term_homog hg0 ht y)
    (homog_term_differentiableAt hg (smul_ne_zero' ht hx)) (homog_term_differentiableAt hg hx)

/-- **Symbol bounds of the homogeneous term** on `{ω ≠ 0}`:
`|h(ω)| ≤ C|ω|^{-a}`, `‖Dh(ω)‖ ≤ C|ω|^{-a-1}`, `‖D²h(ω)‖ ≤ C|ω|^{-a-2}`. -/
theorem homog_term_bounds (hg0 : ∀ t : ℝ, 0 < t → ∀ x : V, g (t • x) = g x)
    (hg : ContDiffOn ℝ 2 g (puncture V)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ω : V, ω ≠ 0 →
      |homogTerm g a ω| ≤ C * ‖ω‖ ^ (-a) ∧ ‖fderiv ℝ (homogTerm g a) ω‖ ≤ C * ‖ω‖ ^ (-a - 1) ∧
        ‖fderiv ℝ (fderiv ℝ (homogTerm g a)) ω‖ ≤ C * ‖ω‖ ^ (-a - 2) := by
  have hc := homog_term_contDiffOn (a := a) hg
  have c0 : ContinuousOn (homogTerm g a) (puncture V) := hc.continuousOn
  have c1 : ContinuousOn (fderiv ℝ (homogTerm g a)) (puncture V) :=
    hc.continuousOn_fderiv_of_isOpen isOpen_puncture (by norm_num)
  have c2 : ContinuousOn (fderiv ℝ (fderiv ℝ (homogTerm g a))) (puncture V) :=
    (homog_term_fderiv_contDiffOn hg).continuousOn_fderiv_of_isOpen isOpen_puncture le_rfl
  have e0 : ∀ t : ℝ, 0 < t → ∀ x : V, x ≠ 0 → homogTerm g a (t • x) = t ^ (-a) • homogTerm g a x :=
    fun t ht x _ => homog_term_homog hg0 ht x
  have e1 : ∀ t : ℝ, 0 < t → ∀ x : V, x ≠ 0 →
      fderiv ℝ (homogTerm g a) (t • x) = t ^ (-a - 1) • fderiv ℝ (homogTerm g a) x :=
    fun t ht x hx => homog_term_fderiv_homog hg0 hg ht hx
  have pos : ∀ t : ℝ, 0 < t → ‖t ^ (-a)‖ = t ^ (-a) ∧ ‖t ^ (-a - 1)‖ = t ^ (-a - 1) ∧
      ‖t ^ (-a - 2)‖ = t ^ (-a - 2) := fun t ht =>
    ⟨Real.norm_of_nonneg (Real.rpow_pos_of_pos ht _).le, Real.norm_of_nonneg (Real.rpow_pos_of_pos ht _).le,
      Real.norm_of_nonneg (Real.rpow_pos_of_pos ht _).le⟩
  obtain ⟨C₀, hC₀, h₀⟩ := bound_of_homog (G := homogTerm g a) c0 fun t ht x hx => by
    rw [e0 t ht x hx, norm_smul, (pos t ht).1]
  obtain ⟨C₁, hC₁, h₁⟩ := bound_of_homog (G := fderiv ℝ (homogTerm g a)) c1 fun t ht x hx => by
    rw [e1 t ht x hx, norm_smul, (pos t ht).2.1]
  obtain ⟨C₂, hC₂, h₂⟩ := bound_of_homog (G := fderiv ℝ (fderiv ℝ (homogTerm g a))) c2 fun t ht x hx => by
    have := norm_fderiv_homog (s := -a - 1) ht hx (fun y hy => homog_term_fderiv_homog hg0 hg ht hy)
      (homog_term_fderiv_differentiableAt hg (smul_ne_zero' ht hx)) (homog_term_fderiv_differentiableAt hg hx)
    rw [this, show -a - 1 - 1 = -a - 2 by ring]
  refine ⟨C₀ + C₁ + C₂, by positivity, fun ω hω => ⟨?_, ?_, ?_⟩⟩
  · have := h₀ ω hω; rw [Real.norm_eq_abs] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg ω) _))
  · exact (h₁ ω hω).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg ω) _))
  · exact (h₂ ω hω).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg ω) _))

/-! ### The cut-off term -/

/-- The cutoff bump `η₀`: smooth, `= 1` on `|ω| ≤ 1/4`, `= 0` on `|ω| ≥ 1/2`. -/
def cutoffBump (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] : ContDiffBump (0 : V) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- The cut-off homogeneous term `p = (1 - η₀) h`. -/
def cutoffTerm (g : V → ℝ) (a : ℝ) (ω : V) : ℝ := (1 - cutoffBump V ω) * homogTerm g a ω

lemma cutoffTerm_eq_of_lt {x : V} (hx : 1 / 2 < ‖x‖) : cutoffTerm g a x = homogTerm g a x := by
  have : cutoffBump V x = 0 :=
    (cutoffBump V).zero_of_le_dist (by rw [dist_zero_right]; exact hx.le)
  simp [cutoffTerm, this]

lemma cutoffTerm_eventuallyEq {x : V} (hx : 1 / 2 < ‖x‖) : cutoffTerm g a =ᶠ[𝓝 x] homogTerm g a :=
  Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds
    (show x ∈ {b : V | (1 / 2 : ℝ) < ‖b‖} from hx))
    fun y (hy : y ∈ {b : V | (1 / 2 : ℝ) < ‖b‖}) => cutoffTerm_eq_of_lt hy

theorem cutoffTerm_contDiff (hg : ContDiffOn ℝ 2 g (puncture V)) : ContDiff ℝ 2 (cutoffTerm g a) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    have hev : cutoffTerm g a =ᶠ[𝓝 (0 : V)] fun _ => (0 : ℝ) := by
      have : ball (0 : V) (1 / 4) ∈ 𝓝 (0 : V) := ball_mem_nhds _ (by norm_num)
      refine Filter.mem_of_superset this fun y hy => ?_
      have : cutoffBump V y = 1 := (cutoffBump V).one_of_mem_closedBall (ball_subset_closedBall hy)
      simp [cutoffTerm, this]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · exact (contDiffAt_const.sub (cutoffBump V).contDiff.contDiffAt).mul
      ((homog_term_contDiffOn hg).contDiffAt (isOpen_puncture.mem_nhds hx))

/-- **Weighted bound.** A continuous `G ≥ 0` with `G(ω) ≤ K|ω|^{-s}` for `|ω| ≥ 1`, `s ≥ 0`, satisfies
`G(ω) ≤ C(1+|ω|)^{-s}` on `V` (compactness of the closed unit ball). -/
theorem weight_bound_of_continuous {G : V → ℝ} (hG : Continuous G) {s K : ℝ} (hs : 0 ≤ s)
    (hK : ∀ ω : V, 1 ≤ ‖ω‖ → G ω ≤ K * ‖ω‖ ^ (-s)) :
    ∃ C : ℝ, ∀ ω : V, G ω ≤ C * (1 + ‖ω‖) ^ (-s) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : V) 1).exists_bound_of_continuousOn hG.continuousOn
  refine ⟨(|M| + |K|) * 2 ^ s, fun ω => ?_⟩
  have h1 : 0 < 1 + ‖ω‖ := by positivity
  have hw : 0 < (1 + ‖ω‖) ^ (-s) := Real.rpow_pos_of_pos h1 _
  have h2t : 0 < (2 : ℝ) ^ s := Real.rpow_pos_of_pos (by norm_num) _
  have hsplit : (|M| + |K|) * 2 ^ s * (1 + ‖ω‖) ^ (-s) =
      |M| * (2 ^ s * (1 + ‖ω‖) ^ (-s)) + |K| * (2 ^ s * (1 + ‖ω‖) ^ (-s)) := by ring
  rcases le_or_gt 1 ‖ω‖ with hω | hω
  · have hk : 0 < ‖ω‖ := by linarith
    have e : ‖ω‖ ^ (-s) ≤ 2 ^ s * (1 + ‖ω‖) ^ (-s) := by
      have h3 : (2 * ‖ω‖) ^ (-s) ≤ (1 + ‖ω‖) ^ (-s) :=
        Real.rpow_le_rpow_of_nonpos h1 (by linarith) (by linarith)
      rw [Real.mul_rpow (by norm_num) hk.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at h3
      have : ‖ω‖ ^ (-s) = 2 ^ s * ((2 ^ s)⁻¹ * ‖ω‖ ^ (-s)) := by field_simp
      rw [this]; exact mul_le_mul_of_nonneg_left h3 h2t.le
    have := mul_nonneg (abs_nonneg M) (mul_nonneg h2t.le hw.le)
    calc G ω ≤ K * ‖ω‖ ^ (-s) := hK ω hω
      _ ≤ |K| * ‖ω‖ ^ (-s) := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |K| * (2 ^ s * (1 + ‖ω‖) ^ (-s)) := mul_le_mul_of_nonneg_left e (abs_nonneg _)
      _ ≤ _ := by rw [hsplit]; linarith
  · have e : 1 ≤ 2 ^ s * (1 + ‖ω‖) ^ (-s) := by
      have h3 : (2 : ℝ) ^ (-s) ≤ (1 + ‖ω‖) ^ (-s) :=
        Real.rpow_le_rpow_of_nonpos h1 (by linarith) (by linarith)
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at h3
      have := mul_le_mul_of_nonneg_left h3 h2t.le
      rwa [mul_inv_cancel₀ h2t.ne'] at this
    have hb : G ω ≤ M := by
      have := hM ω (by simpa using hω.le); rw [Real.norm_eq_abs] at this
      exact (le_abs_self _).trans this
    have := mul_nonneg (abs_nonneg K) (mul_nonneg h2t.le hw.le)
    calc G ω ≤ M := hb
      _ ≤ |M| := le_abs_self _
      _ ≤ |M| * (2 ^ s * (1 + ‖ω‖) ^ (-s)) := le_mul_of_one_le_right (abs_nonneg _) e
      _ ≤ _ := by rw [hsplit]; linarith

/-- **Symbol bounds of the cut-off homogeneous term** (Lemma `lem:smooth` input). For `g` `0`-homogeneous and `C²`
on `{ω ≠ 0}` and `a ≥ 0`, `p = (1 - η₀) g |·|^{-a}` is `C²`, bounded, `‖D^m p(ω)‖ ≤ C(1+|ω|)^{-a-m}` (`m = 0,1,2`),
and `p(ω) = g(ω)|ω|^{-a}` for `|ω| > 1/2`. -/
theorem symbolBounds_cutoffTerm (hg0 : ∀ t : ℝ, 0 < t → ∀ x : V, g (t • x) = g x)
    (hg : ContDiffOn ℝ 2 g (puncture V)) (ha : 0 ≤ a) :
    SymbolBounds (cutoffTerm g a) a ∧ (∃ C₀, ∀ ω : V, |cutoffTerm g a ω| ≤ C₀ * (1 + ‖ω‖) ^ (-a)) ∧
      ∀ ω : V, 1 / 2 < ‖ω‖ → cutoffTerm g a ω = g ω * ‖ω‖ ^ (-a) := by
  have hp := cutoffTerm_contDiff (a := a) hg
  obtain ⟨C, -, hC⟩ := homog_term_bounds (a := a) hg0 hg
  have hfar : ∀ ω : V, 1 ≤ ‖ω‖ → ω ≠ 0 ∧ 1 / 2 < ‖ω‖ := fun ω hω =>
    ⟨fun h => by rw [h, norm_zero] at hω; linarith, by linarith⟩
  -- `m = 0`
  obtain ⟨K₀, hK₀⟩ := weight_bound_of_continuous (G := fun ω => |cutoffTerm g a ω|) hp.continuous.abs ha
    (K := C) fun ω hω => by
      obtain ⟨h0, h2⟩ := hfar ω hω
      show _ ≤ _; rw [cutoffTerm_eq_of_lt h2]; exact (hC ω h0).1
  -- `m = 1`
  obtain ⟨K₁, hK₁⟩ := weight_bound_of_continuous (G := fun ω => ‖fderiv ℝ (cutoffTerm g a) ω‖)
    (hp.continuous_fderiv (by norm_num)).norm (s := a + 1) (by linarith) (K := C) fun ω hω => by
      obtain ⟨h0, h2⟩ := hfar ω hω
      show _ ≤ _; rw [(cutoffTerm_eventuallyEq h2).fderiv_eq, show -(a + 1) = -a - 1 by ring]
      exact (hC ω h0).2.1
  -- `m = 2`
  obtain ⟨K₂, hK₂⟩ := weight_bound_of_continuous (G := fun ω => ‖fderiv ℝ (fderiv ℝ (cutoffTerm g a)) ω‖)
    ((hp.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)).norm (s := a + 2)
    (by linarith) (K := C) fun ω hω => by
      obtain ⟨h0, h2⟩ := hfar ω hω
      show _ ≤ _; rw [(cutoffTerm_eventuallyEq h2).fderiv.fderiv_eq, show -(a + 2) = -a - 2 by ring]
      exact (hC ω h0).2.2
  refine ⟨⟨hp, ⟨K₀, fun ω => (hK₀ ω).trans ?_⟩, ⟨K₁, hK₁⟩, ⟨K₂, hK₂⟩⟩, ⟨K₀, hK₀⟩,
    fun ω hω => cutoffTerm_eq_of_lt hω⟩
  have hK0 : 0 ≤ K₀ := by
    have := (abs_nonneg _).trans (hK₀ 0)
    exact nonneg_of_mul_nonneg_left this (Real.rpow_pos_of_pos (by positivity) _)
  exact mul_le_of_le_one_right hK0
    (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith))

end GaussianLean
