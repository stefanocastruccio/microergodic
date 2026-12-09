import Mathlib
import GaussianLean.Fourier.SphericalBessel

/-!
# The Fourier transform of the uniform measure on a sphere, as `j_k`

For `dim V = k + 2`, the spherical average `J_ρ(ω) = ∫ e^{-|y|²} cos⟪ρ y/|y|, ω⟫ dy` (the Fourier transform of the
uniform probability on the sphere of radius `ρ`, times `∫ e^{-|y|²}`) equals `C j_k(ρ|ω|)` with `C > 0`
(`sphAvg_eq`), where `j_k(R) = ∫₀^π sin^k θ cos(R cos θ) dθ` (`GaussianLean/Fourier/SphericalBessel.lean`). Proof: rotate `ω` to `|ω| e₀`,
split `ℝ^{k+2} = ℝ × ℝ^{k+1}` (Fubini), integrate the radial `ℝ^{k+1}` part in polar coordinates
(`integral_fun_norm_addHaar`), and pass to planar polar coordinates in the remaining half-plane
(`integral_comp_polarCoord_symm`).
-/

open Real MeasureTheory Set
open scoped RealInnerProductSpace

noncomputable section

namespace GaussianLean

/-- The profile `e^{-(t²+s²)} cos(R t/√(t²+s²))`. -/
def sphH (R t s : ℝ) : ℝ := exp (-(t ^ 2 + s ^ 2)) * cos (R * (t / √(t ^ 2 + s ^ 2)))

/-- The half-plane integrand `1_{s>0} s^k e^{-(t²+s²)} cos(R t/√(t²+s²))`. -/
def sphF (k : ℕ) (R : ℝ) (p : ℝ × ℝ) : ℝ := {p : ℝ × ℝ | 0 < p.2}.indicator (fun p => p.2 ^ k * sphH R p.1 p.2) p

lemma measurable_sphH (R : ℝ) : Measurable (fun p : ℝ × ℝ => sphH R p.1 p.2) := by
  unfold sphH; fun_prop

lemma sphF_apply (k : ℕ) (R t s : ℝ) :
    sphF k R (t, s) = (Ioi (0 : ℝ)).indicator (fun s => s ^ k * sphH R t s) s := by
  by_cases h : 0 < s
  · simp [sphF, h]
  · simp [sphF, h]

lemma integrableOn_pow_mul_exp_neg_sq (n : ℕ) :
    IntegrableOn (fun s : ℝ => s ^ n * exp (-s ^ 2)) (Ioi 0) := by
  have := integrableOn_rpow_mul_exp_neg_mul_sq (b := 1) one_pos (s := n) (by linarith [n.cast_nonneg (α := ℝ)])
  refine this.congr_fun (fun s hs => ?_) measurableSet_Ioi
  simp [rpow_natCast]

lemma integrable_sphF (k : ℕ) (R : ℝ) : Integrable (sphF k R) (volume : Measure (ℝ × ℝ)) := by
  have hb : Integrable (fun p : ℝ × ℝ => exp (-1 * p.1 ^ 2) *
      (Ioi (0 : ℝ)).indicator (fun s => s ^ k * exp (-s ^ 2)) p.2) (volume.prod volume) :=
    (integrable_exp_neg_mul_sq one_pos).mul_prod
      ((integrableOn_pow_mul_exp_neg_sq k).integrable_indicator measurableSet_Ioi)
  refine hb.mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
  · exact (((by fun_prop : Measurable fun p : ℝ × ℝ => p.2 ^ k).mul (measurable_sphH R)).indicator
      (measurableSet_lt measurable_const measurable_snd)).aestronglyMeasurable
  · obtain ⟨t, s⟩ := p
    rw [sphF_apply]
    by_cases hs : 0 < s
    · simp only [indicator_of_mem (show s ∈ Ioi (0 : ℝ) from hs), sphH, Real.norm_eq_abs]
      rw [abs_mul, abs_mul, abs_of_pos (pow_pos hs k), abs_of_pos (exp_pos _)]
      have : exp (-(t ^ 2 + s ^ 2)) = exp (-1 * t ^ 2) * exp (-s ^ 2) := by rw [← exp_add]; ring_nf
      rw [this]
      have h1 := abs_cos_le_one (R * (t / √(t ^ 2 + s ^ 2)))
      have h2 : 0 ≤ s ^ k * (exp (-1 * t ^ 2) * exp (-s ^ 2)) := by positivity
      nlinarith
    · simp [indicator_of_notMem (show s ∉ Ioi (0 : ℝ) from hs)]

/-- **Planar polar coordinates**: `∫ 1_{s>0} s^k e^{-(t²+s²)} cos(Rt/r) = (∫₀^∞ r^{k+1}e^{-r²}) j_k(R)`. -/
lemma integral_sphF (k : ℕ) (R : ℝ) :
    ∫ p, sphF k R p = (∫ r in Ioi (0 : ℝ), r ^ (k + 1) * exp (-r ^ 2)) * sphJ k R := by
  rw [← integral_comp_polarCoord_symm]
  have hcongr : ∀ p ∈ polarCoord.target, p.1 • sphF k R (polarCoord.symm p) =
      p.1 ^ (k + 1) * exp (-p.1 ^ 2) * (Ioo 0 π).indicator (fun θ => sin θ ^ k * cos (R * cos θ)) p.2 := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    simp only [mem_Ioi] at hr
    simp only [mem_Ioo] at hθ
    change r • sphF k R (r * cos θ, r * sin θ) = _
    rw [sphF_apply, smul_eq_mul]
    have e1 : (r * cos θ) ^ 2 + (r * sin θ) ^ 2 = r ^ 2 := by
      linear_combination r ^ 2 * cos_sq_add_sin_sq θ
    have e2 : r * cos θ / √(r ^ 2) = cos θ := by rw [Real.sqrt_sq hr.le]; field_simp
    by_cases h : 0 < θ
    · have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi h hθ.2
      rw [indicator_of_mem (show r * sin θ ∈ Ioi (0 : ℝ) from mul_pos hr hs),
        indicator_of_mem (show θ ∈ Ioo 0 π from ⟨h, hθ.2⟩), sphH, e1, e2]
      ring
    · have hs : sin θ ≤ 0 := sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.1 h) hθ.1.le
      rw [indicator_of_notMem (show r * sin θ ∉ Ioi (0 : ℝ) from fun h' =>
          absurd (mem_Ioi.1 h') (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hr.le hs))),
        indicator_of_notMem (show θ ∉ Ioo 0 π from fun h' => h h'.1)]
      simp
  rw [setIntegral_congr_fun (polarCoord.open_target.measurableSet) hcongr]
  change ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, _ ∂(volume.prod volume) = _
  rw [setIntegral_prod_mul (fun r : ℝ => r ^ (k + 1) * exp (-r ^ 2))
    (fun θ => (Ioo 0 π).indicator (fun θ => sin θ ^ k * cos (R * cos θ)) θ)]
  congr 1
  rw [setIntegral_indicator measurableSet_Ioo,
    show Ioo (-π) π ∩ Ioo 0 π = Ioo 0 π by
      ext θ; simp only [mem_inter_iff, mem_Ioo]; constructor
      · rintro ⟨_, h⟩; exact h
      · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith [pi_pos], h2⟩, h1, h2⟩,
    sphJ, intervalIntegral.integral_of_le pi_pos.le, integral_Ioc_eq_integral_Ioo]

lemma integral_pow_mul_exp_neg_sq_pos (n : ℕ) : 0 < ∫ r in Ioi (0 : ℝ), r ^ n * exp (-r ^ 2) := by
  have h := integral_rpow_mul_exp_neg_rpow (p := 2) (q := n) two_pos (by linarith [n.cast_nonneg (α := ℝ)])
  have e : (∫ r in Ioi (0 : ℝ), r ^ n * exp (-r ^ 2)) = ∫ r in Ioi (0 : ℝ), r ^ (n : ℝ) * exp (-r ^ (2 : ℝ)) :=
    setIntegral_congr_fun measurableSet_Ioi fun r _ => by simp [rpow_natCast]
  rw [e, h]
  exact mul_pos (by norm_num) (Gamma_pos_of_pos (by positivity))

/-- `ℝ^{k+2} ≃ ℝ × ℝ^{k+1}`, `z ↦ (z₀, (z₁,…))`. -/
def splitEquiv (k : ℕ) : EuclideanSpace ℝ (Fin (k + 2)) ≃ᵐ ℝ × EuclideanSpace ℝ (Fin (k + 1)) :=
  (MeasurableEquiv.toLp 2 (Fin (k + 2) → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) => ℝ) 0).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.toLp 2 (Fin (k + 1) → ℝ))))

lemma measurePreserving_splitEquiv (k : ℕ) :
    MeasurePreserving (splitEquiv k) volume (volume.prod volume) :=
  (((MeasurePreserving.id (volume : Measure ℝ)).prod (PiLp.volume_preserving_toLp (Fin (k + 1)))).comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 2) => (volume : Measure ℝ)) 0)).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (k + 2)))

lemma splitEquiv_fst (k : ℕ) (z : EuclideanSpace ℝ (Fin (k + 2))) : (splitEquiv k z).1 = z 0 := rfl

lemma norm_sq_splitEquiv (k : ℕ) (z : EuclideanSpace ℝ (Fin (k + 2))) :
    ‖z‖ ^ 2 = (splitEquiv k z).1 ^ 2 + ‖(splitEquiv k z).2‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp [splitEquiv, MeasurableEquiv.piFinSuccAbove]
  rfl

/-- `J(R) = ∫_{ℝ^{k+2}} e^{-|z|²} cos(R z₀/|z|) dz`. -/
def stdJ (k : ℕ) (R : ℝ) : ℝ :=
  ∫ z : EuclideanSpace ℝ (Fin (k + 2)), exp (-‖z‖ ^ 2) * cos (R * (z 0 / ‖z‖))

lemma sphere_integrable_exp_neg_norm_sq (k : ℕ) :
    Integrable (fun w : EuclideanSpace ℝ (Fin (k + 1)) => exp (-‖w‖ ^ 2)) := by
  have := (integrable_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin (k + 1))))
    (f := fun s : ℝ => exp (-s ^ 2))).2
  refine this ?_
  simp only [finrank_euclideanSpace_fin, Nat.add_sub_cancel, smul_eq_mul]
  exact integrableOn_pow_mul_exp_neg_sq k

lemma stdJ_eq (k : ℕ) (R : ℝ) : stdJ k R =
    ((k + 1 : ℕ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)) *
      ((∫ r in Ioi (0 : ℝ), r ^ (k + 1) * exp (-r ^ 2)) * sphJ k R) := by
  have hpt : ∀ z : EuclideanSpace ℝ (Fin (k + 2)), exp (-‖z‖ ^ 2) * cos (R * (z 0 / ‖z‖)) =
      sphH R (splitEquiv k z).1 ‖(splitEquiv k z).2‖ := by
    intro z
    rw [sphH, ← norm_sq_splitEquiv, splitEquiv_fst, Real.sqrt_sq (norm_nonneg _)]
  have hint : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin (k + 1)) => sphH R p.1 ‖p.2‖)
      (volume.prod volume) := by
    refine ((integrable_exp_neg_mul_sq one_pos).mul_prod (sphere_integrable_exp_neg_norm_sq k)).mono'
      ((measurable_sphH R).comp (measurable_fst.prodMk measurable_snd.norm)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    rw [sphH, Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), ← exp_add]
    have := abs_cos_le_one (R * (p.1 / √(p.1 ^ 2 + ‖p.2‖ ^ 2)))
    have e : -1 * p.1 ^ 2 + -‖p.2‖ ^ 2 = -(p.1 ^ 2 + ‖p.2‖ ^ 2) := by ring
    rw [e]; nlinarith [exp_pos (-(p.1 ^ 2 + ‖p.2‖ ^ 2))]
  unfold stdJ
  simp_rw [hpt]
  rw [(measurePreserving_splitEquiv k).integral_comp' (g := fun p => sphH R p.1 ‖p.2‖),
    integral_prod _ hint]
  have hin : ∀ t : ℝ, (∫ w : EuclideanSpace ℝ (Fin (k + 1)), sphH R t ‖w‖) =
      ((k + 1 : ℕ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)) *
        ∫ s, sphF k R (t, s) := by
    intro t
    rw [integral_fun_norm_addHaar volume (fun s => sphH R t s)]
    simp only [finrank_euclideanSpace_fin, Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul, sphF_apply]
    rw [integral_indicator measurableSet_Ioi]; ring
  simp_rw [hin]
  rw [integral_const_mul, ← integral_prod _ (integrable_sphF k R)]
  change _ * ∫ p, sphF k R p = _
  rw [integral_sphF]

lemma stdJ_const_pos (k : ℕ) :
    0 < ((k + 1 : ℕ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)) *
      (∫ r in Ioi (0 : ℝ), r ^ (k + 1) * exp (-r ^ 2)) := by
  refine mul_pos (mul_pos (by positivity) ?_) (integral_pow_mul_exp_neg_sq_pos _)
  exact ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne

section V

set_option linter.unusedSectionVars false

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The center map `y ↦ ρ y/|y|` (onto the sphere of radius `ρ`). -/
def sphCtr (ρ : ℝ) (y : V) : V := (ρ * ‖y‖⁻¹) • y

/-- `J_ρ(ω) = ∫ e^{-|y|²} cos⟪ρ y/|y|, ω⟫ dy`. -/
def sphAvg (ρ : ℝ) (ω : V) : ℝ := ∫ y : V, exp (-‖y‖ ^ 2) * cos ⟪sphCtr ρ y, ω⟫

lemma exists_isometry_to_e0 {k : ℕ} (hk : Module.finrank ℝ V = k + 2) (ω : V) :
    ∃ g : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k + 2)), g ω = ‖ω‖ • EuclideanSpace.single 0 1 := by
  let L := ((stdOrthonormalBasis ℝ V).reindex (finCongr hk)).repr
  have hn : ‖L ω‖ = ‖‖ω‖ • EuclideanSpace.single (0 : Fin (k + 2)) (1 : ℝ)‖ := by
    rw [L.norm_map, norm_smul]; simp
  exact ⟨L.trans (Submodule.reflection (ℝ ∙ (L ω - ‖ω‖ • EuclideanSpace.single 0 1))ᗮ), by
    simp only [LinearIsometryEquiv.trans_apply]; exact Submodule.reflection_sub hn⟩

/-- **The spherical average is `C j_k(ρ|ω|)`** (`dim V = k + 2`). -/
theorem sphAvg_eq {k : ℕ} (hk : Module.finrank ℝ V = k + 2) :
    ∃ C > 0, ∀ ρ (ω : V), sphAvg ρ ω = C * sphJ k (ρ * ‖ω‖) := by
  refine ⟨_, stdJ_const_pos k, fun ρ ω => ?_⟩
  obtain ⟨g, hg⟩ := exists_isometry_to_e0 hk ω
  have hpt : ∀ y : V, exp (-‖y‖ ^ 2) * cos ⟪sphCtr ρ y, ω⟫ =
      (fun z : EuclideanSpace ℝ (Fin (k + 2)) => exp (-‖z‖ ^ 2) * cos (ρ * ‖ω‖ * (z 0 / ‖z‖))) (g y) := by
    intro y
    show exp (-‖y‖ ^ 2) * cos ⟪sphCtr ρ y, ω⟫ = exp (-‖g y‖ ^ 2) * cos (ρ * ‖ω‖ * ((g y) 0 / ‖g y‖))
    rw [g.norm_map]
    congr 2
    unfold sphCtr
    rw [real_inner_smul_left, ← g.inner_map_map, hg, real_inner_smul_right,
      EuclideanSpace.inner_single_right]
    simp only [conj_trivial, one_mul]
    ring
  have e := (g.measurePreserving).integral_comp g.toHomeomorph.measurableEmbedding
    (fun z : EuclideanSpace ℝ (Fin (k + 2)) => exp (-‖z‖ ^ 2) * cos (ρ * ‖ω‖ * (z 0 / ‖z‖)))
  have := stdJ_eq k (ρ * ‖ω‖)
  rw [stdJ] at this
  refine (integral_congr_ae (Filter.Eventually.of_forall hpt)).trans (e.trans ?_)
  rw [this]; ring

end V

end GaussianLean
