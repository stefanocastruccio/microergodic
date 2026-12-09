import Mathlib
import Microergodic.Grid.JetSmoothing
import Microergodic.Grid.WindowDecay

/-!
# The autocorrelation of the grid window over one period cell
(paper: Section `app:grid`, "Uniform versions", item 3: "In Lemma `lem:locstat`,
`∫_Q χ̂_h(η) conj χ̂_h(η-m) dη = ‖χ̂‖²ρ_χ(m) + O(h^M)`")

For the grid window `T_N(η) = ∑_i h^d χ(t_i) e^{iη·t_i}` (`t_i ∈ hℤ^d`) and the period cell
`Q_0 = [-π/h, π/h)^d`, orthogonality of the characters `η ↦ e^{iη·hn}` on `Q_0` gives the exact identity

  `∫_{Q_0} T_N(η) conj T_N(η-m) dη = (2π)^d h^d ∑_{n ∈ ℤ^d} χ(hn)² e^{im·hn} = (2π)^d T_h[χ²](m)`

(`GridDesign.cell_autocorr`), the lattice sum of `χ²`; its Riemann-sum limit is `(2π)^d ∫χ²e^{im·t}`.

Also: the periodization `∫ F = ∫_{Q_0} ∑_p F(ω + κp)` for vector-valued `F` (`integral_eq_cell_tsum'`).
-/

open MeasureTheory Filter GaussianLean Set Complex
open scoped Real Topology ComplexConjugate RealInnerProductSpace

namespace GaussianLean

variable {d : ℕ}

/-- **Periodization of an integral**, vector-valued: `∫ F = ∫_{Q_0} ∑_p F(ω + κp)`. -/
theorem integral_eq_cell_tsum' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : Freq d → E} (hF : Integrable F) {κ : ℝ} (hκ : 0 < κ) :
    ∫ ω, F ω = ∫ ω in latticeCell d κ 0, ∑' p, F (ω + latticePt d κ p) := by
  have hm : ∀ p : Fin d → ℤ, MeasurableSet (latticeCell d κ p) := latticeCell_measurableSet κ
  have hd := latticeCell_disjoint (d := d) hκ
  have h1 : ∫ ω, F ω = ∑' p, ∫ ω in latticeCell d κ p, F ω := by
    rw [← integral_iUnion hm hd (by rw [iUnion_latticeCell hκ]; exact hF.integrableOn),
      iUnion_latticeCell hκ, Measure.restrict_univ]
  rw [h1, integral_tsum]
  · exact tsum_congr fun p => (setIntegral_cell_shift F p).symm
  · intro p
    exact (hF.aestronglyMeasurable.comp_measurePreserving
      (measurePreserving_add_right volume (latticePt d κ p))).restrict
  · have e : ∀ p : Fin d → ℤ, ∫⁻ ω in latticeCell d κ 0, ‖F (ω + latticePt d κ p)‖ₑ =
        ∫⁻ ω in latticeCell d κ p, ‖F ω‖ₑ := fun p => setLIntegral_cell_shift (fun ω => ‖F ω‖ₑ) p
    simp_rw [e]
    rw [← lintegral_iUnion hm hd, iUnion_latticeCell hκ, Measure.restrict_univ]
    exact hF.hasFiniteIntegral.ne

/-- One-dimensional orthogonality: `∫_{[-π/h, π/h)} e^{ihnx} dx = 2π/h · [n = 0]`. -/
lemma integral_Ico_exp_int {h : ℝ} (hh : 0 < h) (n : ℤ) :
    ∫ x in Ico (-(π / h)) (π / h), Complex.exp (Complex.I * ((x * (h * n) : ℝ) : ℂ)) =
      if n = 0 then ((2 * π / h : ℝ) : ℂ) else 0 := by
  have hab : -(π / h) ≤ π / h := by have : 0 < π / h := by positivity
                                    linarith
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  split_ifs with hn
  · subst hn
    simp only [Int.cast_zero, mul_zero, Complex.ofReal_zero, Complex.exp_zero,
      intervalIntegral.integral_const, real_smul, mul_one]
    push_cast; ring
  · have hc : Complex.I * ((h * n : ℝ) : ℂ) ≠ 0 := by
      refine mul_ne_zero Complex.I_ne_zero ?_
      exact_mod_cast mul_ne_zero hh.ne' (by exact_mod_cast hn)
    have e : (fun x : ℝ => Complex.exp (Complex.I * ((x * (h * n) : ℝ) : ℂ))) =
        fun x : ℝ => Complex.exp (Complex.I * ((h * n : ℝ) : ℂ) * x) := by
      funext x; congr 1; push_cast; ring
    rw [e, integral_exp_mul_complex hc]
    have : Complex.exp (Complex.I * ((h * n : ℝ) : ℂ) * ((π / h : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((h * n : ℝ) : ℂ) * ((-(π / h) : ℝ) : ℂ)) := by
      have e2 : Complex.I * ((h * n : ℝ) : ℂ) * ((π / h : ℝ) : ℂ) =
          Complex.I * ((h * n : ℝ) : ℂ) * ((-(π / h) : ℝ) : ℂ) + (n : ℂ) * (2 * π * Complex.I) := by
        push_cast; field_simp; ring
      rw [e2, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [this, sub_self, zero_div]

/-- **Orthogonality of the characters on the period cell**:
`∫_{Q_0} e^{iη·hn} dη = (2π/h)^d [n = 0]`. -/
theorem integral_cell_exp {h : ℝ} (hh : 0 < h) (n : Fin d → ℤ) :
    ∫ η in latticeCell d (2 * π / h) 0, Complex.exp (Complex.I * (⟪η, latticePt d h n⟫ : ℂ)) =
      if n = 0 then (((2 * π / h) ^ d : ℝ) : ℂ) else 0 := by
  set s : Fin d → Set ℝ := fun _ => Ico (-(π / h)) (π / h)
  have hcell : latticeCell d (2 * π / h) 0 = (WithLp.ofLp : Freq d → (Fin d → ℝ)) ⁻¹' Set.pi univ s := by
    rw [latticeCell_eq_preimage]
    congr 1
    ext x
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ico, Pi.zero_apply, Int.cast_zero, s]
    refine forall_congr' fun i => ?_
    have e1 : 2 * π / h * ((0 : ℝ) - 1 / 2) = -(π / h) := by ring
    have e2 : 2 * π / h * ((0 : ℝ) + 1 / 2) = π / h := by ring
    rw [e1, e2]
  set g : (Fin d → ℝ) → ℂ := fun x => ∏ i, Complex.exp (Complex.I * ((x i * (h * n i) : ℝ) : ℂ))
  have hg : ∀ η : Freq d, Complex.exp (Complex.I * (⟪η, latticePt d h n⟫ : ℂ)) = g (WithLp.ofLp η) := by
    intro η
    simp only [g]
    rw [← Complex.exp_sum, ← Finset.mul_sum]
    congr 2
    simp only [PiLp.inner_apply, latticePt_apply, RCLike.inner_apply, conj_trivial]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  simp_rw [hg]
  rw [hcell]
  have hemb : MeasurableEmbedding (WithLp.ofLp : Freq d → (Fin d → ℝ)) :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding
  rw [(PiLp.volume_preserving_ofLp (Fin d)).setIntegral_preimage_emb hemb g, volume_pi,
    Measure.restrict_pi_pi]
  rw [integral_fintype_prod_eq_prod (𝕜 := ℂ) (fun i x => Complex.exp (Complex.I * ((x * (h * n i) : ℝ) : ℂ)))]
  simp only [integral_Ico_exp_int hh]
  split_ifs with hn
  · subst hn
    simp [div_pow]
  · obtain ⟨i, hi⟩ : ∃ i, n i ≠ 0 := by
      by_contra hc; push Not at hc; exact hn (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

end GaussianLean

namespace Microergodic

variable {d J : ℕ}

/-- **The autocorrelation of the grid window over one period cell**:
`∫_{Q_0} T_N(η) conj T_N(η - m) dη = (2π)^d T_h[χ²](m)`. -/
theorem GridDesign.cell_autocorr {D : GridDesign d J} (P : GridDesignPaper D) (N : ℕ) (m : Freq d) :
    ∫ η in latticeCell d (2 * π / D.h N) 0, D.T N η * conj (D.T N (η - m)) =
      ((2 * π) ^ d : ℝ) * latticeFT (fun t => D.χ t ^ 2) (D.h N) m := by
  classical
  have hh := P.h_pos N
  set c : Fin (D.n N) → ℝ := fun i => D.h N ^ d * D.χ (D.t N i)
  have hQ : volume (latticeCell d (2 * π / D.h N) 0) < ⊤ := by
    rw [latticeCell_volume (by positivity)]; exact ENNReal.ofReal_lt_top
  -- expand the product
  have hexp : ∀ η, D.T N η * conj (D.T N (η - m)) = ∑ i, ∑ j, ((c i * c j : ℝ) : ℂ) *
      Complex.exp (Complex.I * (⟪m, D.t N j⟫ : ℂ)) *
      Complex.exp (Complex.I * (⟪η, latticePt d (D.h N) (D.pts N i - D.pts N j)⟫ : ℂ)) := by
    intro η
    simp only [GridDesign.T, trigSum, map_sum, map_mul, Complex.conj_ofReal, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.exp_conj]
    have e1 : (starRingEnd ℂ) (Complex.I * (⟪η - m, D.t N j⟫ : ℂ)) = -(Complex.I * (⟪η - m, D.t N j⟫ : ℂ)) := by
      simp [Complex.conj_ofReal]
    rw [e1, ← latticePt_sub, inner_sub_right, inner_sub_left]
    have e2 : D.t N i = latticePt d (D.h N) (D.pts N i) := rfl
    have e3 : D.t N j = latticePt d (D.h N) (D.pts N j) := rfl
    rw [← e2, ← e3]
    rw [show ((c i * c j : ℝ) : ℂ) * Complex.exp (Complex.I * (⟪m, D.t N j⟫ : ℂ)) *
        Complex.exp (Complex.I * ((⟪η, D.t N i⟫ - ⟪η, D.t N j⟫ : ℝ) : ℂ)) =
        (c i : ℂ) * (c j : ℂ) * (Complex.exp (Complex.I * (⟪m, D.t N j⟫ : ℂ)) *
        Complex.exp (Complex.I * ((⟪η, D.t N i⟫ - ⟪η, D.t N j⟫ : ℝ) : ℂ))) by push_cast; ring]
    rw [← Complex.exp_add]
    rw [show (c i : ℂ) * Complex.exp (Complex.I * (⟪η, D.t N i⟫ : ℂ)) *
        ((c j : ℂ) * Complex.exp (-(Complex.I * ((⟪η, D.t N j⟫ - ⟪m, D.t N j⟫ : ℝ) : ℂ)))) =
        (c i : ℂ) * (c j : ℂ) * (Complex.exp (Complex.I * (⟪η, D.t N i⟫ : ℂ)) *
        Complex.exp (-(Complex.I * ((⟪η, D.t N j⟫ - ⟪m, D.t N j⟫ : ℝ) : ℂ)))) by ring]
    rw [← Complex.exp_add]
    congr 2
    push_cast; ring
  have hint : ∀ i j, IntegrableOn (fun η : Freq d => ((c i * c j : ℝ) : ℂ) *
      Complex.exp (Complex.I * (⟪m, D.t N j⟫ : ℂ)) *
      Complex.exp (Complex.I * (⟪η, latticePt d (D.h N) (D.pts N i - D.pts N j)⟫ : ℂ)))
      (latticeCell d (2 * π / D.h N) 0) := by
    intro i j
    refine Measure.integrableOn_of_bounded (M := ‖((c i * c j : ℝ) : ℂ) *
      Complex.exp (Complex.I * (⟪m, D.t N j⟫ : ℂ))‖) hQ.ne (by fun_prop) (Eventually.of_forall fun η => ?_)
    rw [norm_mul, norm_exp_I_ofReal, mul_one]
  simp_rw [hexp]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  simp_rw [integral_finsetSum _ fun j _ => hint _ j]
  simp_rw [integral_const_mul, integral_cell_exp hh]
  have hdiag : ∀ i j, (D.pts N i - D.pts N j = 0) ↔ i = j := fun i j => by
    rw [sub_eq_zero]; exact ⟨fun h => P.pts_inj N h, fun h => h ▸ rfl⟩
  simp_rw [hdiag, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  -- the lattice sum of `χ²`
  have hL : latticeFT (fun t => D.χ t ^ 2) (D.h N) m =
      ∑ i, ((D.h N ^ d * D.χ (D.t N i) ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (⟪m, D.t N i⟫ : ℂ)) := by
    set F : (Fin d → ℤ) → ℂ := fun n => ((D.h N ^ d * D.χ (latticePt d (D.h N) n) ^ 2 : ℝ) : ℂ) *
      Complex.exp (Complex.I * (⟪m, latticePt d (D.h N) n⟫ : ℂ))
    have hz : ∀ n ∉ Finset.image (D.pts N) Finset.univ, F n = 0 := by
      intro n hn
      by_contra hne
      have hχ : D.χ (gridPt (D.h N) n) ≠ 0 := by
        intro h0; apply hne; simp only [F]; rw [show latticePt d (D.h N) n = gridPt (D.h N) n from rfl, h0]
        simp
      obtain ⟨i, hi⟩ := P.pts_cover N n hχ
      exact hn (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩)
    rw [latticeFT, show (∑' n, ((D.h N ^ d * (fun t => D.χ t ^ 2) (latticePt d (D.h N) n) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (⟪m, latticePt d (D.h N) n⟫ : ℂ))) = ∑' n, F n from rfl,
      tsum_eq_sum hz, Finset.sum_image (fun i _ j _ hij => P.pts_inj N hij)]
    rfl
  rw [hL, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [c]
  have e : ((2 * π) ^ d : ℝ) = (2 * π / D.h N) ^ d * D.h N ^ d := by
    rw [← mul_pow]; congr 1; field_simp
  rw [e]
  push_cast
  ring

end Microergodic
