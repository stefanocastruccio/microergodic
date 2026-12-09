import Mathlib
import Microergodic.Grid.RegressorExpansion
import Microergodic.Grid.UniformLocalization
import GaussianLean.Lattice.RiemannCells

/-!
# Smoothing of the cut-off jet terms on the grid: `GridJetSmoothing` is proved
(paper: Section `app:grid`, "Representation", Lemma `lem:alias` ("for the cut-off homogeneous
terms `p_i` the aliased part on `U_h` is exactly `h^{2β+γ_i}Ψ_i(hω)`, by homogeneity"), items 1–3 of "Uniform
versions", "Regressors and remainder")

* `integral_eq_cell_tsum`: `∫ F = ∫_{Q_0} ∑_p F(ω + κp)` (tiling by the cells of `κℤ^d`).
* `GridDesign.T_periodic`: the grid window is `2π/h`-periodic.
* `gridB_jetCut_eq`: `B^h_{p}(k) = ∫_{Q_0} G_h(k+η) |T(η)|² dη` with `G_h = ∑_p p(·+2πp/h)` the periodization.
* `periodized_jetCut_eq`: `G_h(ω) = |ω|^{-s} gNum(hω)` for `1 ≤ |ω| ≤ c'π/h` (homogeneity).
* `GridModelPaper.gridJetSmoothing`: the hypothesis `GridJetSmoothing`, with the mass `m_N = ∫_{Q_0}|T_N|²`.
  Near the peak (`|η| ≤ δ|k|`) `G_h(k+η) = G_h(k) + o(|k|^{-s})` by uniform continuity of `e_i` on the sphere and
  of `|u|^s Ψ_i(u)` on `|u| ≤ c'π`; the rest of the cell is `O(|k|^{-s-1})` by the decay of `T` in the cell.
-/

open MeasureTheory Filter GaussianLean Metric Set
open scoped Real Topology RealInnerProductSpace ENNReal

namespace GaussianLean

variable {d : ℕ}

/-! ### Tiling by the cells of `κℤ^d` -/

lemma preimage_add_latticeCell {κ : ℝ} (p : Fin d → ℤ) :
    (fun ω => ω + latticePt d κ p) ⁻¹' latticeCell d κ p = latticeCell d κ 0 := by
  ext ω
  simp only [mem_preimage, latticeCell, Set.mem_ofPred_eq, PiLp.add_apply, latticePt_apply, Pi.zero_apply,
    Int.cast_zero, zero_sub, zero_add]
  refine forall_congr' fun i => ?_
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> nlinarith
  · rintro ⟨h1, h2⟩; constructor <;> nlinarith

lemma iUnion_latticeCell {κ : ℝ} (hκ : 0 < κ) : (⋃ p, latticeCell d κ p) = univ :=
  eq_univ_of_forall fun ω => mem_iUnion.2 (latticeCell_cover hκ ω)

lemma setIntegral_cell_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {κ : ℝ}
    (F : Freq d → E) (p : Fin d → ℤ) :
    ∫ ω in latticeCell d κ 0, F (ω + latticePt d κ p) = ∫ ω in latticeCell d κ p, F ω := by
  have hmp := measurePreserving_add_right (volume : Measure (Freq d)) (latticePt d κ p)
  have he : MeasurableEmbedding fun ω : Freq d => ω + latticePt d κ p :=
    (Homeomorph.addRight (latticePt d κ p)).measurableEmbedding
  rw [← preimage_add_latticeCell (κ := κ) p]
  exact hmp.setIntegral_preimage_emb he F _

lemma setLIntegral_cell_shift {κ : ℝ} (F : Freq d → ℝ≥0∞) (p : Fin d → ℤ) :
    ∫⁻ ω in latticeCell d κ 0, F (ω + latticePt d κ p) = ∫⁻ ω in latticeCell d κ p, F ω := by
  have hmp := measurePreserving_add_right (volume : Measure (Freq d)) (latticePt d κ p)
  have he : MeasurableEmbedding fun ω : Freq d => ω + latticePt d κ p :=
    (Homeomorph.addRight (latticePt d κ p)).measurableEmbedding
  rw [← preimage_add_latticeCell (κ := κ) p]
  exact hmp.setLIntegral_comp_preimage_emb he F _

/-- **Periodization of an integral**: `∫ F = ∫_{Q_0} ∑_p F(ω + κp)`. -/
theorem integral_eq_cell_tsum {F : Freq d → ℝ} (hF : Integrable F) {κ : ℝ} (hκ : 0 < κ) :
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

lemma tendsto_box : Tendsto (fun n => box d n) atTop atTop := by
  refine Filter.tendsto_atTop_finset_of_monotone (fun m _ hmn => ?_) (fun p => ?_)
  · intro j hj
    simp only [box, Fintype.mem_piFinset, Finset.mem_Icc] at hj ⊢
    intro i; have := hj i; constructor <;> omega
  · obtain ⟨S, hS⟩ : ∃ S : ℕ, S = ∑ i, (p i).natAbs := ⟨_, rfl⟩
    refine ⟨S, ?_⟩
    simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    have h := Finset.single_le_sum (f := fun i => (p i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [← hS] at h
    constructor <;> omega

/-- A pointwise summable sum of shifts of a measurable function is measurable. -/
theorem aestronglyMeasurable_tsum_shift {F : Freq d → ℝ} {μ : Measure (Freq d)} {κ : ℝ}
    (hF : ∀ p, AEStronglyMeasurable (fun ω => F (ω + latticePt d κ p)) μ)
    (hs : ∀ ω, Summable fun p => F (ω + latticePt d κ p)) :
    AEStronglyMeasurable (fun ω => ∑' p, F (ω + latticePt d κ p)) μ :=
  aestronglyMeasurable_of_tendsto_ae atTop (f := fun n ω => ∑ p ∈ box d n, F (ω + latticePt d κ p))
    (fun _ => Finset.aestronglyMeasurable_fun_sum _ fun p _ => hF p)
    (Eventually.of_forall fun ω => ((hs ω).hasSum).comp tendsto_box)

/-! ### Bounds in the fundamental cell -/

lemma abs_le_of_mem_cell0 {κ : ℝ} {η : Freq d} (hη : η ∈ latticeCell d κ 0) (i : Fin d) : |η i| ≤ κ / 2 := by
  obtain ⟨h1, h2⟩ := hη i
  simp only [Pi.zero_apply, Int.cast_zero, zero_sub, zero_add] at h1 h2
  rw [abs_le]; constructor <;> linarith

/-- In the cube `|ξ_i| ≤ π/h`: `∑_p (1+|ξ+κp|)^{-t} ≤ (1+|ξ|)^{-t} + (π/√d)^{-t} S_t h^t`. -/
lemma tsum_bracket_cube_le (hd : 0 < d) {t h : ℝ} (ht : (d : ℝ) < t) (hh : 0 < h) (hhd : h ≤ π / √d)
    {ξ : Freq d} (hξ : ∀ i, |ξ i| ≤ π / h) :
    ∑' p : Fin d → ℤ, (1 + ‖ξ + latticePt d (2 * π / h) p‖) ^ (-t) ≤
      (1 + ‖ξ‖) ^ (-t) + (π / √d) ^ (-t) * latticeZeta d t * h ^ t := by
  have ht0 : 0 < t := lt_of_le_of_lt (Nat.cast_nonneg d) ht
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
  have hκ : 0 < π / √d := div_pos Real.pi_pos hsd
  have hφ : ∀ ξ : Freq d, 1 ≤ ‖ξ‖ → ‖(1 + ‖ξ‖) ^ (-t)‖ ≤ 1 * ‖ξ‖ ^ (-t) := by
    intro ξ hξ
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), one_mul]
    exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
  obtain ⟨hsum, hbound⟩ := alias_tail_le (E := ℝ) ht zero_le_one hφ hκ hh hhd ξ
    (fun p hp => sep_cube hh hξ hp)
  rw [periodization_split (fun ξ : Freq d => (1 + ‖ξ‖) ^ (-t)) h ξ hsum]
  refine add_le_add le_rfl ((le_abs_self _).trans ?_)
  rw [← Real.norm_eq_abs]
  simpa using hbound

/-- **A uniform bound for the periodization**: `|∑_p g(ω+κp)| ≤ A(1 + (π/√d)^{-s} S_s h^s)` for every `ω`. -/
theorem perSum_bound (hd : 0 < d) {g : Freq d → ℝ} {A s h : ℝ} (hs : (d : ℝ) < s)
    (hgA : ∀ ω, |g ω| ≤ A * (1 + ‖ω‖) ^ (-s)) (hh : 0 < h) (hhd : h ≤ π / √d) (ω : Freq d) :
    Summable (fun p => g (ω + latticePt d (2 * π / h) p)) ∧
    |∑' p, g (ω + latticePt d (2 * π / h) p)| ≤ A * (1 + (π / √d) ^ (-s) * latticeZeta d s * h ^ s) := by
  set κ := 2 * π / h
  have hκ : 0 < κ := by positivity
  have hA : 0 ≤ A := by
    have := (abs_nonneg _).trans (hgA 0)
    exact nonneg_of_mul_nonneg_left this (Real.rpow_pos_of_pos (by positivity) _)
  have hsb := summable_shift_bracket (d := d) hκ hs ω
  have hsg : Summable (fun p => g (ω + latticePt d κ p)) :=
    Summable.of_norm_bounded (hsb.mul_left A) fun p => by rw [Real.norm_eq_abs]; exact hgA _
  refine ⟨hsg, ?_⟩
  obtain ⟨q, hq⟩ := latticeCell_cover hκ ω
  set ξ := ω - latticePt d κ q
  have hξ0 : ξ ∈ latticeCell d κ 0 := by
    rw [← preimage_add_latticeCell (κ := κ) q]
    simp only [mem_preimage, ξ, sub_add_cancel]; exact hq
  have hξ : ∀ i, |ξ i| ≤ π / h := fun i => by
    have := abs_le_of_mem_cell0 hξ0 i; simp only [κ] at this; linarith [show 2 * π / h / 2 = π / h by ring]
  have hre : ∑' p : Fin d → ℤ, (1 + ‖ω + latticePt d κ p‖) ^ (-s) =
      ∑' p : Fin d → ℤ, (1 + ‖ξ + latticePt d κ p‖) ^ (-s) := by
    rw [← (Equiv.addRight q).tsum_eq (fun p => (1 + ‖ξ + latticePt d κ p‖) ^ (-s))]
    refine tsum_congr fun p => ?_
    simp only [Equiv.coe_addRight, ξ]
    rw [← latticePt_add]; congr 3; abel
  calc |∑' p, g (ω + latticePt d κ p)| ≤ ∑' p, |g (ω + latticePt d κ p)| := by
        rw [← Real.norm_eq_abs]
        exact (norm_tsum_le_tsum_norm hsg.norm).trans (le_of_eq (by simp [Real.norm_eq_abs]))
    _ ≤ ∑' p : Fin d → ℤ, A * (1 + ‖ω + latticePt d κ p‖) ^ (-s) :=
        hsg.abs.tsum_le_tsum (fun p => hgA _) (hsb.mul_left A)
    _ = A * ∑' p : Fin d → ℤ, (1 + ‖ξ + latticePt d κ p‖) ^ (-s) := by rw [tsum_mul_left, hre]
    _ ≤ A * ((1 + ‖ξ‖) ^ (-s) + (π / √d) ^ (-s) * latticeZeta d s * h ^ s) :=
        mul_le_mul_of_nonneg_left (tsum_bracket_cube_le hd hs hh hhd hξ) hA
    _ ≤ _ := by
        gcongr
        exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ξ])
          (by linarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)])

/-- **The window in the fundamental cell**: `|T(η)|² ≤ C P_M(η) ≤ C'(1+|η|)^{-M}` for `η ∈ Q_0`, `h ≤ 1`. -/
theorem window_cell_le (hd : 0 < d) {T : Freq d → ℂ} {C M h : ℝ} (hM : (d : ℝ) < M) (hC : 0 ≤ C)
    (hT : ∀ ξ, ‖T ξ‖ ^ 2 ≤ C * perWeight d (2 * π / h) M ξ) (hh : 0 < h) (hhd : h ≤ π / √d) (hh1 : h ≤ 1)
    {η : Freq d} (hη : η ∈ latticeCell d (2 * π / h) 0) :
    ‖T η‖ ^ 2 ≤ C * (1 + (π / √d) ^ (-M) * latticeZeta d M * (1 + √d * π) ^ M) * (1 + ‖η‖) ^ (-M) := by
  have hM0 : 0 < M := lt_of_le_of_lt (Nat.cast_nonneg d) hM
  have hξ : ∀ i, |η i| ≤ π / h := fun i => by
    have := abs_le_of_mem_cell0 hη i; linarith [show 2 * π / h / 2 = π / h by ring]
  have h1 := tsum_bracket_cube_le hd hM hh hhd hξ
  have hnorm : ‖η‖ ≤ √d * (π / h) := norm_le_of_abs_le η (by positivity) hξ
  have hr : 1 + ‖η‖ ≤ (1 + √d * π) / h := by
    rw [le_div_iff₀ hh]
    have : ‖η‖ * h ≤ √d * π := by
      rw [mul_div_assoc', le_div_iff₀ hh] at hnorm; exact hnorm
    nlinarith
  have h2 := Microergodic.rpow_le_of_le_div hh (by positivity) (by positivity) hr hM0.le
  have hZ : 0 ≤ (π / √d) ^ (-M) * latticeZeta d M :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (tsum_nonneg fun p => Real.rpow_nonneg (norm_nonneg _) _)
  refine (hT η).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (h1.trans ?_) hC
  nlinarith [mul_le_mul_of_nonneg_left h2 hZ]

/-- **The cell approximation**: `|∫_{Q_0} G(x+η)P(η) - G(x)∫_{Q_0}P| ≤ ε₁∫_{Q_0}P + 2B C₁ (1+r)^{-(M-d-1)} I_{d+1}`
if `|G(x+η) - G(x)| ≤ ε₁` for `|η| ≤ r`, `|G| ≤ B` and `0 ≤ P ≤ C₁(1+|η|)^{-M}` on `Q_0`. -/
theorem cell_approx {κ : ℝ} {G P : Freq d → ℝ} {x : Freq d} {B C₁ M ε₁ r : ℝ}
    (hP0 : ∀ η, 0 ≤ P η) (hPi : IntegrableOn P (latticeCell d κ 0))
    (hGPi : IntegrableOn (fun η => G (x + η) * P η) (latticeCell d κ 0))
    (hB : ∀ η ∈ latticeCell d κ 0, |G (x + η)| ≤ B) (hBx : |G x| ≤ B)
    (hP : ∀ η ∈ latticeCell d κ 0, P η ≤ C₁ * (1 + ‖η‖) ^ (-M))
    (hnear : ∀ η ∈ latticeCell d κ 0, ‖η‖ ≤ r → |G (x + η) - G x| ≤ ε₁) (hr : 0 ≤ r) (hε₁ : 0 ≤ ε₁)
    (hMd : (d : ℝ) + 1 ≤ M) (hC₁ : 0 ≤ C₁) :
    |(∫ η in latticeCell d κ 0, G (x + η) * P η) - G x * ∫ η in latticeCell d κ 0, P η| ≤
      ε₁ * (∫ η in latticeCell d κ 0, P η) + 2 * B * C₁ * (1 + r) ^ (-(M - d - 1)) * bracketInt d (d + 1) := by
  set Q := latticeCell d κ 0
  have hQ : MeasurableSet Q := latticeCell_measurableSet κ 0
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hBx
  have hbr : Integrable fun η : Freq d => (1 + ‖η‖) ^ (-((d : ℝ) + 1)) := integrable_bracket (by linarith)
  set K := 2 * B * C₁ * (1 + r) ^ (-(M - d - 1))
  have hK : 0 ≤ K := by positivity
  have hpt : ∀ η ∈ Q, |G (x + η) * P η - G x * P η| ≤ ε₁ * P η + K * (1 + ‖η‖) ^ (-((d : ℝ) + 1)) := by
    intro η hη
    rw [← sub_mul, abs_mul, abs_of_nonneg (hP0 η)]
    have hbrn : 0 ≤ K * (1 + ‖η‖) ^ (-((d : ℝ) + 1)) := by positivity
    by_cases hηr : ‖η‖ ≤ r
    · have := mul_le_mul_of_nonneg_right (hnear η hη hηr) (hP0 η)
      linarith
    · push Not at hηr
      have h1 : |G (x + η) - G x| ≤ 2 * B := by
        have := abs_sub (G (x + η)) (G x); linarith [hB η hη]
      have h2 : (1 + ‖η‖) ^ (-M) ≤ (1 + r) ^ (-(M - d - 1)) * (1 + ‖η‖) ^ (-((d : ℝ) + 1)) := by
        have e : (1 + ‖η‖) ^ (-M) = (1 + ‖η‖) ^ (-(M - d - 1)) * (1 + ‖η‖) ^ (-((d : ℝ) + 1)) := by
          rw [← Real.rpow_add (by positivity)]; ring_nf
        rw [e]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith)
          (by linarith)) (by positivity)
      calc |G (x + η) - G x| * P η ≤ 2 * B * (C₁ * (1 + ‖η‖) ^ (-M)) :=
            mul_le_mul h1 (hP η hη) (hP0 η) (by positivity)
        _ ≤ 2 * B * (C₁ * ((1 + r) ^ (-(M - d - 1)) * (1 + ‖η‖) ^ (-((d : ℝ) + 1)))) := by gcongr
        _ = K * (1 + ‖η‖) ^ (-((d : ℝ) + 1)) := by simp only [K]; ring
        _ ≤ _ := le_add_of_nonneg_left (mul_nonneg hε₁ (hP0 η))
  have hi1 : IntegrableOn (fun η => G (x + η) * P η - G x * P η) Q := hGPi.sub (hPi.const_mul _)
  have hi2 : IntegrableOn (fun η => ε₁ * P η + K * (1 + ‖η‖) ^ (-((d : ℝ) + 1))) Q :=
    (hPi.const_mul _).add (hbr.integrableOn.const_mul _)
  rw [← integral_const_mul, ← integral_sub hGPi (hPi.const_mul _)]
  calc |∫ η in Q, (G (x + η) * P η - G x * P η)| ≤ ∫ η in Q, |G (x + η) * P η - G x * P η| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ η in Q, (ε₁ * P η + K * (1 + ‖η‖) ^ (-((d : ℝ) + 1))) :=
        setIntegral_mono_on hi1.abs hi2 hQ hpt
    _ = ε₁ * (∫ η in Q, P η) + K * ∫ η in Q, (1 + ‖η‖) ^ (-((d : ℝ) + 1)) := by
        rw [integral_add (hPi.const_mul _) (hbr.integrableOn.const_mul _), integral_const_mul,
          integral_const_mul]
    _ ≤ ε₁ * (∫ η in Q, P η) + K * bracketInt d (d + 1) := by
        gcongr
        exact setIntegral_le_integral hbr (Eventually.of_forall fun η => by positivity)

end GaussianLean

namespace Microergodic

variable {d J : ℕ}

/-! ### The grid window is periodic -/

lemma inner_latticePt_two_pi {h : ℝ} (hh : h ≠ 0) (p m : Fin d → ℤ) :
    ⟪latticePt d (2 * π / h) p, latticePt d h m⟫ = (((∑ j, p j * m j : ℤ) : ℝ) : ℝ) * (2 * π) := by
  simp only [PiLp.inner_apply, latticePt_apply, RCLike.inner_apply, conj_trivial]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp

theorem GridDesign.T_add_lattice (D : GridDesign d J) {N : ℕ} (hh : D.h N ≠ 0) (ξ : Freq d)
    (p : Fin d → ℤ) : D.T N (ξ + latticePt d (2 * π / D.h N) p) = D.T N ξ := by
  unfold GridDesign.T trigSum
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have e : ⟪ξ + latticePt d (2 * π / D.h N) p, D.t N i⟫ = ⟪ξ, D.t N i⟫ +
      (((∑ j, p j * D.pts N i j : ℤ) : ℝ) : ℝ) * (2 * π) := by
    rw [inner_add_left, show D.t N i = latticePt d (D.h N) (D.pts N i) from rfl, inner_latticePt_two_pi hh]
  rw [e]
  have : Complex.I * ((⟪ξ, D.t N i⟫ + ((∑ j, p j * D.pts N i j : ℤ) : ℝ) * (2 * π) : ℝ) : ℂ) =
      Complex.I * (⟪ξ, D.t N i⟫ : ℂ) + ((∑ j, p j * D.pts N i j : ℤ) : ℂ) * (2 * π * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-! ### `B^h_g(k)` as an integral over one cell -/

theorem gridB_eq_one_window (D : GridDesign d J) {g : Freq d → ℝ} (hg : Integrable g)
    (hge : ∀ ω, g (-ω) = g ω) (N : ℕ) (x : Freq d) :
    gridB g D.χ (D.h N) (D.t N) x = ∫ ω, g ω * ‖D.T N (ω - x)‖ ^ 2 := by
  rw [gridB_eq_window D hg]
  have i1 := integrable_bdd_cont D hg N x
  have i2 := integrable_bdd_cont D hg N (-x)
  have e2 : ∫ ω, g ω * ‖D.T N (ω - -x)‖ ^ 2 = ∫ ω, g ω * ‖D.T N (ω - x)‖ ^ 2 := by
    rw [← integral_neg_eq_self]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only
    rw [hge, show -ω - -x = -(ω - x) by abel, GridDesign.T, norm_trigSum_neg]
  have e : (fun ω => g ω * ((‖D.T N (ω - x)‖ ^ 2 + ‖D.T N (ω + x)‖ ^ 2) / 2)) =
      fun ω => (g ω * ‖D.T N (ω - x)‖ ^ 2 + g ω * ‖D.T N (ω - -x)‖ ^ 2) / 2 := by
    funext ω; rw [sub_neg_eq_add]; ring
  rw [e, integral_div, integral_add i1 i2, e2]; ring

/-- The periodization `G_h(ω) = ∑_p g(ω + κp)`. -/
noncomputable def perSum (g : Freq d → ℝ) (κ : ℝ) (ω : Freq d) : ℝ := ∑' p, g (ω + latticePt d κ p)

theorem gridB_eq_cell (D : GridDesign d J) {g : Freq d → ℝ} (hg : Integrable g)
    (hge : ∀ ω, g (-ω) = g ω) {N : ℕ} (hh : 0 < D.h N) (x : Freq d) :
    gridB g D.χ (D.h N) (D.t N) x =
      ∫ η in latticeCell d (2 * π / D.h N) 0, perSum g (2 * π / D.h N) (x + η) * ‖D.T N η‖ ^ 2 := by
  rw [gridB_eq_one_window D hg hge N x]
  have e1 : ∫ ω, g ω * ‖D.T N (ω - x)‖ ^ 2 = ∫ η, g (η + x) * ‖D.T N η‖ ^ 2 := by
    rw [← integral_add_right_eq_self (fun ω => g ω * ‖D.T N (ω - x)‖ ^ 2) x]
    simp only [add_sub_cancel_right]
  have hi : Integrable fun η => g (η + x) * ‖D.T N η‖ ^ 2 := by
    have := (integrable_bdd_cont D hg N x).comp_add_right x
    refine this.congr (Eventually.of_forall fun η => ?_)
    simp only [add_sub_cancel_right]
  rw [e1, integral_eq_cell_tsum hi (by positivity : (0 : ℝ) < 2 * π / D.h N)]
  refine setIntegral_congr_fun (latticeCell_measurableSet _ _) fun η _ => ?_
  simp only [perSum]
  rw [← tsum_mul_right]
  refine tsum_congr fun p => ?_
  rw [GridDesign.T_add_lattice D hh.ne', show η + latticePt d (2 * π / D.h N) p + x =
    x + η + latticePt d (2 * π / D.h N) p by abel]

/-! ### The periodized cut-off jet term (homogeneity) -/

lemma one_le_norm_add_lattice {c' h : ℝ} (hc' : c' < 2) (hh : 0 < h) (hh2 : h ≤ (2 - c') * π) {ω : Freq d}
    (hω : ‖ω‖ ≤ c' * π / h) {p : Fin d → ℤ} (hp : p ≠ 0) : 1 ≤ ‖ω + latticePt d (2 * π / h) p‖ := by
  have h1 := sep_ball hh hω hp
  have h2 := one_le_norm_latticePt hp
  have h3 : 1 ≤ (2 - c') * π / h := by rw [le_div_iff₀ hh]; linarith
  have hκ : 0 < (2 - c') * π := mul_pos (by linarith) Real.pi_pos
  have h4 : (2 - c') * π / h ≤ (2 - c') * π * ‖latticePt d 1 p‖ / h :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_right hκ.le h2) hh.le
  linarith

/-- **`G_h = |ω|^{-s} gNum(hω)`** on `{1 ≤ |ω| ≤ c'π/h}` (the aliased part of the cut-off homogeneous term is
`h^s Ψ(hω)`). -/
theorem perSum_jetCut_eq {e : Freq d → ℝ} (he : ContinuousOn e (sphere 0 1)) {s c' h : ℝ} (hs : (d : ℝ) < s)
    (hc' : c' < 2) (hh : 0 < h) (hh2 : h ≤ (2 - c') * π) {ω : Freq d} (hω1 : 1 ≤ ‖ω‖)
    (hω : ‖ω‖ ≤ c' * π / h) :
    perSum (jetCut e s) (2 * π / h) ω = ‖ω‖ ^ (-s) * gNum e s (h • ω) := by
  classical
  obtain ⟨Me, hMe⟩ := (isCompact_sphere (0 : Freq d) 1).exists_bound_of_continuousOn he
  have hMe0 : 0 ≤ Me := (norm_nonneg _).trans (hMe _ (normalize_mem_sphere (x := ω) (by
    intro h0; rw [h0, norm_zero] at hω1; linarith)))
  have hs0 : 0 < s := lt_of_le_of_lt (Nat.cast_nonneg d) hs
  have hκ : 0 < (2 - c') * π := mul_pos (by linarith) Real.pi_pos
  have hjet : ∀ ξ : Freq d, 1 ≤ ‖ξ‖ → jetCut e s ξ = jetTerm e s ξ := fun ξ hξ =>
    Set.indicator_of_mem (show ξ ∈ {ω : Freq d | 1 ≤ ‖ω‖} from hξ) _
  have hφ : ∀ ξ : Freq d, 1 ≤ ‖ξ‖ → ‖jetCut e s ξ‖ ≤ Me * ‖ξ‖ ^ (-s) := by
    intro ξ hξ
    have hξ0 : ξ ≠ 0 := by intro h0; rw [h0, norm_zero] at hξ; linarith
    rw [hjet ξ hξ, jetTerm, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact mul_le_mul_of_nonneg_right (hMe _ (normalize_mem_sphere hξ0)) (Real.rpow_nonneg (norm_nonneg _) _)
  obtain ⟨hsum, -⟩ := alias_tail_le hs hMe0 hφ hκ hh hh2 ω (fun p hp => sep_ball hh hω hp)
  have hsplit := periodization_split (jetCut e s) h ω hsum
  -- the alias tail
  set u := h • ω
  set F : (Fin d → ℤ) → ℝ := fun p =>
    e (‖u + latticePt d (2 * π) p‖⁻¹ • (u + latticePt d (2 * π) p)) * ‖u + latticePt d (2 * π) p‖ ^ (-s)
  have hA : aliasSum e s u = ∑' p, ({p : Fin d → ℤ | p ≠ 0} : Set (Fin d → ℤ)).indicator F p := by
    rw [← tsum_subtype]; rfl
  have hterm : ∀ p : Fin d → ℤ, (if p = 0 then (0 : ℝ) else jetCut e s (ω + latticePt d (2 * π / h) p)) =
      h ^ s * ({p : Fin d → ℤ | p ≠ 0} : Set (Fin d → ℤ)).indicator F p := by
    intro p
    by_cases hp : p = 0
    · simp [hp]
    · rw [ite_cond_eq_false _ _ (eq_false hp), Set.indicator_of_mem (show p ∈ {p : Fin d → ℤ | p ≠ 0} from hp),
        hjet _ (one_le_norm_add_lattice hc' hh hh2 hω hp)]
      have e1 : u + latticePt d (2 * π) p = h • (ω + latticePt d (2 * π / h) p) := by
        rw [smul_add, ← latticePt_mul_smul, mul_div_cancel₀ _ hh.ne']
      simp only [F, jetTerm]
      rw [e1, normalize_smul_pos hh, norm_smul, Real.norm_of_nonneg hh.le,
        Real.mul_rpow hh.le (norm_nonneg _)]
      have : h ^ s * h ^ (-s) = 1 := by rw [← Real.rpow_add hh]; simp
      calc e (‖ω + latticePt d (2 * π / h) p‖⁻¹ • (ω + latticePt d (2 * π / h) p)) *
            ‖ω + latticePt d (2 * π / h) p‖ ^ (-s)
          = (h ^ s * h ^ (-s)) * (e (‖ω + latticePt d (2 * π / h) p‖⁻¹ • (ω + latticePt d (2 * π / h) p)) *
            ‖ω + latticePt d (2 * π / h) p‖ ^ (-s)) := by rw [this, one_mul]
        _ = _ := by ring
  have htail : ∑' p, (if p = 0 then (0 : ℝ) else jetCut e s (ω + latticePt d (2 * π / h) p)) =
      h ^ s * aliasSum e s u := by
    rw [tsum_congr hterm, tsum_mul_left, hA]
  have hω0 : 0 < ‖ω‖ := by linarith
  rw [perSum, hsplit, htail, hjet ω hω1, jetTerm, gNum, normalize_smul_pos hh, norm_smul,
    Real.norm_of_nonneg hh.le, Real.mul_rpow hh.le hω0.le]
  have : ‖ω‖ ^ (-s) * ‖ω‖ ^ s = 1 := by rw [← Real.rpow_add hω0]; simp
  calc e (‖ω‖⁻¹ • ω) * ‖ω‖ ^ (-s) + h ^ s * aliasSum e s u
      = e (‖ω‖⁻¹ • ω) * ‖ω‖ ^ (-s) + (‖ω‖ ^ (-s) * ‖ω‖ ^ s) * (h ^ s * aliasSum e s u) := by
        rw [this, one_mul]
    _ = _ := by ring

/-! ### Uniform continuity near the peak -/

/-- **Near the peak**: `|x+η|^{-s} gNum(h(x+η)) = |x|^{-s} gNum(hx) + O(ε|x|^{-s})` for `|η| ≤ δ|x|`, uniformly in `h`
(uniform continuity of `e` on the sphere and of `|u|^s Ψ(u)` on `|u| ≤ c''π`). -/
theorem near_uniform {e : Freq d → ℝ} (he : ContinuousOn e (sphere 0 1)) {s c'' : ℝ} (hs : (d : ℝ) < s)
    (hc'' : c'' ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, δ ≤ 1 / 2 ∧ ∀ h : ℝ, 0 < h → ∀ x η : Freq d, 0 < ‖x‖ → ‖η‖ ≤ δ * ‖x‖ → ‖h • x‖ ≤ c'' * π →
      ‖h • (x + η)‖ ≤ c'' * π →
      |‖x + η‖ ^ (-s) * gNum e s (h • (x + η)) - ‖x‖ ^ (-s) * gNum e s (h • x)| ≤ ε * ‖x‖ ^ (-s) := by
  have hs0 : 0 < s := lt_of_le_of_lt (Nat.cast_nonneg d) hs
  have hr : c'' * π ≤ π := by nlinarith [Real.pi_pos]
  -- bounds
  obtain ⟨Me, hMe⟩ := (isCompact_sphere (0 : Freq d) 1).exists_bound_of_continuousOn he
  set Φ : Freq d → ℝ := fun u => ‖u‖ ^ s * aliasSum e s u
  have hΦc : ContinuousOn Φ (closedBall 0 (c'' * π)) :=
    (continuous_norm.rpow_const fun _ => Or.inr hs0.le).continuousOn.mul (continuousOn_aliasSum he hs hr)
  obtain ⟨MΦ, hMΦ⟩ := (isCompact_closedBall (0 : Freq d) (c'' * π)).exists_bound_of_continuousOn hΦc
  set CG := |Me| + |MΦ|
  have hCG : ∀ u : Freq d, u ≠ 0 → ‖u‖ ≤ c'' * π → |gNum e s u| ≤ CG := by
    intro u hu hur
    unfold gNum
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · have := hMe _ (normalize_mem_sphere hu); rw [Real.norm_eq_abs] at this
      exact this.trans (le_abs_self _)
    · have := hMΦ u (mem_closedBall_zero_iff.2 hur); rw [Real.norm_eq_abs] at this
      exact this.trans (le_abs_self _)
  set ε₂ := ε / (2 * (2 ^ s * 2 + CG + 1))
  have hden : 0 < 2 * (2 ^ s * 2 + CG + 1) := by positivity
  have hε₂ : 0 < ε₂ := div_pos hε hden
  -- uniform continuity
  obtain ⟨δe, hδe, hUe⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_sphere (0 : Freq d) 1).uniformContinuousOn_of_continuous he) ε₂ hε₂
  obtain ⟨δΦ, hδΦ, hUΦ⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall (0 : Freq d) (c'' * π)).uniformContinuousOn_of_continuous hΦc) ε₂ hε₂
  have hrp : ContinuousAt (fun t : ℝ => t ^ (-s)) 1 := Real.continuousAt_rpow_const 1 (-s) (Or.inl one_ne_zero)
  obtain ⟨δr, hδr, hUr⟩ := Metric.continuousAt_iff.1 hrp ε₂ hε₂
  set δ := min (min (1 / 2) (δe / 4)) (min (δΦ / (2 * π)) (δr / 2))
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, (min_le_left _ _).trans (min_le_left _ _), fun h hh x η hx hη hhx hhxη => ?_⟩
  have hδ1 : δ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ δe / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ3 : δ ≤ δΦ / (2 * π) := (min_le_right _ _).trans (min_le_left _ _)
  have hδ4 : δ ≤ δr / 2 := (min_le_right _ _).trans (min_le_right _ _)
  set ω := x + η
  have hω : ‖x‖ / 2 ≤ ‖ω‖ := by
    have := norm_sub_norm_le x (-η); rw [sub_neg_eq_add, norm_neg] at this; nlinarith
  have hω0 : 0 < ‖ω‖ := by linarith
  have hωne : ω ≠ 0 := norm_pos_iff.1 hω0
  have hxne : x ≠ 0 := norm_pos_iff.1 hx
  -- `|gNum(hω) - gNum(hx)| < 2ε₂`
  have hg : |gNum e s (h • ω) - gNum e s (h • x)| ≤ 2 * ε₂ := by
    unfold gNum
    rw [normalize_smul_pos hh, normalize_smul_pos hh]
    have h1 : |e (‖ω‖⁻¹ • ω) - e (‖x‖⁻¹ • x)| < ε₂ := by
      have := hUe _ (normalize_mem_sphere hωne) _ (normalize_mem_sphere hxne) (by
        rw [dist_eq_norm]
        refine lt_of_le_of_lt (norm_normalize_sub_le hωne hxne) ?_
        rw [show ω - x = η by simp [ω]]
        rw [div_lt_iff₀ hx]; nlinarith)
      rwa [Real.dist_eq] at this
    have h2 : |Φ (h • ω) - Φ (h • x)| < ε₂ := by
      have := hUΦ _ (mem_closedBall_zero_iff.2 hhxη) _ (mem_closedBall_zero_iff.2 hhx) (by
        rw [dist_eq_norm, ← smul_sub, show ω - x = η by simp [ω], norm_smul, Real.norm_of_nonneg hh.le]
        have hhx' : h * ‖x‖ ≤ c'' * π := by rwa [norm_smul, Real.norm_of_nonneg hh.le] at hhx
        calc h * ‖η‖ ≤ h * (δ * ‖x‖) := mul_le_mul_of_nonneg_left hη hh.le
          _ = δ * (h * ‖x‖) := by ring
          _ ≤ δ * π := mul_le_mul_of_nonneg_left (hhx'.trans hr) hδ.le
          _ ≤ δΦ / (2 * π) * π := mul_le_mul_of_nonneg_right hδ3 Real.pi_pos.le
          _ = δΦ / 2 := by field_simp
          _ < δΦ := by linarith)
      rwa [Real.dist_eq] at this
    have e3 : e (‖ω‖⁻¹ • ω) + ‖h • ω‖ ^ s * aliasSum e s (h • ω) - (e (‖x‖⁻¹ • x) + ‖h • x‖ ^ s * aliasSum e s (h • x))
        = (e (‖ω‖⁻¹ • ω) - e (‖x‖⁻¹ • x)) + (Φ (h • ω) - Φ (h • x)) := by simp only [Φ]; ring
    rw [e3]
    exact (abs_add_le _ _).trans (by linarith)
  -- `|‖ω‖^{-s} - ‖x‖^{-s}| ≤ ε₂ ‖x‖^{-s}`
  have hq : |‖ω‖ ^ (-s) - ‖x‖ ^ (-s)| ≤ ε₂ * ‖x‖ ^ (-s) := by
    have hrat : |‖ω‖ / ‖x‖ - 1| < δr := by
      rw [div_sub_one hx.ne', abs_div, abs_of_pos hx, div_lt_iff₀ hx]
      have := abs_norm_sub_norm_le ω x
      rw [show ω - x = η by simp [ω]] at this
      nlinarith
    have := hUr (by rwa [Real.dist_eq])
    rw [Real.dist_eq, Real.one_rpow, Real.div_rpow hω0.le hx.le, Real.rpow_neg hx.le, div_inv_eq_mul] at this
    have e4 : ‖ω‖ ^ (-s) - ‖x‖ ^ (-s) = ‖x‖ ^ (-s) * (‖ω‖ ^ (-s) * ‖x‖ ^ s - 1) := by
      rw [mul_sub, mul_one, ← mul_assoc, mul_comm (‖x‖ ^ (-s)), mul_assoc, ← Real.rpow_add hx]; simp
    rw [e4, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx _), mul_comm]
    exact mul_le_mul_of_nonneg_right this.le (Real.rpow_pos_of_pos hx _).le
  have hω2 : ‖ω‖ ^ (-s) ≤ 2 ^ s * ‖x‖ ^ (-s) := by
    have : ‖ω‖ ^ (-s) ≤ (‖x‖ / 2) ^ (-s) := Real.rpow_le_rpow_of_nonpos (by positivity) hω (by linarith)
    rwa [Real.div_rpow hx.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), div_inv_eq_mul,
      mul_comm] at this
  have hgx := hCG (h • x) (smul_ne_zero hh.ne' hxne) hhx
  have e5 : ‖ω‖ ^ (-s) * gNum e s (h • ω) - ‖x‖ ^ (-s) * gNum e s (h • x) =
      ‖ω‖ ^ (-s) * (gNum e s (h • ω) - gNum e s (h • x)) + (‖ω‖ ^ (-s) - ‖x‖ ^ (-s)) * gNum e s (h • x) := by
    ring
  rw [e5]
  have hxs : 0 < ‖x‖ ^ (-s) := Real.rpow_pos_of_pos hx _
  calc |‖ω‖ ^ (-s) * (gNum e s (h • ω) - gNum e s (h • x)) + (‖ω‖ ^ (-s) - ‖x‖ ^ (-s)) * gNum e s (h • x)|
      ≤ ‖ω‖ ^ (-s) * |gNum e s (h • ω) - gNum e s (h • x)| +
          |‖ω‖ ^ (-s) - ‖x‖ ^ (-s)| * |gNum e s (h • x)| := by
        refine (abs_add_le _ _).trans (le_of_eq ?_)
        rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hω0 _)]
    _ ≤ 2 ^ s * ‖x‖ ^ (-s) * (2 * ε₂) + ε₂ * ‖x‖ ^ (-s) * CG := by
        gcongr
    _ = ‖x‖ ^ (-s) * (ε₂ * (2 ^ s * 2 + CG)) := by ring
    _ ≤ ‖x‖ ^ (-s) * ε := by
        refine mul_le_mul_of_nonneg_left ?_ hxs.le
        simp only [ε₂]
        rw [div_mul_eq_mul_div, div_le_iff₀ hden]
        have : 0 ≤ CG := by positivity
        nlinarith
    _ = ε * ‖x‖ ^ (-s) := by ring

/-! ### The model -/

/-- The mass of the grid window over one period cell, `m_N = ∫_{Q_0} |T_N|²`. -/
noncomputable def GridDesign.cellMass (D : GridDesign d J) (N : ℕ) : ℝ :=
  ∫ η in latticeCell d (2 * π / D.h N) 0, ‖D.T N η‖ ^ 2

lemma GridDesign.cellMass_nonneg (D : GridDesign d J) (N : ℕ) : 0 ≤ D.cellMass N :=
  integral_nonneg fun η => by positivity

lemma jetCut_neg {e : Freq d → ℝ} (he : ∀ y, e (-y) = e y) (s : ℝ) (ω : Freq d) :
    jetCut e s (-ω) = jetCut e s ω := by
  unfold jetCut
  by_cases hω : 1 ≤ ‖ω‖
  · rw [Set.indicator_of_mem (show -ω ∈ {ω : Freq d | 1 ≤ ‖ω‖} by simpa using hω),
      Set.indicator_of_mem (show ω ∈ {ω : Freq d | 1 ≤ ‖ω‖} from hω), jetTerm, jetTerm, norm_neg, smul_neg, he]
  · rw [Set.indicator_of_notMem (show -ω ∉ {ω : Freq d | 1 ≤ ‖ω‖} by simpa using hω),
      Set.indicator_of_notMem (show ω ∉ {ω : Freq d | 1 ≤ ‖ω‖} from hω)]

namespace GridModelPaper

variable {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : GridModelPaper D f μ e β γ γR)
include M

/-- **Smoothing of one cut-off jet term on the grid.** -/
theorem jet_smoothing_one (i : Fin (J + 1)) {ε : ℝ} (hε : 0 < ε) : ∃ R, ∀ᶠ N in atTop, ∀ k ∈ D.K N,
    R ≤ ‖freqPt D.L k‖ →
    |gridB (jetCut (e i) (2 * β + γ i)) D.χ (D.h N) (D.t N) (freqPt D.L k) -
      D.cellMass N * ‖freqPt D.L k‖ ^ (-(2 * β + γ i)) * gNum (e i) (2 * β + γ i) (D.h N • freqPt D.L k)| ≤
      ε * ‖freqPt D.L k‖ ^ (-(2 * β + γ i)) * (D.cellMass N + 1) := by
  have hd := M.d_pos
  set s := 2 * β + γ i with hs_def
  have hs : (d : ℝ) < s := by linarith [M.two_beta, M.gamma_nonneg i]
  have hs0 : 0 < s := lt_of_le_of_lt (Nat.cast_nonneg d) hs
  set g := jetCut (e i) s
  set c := D.c
  have hc0 : 0 < c := M.design.c_pos
  have hc1 : c < 1 := M.design.c_lt_one
  set c'' := (1 + c) / 2
  have hc''1 : c'' ≤ 1 := by simp only [c'']; linarith
  have hcc'' : c ≤ c'' := by simp only [c'']; linarith
  obtain ⟨Me, hMe0, hMe⟩ := M.exists_e_bound
  set Ag := Me * 2 ^ s
  have hAg : ∀ ω, |g ω| ≤ Ag * (1 + ‖ω‖) ^ (-s) := fun ω => (abs_jetCut_le hs0.le hMe0 (hMe i) ω).1
  have hgi : Integrable g := integrable_jetCut (M.basis.e_cont i) hs hMe0 (hMe i)
  have hge : ∀ ω, g (-ω) = g ω := jetCut_neg (M.basis.e_even i) s
  obtain ⟨δ, hδ, hδ12, hnear⟩ := near_uniform (M.basis.e_cont i) hs hc''1 (half_pos hε)
  set δ₁ := min δ ((1 - c) / (2 * c))
  have hδ₁ : 0 < δ₁ := lt_min hδ (div_pos (by linarith) (by linarith))
  have hδ₁δ : δ₁ ≤ δ := min_le_left _ _
  have hδ₁c : δ₁ ≤ (1 - c) / (2 * c) := min_le_right _ _
  set Mw := s + d + 2
  obtain ⟨Cw, hCw, hT⟩ := M.gridWindowFacts.window_decay Mw (by linarith)
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
  set Z := (π / √d) ^ (-Mw) * latticeZeta d Mw * (1 + √d * π) ^ Mw
  have hZ : 0 ≤ Z := by
    have : 0 ≤ latticeZeta d Mw := tsum_nonneg fun p => Real.rpow_nonneg (norm_nonneg _) _
    positivity
  set C₁ := Cw * (1 + Z)
  have hC₁ : 0 ≤ C₁ := by positivity
  have hζs : 0 ≤ latticeZeta d s := tsum_nonneg fun p => Real.rpow_nonneg (norm_nonneg _) _
  set BG := Ag * (1 + (π / √d) ^ (-s) * latticeZeta d s)
  have hBG : 0 ≤ BG := by positivity
  set I := bracketInt d (d + 1)
  have hI : 0 ≤ I := bracketInt_nonneg _
  set K₀' := 2 * BG * C₁ * I * δ₁ ^ (-(s + 1))
  have hK₀' : 0 ≤ K₀' := by positivity
  refine ⟨max 2 (2 * K₀' / ε), ?_⟩
  have hsmall : ∀ᶠ N in atTop, D.h N ≤ min (min 1 (π / √d)) ((2 - c'') * π) :=
    M.design.h_tendsto.eventually (ge_mem_nhds (lt_min (lt_min one_pos (div_pos Real.pi_pos hsd))
      (mul_pos (by linarith) Real.pi_pos)))
  filter_upwards [hT, hsmall] with N hTN hhN k hk hR
  have hh := M.design.h_pos N
  have hh1 : D.h N ≤ 1 := hhN.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hhd : D.h N ≤ π / √d := hhN.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hh2 : D.h N ≤ (2 - c'') * π := hhN.trans (min_le_right _ _)
  set x := freqPt D.L k
  set κ := 2 * π / D.h N
  have hκ : 0 < κ := by positivity
  obtain ⟨hx0, hx1⟩ := norm_freq_bounds D M.design.L_pos hk
  have hx2 : 2 ≤ ‖x‖ := (le_max_left _ _).trans hR
  have hxK : 2 * K₀' / ε ≤ ‖x‖ := (le_max_right _ _).trans hR
  have hx : 0 < ‖x‖ := by linarith
  have hhs : D.h N ^ s ≤ 1 := Real.rpow_le_one hh.le hh1 hs0.le
  -- the periodization `G`
  set G := perSum g κ
  have hGb : ∀ ω, Summable (fun p => g (ω + latticePt d κ p)) ∧ |G ω| ≤ BG := by
    intro ω
    obtain ⟨h1, h2⟩ := perSum_bound hd hs hAg hh hhd ω
    refine ⟨h1, h2.trans ?_⟩
    have hA0 : 0 ≤ Ag := by positivity
    have : (π / √d) ^ (-s) * latticeZeta d s * D.h N ^ s ≤ (π / √d) ^ (-s) * latticeZeta d s :=
      mul_le_of_le_one_right (by positivity) hhs
    exact mul_le_mul_of_nonneg_left (by linarith) hA0
  have hGeq : ∀ ω : Freq d, 1 ≤ ‖ω‖ → ‖ω‖ ≤ c'' * π / D.h N → G ω = ‖ω‖ ^ (-s) * gNum (e i) s (D.h N • ω) :=
    fun ω h1 h2 => perSum_jetCut_eq (M.basis.e_cont i) hs (by linarith) hh hh2 h1 h2
  have hxc'' : ‖x‖ ≤ c'' * π / D.h N := hx1.trans (by gcongr)
  -- the cell representation
  rw [gridB_eq_cell D hgi hge hh x]
  -- integrability
  set Q := latticeCell d κ 0
  have hQ : volume Q ≠ ⊤ := (latticeCell_volume_lt_top hκ 0).ne
  obtain ⟨BT, hBT⟩ := T_bdd (D := D) N
  have hTc : Continuous fun η => ‖D.T N η‖ ^ 2 := (continuous_trigSum _ _).norm.pow 2
  have hPi : IntegrableOn (fun η => ‖D.T N η‖ ^ 2) Q :=
    Measure.integrableOn_of_bounded hQ hTc.aestronglyMeasurable (M := BT ^ 2)
      (Eventually.of_forall fun η => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hBT η) 2)
  have hGm : AEStronglyMeasurable (fun η => G (x + η)) volume := by
    have := aestronglyMeasurable_tsum_shift (μ := volume) (κ := κ) (F := fun η => g (x + η))
      (fun p => by
        have hm := (measurePreserving_add_right (volume : Measure (Freq d)) (x + latticePt d κ p))
        have := hgi.aestronglyMeasurable.comp_measurePreserving hm
        refine this.congr (Eventually.of_forall fun η => ?_)
        simp only [Function.comp]; congr 1; abel)
      (fun η => by
        have := (hGb (x + η)).1
        refine this.congr fun p => ?_
        show g (x + η + latticePt d κ p) = g (x + (η + latticePt d κ p))
        rw [add_assoc])
    refine this.congr (Eventually.of_forall fun η => ?_)
    simp only [G, perSum]
    exact tsum_congr fun p => by congr 1; abel
  have hGPi : IntegrableOn (fun η => G (x + η) * ‖D.T N η‖ ^ 2) Q :=
    Measure.integrableOn_of_bounded hQ (hGm.mul hTc.aestronglyMeasurable) (M := BG * BT ^ 2)
      (Eventually.of_forall fun η => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul (hGb _).2 (pow_le_pow_left₀ (norm_nonneg _) (hBT η) 2) (by positivity) hBG)
  -- the near estimate
  have hnear' : ∀ η ∈ Q, ‖η‖ ≤ δ₁ * ‖x‖ → |G (x + η) - G x| ≤ ε / 2 * ‖x‖ ^ (-s) := by
    intro η _ hη
    have hη' : ‖η‖ ≤ δ * ‖x‖ := hη.trans (mul_le_mul_of_nonneg_right hδ₁δ hx.le)
    have hxη1 : ‖x‖ / 2 ≤ ‖x + η‖ := by
      have := norm_sub_norm_le x (-η); rw [sub_neg_eq_add, norm_neg] at this; nlinarith
    have hxη2 : ‖x + η‖ ≤ c'' * π / D.h N := by
      have h1 := norm_add_le x η
      have h2 : δ₁ * ‖x‖ ≤ (1 - c) / (2 * c) * (c * π / D.h N) :=
        mul_le_mul hδ₁c hx1 hx.le (div_pos (by linarith) (by linarith)).le
      have h3 : (1 - c) / (2 * c) * (c * π / D.h N) + c * π / D.h N = c'' * π / D.h N := by
        simp only [c'']; field_simp; ring
      linarith
    have hhx : ‖D.h N • x‖ ≤ c'' * π := by
      rw [norm_smul, Real.norm_of_nonneg hh.le]; rw [le_div_iff₀ hh] at hxc''; linarith
    have hhxη : ‖D.h N • (x + η)‖ ≤ c'' * π := by
      rw [norm_smul, Real.norm_of_nonneg hh.le]; rw [le_div_iff₀ hh] at hxη2; linarith
    rw [hGeq (x + η) (by linarith) hxη2, hGeq x (by linarith) hxc'']
    exact hnear (D.h N) hh x η hx hη' hhx hhxη
  have key := cell_approx (κ := κ) (G := G) (P := fun η => ‖D.T N η‖ ^ 2) (x := x) (B := BG) (C₁ := C₁)
    (M := Mw) (ε₁ := ε / 2 * ‖x‖ ^ (-s)) (r := δ₁ * ‖x‖) (fun η => by positivity) hPi hGPi
    (fun η _ => (hGb _).2) (hGb x).2
    (fun η hη => window_cell_le hd (by linarith) hCw hTN hh hhd hh1 hη) hnear' (by positivity)
    (by positivity) (by linarith) hC₁
  have hGx := hGeq x (by linarith) hxc''
  have hm0 := D.cellMass_nonneg N
  -- the far term
  have hfar : 2 * BG * C₁ * (1 + δ₁ * ‖x‖) ^ (-(Mw - d - 1)) * I ≤ ε / 2 * ‖x‖ ^ (-s) := by
    have e1 : Mw - d - 1 = s + 1 := by simp only [Mw]; ring
    rw [e1]
    have h1 : (1 + δ₁ * ‖x‖) ^ (-(s + 1)) ≤ (δ₁ * ‖x‖) ^ (-(s + 1)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    have h2 : (δ₁ * ‖x‖) ^ (-(s + 1)) = δ₁ ^ (-(s + 1)) * (‖x‖ ^ (-s) / ‖x‖) := by
      rw [Real.mul_rpow hδ₁.le hx.le, show -(s + 1) = -s + -1 by ring, Real.rpow_add hx, Real.rpow_neg_one,
        div_eq_mul_inv]
    have h3 : K₀' / ‖x‖ ≤ ε / 2 := by
      rw [div_le_iff₀ hx]; rw [div_le_iff₀ hε] at hxK; linarith
    calc 2 * BG * C₁ * (1 + δ₁ * ‖x‖) ^ (-(s + 1)) * I
        ≤ 2 * BG * C₁ * (δ₁ * ‖x‖) ^ (-(s + 1)) * I := by gcongr
      _ = K₀' / ‖x‖ * ‖x‖ ^ (-s) := by rw [h2]; simp only [K₀']; field_simp
      _ ≤ ε / 2 * ‖x‖ ^ (-s) := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hx.le _)
  have e2 : D.cellMass N * ‖x‖ ^ (-s) * gNum (e i) s (D.h N • x) = G x * ∫ η in Q, ‖D.T N η‖ ^ 2 := by
    rw [hGx]; simp only [GridDesign.cellMass, Q, κ]; ring
  rw [e2]
  refine key.trans ?_
  have : ε / 2 * ‖x‖ ^ (-s) * (∫ η in Q, ‖D.T N η‖ ^ 2) = ε / 2 * ‖x‖ ^ (-s) * D.cellMass N := rfl
  rw [this]
  have hxs : 0 ≤ ‖x‖ ^ (-s) := Real.rpow_nonneg hx.le _
  nlinarith [mul_nonneg (mul_nonneg hε.le hxs) hm0]

/-- **`GridJetSmoothing` holds for the paper's model**, with the mass `m_N(k) = ∫_{Q_0}|T_N|²`. -/
theorem gridJetSmoothing : GridJetSmoothing D e β γ := by
  intro ε hε
  choose R hR using fun i => M.jet_smoothing_one i hε
  refine ⟨fun N _ => D.cellMass N, fun N _ => D.cellMass_nonneg N, ∑ i, |R i|, ?_⟩
  filter_upwards [Filter.eventually_all.2 hR] with N hN k hk hRk i
  have : R i ≤ ‖freqPt D.L k‖ :=
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun i => |R i|) (fun i _ => abs_nonneg _)
      (Finset.mem_univ i)).trans hRk)
  exact hN i k hk this

end GridModelPaper

end Microergodic
