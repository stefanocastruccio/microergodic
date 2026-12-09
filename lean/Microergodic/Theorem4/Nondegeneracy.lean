import Mathlib
import Microergodic.Theorem4.PilotMean

/-!
# Non-degeneracy of the coefficients: `|Π_{kk}| < v_k`, uniformly
(paper: proof of Lemma `lem:pilot`, "Whiten each pair exactly: `{v_k(I + 𝓔_k)/2}^{-1/2}(U_k, V_k)`
is standard Gaussian" — this needs `I + 𝓔_k` invertible, i.e. `|Π_{kk}| < v_k`)

* `ContModelPaper.pseudo_lt`: `|Π_{kk}| < v_k` for every `k ≠ 0`. With `a = |χ̂(ω-k)|`, `b = |χ̂(-ω-k)|`:
  `v_k = ∫fa² = ∫fb²` (`f` even), `|Π_{kk}| ≤ ∫fab = v_k - ½∫f(a-b)²`; if `∫f(a-b)² = 0` then `a ≡ b` (`f > 0`
  continuous), i.e. `|χ̂(η)| = |χ̂(η + 2k)|` for all `η` (`|χ̂(-η)| = |χ̂(η)|`), which forces `χ̂ ≡ 0` by decay.
* `ContModelPaper.exists_theta`: `∃ θ ∈ (0, 1]`, `θv_k ≤ v_k - |Π_{kk}|` for all `|k| ≥ K₀` (Lemma `lem:loc` gives
  `|Π_{kk}|/v_k ≤ 1/2` for `|k|` large, and finitely many `k` remain).
-/

open MeasureTheory Filter Set GaussianLean
open scoped Topology ComplexConjugate

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d J : ℕ}

namespace ContModelPaper

variable {D : ContDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : ContModelPaper D f μ e β γ γR)
include M

lemma norm_A_neg (η : Freq d) : ‖D.A (-η)‖ = ‖D.A η‖ := by
  rw [ContDesign.A, paperFT_neg_real, Complex.norm_conj]
lemma f_le : ∃ c, ∀ ω, f ω ≤ c := by
  obtain ⟨c₁, c₂, hc, h⟩ := M.density.asymp
  refine ⟨max c₂ 0, fun ω => (h ω).2.trans ?_⟩
  have h1 : (1 + ‖ω‖) ^ (-(2 * β)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith [M.beta_pos])
  have h0 : 0 ≤ (1 + ‖ω‖) ^ (-(2 * β)) := Real.rpow_nonneg (by positivity) _
  calc c₂ * (1 + ‖ω‖) ^ (-(2 * β)) ≤ max c₂ 0 * (1 + ‖ω‖) ^ (-(2 * β)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) h0
    _ ≤ max c₂ 0 * 1 := mul_le_mul_of_nonneg_left h1 (le_max_right _ _)
    _ = _ := mul_one _
lemma integrable_f_mul_sq (κ : Freq d) (s : ℝ) :
    Integrable (fun ω => f ω * ‖D.A (s • ω - κ)‖ ^ 2) := by
  obtain ⟨c, hc⟩ := M.f_le
  have hW : Integrable (fun η : Freq d => ‖D.A η‖ ^ 2) := by
    have := integrable_weight_normSq M.A_rapid M.A_cont 0
    simpa using this
  rcases eq_or_ne s 0 with rfl | hs
  · simp only [zero_smul, zero_sub]
    exact (M.f_int).mul_const _
  have hW' : Integrable (fun ω : Freq d => ‖D.A (s • ω - κ)‖ ^ 2) := by
    have h1 := (hW.comp_sub_right κ)
    have h2 := h1.comp_smul hs
    simpa using h2
  refine hW'.bdd_mul (c := c) M.density.meas.aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (M.density.pos ω)]; exact hc ω
/-- `χ̂ ≢ 0` cannot satisfy `|χ̂(η)| = |χ̂(η + v)|` for all `η`, `v ≠ 0`. -/
lemma not_periodic {v : Freq d} (hv : v ≠ 0) : ¬ ∀ η, ‖D.A η‖ = ‖D.A (η + v)‖ := by
  intro hper
  obtain ⟨η, hη⟩ := M.chi_ne
  have hiter : ∀ n : ℕ, ‖D.A η‖ = ‖D.A (η + (n : ℝ) • v)‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ih, hper (η + (n : ℝ) • v)]
      congr 2; push_cast; rw [add_smul, one_smul, add_assoc]
  obtain ⟨C, hC⟩ := M.A_rapid 1
  set c := ‖D.A η‖
  have hc : 0 < c := norm_pos_iff.2 hη
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
  obtain ⟨n, hn⟩ := exists_nat_gt ((|C| / c + ‖η‖) / ‖v‖)
  have hbig : |C| / c < 1 + ‖η + (n : ℝ) • v‖ := by
    have h1 : (n : ℝ) * ‖v‖ - ‖η‖ ≤ ‖η + (n : ℝ) • v‖ := by
      have := norm_sub_norm_le ((n : ℝ) • v) (-η)
      rw [norm_smul, Real.norm_natCast, norm_neg, sub_neg_eq_add, add_comm] at this
      linarith
    rw [div_lt_iff₀ hvn] at hn
    linarith
  have hpos : 0 < 1 + ‖η + (n : ℝ) • v‖ := by positivity
  have h2 := hC (η + (n : ℝ) • v)
  rw [Real.rpow_neg_one, ← hiter n] at h2
  have h3 : c * (1 + ‖η + (n : ℝ) • v‖) ≤ C := by
    rw [← le_div_iff₀ hpos]; simpa [div_eq_mul_inv] using h2
  have h4 : |C| < c * (1 + ‖η + (n : ℝ) • v‖) := by
    rw [div_lt_iff₀ hc] at hbig; linarith
  linarith [le_abs_self C]
/-- **`|Π_{kk}| < v_k`** for `k ≠ 0`. -/
theorem pseudo_lt {κ : Freq d} (hκ : κ ≠ 0) : ‖pseudoCov f D.A κ κ‖ < locVar f D.A κ := by
  set a : Freq d → ℝ := fun ω => ‖D.A (ω - κ)‖
  set b : Freq d → ℝ := fun ω => ‖D.A (-ω - κ)‖
  have ia : Integrable (fun ω => f ω * a ω ^ 2) := by
    have := M.integrable_f_mul_sq κ 1; simpa [a] using this
  have ib : Integrable (fun ω => f ω * b ω ^ 2) := by
    have := M.integrable_f_mul_sq κ (-1); simpa [b] using this
  have iab : Integrable (fun ω => f ω * (a ω * b ω)) := by
    have hc : AEStronglyMeasurable fun ω => f ω * (a ω * b ω) :=
      M.density.meas.aestronglyMeasurable.mul ((M.A_cont.comp (continuous_id.sub continuous_const)).norm.mul
        (M.A_cont.comp (continuous_neg.sub continuous_const)).norm).aestronglyMeasurable
    refine ((ia.add ib).div_const 2).mono' hc (Eventually.of_forall fun ω => ?_)
    have hf := (M.density.pos ω).le
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simp only [Pi.add_apply]
    nlinarith [mul_nonneg hf (sq_nonneg (a ω - b ω))]
  have hva : ∫ ω, f ω * a ω ^ 2 = locVar f D.A κ := rfl
  have hvb : ∫ ω, f ω * b ω ^ 2 = locVar f D.A κ := by
    have h := integral_neg_eq_self (fun ω => f ω * a ω ^ 2) (volume : Measure (Freq d))
    rw [← hva, ← h]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [a, b, M.f_even]
  -- `|Π| ≤ ∫ f a b`
  have hPi : ‖pseudoCov f D.A κ κ‖ ≤ ∫ ω, f ω * (a ω * b ω) := by
    unfold pseudoCov
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    congr 1; funext ω
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (M.density.pos ω)]
    simp only [a, b]; ring
  -- `δ = ∫ f (a - b)² > 0`
  set g : Freq d → ℝ := fun ω => f ω * (a ω - b ω) ^ 2
  have ig : Integrable g := by
    refine ((ia.add ib).sub (iab.const_mul 2)).congr (Eventually.of_forall fun ω => ?_)
    simp only [g, Pi.add_apply, Pi.sub_apply]; ring
  set hd : Freq d → ℝ := fun ω => (a ω - b ω) ^ 2
  have hhc : Continuous hd := by
    have := M.A_cont
    simp only [hd, a, b]; fun_prop
  have hg0 : 0 ≤ g := fun ω => mul_nonneg (M.density.pos ω).le (sq_nonneg _)
  have hδ : 0 < ∫ ω, g ω := by
    refine lt_of_le_of_ne (integral_nonneg hg0) (fun h => ?_)
    have h0 := (integral_eq_zero_iff_of_nonneg hg0 ig).1 h.symm
    have h0' : hd =ᵐ[volume] 0 := by
      filter_upwards [h0] with ω hω
      rcases mul_eq_zero.1 hω with hh | hh
      · exact absurd hh (M.density.pos _).ne'
      · exact hh
    have h1 := (Continuous.ae_eq_iff_eq volume hhc continuous_const).1 h0'
    refine M.not_periodic (v := κ + κ) (by
      intro h2; apply hκ; have : (2 : ℝ) • κ = 0 := by rw [two_smul]; exact h2
      exact (smul_eq_zero.1 this).resolve_left two_ne_zero) fun η => ?_
    have h3 : (a (η + κ) - b (η + κ)) ^ 2 = 0 := congrFun h1 (η + κ)
    have h4 : a (η + κ) = b (η + κ) := by nlinarith [sq_nonneg (a (η + κ) - b (η + κ))]
    have e1 : η + κ - κ = η := by abel
    have e2 : -(η + κ) - κ = -(η + (κ + κ)) := by abel
    simp only [a, b] at h4
    rw [e1, e2, M.norm_A_neg] at h4
    exact h4
  have hsplit : ∫ ω, g ω = 2 * locVar f D.A κ - 2 * ∫ ω, f ω * (a ω * b ω) := by
    have h12 : Integrable (fun ω => f ω * a ω ^ 2 + f ω * b ω ^ 2) := ia.add ib
    have h3 : Integrable (fun ω => 2 * (f ω * (a ω * b ω))) := iab.const_mul 2
    have e : ∫ ω, g ω = ∫ ω, ((f ω * a ω ^ 2 + f ω * b ω ^ 2) - 2 * (f ω * (a ω * b ω))) :=
      integral_congr_ae (Eventually.of_forall fun ω => by simp only [g]; ring)
    have e2 := integral_sub h12 h3
    have e3 := integral_add ia ib
    have e4 : ∫ ω, 2 * (f ω * (a ω * b ω)) = 2 * ∫ ω, f ω * (a ω * b ω) := integral_const_mul _ _
    rw [e, e2, e3, e4, hva, hvb]
    ring
  linarith
variable [IsFiniteMeasure (spectralMeasure volume f)]

/-- **Uniform non-degeneracy**: `θv_k ≤ v_k - |Π_{kk}|` for all `|k| ≥ K₀`. -/
theorem exists_theta : ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ ∀ k : Fin d → ℤ, D.K₀ ≤ ‖freqPt D.L k‖ →
    θ * locVar f D.A (freqPt D.L k) ≤
      locVar f D.A (freqPt D.L k) - ‖pseudoCov f D.A (freqPt D.L k) (freqPt D.L k)‖ := by
  classical
  obtain ⟨K, hK0, hK⟩ := M.pseudo_ratio_le 0 le_rfl
  set R₀ := max D.K₀ (K + 1)
  set F := freqSet d D.L D.K₀ R₀
  set T := F ∪ F.image Neg.neg
  set r : (Fin d → ℤ) → ℝ := fun k =>
    1 - ‖pseudoCov f D.A (freqPt D.L k) (freqPt D.L k)‖ / locVar f D.A (freqPt D.L k)
  have hne : ∀ k : Fin d → ℤ, D.K₀ ≤ ‖freqPt D.L k‖ → freqPt D.L k ≠ 0 := fun k hk h => by
    rw [h, norm_zero] at hk; linarith [M.K0_pos]
  have hrpos : ∀ k, D.K₀ ≤ ‖freqPt D.L k‖ → 0 < r k := fun k hk => by
    have hv := M.locVar_pos (freqPt D.L k)
    have := M.pseudo_lt (hne k hk)
    simp only [r]; rw [sub_pos, div_lt_one hv]; exact this
  have hTK : ∀ k ∈ T, D.K₀ ≤ ‖freqPt D.L k‖ := by
    intro k hk
    rcases Finset.mem_union.1 hk with h | h
    · exact ((mem_freqSet M.L_pos).1 h).2.1
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 h
      rw [freqPt_neg, norm_neg]; exact ((mem_freqSet M.L_pos).1 hm).2.1
  obtain ⟨θ₀, hθ₀, hθ₀T⟩ : ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ k ∈ T, θ₀ ≤ r k := by
    by_cases hT : T.Nonempty
    · refine ⟨T.inf' hT r, (Finset.lt_inf'_iff hT).2 fun k hk => hrpos k (hTK k hk), fun k hk =>
        Finset.inf'_le r hk⟩
    · exact ⟨1, one_pos, fun k hk => absurd ⟨k, hk⟩ hT⟩
  refine ⟨min (1 / 2) θ₀, lt_min (by norm_num) hθ₀, (min_le_left _ _).trans (by norm_num), fun k hk => ?_⟩
  have hv := M.locVar_pos (freqPt D.L k)
  have key : min (1 / 2) θ₀ ≤ r k := by
    rcases le_or_gt R₀ ‖freqPt D.L k‖ with hfar | hnear
    · refine (min_le_left _ _).trans ?_
      have hr := hK (freqPt D.L k)
      have hxx : ‖freqPt D.L k + freqPt D.L k‖ = 2 * ‖freqPt D.L k‖ := by
        rw [← two_smul ℝ (freqPt D.L k), norm_smul, Real.norm_two]
      rw [hxx, zero_add, Real.rpow_neg_one] at hr
      have hx : K + 1 ≤ ‖freqPt D.L k‖ := (le_max_right _ _).trans hfar
      have : K * (1 + 2 * ‖freqPt D.L k‖)⁻¹ ≤ 1 / 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]; linarith
      simp only [r]; linarith
    · refine (min_le_right _ _).trans (hθ₀T k ?_)
      have hk0 : k ≠ 0 := fun h => hne k hk (by rw [h]; ext i; simp [freqPt])
      rcases lexPos_or_lexPos_neg hk0 with h | h
      · exact Finset.mem_union_left _ ((mem_freqSet M.L_pos).2 ⟨h, hk, hnear.le⟩)
      · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨-k, (mem_freqSet M.L_pos).2 ⟨h, ?_, ?_⟩,
          neg_neg k⟩)
        · rw [freqPt_neg, norm_neg]; exact hk
        · rw [freqPt_neg, norm_neg]; exact hnear.le
  have h1 : ‖pseudoCov f D.A (freqPt D.L k) (freqPt D.L k)‖ / locVar f D.A (freqPt D.L k) ≤
      1 - min (1 / 2) θ₀ := by simp only [r] at key; linarith
  have h2 := (div_le_iff₀ hv).1 h1
  nlinarith
end ContModelPaper

end Microergodic
