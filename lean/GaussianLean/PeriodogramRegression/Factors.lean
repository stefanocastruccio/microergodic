import Mathlib
import GaussianLean.PeriodogramRegression.Normality
import GaussianLean.Fourier.NoConcentration

/-!
# Step 2, item 1 from pointwise decay (paper: proof of `thm:clt`, Step 2, item 1, and Lemma `lem:noconc`)

The paper bounds the cost of the factors `(1+ε_k)(1+ε_ℓ)` by `C ∑_k u(k)² η(k)` with
`η(k) = |ε_k| + ∑_ℓ (|r_{kℓ}|² + |p_{kℓ}|²)|ε_ℓ| → 0` as `|k| → ∞`, and concludes by Lemma `lem:noconc`.
Here:

* `uW_bound`: from the Gram inputs alone (`D_{N,jj} → ∞`, `H̃_N → G` invertible, `|a_j(k)| ≤ A`), there is
  `β_N → 0` with `|u_t(k)| ≤ β_N` for all `k ∈ 𝒦_N`, eventually (`max_k |u_t(k)| ≤ C|t| max_k w(k) → 0`);
* `tendsto_sum_uW_sq'`: `∑_k u_t(k)² → tᵀG⁻¹t`;
* `step2_factors_of_decay`: if `|ε_N(k)| ≤ η₁(k)` and `∑_ℓ W_N(k,ℓ)|ε_N(ℓ)| ≤ η₂(k)` uniformly in `N`, with
  `η₁, η₂ → 0` along the cofinite filter (i.e. as `|k| → ∞` on the lattice), then
  `∑_k u_t(k)² (|ε_k| + ∑_ℓ W(k,ℓ)|ε_ℓ|) → 0` — the Step-2 item-1 input of `PgramInputs`. The proof is the paper's:
  `noconc_eta` (Lemma `lem:noconc`, formalized in `GaussianLean/Fourier/NoConcentration.lean`) with the weights `u_t(k)²`.
-/

open Filter Topology Finset Matrix

namespace GaussianLean

variable {ι : Type*} {p : ℕ}

section
variable {K : ℕ → Finset ι} {a : ℕ → ι → Fin p → ℝ} {G : Matrix (Fin p) (Fin p) ℝ}

lemma tendsto_sum_uW_sq' (hGpd : G.PosDef) (hD : ∀ j, Tendsto (fun N => gramDiag (K N) (a N) j) atTop atTop)
    (hG : Tendsto (fun N => normGram (K N) (a N)) atTop (𝓝 G)) (t : Fin p → ℝ) :
    Tendsto (fun N => ∑ k ∈ K N, uW (K N) (a N) t k ^ 2) atTop (𝓝 (t ⬝ᵥ (G⁻¹ *ᵥ t))) := by
  have hGu : IsUnit G.det := isUnit_iff_ne_zero.mpr hGpd.det_pos.ne'
  have hinv := tendsto_matrix_inv hG hGu
  have hdet : Tendsto (fun N => (normGram (K N) (a N)).det) atTop (𝓝 G.det) :=
    ((continuous_id.matrix_det).tendsto G).comp hG
  have hlim : Tendsto (fun N => t ⬝ᵥ ((normGram (K N) (a N))⁻¹ *ᵥ t)) atTop (𝓝 (t ⬝ᵥ (G⁻¹ *ᵥ t))) :=
    ((continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)).tendsto _).comp hinv
  refine hlim.congr' ?_
  filter_upwards [eventually_all.mpr fun j => (hD j).eventually_gt_atTop 0,
    hdet.eventually_ne hGu.ne_zero] with N hDN hN
  have hHN := isUnit_gramOn_of_normGram _ _ (isUnit_iff_ne_zero.mpr hN)
  rw [sum_uW_sq _ _ _ hHN]
  have := normalized_inv (gramOn (K N) (a N)) hHN (gramDiag (K N) (a N)) hDN
  rw [sqrtD, this]
  rfl

/-- **`max_k |u_t(k)| → 0`** (proof of `thm:clt`, Step 3, via `(eq:uw)` and Lemma `lem:noconc`). -/
theorem uW_bound (hGpd : G.PosDef) (hD : ∀ j, Tendsto (fun N => gramDiag (K N) (a N) j) atTop atTop)
    (hG : Tendsto (fun N => normGram (K N) (a N)) atTop (𝓝 G))
    {A : ℝ} (hA : ∀ N, ∀ k ∈ K N, ∀ j, |a N k j| ≤ A) (t : Fin p → ℝ) :
    ∃ β : ℕ → ℝ, Tendsto β atTop (𝓝 0) ∧ ∀ᶠ N in atTop, ∀ k ∈ K N, |uW (K N) (a N) t k| ≤ β N := by
  have hGu : IsUnit G.det := isUnit_iff_ne_zero.mpr hGpd.det_pos.ne'
  have hinv := tendsto_matrix_inv hG hGu
  set y : ℕ → Fin p → ℝ := fun N => (normGram (K N) (a N))⁻¹ *ᵥ t
  refine ⟨fun N => ∑ j, |y N j| * ((Real.sqrt (gramDiag (K N) (a N) j))⁻¹ * A), ?_, ?_⟩
  · have hy : Tendsto y atTop (𝓝 (G⁻¹ *ᵥ t)) :=
      ((continuous_id.matrix_mulVec continuous_const).tendsto _).comp hinv
    have : Tendsto (fun N => ∑ j, |y N j| * ((Real.sqrt (gramDiag (K N) (a N) j))⁻¹ * A)) atTop
        (𝓝 (∑ j : Fin p, |(G⁻¹ *ᵥ t) j| * (0 * A))) := by
      refine tendsto_finsetSum _ fun j _ => ?_
      refine Tendsto.mul ((continuous_abs.tendsto _).comp ((continuous_apply j).tendsto _ |>.comp hy))
        (Tendsto.mul_const A ?_)
      exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (hD j))
    simpa using this
  · have hdet : Tendsto (fun N => (normGram (K N) (a N)).det) atTop (𝓝 G.det) :=
      ((continuous_id.matrix_det).tendsto G).comp hG
    filter_upwards [eventually_all.mpr fun j => (hD j).eventually_gt_atTop 0,
      hdet.eventually_ne hGu.ne_zero] with N hDN hN k hk
    have hHN := isUnit_gramOn_of_normGram _ _ (isUnit_iff_ne_zero.mpr hN)
    have hsymm : ((normGram (K N) (a N))⁻¹)ᵀ = (normGram (K N) (a N))⁻¹ := by
      rw [transpose_nonsing_inv, normGram_transpose]
    rw [uW_eq_normGram _ _ hDN hHN, dotProduct_mulVec, ← hsymm, vecMul_transpose]
    simp only [invSqrtD, mulVec_diagonal, dotProduct, y]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_mul]
    gcongr
    · rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    · exact hA N k hk j

end

/-- A function tending to `0` along the cofinite filter is small outside a finite set. -/
lemma exists_finset_of_tendsto_cofinite {η : ι → ℝ} (h : Tendsto η cofinite (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset ι, ∀ k ∉ F, |η k| ≤ ε := by
  have h' : ∀ᶠ k in cofinite, |η k| < ε := by
    have := (continuous_abs.tendsto 0).comp h
    simp only [abs_zero] at this
    exact this.eventually (gt_mem_nhds hε)
  rw [Filter.eventually_cofinite] at h'
  refine ⟨h'.toFinset, fun k hk => ?_⟩
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hk
  exact hk.le

/-- A function tending to `0` along the cofinite filter is bounded. -/
lemma exists_abs_le_of_tendsto_cofinite {η : ι → ℝ} (h : Tendsto η cofinite (𝓝 0)) :
    ∃ M, 0 ≤ M ∧ ∀ k, |η k| ≤ M := by
  classical
  obtain ⟨F, hF⟩ := exists_finset_of_tendsto_cofinite h one_pos
  refine ⟨1 + ∑ k ∈ F, |η k|, by positivity, fun k => ?_⟩
  by_cases hk : k ∈ F
  · have := single_le_sum (f := fun k => |η k|) (fun k _ => abs_nonneg _) hk
    linarith
  · have := sum_nonneg fun k (_ : k ∈ F) => abs_nonneg (η k)
    linarith [hF k hk]

/-- `η`-weighted masses vanish when the masses are only **eventually** bounded (Lemma `lem:noconc`). -/
lemma noconc_eta_eventually {ι : Type*} (K : ℕ → Finset ι) (W : ℕ → ι → ℝ) (hW : ∀ N k, 0 ≤ W N k) {B : ℝ}
    (hB : ∀ᶠ N in atTop, ∑ k ∈ K N, W N k ≤ B) (η : ι → ℝ) (hη0 : ∀ k, 0 ≤ η k)
    (hηlim : Tendsto η cofinite (𝓝 0))
    (hloc : ∀ F : Finset ι, Tendsto (fun N => ∑ k ∈ F, W N k) atTop (𝓝 0)) :
    Tendsto (fun N => ∑ k ∈ K N, η k * W N k) atTop (𝓝 0) := by
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 hB
  obtain ⟨Mη, -, hMη⟩ := exists_abs_le_of_tendsto_cofinite hηlim
  have hsmall : ∀ ε > 0, ∃ F : Finset ι, ∀ k ∉ F, η k ≤ ε := fun ε hε => by
    obtain ⟨F, hF⟩ := exists_finset_of_tendsto_cofinite hηlim hε
    exact ⟨F, fun k hk => (le_abs_self _).trans (hF k hk)⟩
  have h := noconc_eta (fun N => K (N + N0)) (fun N => W (N + N0)) (fun N k => hW _ k)
    (fun N => hN0 _ (Nat.le_add_left _ _)) η hη0 (fun k => (le_abs_self _).trans (hMη k)) hsmall
    (fun F => (tendsto_add_atTop_iff_nat N0).2 (hloc F))
  exact (tendsto_add_atTop_iff_nat N0).1 h

/-- **Step 2, item 1, from pointwise decay** (via Lemma `lem:noconc`). -/
theorem step2_factors_of_decay {K : ℕ → Finset ι} {a : ℕ → ι → Fin p → ℝ} {G : Matrix (Fin p) (Fin p) ℝ}
    (hGpd : G.PosDef) (hD : ∀ j, Tendsto (fun N => gramDiag (K N) (a N) j) atTop atTop)
    (hG : Tendsto (fun N => normGram (K N) (a N)) atTop (𝓝 G))
    {A : ℝ} (hA : ∀ N, ∀ k ∈ K N, ∀ j, |a N k j| ≤ A)
    (ε : ℕ → ι → ℝ) (W : ℕ → ι → ι → ℝ) (hW0 : ∀ N k l, 0 ≤ W N k l)
    (η₁ η₂ : ι → ℝ) (hη₁ : ∀ N, ∀ k ∈ K N, |ε N k| ≤ η₁ k)
    (hη₂ : ∀ N, ∀ k ∈ K N, ∑ l ∈ K N, W N k l * |ε N l| ≤ η₂ k)
    (hlim₁ : Tendsto η₁ cofinite (𝓝 0)) (hlim₂ : Tendsto η₂ cofinite (𝓝 0)) (t : Fin p → ℝ) :
    Tendsto (fun N => ∑ k ∈ K N, uW (K N) (a N) t k ^ 2 *
      (|ε N k| + ∑ l ∈ K N, W N k l * |ε N l|)) atTop (𝓝 0) := by
  classical
  set η : ι → ℝ := fun k => |η₁ k| + |η₂ k|
  have hη0 : ∀ k, 0 ≤ η k := fun k => by positivity
  have hηlim : Tendsto η cofinite (𝓝 0) := by
    have := ((continuous_abs.tendsto 0).comp hlim₁).add ((continuous_abs.tendsto 0).comp hlim₂)
    simpa using this
  -- bounded and small outside finite sets
  have hηsmall : ∀ e > 0, ∃ F : Finset ι, ∀ k ∉ F, η k ≤ e := fun e he => by
    obtain ⟨F, hF⟩ := exists_finset_of_tendsto_cofinite hηlim he
    exact ⟨F, fun k hk => (le_abs_self _).trans (hF k hk)⟩
  obtain ⟨F1, hF1⟩ := hηsmall 1 one_pos
  set Mη : ℝ := 1 + ∑ k ∈ F1, η k
  have hηb : ∀ k, η k ≤ Mη := by
    intro k
    by_cases hk : k ∈ F1
    · have := single_le_sum (f := η) (fun k _ => hη0 k) hk
      simp only [Mη]; linarith
    · have := sum_nonneg fun k (_ : k ∈ F1) => hη0 k
      simp only [Mη]; linarith [hF1 k hk]
  -- the weights `u²` on `𝒦_N`
  set Wt : ℕ → ι → ℝ := fun N k => if k ∈ K N then uW (K N) (a N) t k ^ 2 else 0
  have hWt0 : ∀ N k, 0 ≤ Wt N k := fun N k => by simp only [Wt]; split_ifs <;> positivity
  have hsum := tendsto_sum_uW_sq' hGpd hD hG t
  obtain ⟨B, hB⟩ := hsum.bddAbove_range
  have hBW : ∀ N, ∑ k ∈ K N, Wt N k ≤ B := fun N => by
    have : ∑ k ∈ K N, Wt N k = ∑ k ∈ K N, uW (K N) (a N) t k ^ 2 :=
      sum_congr rfl fun k hk => by simp [Wt, hk]
    rw [this]; exact hB ⟨N, rfl⟩
  obtain ⟨β, hβ, hβle⟩ := uW_bound hGpd hD hG hA t
  have hloc : ∀ F : Finset ι, Tendsto (fun N => ∑ k ∈ F, Wt N k) atTop (𝓝 0) := by
    intro F
    have hb : Tendsto (fun N => (F.card : ℝ) * β N ^ 2) atTop (𝓝 0) := by
      simpa using (hβ.pow 2).const_mul (F.card : ℝ)
    refine squeeze_zero' (Eventually.of_forall fun N => sum_nonneg fun k _ => hWt0 N k) ?_ hb
    filter_upwards [hβle] with N hN
    calc ∑ k ∈ F, Wt N k ≤ ∑ k ∈ F, β N ^ 2 := by
          refine sum_le_sum fun k _ => ?_
          simp only [Wt]
          split_ifs with hk
          · rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hN k hk) 2
          · positivity
      _ = (F.card : ℝ) * β N ^ 2 := by rw [sum_const, nsmul_eq_mul]
  have hmain := noconc_eta K Wt hWt0 hBW η hη0 hηb hηsmall hloc
  refine squeeze_zero (fun N => sum_nonneg fun k _ => mul_nonneg (sq_nonneg _)
    (add_nonneg (abs_nonneg _) (sum_nonneg fun l _ => mul_nonneg (hW0 N k l) (abs_nonneg _))))
    (fun N => ?_) hmain
  · refine sum_le_sum fun k hk => ?_
    simp only [Wt, hk, if_true]
    rw [mul_comm (η k)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    exact add_le_add ((hη₁ N k hk).trans (le_abs_self _)) ((hη₂ N k hk).trans (le_abs_self _))

end GaussianLean
