import Mathlib
import Microergodic.Grid.Model
import GaussianLean.PeriodogramRegression.Factors
import GaussianLean.PeriodogramRegression.CauchySchwarz
import GaussianLean.Fourier.SchurBessel
import GaussianLean.Lattice.HalfLattice

/-!
# Step 2 of the proof of Theorem `thm:clt` on a frequency lattice, in general form
(paper: proof of Theorem `thm:clt`, Step 2, items 1–4, the weight bounds `(eq:uw)` and Lemma
`lem:noconc`; Section `app:grid`, "Conclusion": "The proof of Theorem `thm:clt` uses the following
inputs, and nothing else")

The four Step-2 inputs of `PgramInputs` (and the row-sum inputs) are derived here from the inputs the paper lists,
for **any** finite Gaussian data vector whose coefficients are indexed by the frequency lattice `Λ = a₀ℤ^d`
(`a₀ = 2π/L`), so that the same theorem serves the continuously observed field (Theorem `thm:clt`) and the grid
(Theorem `thm:grid`):

* localization (Lemma `lem:loc`): `|r_{kℓ}|² ≤ C(1+|k-ℓ|)^{-M}`, `|p_{kℓ}|² ≤ C(1+|k+ℓ|)^{-M}` for one `M > 2d+2`;
* local stationarity (Lemma `lem:locstat`): `||r_{kℓ}|² - |ρ_χ(ℓ-k)|²| ≤ C(1+|ℓ-k|)^{-M'}(1+|k|)^{-1}`, `M' > d`,
  with `κ = ∑_{m ∈ Λ} |ρ_χ(m)|²`;
* (C1) in envelope form: `|a_j(k)| ≤ g_j(k)` and `|a_j(k) - a_j(ℓ)| ≤ C|k-ℓ|(1+|k|)^{-1} g_j(k)` for
  `|k-ℓ| ≤ |k|/2` (the mean-value step of `(eq:uw)`);
* Lemma `lem:noconc` in the form of its two lattice-counting inputs: `∑_{k ∈ 𝒦_N} g_j(k)² = O(D_{N,jj})` and the
  boundary layers `𝒮_r = {k ∈ 𝒦_N : dist(k, Λ∖𝒦_N) ≤ r}` have `∑_{𝒮_r} g_j² = o(D_{N,jj})`;
* the half lattice: `𝒦_N ⊆ Λ⁺` (lexicographically positive), `|k| ≥ K₀ > 0`;
* the Gram limit of Lemma `lem:G`.

## Main results
* `LatticeStep2.step2_symm` (item 2), `LatticeStep2.step2_complete` (item 3), `LatticeStep2.step2_conj` (item 4);
* `LatticeStep2.loc_rowSum`, `LatticeStep2.loc_sqRowSum` (Schur test);
* `LatticeStep2.loc_eps_decay` (item 1, the localized average of `|ε|`), `LatticeStep2.step2_factors`.

The lattice geometry (`bdryLayer`, …) is general and lives in `GaussianLean/Lattice/HalfLattice.lean`.
-/

open MeasureTheory Filter Matrix Finset GaussianLean
open scoped Topology

namespace Microergodic

variable {d p : ℕ}

/-! ### The weights `u_t(k)` -/

section Weights

variable {ι : Type*}

/-- `u_t(k) = ∑_j y_j a_j(k)/√D_j` with `y = H̃⁻¹ t`. -/
lemma uW_eq_sum {K : Finset ι} {a : ι → Fin p → ℝ} (hD : ∀ j, 0 < gramDiag K a j)
    (hH : IsUnit (gramOn K a).det) (t : Fin p → ℝ) (k : ι) :
    uW K a t k = ∑ j, ((normGram K a)⁻¹ *ᵥ t) j * (a k j / √(gramDiag K a j)) := by
  have hsymm : ((normGram K a)⁻¹)ᵀ = (normGram K a)⁻¹ := by
    rw [transpose_nonsing_inv, normGram_transpose]
  rw [uW_eq_normGram _ _ hD hH, dotProduct_mulVec, ← hsymm, vecMul_transpose]
  simp only [invSqrtD, mulVec_diagonal, dotProduct]
  refine sum_congr rfl fun j _ => ?_
  rw [div_eq_inv_mul, hsymm]

lemma sq_div_sqrt {x D : ℝ} (hD : 0 ≤ D) : (x / √D) ^ 2 = x ^ 2 / D := by
  rw [div_pow, Real.sq_sqrt hD]

/-- `u_t(k)² ≤ |y|² ∑_j a_j(k)²/D_j` (first half of `(eq:uw)`). -/
lemma uW_sq_le {K : Finset ι} {a : ι → Fin p → ℝ} (hD : ∀ j, 0 < gramDiag K a j)
    (hH : IsUnit (gramOn K a).det) (t : Fin p → ℝ) (k : ι) :
    uW K a t k ^ 2 ≤ (∑ j, ((normGram K a)⁻¹ *ᵥ t) j ^ 2) * ∑ j, a k j ^ 2 / gramDiag K a j := by
  rw [uW_eq_sum hD hH]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (le_of_eq ?_)
  congr 1
  exact sum_congr rfl fun j _ => sq_div_sqrt (hD j).le

/-- `(u_t(k) - u_t(ℓ))² ≤ |y|² ∑_j (a_j(k) - a_j(ℓ))²/D_j` (second half of `(eq:uw)`). -/
lemma uW_sub_sq_le {K : Finset ι} {a : ι → Fin p → ℝ} (hD : ∀ j, 0 < gramDiag K a j)
    (hH : IsUnit (gramOn K a).det) (t : Fin p → ℝ) (k l : ι) :
    (uW K a t k - uW K a t l) ^ 2 ≤
      (∑ j, ((normGram K a)⁻¹ *ᵥ t) j ^ 2) * ∑ j, (a k j - a l j) ^ 2 / gramDiag K a j := by
  rw [uW_eq_sum hD hH, uW_eq_sum hD hH, ← sum_sub_distrib]
  have e : ∀ j, ((normGram K a)⁻¹ *ᵥ t) j * (a k j / √(gramDiag K a j)) -
      ((normGram K a)⁻¹ *ᵥ t) j * (a l j / √(gramDiag K a j)) =
      ((normGram K a)⁻¹ *ᵥ t) j * ((a k j - a l j) / √(gramDiag K a j)) := fun j => by ring
  simp_rw [e]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (le_of_eq ?_)
  congr 1
  exact sum_congr rfl fun j _ => sq_div_sqrt (hD j).le

end Weights

/-! ### Two limit principles -/

/-- If for every `r` the sequence is eventually below a sequence with limit `e r`, and `e r → 0`, it tends to
`0` (the "let `N → ∞` and then `r → ∞`" step of Step 2, items 3–4). -/
lemma tendsto_zero_of_forall_bound {X : ℕ → ℝ} (hX : ∀ N, 0 ≤ X N) (e : ℕ → ℝ)
    (he : Tendsto e atTop (𝓝 0))
    (hT : ∀ r, ∃ T : ℕ → ℝ, Tendsto T atTop (𝓝 (e r)) ∧ ∀ᶠ N in atTop, X N ≤ T N) :
    Tendsto X atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨r, hr⟩ := (Metric.tendsto_atTop.1 he) (ε / 2) (by positivity) |>.imp fun r h => h r le_rfl
  rw [Real.dist_eq, sub_zero] at hr
  obtain ⟨T, hT1, hT2⟩ := hT r
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.1 hT1 (ε / 2) (by positivity)
  obtain ⟨N2, hN2⟩ := eventually_atTop.1 hT2
  refine ⟨max N1 N2, fun N hN => ?_⟩
  have h1 := hN1 N (le_of_max_le_left hN)
  have h2 := hN2 N (le_of_max_le_right hN)
  rw [Real.dist_eq] at h1 ⊢
  rw [sub_zero, abs_of_nonneg (hX N)]
  have := (abs_lt.1 h1).2
  have := (abs_lt.1 hr).2
  linarith

lemma norm_latticePt_sub_comm (a : ℝ) (k l : Fin d → ℤ) :
    ‖latticePt d a (k - l)‖ = ‖latticePt d a (l - k)‖ := by
  rw [← latticePt_sub, ← latticePt_sub, norm_sub_rev]

lemma weight_nonneg (x M : ℝ) (hx : 0 ≤ x) : 0 ≤ (1 + x) ^ M := Real.rpow_nonneg (by linarith) _

/-- `(1 + x)^{-M} = (1 + x)^{-M/2} (1 + x)^{-M/2}`. -/
lemma weight_half (x M : ℝ) (hx : 0 ≤ x) : (1 + x) ^ (-M) = (1 + x) ^ (-(M / 2)) * (1 + x) ^ (-(M / 2)) := by
  rw [← Real.rpow_add (by linarith)]; ring_nf

/-- Monotonicity of the weight: `x ≤ y ⇒ (1+y)^{-M} ≤ (1+x)^{-M}`, `M ≥ 0`. -/
lemma weight_anti {x y M : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hM : 0 ≤ M) : (1 + y) ^ (-M) ≤ (1 + x) ^ (-M) :=
  Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)

/-- `x²(1+x)^{-M} ≤ (1+x)^{-(M-2)}`. -/
lemma sq_mul_weight_le {x M : ℝ} (hx : 0 ≤ x) : x ^ 2 * (1 + x) ^ (-M) ≤ (1 + x) ^ (-(M - 2)) := by
  have e : (1 + x) ^ (-(M - 2)) = (1 + x) ^ 2 * (1 + x) ^ (-M) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (by linarith)]; norm_num; ring_nf
  rw [e]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx (by linarith) 2) (weight_nonneg _ _ hx)

/-- The pointwise bound behind Step 2, item 2: near the diagonal use `(eq:uw)`, away from it the decay of
`|r_{kℓ}|²` (with `|k - ℓ| ≥ |k|/2 ≥ |k|/3` and `|k - ℓ| ≥ |ℓ|/3`). -/
lemma symm_pair_bound {R C x nk nl uk ul Y Cg e1 W M : ℝ} (_hR0 : 0 ≤ R) (hC : 0 ≤ C) (hx : 0 ≤ x)
    (hnk : 0 ≤ nk) (hnl0 : 0 ≤ nl) (hnl : nl ≤ nk + x) (hM : 0 ≤ M) (hRC : R ≤ C * (1 + x) ^ (-M))
    (hY : 0 ≤ Y) (he1 : 0 ≤ e1) (hW : 0 ≤ W)
    (hnear : x ≤ nk / 2 → (uk - ul) ^ 2 ≤ Y * (Cg ^ 2 * x ^ 2 * e1 * W)) :
    R * (uk - ul) ^ 2 ≤ C * Cg ^ 2 * Y * (1 + x) ^ (-(M - 2)) * e1 * W +
      2 * C * (1 + x) ^ (-(M / 2)) * (1 + 1 / 3 * nk) ^ (-(M / 2)) * uk ^ 2 +
      2 * C * (1 + x) ^ (-(M / 2)) * (1 + 1 / 3 * nl) ^ (-(M / 2)) * ul ^ 2 := by
  have hw := weight_nonneg x (-(M / 2)) hx
  have hwk := weight_nonneg (1 / 3 * nk) (-(M / 2)) (by positivity)
  have hwl := weight_nonneg (1 / 3 * nl) (-(M / 2)) (by positivity)
  have h2 : 0 ≤ 2 * C * (1 + x) ^ (-(M / 2)) * (1 + 1 / 3 * nk) ^ (-(M / 2)) * uk ^ 2 +
      2 * C * (1 + x) ^ (-(M / 2)) * (1 + 1 / 3 * nl) ^ (-(M / 2)) * ul ^ 2 := by positivity
  by_cases hn : x ≤ nk / 2
  · have h1 : R * (uk - ul) ^ 2 ≤ C * Cg ^ 2 * Y * (1 + x) ^ (-(M - 2)) * e1 * W := by
      calc R * (uk - ul) ^ 2 ≤ (C * (1 + x) ^ (-M)) * (Y * (Cg ^ 2 * x ^ 2 * e1 * W)) :=
            mul_le_mul hRC (hnear hn) (sq_nonneg _) (by have := weight_nonneg x (-M) hx; positivity)
        _ = C * Cg ^ 2 * Y * (x ^ 2 * (1 + x) ^ (-M)) * e1 * W := by ring
        _ ≤ C * Cg ^ 2 * Y * (1 + x) ^ (-(M - 2)) * e1 * W := by
            gcongr; exact sq_mul_weight_le hx
    linarith
  · push Not at hn
    have hwM : (1 + x) ^ (-M) = (1 + x) ^ (-(M / 2)) * (1 + x) ^ (-(M / 2)) := weight_half x M hx
    have hk : (1 + x) ^ (-(M / 2)) ≤ (1 + 1 / 3 * nk) ^ (-(M / 2)) :=
      weight_anti (by positivity) (by linarith) (by linarith)
    have hl : (1 + x) ^ (-(M / 2)) ≤ (1 + 1 / 3 * nl) ^ (-(M / 2)) :=
      weight_anti (by positivity) (by linarith) (by linarith)
    have hsq : (uk - ul) ^ 2 ≤ 2 * uk ^ 2 + 2 * ul ^ 2 := by nlinarith [sq_nonneg (uk + ul)]
    have h1 : 0 ≤ C * Cg ^ 2 * Y * (1 + x) ^ (-(M - 2)) * e1 * W := by
      have := weight_nonneg x (-(M - 2)) hx; positivity
    calc R * (uk - ul) ^ 2 ≤ (C * ((1 + x) ^ (-(M / 2)) * (1 + x) ^ (-(M / 2)))) * (2 * uk ^ 2 + 2 * ul ^ 2) :=
          mul_le_mul (hwM ▸ hRC) hsq (sq_nonneg _) (by positivity)
      _ = 2 * C * (1 + x) ^ (-(M / 2)) * (1 + x) ^ (-(M / 2)) * uk ^ 2 +
          2 * C * (1 + x) ^ (-(M / 2)) * (1 + x) ^ (-(M / 2)) * ul ^ 2 := by ring
      _ ≤ 2 * C * (1 + x) ^ (-(M / 2)) * (1 + 1 / 3 * nk) ^ (-(M / 2)) * uk ^ 2 +
          2 * C * (1 + x) ^ (-(M / 2)) * (1 + 1 / 3 * nl) ^ (-(M / 2)) * ul ^ 2 := by gcongr
      _ ≤ _ := by linarith

/-! ### Completing the lattice -/

/-- The tail `∑_{|m| > r} |ρ_χ(m)|²`. -/
noncomputable def rhoTail (a : ℝ) (ρsq : (Fin d → ℤ) → ℝ) (r : ℝ) : ℝ :=
  ∑' m, {m : Fin d → ℤ | r < ‖latticePt d a m‖}.indicator ρsq m

lemma rhoTail_nonneg {a : ℝ} {ρsq : (Fin d → ℤ) → ℝ} (hρ0 : ∀ m, 0 ≤ ρsq m) (r : ℝ) :
    0 ≤ rhoTail a ρsq r :=
  tsum_nonneg fun m => Set.indicator_nonneg (fun m _ => hρ0 m) m

lemma tendsto_rhoTail {a : ℝ} {ρsq : (Fin d → ℤ) → ℝ} (hρ0 : ∀ m, 0 ≤ ρsq m) (hρs : Summable ρsq) :
    Tendsto (fun r : ℕ => rhoTail a ρsq r) atTop (𝓝 0) := by
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun (r : ℕ) m => {m : Fin d → ℤ | (r : ℝ) < ‖latticePt d a m‖}.indicator ρsq m)
    (g := fun _ => 0) (bound := ρsq) hρs ?_ ?_
  · simpa [rhoTail] using h
  · intro m
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈‖latticePt d a m‖⌉₊] with r hr
    have : ¬ ((r : ℝ) < ‖latticePt d a m‖) := not_lt.2 ((Nat.le_ceil _).trans (by exact_mod_cast hr))
    simp [Set.indicator_of_notMem (show m ∉ {m : Fin d → ℤ | (r : ℝ) < ‖latticePt d a m‖} from this)]
  · refine Eventually.of_forall fun r m => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun m _ => hρ0 m) m)]
    exact Set.indicator_le_self' (fun m _ => hρ0 m) m

/-- `κ - ∑_{ℓ ∈ 𝒦} |ρ(ℓ-k)|² = ∑_{m : k+m ∉ 𝒦} |ρ(m)|²`, as a tsum over the complement. -/
lemma kappa_sub_sum_eq {ρsq : (Fin d → ℤ) → ℝ} (hρs : Summable ρsq) (K : Finset (Fin d → ℤ)) (k : Fin d → ℤ) :
    ∑' m, ρsq m - ∑ l ∈ K, ρsq (l - k) =
      ∑' m, (↑(K.image fun l => l - k) : Set (Fin d → ℤ))ᶜ.indicator ρsq m := by
  have hinj : Set.InjOn (fun l : Fin d → ℤ => l - k) K := fun x _ y _ h => by simpa using h
  rw [← sum_image (f := ρsq) hinj, ← hρs.sum_add_tsum_compl (s := K.image fun l => l - k), _root_.tsum_subtype]
  ring

lemma kappa_sub_sum_nonneg {ρsq : (Fin d → ℤ) → ℝ} (hρ0 : ∀ m, 0 ≤ ρsq m) (hρs : Summable ρsq)
    (K : Finset (Fin d → ℤ)) (k : Fin d → ℤ) : 0 ≤ ∑' m, ρsq m - ∑ l ∈ K, ρsq (l - k) := by
  rw [kappa_sub_sum_eq hρs]
  exact tsum_nonneg fun m => Set.indicator_nonneg (fun m _ => hρ0 m) m

lemma kappa_sub_sum_le_tail {a : ℝ} {ρsq : (Fin d → ℤ) → ℝ} (hρ0 : ∀ m, 0 ≤ ρsq m) (hρs : Summable ρsq)
    (K : Finset (Fin d → ℤ)) (k : Fin d → ℤ) {r : ℝ} (hK : ∀ m, ‖latticePt d a m‖ ≤ r → k + m ∈ K) :
    ∑' m, ρsq m - ∑ l ∈ K, ρsq (l - k) ≤ rhoTail a ρsq r := by
  rw [kappa_sub_sum_eq hρs]
  refine Summable.tsum_le_tsum (fun m => Set.indicator_le_indicator_of_subset ?_ (fun m => hρ0 m) m)
    (hρs.indicator _) (hρs.indicator _)
  intro m hm
  simp only [Set.mem_compl_iff, Finset.coe_image, Set.mem_image, Finset.mem_coe, not_exists, not_and] at hm
  simp only [Set.mem_ofPred_eq]
  by_contra h
  exact hm (k + m) (hK m (not_lt.1 h)) (by abel)

lemma kappa_sub_sum_le {ρsq : (Fin d → ℤ) → ℝ} (hρ0 : ∀ m, 0 ≤ ρsq m)
    (K : Finset (Fin d → ℤ)) (k : Fin d → ℤ) : ∑' m, ρsq m - ∑ l ∈ K, ρsq (l - k) ≤ ∑' m, ρsq m := by
  have := sum_nonneg fun l (_ : l ∈ K) => hρ0 (l - k)
  linarith

/-! ### The inputs -/

/-- **The inputs of Step 2 on the frequency lattice `a₀ℤ^d`** (paper: `app:grid`, "Conclusion"). For each `N` the
data are a finite Gaussian vector with covariance `S N`; the coefficients are `X_k = ∑_t w_N(k)(t) ξ_t`,
`k ∈ 𝒦_N` (`K N`), with regressors `A N k` and envelopes `g N j k`. `ρsq m = |ρ_χ(m)|²` and `κ = ∑_m |ρ_χ(m)|²`. -/
structure LatticeStep2 (a₀ : ℝ) {n : ℕ → ℕ} (S : (N : ℕ) → Matrix (Fin (n N)) (Fin (n N)) ℝ)
    (K : ℕ → Finset (Fin d → ℤ)) (w : (N : ℕ) → (Fin d → ℤ) → Fin (n N) → ℂ)
    (A : ℕ → (Fin d → ℤ) → Fin p → ℝ) (G : Matrix (Fin p) (Fin p) ℝ)
    (ρsq : (Fin d → ℤ) → ℝ) (κ : ℝ) (g : ℕ → Fin p → (Fin d → ℤ) → ℝ) : Prop where
  /-- `a₀ = 2π/L > 0` -/
  a_pos : 0 < a₀
  /-- the data covariance is a covariance matrix -/
  posSemidef : ∀ N, (S N).PosSemidef
  /-- `v_k > 0` -/
  var_pos : ∀ N, ∀ k ∈ K N, 0 < coefVar (S N) (w N) k
  /-- `𝒦_N ⊆ Λ⁺` -/
  K_lexPos : ∀ N, ∀ k ∈ K N, lexPos k
  /-- Lemma `lem:G`: `G` positive definite -/
  gram_posDef : G.PosDef
  /-- Lemma `lem:G`: `D_{N,jj} → ∞` -/
  diag_tendsto : ∀ j, Tendsto (fun N => gramDiag (K N) (A N) j) atTop atTop
  /-- Lemma `lem:G`: `H̃_N → G` -/
  normGram_tendsto : Tendsto (fun N => normGram (K N) (A N)) atTop (𝓝 G)
  /-- (C1): bounded regressors -/
  regressor_bdd : ∃ Ab, ∀ N, ∀ k ∈ K N, ∀ j, |A N k j| ≤ Ab
  /-- envelopes are nonnegative -/
  env_nonneg : ∀ N j k, 0 ≤ g N j k
  /-- (C1): `|a_j(k)| ≤ g_j(k)` (`g_j(k) = C|k|^{-γ_j}` in the paper) -/
  env_bound : ∀ N, ∀ k ∈ K N, ∀ j, |A N k j| ≤ g N j k
  /-- (C1), gradient part, integrated along `[k, ℓ]` (the mean-value step of `(eq:uw)`) -/
  env_grad : ∃ C, ∀ N, ∀ k ∈ K N, ∀ l ∈ K N, ‖latticePt d a₀ (k - l)‖ ≤ ‖latticePt d a₀ k‖ / 2 → ∀ j,
    |A N k j - A N l j| ≤ C * ‖latticePt d a₀ (k - l)‖ * (1 + ‖latticePt d a₀ k‖)⁻¹ * g N j k
  /-- Lemma `lem:noconc`: `∑_k ā_j(k)² = O(D_{N,jj})` -/
  env_mass : ∃ B, ∀ᶠ N in atTop, ∀ j, ∑ k ∈ K N, g N j k ^ 2 ≤ B * gramDiag (K N) (A N) j
  /-- Lemma `lem:noconc`: fixed finite sets carry vanishing mass (`D_{N,jj} → ∞`) -/
  env_finite : ∀ F : Finset (Fin d → ℤ), ∀ j, Tendsto (fun N => ∑ k ∈ F, g N j k ^ 2 /
    gramDiag (K N) (A N) j) atTop (𝓝 0)
  /-- Lemma `lem:noconc`: the boundary layers carry vanishing mass -/
  env_layer : ∀ r : ℝ, ∀ j, Tendsto (fun N => (∑ k ∈ bdryLayer a₀ (K N) r, g N j k ^ 2) /
    gramDiag (K N) (A N) j) atTop (𝓝 0)
  /-- Lemma `lem:loc`: `|r_{kℓ}|² ≤ C(1+|k-ℓ|)^{-M}` -/
  loc_r : ∃ M C : ℝ, 2 * (d : ℝ) + 2 < M ∧ ∀ N, ∀ k ∈ K N, ∀ l ∈ K N,
    rSq (S N) (w N) k l ≤ C * (1 + ‖latticePt d a₀ (k - l)‖) ^ (-M)
  /-- Lemma `lem:loc`: `|p_{kℓ}|² ≤ C(1+|k+ℓ|)^{-M}` -/
  loc_p : ∃ M C : ℝ, 2 * (d : ℝ) < M ∧ ∀ N, ∀ k ∈ K N, ∀ l ∈ K N,
    pSq (S N) (w N) k l ≤ C * (1 + ‖latticePt d a₀ (k + l)‖) ^ (-M)
  /-- Lemma `lem:locstat` -/
  locstat : ∃ M C : ℝ, (d : ℝ) < M ∧ ∀ N, ∀ k ∈ K N, ∀ l ∈ K N,
    |rSq (S N) (w N) k l - ρsq (l - k)| ≤
      C * (1 + ‖latticePt d a₀ (l - k)‖) ^ (-M) * (1 + ‖latticePt d a₀ k‖)⁻¹
  /-- `|ρ_χ|² ≥ 0` -/
  rho_nonneg : ∀ m, 0 ≤ ρsq m
  /-- `∑_m |ρ_χ(m)|² < ∞` -/
  rho_summable : Summable ρsq
  /-- `κ_χ = ∑_m |ρ_χ(m)|²` -/
  kappa_eq : ∑' m, ρsq m = κ

namespace LatticeStep2

variable {a₀ : ℝ} {n : ℕ → ℕ} {S : (N : ℕ) → Matrix (Fin (n N)) (Fin (n N)) ℝ}
  {K : ℕ → Finset (Fin d → ℤ)} {w : (N : ℕ) → (Fin d → ℤ) → Fin (n N) → ℂ}
  {A : ℕ → (Fin d → ℤ) → Fin p → ℝ} {G : Matrix (Fin p) (Fin p) ℝ}
  {ρsq : (Fin d → ℤ) → ℝ} {κ : ℝ} {g : ℕ → Fin p → (Fin d → ℤ) → ℝ}
  (H : LatticeStep2 a₀ S K w A G ρsq κ g)
include H

/-- The envelope weight `w(k)² = ∑_j g_j(k)²/D_{N,jj}` of the paper. -/
noncomputable def Wg (K : ℕ → Finset (Fin d → ℤ)) (A : ℕ → (Fin d → ℤ) → Fin p → ℝ)
    (g : ℕ → Fin p → (Fin d → ℤ) → ℝ) (N : ℕ) (k : Fin d → ℤ) : ℝ :=
  ∑ j, g N j k ^ 2 / gramDiag (K N) (A N) j

omit H in
lemma Wg_nonneg (N : ℕ) (k : Fin d → ℤ) : 0 ≤ Wg K A g N k :=
  sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)

/-- `|y_N|² = |H̃_N⁻¹ t|²`. -/
noncomputable def Ysq (K : ℕ → Finset (Fin d → ℤ)) (A : ℕ → (Fin d → ℤ) → Fin p → ℝ) (t : Fin p → ℝ)
    (N : ℕ) : ℝ :=
  ∑ j, ((normGram (K N) (A N))⁻¹ *ᵥ t) j ^ 2

lemma isUnit_G : IsUnit G.det := isUnit_iff_ne_zero.mpr H.gram_posDef.det_pos.ne'

lemma eventually_good : ∀ᶠ N in atTop, (∀ j, 0 < gramDiag (K N) (A N) j) ∧ IsUnit (gramOn (K N) (A N)).det := by
  have hdet : Tendsto (fun N => (normGram (K N) (A N)).det) atTop (𝓝 G.det) :=
    ((continuous_id.matrix_det).tendsto G).comp H.normGram_tendsto
  filter_upwards [eventually_all.mpr fun j => (H.diag_tendsto j).eventually_gt_atTop 0,
    hdet.eventually_ne H.isUnit_G.ne_zero] with N hD hN
  exact ⟨hD, isUnit_gramOn_of_normGram _ _ (isUnit_iff_ne_zero.mpr hN)⟩

lemma tendsto_Ysq (t : Fin p → ℝ) : Tendsto (Ysq K A t) atTop (𝓝 (∑ j, (G⁻¹ *ᵥ t) j ^ 2)) := by
  have hinv := tendsto_matrix_inv H.normGram_tendsto H.isUnit_G
  have hy : Tendsto (fun N => (normGram (K N) (A N))⁻¹ *ᵥ t) atTop (𝓝 (G⁻¹ *ᵥ t)) :=
    ((continuous_id.matrix_mulVec continuous_const).tendsto _).comp hinv
  exact tendsto_finsetSum _ fun j _ => ((continuous_apply j).tendsto _ |>.comp hy).pow 2

omit H in
lemma Ysq_nonneg (t : Fin p → ℝ) (N : ℕ) : 0 ≤ Ysq K A t N := sum_nonneg fun _ _ => sq_nonneg _

/-- `u_t(k)² ≤ |y|² w(k)²` (`(eq:uw)`, first half). -/
lemma uW_sq_le_Wg (t : Fin p → ℝ) : ∀ᶠ N in atTop, ∀ k ∈ K N,
    uW (K N) (A N) t k ^ 2 ≤ Ysq K A t N * Wg K A g N k := by
  filter_upwards [H.eventually_good] with N ⟨hD, hH⟩ k hk
  refine (uW_sq_le hD hH t k).trans (mul_le_mul_of_nonneg_left ?_ (Ysq_nonneg t N))
  refine sum_le_sum fun j _ => div_le_div_of_nonneg_right ?_ (hD j).le
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (H.env_bound N k hk j) 2

/-- `η`-weighted envelope masses vanish (Lemma `lem:noconc`). -/
lemma tendsto_sum_eta_Wg {η : (Fin d → ℤ) → ℝ} (hη0 : ∀ k, 0 ≤ η k) (hη : Tendsto η cofinite (𝓝 0)) :
    Tendsto (fun N => ∑ k ∈ K N, η k * Wg K A g N k) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := H.env_mass
  refine noconc_eta_eventually K (Wg K A g) Wg_nonneg (B := ∑ _i : Fin p, B) ?_ η hη0 hη ?_
  · filter_upwards [hB, H.eventually_good] with N hN hgood
    have hD := hgood.1
    simp only [Wg]
    rw [sum_comm]
    refine sum_le_sum fun j _ => ?_
    rw [← sum_div, div_le_iff₀ (hD j)]
    exact hN j
  · intro F
    have : Tendsto (fun N => ∑ j, ∑ k ∈ F, g N j k ^ 2 / gramDiag (K N) (A N) j) atTop
        (𝓝 (∑ _j : Fin p, (0 : ℝ))) := tendsto_finsetSum _ fun j _ => H.env_finite F j
    rw [sum_const_zero] at this
    refine this.congr fun N => ?_
    simp only [Wg]
    rw [sum_comm]

/-- The boundary layers carry vanishing `w²`-mass. -/
lemma tendsto_layer_Wg (r : ℝ) :
    Tendsto (fun N => ∑ k ∈ bdryLayer a₀ (K N) r, Wg K A g N k) atTop (𝓝 0) := by
  have : Tendsto (fun N => ∑ j, (∑ k ∈ bdryLayer a₀ (K N) r, g N j k ^ 2) / gramDiag (K N) (A N) j)
      atTop (𝓝 (∑ _j : Fin p, (0 : ℝ))) := tendsto_finsetSum _ fun j _ => H.env_layer r j
  rw [sum_const_zero] at this
  refine this.congr fun N => ?_
  simp only [Wg]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by rw [sum_div]

/-- `∑_k u_t(k)² η(k) → 0` for `η → 0` at infinity (Lemma `lem:noconc` with the weights `u_t²`). -/
lemma tendsto_sum_uW_sq_eta (t : Fin p → ℝ) {η : (Fin d → ℤ) → ℝ} (hη0 : ∀ k, 0 ≤ η k)
    (hη : Tendsto η cofinite (𝓝 0)) :
    Tendsto (fun N => ∑ k ∈ K N, uW (K N) (A N) t k ^ 2 * η k) atTop (𝓝 0) := by
  obtain ⟨Ab, hAb⟩ := H.regressor_bdd
  have h := step2_factors_of_decay H.gram_posDef H.diag_tendsto H.normGram_tendsto hAb
    (fun _ k => η k) (fun _ _ _ => 0) (fun _ _ _ => le_rfl) η (fun _ => 0)
    (fun N k _ => (abs_of_nonneg (hη0 k)).le) (fun N k _ => by simp) hη tendsto_const_nhds t
  refine h.congr fun N => sum_congr rfl fun k _ => ?_
  simp [abs_of_nonneg (hη0 k)]

lemma tendsto_sum_uW_sq (t : Fin p → ℝ) :
    Tendsto (fun N => ∑ k ∈ K N, uW (K N) (A N) t k ^ 2) atTop (𝓝 (t ⬝ᵥ (G⁻¹ *ᵥ t))) :=
  tendsto_sum_uW_sq' H.gram_posDef H.diag_tendsto H.normGram_tendsto t

/-- **Step 2, item 2 (symmetrization)**: `∑_{k,ℓ} |r_{kℓ}|² (u_t(k) - u_t(ℓ))² → 0`. -/
theorem step2_symm (t : Fin p → ℝ) :
    Tendsto (fun N => ∑ k ∈ K N, ∑ l ∈ K N, rSq (S N) (w N) k l *
      (uW (K N) (A N) t k - uW (K N) (A N) t l) ^ 2) atTop (𝓝 0) := by
  have ha := H.a_pos
  obtain ⟨M, CR, hM, hR⟩ := H.loc_r
  obtain ⟨Cg, hCg⟩ := H.env_grad
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hMd2 : (d : ℝ) < M - 2 := by linarith
  have hMd : (d : ℝ) < M / 2 := by linarith
  set C := |CR|
  set L1 := latticeConst d a₀ (M - 2)
  set L2 := latticeConst d a₀ (M / 2)
  have hL1 : 0 ≤ L1 := tsum_nonneg fun _ => weight_nonneg _ _ (norm_nonneg _)
  have hL2 : 0 ≤ L2 := tsum_nonneg fun _ => weight_nonneg _ _ (norm_nonneg _)
  set η1 : (Fin d → ℤ) → ℝ := fun k => (1 + 1 * ‖latticePt d a₀ k‖) ^ (-(2 : ℝ))
  set η3 : (Fin d → ℤ) → ℝ := fun k => (1 + 1 / 3 * ‖latticePt d a₀ k‖) ^ (-(M / 2))
  have hη1 : Tendsto η1 cofinite (𝓝 0) := tendsto_weight_cofinite ha one_pos two_pos
  have hη3 : Tendsto η3 cofinite (𝓝 0) := tendsto_weight_cofinite ha (by norm_num) (by linarith)
  have hη10 : ∀ k, 0 ≤ η1 k := fun k => weight_nonneg _ _ (by positivity)
  have hη30 : ∀ k, 0 ≤ η3 k := fun k => weight_nonneg _ _ (by positivity)
  set T : ℕ → ℝ := fun N => C * Cg ^ 2 * L1 * (Ysq K A t N * ∑ k ∈ K N, η1 k * Wg K A g N k) +
    4 * C * L2 * ∑ k ∈ K N, uW (K N) (A N) t k ^ 2 * η3 k
  have hT : Tendsto T atTop (𝓝 0) := by
    have h1 := (H.tendsto_Ysq t).mul (H.tendsto_sum_eta_Wg hη10 hη1)
    have h2 := H.tendsto_sum_uW_sq_eta t hη30 hη3
    simpa using (h1.const_mul (C * Cg ^ 2 * L1)).add (h2.const_mul (4 * C * L2))
  refine squeeze_zero' (Eventually.of_forall fun N => sum_nonneg fun k _ => sum_nonneg fun l _ =>
    mul_nonneg (rSq_nonneg (H.posSemidef N) _ _ _) (sq_nonneg _)) ?_ hT
  filter_upwards [H.eventually_good] with N hgood
  obtain ⟨hD, hHN⟩ := hgood
  set u := uW (K N) (A N) t
  set Y := Ysq K A t N
  have hY : 0 ≤ Y := Ysq_nonneg t N
  -- the pointwise bound
  have hpt : ∀ k ∈ K N, ∀ l ∈ K N, rSq (S N) (w N) k l * (u k - u l) ^ 2 ≤
      C * Cg ^ 2 * Y * (1 + ‖latticePt d a₀ (k - l)‖) ^ (-(M - 2)) * η1 k * Wg K A g N k +
      2 * C * (1 + ‖latticePt d a₀ (k - l)‖) ^ (-(M / 2)) * η3 k * u k ^ 2 +
      2 * C * (1 + ‖latticePt d a₀ (l - k)‖) ^ (-(M / 2)) * η3 l * u l ^ 2 := by
    intro k hk l hl
    rw [← norm_latticePt_sub_comm a₀ k l]
    refine symm_pair_bound (rSq_nonneg (H.posSemidef N) _ _ _) (abs_nonneg _) (norm_nonneg _)
      (norm_nonneg _) (norm_nonneg _) ?_ (by linarith) ((hR N k hk l hl).trans ?_) hY (hη10 k)
      (Wg_nonneg N k) ?_
    · have := norm_sub_le (latticePt d a₀ k) (latticePt d a₀ (k - l))
      rwa [← latticePt_sub, sub_sub_cancel, latticePt_sub] at this
    · exact mul_le_mul_of_nonneg_right (le_abs_self _) (weight_nonneg _ _ (norm_nonneg _))
    · intro hnear
      refine (uW_sub_sq_le hD hHN t k l).trans (mul_le_mul_of_nonneg_left ?_ hY)
      simp only [Wg, Finset.mul_sum]
      refine sum_le_sum fun j _ => ?_
      have hgr := hCg N k hk l hl hnear j
      have he1 : η1 k = ((1 + ‖latticePt d a₀ k‖)⁻¹) ^ 2 := by
        simp only [η1, one_mul]
        rw [Real.rpow_neg (by positivity), inv_pow]; norm_num
      rw [he1, mul_div_assoc']
      refine div_le_div_of_nonneg_right ?_ (hD j).le
      rw [← sq_abs]
      calc |A N k j - A N l j| ^ 2 ≤ (Cg * ‖latticePt d a₀ (k - l)‖ * (1 + ‖latticePt d a₀ k‖)⁻¹ * g N j k) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hgr 2
        _ = _ := by ring
  -- summing
  have hrow1 : ∀ k, ∑ l ∈ K N, (1 + ‖latticePt d a₀ (k - l)‖) ^ (-(M - 2)) ≤ L1 := fun k =>
    row_sum_sub_le ha hMd2 _ k
  have hrow2 : ∀ k, ∑ l ∈ K N, (1 + ‖latticePt d a₀ (k - l)‖) ^ (-(M / 2)) ≤ L2 := fun k =>
    row_sum_sub_le ha hMd _ k
  calc ∑ k ∈ K N, ∑ l ∈ K N, rSq (S N) (w N) k l * (u k - u l) ^ 2
      ≤ ∑ k ∈ K N, ∑ l ∈ K N, (C * Cg ^ 2 * Y * (1 + ‖latticePt d a₀ (k - l)‖) ^ (-(M - 2)) * η1 k *
          Wg K A g N k + 2 * C * (1 + ‖latticePt d a₀ (k - l)‖) ^ (-(M / 2)) * η3 k * u k ^ 2 +
          2 * C * (1 + ‖latticePt d a₀ (l - k)‖) ^ (-(M / 2)) * η3 l * u l ^ 2) :=
        sum_le_sum fun k hk => sum_le_sum fun l hl => hpt k hk l hl
    _ = ∑ k ∈ K N, C * Cg ^ 2 * Y * η1 k * Wg K A g N k *
          ∑ l ∈ K N, (1 + ‖latticePt d a₀ (k - l)‖) ^ (-(M - 2)) +
        ∑ k ∈ K N, 2 * C * η3 k * u k ^ 2 * ∑ l ∈ K N, (1 + ‖latticePt d a₀ (k - l)‖) ^ (-(M / 2)) +
        ∑ l ∈ K N, 2 * C * η3 l * u l ^ 2 * ∑ k ∈ K N, (1 + ‖latticePt d a₀ (l - k)‖) ^ (-(M / 2)) := by
        simp only [sum_add_distrib, Finset.mul_sum]
        rw [sum_comm (s := K N) (t := K N) (f := fun k l =>
          2 * C * (1 + ‖latticePt d a₀ (l - k)‖) ^ (-(M / 2)) * η3 l * u l ^ 2)]
        congr 1; congr 1
        all_goals refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ k ∈ K N, C * Cg ^ 2 * Y * η1 k * Wg K A g N k * L1 +
        ∑ k ∈ K N, 2 * C * η3 k * u k ^ 2 * L2 + ∑ l ∈ K N, 2 * C * η3 l * u l ^ 2 * L2 := by
        refine add_le_add (add_le_add ?_ ?_) ?_
        · refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hrow1 k) ?_
          have := hη10 k; have := Wg_nonneg (K := K) (A := A) (g := g) N k; positivity
        · refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hrow2 k) ?_
          have := hη30 k; positivity
        · refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hrow2 k) ?_
          have := hη30 k; positivity
    _ = T N := by
        simp only [T, Finset.mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun k _ => by ring

/-- `∑_{k ∈ 𝒮_r} u_t(k)² ≤ |y|² ∑_{𝒮_r} w(k)²`, so boundary layers carry vanishing `u²`-mass. -/
lemma sum_layer_uW_sq_le (t : Fin p → ℝ) (r : ℝ) : ∀ᶠ N in atTop,
    ∑ k ∈ bdryLayer a₀ (K N) r, uW (K N) (A N) t k ^ 2 ≤
      Ysq K A t N * ∑ k ∈ bdryLayer a₀ (K N) r, Wg K A g N k := by
  filter_upwards [H.uW_sq_le_Wg t] with N hN
  rw [Finset.mul_sum]
  exact sum_le_sum fun k hk => hN k (bdryLayer_subset _ _ _ hk)

lemma kappa_nonneg : 0 ≤ κ := H.kappa_eq ▸ tsum_nonneg H.rho_nonneg

/-- **Step 2, item 3 (completing the lattice)**: `∑_k u_t(k)² |∑_{ℓ ∈ 𝒦_N} |r_{kℓ}|² - κ| → 0`. -/
theorem step2_complete (t : Fin p → ℝ) :
    Tendsto (fun N => ∑ k ∈ K N, uW (K N) (A N) t k ^ 2 *
      |∑ l ∈ K N, rSq (S N) (w N) k l - κ|) atTop (𝓝 0) := by
  classical
  have ha := H.a_pos
  obtain ⟨Ms, Cs, hMs, hCs⟩ := H.locstat
  set Lc := latticeConst d a₀ Ms
  have hLc : 0 ≤ Lc := tsum_nonneg fun _ => weight_nonneg _ _ (norm_nonneg _)
  set s := t ⬝ᵥ (G⁻¹ *ᵥ t)
  set η : (Fin d → ℤ) → ℝ := fun k => (1 + 1 * ‖latticePt d a₀ k‖) ^ (-(1 : ℝ))
  have hη : Tendsto η cofinite (𝓝 0) := tendsto_weight_cofinite ha one_pos one_pos
  have hη0 : ∀ k, 0 ≤ η k := fun k => weight_nonneg _ _ (by positivity)
  have hηe : ∀ k, η k = (1 + ‖latticePt d a₀ k‖)⁻¹ := fun k => by
    simp only [η, one_mul]; rw [Real.rpow_neg_one]
  have hκ := H.kappa_nonneg
  refine tendsto_zero_of_forall_bound (fun N => sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (abs_nonneg _))
    (fun r => rhoTail a₀ ρsq r * s) (by simpa using (tendsto_rhoTail (a := a₀) H.rho_nonneg H.rho_summable).mul_const s)
    fun r => ?_
  refine ⟨fun N => |Cs| * Lc * ∑ k ∈ K N, uW (K N) (A N) t k ^ 2 * η k +
    rhoTail a₀ ρsq r * ∑ k ∈ K N, uW (K N) (A N) t k ^ 2 +
    κ * (Ysq K A t N * ∑ k ∈ bdryLayer a₀ (K N) r, Wg K A g N k), ?_, ?_⟩
  · have h1 := (H.tendsto_sum_uW_sq_eta t hη0 hη).const_mul (|Cs| * Lc)
    have h2 := (H.tendsto_sum_uW_sq t).const_mul (rhoTail a₀ ρsq r)
    have h3 := ((H.tendsto_Ysq t).mul (H.tendsto_layer_Wg r)).const_mul κ
    simpa using (h1.add h2).add h3
  · filter_upwards [H.sum_layer_uW_sq_le t r] with N hlay
    set u := uW (K N) (A N) t
    set Lay := bdryLayer a₀ (K N) r
    have hpt : ∀ k ∈ K N, u k ^ 2 * |∑ l ∈ K N, rSq (S N) (w N) k l - κ| ≤
        |Cs| * Lc * (u k ^ 2 * η k) + rhoTail a₀ ρsq r * u k ^ 2 + κ * (if k ∈ Lay then u k ^ 2 else 0) := by
      intro k hk
      have hsplit : |∑ l ∈ K N, rSq (S N) (w N) k l - κ| ≤
          ∑ l ∈ K N, |rSq (S N) (w N) k l - ρsq (l - k)| + (κ - ∑ l ∈ K N, ρsq (l - k)) := by
        have e : ∑ l ∈ K N, rSq (S N) (w N) k l - κ =
            ∑ l ∈ K N, (rSq (S N) (w N) k l - ρsq (l - k)) - (κ - ∑ l ∈ K N, ρsq (l - k)) := by
          rw [sum_sub_distrib]; ring
        have hnn : 0 ≤ κ - ∑ l ∈ K N, ρsq (l - k) := H.kappa_eq ▸
          kappa_sub_sum_nonneg H.rho_nonneg H.rho_summable (K N) k
        rw [e]
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg hnn]
        exact add_le_add_left (abs_sum_le_sum_abs _ _) _
      have hloc : ∑ l ∈ K N, |rSq (S N) (w N) k l - ρsq (l - k)| ≤ |Cs| * Lc * η k := by
        calc ∑ l ∈ K N, |rSq (S N) (w N) k l - ρsq (l - k)|
            ≤ ∑ l ∈ K N, |Cs| * (1 + ‖latticePt d a₀ (k - l)‖) ^ (-Ms) * (1 + ‖latticePt d a₀ k‖)⁻¹ := by
              refine sum_le_sum fun l hl => (hCs N k hk l hl).trans ?_
              rw [norm_latticePt_sub_comm a₀ l k]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _)
                (weight_nonneg _ _ (norm_nonneg _))) (inv_nonneg.2 (by positivity))
          _ = |Cs| * (∑ l ∈ K N, (1 + ‖latticePt d a₀ (k - l)‖) ^ (-Ms)) * (1 + ‖latticePt d a₀ k‖)⁻¹ := by
              rw [Finset.mul_sum, Finset.sum_mul]
          _ ≤ |Cs| * Lc * (1 + ‖latticePt d a₀ k‖)⁻¹ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (row_sum_sub_le ha hMs _ k)
                (abs_nonneg _)) (inv_nonneg.2 (by positivity))
          _ = |Cs| * Lc * η k := by rw [hηe]
      have htail : κ - ∑ l ∈ K N, ρsq (l - k) ≤ rhoTail a₀ ρsq r + κ * (if k ∈ Lay then 1 else 0) := by
        by_cases hkL : k ∈ Lay
        · simp only [hkL, ite_true, mul_one]
          have := H.kappa_eq ▸ kappa_sub_sum_le H.rho_nonneg (K N) k
          linarith [rhoTail_nonneg (a := a₀) H.rho_nonneg r]
        · simp only [hkL, ite_false, mul_zero, add_zero]
          exact H.kappa_eq ▸ kappa_sub_sum_le_tail H.rho_nonneg H.rho_summable (K N) k
            fun m hm => add_mem_of_not_mem_bdryLayer hk hkL hm
      calc u k ^ 2 * |∑ l ∈ K N, rSq (S N) (w N) k l - κ|
          ≤ u k ^ 2 * (|Cs| * Lc * η k + (rhoTail a₀ ρsq r + κ * (if k ∈ Lay then 1 else 0))) :=
            mul_le_mul_of_nonneg_left (hsplit.trans (add_le_add hloc htail)) (sq_nonneg _)
        _ = _ := by split_ifs <;> ring
    calc ∑ k ∈ K N, u k ^ 2 * |∑ l ∈ K N, rSq (S N) (w N) k l - κ|
        ≤ ∑ k ∈ K N, (|Cs| * Lc * (u k ^ 2 * η k) + rhoTail a₀ ρsq r * u k ^ 2 +
            κ * (if k ∈ Lay then u k ^ 2 else 0)) := sum_le_sum hpt
      _ = |Cs| * Lc * ∑ k ∈ K N, u k ^ 2 * η k + rhoTail a₀ ρsq r * ∑ k ∈ K N, u k ^ 2 +
            κ * ∑ k ∈ Lay, u k ^ 2 := by
          rw [sum_add_distrib, sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
            sum_ite_mem, inter_eq_right.2 (bdryLayer_subset _ _ _)]
      _ ≤ _ := by gcongr

/-- **Step 2, item 4 (conjugate terms)**: `∑_{k,ℓ} |u_t(k)||u_t(ℓ)| |p_{kℓ}|² → 0`. -/
theorem step2_conj (t : Fin p → ℝ) :
    Tendsto (fun N => ∑ k ∈ K N, ∑ l ∈ K N, |uW (K N) (A N) t k| *
      |uW (K N) (A N) t l| * pSq (S N) (w N) k l) atTop (𝓝 0) := by
  classical
  have ha := H.a_pos
  obtain ⟨Mp, Cp, hMp, hCp⟩ := H.loc_p
  rcases Nat.eq_zero_or_pos d with hd | hd
  · have hK : ∀ N, K N = ∅ := fun N => eq_empty_of_forall_notMem fun k hk => by
      obtain ⟨i, -, -⟩ := H.K_lexPos N k hk
      exact (Fin.cast hd i).elim0
    simp only [hK, sum_empty]
    exact tendsto_const_nhds
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hMd : (d : ℝ) < Mp / 2 := by linarith
  set Lc := latticeConst d a₀ (Mp / 2)
  have hLc : 0 ≤ Lc := tsum_nonneg fun _ => weight_nonneg _ _ (norm_nonneg _)
  set C := |Cp|
  set s := t ⬝ᵥ (G⁻¹ *ᵥ t)
  have hq : Tendsto (fun q : ℕ => (1 + a₀ * (q : ℝ)) ^ (-(Mp / 2))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun q : ℕ => 1 + a₀ * (q : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop ha)
    exact (tendsto_rpow_neg_atTop (by linarith)).comp h1
  refine tendsto_zero_of_forall_bound (fun N => sum_nonneg fun k _ => sum_nonneg fun l _ =>
      mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (pSq_nonneg (H.posSemidef N) _ _ _))
    (fun q => C * Lc * ((1 + a₀ * (q : ℝ)) ^ (-(Mp / 2)) * s)) (by simpa using (hq.mul_const s).const_mul (C * Lc))
    fun q => ?_
  refine ⟨fun N => C * Lc * ((1 + a₀ * (q : ℝ)) ^ (-(Mp / 2)) * ∑ k ∈ K N, uW (K N) (A N) t k ^ 2 +
    Ysq K A t N * ∑ k ∈ bdryLayer a₀ (K N) (a₀ * q), Wg K A g N k), ?_, ?_⟩
  · have h1 := (H.tendsto_sum_uW_sq t).const_mul ((1 + a₀ * (q : ℝ)) ^ (-(Mp / 2)))
    have h2 := (H.tendsto_Ysq t).mul (H.tendsto_layer_Wg (a₀ * q))
    simpa using (h1.add h2).const_mul (C * Lc)
  filter_upwards [H.sum_layer_uW_sq_le t (a₀ * q)] with N hlay
  set u := uW (K N) (A N) t
  set Lay := bdryLayer a₀ (K N) (a₀ * q)
  set Q : (Fin d → ℤ) → ℝ := fun m => (1 + ‖latticePt d a₀ m‖) ^ (-Mp)
  have hQ0 : ∀ m, 0 ≤ Q m := fun m => weight_nonneg _ _ (norm_nonneg _)
  -- pointwise: `|u_k||u_ℓ| P ≤ C/2 (u_k² Q(k+ℓ) + u_ℓ² Q(ℓ+k))`
  have hpt : ∀ k ∈ K N, ∀ l ∈ K N, |u k| * |u l| * pSq (S N) (w N) k l ≤
      C / 2 * (u k ^ 2 * Q (k + l)) + C / 2 * (u l ^ 2 * Q (l + k)) := by
    intro k hk l hl
    have h1 : pSq (S N) (w N) k l ≤ C * Q (k + l) :=
      (hCp N k hk l hl).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (hQ0 _))
    have h2 : |u k| * |u l| ≤ (u k ^ 2 + u l ^ 2) / 2 := by
      nlinarith [sq_nonneg (|u k| - |u l|), sq_abs (u k), sq_abs (u l)]
    rw [add_comm l k]
    calc |u k| * |u l| * pSq (S N) (w N) k l ≤ (u k ^ 2 + u l ^ 2) / 2 * (C * Q (k + l)) :=
          mul_le_mul h2 h1 (pSq_nonneg (H.posSemidef N) _ _ _) (by positivity)
      _ = _ := by ring
  -- row sums: `∑_ℓ Q(k+ℓ) ≤ Lc ((1 + a₀q)^{-Mp/2} + 1_{k ∈ 𝒮})`
  have hrow : ∀ k ∈ K N, ∑ l ∈ K N, Q (k + l) ≤
      Lc * ((1 + a₀ * (q : ℝ)) ^ (-(Mp / 2)) + if k ∈ Lay then 1 else 0) := by
    intro k hk
    set c0 : ℝ := a₀ * (k ⟨0, hd⟩ : ℝ)
    have hc0 : 0 ≤ c0 := mul_nonneg ha.le (by exact_mod_cast lexPos_zero_coord_nonneg hd (H.K_lexPos N k hk))
    have h1 : ∑ l ∈ K N, Q (k + l) ≤ (1 + c0) ^ (-(Mp / 2)) * Lc := by
      calc ∑ l ∈ K N, Q (k + l) ≤ ∑ l ∈ K N, (1 + c0) ^ (-(Mp / 2)) *
            (1 + ‖latticePt d a₀ (k + l)‖) ^ (-(Mp / 2)) := by
            refine sum_le_sum fun l hl => ?_
            simp only [Q]
            rw [weight_half _ _ (norm_nonneg _)]
            exact mul_le_mul_of_nonneg_right (weight_anti hc0
              (coord_le_norm_add ha hd (H.K_lexPos N k hk) (H.K_lexPos N l hl)) (by linarith))
              (weight_nonneg _ _ (norm_nonneg _))
        _ = (1 + c0) ^ (-(Mp / 2)) * ∑ l ∈ K N, (1 + ‖latticePt d a₀ (k + l)‖) ^ (-(Mp / 2)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (1 + c0) ^ (-(Mp / 2)) * Lc :=
            mul_le_mul_of_nonneg_left (row_sum_add_le ha hMd _ k) (weight_nonneg _ _ hc0)
    refine h1.trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ hLc
    by_cases hkq : (k ⟨0, hd⟩ : ℤ) < q
    · have hkL : k ∈ Lay := mem_bdryLayer_of_coord ha hd (H.K_lexPos N) hk hkq
      simp only [hkL, ite_true]
      have : (1 + c0) ^ (-(Mp / 2)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
      linarith [weight_nonneg (a₀ * (q : ℝ)) (-(Mp / 2)) (by positivity)]
    · have hle : a₀ * (q : ℝ) ≤ c0 := by
        refine mul_le_mul_of_nonneg_left ?_ ha.le
        exact_mod_cast not_lt.1 hkq
      have := weight_anti (M := Mp / 2) (by positivity) hle (by linarith)
      split_ifs <;> linarith
  calc ∑ k ∈ K N, ∑ l ∈ K N, |u k| * |u l| * pSq (S N) (w N) k l
      ≤ ∑ k ∈ K N, ∑ l ∈ K N, (C / 2 * (u k ^ 2 * Q (k + l)) + C / 2 * (u l ^ 2 * Q (l + k))) :=
        sum_le_sum fun k hk => sum_le_sum fun l hl => hpt k hk l hl
    _ = C * ∑ k ∈ K N, u k ^ 2 * ∑ l ∈ K N, Q (k + l) := by
        simp only [sum_add_distrib]
        rw [sum_comm (s := K N) (t := K N) (f := fun k l => C / 2 * (u l ^ 2 * Q (l + k)))]
        simp only [Finset.mul_sum]
        rw [← sum_add_distrib]
        refine sum_congr rfl fun k _ => ?_
        rw [← sum_add_distrib]
        refine sum_congr rfl fun l _ => by ring
    _ ≤ C * ∑ k ∈ K N, u k ^ 2 * (Lc * ((1 + a₀ * (q : ℝ)) ^ (-(Mp / 2)) + if k ∈ Lay then 1 else 0)) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hrow k hk) (sq_nonneg _))
          (abs_nonneg _)
    _ = C * Lc * ((1 + a₀ * (q : ℝ)) ^ (-(Mp / 2)) * ∑ k ∈ K N, u k ^ 2 + ∑ k ∈ Lay, u k ^ 2) := by
        have e : ∀ k, u k ^ 2 * (Lc * ((1 + a₀ * (q : ℝ)) ^ (-(Mp / 2)) + if k ∈ Lay then 1 else 0)) =
            Lc * ((1 + a₀ * (q : ℝ)) ^ (-(Mp / 2)) * u k ^ 2 + if k ∈ Lay then u k ^ 2 else 0) := fun k => by
          split_ifs <;> ring
        simp_rw [e]
        rw [← Finset.mul_sum, sum_add_distrib, ← Finset.mul_sum, sum_ite_mem,
          inter_eq_right.2 (bdryLayer_subset _ _ _)]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_right hlay _) (mul_nonneg (abs_nonneg _) hLc)

omit H in
/-- `√(|r|²) = |Σ|/√(v v)`. -/
lemma sqrt_rSq {S : Matrix (Fin m) (Fin m) ℝ} {w : (Fin d → ℤ) → Fin m → ℂ} (k l : Fin d → ℤ) :
    ‖coefCov S (w k) (w l)‖ / √(coefVar S w k * coefVar S w l) = √(rSq S w k l) := by
  rw [rSq, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

omit H in
lemma sqrt_pSq {S : Matrix (Fin m) (Fin m) ℝ} {w : (Fin d → ℤ) → Fin m → ℂ} (k l : Fin d → ℤ) :
    ‖coefPCov S (w k) (w l)‖ / √(coefVar S w k * coefVar S w l) = √(pSq S w k l) := by
  rw [pSq, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

omit H in
lemma sqrt_le_weight {R C x M : ℝ} (hx : 0 ≤ x) (hR : R ≤ C * (1 + x) ^ (-M)) :
    √R ≤ √|C| * (1 + x) ^ (-(M / 2)) := by
  have h1 : R ≤ |C| * (1 + x) ^ (-M) :=
    hR.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (weight_nonneg _ _ hx))
  refine (Real.sqrt_le_sqrt h1).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (abs_nonneg _), Real.sqrt_eq_rpow ((1 + x) ^ (-M)), ← Real.rpow_mul (by linarith)]
  ring_nf

/-- **Lemma `lem:loc` + Schur test**: bounded normalized row sums `∑_ℓ (|r_{kℓ}| + |p_{kℓ}|) ≤ ρ`. -/
theorem loc_rowSum : ∃ ρ, ∀ N, ∀ k ∈ K N, locRowSum (S N) (w N) (K N) k ≤ ρ := by
  have ha := H.a_pos
  obtain ⟨M, CR, hM, hR⟩ := H.loc_r
  obtain ⟨Mp, Cp, hMp, hCp⟩ := H.loc_p
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  refine ⟨√|CR| * latticeConst d a₀ (M / 2) + √|Cp| * latticeConst d a₀ (Mp / 2), fun N k hk => ?_⟩
  unfold locRowSum
  simp_rw [add_div]
  rw [sum_add_distrib]
  refine add_le_add ?_ ?_
  · simp_rw [sqrt_rSq]
    calc ∑ l ∈ K N, √(rSq (S N) (w N) k l) ≤ ∑ l ∈ K N, √|CR| * (1 + ‖latticePt d a₀ (k - l)‖) ^ (-(M / 2)) :=
          sum_le_sum fun l hl => sqrt_le_weight (norm_nonneg _) (hR N k hk l hl)
      _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (row_sum_sub_le ha (by linarith) _ k) (Real.sqrt_nonneg _)
  · simp_rw [sqrt_pSq]
    calc ∑ l ∈ K N, √(pSq (S N) (w N) k l) ≤ ∑ l ∈ K N, √|Cp| * (1 + ‖latticePt d a₀ (k + l)‖) ^ (-(Mp / 2)) :=
          sum_le_sum fun l hl => sqrt_le_weight (norm_nonneg _) (hCp N k hk l hl)
      _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (row_sum_add_le ha (by linarith) _ k) (Real.sqrt_nonneg _)

/-- **Lemma `lem:loc`**: `sup_k ∑_ℓ (|r_{kℓ}|² + |p_{kℓ}|²) ≤ C`. -/
theorem loc_sqRowSum : ∃ CW, ∀ N, ∀ k ∈ K N, ∑ l ∈ K N, (rSq (S N) (w N) k l + pSq (S N) (w N) k l) ≤ CW := by
  have ha := H.a_pos
  obtain ⟨M, CR, hM, hR⟩ := H.loc_r
  obtain ⟨Mp, Cp, hMp, hCp⟩ := H.loc_p
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  refine ⟨|CR| * latticeConst d a₀ M + |Cp| * latticeConst d a₀ Mp, fun N k hk => ?_⟩
  rw [sum_add_distrib]
  refine add_le_add ?_ ?_
  · calc ∑ l ∈ K N, rSq (S N) (w N) k l ≤ ∑ l ∈ K N, |CR| * (1 + ‖latticePt d a₀ (k - l)‖) ^ (-M) :=
          sum_le_sum fun l hl => (hR N k hk l hl).trans
            (mul_le_mul_of_nonneg_right (le_abs_self _) (weight_nonneg _ _ (norm_nonneg _)))
      _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (row_sum_sub_le ha (by linarith) _ k) (abs_nonneg _)
  · calc ∑ l ∈ K N, pSq (S N) (w N) k l ≤ ∑ l ∈ K N, |Cp| * (1 + ‖latticePt d a₀ (k + l)‖) ^ (-Mp) :=
          sum_le_sum fun l hl => (hCp N k hk l hl).trans
            (mul_le_mul_of_nonneg_right (le_abs_self _) (weight_nonneg _ _ (norm_nonneg _)))
      _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (row_sum_add_le ha (by linarith) _ k) (abs_nonneg _)

omit H in
/-- A finite lattice sum of a nonnegative summable function, reindexed injectively, is below the full sum. -/
lemma sum_reindex_le_tsum {F : (Fin d → ℤ) → ℝ} (hF0 : ∀ m, 0 ≤ F m) (hF : Summable F) (s : Finset (Fin d → ℤ))
    (φ : (Fin d → ℤ) → (Fin d → ℤ)) (hφ : Function.Injective φ) : ∑ l ∈ s, F (φ l) ≤ ∑' m, F m := by
  rw [← sum_image (f := F) (fun x _ y _ h => hφ h)]
  exact hF.sum_le_tsum _ fun m _ => hF0 m

omit H in
/-- **The localized average of `|ε|` decays** (Step 2, item 1): if `|ε_N(ℓ)| ≤ η₁(ℓ) → 0`, then
`∑_ℓ (|r_{kℓ}|² + |p_{kℓ}|²)|ε_N(ℓ)| ≤ η₂(k) → 0` ("the weights concentrate on `|ℓ ∓ k| = O(1)`"). -/
theorem loc_eps_decay_of (H : LatticeStep2 a₀ S K w A G ρsq κ g) (ε : ℕ → (Fin d → ℤ) → ℝ)
    {η₁ : (Fin d → ℤ) → ℝ} (hη₁ : Tendsto η₁ cofinite (𝓝 0)) (hε : ∀ N, ∀ l ∈ K N, |ε N l| ≤ η₁ l) :
    ∃ η₂ : (Fin d → ℤ) → ℝ, Tendsto η₂ cofinite (𝓝 0) ∧ ∀ N, ∀ k ∈ K N,
      ∑ l ∈ K N, (rSq (S N) (w N) k l + pSq (S N) (w N) k l) * |ε N l| ≤ η₂ k := by
  have ha := H.a_pos
  obtain ⟨M, CR, hM, hR⟩ := H.loc_r
  obtain ⟨Mp, Cp, hMp, hCp⟩ := H.loc_p
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  obtain ⟨Mη, hMη0, hMη⟩ := exists_abs_le_of_tendsto_cofinite hη₁
  set W1 : (Fin d → ℤ) → ℝ := fun m => (1 + ‖latticePt d a₀ m‖) ^ (-M)
  set W2 : (Fin d → ℤ) → ℝ := fun m => (1 + ‖latticePt d a₀ m‖) ^ (-Mp)
  have hW1 : Summable W1 := summable_one_add_norm_lattice ha (by linarith)
  have hW2 : Summable W2 := summable_one_add_norm_lattice ha (by linarith)
  have hW10 : ∀ m, 0 ≤ W1 m := fun m => weight_nonneg _ _ (norm_nonneg _)
  have hW20 : ∀ m, 0 ≤ W2 m := fun m => weight_nonneg _ _ (norm_nonneg _)
  set F1 : (Fin d → ℤ) → (Fin d → ℤ) → ℝ := fun k m => W1 m * |η₁ (k + m)|
  set F2 : (Fin d → ℤ) → (Fin d → ℤ) → ℝ := fun k m => W2 m * |η₁ (m - k)|
  have hF1s : ∀ k, Summable (F1 k) := fun k =>
    Summable.of_nonneg_of_le (fun m => mul_nonneg (hW10 m) (abs_nonneg _))
      (fun m => mul_le_mul_of_nonneg_left (by simpa using hMη (k + m)) (hW10 m)) (hW1.mul_right Mη)
  have hF2s : ∀ k, Summable (F2 k) := fun k =>
    Summable.of_nonneg_of_le (fun m => mul_nonneg (hW20 m) (abs_nonneg _))
      (fun m => mul_le_mul_of_nonneg_left (by simpa using hMη (m - k)) (hW20 m)) (hW2.mul_right Mη)
  refine ⟨fun k => |CR| * ∑' m, F1 k m + |Cp| * ∑' m, F2 k m, ?_, fun N k hk => ?_⟩
  · have hlim : ∀ (F : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (W : (Fin d → ℤ) → ℝ) (φ : (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ)),
        Summable W → (∀ m, 0 ≤ W m) → (∀ m, Function.Injective fun k => φ k m) →
        (F = fun k m => W m * |η₁ (φ k m)|) → Tendsto (fun k => ∑' m, F k m) cofinite (𝓝 0) := by
      intro F W φ hW hW0 hinj hF
      subst hF
      have h := tendsto_tsum_of_dominated_convergence (𝓕 := cofinite)
        (f := fun k m => W m * |η₁ (φ k m)|) (g := fun _ => 0) (bound := fun m => W m * Mη)
        (hW.mul_right Mη) (fun m => ?_) (Eventually.of_forall fun k m => ?_)
      · simpa using h
      · have := (hη₁.comp (hinj m).tendsto_cofinite).abs.const_mul (W m)
        simpa using this
      · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hW0 m) (abs_nonneg _))]
        exact mul_le_mul_of_nonneg_left (by simpa using hMη (φ k m)) (hW0 m)
    have h1 := hlim F1 W1 (fun k m => k + m) hW1 hW10 (fun m => add_left_injective m) rfl
    have h2 := hlim F2 W2 (fun k m => m - k) hW2 hW20 (fun m => sub_right_injective) rfl
    simpa using (h1.const_mul |CR|).add (h2.const_mul |Cp|)
  · rw [Finset.sum_congr rfl fun l _ => add_mul _ _ _, sum_add_distrib]
    refine add_le_add ?_ ?_
    · calc ∑ l ∈ K N, rSq (S N) (w N) k l * |ε N l| ≤ ∑ l ∈ K N, |CR| * F1 k (l - k) := by
            refine sum_le_sum fun l hl => ?_
            simp only [F1, W1, add_sub_cancel]
            rw [← norm_latticePt_sub_comm, ← mul_assoc]
            exact mul_le_mul ((hR N k hk l hl).trans (mul_le_mul_of_nonneg_right (le_abs_self _)
              (weight_nonneg _ _ (norm_nonneg _)))) ((hε N l hl).trans (le_abs_self _)) (abs_nonneg _)
              (mul_nonneg (abs_nonneg _) (weight_nonneg _ _ (norm_nonneg _)))
        _ ≤ |CR| * ∑' m, F1 k m := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (sum_reindex_le_tsum (fun m => mul_nonneg (hW10 m)
              (abs_nonneg _)) (hF1s k) _ _ sub_left_injective) (abs_nonneg _)
    · calc ∑ l ∈ K N, pSq (S N) (w N) k l * |ε N l| ≤ ∑ l ∈ K N, |Cp| * F2 k (k + l) := by
            refine sum_le_sum fun l hl => ?_
            simp only [F2, W2, add_sub_cancel_left]
            rw [← mul_assoc]
            exact mul_le_mul ((hCp N k hk l hl).trans (mul_le_mul_of_nonneg_right (le_abs_self _)
              (weight_nonneg _ _ (norm_nonneg _)))) ((hε N l hl).trans (le_abs_self _)) (abs_nonneg _)
              (mul_nonneg (abs_nonneg _) (weight_nonneg _ _ (norm_nonneg _)))
        _ ≤ |Cp| * ∑' m, F2 k m := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (sum_reindex_le_tsum (fun m => mul_nonneg (hW20 m)
              (abs_nonneg _)) (hF2s k) _ _ (add_right_injective k)) (abs_nonneg _)

/-- **Step 2, item 1 (the factors `1 + ε`)** from `|ε_N(k)| ≤ η₁(k) → 0`. -/
theorem step2_factors (ε : ℕ → (Fin d → ℤ) → ℝ) {η₁ : (Fin d → ℤ) → ℝ} (hη₁ : Tendsto η₁ cofinite (𝓝 0))
    (hε : ∀ N, ∀ l ∈ K N, |ε N l| ≤ η₁ l) (t : Fin p → ℝ) :
    Tendsto (fun N => ∑ k ∈ K N, uW (K N) (A N) t k ^ 2 *
      (|ε N k| + ∑ l ∈ K N, (rSq (S N) (w N) k l + pSq (S N) (w N) k l) * |ε N l|)) atTop (𝓝 0) := by
  obtain ⟨Ab, hAb⟩ := H.regressor_bdd
  obtain ⟨η₂, hη₂, hloc⟩ := loc_eps_decay_of H ε hη₁ hε
  exact step2_factors_of_decay H.gram_posDef H.diag_tendsto H.normGram_tendsto hAb ε
    (fun N k l => rSq (S N) (w N) k l + pSq (S N) (w N) k l)
    (fun N k l => add_nonneg (rSq_nonneg (H.posSemidef N) _ k l) (pSq_nonneg (H.posSemidef N) _ k l))
    η₁ η₂ hε hloc hη₁ hη₂ t

/-- **`LatticeStep2` and the remaining pointwise inputs give `PgramInputs`.** -/
theorem toPgramInputs {B0 : ℕ → (Fin d → ℤ) → ℝ} {μ : Fin p → ℝ} {μ0 : ℝ} (hμ0 : μ0 ≠ 0)
    (hB0 : ∀ N, ∀ k ∈ K N, B0 N k ≠ 0)
    (hrem : ∃ η : (Fin d → ℤ) → ℝ, (Summable fun k => η k ^ 2) ∧
      ∀ N, ∀ k ∈ K N, |coefVar (S N) (w N) k / B0 N k - A N k ⬝ᵥ μ| ≤ η k)
    {η₁ : (Fin d → ℤ) → ℝ} (hη₁ : Tendsto η₁ cofinite (𝓝 0))
    (hε : ∀ N, ∀ k ∈ K N, |epsC (S N) (w N) (B0 N) μ0 k| ≤ η₁ k) :
    PgramInputs S K w A B0 μ μ0 κ G where
  posSemidef := H.posSemidef
  mu0_ne := hμ0
  kappa_nonneg := H.kappa_nonneg
  gram_posDef := H.gram_posDef
  diag_tendsto := H.diag_tendsto
  normGram_tendsto := H.normGram_tendsto
  regressor_bdd := H.regressor_bdd
  B0_ne := hB0
  var_pos := H.var_pos
  remainder := hrem
  eps_bdd := by
    obtain ⟨M, hM0, hM⟩ := exists_abs_le_of_tendsto_cofinite hη₁
    exact ⟨M, hM0, fun N k hk => (hε N k hk).trans ((le_abs_self _).trans (hM k))⟩
  loc_rowSum := H.loc_rowSum
  loc_sqRowSum := H.loc_sqRowSum
  step2_factors := H.step2_factors _ hη₁ hε
  step2_symm := H.step2_symm
  step2_complete := H.step2_complete
  step2_conj := H.step2_conj

end LatticeStep2

end Microergodic
