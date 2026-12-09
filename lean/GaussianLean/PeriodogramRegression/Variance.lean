import Mathlib

/-!
# Step 2 of the proof of `thm:clt` in abstract form: the variance limit

With weights `u_N(k)` on finite frequency sets `𝒦_N`, factors `ε_N(k)` (`v_k/(μ₀B₀(k)) = 1 + ε_k`, (C2)) and the
squared normalized (pseudo-)covariances `R_{kℓ} = |r_{kℓ}|²`, `P_{kℓ} = |p_{kℓ}|²` (both symmetric, nonnegative),
the paper writes the variance as `V_N = μ₀² ∑_{k,ℓ} u_k u_ℓ (1+ε_k)(1+ε_ℓ)(R_{kℓ} + P_{kℓ})` and shows
`V_N/μ₀² - κ_χ ∑_k u_k² → 0` in four items. `variance_limit` proves the conclusion from exactly the four bounds
the paper establishes in those items:

1. (factors) `∑_k u_k² (|ε_k| + ∑_ℓ (R+P)_{kℓ} |ε_ℓ|) → 0`, with `|ε_k| ≤ E` and `∑_ℓ (R+P)_{kℓ} ≤ C_W`;
2. (symmetrization) `∑_{k,ℓ} R_{kℓ} (u_k - u_ℓ)² → 0`;
3. (completing the lattice) `∑_k u_k² |∑_{ℓ ∈ 𝒦_N} R_{kℓ} - κ| → 0`;
4. (conjugate terms) `∑_{k,ℓ} |u_k||u_ℓ| P_{kℓ} → 0`;

together with `∑_k u_k² → s` (`= tᵀG⁻¹t`). Conclusion: `∑_{k,ℓ} u_k u_ℓ (1+ε_k)(1+ε_ℓ)(R+P)_{kℓ} → κ s`.
-/

open Filter Topology Finset

namespace GaussianLean

variable {ι : Type*}

/-- Symmetrization identity over a finite set (Step 2, item 2). -/
lemma symmetrization_finset (K : Finset ι) (u : ι → ℝ) (r : ι → ι → ℝ) (hr : ∀ k l, r k l = r l k) :
    ∑ k ∈ K, ∑ l ∈ K, u k * u l * r k l =
      ∑ k ∈ K, u k ^ 2 * ∑ l ∈ K, r k l - (1 / 2) * ∑ k ∈ K, ∑ l ∈ K, r k l * (u k - u l) ^ 2 := by
  have h1 : ∑ k ∈ K, ∑ l ∈ K, r k l * u l ^ 2 = ∑ k ∈ K, ∑ l ∈ K, r k l * u k ^ 2 := by
    rw [Finset.sum_comm]; simp_rw [hr]
  have h2 : ∑ k ∈ K, ∑ l ∈ K, r k l * (u k - u l) ^ 2 =
      ∑ k ∈ K, ∑ l ∈ K, r k l * u k ^ 2 + ∑ k ∈ K, ∑ l ∈ K, r k l * u l ^ 2 -
        2 * ∑ k ∈ K, ∑ l ∈ K, u k * u l * r k l := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  have h3 : ∑ k ∈ K, u k ^ 2 * ∑ l ∈ K, r k l = ∑ k ∈ K, ∑ l ∈ K, r k l * u k ^ 2 := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => mul_comm _ _
  rw [h2, h1, h3]; ring

/-- The factor step (Step 2, item 1): replacing `(1+ε_k)(1+ε_ℓ)` by `1` costs at most
`(1+E) max(C_W,1) ∑_k u_k² (|ε_k| + ∑_ℓ W_{kℓ} |ε_ℓ|)`. -/
lemma factor_step_le (K : Finset ι) (u ε : ι → ℝ) (W : ι → ι → ℝ) (hW0 : ∀ k l, 0 ≤ W k l)
    (hWs : ∀ k l, W k l = W l k) {CW E : ℝ} (hE0 : 0 ≤ E) (hW : ∀ k ∈ K, ∑ l ∈ K, W k l ≤ CW)
    (hE : ∀ k ∈ K, |ε k| ≤ E) :
    |∑ k ∈ K, ∑ l ∈ K, u k * u l * (1 + ε k) * (1 + ε l) * W k l - ∑ k ∈ K, ∑ l ∈ K, u k * u l * W k l|
      ≤ (1 + E) * max CW 1 * ∑ k ∈ K, u k ^ 2 * (|ε k| + ∑ l ∈ K, W k l * |ε l|) := by
  set α : ι → ℝ := fun k => |ε k|
  have hpt : ∀ k ∈ K, ∀ l ∈ K, |u k * u l * (1 + ε k) * (1 + ε l) * W k l - u k * u l * W k l| ≤
      (1 + E) / 2 * ((u k ^ 2 + u l ^ 2) * (α k + α l) * W k l) := by
    intro k hk l hl
    have he : |(1 + ε k) * (1 + ε l) - 1| ≤ (1 + E) * (α k + α l) := by
      have : (1 + ε k) * (1 + ε l) - 1 = ε k + ε l * (1 + ε k) := by ring
      rw [this]
      calc |ε k + ε l * (1 + ε k)| ≤ |ε k| + |ε l| * |1 + ε k| := by
            rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ |ε k| + |ε l| * (1 + E) := by
            gcongr
            calc |1 + ε k| ≤ |1| + |ε k| := abs_add_le _ _
              _ ≤ 1 + E := by rw [abs_one]; linarith [hE k hk]
        _ ≤ (1 + E) * (α k + α l) := by
            simp only [α]; nlinarith [abs_nonneg (ε k), abs_nonneg (ε l)]
    have huu : |u k * u l| ≤ (u k ^ 2 + u l ^ 2) / 2 := by
      rw [abs_mul]; nlinarith [sq_nonneg (|u k| - |u l|), sq_abs (u k), sq_abs (u l)]
    have : u k * u l * (1 + ε k) * (1 + ε l) * W k l - u k * u l * W k l =
        (u k * u l) * ((1 + ε k) * (1 + ε l) - 1) * W k l := by ring
    rw [this, abs_mul, abs_mul, abs_of_nonneg (hW0 k l)]
    have hα : 0 ≤ α k + α l := add_nonneg (abs_nonneg _) (abs_nonneg _)
    calc |u k * u l| * |(1 + ε k) * (1 + ε l) - 1| * W k l
        ≤ ((u k ^ 2 + u l ^ 2) / 2) * ((1 + E) * (α k + α l)) * W k l := by
          gcongr
          · exact hW0 k l
      _ = (1 + E) / 2 * ((u k ^ 2 + u l ^ 2) * (α k + α l) * W k l) := by ring
  have hsym : ∑ k ∈ K, ∑ l ∈ K, (u k ^ 2 + u l ^ 2) * (α k + α l) * W k l =
      2 * ∑ k ∈ K, u k ^ 2 * (α k * ∑ l ∈ K, W k l + ∑ l ∈ K, W k l * α l) := by
    have hs : ∑ k ∈ K, ∑ l ∈ K, u l ^ 2 * (α k + α l) * W k l =
        ∑ k ∈ K, ∑ l ∈ K, u k ^ 2 * (α k + α l) * W k l := by
      rw [Finset.sum_comm]
      refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
      rw [hWs]; ring
    have hsplit : ∑ k ∈ K, ∑ l ∈ K, (u k ^ 2 + u l ^ 2) * (α k + α l) * W k l =
        ∑ k ∈ K, ∑ l ∈ K, u k ^ 2 * (α k + α l) * W k l +
          ∑ k ∈ K, ∑ l ∈ K, u l ^ 2 * (α k + α l) * W k l := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun l _ => ?_
      ring
    rw [hsplit, hs, ← two_mul]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [mul_sum, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    ring
  have hM : 0 ≤ max CW 1 := le_trans zero_le_one (le_max_right _ _)
  calc |∑ k ∈ K, ∑ l ∈ K, u k * u l * (1 + ε k) * (1 + ε l) * W k l -
        ∑ k ∈ K, ∑ l ∈ K, u k * u l * W k l|
      = |∑ k ∈ K, ∑ l ∈ K, (u k * u l * (1 + ε k) * (1 + ε l) * W k l - u k * u l * W k l)| := by
        simp only [sum_sub_distrib]
    _ ≤ ∑ k ∈ K, ∑ l ∈ K, |u k * u l * (1 + ε k) * (1 + ε l) * W k l - u k * u l * W k l| := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
        exact abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ K, ∑ l ∈ K, (1 + E) / 2 * ((u k ^ 2 + u l ^ 2) * (α k + α l) * W k l) :=
        sum_le_sum fun k hk => sum_le_sum fun l hl => hpt k hk l hl
    _ = (1 + E) / 2 * (2 * ∑ k ∈ K, u k ^ 2 * (α k * ∑ l ∈ K, W k l + ∑ l ∈ K, W k l * α l)) := by
        rw [← hsym, mul_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [mul_sum]
    _ ≤ (1 + E) / 2 * (2 * ∑ k ∈ K, u k ^ 2 * (max CW 1 * (α k + ∑ l ∈ K, W k l * α l))) := by
        gcongr with k hk
        have h1 : α k * ∑ l ∈ K, W k l ≤ max CW 1 * α k := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right ((hW k hk).trans (le_max_left _ _)) (abs_nonneg _)
        have h2 : ∑ l ∈ K, W k l * α l ≤ max CW 1 * ∑ l ∈ K, W k l * α l :=
          le_mul_of_one_le_left (sum_nonneg fun l _ => mul_nonneg (hW0 k l) (abs_nonneg _))
            (le_max_right _ _)
        nlinarith
    _ = (1 + E) * max CW 1 * ∑ k ∈ K, u k ^ 2 * (|ε k| + ∑ l ∈ K, W k l * |ε l|) := by
        rw [mul_sum, mul_sum, mul_sum]
        refine sum_congr rfl fun k _ => ?_
        simp only [α]; ring

/-- **Step 2 of the proof of `thm:clt` (variance limit), abstract form.** -/
theorem variance_limit (K : ℕ → Finset ι) (u ε : ℕ → ι → ℝ) (R P : ℕ → ι → ι → ℝ)
    (hR0 : ∀ N k l, 0 ≤ R N k l) (hP0 : ∀ N k l, 0 ≤ P N k l)
    (hRs : ∀ N k l, R N k l = R N l k) (hPs : ∀ N k l, P N k l = P N l k)
    {CW E κ s : ℝ} (hE0 : 0 ≤ E)
    (hW : ∀ N, ∀ k ∈ K N, ∑ l ∈ K N, (R N k l + P N k l) ≤ CW)
    (hE : ∀ N, ∀ k ∈ K N, |ε N k| ≤ E)
    (hu : Tendsto (fun N => ∑ k ∈ K N, u N k ^ 2) atTop (𝓝 s))
    (h1 : Tendsto (fun N => ∑ k ∈ K N, u N k ^ 2 *
      (|ε N k| + ∑ l ∈ K N, (R N k l + P N k l) * |ε N l|)) atTop (𝓝 0))
    (h2 : Tendsto (fun N => ∑ k ∈ K N, ∑ l ∈ K N, R N k l * (u N k - u N l) ^ 2) atTop (𝓝 0))
    (h3 : Tendsto (fun N => ∑ k ∈ K N, u N k ^ 2 * |∑ l ∈ K N, R N k l - κ|) atTop (𝓝 0))
    (h4 : Tendsto (fun N => ∑ k ∈ K N, ∑ l ∈ K N, |u N k| * |u N l| * P N k l) atTop (𝓝 0)) :
    Tendsto (fun N => ∑ k ∈ K N, ∑ l ∈ K N,
      u N k * u N l * (1 + ε N k) * (1 + ε N l) * (R N k l + P N k l)) atTop (𝓝 (κ * s)) := by
  set T := fun N => ∑ k ∈ K N, ∑ l ∈ K N,
      u N k * u N l * (1 + ε N k) * (1 + ε N l) * (R N k l + P N k l)
  set T0 := fun N => ∑ k ∈ K N, ∑ l ∈ K N, u N k * u N l * (R N k l + P N k l)
  -- item 1
  have hA : Tendsto (fun N => T N - T0 N) atTop (𝓝 0) := by
    have hb := h1.const_mul ((1 + E) * max CW 1)
    rw [mul_zero] at hb
    refine squeeze_zero_norm (fun N => ?_) hb
    exact factor_step_le (K N) (u N) (ε N) (fun k l => R N k l + P N k l)
      (fun k l => add_nonneg (hR0 N k l) (hP0 N k l)) (fun k l => by rw [hRs, hPs]) hE0 (hW N) (hE N)
  -- items 2–4
  have hsplit : ∀ N, T0 N = κ * ∑ k ∈ K N, u N k ^ 2 + ∑ k ∈ K N, u N k ^ 2 * (∑ l ∈ K N, R N k l - κ)
      - (1 / 2) * ∑ k ∈ K N, ∑ l ∈ K N, R N k l * (u N k - u N l) ^ 2
      + ∑ k ∈ K N, ∑ l ∈ K N, u N k * u N l * P N k l := by
    intro N
    have hsym := symmetrization_finset (K N) (u N) (R N) (hRs N)
    have : T0 N = ∑ k ∈ K N, ∑ l ∈ K N, u N k * u N l * R N k l +
        ∑ k ∈ K N, ∑ l ∈ K N, u N k * u N l * P N k l := by
      simp only [T0, ← sum_add_distrib, mul_add]
    rw [this, hsym]
    have e : ∑ k ∈ K N, u N k ^ 2 * ∑ l ∈ K N, R N k l =
        κ * ∑ k ∈ K N, u N k ^ 2 + ∑ k ∈ K N, u N k ^ 2 * (∑ l ∈ K N, R N k l - κ) := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      ring
    rw [e]
  have hB3 : Tendsto (fun N => ∑ k ∈ K N, u N k ^ 2 * (∑ l ∈ K N, R N k l - κ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun N => ?_) h3
    rw [Real.norm_eq_abs]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  have hB4 : Tendsto (fun N => ∑ k ∈ K N, ∑ l ∈ K N, u N k * u N l * P N k l) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun N => ?_) h4
    rw [Real.norm_eq_abs]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (hP0 N k l)]
  have hT0 : Tendsto T0 atTop (𝓝 (κ * s)) := by
    have := (((hu.const_mul κ).add hB3).sub (h2.const_mul (1 / 2))).add hB4
    simp only [mul_zero, add_zero, sub_zero] at this
    exact this.congr fun N => (hsplit N).symm
  have := hA.add hT0
  simp only [zero_add, sub_add_cancel] at this
  exact this

end GaussianLean
