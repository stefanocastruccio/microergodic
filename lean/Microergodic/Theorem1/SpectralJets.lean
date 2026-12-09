import Mathlib
import GaussianLean.Lattice.PSeries

/-!
# Spectral jets: the elementary analysis behind Theorem `thm:dichotomy`
(paper: Assumptions `ass:A`, `ass:B` (B1), Definition of the `d`-jet and the uniqueness remark after it;
proof of Theorem `thm:dichotomy`)

Everything in this file is proved from the stated hypotheses only (no cited results).

* `JetFamily`: a family `θ ↦ f_θ` of spectral densities on `ℝ^d` together with exponents `γ_j`, smoothness `β` and
  coefficient functions `c_j(θ, ·)` (evaluated on the unit sphere).
* `JetFamily.AssumptionA` (Ellipticity, `ass:A`), `JetFamily.AssumptionB1` (Symbol expansion `ass:B` with (B1)).
* `jet_unique`: the coefficients `c_0, …, c_J` of an expansion with remainder `O(|ω|^{-2β-γ_{J+1}})` are unique, so
  the `d`-jet `M_d(θ)` is well defined (paper: the paper).
* `coeff_even`: if `f` is even, so are its jet coefficients (paper: the paper).
* `lintegral_ratio_sq_lt_top`: equal jets ⇒ `∫ (f_θ'/f_θ - 1)² dω < ∞` (equivalence half).
* `exists_cone`: a continuous, even, not identically vanishing angular function, divided by a positive continuous
  `c_0`, is bounded away from `0` on an open cone contained in the half-space `{ω_1 > 0}`
  (singularity half, "Divergence").
-/

open Real Finset Filter Topology MeasureTheory GaussianLean

namespace Microergodic

/-- The direction `ω/|ω|`. -/
noncomputable def dir {d : ℕ} (ω : Freq d) : Freq d := ‖ω‖⁻¹ • ω

lemma norm_dir {d : ℕ} {ω : Freq d} (h : ω ≠ 0) : ‖dir ω‖ = 1 := by
  rw [dir, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

lemma dir_smul {d : ℕ} {t : ℝ} (ht : 0 < t) (ω : Freq d) : dir (t • ω) = dir ω := by
  unfold dir
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, smul_smul, mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ ht.ne', mul_one]

lemma dir_neg {d : ℕ} (ω : Freq d) : dir (-ω) = -dir ω := by
  unfold dir; rw [norm_neg, smul_neg]

lemma dir_of_norm_one {d : ℕ} {y : Freq d} (h : ‖y‖ = 1) : dir y = y := by
  unfold dir; rw [h, inv_one, one_smul]

/-- A family of spectral densities with a candidate symbol expansion (paper: Assumption `ass:B`).
`c θ j y` is the `j`-th coefficient `c_j(θ, y)`, used for unit vectors `y` and `j ≤ J`. -/
structure JetFamily (Θ : Type*) (d : ℕ) where
  /-- smoothness `β` (common to all `θ`) -/
  β : ℝ
  /-- number of jet terms minus one -/
  J : ℕ
  /-- exponents `γ_0, …, γ_{J+1}` (common to all `θ`) -/
  γ : ℕ → ℝ
  /-- spectral densities `f_θ` -/
  f : Θ → Freq d → ℝ
  /-- jet coefficients `c_j(θ, ·)` -/
  c : Θ → ℕ → Freq d → ℝ

namespace JetFamily

variable {Θ : Type*} {d : ℕ} (F : JetFamily Θ d)

/-- The jet part `∑_{j ≤ J} cc_j(ω/|ω|) |ω|^{-2β-γ_j}` of an expansion with coefficients `cc`. -/
noncomputable def jetSum (cc : ℕ → Freq d → ℝ) (ω : Freq d) : ℝ :=
  ∑ j ∈ range (F.J + 1), cc j (dir ω) * ‖ω‖ ^ (-2 * F.β - F.γ j)

/-- `g = ∑_{j ≤ J} cc_j(ω/|ω|)|ω|^{-2β-γ_j} + R` with the remainder bound (B1):
`|R(ω)| ≤ C |ω|^{-2β-γ_{J+1}}` for `|ω| ≥ 1`. -/
def IsExpansion (g : Freq d → ℝ) (cc : ℕ → Freq d → ℝ) : Prop :=
  ∃ C : ℝ, ∀ ω : Freq d, 1 ≤ ‖ω‖ → |g ω - F.jetSum cc ω| ≤ C * ‖ω‖ ^ (-2 * F.β - F.γ (F.J + 1))

/-- The exponent conditions of Assumption `ass:B`: `0 = γ_0 < γ_1 < ⋯ < γ_J ≤ d/2 < γ_{J+1}`. -/
structure Exponents : Prop where
  gamma_zero : F.γ 0 = 0
  gamma_lt : ∀ i ≤ F.J, F.γ i < F.γ (i + 1)
  gamma_J_le : 2 * F.γ F.J ≤ d
  gamma_J1_gt : (d : ℝ) < 2 * F.γ (F.J + 1)

/-- Assumption `ass:A` (Ellipticity), together with the standing condition `β > d/2` (the paper).
The constants may depend on `θ`. -/
structure AssumptionA : Prop where
  beta_gt : (d : ℝ) / 2 < F.β
  bounds : ∀ θ, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ω, c * (1 + ‖ω‖) ^ (-2 * F.β) ≤ F.f θ ω ∧
    F.f θ ω ≤ C * (1 + ‖ω‖) ^ (-2 * F.β)

/-- Assumption `ass:B` with part (B1) only (all that Theorem `thm:dichotomy` uses). The paper asks the coefficients
to be `C²` on the sphere; the elementary steps formalized here only use continuity (the `C²` regularity enters the
paper lemmas that are taken as hypotheses in `Microergodic/Theorem1/Reduction.lean`). -/
structure AssumptionB1 : Prop where
  exponents : F.Exponents
  coeff_cont : ∀ θ, ∀ j ≤ F.J, ContinuousOn (F.c θ j) (Metric.sphere 0 1)
  c0_pos : ∀ θ, ∀ y : Freq d, ‖y‖ = 1 → 0 < F.c θ 0 y
  expansion : ∀ θ, F.IsExpansion (F.f θ) (F.c θ)

/-- Equality of `d`-jets, `M_d(θ) = M_d(θ')`: the coefficients `c_0, …, c_J` agree on the unit sphere. -/
def JetEq (θ θ' : Θ) : Prop := ∀ j ≤ F.J, ∀ y : Freq d, ‖y‖ = 1 → F.c θ j y = F.c θ' j y

/-- The `d`-jet map `θ ↦ M_d(θ) = (c_0(θ,·), …, c_J(θ,·))`, as functions on the unit sphere. -/
def jetMap (θ : Θ) : Fin (F.J + 1) → Metric.sphere (0 : Freq d) 1 → ℝ :=
  fun j y => F.c θ j y

lemma jetMap_eq_iff (θ θ' : Θ) : F.jetMap θ = F.jetMap θ' ↔ F.JetEq θ θ' := by
  constructor
  · intro h j hj y hy
    have := congrFun (congrFun h ⟨j, Nat.lt_succ_of_le hj⟩) ⟨y, by simpa using hy⟩
    simpa [jetMap] using this
  · intro h
    funext j y
    exact h j (Nat.le_of_lt_succ j.2) y (by simp)

lemma Exponents.lt_of_lt {F : JetFamily Θ d} (hE : F.Exponents) :
    ∀ i k, i < k → k ≤ F.J + 1 → F.γ i < F.γ k := by
  intro i k hik hk
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hik with h | h
    · exact (ih h (by omega)).trans (hE.gamma_lt k (by omega))
    · subst h; exact hE.gamma_lt i (by omega)

end JetFamily

/-! ### Uniqueness of asymptotic expansions -/

/-- **Uniqueness of power expansions at infinity.** If `γ_0 < ⋯ < γ_{J+1}` and
`|∑_{i ≤ J} a_i ρ^{-γ_i}| ≤ C ρ^{-γ_{J+1}}` for all `ρ ≥ 1`, then all `a_i = 0`. -/
theorem asymp_unique {J : ℕ} {γ : ℕ → ℝ} (hγ : ∀ i k, i < k → k ≤ J + 1 → γ i < γ k)
    (a : ℕ → ℝ) {C : ℝ}
    (h : ∀ ρ : ℝ, 1 ≤ ρ → |∑ i ∈ range (J + 1), a i * ρ ^ (-γ i)| ≤ C * ρ ^ (-γ (J + 1))) :
    ∀ j ≤ J, a j = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj
  have hprev : ∀ i < j, a i = 0 := fun i hi => ih i hi (by omega)
  -- `T ρ = ρ^{γ_j} ∑ a_i ρ^{-γ_i}`
  set T : ℝ → ℝ := fun ρ => ∑ i ∈ range (J + 1), a i * ρ ^ (γ j - γ i)
  have hT : ∀ ρ : ℝ, 0 < ρ → T ρ = ρ ^ γ j * ∑ i ∈ range (J + 1), a i * ρ ^ (-γ i) := by
    intro ρ hρ
    simp only [T, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sub_eq_add_neg, Real.rpow_add hρ]; ring
  -- `T ρ → a_j`
  have hlim : Tendsto T atTop (𝓝 (a j)) := by
    have : Tendsto T atTop (𝓝 (∑ i ∈ range (J + 1), if i = j then a j else 0)) := by
      apply tendsto_finsetSum
      intro i hi
      rcases lt_trichotomy i j with hij | hij | hij
      · rw [if_neg hij.ne, hprev i hij]; simp
      · subst hij; simp only [if_true, sub_self]
        exact tendsto_const_nhds.congr' (Eventually.of_forall fun ρ => by simp)
      · rw [if_neg hij.ne']
        have hpos : 0 < γ i - γ j := sub_pos.2 (hγ j i hij (by simp at hi; omega))
        have := (tendsto_rpow_neg_atTop hpos).const_mul (a i)
        rw [mul_zero] at this
        refine this.congr' (Eventually.of_forall fun ρ => ?_)
        simp only [neg_sub]
    simpa [Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_of_le hj] using this
  -- `|T ρ| ≤ C ρ^{γ_j - γ_{J+1}} → 0`
  have hlim0 : Tendsto T atTop (𝓝 0) := by
    have hpos : 0 < γ (J + 1) - γ j := sub_pos.2 (hγ j (J + 1) (by omega) le_rfl)
    have hb : Tendsto (fun ρ : ℝ => C * ρ ^ (-(γ (J + 1) - γ j))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hpos).const_mul C
    apply squeeze_zero_norm' _ hb
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with ρ hρ
    have hρ0 : 0 < ρ := by linarith
    rw [hT ρ hρ0, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hρ0 _)]
    calc ρ ^ γ j * |∑ i ∈ range (J + 1), a i * ρ ^ (-γ i)| ≤ ρ ^ γ j * (C * ρ ^ (-γ (J + 1))) :=
          mul_le_mul_of_nonneg_left (h ρ hρ) (Real.rpow_nonneg hρ0.le _)
      _ = C * ρ ^ (-(γ (J + 1) - γ j)) := by
          rw [neg_sub, sub_eq_add_neg, Real.rpow_add hρ0]; ring
  exact tendsto_nhds_unique hlim hlim0

namespace JetFamily

variable {Θ : Type*} {d : ℕ} (F : JetFamily Θ d)

lemma jetSum_smul (cc : ℕ → Freq d → ℝ) {y : Freq d} (hy : ‖y‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) :
    F.jetSum cc (ρ • y) = ∑ j ∈ range (F.J + 1), cc j y * ρ ^ (-2 * F.β - F.γ j) := by
  unfold jetSum
  have h1 : ‖ρ • y‖ = ρ := by rw [norm_smul, hy, mul_one, Real.norm_eq_abs, abs_of_pos hρ]
  rw [dir_smul hρ, dir_of_norm_one hy, h1]

/-- **The `d`-jet is well defined** (paper: the paper). Two coefficient families giving expansions of
the same function with remainder `O(|ω|^{-2β-γ_{J+1}})` agree on the sphere for `j ≤ J`. -/
theorem jet_unique (hE : F.Exponents) {g : Freq d → ℝ} {cc cc' : ℕ → Freq d → ℝ}
    (h₁ : F.IsExpansion g cc) (h₂ : F.IsExpansion g cc') :
    ∀ j ≤ F.J, ∀ y : Freq d, ‖y‖ = 1 → cc j y = cc' j y := by
  intro j hj y hy
  obtain ⟨C₁, hC₁⟩ := h₁
  obtain ⟨C₂, hC₂⟩ := h₂
  have key := asymp_unique (J := F.J) (γ := F.γ) hE.lt_of_lt (fun i => cc i y - cc' i y)
    (C := C₁ + C₂) ?_ j hj
  · linarith
  intro ρ hρ
  have hρ0 : 0 < ρ := by linarith
  have hn : ‖ρ • y‖ = ρ := by rw [norm_smul, hy, mul_one, Real.norm_eq_abs, abs_of_pos hρ0]
  have e1 := hC₁ (ρ • y) (by rw [hn]; exact hρ)
  have e2 := hC₂ (ρ • y) (by rw [hn]; exact hρ)
  rw [hn, F.jetSum_smul _ hy hρ0] at e1 e2
  have hb := Real.rpow_pos_of_pos hρ0 (-2 * F.β)
  have hsum : ∑ i ∈ range (F.J + 1), (cc i y - cc' i y) * ρ ^ (-2 * F.β - F.γ i)
      = ρ ^ (-2 * F.β) * ∑ i ∈ range (F.J + 1), (cc i y - cc' i y) * ρ ^ (-F.γ i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sub_eq_add_neg (-2 * F.β), Real.rpow_add hρ0]; ring
  have hsplit : ∑ i ∈ range (F.J + 1), (cc i y - cc' i y) * ρ ^ (-2 * F.β - F.γ i)
      = (g (ρ • y) - ∑ j ∈ range (F.J + 1), cc' j y * ρ ^ (-2 * F.β - F.γ j))
        - (g (ρ • y) - ∑ j ∈ range (F.J + 1), cc j y * ρ ^ (-2 * F.β - F.γ j)) := by
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring
  have habs : |∑ i ∈ range (F.J + 1), (cc i y - cc' i y) * ρ ^ (-2 * F.β - F.γ i)|
      ≤ (C₁ + C₂) * ρ ^ (-2 * F.β - F.γ (F.J + 1)) := by
    rw [hsplit]
    calc _ ≤ |g (ρ • y) - ∑ j ∈ range (F.J + 1), cc' j y * ρ ^ (-2 * F.β - F.γ j)|
          + |g (ρ • y) - ∑ j ∈ range (F.J + 1), cc j y * ρ ^ (-2 * F.β - F.γ j)| := abs_sub _ _
      _ ≤ _ := by linarith
  rw [hsum, abs_mul, abs_of_pos hb, sub_eq_add_neg (-2 * F.β), Real.rpow_add hρ0,
    ← mul_assoc, mul_comm (C₁ + C₂), mul_assoc] at habs
  exact le_of_mul_le_mul_left habs hb

/-- **Evenness of the jet coefficients** (paper: the paper). If `g` is even and has an expansion
with coefficients `cc`, then `cc_j(-y) = cc_j(y)` on the sphere for `j ≤ J`. -/
theorem coeff_even (hE : F.Exponents) {g : Freq d → ℝ} (heven : ∀ ω, g (-ω) = g ω)
    {cc : ℕ → Freq d → ℝ} (h : F.IsExpansion g cc) :
    ∀ j ≤ F.J, ∀ y : Freq d, ‖y‖ = 1 → cc j (-y) = cc j y := by
  have h' : F.IsExpansion g (fun j y => cc j (-y)) := by
    obtain ⟨C, hC⟩ := h
    refine ⟨C, fun ω hω => ?_⟩
    have := hC (-ω) (by rwa [norm_neg])
    rw [heven, norm_neg] at this
    have hjs : F.jetSum (fun j y => cc j (-y)) ω = F.jetSum cc (-ω) := by
      unfold jetSum; rw [dir_neg, norm_neg]
    rwa [hjs]
  intro j hj y hy
  exact (F.jet_unique hE h h' j hj y hy).symm

/-! ### Equivalence half: square-integrability of `r = f'/f - 1` -/

/-- **Equal jets ⇒ `∫ (f_θ'/f_θ - 1)² dω < ∞`** (paper: the paper).
For `|ω| ≥ 1` the jet terms cancel, so `|f' - f| = |R' - R| ≤ C|ω|^{-2β-γ_{J+1}}` by (B1), hence
`|r| ≤ C|ω|^{-γ_{J+1}}` by Assumption `ass:A`; `r` is bounded everywhere by `ass:A`; and `2γ_{J+1} > d`. -/
theorem lintegral_ratio_sq_lt_top (hA : F.AssumptionA) (hB : F.AssumptionB1) {θ θ' : Θ}
    (hjet : F.JetEq θ θ') :
    ∫⁻ ω, ENNReal.ofReal ((F.f θ' ω / F.f θ ω - 1) ^ 2) < ⊤ := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hb₁⟩ := hA.bounds θ
  obtain ⟨c₂, C₂, hc₂, hC₂, hb₂⟩ := hA.bounds θ'
  obtain ⟨K₁, hK₁⟩ := hB.expansion θ
  obtain ⟨K₂, hK₂⟩ := hB.expansion θ'
  have hβ : 0 < F.β := lt_of_le_of_lt (by positivity) hA.beta_gt
  set g := F.γ (F.J + 1) with hg
  have hg0 : 0 < g := by
    have := hB.exponents.gamma_J1_gt
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    linarith
  have hfpos : ∀ ω, 0 < F.f θ ω := fun ω =>
    lt_of_lt_of_le (by have := Real.rpow_pos_of_pos (by positivity : (0:ℝ) < 1 + ‖ω‖) (-2 * F.β); positivity) (hb₁ ω).1
  -- the jet sums agree
  have hjs : ∀ ω : Freq d, ω ≠ 0 → F.jetSum (F.c θ) ω = F.jetSum (F.c θ') ω := by
    intro ω hω
    unfold jetSum
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hjet j (by simp at hj; omega) (dir ω) (norm_dir hω)]
  -- a global bound `|r| ≤ K (1+|ω|)^{-g}`
  set K : ℝ := max ((K₁ + K₂) * 2 ^ (2 * F.β + g) / c₁) ((C₂ / c₁ + 1) * 2 ^ g) with hK
  have hbound : ∀ ω, |F.f θ' ω / F.f θ ω - 1| ≤ K * (1 + ‖ω‖) ^ (-g) := by
    intro ω
    have hfω := hfpos ω
    have h1ω : (0 : ℝ) < 1 + ‖ω‖ := by positivity
    have hlow := (hb₁ ω).1
    have hpowpos : 0 < (1 + ‖ω‖) ^ (-2 * F.β) := Real.rpow_pos_of_pos h1ω _
    rw [div_sub_one hfω.ne', abs_div, abs_of_pos hfω, div_le_iff₀ hfω]
    rcases le_or_gt 1 ‖ω‖ with hω | hω
    · -- `|ω| ≥ 1`
      have hω0 : ω ≠ 0 := by intro h; rw [h, norm_zero] at hω; linarith
      have hnpos : 0 < ‖ω‖ := by linarith
      have hdiff : |F.f θ' ω - F.f θ ω| ≤ (K₁ + K₂) * ‖ω‖ ^ (-2 * F.β - g) := by
        have e1 := hK₁ ω hω
        have e2 := hK₂ ω hω
        rw [hjs ω hω0] at e1
        calc |F.f θ' ω - F.f θ ω| = |(F.f θ' ω - F.jetSum (F.c θ') ω) - (F.f θ ω - F.jetSum (F.c θ') ω)| := by
              ring_nf
          _ ≤ |F.f θ' ω - F.jetSum (F.c θ') ω| + |F.f θ ω - F.jetSum (F.c θ') ω| := abs_sub _ _
          _ ≤ _ := by linarith
      -- `|ω| ≥ (1+|ω|)/2`
      have hhalf : (1 + ‖ω‖) / 2 ≤ ‖ω‖ := by linarith
      have hpow1 : ‖ω‖ ^ (-2 * F.β - g) ≤ ((1 + ‖ω‖) / 2) ^ (-2 * F.β - g) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hhalf (by linarith)
      have hsplit : ((1 + ‖ω‖) / 2) ^ (-2 * F.β - g)
          = 2 ^ (2 * F.β + g) * ((1 + ‖ω‖) ^ (-g) * (1 + ‖ω‖) ^ (-2 * F.β)) := by
        rw [Real.div_rpow h1ω.le (by norm_num), ← Real.rpow_add h1ω, div_eq_mul_inv,
          ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
        ring_nf
      have hKge : (K₁ + K₂) * 2 ^ (2 * F.β + g) / c₁ ≤ K := le_max_left _ _
      have hK12 : 0 ≤ K₁ + K₂ := by
        have := hK₁ ω hω
        have := hK₂ ω hω
        have := Real.rpow_pos_of_pos hnpos (-2 * F.β - F.γ (F.J + 1))
        have h1 := (abs_nonneg _).trans (hK₁ ω hω)
        have h2 := (abs_nonneg _).trans (hK₂ ω hω)
        have : 0 ≤ K₁ := nonneg_of_mul_nonneg_left h1 this
        have : 0 ≤ K₂ := nonneg_of_mul_nonneg_left h2 (Real.rpow_pos_of_pos hnpos _)
        linarith
      have hgpow : 0 < (1 + ‖ω‖) ^ (-g) := Real.rpow_pos_of_pos h1ω _
      calc |F.f θ' ω - F.f θ ω| ≤ (K₁ + K₂) * ‖ω‖ ^ (-2 * F.β - g) := hdiff
        _ ≤ (K₁ + K₂) * (2 ^ (2 * F.β + g) * ((1 + ‖ω‖) ^ (-g) * (1 + ‖ω‖) ^ (-2 * F.β))) := by
            rw [← hsplit]; exact mul_le_mul_of_nonneg_left hpow1 hK12
        _ = ((K₁ + K₂) * 2 ^ (2 * F.β + g) / c₁) * (1 + ‖ω‖) ^ (-g) * (c₁ * (1 + ‖ω‖) ^ (-2 * F.β)) := by
            field_simp
        _ ≤ K * (1 + ‖ω‖) ^ (-g) * F.f θ ω := by
            apply mul_le_mul _ hlow (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right hKge hgpow.le
    · -- `|ω| < 1`: `r` is bounded
      have hup := (hb₂ ω).2
      have hf'pos : 0 < F.f θ' ω := lt_of_lt_of_le (by positivity) (hb₂ ω).1
      have h2g : 1 ≤ 2 ^ g * (1 + ‖ω‖) ^ (-g) := by
        rw [Real.rpow_neg h1ω.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos h1ω _)]
        exact Real.rpow_le_rpow (by positivity) (by linarith) hg0.le
      have hKge : (C₂ / c₁ + 1) * 2 ^ g ≤ K := le_max_right _ _
      calc |F.f θ' ω - F.f θ ω| ≤ F.f θ' ω + F.f θ ω := by
            rw [abs_le]; constructor <;> linarith
        _ ≤ (C₂ / c₁ + 1) * F.f θ ω := by
            have : F.f θ' ω ≤ C₂ / c₁ * F.f θ ω := by
              calc F.f θ' ω ≤ C₂ * (1 + ‖ω‖) ^ (-2 * F.β) := hup
                _ = C₂ / c₁ * (c₁ * (1 + ‖ω‖) ^ (-2 * F.β)) := by field_simp
                _ ≤ C₂ / c₁ * F.f θ ω := mul_le_mul_of_nonneg_left hlow (by positivity)
            linarith
        _ ≤ (C₂ / c₁ + 1) * (2 ^ g * (1 + ‖ω‖) ^ (-g)) * F.f θ ω := by
            have : 0 ≤ (C₂ / c₁ + 1) * F.f θ ω := by positivity
            nlinarith
        _ ≤ K * (1 + ‖ω‖) ^ (-g) * F.f θ ω := by
            rw [← mul_assoc]
            apply mul_le_mul_of_nonneg_right _ hfω.le
            exact mul_le_mul_of_nonneg_right hKge (Real.rpow_pos_of_pos h1ω _).le
  -- integrability of the majorant
  have hint : Integrable (fun ω : Freq d => (1 + ‖ω‖) ^ (-(2 * g))) := by
    apply integrable_one_add_norm
    rw [finrank_euclideanSpace, Fintype.card_fin]
    exact hB.exponents.gamma_J1_gt
  have hint' : Integrable (fun ω : Freq d => K ^ 2 * (1 + ‖ω‖) ^ (-(2 * g))) := hint.const_mul _
  calc ∫⁻ ω, ENNReal.ofReal ((F.f θ' ω / F.f θ ω - 1) ^ 2)
      ≤ ∫⁻ ω, ENNReal.ofReal (K ^ 2 * (1 + ‖ω‖) ^ (-(2 * g))) := by
        apply lintegral_mono
        intro ω
        apply ENNReal.ofReal_le_ofReal
        have h := hbound ω
        have h1ω : (0 : ℝ) < 1 + ‖ω‖ := by positivity
        have : (K * (1 + ‖ω‖) ^ (-g)) ^ 2 = K ^ 2 * (1 + ‖ω‖) ^ (-(2 * g)) := by
          rw [mul_pow, ← Real.rpow_natCast ((1 + ‖ω‖) ^ (-g)), ← Real.rpow_mul h1ω.le]
          congr 2; push_cast; ring
        rw [← this, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h 2
    _ < ⊤ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hint' (Eventually.of_forall fun ω => by positivity)]
        exact ENNReal.ofReal_lt_top

end JetFamily

/-! ### Singularity half: the cone -/

/-- **The cone of the singularity half** (paper: the paper). Let `Δ` and `c₀` be continuous on the
unit sphere, `c₀ > 0` there, `Δ` even and not identically zero on the sphere. Then there are an open cone
`V ⊆ {ω : ω_{i₀} > 0}` (any coordinate `i₀`; the paper uses `ω₁`), a nonzero point of `V`, and `c' > 0` with
`|Δ(ω/|ω|)/c₀(ω/|ω|)| ≥ c'` on `V`. -/
theorem exists_cone {d : ℕ} (i₀ : Fin d) {Δ c₀ : Freq d → ℝ}
    (hΔ : ContinuousOn Δ (Metric.sphere 0 1)) (hc₀ : ContinuousOn c₀ (Metric.sphere 0 1))
    (hc₀pos : ∀ y : Freq d, ‖y‖ = 1 → 0 < c₀ y) (heven : ∀ y : Freq d, ‖y‖ = 1 → Δ (-y) = Δ y)
    (hne : ∃ y : Freq d, ‖y‖ = 1 ∧ Δ y ≠ 0) :
    ∃ V : Set (Freq d), IsOpen V ∧ (∀ x ∈ V, ∀ t : ℝ, 0 < t → t • x ∈ V) ∧
      (∃ v ∈ V, v ≠ 0) ∧ ∃ c' : ℝ, 0 < c' ∧
        ∀ ω ∈ V, ω ≠ 0 ∧ 0 < ω i₀ ∧ c' ≤ |Δ (dir ω) / c₀ (dir ω)| := by
  classical
  set G : Freq d → ℝ := fun ω => Δ (dir ω) / c₀ (dir ω)
  set U₀ : Set (Freq d) := {ω | ω ≠ 0}
  have hU₀ : IsOpen U₀ := isOpen_ne
  have hdircont : ContinuousOn (dir (d := d)) U₀ := by
    show ContinuousOn (fun ω : Freq d => ‖ω‖⁻¹ • ω) U₀
    refine ContinuousOn.smul (f := fun ω : Freq d => ‖ω‖⁻¹) ?_ (continuousOn_id (s := U₀))
    exact ((continuous_norm (E := Freq d)).continuousOn).inv₀ (fun ω hω => norm_ne_zero_iff.2 hω)
  have hmaps : Set.MapsTo (dir (d := d)) U₀ (Metric.sphere 0 1) := by
    intro ω hω; simpa using norm_dir hω
  have hG : ContinuousOn G U₀ := by
    apply ContinuousOn.div (hΔ.comp hdircont hmaps) (hc₀.comp hdircont hmaps)
    intro ω hω
    exact (hc₀pos _ (norm_dir hω)).ne'
  have hGsmul : ∀ ω : Freq d, ∀ t : ℝ, 0 < t → G (t • ω) = G ω := by
    intro ω t ht; simp only [G, dir_smul ht]
  -- a unit vector with `Δ ≠ 0` and `y_{i₀} ≥ 0`
  obtain ⟨y, hy1, hyΔ⟩ := hne
  obtain ⟨y', hy'1, hy'Δ, hy'0⟩ : ∃ y' : Freq d, ‖y'‖ = 1 ∧ Δ y' ≠ 0 ∧ 0 ≤ y' i₀ := by
    rcases le_or_gt 0 (y i₀) with h | h
    · exact ⟨y, hy1, hyΔ, h⟩
    · refine ⟨-y, by rw [norm_neg, hy1], by rw [heven y hy1]; exact hyΔ, ?_⟩
      simp only [PiLp.neg_apply]; linarith
  have hy'U : y' ∈ U₀ := by
    show y' ≠ 0; intro h; rw [h, norm_zero] at hy'1; exact zero_ne_one hy'1
  have hGy' : G y' ≠ 0 := by
    simp only [G, dir_of_norm_one hy'1]
    exact div_ne_zero hy'Δ (hc₀pos y' hy'1).ne'
  have hGpos : 0 < |G y'| := abs_pos.2 hGy'
  -- continuity of `G` at `y'`
  have hcont : ContinuousAt G y' := hG.continuousAt (hU₀.mem_nhds hy'U)
  obtain ⟨ε, hε, hεG⟩ := Metric.continuousAt_iff.1 hcont (|G y'| / 2) (by linarith)
  set ε' := min ε 1
  have hε' : 0 < ε' := lt_min hε one_pos
  -- the point `v = y' + (ε'/2) e_{i₀}`
  set v : Freq d := y' + EuclideanSpace.single i₀ (ε' / 2)
  have hdist : dist v y' < ε := by
    rw [dist_eq_norm]
    simp only [v, add_sub_cancel_left, PiLp.norm_single, Real.norm_eq_abs]
    rw [abs_of_pos (by positivity)]
    have : ε' ≤ ε := min_le_left _ _
    linarith
  have hv0 : v ≠ 0 := by
    intro h
    have : dist v y' = 1 := by rw [h, dist_comm, dist_zero_right, hy'1]
    have : ε' / 2 < 1 := by have : ε' ≤ 1 := min_le_right _ _; linarith
    have hd2 : dist v y' = ε' / 2 := by
      rw [dist_eq_norm]
      simp only [v, add_sub_cancel_left, PiLp.norm_single, Real.norm_eq_abs]
      exact abs_of_pos (by positivity)
    linarith
  have hvi : 0 < v i₀ := by
    simp only [v, PiLp.add_apply, PiLp.single_apply, ite_true]
    linarith
  have hGv : |G y'| / 2 < |G v| := by
    have := hεG hdist
    rw [Real.dist_eq] at this
    have := abs_sub_abs_le_abs_sub (G y') (G v)
    rw [abs_sub_comm] at this
    linarith
  set c' := |G v| / 2
  have hc' : 0 < c' := by
    have : 0 < |G v| := lt_trans (by linarith) hGv
    positivity
  set V : Set (Freq d) := {ω | 0 < ω i₀} ∩ (U₀ ∩ G ⁻¹' {x | c' < |x|})
  refine ⟨V, ?_, ?_, ⟨v, ?_, hv0⟩, c', hc', ?_⟩
  · apply IsOpen.inter
    · exact isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ i₀))
    · exact hG.isOpen_inter_preimage hU₀ (isOpen_lt continuous_const continuous_abs)
  · rintro x ⟨hx1, hx2, hx3⟩ t ht
    refine ⟨?_, ?_, ?_⟩
    · show 0 < (t • x) i₀
      simp only [PiLp.smul_apply, smul_eq_mul]; exact mul_pos ht hx1
    · exact smul_ne_zero ht.ne' hx2
    · show c' < |G (t • x)|
      rw [hGsmul x t ht]; exact hx3
  · exact ⟨hvi, hv0, show c' < |G v| by simp only [c']; linarith⟩
  · rintro ω ⟨h1, h2, h3⟩
    exact ⟨h2, h1, le_of_lt h3⟩

end Microergodic
