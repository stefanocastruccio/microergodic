import Mathlib

/-!
# Generalized Cauchy (paper: Proposition `prop:gc`, Corollary `cor:families`(1),
Corollary `cor:familiesfull`(1), Lemma `lem:power`, numerics Section `app:kl`)

`K(x) = σ² (1 + (|x|/a)^δ)^{-β_c/δ}`, `0 < δ < 2`, `β_c > d`.

* `gc_gamma_mixture`: `(1 + t)^{-λ} = ∫₀^∞ e^{-ut} u^{λ-1} e^{-u} du / Γ(λ)` (proof of (A)).
* `cds`: the constant `c_{d,s} = 2^s Γ((d+s)/2) / (π^{d/2} Γ(-s/2))` of Lemma `lem:power`;
  `cds_eq_zero_iff`: with Mathlib's `Real.Gamma` (which is `0` at the poles), `c_{d,s} = 0 ↔ s ∈ 2ℕ`;
  `cds_neg`: `c_{d,δ} < 0` for `0 < δ < 2`; `gc_c1_pos`: `c^{(1)} > 0`.
* `GCJet d δ j`: `j ≥ 1`, `jδ ∉ 2ℕ`, `2 (j-1) δ ≤ d`.  `SepMicro d δ`: `∃ j ≥ 2, GCJet d δ j`.
* `gc_jet_injective_iff`: the jet map `(σ², a) ↦ (σ² a^{-jδ} Kⱼ)_{GCJet j}` (any nonzero constants `Kⱼ`)
  is injective on `(0,∞)²` iff `SepMicro d δ` (the criterion of `prop:gc`).
* Dimension-by-dimension form: `d = 1`: iff `δ ≤ 1/2`; `d = 2`: iff `δ < 1`;
  `d = 3`: iff `δ ≤ 3/2 ∧ δ ≠ 1`; `d ≥ 4`: always; and never when `δ > d/2`.
-/

open Real MeasureTheory Set

namespace Microergodic

/-- The Gamma-mixture representation used in part (A) of `prop:gc`:
`(1 + t)^{-λ} = Γ(λ)⁻¹ ∫₀^∞ u^{λ-1} e^{-(1+t) u} du`, i.e. a mixture of `e^{-u t}`. -/
theorem gc_gamma_mixture {lam t : ℝ} (hl : 0 < lam) (ht : 0 ≤ t) :
    (1 + t) ^ (-lam) = (Gamma lam)⁻¹ * ∫ u in Ioi (0:ℝ), u ^ (lam - 1) * exp (-((1 + t) * u)) := by
  rw [integral_rpow_mul_exp_neg_mul_Ioi hl (by linarith)]
  have hG : Gamma lam ≠ 0 := (Gamma_pos_of_pos hl).ne'
  rw [one_div, Real.inv_rpow (by linarith), Real.rpow_neg (by linarith)]
  field_simp

/-- The Fourier constant of `|x|^s` (Lemma `lem:power`). -/
noncomputable def cds (d s : ℝ) : ℝ := 2 ^ s * Gamma ((d + s) / 2) / (π ^ (d / 2) * Gamma (-s / 2))

/-- With Mathlib's convention `Γ(-m) = 0`, `c_{d,s}` vanishes exactly on `s ∈ 2ℕ` (for `s > -d`),
matching Lemma `lem:power`: even integer powers are smooth and give no jet term. -/
theorem cds_eq_zero_iff {d s : ℝ} (hds : 0 < d + s) : cds d s = 0 ↔ ∃ m : ℕ, s = 2 * m := by
  unfold cds
  have h1 : (0:ℝ) < 2 ^ s := by positivity
  have h2 : 0 < Gamma ((d + s) / 2) := Gamma_pos_of_pos (by linarith)
  have h3 : (0:ℝ) < π ^ (d / 2) := by positivity
  rw [div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact absurd h (mul_pos h1 h2).ne'
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h h3.ne'
      · obtain ⟨m, hm⟩ := (Gamma_eq_zero_iff _).mp h
        exact ⟨m, by linarith⟩
  · rintro ⟨m, hm⟩
    right; apply mul_eq_zero_of_right
    rw [Gamma_eq_zero_iff]; exact ⟨m, by rw [hm]; ring⟩

/-- `Γ(x) < 0` for `-1 < x < 0`. -/
theorem Gamma_neg_of_mem {x : ℝ} (h1 : -1 < x) (h2 : x < 0) : Gamma x < 0 := by
  have hpos : 0 < Gamma (x + 1) := Gamma_pos_of_pos (by linarith)
  rw [Gamma_add_one h2.ne] at hpos
  by_contra hc
  nlinarith [mul_nonpos_of_nonpos_of_nonneg h2.le (not_lt.mp hc)]

/-- `c_{d,δ} < 0` for `0 < δ < 2`. -/
theorem cds_neg {d δ : ℝ} (hd : 0 < d) (h0 : 0 < δ) (h2 : δ < 2) : cds d δ < 0 := by
  unfold cds
  have hG := Gamma_neg_of_mem (x := -δ / 2) (by linarith) (by linarith)
  apply div_neg_of_pos_of_neg
  · exact mul_pos (by positivity) (Gamma_pos_of_pos (by linarith))
  · exact mul_neg_of_pos_of_neg (by positivity) hG

/-- The leading coefficient `c^{(1)} = σ² a^{-δ} choose(-β_c/δ, 1) c_{d,δ}` is positive. -/
theorem gc_c1_pos {d δ βc σ2 a : ℝ} (hd : 0 < d) (h0 : 0 < δ) (h2 : δ < 2) (hβ : 0 < βc)
    (hσ : 0 < σ2) (ha : 0 < a) :
    0 < σ2 * a ^ (-δ) * Ring.choose (-(βc / δ)) 1 * cds d δ := by
  rw [Ring.choose_one_right]
  have := cds_neg hd h0 h2
  have : 0 < βc / δ := by positivity
  have : 0 < a ^ (-δ) := by positivity
  have : 0 < σ2 * a ^ (-δ) := by positivity
  nlinarith [mul_pos (mul_pos this (by linarith : 0 < βc / δ)) (neg_pos.mpr (cds_neg hd h0 h2))]

/-- Helper: `j δ = 2 m` with `0 < j δ < 2` is impossible. -/
theorem not_even_of_lt_two {x : ℝ} (h0 : 0 < x) (h2 : x < 2) : ¬ ∃ m : ℕ, x = 2 * m := by
  rintro ⟨m, hm⟩
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; simp at hm; linarith
  · have : (1:ℝ) ≤ m := by exact_mod_cast h
    linarith

/-- Index set of the generalized Cauchy `d`-jet. -/
def GCJet (d δ : ℝ) (j : ℕ) : Prop :=
  1 ≤ j ∧ (¬ ∃ m : ℕ, (j : ℝ) * δ = 2 * m) ∧ 2 * (((j : ℝ) - 1) * δ) ≤ d

/-- The criterion of `prop:gc`: some `j ≥ 2` is in the jet. -/
def SepMicro (d δ : ℝ) : Prop := ∃ j : ℕ, 2 ≤ j ∧ GCJet d δ j

theorem gcJet_one {d δ : ℝ} (hd : 0 ≤ d) (h0 : 0 < δ) (h2 : δ < 2) : GCJet d δ 1 := by
  refine ⟨le_rfl, ?_, by simpa using hd⟩
  simpa using not_even_of_lt_two h0 h2

/-- The jet map: coefficient `σ² a^{-jδ} Kⱼ` (with `Kⱼ = choose(-β_c/δ,j) c_{d,jδ}`). -/
noncomputable def gcJetMap (δ : ℝ) (K : ℕ → ℝ) (σ2 a : ℝ) (j : ℕ) : ℝ := σ2 * a ^ (-(j * δ)) * K j

/-- **Criterion of `prop:gc`**: the jet determines `(σ², a)` on `(0,∞)²` iff `SepMicro d δ`
(for any constants `Kⱼ` that are nonzero on the jet indices, as `choose(-β_c/δ,j) c_{d,jδ}` is). -/
theorem gc_jet_injective_iff {d δ : ℝ} (hd : 0 ≤ d) (h0 : 0 < δ) (h2 : δ < 2) (K : ℕ → ℝ)
    (hK : ∀ j, GCJet d δ j → K j ≠ 0) :
    (∀ σ2 a σ2' a' : ℝ, 0 < σ2 → 0 < a → 0 < σ2' → 0 < a' →
      (∀ j, GCJet d δ j → gcJetMap δ K σ2 a j = gcJetMap δ K σ2' a' j) → σ2 = σ2' ∧ a = a')
    ↔ SepMicro d δ := by
  constructor
  · intro H
    by_contra hS
    have honly : ∀ j, GCJet d δ j → j = 1 := by
      intro j hj
      by_contra hne
      exact hS ⟨j, by have := hj.1; omega, hj⟩
    have := H 1 1 ((2:ℝ) ^ δ) 2 one_pos one_pos (by positivity) two_pos (by
      intro j hj
      rw [honly j hj]
      simp only [gcJetMap, Nat.cast_one, one_mul, Real.one_rpow, mul_one]
      rw [← Real.rpow_add two_pos]; simp)
    norm_num at this
  · rintro ⟨j, hj2, hj⟩ σ2 a σ2' a' hσ ha hσ' ha' heq
    have e1 := heq 1 (gcJet_one hd h0 h2)
    have ej := heq j hj
    have hK1 := hK 1 (gcJet_one hd h0 h2)
    have hKj := hK j hj
    simp only [gcJetMap, Nat.cast_one, one_mul] at e1 ej
    have e1' : σ2 * a ^ (-δ) = σ2' * a' ^ (-δ) := mul_right_cancel₀ hK1 e1
    have ej' : σ2 * a ^ (-(j * δ)) = σ2' * a' ^ (-(j * δ)) := mul_right_cancel₀ hKj ej
    have split : ∀ b : ℝ, 0 < b → b ^ (-((j:ℝ) * δ)) = b ^ (-δ) * b ^ (-(((j:ℝ) - 1) * δ)) := by
      intro b hb; rw [← Real.rpow_add hb]; ring_nf
    rw [split a ha, split a' ha', ← mul_assoc, ← mul_assoc, e1'] at ej'
    have hne : σ2' * a' ^ (-δ) ≠ 0 := by positivity
    have hpow := mul_left_cancel₀ hne ej'
    have hexp : -(((j:ℝ) - 1) * δ) ≠ 0 := by
      have : (2:ℝ) ≤ j := by exact_mod_cast hj2
      have : 0 < ((j:ℝ) - 1) * δ := by apply mul_pos <;> linarith
      linarith
    have haa : a = a' := by
      have := congrArg (fun y => y ^ (-(((j:ℝ) - 1) * δ))⁻¹) hpow
      rwa [← Real.rpow_mul ha.le, ← Real.rpow_mul ha'.le, mul_inv_cancel₀ hexp, Real.rpow_one,
        Real.rpow_one] at this
    subst haa
    refine ⟨?_, rfl⟩
    have : a ^ (-δ) ≠ 0 := by positivity
    exact mul_right_cancel₀ this e1'

/-- Recursion for generalized binomial coefficients (local copy). -/
theorem gc_choose_succ (x : ℝ) (k : ℕ) :
    Ring.choose x (k + 1) = Ring.choose x k * (x - k) / (k + 1) := by
  rw [Ring.choose_eq_smul, Ring.choose_eq_smul, descPochhammer_succ_right]
  simp only [smul_eq_mul, Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X,
    Polynomial.smeval_natCast, Nat.factorial_succ]
  simp only [pow_one, pow_zero, nsmul_eq_mul, mul_one, Nat.cast_mul]
  have : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  push_cast; ring

theorem gc_choose_neg_ne_zero {lam : ℝ} (hl : 0 < lam) (j : ℕ) : Ring.choose (-lam) j ≠ 0 := by
  have key : ∀ j : ℕ, 0 < (-1) ^ j * Ring.choose (-lam) j := by
    intro j
    induction j with
    | zero => simp
    | succ k ih =>
      rw [gc_choose_succ, pow_succ]
      have : (-1) ^ k * (-1) * (Ring.choose (-lam) k * (-lam - k) / (k + 1)) =
          ((-1) ^ k * Ring.choose (-lam) k) * ((lam + k) / (k + 1)) := by
        field_simp; ring
      rw [this]; apply mul_pos ih; positivity
  intro h; have := key j; rw [h, mul_zero] at this; exact lt_irrefl _ this

/-- The actual jet constants `Kⱼ = choose(-β_c/δ, j) c_{d,jδ}` are nonzero on the jet indices. -/
theorem gc_K_ne_zero {d δ βc : ℝ} (hd : 0 < d) (h0 : 0 < δ) (hβ : 0 < βc) (j : ℕ)
    (hj : GCJet d δ j) : Ring.choose (-(βc / δ)) j * cds d (j * δ) ≠ 0 := by
  apply mul_ne_zero (gc_choose_neg_ne_zero (by positivity) j)
  intro h
  have hpos : 0 < d + j * δ := by positivity
  exact hj.2.1 ((cds_eq_zero_iff hpos).mp h)

/-- **`prop:gc`, microergodicity**, with the paper's coefficients
`c^{(j)} = σ² a^{-jδ} choose(-β_c/δ, j) c_{d,jδ}`: the `d`-jet determines `(σ², a)` iff some
`j ≥ 2` has `(j-1)δ ≤ d/2` and `jδ ∉ 2ℕ`. -/
theorem gc_microergodic_iff {d δ βc : ℝ} (hd : 0 < d) (h0 : 0 < δ) (h2 : δ < 2) (hβ : 0 < βc) :
    (∀ σ2 a σ2' a' : ℝ, 0 < σ2 → 0 < a → 0 < σ2' → 0 < a' →
      (∀ j, GCJet d δ j →
        gcJetMap δ (fun j => Ring.choose (-(βc / δ)) j * cds d (j * δ)) σ2 a j =
        gcJetMap δ (fun j => Ring.choose (-(βc / δ)) j * cds d (j * δ)) σ2' a' j) →
      σ2 = σ2' ∧ a = a')
    ↔ SepMicro d δ :=
  gc_jet_injective_iff hd.le h0 h2 _ (fun j hj => gc_K_ne_zero hd h0 hβ j hj)

end Microergodic
