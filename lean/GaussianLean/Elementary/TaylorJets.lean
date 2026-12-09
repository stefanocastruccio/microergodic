import Mathlib

/-!
# Second-order jets of real coefficients (Taylor bounds with an envelope and a logarithmic scale)
(used in the paper's Proposition `prop:onestep`, steps (c)–(d))

A **second-order jet** `Jet2 v v₀ v₁ s G Λ C` records, for the value `v = Φ(β + s)` of a coefficient at a perturbed
parameter, its value `v₀ = Φ(β)` and slope `v₁ = Φ'(β)` at the base point, with envelope `G` and logarithmic scale `Λ`:
`|v₀| ≤ CG`, `|v₁| ≤ CGΛ`, `|v - v₀| ≤ CG(Λ|s|)`, `|v - v₀ - sv₁| ≤ CG(Λ|s|)²`.

* the algebra of jets (`Jet2.add`, `Jet2.mul`, `Jet2.inv`, `Jet2.sum`, …) in the regime `Λ|s| ≤ 1`;
* `jet_of_deriv`: the jet of a twice differentiable function (mean value theorem, twice);
* `abs_sum_jet_le`: Taylor's formula for a linear statistic `∑_k c_k e_k` with jet coefficients.
-/

open Finset
open scoped Real Topology

namespace GaussianLean

set_option linter.unusedSectionVars false

/-- **A second-order jet** (see the module docstring). -/
structure Jet2 (v v0 v1 s G Λ C : ℝ) : Prop where
  h0 : |v0| ≤ C * G
  h1 : |v1| ≤ C * G * Λ
  hd : |v - v0| ≤ C * G * (Λ * |s|)
  h2 : |v - v0 - s * v1| ≤ C * G * (Λ * |s|) ^ 2

namespace Jet2

variable {v v0 v1 s G Λ C : ℝ}

lemma CG_nonneg (J : Jet2 v v0 v1 s G Λ C) : 0 ≤ C * G := (abs_nonneg _).trans J.h0

lemma abs_le (J : Jet2 v v0 v1 s G Λ C) (hp : Λ * |s| ≤ 1) : |v| ≤ 2 * (C * G) := by
  have hCG := J.CG_nonneg
  calc |v| = |(v - v0) + v0| := by ring_nf
    _ ≤ |v - v0| + |v0| := abs_add_le _ _
    _ ≤ C * G * (Λ * |s|) + C * G := add_le_add J.hd J.h0
    _ ≤ C * G * 1 + C * G := by gcongr
    _ = 2 * (C * G) := by ring

lemma mono (J : Jet2 v v0 v1 s G Λ C) {G' C' : ℝ} (hΛ : 0 ≤ Λ) (h : C * G ≤ C' * G') :
    Jet2 v v0 v1 s G' Λ C' where
  h0 := J.h0.trans h
  h1 := J.h1.trans (mul_le_mul_of_nonneg_right h hΛ)
  hd := J.hd.trans (mul_le_mul_of_nonneg_right h (mul_nonneg hΛ (abs_nonneg _)))
  h2 := J.h2.trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))

lemma congr {v' v0' v1' : ℝ} (J : Jet2 v v0 v1 s G Λ C) (h : v = v') (h0 : v0 = v0') (h1 : v1 = v1') :
    Jet2 v' v0' v1' s G Λ C := h ▸ h0 ▸ h1 ▸ J

lemma sub_v0 (J : Jet2 v v0 v1 s G Λ C) : Jet2 (v - v0) 0 v1 s G Λ C where
  h0 := by simpa using J.CG_nonneg
  h1 := J.h1
  hd := by simpa using J.hd
  h2 := by simpa using J.h2

lemma const {a : ℝ} (ha : |a| ≤ C * G) (hΛ : 0 ≤ Λ) : Jet2 a a 0 s G Λ C where
  h0 := ha
  h1 := by simp only [abs_zero]; exact mul_nonneg ((abs_nonneg _).trans ha) hΛ
  hd := by simp only [sub_self, abs_zero]; exact mul_nonneg ((abs_nonneg _).trans ha) (by positivity)
  h2 := by simp only [sub_self, mul_zero, abs_zero]; exact mul_nonneg ((abs_nonneg _).trans ha) (by positivity)

lemma add {u u0 u1 w w0 w1 Cu Cw : ℝ} (J : Jet2 u u0 u1 s G Λ Cu) (K : Jet2 w w0 w1 s G Λ Cw) :
    Jet2 (u + w) (u0 + w0) (u1 + w1) s G Λ (Cu + Cw) where
  h0 := (abs_add_le _ _).trans (by linarith [J.h0, K.h0])
  h1 := (abs_add_le _ _).trans (by linarith [J.h1, K.h1])
  hd := by
    have e : u + w - (u0 + w0) = (u - u0) + (w - w0) := by ring
    rw [e]; exact (abs_add_le _ _).trans (by linarith [J.hd, K.hd])
  h2 := by
    have e : u + w - (u0 + w0) - s * (u1 + w1) = (u - u0 - s * u1) + (w - w0 - s * w1) := by ring
    rw [e]; exact (abs_add_le _ _).trans (by linarith [J.h2, K.h2])

lemma const_mul (J : Jet2 v v0 v1 s G Λ C) (a : ℝ) : Jet2 (a * v) (a * v0) (a * v1) s G Λ (|a| * C) where
  h0 := by rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left J.h0 (abs_nonneg _)
  h1 := by rw [abs_mul, mul_assoc, mul_assoc]; rw [← mul_assoc C]
           exact mul_le_mul_of_nonneg_left J.h1 (abs_nonneg _)
  hd := by
    rw [← mul_sub, abs_mul, mul_assoc, mul_assoc, ← mul_assoc C]
    exact mul_le_mul_of_nonneg_left J.hd (abs_nonneg _)
  h2 := by
    have e : a * v - a * v0 - s * (a * v1) = a * (v - v0 - s * v1) := by ring
    rw [e, abs_mul, mul_assoc, mul_assoc, ← mul_assoc C]
    exact mul_le_mul_of_nonneg_left J.h2 (abs_nonneg _)

lemma mul {u u0 u1 w w0 w1 Gu Gw Cu Cw : ℝ} (J : Jet2 u u0 u1 s Gu Λ Cu) (K : Jet2 w w0 w1 s Gw Λ Cw)
    (hΛ : 0 ≤ Λ) (hp : Λ * |s| ≤ 1) :
    Jet2 (u * w) (u0 * w0) (u1 * w0 + u0 * w1) s (Gu * Gw) Λ (4 * (Cu * Cw)) := by
  have ha := J.CG_nonneg
  have hc := K.CG_nonneg
  set a := Cu * Gu
  set c := Cw * Gw
  set q := Λ * |s|
  have hq : 0 ≤ q := mul_nonneg hΛ (abs_nonneg _)
  have hac : 0 ≤ a * c := mul_nonneg ha hc
  have e : 4 * (Cu * Cw) * (Gu * Gw) = 4 * (a * c) := by simp only [a, c]; ring
  have hw := K.abs_le hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e, abs_mul]
    calc |u0| * |w0| ≤ a * c := mul_le_mul J.h0 K.h0 (abs_nonneg _) ha
      _ ≤ 4 * (a * c) := by linarith
  · rw [e]
    calc |u1 * w0 + u0 * w1| ≤ |u1| * |w0| + |u0| * |w1| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ (a * Λ) * c + a * (c * Λ) := add_le_add (mul_le_mul J.h1 K.h0 (abs_nonneg _) (by positivity))
          (mul_le_mul J.h0 K.h1 (abs_nonneg _) ha)
      _ ≤ 4 * (a * c) * Λ := by nlinarith
  · rw [e]
    have e2 : u * w - u0 * w0 = (u - u0) * w + u0 * (w - w0) := by ring
    rw [e2]
    calc |(u - u0) * w + u0 * (w - w0)| ≤ |u - u0| * |w| + |u0| * |w - w0| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ (a * q) * (2 * c) + a * (c * q) := add_le_add (mul_le_mul J.hd hw (abs_nonneg _) (by positivity))
          (mul_le_mul J.h0 K.hd (abs_nonneg _) ha)
      _ ≤ 4 * (a * c) * q := by nlinarith
  · rw [e]
    have e2 : u * w - u0 * w0 - s * (u1 * w0 + u0 * w1) =
        (u - u0 - s * u1) * w + s * u1 * (w - w0) + u0 * (w - w0 - s * w1) := by ring
    rw [e2]
    have hsu : |s * u1| ≤ a * q := by
      rw [abs_mul]
      calc |s| * |u1| ≤ |s| * (a * Λ) := mul_le_mul_of_nonneg_left J.h1 (abs_nonneg _)
        _ = a * q := by simp only [q]; ring
    calc |(u - u0 - s * u1) * w + s * u1 * (w - w0) + u0 * (w - w0 - s * w1)|
        ≤ |u - u0 - s * u1| * |w| + |s * u1| * |w - w0| + |u0| * |w - w0 - s * w1| := by
          rw [← abs_mul, ← abs_mul, ← abs_mul]
          exact abs_add_three _ _ _
      _ ≤ (a * q ^ 2) * (2 * c) + (a * q) * (c * q) + a * (c * q ^ 2) := by
          have t1 := mul_le_mul J.h2 hw (abs_nonneg _) (by positivity)
          have t2 := mul_le_mul hsu K.hd (abs_nonneg _) (by positivity)
          have t3 := mul_le_mul J.h0 K.h2 (abs_nonneg _) ha
          linarith
      _ = 4 * (a * c) * q ^ 2 := by ring

lemma inv {w w0 w1 m : ℝ} (K : Jet2 w w0 w1 s G Λ C) (hm : 0 < m) (hG : 0 < G) (hw : m * G ≤ |w|)
    (hw0 : m * G ≤ |w0|) (hΛ : 0 ≤ Λ) :
    Jet2 (1 / w) (1 / w0) (-(w1 / w0 ^ 2)) s (1 / G) Λ (1 / m + C / m ^ 2 + C ^ 2 / m ^ 3) := by
  have hCG := K.CG_nonneg
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left hCG hG
  have hmG : 0 < m * G := mul_pos hm hG
  have hwp : 0 < |w| := hmG.trans_le hw
  have hw0p : 0 < |w0| := hmG.trans_le hw0
  have hwne : w ≠ 0 := abs_pos.1 hwp
  have hw0ne : w0 ≠ 0 := abs_pos.1 hw0p
  set q := Λ * |s|
  have hq : 0 ≤ q := mul_nonneg hΛ (abs_nonneg _)
  set Ci := 1 / m + C / m ^ 2 + C ^ 2 / m ^ 3
  have h1m : 0 ≤ 1 / m := by positivity
  have h2m : 0 ≤ C / m ^ 2 := by positivity
  have h3m : 0 ≤ C ^ 2 / m ^ 3 := by positivity
  -- `1/(|w||w0|) ≤ 1/(mG)²`
  have hprod : (m * G) * (m * G) ≤ |w| * |w0| := mul_le_mul hw hw0 hmG.le hwp.le
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [abs_div, abs_one, div_le_iff₀ hw0p]
    calc (1 : ℝ) = 1 / m * (1 / G) * (m * G) := by field_simp
      _ ≤ Ci * (1 / G) * (m * G) := by gcongr; simp only [Ci]; linarith
      _ ≤ Ci * (1 / G) * |w0| := by gcongr
  · rw [abs_neg, abs_div, abs_pow, div_le_iff₀ (by positivity)]
    calc |w1| ≤ C * G * Λ := K.h1
      _ = C / m ^ 2 * (1 / G) * Λ * ((m * G) * (m * G)) := by field_simp
      _ ≤ Ci * (1 / G) * Λ * ((m * G) * (m * G)) := by gcongr; simp only [Ci]; linarith
      _ ≤ Ci * (1 / G) * Λ * |w0| ^ 2 := by rw [sq]; gcongr
  · have e : 1 / w - 1 / w0 = -(w - w0) / (w * w0) := by field_simp; ring
    rw [e, abs_div, abs_neg, abs_mul, div_le_iff₀ (mul_pos hwp hw0p)]
    calc |w - w0| ≤ C * G * q := K.hd
      _ = C / m ^ 2 * (1 / G) * q * ((m * G) * (m * G)) := by field_simp
      _ ≤ Ci * (1 / G) * q * ((m * G) * (m * G)) := by gcongr; simp only [Ci]; linarith
      _ ≤ Ci * (1 / G) * q * (|w| * |w0|) := by gcongr
  · have e : 1 / w - 1 / w0 - s * -(w1 / w0 ^ 2) =
        -(w - w0 - s * w1) / (w * w0) + s * w1 * (w - w0) / (w * w0 ^ 2) := by field_simp; ring
    rw [e]
    have t1 : |-(w - w0 - s * w1) / (w * w0)| ≤ C / m ^ 2 * (1 / G) * q ^ 2 := by
      rw [abs_div, abs_neg, abs_mul, div_le_iff₀ (mul_pos hwp hw0p)]
      calc |w - w0 - s * w1| ≤ C * G * q ^ 2 := K.h2
        _ = C / m ^ 2 * (1 / G) * q ^ 2 * ((m * G) * (m * G)) := by field_simp
        _ ≤ C / m ^ 2 * (1 / G) * q ^ 2 * (|w| * |w0|) := by gcongr
    have t2 : |s * w1 * (w - w0) / (w * w0 ^ 2)| ≤ C ^ 2 / m ^ 3 * (1 / G) * q ^ 2 := by
      rw [abs_div, abs_mul, abs_mul, abs_mul, abs_pow, div_le_iff₀ (by positivity)]
      have hsw : |s| * |w1| ≤ C * G * q := by
        calc |s| * |w1| ≤ |s| * (C * G * Λ) := mul_le_mul_of_nonneg_left K.h1 (abs_nonneg _)
          _ = C * G * q := by simp only [q]; ring
      calc |s| * |w1| * |w - w0| ≤ (C * G * q) * (C * G * q) :=
            mul_le_mul hsw K.hd (abs_nonneg _) (by positivity)
        _ = C ^ 2 / m ^ 3 * (1 / G) * q ^ 2 * ((m * G) * ((m * G) * (m * G))) := by field_simp
        _ ≤ C ^ 2 / m ^ 3 * (1 / G) * q ^ 2 * (|w| * (|w0| * |w0|)) := by gcongr
        _ = C ^ 2 / m ^ 3 * (1 / G) * q ^ 2 * (|w| * |w0| ^ 2) := by ring
    calc _ ≤ |-(w - w0 - s * w1) / (w * w0)| + |s * w1 * (w - w0) / (w * w0 ^ 2)| := abs_add_le _ _
      _ ≤ C / m ^ 2 * (1 / G) * q ^ 2 + C ^ 2 / m ^ 3 * (1 / G) * q ^ 2 := add_le_add t1 t2
      _ ≤ Ci * (1 / G) * q ^ 2 := by
          have : 0 ≤ (1 / G) * q ^ 2 := by positivity
          have h' : C / m ^ 2 + C ^ 2 / m ^ 3 ≤ Ci := by simp only [Ci]; linarith
          nlinarith

/-- The finite sum of jets with a common envelope. -/
lemma sum {ι : Type*} (t : Finset ι) {u u0 u1 Cu : ι → ℝ} (J : ∀ i ∈ t, Jet2 (u i) (u0 i) (u1 i) s G Λ (Cu i))
    (hΛ : 0 ≤ Λ) :
    Jet2 (∑ i ∈ t, u i) (∑ i ∈ t, u0 i) (∑ i ∈ t, u1 i) s G Λ (∑ i ∈ t, Cu i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact (const (a := 0) (C := 0) (s := s) (G := G) (by simp) hΛ).mono hΛ (by simp)
  | insert a t ha ih =>
    rw [sum_insert ha, sum_insert ha, sum_insert ha, sum_insert ha]
    exact (J a (mem_insert_self a t)).add (ih fun i hi => J i (mem_insert_of_mem hi))

lemma mono_C (J : Jet2 v v0 v1 s G Λ C) {C' : ℝ} (hΛ : 0 ≤ Λ) (hG : 0 ≤ G) (h : C ≤ C') :
    Jet2 v v0 v1 s G Λ C' := J.mono hΛ (mul_le_mul_of_nonneg_right h hG)

end Jet2

/-- **The jet of a twice differentiable function** (mean value theorem, twice). -/
theorem jet_of_deriv {F F1 F2 : ℝ → ℝ} {β b G Λ C : ℝ}
    (hF : ∀ t ∈ Set.uIcc β b, HasDerivAt F (F1 t) t) (hF1 : ∀ t ∈ Set.uIcc β b, HasDerivAt F1 (F2 t) t)
    (h0 : |F β| ≤ C * G) (h1 : ∀ t ∈ Set.uIcc β b, |F1 t| ≤ C * G * Λ)
    (h2 : ∀ t ∈ Set.uIcc β b, |F2 t| ≤ C * G * Λ ^ 2) :
    Jet2 (F b) (F β) (F1 β) (b - β) G Λ C := by
  have hCG : 0 ≤ C * G := (abs_nonneg _).trans h0
  have hβ : β ∈ Set.uIcc β b := Set.left_mem_uIcc
  refine ⟨h0, h1 β hβ, ?_, ?_⟩
  · have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (fun t ht => (hF t ht).hasDerivWithinAt)
      (fun t ht => by rw [Real.norm_eq_abs]; exact h1 t ht) (convex_uIcc β b) hβ Set.right_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
    refine h.trans (le_of_eq ?_); ring
  · -- `|F1 t - F1 β| ≤ CGΛ²|b - β|` on `[β, b]`
    have hF1d : ∀ t ∈ Set.uIcc β b, |F1 t - F1 β| ≤ C * G * Λ ^ 2 * |b - β| := by
      intro t ht
      have hsub : Set.uIcc β t ⊆ Set.uIcc β b := Set.uIcc_subset_uIcc hβ ht
      have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun x hx => (hF1 x (hsub hx)).hasDerivWithinAt)
        (fun x hx => by rw [Real.norm_eq_abs]; exact h2 x (hsub hx)) (convex_uIcc β t) Set.left_mem_uIcc
        Set.right_mem_uIcc
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
      refine h.trans (mul_le_mul_of_nonneg_left (Set.abs_sub_left_of_mem_uIcc ht) (by positivity))
    have hg : ∀ t ∈ Set.uIcc β b, HasDerivAt (fun t => F t - t * F1 β) (F1 t - F1 β) t := fun t ht => by
      exact (hF t ht).sub ((hasDerivAt_id t).mul_const (F1 β)) |>.congr_deriv (by simp)
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (fun t ht => (hg t ht).hasDerivWithinAt)
      (fun t ht => by rw [Real.norm_eq_abs]; exact hF1d t ht) (convex_uIcc β b) hβ Set.right_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
    have e : F b - b * F1 β - (F β - β * F1 β) = F b - F β - (b - β) * F1 β := by ring
    rw [e] at h
    refine h.trans (le_of_eq ?_)
    rw [mul_pow]; ring

/-- **Taylor's formula for a linear statistic with jet coefficients**. -/
lemma abs_sum_jet_le {κ : Type*} (K : Finset κ) {c c0 c1 G e : κ → ℝ} {s Λ C α : ℝ} (hα : 0 ≤ α)
    (h : ∀ k ∈ K, Jet2 (c k) (c0 k) (c1 k) s (G k) Λ C) :
    α * |∑ k ∈ K, c k * e k| ≤ |∑ k ∈ K, (α * c0 k) * e k| + |s| * |∑ k ∈ K, (α * c1 k) * e k| +
      C * (Λ * |s|) ^ 2 * ∑ k ∈ K, (α * G k) * |e k| := by
  have e1 : ∑ k ∈ K, c k * e k = ∑ k ∈ K, c0 k * e k + s * ∑ k ∈ K, c1 k * e k +
      ∑ k ∈ K, (c k - c0 k - s * c1 k) * e k := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun k _ => by ring
  have hr : |∑ k ∈ K, (c k - c0 k - s * c1 k) * e k| ≤ ∑ k ∈ K, C * (Λ * |s|) ^ 2 * (G k * |e k|) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
    rw [abs_mul]
    calc |c k - c0 k - s * c1 k| * |e k| ≤ C * G k * (Λ * |s|) ^ 2 * |e k| :=
          mul_le_mul_of_nonneg_right (h k hk).h2 (abs_nonneg _)
      _ = _ := by ring
  rw [e1]
  have hs : |∑ k ∈ K, (α * c0 k) * e k| = α * |∑ k ∈ K, c0 k * e k| := by
    simp_rw [mul_assoc]; rw [← mul_sum, abs_mul, abs_of_nonneg hα]
  have hs1 : |∑ k ∈ K, (α * c1 k) * e k| = α * |∑ k ∈ K, c1 k * e k| := by
    simp_rw [mul_assoc]; rw [← mul_sum, abs_mul, abs_of_nonneg hα]
  have hs2 : ∑ k ∈ K, (α * G k) * |e k| = α * ∑ k ∈ K, G k * |e k| := by
    simp_rw [mul_assoc]; rw [← mul_sum]
  rw [hs, hs1, hs2, ← mul_sum] at *
  have := abs_add_three (∑ k ∈ K, c0 k * e k) (s * ∑ k ∈ K, c1 k * e k)
    (∑ k ∈ K, (c k - c0 k - s * c1 k) * e k)
  rw [abs_mul] at this
  calc α * |∑ k ∈ K, c0 k * e k + s * ∑ k ∈ K, c1 k * e k + ∑ k ∈ K, (c k - c0 k - s * c1 k) * e k|
      ≤ α * (|∑ k ∈ K, c0 k * e k| + |s| * |∑ k ∈ K, c1 k * e k| + C * (Λ * |s|) ^ 2 * ∑ k ∈ K, G k * |e k|) :=
        mul_le_mul_of_nonneg_left (this.trans (add_le_add le_rfl hr)) hα
    _ = _ := by ring

end GaussianLean
