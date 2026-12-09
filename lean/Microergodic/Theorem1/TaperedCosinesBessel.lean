import Mathlib
import Microergodic.Theorem1.BesselStep
import GaussianLean.Lattice.PSeries
import GaussianLean.Fourier.SchurBessel
import GaussianLean.Fourier.TaperedCosines
import GaussianLean.Fourier.DiagonalEntries
import Microergodic.Theorem1.Reduction

/-!
# Discharging the Bessel half of `ClassicalFacts.tapered_cosines` (hypothesis H5, first item)
(paper: singularity half of Theorem `thm:dichotomy`, *Bessel bound*, l.49–59)

`ClassicalFacts.tapered_cosines` (in `Microergodic/Theorem1/Reduction.lean`) asks, as its first item, for numbers `t_m` and a constant
`B_*` with `∑_{m ∈ s} t_m² ≤ B_* ‖𝒯 - I‖²_HS` for every finite set `s` of lattice indices with `|a m| ≥ K₀`.

Here we prove this item in a concrete Hilbert-space model: `H` is any real Hilbert space with a Hilbert basis `b`
(so `‖𝒜‖²_HS = hsSqWith b 𝒜`), `𝒜 : H →L[ℝ] H` is any bounded operator (`𝒯 - I` in the paper), and
`e_m ∈ H` are unit vectors (the normalized tapered cosines `𝐞_k = 𝒞^{1/2}ψ_k / Q_f(ψ_k)^{1/2}`, `k = a m`) whose
Gram matrix is the normalized cosine form:
`|⟨e_m, e_{m'}⟩| ≤ |Q_f(ψ_k, ψ_ℓ)| / √(Q_f(ψ_k) Q_f(ψ_ℓ))` with `Q_f(ψ_k,ψ_ℓ) = ∫ f ψ̂_k conj ψ̂_ℓ`.
This Gram identity is the only link that is not formalized (it is `⟨𝒞ψ, ψ'⟩ = ∫ f ψ̂ conj ψ̂'`, Fubini, plus the
definition of `𝐞_k`). Everything else — Lemma `lem:loc` for the tapered cosines (`normalized_cosGram_le`), the Schur
test (`bessel_of_row_sum`), the lattice row sums and the Hilbert–Schmidt step (`sum_diag_sq_le_bessel_hs`) — is proved.
The output has exactly the shape of the first item of `tapered_cosines`, with `t m = ⟨𝒜 e_m, e_m⟩`.
-/

open Real Finset GaussianLean
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace Microergodic

lemma latticePt_eq_gl (d : ℕ) (a : ℝ) (m : Fin d → ℤ) :
    latticePt d a m = GaussianLean.latticePt d a m := rfl

variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **The Bessel item of `tapered_cosines`**, from Lemma `lem:loc` and the Schur test. -/
theorem tapered_cosines_bessel {ι : Type*} (b : HilbertBasis ι ℝ H) (𝒜 : H →L[ℝ] H)
    {f : Freq d → ℝ} {c C s : ℝ} (hc : 0 < c) (hlow : ∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ f ω)
    (hup : ∀ ω, f ω ≤ C * (1 + ‖ω‖) ^ (-s)) (hf : MeasureTheory.AEStronglyMeasurable f)
    {A : Freq d → ℂ} (hA : GaussianLean.RapidDecay A) (hAc : Continuous A) (hA0 : ∃ η, A η ≠ 0)
    {a : ℝ} (ha : 0 < a) (e : (Fin d → ℤ) → H) (he : ∀ m, ‖e m‖ = 1)
    (hgram : ∀ m m', |⟪e m, e m'⟫| ≤
      ‖GaussianLean.cosForm f A (latticePt d a m) (latticePt d a m')‖ /
        √(GaussianLean.cosDiag f A (latticePt d a m) * GaussianLean.cosDiag f A (latticePt d a m'))) :
    ∃ K₀ : ℝ, ∃ B : ℝ≥0, ∀ S : Finset (Fin d → ℤ), (∀ m ∈ S, K₀ ≤ ‖latticePt d a m‖) →
      ∑ m ∈ S, ENNReal.ofReal (⟪𝒜 (e m), e m⟫ ^ 2) ≤ B * hsSqWith b 𝒜 := by
  set M : ℝ := d + 1
  have hM : (d : ℝ) < M := by simp [M]
  obtain ⟨R₀, K, hK0, hK⟩ := GaussianLean.normalized_cosGram_le hc hlow hup hf hA hAc hA0
    (M := M) (by positivity)
  set Bst : ℝ := 2 * K * GaussianLean.latticeConst d a M
  have hS0 : 0 ≤ GaussianLean.latticeConst d a M :=
    tsum_nonneg (fun j => rpow_nonneg (by positivity) _)
  have hB0 : 0 ≤ Bst := by positivity
  refine ⟨R₀, Bst.toNNReal, fun S hS => ?_⟩
  have hbes : ∀ x : H, ∑ m ∈ S, ⟪e m, x⟫ ^ 2 ≤ Bst * ‖x‖ ^ 2 := by
    intro x
    apply GaussianLean.bessel_of_row_sum e S hB0
    intro m hm
    calc ∑ m' ∈ S, |⟪e m, e m'⟫|
        ≤ ∑ m' ∈ S, K * ((1 + ‖GaussianLean.latticePt d a (m - m')‖) ^ (-M) +
            (1 + ‖GaussianLean.latticePt d a (m + m')‖) ^ (-M)) := by
          refine sum_le_sum fun m' hm' => ?_
          refine (hgram m m').trans ?_
          have h := (hK _ _ (hS m hm) (hS m' hm')).2
          rw [latticePt_eq_gl, latticePt_eq_gl, GaussianLean.latticePt_sub,
            GaussianLean.latticePt_add] at h
          exact h
      _ = K * (∑ m' ∈ S, (1 + ‖GaussianLean.latticePt d a (m - m')‖) ^ (-M) +
            ∑ m' ∈ S, (1 + ‖GaussianLean.latticePt d a (m + m')‖) ^ (-M)) := by
          rw [← sum_add_distrib, mul_sum]
      _ ≤ K * (GaussianLean.latticeConst d a M + GaussianLean.latticeConst d a M) :=
          mul_le_mul_of_nonneg_left (add_le_add (GaussianLean.row_sum_sub_le ha hM S m)
            (GaussianLean.row_sum_add_le ha hM S m)) hK0
      _ = Bst := by ring
  have := sum_diag_sq_le_bessel_hs b 𝒜 e he S hB0 hbes
  exact this

/-- **The field `ClassicalFacts.tapered_cosines`, from a Hilbert-space model.** For fixed `θ, θ', U`, suppose
`‖𝒯 - I‖²_HS` is realized as `hsSqWith b 𝒜` on a real Hilbert space, the normalized tapered cosines `e_m` have the
Gram matrix of the cosine form of `f_θ` with window `χ̂` (`hgram`), and the diagonal entries `t_m = ⟨𝒜 e_m, e_m⟩`
have the asymptotics of the paper (`hdiag`, the second item of the field). Then the conclusion of the field
`tapered_cosines` holds for `θ, θ', U` — the Bessel item being *proved* (from Lemma `lem:loc`, the Schur test and
the Hilbert–Schmidt step). -/
theorem tapered_cosines_of_model {Θ : Type*} (F : JetFamily Θ d) (hA : F.AssumptionA) (θ θ' : Θ)
    (hfm : MeasureTheory.AEStronglyMeasurable (F.f θ))
    {hs : ℝ≥0∞} {ι : Type*} (b : HilbertBasis ι ℝ H) (𝒜 : H →L[ℝ] H) (hhs : hs = hsSqWith b 𝒜)
    {A : Freq d → ℂ} (hAd : GaussianLean.RapidDecay A) (hAc : Continuous A) (hA0 : ∃ η, A η ≠ 0)
    {a : ℝ} (ha : 0 < a) (e : (Fin d → ℤ) → H) (he : ∀ m, ‖e m‖ = 1)
    (hgram : ∀ m m', |⟪e m, e m'⟫| ≤
      ‖GaussianLean.cosForm (F.f θ) A (latticePt d a m) (latticePt d a m')‖ /
        √(GaussianLean.cosDiag (F.f θ) A (latticePt d a m) *
          GaussianLean.cosDiag (F.f θ) A (latticePt d a m')))
    (hdiag : ∀ j ≤ F.J, (∀ i < j, ∀ y : Freq d, ‖y‖ = 1 → F.c θ i y = F.c θ' i y) →
        (∃ y : Freq d, ‖y‖ = 1 ∧ F.c θ j y ≠ F.c θ' j y) →
        ∃ C δ' K₁ : ℝ, 0 < δ' ∧ ∀ m : Fin d → ℤ, LexPos m → K₁ ≤ ‖latticePt d a m‖ →
          |⟪𝒜 (e m), e m⟫ - (F.c θ' j (dir (latticePt d a m)) - F.c θ j (dir (latticePt d a m))) /
              F.c θ 0 (dir (latticePt d a m)) * ‖latticePt d a m‖ ^ (-F.γ j)|
            ≤ C * ‖latticePt d a m‖ ^ (-F.γ j - δ')) :
    ∃ a : ℝ, 0 < a ∧ ∃ K₀ : ℝ, ∃ B : ℝ≥0, ∃ t : (Fin d → ℤ) → ℝ,
      (∀ s : Finset (Fin d → ℤ), (∀ m ∈ s, LexPos m ∧ K₀ ≤ ‖latticePt d a m‖) →
        ∑ m ∈ s, ENNReal.ofReal (t m ^ 2) ≤ B * hs) ∧
      (∀ j ≤ F.J, (∀ i < j, ∀ y : Freq d, ‖y‖ = 1 → F.c θ i y = F.c θ' i y) →
        (∃ y : Freq d, ‖y‖ = 1 ∧ F.c θ j y ≠ F.c θ' j y) →
        ∃ C δ' K₁ : ℝ, 0 < δ' ∧ ∀ m : Fin d → ℤ, LexPos m → K₁ ≤ ‖latticePt d a m‖ →
          |t m - (F.c θ' j (dir (latticePt d a m)) - F.c θ j (dir (latticePt d a m))) /
              F.c θ 0 (dir (latticePt d a m)) * ‖latticePt d a m‖ ^ (-F.γ j)|
            ≤ C * ‖latticePt d a m‖ ^ (-F.γ j - δ')) := by
  obtain ⟨c, C, hc, hC, hb⟩ := hA.bounds θ
  have hlow : ∀ ω, c * (1 + ‖ω‖) ^ (-(2 * F.β)) ≤ F.f θ ω := fun ω => by
    simpa [neg_mul] using (hb ω).1
  have hup : ∀ ω, F.f θ ω ≤ C * (1 + ‖ω‖) ^ (-(2 * F.β)) := fun ω => by
    simpa [neg_mul] using (hb ω).2
  obtain ⟨K₀, B, hB⟩ := tapered_cosines_bessel (f := F.f θ) (s := 2 * F.β) b 𝒜 hc hlow hup hfm
    hAd hAc hA0 ha e he hgram
  refine ⟨a, ha, K₀, B, fun m => ⟪𝒜 (e m), e m⟫, fun S hS => ?_, fun j hj h1 h2 => hdiag j hj h1 h2⟩
  rw [hhs]
  exact hB S fun m hm => (hS m hm).2

end Microergodic
