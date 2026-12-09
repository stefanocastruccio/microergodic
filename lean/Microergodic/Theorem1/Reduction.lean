import Mathlib
import GaussianLean.Lattice.PSeries
import Microergodic.Theorem1.SpectralJets

/-!
# Theorem `thm:dichotomy` (Jet dichotomy), conditional on the cited classical results
(paper: the paper Theorem `thm:dichotomy`; proof in "Proof of Theorem `thm:dichotomy`,
reduction and equivalence half" and "Singularity half of Theorem `thm:dichotomy`"; identification corollary:
the paper and l.39, abstract)

## What is formalized
The laws are honest Mathlib measures `P θ` on the path space `Path d = (ℝ^d → ℝ)` with its product σ-field, and
`P_θ|_D` is the restriction (`Measure.trim`) to `σ{Y(t) : t ∈ D}` (`sigmaOn D`). Equivalence and mutual singularity
are Mathlib's `≪` (both ways) and `⟂ₘ`.

The operator-theoretic objects of the paper are *not* constructed (Mathlib has no Hilbert–Schmidt operators, nor
the covariance operators of a Gaussian field on `L²(U)`). They enter only through the explicit hypothesis structure
`ClassicalFacts`, whose fields are the cited results (Feldman–Hájek, Skorokhod–Yadrenko) and the paper's own
analytic lemmas (Lemma `lem:loc`, Lemma `lem:smooth`, Lemma `lem:peetre`, the Schur/Bessel bound), stated exactly in
the form in which the proof uses them:
* `hsSq θ θ' U ∈ [0, ∞]` stands for `‖𝒯 - I‖²_HS` on `L²(U)` (`= ∞` if `𝒯 - I` is not Hilbert–Schmidt);
* `ft U` stands for the set `{ψ̂ : ψ ∈ L²(U)}` of Fourier transforms, used in condition (i);
* the numbers `t m` in `ClassicalFacts.tapered_cosines` stand for the diagonal entries
  `⟨(𝒯 - I) 𝐞_k, 𝐞_k⟩` on the normalized tapered cosines, `k = a m`, `a = 2π/L`.

Everything else the paper adds is checked by Lean: (i) from Assumption `ass:A`; `∫ r² < ∞` from equal jets, (B1)
and `2γ_{J+1} > d`; the choice of the first differing coefficient `j*` and `2γ_{j*} ≤ d`; the evenness of the jet
coefficients (from uniqueness); the cone in `{ω₁ > 0}` on which `|Δc/c₀| ≥ c'`; the lower bound
`|t_k| ≥ (c'/2)|k|^{-γ*}`; the divergence of `∑ |k|^{-2γ*}` over the lattice points of the cone
(`not_summable_cone`); the passage of equivalence to smaller and of singularity to larger index sets; and the
logical assembly. The identification corollary (microergodic ⇔ function of the jet) and "consistently estimable
⇒ function of the jet" are proved from the theorem.
-/

open Real Finset Filter Topology MeasureTheory Bornology GaussianLean
open scoped ENNReal NNReal

namespace Microergodic

variable {d : ℕ}

/-- Paths `t ↦ Y(t)` of a real field on `ℝ^d` (spatial index; we reuse the Euclidean type `Freq d`). -/
abbrev Path (d : ℕ) := Freq d → ℝ

/-- `σ{Y(t) : t ∈ D}` on path space. -/
def sigmaOn (D : Set (Freq d)) : MeasurableSpace (Path d) :=
  MeasurableSpace.comap (fun ω : Path d => fun t : D => ω t) MeasurableSpace.pi

lemma sigmaOn_le (D : Set (Freq d)) : sigmaOn D ≤ (MeasurableSpace.pi : MeasurableSpace (Path d)) :=
  (show Measurable (fun ω : Path d => fun t : D => ω t) from
    measurable_pi_iff.2 fun t => measurable_pi_apply (t : Freq d)).comap_le

lemma sigmaOn_mono {D D' : Set (Freq d)} (h : D ⊆ D') : sigmaOn D ≤ sigmaOn D' := by
  have hcomp : (fun ω : Path d => fun t : D => ω t) =
      (fun x : D' → ℝ => fun t : D => x ⟨t.1, h t.property⟩) ∘
        (fun ω : Path d => fun t : D' => ω t) := rfl
  unfold sigmaOn
  rw [hcomp, ← MeasurableSpace.comap_comp]
  apply MeasurableSpace.comap_mono
  exact (measurable_pi_iff.2 fun t => measurable_pi_apply (⟨t.1, h t.property⟩ : D')).comap_le

/-- `P_θ|_D`: the law restricted to `σ{Y(t) : t ∈ D}`. -/
noncomputable def restrictLaw (P : Θ → Measure (Path d)) (θ : Θ) (D : Set (Freq d)) :
    @Measure (Path d) (sigmaOn D) :=
  (P θ).trim (sigmaOn_le D)

/-- `P_θ|_D` and `P_θ'|_D` are equivalent (mutually absolutely continuous). -/
def LawEquiv (P : Θ → Measure (Path d)) (θ θ' : Θ) (D : Set (Freq d)) : Prop :=
  restrictLaw P θ D ≪ restrictLaw P θ' D ∧ restrictLaw P θ' D ≪ restrictLaw P θ D

/-- `P_θ|_D` and `P_θ'|_D` are mutually singular. -/
def LawSingular (P : Θ → Measure (Path d)) (θ θ' : Θ) (D : Set (Freq d)) : Prop :=
  restrictLaw P θ D ⟂ₘ restrictLaw P θ' D

/-- "Equivalence passes to smaller index sets" (the paper). -/
theorem LawEquiv.mono {P : Θ → Measure (Path d)} {θ θ' : Θ} {D D' : Set (Freq d)} (hDD' : D ⊆ D')
    (h : LawEquiv P θ θ' D') : LawEquiv P θ θ' D := by
  unfold LawEquiv restrictLaw at *
  have e : ∀ θ'', (P θ'').trim (sigmaOn_le D) = ((P θ'').trim (sigmaOn_le D')).trim (sigmaOn_mono hDD') :=
    fun θ'' => trim_trim.symm
  rw [e θ, e θ']
  exact ⟨h.1.trim _, h.2.trim _⟩

/-- "Singularity passes to larger index sets" (the paper). -/
theorem LawSingular.mono {P : Θ → Measure (Path d)} {θ θ' : Θ} {D D' : Set (Freq d)} (hDD' : D ⊆ D')
    (h : LawSingular P θ θ' D) : LawSingular P θ θ' D' := by
  unfold LawSingular restrictLaw at *
  obtain ⟨s, hs, h1, h2⟩ := h
  have hs' : MeasurableSet[sigmaOn D'] s := sigmaOn_mono hDD' s hs
  refine ⟨s, hs', ?_, ?_⟩
  · rw [trim_measurableSet_eq _ hs'] at *
    rwa [trim_measurableSet_eq _ hs] at h1
  · rw [trim_measurableSet_eq _ hs'.compl]
    rwa [trim_measurableSet_eq _ hs.compl] at h2

/-- For probability measures, equivalence and singularity exclude each other. -/
theorem not_lawEquiv_and_lawSingular {P : Θ → Measure (Path d)} [∀ θ, IsProbabilityMeasure (P θ)]
    {θ θ' : Θ} {D : Set (Freq d)} (he : LawEquiv P θ θ' D) (hs : LawSingular P θ θ' D) : False := by
  have h0 := Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular he.1 hs
  have h1 : restrictLaw P θ D Set.univ = 1 := by
    unfold restrictLaw
    rw [trim_measurableSet_eq _ (@MeasurableSet.univ _ (sigmaOn D))]; simp
  rw [h0] at h1
  simp at h1

/-! ### Condition (i) of the Feldman–Hájek theorem from Assumption `ass:A` -/

/-- The quadratic form `Q_f(ψ) = ∫ f |ψ̂|² dω`, written in terms of `g = ψ̂`. -/
noncomputable def spectralForm (f : Freq d → ℝ) (g : Freq d → ℂ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (f ω) * ‖g ω‖ₑ ^ 2

/-- Condition (i): `c Q_f(ψ) ≤ Q_{f'}(ψ) ≤ c⁻¹ Q_f(ψ)` for all `ψ ∈ L²(U)` (`g = ψ̂ ∈ G`). -/
def NormEquiv (f f' : Freq d → ℝ) (G : Set (Freq d → ℂ)) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ g ∈ G, ENNReal.ofReal c * spectralForm f g ≤ spectralForm f' g ∧
    spectralForm f' g ≤ ENNReal.ofReal c⁻¹ * spectralForm f g

/-- Assumption `ass:A` gives condition (i) (the paper: "`c ≤ f_θ'/f_θ ≤ c⁻¹`, which gives (i)"). -/
theorem normEquiv_of_assumptionA {Θ : Type*} (F : JetFamily Θ d) (hA : F.AssumptionA) (θ θ' : Θ)
    (G : Set (Freq d → ℂ)) : NormEquiv (F.f θ) (F.f θ') G := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hb₁⟩ := hA.bounds θ
  obtain ⟨c₂, C₂, hc₂, hC₂, hb₂⟩ := hA.bounds θ'
  set c := min (c₂ / C₁) (c₁ / C₂)
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  -- pointwise comparison
  have hlow : ∀ ω, c * F.f θ ω ≤ F.f θ' ω := by
    intro ω
    have hp : 0 < (1 + ‖ω‖) ^ (-2 * F.β) := Real.rpow_pos_of_pos (by positivity) _
    calc c * F.f θ ω ≤ c₂ / C₁ * (C₁ * (1 + ‖ω‖) ^ (-2 * F.β)) := by
          apply mul_le_mul (min_le_left _ _) (hb₁ ω).2 ((by positivity : (0:ℝ) < c₁ * _).le.trans (hb₁ ω).1)
          positivity
      _ = c₂ * (1 + ‖ω‖) ^ (-2 * F.β) := by field_simp
      _ ≤ F.f θ' ω := (hb₂ ω).1
  have hup : ∀ ω, F.f θ' ω ≤ c⁻¹ * F.f θ ω := by
    intro ω
    have hp : 0 < (1 + ‖ω‖) ^ (-2 * F.β) := Real.rpow_pos_of_pos (by positivity) _
    have hcinv : C₂ / c₁ ≤ c⁻¹ := by
      rw [le_inv_comm₀ (by positivity) hc, inv_div]; exact min_le_right _ _
    calc F.f θ' ω ≤ C₂ * (1 + ‖ω‖) ^ (-2 * F.β) := (hb₂ ω).2
      _ = C₂ / c₁ * (c₁ * (1 + ‖ω‖) ^ (-2 * F.β)) := by field_simp
      _ ≤ c⁻¹ * F.f θ ω := by
          apply mul_le_mul hcinv (hb₁ ω).1 (by positivity) (by positivity)
  refine ⟨c, hc, fun g _ => ⟨?_, ?_⟩⟩
  · unfold spectralForm
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro ω
    dsimp only
    rw [← mul_assoc, ← ENNReal.ofReal_mul hc.le]
    gcongr
    exact hlow ω
  · unfold spectralForm
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro ω
    dsimp only
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.2 hc).le]
    gcongr
    exact hup ω

/-! ### The hypotheses: cited results and paper lemmas -/

/-- Lexicographically positive integer vectors: `𝒦₊` is the lexicographically positive half of `Λ \ {0}`
("Localized coefficients"). -/
def LexPos (m : Fin d → ℤ) : Prop := ∃ i : Fin d, 0 < m i ∧ ∀ j : Fin d, j < i → m j = 0

/-- **The external inputs of the proof of Theorem `thm:dichotomy`**, for a family `F`, laws `P`, Fourier-transform
sets `ft U = {ψ̂ : ψ ∈ L²(U)}` and `hsSq θ θ' U = ‖𝒯 - I‖²_HS` on `L²(U)` (`⊤` if not Hilbert–Schmidt).
Each field names its source. Only bounded open `U` occur, as in the paper. -/
structure ClassicalFacts {Θ : Type*} (F : JetFamily Θ d) (P : Θ → Measure (Path d))
    (ft : Set (Freq d) → Set (Freq d → ℂ)) (hsSq : Θ → Θ → Set (Freq d) → ℝ≥0∞) : Prop where
  /-- **Feldman–Hájek dichotomy** for Gaussian processes: the laws on `U` are equivalent or mutually singular.
  [Ibragimov–Rozanov 1978, Ch. III; Bogachev 1998, Theorem 6.4.6]. Cited at the paper. -/
  fh_dichotomy : ∀ θ θ' U, IsOpen U → IsBounded U → LawEquiv P θ θ' U ∨ LawSingular P θ θ' U
  /-- **Feldman–Hájek criterion, sufficiency**: (i) and `𝒯 - I` Hilbert–Schmidt give equivalence.
  [Ibragimov–Rozanov 1978, Ch. III; Bogachev 1998, Theorem 6.4.6], transported to `L²(U)` by the paper's reduction
  (the paper; paper argument, not formalized). -/
  fh_equiv : ∀ θ θ' U, IsOpen U → IsBounded U → NormEquiv (F.f θ) (F.f θ') (ft U) →
    hsSq θ θ' U < ⊤ → LawEquiv P θ θ' U
  /-- **Feldman–Hájek criterion, necessity**: equivalence forces `𝒯 - I` to be Hilbert–Schmidt.
  [Ibragimov–Rozanov 1978, Ch. III; Bogachev 1998, Theorem 6.4.6] + the same reduction. -/
  fh_hs : ∀ θ θ' U, IsOpen U → IsBounded U → LawEquiv P θ θ' U → hsSq θ θ' U < ⊤
  /-- **Pointwise bound on `𝒲` ⇒ `‖𝒯 - I‖²_HS ≤ C_U ∫ r²`**, `r = f_θ'/f_θ - 1`, under Assumption `ass:A`.
  Paper: proof of Theorem `thm:fisher`(b), items 1–2, with `s_Δ` replaced by `r` (l.96–120; uses Lemma `lem:peetre`); the quantitative form of [Skorokhod–Yadrenko 1973, Lemma §2 and Theorem 4].
  Paper lemma, not formalized here. -/
  hs_le : ∀ θ θ' U, IsOpen U → IsBounded U →
    ∃ C : ℝ≥0, hsSq θ θ' U ≤ C * ∫⁻ ω, ENNReal.ofReal ((F.f θ' ω / F.f θ ω - 1) ^ 2)
  /-- **Tapered cosines: Bessel bound and diagonal asymptotics** (paper lemma, not formalized here).
  For bounded open nonempty `U` there are a lattice scale `a = 2π/L > 0`, a cutoff `K₀`, a constant `B_*` and
  numbers `t_m = ⟨(𝒯 - I)𝐞_k, 𝐞_k⟩` (`k = a m`) such that
  * (*Bessel bound*, from Lemma `lem:loc` and the Schur test)
    `∑_{m ∈ s} t_m² ≤ B_* ‖𝒯 - I‖²_HS` for every finite set `s` of `m ∈ 𝒦₊` with `|k| ≥ K₀`
    (its abstract Hilbert-space half, "frame inequality for `𝐞_k` ⇒ this bound", is proved in
    `Microergodic/Theorem1/BesselStep.lean`, `sum_diag_sq_le_bessel_hs`; the frame inequality itself is the paper lemma);
  * (*diagonal entries*, from Lemmas `lem:loc`, `lem:smooth`, `lem:peetre` and (B1))
    if `c_i(θ,·) = c_i(θ',·)` for `i < j` and `c_j(θ,·) ≠ c_j(θ',·)` (`j = j*`, `j ≤ J`), then
    `t_m = (Δc(k/|k|)/c₀(θ,k/|k|)) |k|^{-γ_j} + O(|k|^{-γ_j-δ'})` for some `δ' > 0`. -/
  tapered_cosines : ∀ θ θ' U, IsOpen U → IsBounded U → U.Nonempty →
    ∃ a : ℝ, 0 < a ∧ ∃ K₀ : ℝ, ∃ B : ℝ≥0, ∃ t : (Fin d → ℤ) → ℝ,
      (∀ s : Finset (Fin d → ℤ), (∀ m ∈ s, LexPos m ∧ K₀ ≤ ‖latticePt d a m‖) →
        ∑ m ∈ s, ENNReal.ofReal (t m ^ 2) ≤ B * hsSq θ θ' U) ∧
      (∀ j ≤ F.J, (∀ i < j, ∀ y : Freq d, ‖y‖ = 1 → F.c θ i y = F.c θ' i y) →
        (∃ y : Freq d, ‖y‖ = 1 ∧ F.c θ j y ≠ F.c θ' j y) →
        ∃ C δ' K₁ : ℝ, 0 < δ' ∧ ∀ m : Fin d → ℤ, LexPos m → K₁ ≤ ‖latticePt d a m‖ →
          |t m - (F.c θ' j (dir (latticePt d a m)) - F.c θ j (dir (latticePt d a m))) /
              F.c θ 0 (dir (latticePt d a m)) * ‖latticePt d a m‖ ^ (-F.γ j)|
            ≤ C * ‖latticePt d a m‖ ^ (-F.γ j - δ'))

/-! ### The two halves -/

section Halves

variable {Θ : Type*} (F : JetFamily Θ d) {P : Θ → Measure (Path d)}
  {ft : Set (Freq d) → Set (Freq d → ℂ)} {hsSq : Θ → Θ → Set (Freq d) → ℝ≥0∞}

/-- **Equivalence half of Theorem `thm:dichotomy`.** -/
theorem lawEquiv_of_jetEq (hA : F.AssumptionA) (hB : F.AssumptionB1)
    (H : ClassicalFacts F P ft hsSq) {θ θ' : Θ} {D : Set (Freq d)} (hD : IsBounded D)
    (hjet : F.JetEq θ θ') : LawEquiv P θ θ' D := by
  obtain ⟨ρ, hρ⟩ := hD.subset_ball (0 : Freq d)
  set U := Metric.ball (0 : Freq d) ρ
  have hUo : IsOpen U := Metric.isOpen_ball
  have hUb : IsBounded U := Metric.isBounded_ball
  obtain ⟨C, hC⟩ := H.hs_le θ θ' U hUo hUb
  have hint := F.lintegral_ratio_sq_lt_top hA hB hjet
  have hfin : hsSq θ θ' U < ⊤ :=
    lt_of_le_of_lt hC (ENNReal.mul_lt_top ENNReal.coe_lt_top hint)
  exact (H.fh_equiv θ θ' U hUo hUb (normEquiv_of_assumptionA F hA θ θ' _) hfin).mono hρ

/-- **Singularity half of Theorem `thm:dichotomy`.** -/
theorem lawSingular_of_not_jetEq (hB : F.AssumptionB1)
    (heven : ∀ θ ω, F.f θ (-ω) = F.f θ ω)
    (H : ClassicalFacts F P ft hsSq) {θ θ' : Θ} {D : Set (Freq d)} (hD : IsBounded D)
    (hint : (interior D).Nonempty) (hjet : ¬ F.JetEq θ θ') : LawSingular P θ θ' D := by
  classical
  set U := interior D
  have hUo : IsOpen U := isOpen_interior
  have hUb : IsBounded U := hD.subset interior_subset
  rcases H.fh_dichotomy θ θ' U hUo hUb with heq | hsing
  swap
  · exact hsing.mono interior_subset
  exfalso
  have hfin := H.fh_hs θ θ' U hUo hUb heq
  obtain ⟨a, ha, K₀, B, t, hBes, hAsym⟩ := H.tapered_cosines θ θ' U hUo hUb hint
  -- the first differing jet coefficient `j*`
  have hex : ∃ j, j ≤ F.J ∧ ∃ y : Freq d, ‖y‖ = 1 ∧ F.c θ j y ≠ F.c θ' j y := by
    unfold JetFamily.JetEq at hjet
    push Not at hjet
    obtain ⟨j, hj, y, hy, hne⟩ := hjet
    exact ⟨j, hj, y, hy, hne⟩
  have hspec := Nat.find_spec hex
  have hmin : ∀ i < Nat.find hex, ¬ (i ≤ F.J ∧ ∃ y : Freq d, ‖y‖ = 1 ∧ F.c θ i y ≠ F.c θ' i y) :=
    fun i hi => Nat.find_min hex hi
  generalize Nat.find hex = js at hspec hmin
  obtain ⟨hjsJ, hjsy⟩ := hspec
  have hprev : ∀ i < js, ∀ y : Freq d, ‖y‖ = 1 → F.c θ i y = F.c θ' i y := by
    intro i hi y hy
    have := hmin i hi
    push Not at this
    exact this (by omega) y hy
  obtain ⟨C, δ', K₁, hδ', hasym⟩ := hAsym js hjsJ hprev hjsy
  -- `2 γ_{j*} ≤ d`
  have hγ : 2 * F.γ js ≤ d := by
    rcases Nat.lt_or_eq_of_le hjsJ with h | h
    · have := hB.exponents.lt_of_lt js F.J h (by omega)
      linarith [hB.exponents.gamma_J_le]
    · rw [h]; exact hB.exponents.gamma_J_le
  -- `d ≥ 1`
  obtain ⟨y₀, hy₀, -⟩ := id hjsy
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h
      have : y₀ = 0 := Subsingleton.elim _ _
      rw [this, norm_zero] at hy₀; exact absurd hy₀ zero_ne_one
    · exact h
  set i₀ : Fin d := ⟨0, hd⟩
  -- the cone
  set Δ : Freq d → ℝ := fun y => F.c θ' js y - F.c θ js y
  have hΔcont : ContinuousOn Δ (Metric.sphere 0 1) :=
    (hB.coeff_cont θ' js hjsJ).sub (hB.coeff_cont θ js hjsJ)
  have hΔeven : ∀ y : Freq d, ‖y‖ = 1 → Δ (-y) = Δ y := by
    intro y hy
    simp only [Δ]
    rw [F.coeff_even hB.exponents (heven θ') (hB.expansion θ') js hjsJ y hy,
      F.coeff_even hB.exponents (heven θ) (hB.expansion θ) js hjsJ y hy]
  have hΔne : ∃ y : Freq d, ‖y‖ = 1 ∧ Δ y ≠ 0 := by
    obtain ⟨y, hy, hne⟩ := hjsy
    exact ⟨y, hy, sub_ne_zero.2 (Ne.symm hne)⟩
  obtain ⟨V, hVo, hVcone, ⟨v, hvV, hv0⟩, c', hc', hV⟩ :=
    exists_cone i₀ hΔcont (hB.coeff_cont θ 0 (Nat.zero_le _)) (hB.c0_pos θ) hΔeven hΔne
  -- the cutoff where the error term is at most half the leading term
  have hev : ∀ᶠ x : ℝ in atTop, (|C| + 1) * x ^ (-δ') < c' / 2 := by
    have := (tendsto_rpow_neg_atTop hδ').const_mul (|C| + 1)
    rw [mul_zero] at this
    exact this.eventually (gt_mem_nhds (by positivity))
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.1 hev
  set R := max (max K₀ K₁) (max R₁ 1)
  set S : Set (Fin d → ℤ) := {m | LexPos m ∧ K₀ ≤ ‖latticePt d a m‖}
  have hlex : ∀ m, latticePt d a m ∈ V → LexPos m := by
    intro m hm
    have h0 := (hV _ hm).2.1
    rw [latticePt_apply] at h0
    have : (0 : ℝ) < (m i₀ : ℝ) := pos_of_mul_pos_right h0 ha.le
    refine ⟨i₀, by exact_mod_cast this, fun j hj => ?_⟩
    exact absurd hj (by simp [i₀, Fin.lt_def])
  have hSmem : ∀ m, latticePt d a m ∈ V → R ≤ ‖latticePt d a m‖ → m ∈ S := by
    intro m hm hR
    exact ⟨hlex m hm, le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR⟩
  -- the lower bound `|t_m| ≥ (c'/2) |k|^{-γ*}` on the cone
  have hlow : ∀ m, latticePt d a m ∈ V → R ≤ ‖latticePt d a m‖ →
      c' / 2 * ‖latticePt d a m‖ ^ (-F.γ js) ≤ |t m| := by
    intro m hm hR
    set k := latticePt d a m
    have hK₁ : K₁ ≤ ‖k‖ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR
    have hR₁' : R₁ ≤ ‖k‖ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hR
    have h1 : 1 ≤ ‖k‖ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hR
    have hkpos : 0 < ‖k‖ := by linarith
    have ha' := hasym m (hlex m hm) hK₁
    have hG := (hV k hm).2.2
    have hpow : 0 < ‖k‖ ^ (-F.γ js) := Real.rpow_pos_of_pos hkpos _
    have hsplit : ‖k‖ ^ (-F.γ js - δ') = ‖k‖ ^ (-F.γ js) * ‖k‖ ^ (-δ') := by
      rw [sub_eq_add_neg, Real.rpow_add hkpos]
    have herr : C * ‖k‖ ^ (-F.γ js - δ') ≤ c' / 2 * ‖k‖ ^ (-F.γ js) := by
      rw [hsplit]
      have := hR₁ ‖k‖ hR₁'
      have hCabs : C ≤ |C| + 1 := by linarith [le_abs_self C]
      have hδpos : 0 < ‖k‖ ^ (-δ') := Real.rpow_pos_of_pos hkpos _
      calc C * (‖k‖ ^ (-F.γ js) * ‖k‖ ^ (-δ')) ≤ (|C| + 1) * (‖k‖ ^ (-F.γ js) * ‖k‖ ^ (-δ')) :=
            mul_le_mul_of_nonneg_right hCabs (by positivity)
        _ = ‖k‖ ^ (-F.γ js) * ((|C| + 1) * ‖k‖ ^ (-δ')) := by ring
        _ ≤ ‖k‖ ^ (-F.γ js) * (c' / 2) := mul_le_mul_of_nonneg_left this.le hpow.le
        _ = c' / 2 * ‖k‖ ^ (-F.γ js) := by ring
    set L := (F.c θ' js (dir k) - F.c θ js (dir k)) / F.c θ 0 (dir k) * ‖k‖ ^ (-F.γ js)
    have hL : c' * ‖k‖ ^ (-F.γ js) ≤ |L| := by
      simp only [L, abs_mul, abs_of_pos hpow]
      exact mul_le_mul_of_nonneg_right hG hpow.le
    have := abs_sub_abs_le_abs_sub L (t m)
    rw [abs_sub_comm] at this
    linarith
  -- the diagonal series diverges on `S` ...
  have hdiv := not_summable_cone ha hVo hVcone hvV hv0 hγ R S hSmem t (by positivity : 0 < c' / 2)
    hlow
  -- ... but the Bessel bound and `‖𝒯 - I‖_HS < ∞` make it converge
  apply hdiv
  have hBfin : (B : ℝ≥0∞) * hsSq θ θ' U ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top hfin.ne
  apply summable_of_sum_le (c := ((B : ℝ≥0∞) * hsSq θ θ' U).toReal)
  · intro m
    by_cases hm : m ∈ S
    · rw [Set.indicator_of_mem hm]; positivity
    · rw [Set.indicator_of_notMem hm]
      exact le_rfl
  · intro u
    have hfil : ∑ m ∈ u, S.indicator (fun m => t m ^ 2) m = ∑ m ∈ u.filter (· ∈ S), t m ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hm : m ∈ S
      · rw [Set.indicator_of_mem hm, if_pos hm]
      · rw [Set.indicator_of_notMem hm, if_neg hm]
    rw [hfil]
    have hb := hBes (u.filter (· ∈ S)) (fun m hm => (Finset.mem_filter.1 hm).2)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun m _ => sq_nonneg (t m))] at hb
    exact (ENNReal.ofReal_le_iff_le_toReal hBfin).1 hb

end Halves

/-! ### Theorem `thm:dichotomy` -/

/-- **Theorem `thm:dichotomy` (Jet dichotomy)**, conditional on `ClassicalFacts`.
Let the family satisfy Assumption `ass:A` and (B1) of Assumption `ass:B`, with even spectral densities (the field
is real), and let `D ⊆ ℝ^d` be bounded. If `M_d(θ) = M_d(θ')`, then `P_θ|_D` and `P_θ'|_D` are equivalent. If
`M_d(θ) ≠ M_d(θ')` and `D` has nonempty interior, they are mutually singular. -/
theorem jet_dichotomy {Θ : Type*} (F : JetFamily Θ d) (hA : F.AssumptionA) (hB : F.AssumptionB1)
    (heven : ∀ θ ω, F.f θ (-ω) = F.f θ ω)
    {P : Θ → Measure (Path d)} {ft : Set (Freq d) → Set (Freq d → ℂ)}
    {hsSq : Θ → Θ → Set (Freq d) → ℝ≥0∞} (H : ClassicalFacts F P ft hsSq)
    (θ θ' : Θ) {D : Set (Freq d)} (hD : IsBounded D) :
    (F.jetMap θ = F.jetMap θ' → LawEquiv P θ θ' D) ∧
      (F.jetMap θ ≠ F.jetMap θ' → (interior D).Nonempty → LawSingular P θ θ' D) := by
  refine ⟨fun h => lawEquiv_of_jetEq F hA hB H hD ((F.jetMap_eq_iff θ θ').1 h), fun h hint => ?_⟩
  exact lawSingular_of_not_jetEq F hB heven H hD hint (fun h' => h ((F.jetMap_eq_iff θ θ').2 h'))

/-- Theorem `thm:dichotomy` as a pair of equivalences, for probability laws and `D` bounded with nonempty interior:
`P_θ|_D ≡ P_θ'|_D ⇔ M_d(θ) = M_d(θ')` and `P_θ|_D ⟂ P_θ'|_D ⇔ M_d(θ) ≠ M_d(θ')`. -/
theorem jet_dichotomy_iff {Θ : Type*} (F : JetFamily Θ d) (hA : F.AssumptionA) (hB : F.AssumptionB1)
    (heven : ∀ θ ω, F.f θ (-ω) = F.f θ ω)
    {P : Θ → Measure (Path d)} [∀ θ, IsProbabilityMeasure (P θ)] {ft : Set (Freq d) → Set (Freq d → ℂ)}
    {hsSq : Θ → Θ → Set (Freq d) → ℝ≥0∞} (H : ClassicalFacts F P ft hsSq)
    (θ θ' : Θ) {D : Set (Freq d)} (hD : IsBounded D) (hint : (interior D).Nonempty) :
    (LawEquiv P θ θ' D ↔ F.jetMap θ = F.jetMap θ') ∧
      (LawSingular P θ θ' D ↔ F.jetMap θ ≠ F.jetMap θ') := by
  have h := jet_dichotomy F hA hB heven H θ θ' hD
  refine ⟨⟨fun he => ?_, h.1⟩, ⟨fun hs he => ?_, fun hne => h.2 hne hint⟩⟩
  · by_contra hne
    exact not_lawEquiv_and_lawSingular he (h.2 hne hint)
  · exact not_lawEquiv_and_lawSingular (h.1 he) hs

/-! ### Identification: microergodic parameters are exactly the functions of the jet -/

/-- A parameter function `g` is **microergodic** on `D` if different values give mutually singular laws on `D`
(the paper). -/
def IsMicroergodic {Θ α : Type*} (P : Θ → Measure (Path d)) (D : Set (Freq d)) (g : Θ → α) : Prop :=
  ∀ θ θ', g θ ≠ g θ' → LawSingular P θ θ' D

/-- **Microergodic ⇔ function of the `d`-jet** (abstract), from
Theorem `thm:dichotomy`, for probability laws and `D` bounded with nonempty interior. -/
theorem isMicroergodic_iff_factorsThrough_jet {Θ α : Type*} (F : JetFamily Θ d) (hA : F.AssumptionA)
    (hB : F.AssumptionB1) (heven : ∀ θ ω, F.f θ (-ω) = F.f θ ω)
    {P : Θ → Measure (Path d)} [∀ θ, IsProbabilityMeasure (P θ)] {ft : Set (Freq d) → Set (Freq d → ℂ)}
    {hsSq : Θ → Θ → Set (Freq d) → ℝ≥0∞} (H : ClassicalFacts F P ft hsSq)
    {D : Set (Freq d)} (hD : IsBounded D) (hint : (interior D).Nonempty) (g : Θ → α) :
    IsMicroergodic P D g ↔ Function.FactorsThrough g F.jetMap := by
  constructor
  · intro hg θ θ' hj
    by_contra hne
    exact not_lawEquiv_and_lawSingular ((jet_dichotomy F hA hB heven H θ θ' hD).1 hj) (hg θ θ' hne)
  · intro hfac θ θ' hne
    apply (jet_dichotomy F hA hB heven H θ θ' hD).2 _ hint
    intro hj
    exact hne (hfac hj)

/-! ### Consistency ⇒ function of the jet -/

end Microergodic
