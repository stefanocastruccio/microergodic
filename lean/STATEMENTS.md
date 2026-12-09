# Paper statements and their Lean counterparts

For every numbered statement of the paper and its supplement (Theorem 5 in two parts), this file shows the paper's
statement (LaTeX source), the Lean statement of the corresponding theorem of `Microergodic/Paper.lean`, the library theorem(s)
that prove it, and one line on any difference in form. Lean certifies that each Lean statement is proved from the
definitions of the library (with only the standard axioms, see `AXIOMS.txt`); whether the Lean statement says what the paper
says is checked by reading the two side by side. The definitions used in the statements (`JetFamily`, `AssumptionA`,
`AssumptionB_paper`, `ContModelPaper`, `ContModelD`, `GridModelPaperC2W`, `GridModelDW`, `MeasOffB`, …) are in the files named below.

**Measurability clause of Assumption D.** Theorem 4 (`thm:unknownbeta`), Proposition `prop:onestep` and Theorem 5(b) use
`MeasOffB` (`Microergodic/Theorem4/MeasOffB.lean`): (β′, ω) ↦ b_j(ω; β′) is jointly measurable for β′ ∉ 𝓑. This is the last
clause of the paper's Assumption D; it makes the one-step estimator, evaluated at the random pilot β̃, a random variable. It holds trivially when 𝓑 = ℝ and is proved for the Matérn
family (Corollary 4 and its grid form use no extra hypothesis).

## Contents

- [Theorem 1 (Jet dichotomy) (`thm:dichotomy`)](#thm-dichotomy)
- [Theorem 2 (Fisher information along the jet) (`thm:fisher`)](#thm-fisher)
- [Theorem 3 (Asymptotic normality) (`thm:clt`)](#thm-clt)
- [Corollary 1 (Matérn in every dimension) (`cor:materall`)](#cor-materall)
- [Corollary 2 (Matérn range in d = 4) (`cor:matern`)](#cor-matern)
- [Corollary 3 (Other families) (`cor:families`)](#cor-families)
- [Theorem 4 (Unknown smoothness) (`thm:unknownbeta`)](#thm-unknownbeta)
- [Corollary 4 (Matérn, d = 4, unknown smoothness) (`cor:materbeta`)](#cor-materbeta)
- [Theorem 5(a) (Observations on a grid, known smoothness) (`thm:grid`)](#thm-grid-a)
- [Theorem 5(b) (Observations on a grid, unknown smoothness) (`thm:grid`)](#thm-grid-b)
- [Supplement, Lemma (Peetre) (`lem:peetre`)](#lem-peetre)
- [Supplement, Lemma (Localization) (`lem:loc`)](#lem-loc)
- [Supplement, Lemma (Smoothing preserves symbols) (`lem:smooth`)](#lem-smooth)
- [Supplement, Lemma (Local stationarity) (`lem:locstat`)](#lem-locstat)
- [Supplement, Lemma (Lattice sums) (`lem:lattice`)](#lem-lattice)
- [Supplement, Lemma (Riemann sums and the matrix G) (`lem:G`)](#lem-G)
- [Supplement, Lemma (No concentration) (`lem:noconc`)](#lem-noconc)
- [Supplement, Lemma (CLT for Gaussian quadratic forms) (`lem:qf`)](#lem-qf)
- [Supplement, Proposition (oscillating kernel) (`prop:oscill`)](#prop-oscill)
- [Supplement, Lemma (Pilot estimator) (`lem:pilot`)](#lem-pilot)
- [Supplement, Lemma (Ratio pilot) (`lem:ratiopilot`)](#lem-ratiopilot)
- [Supplement, Proposition (one-step estimator) (`prop:onestep`)](#prop-onestep)
- [Supplement, Lemma (Discrete taper) (`lem:disctaper`)](#lem-disctaper)
- [Supplement, Lemma (Aliased symbols) (`lem:alias`)](#lem-alias)
- [Supplement, Lemma (Gridded smoothness regressor) (`lem:gridlambda`)](#lem-gridlambda)
- [Supplement, Lemma (Gridded ratio pilot) (`lem:gridpilot`)](#lem-gridpilot)
- [Supplement, Corollary (Other families, full statement) (`cor:familiesfull`)](#cor-familiesfull)
- [Supplement, Lemma (Homogeneous symbol estimate) (`lem:homog`)](#lem-homog)
- [Supplement, Lemma (Power terms) (`lem:power`)](#lem-power)
- [Supplement, Proposition (Generalized Cauchy) (`prop:gc`)](#prop-gc)

<a id="thm-dichotomy"></a>
## Theorem 1 (Jet dichotomy) — `thm:dichotomy`

**Paper:**

```latex
Let the family $\{f_\theta\}$ satisfy Assumption~\ref{ass:A} and part (B1) of Assumption~\ref{ass:B}, let $\theta,\theta'\in\Theta$, and let
$D\subset\R^d$ be bounded. If
$M_d(\theta)=M_d(\theta')$, then $P_\theta|_D$ and $P_{\theta'}|_D$ are equivalent. If $M_d(\theta)\ne M_d(\theta')$ and $D$ has nonempty
interior, they are mutually singular.
```

**Lean** (`Microergodic.Paper.thm_dichotomy`):

```lean
theorem thm_dichotomy
    {d : ℕ}
    {Θ : Type u_1}
    {F : JetFamily Θ d}
    (hA : F.AssumptionA)
    (hB : F.AssumptionB_paper)
    (heven : ∀ (θ : Θ) (ω : Freq d), F.f θ (-ω) = F.f θ ω)
    (hmeas : ∀ (θ : Θ), Measurable (F.f θ))
    (θ : Θ)
    (θ' : Θ)
    {D : Set (Freq d)}
    (hD : Bornology.IsBounded D) :
    (F.jetMap θ = F.jetMap θ' →
        LawEquiv
          (fieldLawOfDensity F.f (integrable_of_assumptionA F hA fun (θ : Θ) => Measurable.aestronglyMeasurable (hmeas θ)))
          θ θ' D) ∧
      (F.jetMap θ ≠ F.jetMap θ' →
        (interior D).Nonempty →
          LawSingular
            (fieldLawOfDensity F.f
              (integrable_of_assumptionA F hA fun (θ : Θ) => Measurable.aestronglyMeasurable (hmeas θ)))
            θ θ' D) := …
```

**Proved by:** `Microergodic.thm_dichotomy_paper` (`Microergodic/Theorem1/JetDichotomy.lean`).

**Difference in form:** Assumption B is used in the form `AssumptionB_paper` (C² coefficients on the sphere, c₀ > 0, (B1)); evenness and measurability of f_θ, implicit in the paper, are explicit hypotheses. P_θ|_D is the Gaussian field law (Kolmogorov construction on ℝ^{ℝ^d}, covariance ∫cos(ω·x)f_θ(ω)dω) restricted to σ{Y(t) : t ∈ D}; equivalence is mutual absolute continuity, singularity is Mathlib's `⟂ₘ`.

<a id="thm-fisher"></a>
## Theorem 2 (Fisher information along the jet) — `thm:fisher`

**Paper:**

```latex
Let the family $\{f_\theta\}$ satisfy Assumption~\ref{ass:A} and part (B1) of Assumption~\ref{ass:B}, and let $\theta\in\Theta$. Let $s_\Delta=\partial_\Delta f_\theta/f_\theta$, and
assume that $\partial_\Delta f_\theta$ is even (as it is when it is the derivative of the even densities $f_{\theta+s\Delta}$), that $|s_\Delta|\le C$, and that for $|\omega|\ge1$
$\partial_\Delta f_\theta(\omega)=\sum_{j=0}^J\partial_\Delta c_j(\theta,\omega/|\omega|)|\omega|^{-2\beta-\gamma_j}+R_{\Delta}(\omega)$ with
$\partial_\Delta c_j(\theta,\cdot)\in C^2(S^{d-1})$ and $|R_\Delta(\omega)|\le C|\omega|^{-2\beta-\gamma_{J+1}}$; the $\partial_\Delta c_j$ are defined by this expansion. Here
$\partial_\Delta M_d(\theta)=(\partial_\Delta c_0,\dots,\partial_\Delta c_J)$; no positivity of $\partial_\Delta c_0$ is required.
\begin{enumerate}
\item[(a)] If $\partial_\Delta M_d(\theta)\neq0$ then $\mathcal I_\infty(\theta)[\Delta]=\infty$.
\item[(b)] If $\partial_\Delta M_d(\theta)=0$ then $\mathcal I_\infty(\theta)[\Delta]\le C_D\int(\partial_\Delta\log f_\theta)^2d\omega<\infty$, where $C_D$
depends on $D$ and on $\theta$ (through $f_\theta$), but not on $\Delta$.
\end{enumerate}
```

**Lean** (`Microergodic.Paper.thm_fisher`):

```lean
theorem thm_fisher :
  (∀ {d : ℕ}
      {Θ : Type u_1}
      {F : JetFamily Θ d}
      (hA : F.AssumptionA)
      (hB : F.AssumptionB_paper)
      {θ : Θ}
      (hfe : ∀ (ω : Freq d), F.f θ (-ω) = F.f θ ω)
      (hfm : Measurable (F.f θ))
      {g : Freq d → ℝ}
      (hgm : Measurable g)
      (hge : ∀ (ω : Freq d), g (-ω) = g ω)
      {Ks : ℝ}
      (hg : ∀ (ω : Freq d), |g ω| ≤ Ks * F.f θ ω)
      {dc : ℕ → Freq d → ℝ}
      (hexp : F.IsExpansion g dc)
      (hdc : CoeffFamilyC2 F.J dc)
      {D : Set (Freq d)}
      (hD : Bornology.IsBounded D)
      (hDo : IsOpen D)
      [x20 : IsFiniteMeasure (spectralMeasure volume (F.f θ))]
      [x21 : IsFiniteMeasure (volume.restrict D)],
      have 𝒜 :=
        sqrtA (spectralMeasure volume (F.f θ)) volume D hDo (Measurable.aestronglyMeasurable (Measurable.div hgm hfm))
          (ae_abs_div_le hA hfm hgm hg);
      IsL2Whitening volume D volume (F.f θ) g (sqrtJ (spectralMeasure volume (F.f θ)) (volume.restrict D)) 𝒜 ∧
        ((∃ j ≤ F.J, ∃ (y : Freq d), ‖y‖ = 1 ∧ dc j y ≠ 0) → D.Nonempty → 2⁻¹ * hsNormSq 𝒜 = ∞) ∧
          ((∀ j ≤ F.J, ∀ (y : Freq d), ‖y‖ = 1 → dc j y = 0) →
            ∃ (CD : ℝ≥0),
              2⁻¹ * hsNormSq 𝒜 ≤ ↑CD * ∫⁻ (ω : Freq d), ENNReal.ofReal ((g ω / F.f θ ω) ^ 2) ∧
                ∫⁻ (ω : Freq d), ENNReal.ofReal ((g ω / F.f θ ω) ^ 2) < ∞)) ∧
  (∀ {d : ℕ}
      {Θ : Type u_1}
      {F : JetFamily Θ d}
      (hA : F.AssumptionA)
      (hB : F.AssumptionB_paper)
      {θ : Θ}
      (hfe : ∀ (ω : Freq d), F.f θ (-ω) = F.f θ ω)
      (hfm : Measurable (F.f θ))
      {D : Set (Freq d)}
      (hD : Bornology.IsBounded D)
      (hDo : IsOpen D),
      ∃ (CD : ℝ≥0),
        ∀ {g : Freq d → ℝ},
          Measurable g →
            (∀ (ω : Freq d), g (-ω) = g ω) →
              ∀ {Ks : ℝ},
                (∀ (ω : Freq d), |g ω| ≤ Ks * F.f θ ω) →
                  ∀ {dc : ℕ → Freq d → ℝ},
                    F.IsExpansion g dc →
                      CoeffFamilyC2 F.J dc →
                        (∀ j ≤ F.J, ∀ (y : Freq d), ‖y‖ = 1 → dc j y = 0) →
                          ∀ {H : Type u} [inst : NormedAddCommGroup H] [inst_1 : InnerProductSpace ℝ H]
                            [inst_2 : CompleteSpace H] (J : ↥(Lp ℝ 2 (volume.restrict D)) →ₗ[ℝ] H) (A : H →L[ℝ] H),
                            IsL2Whitening volume D volume (F.f θ) g J A →
                              2⁻¹ * hsNormSq A ≤ ↑CD * ∫⁻ (ω : Freq d), ENNReal.ofReal ((g ω / F.f θ ω) ^ 2) ∧
                                ∫⁻ (ω : Freq d), ENNReal.ofReal ((g ω / F.f θ ω) ^ 2) < ∞) := …
```

**Proved by:** `Microergodic.thm_fisher_L2_sqrt` (`Microergodic/Theorem2/SquareRootForm.lean`), `Microergodic.thm_fisher_L2_uniform` (`Microergodic/Theorem2/L2OperatorForm.lean`).

**Difference in form:** 𝓘_∞(θ)[Δ] = ½‖𝒞_θ^{-1/2}(∂_Δ𝒞_θ)𝒞_θ^{-1/2}‖²_HS in the paper's L²(D) operator form, with 𝒞^{1/2} the literal square root (`sqrtA`, `sqrtJ`; the first conjunct also states that this is an L²(D) whitening, `IsL2Whitening`). ∂_Δf_θ enters as a measurable even g with |g| ≤ K f_θ and C² expansion coefficients (`CoeffFamilyC2`); D is bounded and open. The second conjunct is part (b) with C_D chosen before Δ (for every L²(D) whitening), as in the paper.

<a id="thm-clt"></a>
## Theorem 3 (Asymptotic normality) — `thm:clt`

**Paper:**

```latex
For the path of $Y$ observed on $D$, under Assumptions~\ref{ass:A}--\ref{ass:C}, with a basis compatible with $\theta$, $K_0>0$ and $\chi$ fixed,
as $N\to\infty$,
\[
D_N^{1/2}(\hat\mu_N-\mu)\ \Rightarrow\ \mathcal N\big(0,\ \mu_0^2\,\kappa_\chi\,G^{-1}\big).
\]
Let $\tilde e_i=e_i/e_0$ and $\Upsilon_{ij}=\langle\tilde e_i,\tilde e_j\rangle/(\|\tilde e_i\|\,\|\tilde e_j\|)$, where
$\langle u,w\rangle=\int_{S^{d-1}}u(y)w(y)\,d\sigma(y)$ integrates over all directions with the surface measure $\sigma$ of the unit sphere
(arc length for $d=2$, area for $d=3$), and $\|u\|^2=\langle u,u\rangle$. Then for $\gamma_i,\gamma_j<d/2$
\[
G_{ij}=\Upsilon_{ij}\,\frac{\sqrt{(d-2\gamma_i)(d-2\gamma_j)}}{d-\gamma_i-\gamma_j},
\]
and, if $\gamma_J=d/2$, $G_{iJ}=G_{Ji}=\mathbf 1\{i=J\}$. Moreover
\[
D_{N,jj}\sim \tfrac12\|\tilde e_j\|^2\,(L/2\pi)^d\times
\begin{cases} N^{d-2\gamma_j}/(d-2\gamma_j), & \gamma_j<d/2,\\ \log N, & \gamma_j=d/2.\end{cases}
\]
In the isotropic case $\Upsilon_{ij}=1$ and $\|\tilde e_j\|^2=|S^{d-1}|$.
Given the direction functions $e_i$, the limiting covariance does not depend on the nuisance values used in the basis (and $e_i$ is determined by $\theta$, up to a scalar factor that does not affect $G$, whenever $c_i(\theta)\ne0$); these enter only through the
centering $\mu=T^{-\top}c(\theta)$. The estimator $\hat c=T^\top\hat\mu_N$ of the amplitudes (in the isotropic case, of the jet) has the same limit: $D_N^{1/2}(\hat c-c)\Rightarrow\mathcal N(0,\mu_0^2\kappa_\chi G^{-1})$.
```

**Lean** (`Microergodic.Paper.thm_clt`):

```lean
theorem thm_clt
    {d : ℕ}
    {J : ℕ}
    (D : ContDesign d J)
    (f : Freq d → ℝ)
    (μ : Fin (J + 1) → ℝ)
    (e : Fin (J + 1) → Freq d → ℝ)
    (β : ℝ)
    (γ : Fin (J + 1) → ℝ)
    (γR : ℝ)
    (M : ContModelPaper D f μ e β γ γR)
    [x11 : IsFiniteMeasure (spectralMeasure volume f)]
    {Ω' : Type u_1}
    {mΩ' : MeasurableSpace Ω'}
    {P' : Measure Ω'}
    [x15 : IsProbabilityMeasure P']
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 1))}
    (hY : HasLaw Y (multivariateGaussian 0 ((μ 0 ^ 2 * D.kappa) • (contG e γ)⁻¹)) P') :
    (contG e γ).PosDef ∧
      TendstoInDistribution
        (fun (N : ℕ) (ω : Freq d → ℝ) =>
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) D.a)) (WithLp.toLp 2 (D.est (spectralMeasure volume f) N ω) - WithLp.toLp 2 μ))
        atTop Y (fun (x : ℕ) => gaussianField (spectralMeasure volume f)) P' := …
```

**Proved by:** `Microergodic.thm_clt_full2` (`Microergodic/Theorem3/AsymptoticNormality.lean`).

**Difference in form:** Model `ContModelPaper` (Assumptions A–C, taper and design) with `AssC2` (C² direction functions, b_j C² on |ω| > 1); (B2) in the global form |∇f| ≤ C(1+|ω|)^{-1}f, f differentiable on |ω| > 1; the frequency cutoff is a general R_N → ∞ (the paper's N); data are the tapered Fourier coefficients of the field `gaussianField (spectralMeasure volume f)`.

<a id="cor-materall"></a>
## Corollary 1 (Matérn in every dimension) — `cor:materall`

**Paper:**

```latex
Let $f_\theta(\omega)=C_\nu\phi(\alpha^2+|\omega|^2)^{-\beta}$, where $C_\nu=\Gamma(\nu+d/2)/\{\pi^{d/2}\Gamma(\nu)\}$, $\phi=\sigma^2\alpha^{2\nu}$, $\beta=\nu+d/2$ and $\nu>0$ known. For $|\omega|>\alpha$,
\[
f_\theta(\omega)=C_\nu\phi\sum_{j\ge0}\binom{-\beta}{j}\alpha^{2j}|\omega|^{-2\beta-2j},
\]
a convergent expansion whose remainders satisfy the symbol bounds of Assumption~\ref{ass:B}. Thus $\gamma_j=2j$, and the $d$-jet is
$c_j=C_\nu\phi\binom{-\beta}{j}\alpha^{2j}$ for $j\le d/4$. Consequently:
\begin{enumerate}
\item \emph{Identifiability} (Theorem~\ref{thm:dichotomy}, on a domain with nonempty interior, $\alpha,\sigma^2>0$). For $d\le3$ the jet is $c_0=C_\nu\phi$, so only $\phi=\sigma^2\alpha^{2\nu}$ is microergodic
[Zhang2004]. For $d\ge4$ it contains $c_1=-C_\nu\beta\phi\alpha^2$, so $\alpha$, and hence $\sigma^2$, is microergodic: $d=4$
[Pillai2026], $d\ge5$ [Anderes2010]. For $d\ge8$ the jet also contains $c_2$, but
$c_2$ is again a function of $(\phi,\alpha^2)$: all parameters are already microergodic from $d=4$ on, and larger jets identify nothing new.
\item \emph{Estimation} (Theorem~\ref{thm:clt}, with basis $b_j=(\alpha_b^2+|\omega|^2)^{-\beta-j}$). $\hat\phi$ converges at rate $N^{-d/2}$
in every dimension. $\hat\alpha^2=\alpha_b^2-\hat\mu_1/(\beta\hat\mu_0)$ converges at rate $(\log N)^{-1/2}$ for $d=4$
(Corollary~\ref{cor:matern}), and at rate $N^{-(d/2-2)}$ for $5\le d\le7$, with asymptotic variance
$\kappa_\chi[G^{-1}]_{11}/(\beta^2D_{N,11})$, by Theorem~\ref{thm:clt} and the delta method (the error of $\hat\mu_0$ is of smaller order). For $d\ge8$ the jet is
over-identified: $\hat\alpha^2$ can be taken from $\hat\mu_1/\hat\mu_0$, which converges at rate $N^{-(d/2-2)}$, and could be combined with
$\hat\mu_2/\hat\mu_0$; we do not pursue the optimal combination.
\end{enumerate}
```

**Lean** (`Microergodic.Paper.cor_materall`):

```lean
theorem cor_materall :
  (∀ {d : ℕ}
      {ν : ℝ}
      (hd : 0 < d)
      (hd3 : d ≤ 3)
      (hν : 0 < ν)
      (θ : MatParam)
      (θ' : MatParam)
      {D : Set (Freq d)}
      (hD : Bornology.IsBounded D)
      (hDi : (interior D).Nonempty),
      (LawEquiv (maternLaw d hν) θ θ' D ↔ MatParam.φ ν θ = MatParam.φ ν θ') ∧
        (LawSingular (maternLaw d hν) θ θ' D ↔ MatParam.φ ν θ ≠ MatParam.φ ν θ')) ∧
  (∀ {d : ℕ}
      {ν : ℝ}
      (hd4 : 4 ≤ d)
      (hν : 0 < ν)
      (θ : MatParam)
      (θ' : MatParam)
      {D : Set (Freq d)}
      (hD : Bornology.IsBounded D)
      (hDi : (interior D).Nonempty),
      (LawEquiv (maternLaw d hν) θ θ' D ↔ θ = θ') ∧ (LawSingular (maternLaw d hν) θ θ' D ↔ θ ≠ θ')) ∧
  (∀ {d : ℕ}
      {ν : ℝ}
      (hν : 0 < ν)
      (θ : MatParam)
      (y : Freq d),
      (maternFam d ν).c θ 2 y = (ν + ↑d / 2 + 1) / (2 * (ν + ↑d / 2)) * (maternFam d ν).c θ 1 y ^ 2 / (maternFam d ν).c θ 0 y) ∧
  (∀ {d : ℕ}
      {ν : ℝ}
      (hd : (0 : ℕ) < d)
      (hν : (0 : ℝ) < ν)
      (θ : MatParam)
      {αb2 : ℝ}
      (hA : (0 : ℝ) < αb2)
      (D : ContDesign d (d / (4 : ℕ)))
      (hD : D.Admissible)
      (hb : D.b = mBasis αb2 (d / (4 : ℕ)) (ν + (↑d : ℝ) / (2 : ℝ))),
      haveI := maternFam_isFinite (d := d) hν θ
      IsBigOP (fun (x : ℕ) => gaussianField (spectralMeasure volume ((maternFam d ν).f θ))) atTop
        (fun (N : ℕ) (ω : Freq d → ℝ) =>
          D.est (spectralMeasure volume ((maternFam d ν).f θ)) N ω (0 : Fin (d / (4 : ℕ) + (1 : ℕ))) / maternCnu d ν -
            MatParam.φ ν θ)
        fun (N : ℕ) => D.R N ^ (-((↑d : ℝ) / (2 : ℝ)))) ∧
  (∀ {d : ℕ}
      {ν : ℝ}
      (hd5 : (5 : ℕ) ≤ d)
      (hd7 : d ≤ (7 : ℕ))
      (hν : (0 : ℝ) < ν)
      (θ : MatParam)
      {αb2 : ℝ}
      (hA : (0 : ℝ) < αb2)
      (D : ContDesign d (1 : ℕ))
      (hD : D.Admissible)
      (hb : D.b = mBasis αb2 (1 : ℕ) (ν + (↑d : ℝ) / (2 : ℝ)))
      {Ω' : Type u_1}
      {mΩ' : MeasurableSpace Ω'}
      {P' : Measure Ω'}
      [x15 : IsProbabilityMeasure P']
      {Z : Ω' → ℝ}
      (hZ : HasLaw Z
        (gaussianReal (0 : ℝ)
          (D.kappa * (contG (mDir (d := d) (1 : ℕ)) (mGamma (1 : ℕ)))⁻¹ (1 : Fin ((1 : ℕ) + (1 : ℕ))) (1 : Fin ((1 : ℕ) + (1 : ℕ))) /
              (ν + (↑d : ℝ) / (2 : ℝ)) ^ (2 : ℕ)).toNNReal)
        P'),
      haveI := maternFam_isFinite (d := d) hν θ
      TendstoInDistribution
          (fun (N : ℕ) (ω : Freq d → ℝ) =>
            √(gramDiag (D.K N) D.a (1 : Fin ((1 : ℕ) + (1 : ℕ)))) *
              (αb2 -
                  D.est (spectralMeasure volume ((maternFam d ν).f θ)) N ω (1 : Fin ((1 : ℕ) + (1 : ℕ))) /
                    ((ν + (↑d : ℝ) / (2 : ℝ)) *
                      D.est (spectralMeasure volume ((maternFam d ν).f θ)) N ω (0 : Fin ((1 : ℕ) + (1 : ℕ)))) -
                θ.α ^ (2 : ℕ)))
          atTop Z (fun (x : ℕ) => gaussianField (spectralMeasure volume ((maternFam d ν).f θ))) P' ∧
        ∃ c > (0 : ℝ),
          Tendsto (fun (N : ℕ) => (D.R N)⁻¹ ^ ((↑d : ℝ) - (4 : ℝ)) * gramDiag (D.K N) D.a (1 : Fin ((1 : ℕ) + (1 : ℕ)))) atTop
            (𝓝 c)) := …
```

**Proved by:** `Microergodic.cor_materall_ident_le3` (`Microergodic/Families/MaternAllDimensions.lean`), `Microergodic.cor_materall_ident_ge4` (`Microergodic/Families/MaternAllDimensions.lean`), `Microergodic.cor_materall_c2` (`Microergodic/Families/MaternAllDimensions.lean`), `Microergodic.cor_materall_phi_rate` (`Microergodic/Families/RemainingClaims.lean`), `Microergodic.cor_materall_range_design` (`Microergodic/Families/AnyDesign.lean`).

**Difference in form:** Proved for the Matérn family itself (Assumptions A–B verified). Identification parts: microergodicity in the sense of Theorem 1 on a bounded D with nonempty interior. Estimation parts: any admissible continuous design with the basis (α_b² + |ω|²)^{-β-j}, rates in the design's cutoff R_N (the paper's N); the rate of φ̂ is stated as O_P(R_N^{-d/2}).

<a id="cor-matern"></a>
## Corollary 2 (Matérn range in d = 4) — `cor:matern`

**Paper:**

```latex
In the setting of Theorem~\ref{thm:clt} (continuous data on $D$, fixed taper $\chi$, $K_0>0$, frequency cutoff $N$), let $d=4$, $\nu>0$, $\beta=\nu+2$, and use the basis $b_j=(\alpha_b^2+|\omega|^2)^{-\beta-j}$, $j=0,1$, with a fixed $\alpha_b>0$. Then
$\gamma_1=2=d/2$, $\mu_0=C_\nu\phi$ with $\phi=\sigma^2\alpha^{2\nu}$, and
$\mu_1=-\mu_0\beta(\alpha^2-\alpha_b^2)$. The estimator $\hat\alpha^2=\alpha_b^2-\hat\mu_1/(\beta\hat\mu_0)$ satisfies
\[
\sqrt{\log N}\,(\hat\alpha^2-\alpha^2)\ \Rightarrow\ \mathcal N\Big(0,\ \frac{16\pi^2\int\chi^4}{\beta^2(\int\chi^2)^2}\Big).
\]
```

**Lean** (`Microergodic.Paper.cor_matern`):

```lean
theorem cor_matern
    {A : ℝ}
    {C0 : ℝ}
    {α2 : ℝ}
    {ν : ℝ}
    (hA : 0 < A)
    (hC : 0 < C0)
    (hα : 0 < α2)
    (hν : 0 < ν)
    (D : ContDesign 4 1)
    (hD : D.Admissible)
    (hcube : ChiCube D)
    (hb : D.b = mBasis A 1 (ν + 2))
    {Ω' : Type u_1}
    {mΩ' : MeasurableSpace Ω'}
    {P' : Measure Ω'}
    [x16 : IsProbabilityMeasure P']
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z
      (gaussianReal 0 ((16 * π ^ 2 * ∫ (x : Freq 4), D.χ x ^ 4) / ((ν + 2) ^ 2 * (∫ (x : Freq 4), D.χ x ^ 2) ^ 2)).toNNReal)
      P') :
    haveI := matern_isFinite hA hC hα hν
    contG (mDir (d := 4) 1) (mGamma 1) = 1 ∧
      D.kappa = kappaChi D.χ D.L ∧
        Tendsto (fun (N : ℕ) => gramDiag (D.K N) D.a 1 / Real.log (D.R N)) atTop (𝓝 (π ^ 2 * (D.L / (2 * π)) ^ 4)) ∧
          TendstoInDistribution
            (fun (N : ℕ) (ω : Freq 4 → ℝ) =>
              √(Real.log (D.R N)) *
                (A -
                    D.est (spectralMeasure volume (mDensity C0 α2 (ν + 2))) N ω 1 /
                      ((ν + 2) * D.est (spectralMeasure volume (mDensity C0 α2 (ν + 2))) N ω 0) -
                  α2))
            atTop Z (fun (x : ℕ) => gaussianField (spectralMeasure volume (mDensity C0 α2 (ν + 2)))) P' := …
```

**Proved by:** `Microergodic.cor_matern_matern_design` (`Microergodic/Families/AnyDesign.lean`).

**Difference in form:** For the Matérn field (d = 4) and any admissible design whose taper is supported in a cube of side L (`ChiCube`); conclusion: G = 1, κ = κ_χ, D_{N,11}/log R_N → π²(L/2π)⁴ and √log R_N(α̂² − α²) ⇒ N(0, 16π²∫χ⁴/((ν+2)²(∫χ²)²)).

<a id="cor-families"></a>
## Corollary 3 (Other families) — `cor:families`

**Paper:**

```latex
Theorems~\ref{thm:dichotomy} and~\ref{thm:clt} apply to the following families (full statements and conditions in Section~\ref{app:details}):
\begin{enumerate}
\item \emph{Generalized Cauchy} $\sigma^2(1+(|x|/a)^\delta)^{-\beta_c/\delta}$, with variance $\sigma^2$, range $a$, and $\delta\in(0,2)$ and $\beta_c>d$
known, so that $\beta=(d+\delta)/2$: $\sigma^2$ and $a$ are separately microergodic, and
asymptotically normal estimators exist, if and only if some $j\ge2$ has $(j-1)\delta\le d/2$ and $j\delta\notin2\mathbb N$; otherwise only
$\sigma^2a^{-\delta}$ is microergodic, as found by [BevilacquaFaouzi2019] for $\delta\in(d/2,2)$, $d\le3$; this case also
includes $\delta=1$ in $d=2$ and $d=3$, where the $j=2$ term is smooth and absent.
\item \emph{Mat\'ern mixtures} $\sum_lw_l\sigma_l^2M(\nu_l,\alpha_l)$ with known $\nu_l$, where $M(\nu,\alpha)$ is the Mat\'ern correlation with
smoothness $\nu$ and inverse range $\alpha$: the microergodic parameters are the functions of the jet coefficients, each
coefficient estimable at the rate of its relative order, including the boundary case $d=4$ of the unit-gap setting of [MixtureIdent2023].
\item \emph{Geometric anisotropy} $C_\nu\phi(\alpha^2+|A\omega|^2)^{-\beta}$: the jet identifies $\phi^{-1/\beta}A^\top A$ in every dimension and
$\alpha^{-2}A^\top A$ when $d\ge4$. With the shape $\Omega=A^\top A/|\det A|^{2/d}$ known, the basis $b_j=(\alpha_b^2+\omega^\top\Omega\omega)^{-\beta-j}$ is
compatible, and in $d=4$ the estimator of $\alpha^2/|\det A|^{2/d}$ has the limit of Corollary~\ref{cor:matern}.
\end{enumerate}
```

**Lean** (`Microergodic.Paper.cor_families`):

```lean
theorem cor_families :
  (∀ {d : ℕ}
      {δ : ℝ}
      {βc : ℝ}
      (hd : 0 < d)
      (hδ : 0 < δ)
      (h2 : δ < 2)
      (hβd : ↑d < βc)
      {D : Set (Freq d)}
      (hD : Bornology.IsBounded D)
      (hDi : (interior D).Nonempty)
      {X : Type u_1}
      (g : GCParam → X),
      IsMicroergodic (gcLawU hd hδ h2 hβd) D g ↔
        ∀ (θ θ' : GCParam), (∀ (j : ℕ), GCJet (↑d) δ j → gcCoef d δ βc θ j = gcCoef d δ βc θ' j) → g θ = g θ') ∧
  (∀ {d : ℕ}
      {δ : ℝ}
      {βc : ℝ}
      (hd : 0 < d)
      (hδ : 0 < δ)
      (h2 : δ < 2)
      (hβd : ↑d < βc)
      (θ : GCParam)
      {j : ℕ}
      (hj2 : 2 ≤ j)
      (hj : GCJet (↑d) δ j)
      {k : Fin ((gcFam d δ βc).J + 1)}
      (hk : gcGamma d δ ↑k = gcO δ j)
      (D : ContDesign d (gcFam d δ βc).J)
      (hD : D.Admissible)
      (hb : D.b = brkBasis (gcFam d δ βc).β (gcGam d δ βc))
      [x17 : IsFiniteMeasure (spectralMeasure volume (gcF d δ βc θ))]
      {Ω' : Type u_1}
      {mΩ' : MeasurableSpace Ω'}
      {P' : Measure Ω'}
      [x21 : IsProbabilityMeasure P']
      {Za : Ω' → ℝ}
      {Zs : Ω' → ℝ}
      (hZa : HasLaw Za
        (gaussianReal 0
          (toNNReal
            ((gradient (gcRangeEst d δ βc j) !₂[gcJet d δ βc θ 0, gcJet d δ βc θ ↑k]).ofLp 1 ^ 2 *
              (gcJet d δ βc θ 0 ^ 2 * D.kappa * (contG (mDir (d := d) (gcFam d δ βc).J) (gcGam d δ βc))⁻¹ k k))))
        P')
      (hZs : HasLaw Zs
        (gaussianReal 0
          (toNNReal
            ((gradient (gcVarEst d δ βc j) !₂[gcJet d δ βc θ 0, gcJet d δ βc θ ↑k]).ofLp 1 ^ 2 *
              (gcJet d δ βc θ 0 ^ 2 * D.kappa * (contG (mDir (d := d) (gcFam d δ βc).J) (gcGam d δ βc))⁻¹ k k))))
        P'),
      k ≠ 0 ∧
        Tendsto (fun (N : ℕ) => gramDiag (D.K N) D.a k) atTop atTop ∧
          TendstoInDistribution
              (fun (N : ℕ) (ω : Freq d → ℝ) =>
                √(gramDiag (D.K N) D.a k) *
                  (gcRangeEst d δ βc j
                      !₂[D.est (spectralMeasure volume (gcF d δ βc θ)) N ω 0, D.est (spectralMeasure volume (gcF d δ βc θ)) N ω k] -
                    ↑θ.2))
              atTop Za (fun (x : ℕ) => gaussianField (spectralMeasure volume (gcF d δ βc θ))) P' ∧
            TendstoInDistribution
              (fun (N : ℕ) (ω : Freq d → ℝ) =>
                √(gramDiag (D.K N) D.a k) *
                  (gcVarEst d δ βc j
                      !₂[D.est (spectralMeasure volume (gcF d δ βc θ)) N ω 0, D.est (spectralMeasure volume (gcF d δ βc θ)) N ω k] -
                    ↑θ.1))
              atTop Zs (fun (x : ℕ) => gaussianField (spectralMeasure volume (gcF d δ βc θ))) P') ∧
  (∀ {L : ℕ}
      {d : ℕ}
      {ν : Fin (L + 1) → ℝ}
      (hν : ∀ (l : Fin (L + 1)), 0 < ν l)
      (h0 : ∀ (l : Fin (L + 1)), ν 0 ≤ ν l)
      (hd : 0 < d)
      (θ : MixParam L)
      (θ' : MixParam L)
      {D : Set (Freq d)}
      (hD : Bornology.IsBounded D)
      (hDi : (interior D).Nonempty),
      (LawEquiv (mixLaw d ν hν h0) θ θ' D ↔ ∀ k ≤ #(mixS d ν) - 1, mixJet d ν θ k = mixJet d ν θ' k) ∧
        (LawSingular (mixLaw d ν hν h0) θ θ' D ↔ ¬∀ k ≤ #(mixS d ν) - 1, mixJet d ν θ k = mixJet d ν θ' k)) ∧
  (∀ {d : ℕ}
      {ν : ℝ}
      (hd : 0 < d)
      (hν : 0 < ν)
      (θ : AnisoParam d)
      (θ' : AnisoParam d)
      {D : Set (Freq d)}
      (hD : Bornology.IsBounded D)
      (hDi : (interior D).Nonempty),
      (LawEquiv (anisoLaw d hν) θ θ' D ↔
          AnisoParam.M0 (ν + ↑d / 2) θ = AnisoParam.M0 (ν + ↑d / 2) θ' ∧ (4 ≤ d → θ.M1 = θ'.M1)) ∧
        (LawSingular (anisoLaw d hν) θ θ' D ↔
          ¬(AnisoParam.M0 (ν + ↑d / 2) θ = AnisoParam.M0 (ν + ↑d / 2) θ' ∧ (4 ≤ d → θ.M1 = θ'.M1)))) ∧
  (∀ {ν : ℝ}
      (hν : 0 < ν)
      (θ : AnisoParam 4)
      {B : Matrix (Fin 4) (Fin 4) ℝ}
      (hB : B.det ≠ 0)
      (hΩ : (Bᵀ * B).det = 1)
      {s : ℝ}
      (hs : 0 < s)
      (hshape : θ.Aᵀ * θ.A = s • (Bᵀ * B))
      {αb2 : ℝ}
      (hA : 0 < αb2)
      (D : ContDesign 4 1)
      (hD : D.Admissible)
      (hcube : ChiCube D)
      (hb : D.b = aBasis (bEquiv B hB) αb2 1 (ν + 2))
      [x16 : IsFiniteMeasure (spectralMeasure volume ((anisoFam 4 ν).f θ))]
      {Ω' : Type u_1}
      {mΩ' : MeasurableSpace Ω'}
      {P' : Measure Ω'}
      [x20 : IsProbabilityMeasure P']
      {Z : Ω' → ℝ}
      (hZ : HasLaw Z
        (gaussianReal 0 ((16 * π ^ 2 * ∫ (x : Freq 4), D.χ x ^ 4) / ((ν + 2) ^ 2 * (∫ (x : Freq 4), D.χ x ^ 2) ^ 2)).toNNReal)
        P'),
      contG (aDir (bEquiv B hB) 1 (ν + 2)) (mGamma 1) = 1 ∧
        D.kappa = kappaChi D.χ D.L ∧
          Tendsto (fun (N : ℕ) => gramDiag (D.K N) D.a 1 / Real.log (D.R N)) atTop (𝓝 (π ^ 2 * (D.L / (2 * π)) ^ 4)) ∧
            TendstoInDistribution
              (fun (N : ℕ) (ω : Freq 4 → ℝ) =>
                √(Real.log (D.R N)) *
                  (αb2 -
                      D.est (spectralMeasure volume ((anisoFam 4 ν).f θ)) N ω 1 /
                        ((ν + 2) * D.est (spectralMeasure volume ((anisoFam 4 ν).f θ)) N ω 0) -
                    θ.α ^ 2 / s))
              atTop Z (fun (x : ℕ) => gaussianField (spectralMeasure volume ((anisoFam 4 ν).f θ))) P') := …
```

**Proved by:** `Microergodic.cor_families_gc_microergodic_iff_uncond` (`Microergodic/Families/GeneralizedCauchyB1.lean`), `Microergodic.cor_families_gc_delta` (`Microergodic/Families/RemainingClaims.lean`), `Microergodic.cor_families_mixture` (`Microergodic/Families/MixturesAB.lean`), `Microergodic.cor_families_aniso` (`Microergodic/Families/AnisotropyAB.lean`), `Microergodic.cor_families_aniso_explicit_design` (`Microergodic/Families/AnyDesign.lean`).

**Difference in form:** (1) generalized Cauchy: equivalence/singularity characterized by equality of the jet coefficients `gcCoef` (separate microergodicity iff the paper's condition), and asymptotic normality of (σ̂², â) by the delta method when some j ≥ 2 is in the jet; (2) Matérn mixtures: dichotomy with the mixture jet; (3) geometric anisotropy: dichotomy with the anisotropic jet, and the d = 4 known-shape estimator with the constant of Corollary 2 (any admissible design, `ChiCube`).

<a id="thm-unknownbeta"></a>
## Theorem 4 (Unknown smoothness) — `thm:unknownbeta`

**Paper:**

```latex
Assume the conditions of Theorem~\ref{thm:clt}, Assumption~\ref{ass:D}, and $\tilde\beta-\beta=o_P(N^{-d/4}(\log N)^{-3/2})$; by
Lemmas~\ref{lem:pilot} and~\ref{lem:ratiopilot}, the log-periodogram pilot (isotropic case) and the ratio pilot satisfy this whenever
$\min(\gamma_1,2)>d/4$, with $\gamma_1$ read as $\gamma_{J+1}$ when $J=0$ (for Mat\'ern, $d<8$). Let $H^{\mathrm e}_N$ be the Gram matrix
of the regressors $(a_0,\dots,a_J,\lambda_N)$ over $\KN$ and $D^{\mathrm e}_N$ its diagonal, so that
$D^{\mathrm e}_{N,\beta\beta}\sim\mu_0^2\cdot\frac12(L/2\pi)^dN^d\int_{S^{d-1}}\int_0^1\{2\log\rho-\ell_0(y)\}^2\rho^{d-1}d\rho\,d\sigma(y)$. Then
\[
D^{\mathrm e\,1/2}_N\big(\hat\mu_0^{\mathrm c}-\mu_0,\ \hat\mu_1-\mu_1,\dots,\hat\mu_J-\mu_J,\ \hat\beta-\beta\big)
\Rightarrow\mathcal N\big(0,\ \mu_0^2\kappa_\chi\,G_{\mathrm e}^{-1}\big),
\]
where $\hat\mu_0^{\mathrm c}=\hat\mu_0-2\hat\mu_0(\hat\beta-\beta)\log N$ is the leading coefficient re-centered at $|k|=N$ (a reparametrized
coordinate involving the unknown $\beta$; the version with $\mu_0$ in place of $\hat\mu_0$ in the correction differs from it by
$O_P(N^{-d}\log^2N)$). The matrix $G_{\mathrm e}$ extends
$G$ by a row and a column for $\beta$. It is the normalized Gram matrix, in $L^2(S^{d-1}\times(0,1),\,d\sigma(y)\,\rho^{d-1}d\rho)$, of the
functions $\tilde e_i(y)\rho^{-\gamma_i}$, $\gamma_i<d/2$, and $-\{2\log\rho-\ell_0(y)\}$ (the sign reflects that of $\lambda_N$, with $\mu_0>0$),
together with a unit diagonal block for a boundary coordinate, $(G_{\mathrm e})_{J\beta}=0$ if $\gamma_J=d/2$; it is positive definite. In the
isotropic case with $\ell_0=0$,
\[
(G_{\mathrm e})_{i\beta}=+\frac{\sqrt{(d-2\gamma_i)\,d^3/2}}{(d-\gamma_i)^2}\quad(\gamma_i<d/2),\qquad (G_{\mathrm e})_{\beta\beta}=1 .
\]
Consequently $\hat\beta-\beta=O_P(N^{-d/2})$, $\hat\mu_0-\mu_0=O_P(N^{-d/2}\log N)$, the rates of
$\hat\mu_j$, $j\ge1$, are those of Theorem~\ref{thm:clt}, and \emph{a boundary coordinate $\gamma_J=d/2$ has the same limit
as in Theorem~\ref{thm:clt}}.
```

**Lean** (`Microergodic.Paper.thm_unknownbeta`):

```lean
theorem thm_unknownbeta :
  (∀ {d : ℕ}
      {J : ℕ}
      (D : ContDesign d J)
      (f : Freq d → ℝ)
      (μ : Fin (J + 1) → ℝ)
      (bF : ℝ → Fin (J + 1) → Freq d → ℝ)
      (eF : ℝ → Fin (J + 1) → Freq d → ℝ)
      (ℓ : ℝ → Fin (J + 1) → Freq d → ℝ)
      (𝓑 : Set ℝ)
      (β : ℝ)
      (γ : Fin (J + 1) → ℝ)
      (γR : ℝ)
      (M : ContModelD D f μ bF eF ℓ 𝓑 β γ γR)
      (hoff : MeasOffB bF 𝓑)
      (hiso : ∃ (c₀ : ℝ), ∀ y ∈ sphere 0 1, eF β 0 y = c₀)
      {m : ℝ}
      (hm : ↑d / 4 < m)
      (hm2 : m ≤ 2)
      (hmR : m ≤ γR)
      (hmj : ∀ (j : Fin (J + 1)), j ≠ 0 → m ≤ γ j)
      [x21 : IsFiniteMeasure (spectralMeasure volume f)]
      {Ω' : Type u_1}
      {mΩ' : MeasurableSpace Ω'}
      {P' : Measure Ω'}
      [x25 : IsProbabilityMeasure P']
      {Y : Ω' → EuclideanSpace ℝ (Fin (J + 2))}
      (hY : HasLaw Y (multivariateGaussian 0 ((μ 0 ^ 2 * D.kappa) • (extG (eF β) γ (ℓ β 0))⁻¹)) P'),
      (extG (eF β) γ (ℓ β 0)).PosDef ∧
        TendstoInDistribution
          (fun (N : ℕ) (ω : Freq d → ℝ) =>
            (Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.aE (D.lamP (ℓ β 0) (μ 0)) N)))
              (WithLp.toLp 2 (D.errE bF (spectralMeasure volume f) (D.pilotLP (spectralMeasure volume f)) β μ N ω)))
          atTop Y (fun (x : ℕ) => gaussianField (spectralMeasure volume f)) P') ∧
  (∀ {d : ℕ}
      {J : ℕ}
      (D : ContDesign d J)
      (f : Freq d → ℝ)
      (μ : Fin (J + 1) → ℝ)
      (bF : ℝ → Fin (J + 1) → Freq d → ℝ)
      (eF : ℝ → Fin (J + 1) → Freq d → ℝ)
      (ℓ : ℝ → Fin (J + 1) → Freq d → ℝ)
      (𝓑 : Set ℝ)
      (β : ℝ)
      (γ : Fin (J + 1) → ℝ)
      (γR : ℝ)
      (M : ContModelD D f μ bF eF ℓ 𝓑 β γ γR)
      (hoff : MeasOffB bF 𝓑)
      {m : ℝ}
      (hm : ↑d / 4 < m)
      (hm2 : m ≤ 2)
      (hmR : m ≤ γR)
      (hmj : ∀ (j : Fin (J + 1)), j ≠ 0 → m ≤ γ j)
      [x20 : IsFiniteMeasure (spectralMeasure volume f)]
      {Ω' : Type u_1}
      {mΩ' : MeasurableSpace Ω'}
      {P' : Measure Ω'}
      [x24 : IsProbabilityMeasure P']
      {Y : Ω' → EuclideanSpace ℝ (Fin (J + 2))}
      (hY : HasLaw Y (multivariateGaussian 0 ((μ 0 ^ 2 * D.kappa) • (extG (eF β) γ (ℓ β 0))⁻¹)) P'),
      (extG (eF β) γ (ℓ β 0)).PosDef ∧
        TendstoInDistribution
          (fun (N : ℕ) (ω : Freq d → ℝ) =>
            (Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.aE (D.lamP (ℓ β 0) (μ 0)) N)))
              (WithLp.toLp 2 (D.errE bF (spectralMeasure volume f) (D.pilotRatio (spectralMeasure volume f)) β μ N ω)))
          atTop Y (fun (x : ℕ) => gaussianField (spectralMeasure volume f)) P') := …
```

**Proved by:** `Microergodic.thm_unknownbeta_paper` (`Microergodic/Theorem4/PaperNormalization.lean`), `Microergodic.thm_unknownbeta_paper_ratio` (`Microergodic/Theorem4/PaperNormalization.lean`).

**Difference in form:** Model `ContModelD` (Assumptions A–D, C² directions, a basis family compatible with the model basis) plus `MeasOffB`: (β′, ω) ↦ b_j(ω; β′) jointly measurable off 𝓑 (needed for the one-step estimator, evaluated at the random β̃, to be a random variable; vacuous when 𝓑 = ℝ). Window d/4 < m ≤ min(2, γ_{J+1}, γ_j); the log-periodogram pilot in the isotropic case (first conjunct), the ratio pilot in general (second). Normalization by the paper's D^e_N with λ_N(k) = −μ₀{2 log(|k|/N) − ℓ₀(k/|k|)}.

<a id="cor-materbeta"></a>
## Corollary 4 (Matérn, d = 4, unknown smoothness) — `cor:materbeta`

**Paper:**

```latex
Corollary~\ref{cor:matern} holds with $\nu$ unknown, the log-periodogram pilot of Lemma~\ref{lem:pilot} (valid since $d=4<8$), the basis
$(\alpha_b^2+|\omega|^2)^{-\beta-j}$ (which satisfies Assumption~\ref{ass:D}), and $\hat\alpha^2=\alpha_b^2-\hat\mu_1/(\hat\beta\hat\mu_0)$: the limit
$\mathcal N(0,16\pi^2\int\chi^4/\{\beta^2(\int\chi^2)^2\})$ is unchanged.
```

**Lean** (`Microergodic.Paper.cor_materbeta`):

```lean
theorem cor_materbeta
    {A : ℝ}
    {C0 : ℝ}
    {α2 : ℝ}
    {ν : ℝ}
    (hA : 0 < A)
    (hC : 0 < C0)
    (hα : 0 < α2)
    (hν : 0 < ν)
    (D : ContDesign 4 1)
    (hD : D.Admissible)
    (hcube : ChiCube D)
    (hb : D.b = mBasis A 1 (ν + 2))
    {Ω' : Type u_1}
    {mΩ' : MeasurableSpace Ω'}
    {P' : Measure Ω'}
    [x16 : IsProbabilityMeasure P']
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z
      (gaussianReal 0 ((16 * π ^ 2 * ∫ (x : Freq 4), D.χ x ^ 4) / ((ν + 2) ^ 2 * (∫ (x : Freq 4), D.χ x ^ 2) ^ 2)).toNNReal)
      P') :
    haveI := matern_isFinite hA hC hα hν
    TendstoInDistribution
      (fun (N : ℕ) (ω : Freq 4 → ℝ) =>
        √(Real.log (D.R N)) *
          (A -
              D.muHat (mFam A 1) (spectralMeasure volume (mDensity C0 α2 (ν + 2)))
                  (D.pilotLP (spectralMeasure volume (mDensity C0 α2 (ν + 2)))) N ω 1 /
                (D.betaHat (mFam A 1) (spectralMeasure volume (mDensity C0 α2 (ν + 2)))
                    (D.pilotLP (spectralMeasure volume (mDensity C0 α2 (ν + 2)))) N ω *
                  D.muHat (mFam A 1) (spectralMeasure volume (mDensity C0 α2 (ν + 2)))
                    (D.pilotLP (spectralMeasure volume (mDensity C0 α2 (ν + 2)))) N ω 0) -
            α2))
      atTop Z (fun (x : ℕ) => gaussianField (spectralMeasure volume (mDensity C0 α2 (ν + 2)))) P' := …
```

**Proved by:** `Microergodic.cor_materbeta_matern_design` (`Microergodic/Families/AnyDesign.lean`).

**Difference in form:** For the Matérn field (d = 4), any admissible design with `ChiCube`; Assumption D, isotropy and `MeasOffB` are proved for the Matérn basis family.

<a id="thm-grid-a"></a>
## Theorem 5(a) (Observations on a grid, known smoothness) — `thm:grid`

**Paper:**

```latex
Let $Y$ be observed at every point of $h\Z^d\cap D$ (so at every grid point of $\operatorname{supp}\chi\subset D^\circ$), with $\chi$, $L$ and
$K_0>0$ fixed as in Section~\ref{sec:estimator}, let $c\in(0,1)$ be fixed, $N=N_h=c\pi/h$, and $h\to0$; the proofs use $h\le h_0$, with $h_0$
depending on $c$, $L$, $K_0$ and $\chi$ (Section~\ref{app:grid}).
\begin{enumerate}
\item[(a)] \emph{Known smoothness.} Under the assumptions of Theorem~\ref{thm:clt}, with $D_N$ the diagonal of the Gram matrix of the grid
regressors $a_j^h=B_j^h/B_0^h$ over $\KN$, $D_N^{1/2}(\hat\mu^h_N-\mu)\Rightarrow\mathcal N(0,\mu_0^2\kappa_\chi G_c^{-1})$, where for $\gamma_i,\gamma_j<d/2$
\[
(G_c)_{ij}=\frac{\int_{|u|\le c\pi}|u|^{-\gamma_i-\gamma_j}g_i(u)g_j(u)\,du}{\big(\int_{|u|\le c\pi}|u|^{-2\gamma_i}g_i^2\,du\int_{|u|\le c\pi}|u|^{-2\gamma_j}g_j^2\,du\big)^{1/2}},
\]
and $(G_c)_{iJ}=\mathbf 1\{i=J\}$ if $\gamma_J=d/2$. Moreover $D_{N,jj}\asymp h^{2\gamma_j-d}$ for $\gamma_j<d/2$ and
$D_{N,JJ}\sim\frac12\|\tilde e_J\|^2(L/2\pi)^d\log(1/h)$ if $\gamma_J=d/2$.
\item[(b)] \emph{Unknown smoothness.} Under the assumptions of Theorem~\ref{thm:unknownbeta}, with the estimator of
Section~\ref{sec:unknownbeta} computed from the gridded coefficients and the gridded bases $B_j^h(\cdot;\beta)$, and a pilot with
$\tilde\beta-\beta=o_P(h^{d/4}\{\log(1/h)\}^{-3/2})$, the conclusion of Theorem~\ref{thm:unknownbeta} holds with $G_{\mathrm e}$ replaced by
$G_{\mathrm e,c}$, the normalized Gram matrix in $L^2(\{|u|\le c\pi\})$ of the functions $|u|^{-\gamma_i}g_i(u)$, $\gamma_i<d/2$, and
$-\{2\log(|u|/c\pi)-L_c(u)\}$, together with a unit diagonal block for a boundary coordinate, and with
$D^{\mathrm e}_{N,\beta\beta}\sim\mu_0^2\,\frac12(L/2\pi h)^d\int_{|u|\le c\pi}\{2\log(|u|/c\pi)-L_c(u)\}^2du$. The ratio pilot computed from the gridded
coefficients over $\{k\in\Kp:M/4<|k|\le M/2\}$, $M=\lfloor h^{-(1-\eta)}\rfloor$, satisfies the pilot condition whenever
$d/(8\beta)<\eta<\min\{\frac12,1-d/(4\min(\gamma_1,2))\}$, with $\gamma_1$ read as $\gamma_{J+1}$ when $J=0$; for Mat\'ern this holds for every
$\nu$ when $d\le6$.
\end{enumerate}
In particular Corollary~\ref{cor:matern}, and its version for geometric anisotropy of known shape in Corollary~\ref{cor:families}(3), hold
for grid data with $\log N$ replaced by $\log(1/h)$, and so does Corollary~\ref{cor:materbeta} with the gridded ratio pilot of (b) in place of
the log-periodogram pilot.
```

**Lean** (`Microergodic.Paper.thm_grid_a`):

```lean
theorem thm_grid_a
    {d : ℕ}
    {J : ℕ}
    (D : GridDesign d J)
    (f : Freq d → ℝ)
    (μ : Fin (J + 1) → ℝ)
    (e : Fin (J + 1) → Freq d → ℝ)
    (β : ℝ)
    (γ : Fin (J + 1) → ℝ)
    (γR : ℝ)
    (M : GridModelPaperC2W D f μ e β γ γR)
    {Ω : ℕ → Type u_1}
    {mΩ : (N : ℕ) → MeasurableSpace (Ω N)}
    {P : (N : ℕ) → Measure (Ω N)}
    [x14 : ∀ (N : ℕ), IsProbabilityMeasure (P N)]
    {Ω' : Type u_2}
    {mΩ' : MeasurableSpace Ω'}
    {P' : Measure Ω'}
    [x18 : IsProbabilityMeasure P']
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ (N : ℕ), HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N))
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 1))}
    (hY : HasLaw Y (multivariateGaussian 0 ((μ 0 ^ 2 * kappaChi D.χ D.L) • (gridGc e β γ D.c)⁻¹)) P') :
    (gridGc e β γ D.c).PosDef ∧
      TendstoInDistribution
        (fun (N : ℕ) (ω : Ω N) =>
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.a N))) (WithLp.toLp 2 (D.est N (ξ N ω).ofLp) - WithLp.toLp 2 μ))
        atTop Y P P' := …
```

**Proved by:** `Microergodic.thm_grid_a_W` (`Microergodic/Grid/Theorem5Shift.lean`).

**Difference in form:** Model `GridModelPaperC2W` (the paper's design constraints with χ ≢ 0 and h ≤ h₀, Assumptions A–C, `AssC2`); f is asked C² on |ω| > 1 (the paper: differentiable); data ξ_N ~ N(0, S_N) on the grid.

<a id="thm-grid-b"></a>
## Theorem 5(b) (Observations on a grid, unknown smoothness) — `thm:grid`

**Paper:**

```latex
Let $Y$ be observed at every point of $h\Z^d\cap D$ (so at every grid point of $\operatorname{supp}\chi\subset D^\circ$), with $\chi$, $L$ and
$K_0>0$ fixed as in Section~\ref{sec:estimator}, let $c\in(0,1)$ be fixed, $N=N_h=c\pi/h$, and $h\to0$; the proofs use $h\le h_0$, with $h_0$
depending on $c$, $L$, $K_0$ and $\chi$ (Section~\ref{app:grid}).
\begin{enumerate}
\item[(a)] \emph{Known smoothness.} Under the assumptions of Theorem~\ref{thm:clt}, with $D_N$ the diagonal of the Gram matrix of the grid
regressors $a_j^h=B_j^h/B_0^h$ over $\KN$, $D_N^{1/2}(\hat\mu^h_N-\mu)\Rightarrow\mathcal N(0,\mu_0^2\kappa_\chi G_c^{-1})$, where for $\gamma_i,\gamma_j<d/2$
\[
(G_c)_{ij}=\frac{\int_{|u|\le c\pi}|u|^{-\gamma_i-\gamma_j}g_i(u)g_j(u)\,du}{\big(\int_{|u|\le c\pi}|u|^{-2\gamma_i}g_i^2\,du\int_{|u|\le c\pi}|u|^{-2\gamma_j}g_j^2\,du\big)^{1/2}},
\]
and $(G_c)_{iJ}=\mathbf 1\{i=J\}$ if $\gamma_J=d/2$. Moreover $D_{N,jj}\asymp h^{2\gamma_j-d}$ for $\gamma_j<d/2$ and
$D_{N,JJ}\sim\frac12\|\tilde e_J\|^2(L/2\pi)^d\log(1/h)$ if $\gamma_J=d/2$.
\item[(b)] \emph{Unknown smoothness.} Under the assumptions of Theorem~\ref{thm:unknownbeta}, with the estimator of
Section~\ref{sec:unknownbeta} computed from the gridded coefficients and the gridded bases $B_j^h(\cdot;\beta)$, and a pilot with
$\tilde\beta-\beta=o_P(h^{d/4}\{\log(1/h)\}^{-3/2})$, the conclusion of Theorem~\ref{thm:unknownbeta} holds with $G_{\mathrm e}$ replaced by
$G_{\mathrm e,c}$, the normalized Gram matrix in $L^2(\{|u|\le c\pi\})$ of the functions $|u|^{-\gamma_i}g_i(u)$, $\gamma_i<d/2$, and
$-\{2\log(|u|/c\pi)-L_c(u)\}$, together with a unit diagonal block for a boundary coordinate, and with
$D^{\mathrm e}_{N,\beta\beta}\sim\mu_0^2\,\frac12(L/2\pi h)^d\int_{|u|\le c\pi}\{2\log(|u|/c\pi)-L_c(u)\}^2du$. The ratio pilot computed from the gridded
coefficients over $\{k\in\Kp:M/4<|k|\le M/2\}$, $M=\lfloor h^{-(1-\eta)}\rfloor$, satisfies the pilot condition whenever
$d/(8\beta)<\eta<\min\{\frac12,1-d/(4\min(\gamma_1,2))\}$, with $\gamma_1$ read as $\gamma_{J+1}$ when $J=0$; for Mat\'ern this holds for every
$\nu$ when $d\le6$.
\end{enumerate}
In particular Corollary~\ref{cor:matern}, and its version for geometric anisotropy of known shape in Corollary~\ref{cor:families}(3), hold
for grid data with $\log N$ replaced by $\log(1/h)$, and so does Corollary~\ref{cor:materbeta} with the gridded ratio pilot of (b) in place of
the log-periodogram pilot.
```

**Lean** (`Microergodic.Paper.thm_grid_b`):

```lean
theorem thm_grid_b
    {d : ℕ}
    {J : ℕ}
    (D : GridDesign d J)
    (f : Freq d → ℝ)
    (μ : Fin (J + 1) → ℝ)
    (bF : ℝ → Fin (J + 1) → Freq d → ℝ)
    (eF : ℝ → Fin (J + 1) → Freq d → ℝ)
    (ℓ : ℝ → Fin (J + 1) → Freq d → ℝ)
    (𝓑 : Set ℝ)
    (β : ℝ)
    (γ : Fin (J + 1) → ℝ)
    (γR : ℝ)
    (M : GridModelDW D f μ bF eF ℓ 𝓑 β γ γR)
    {m : ℝ}
    {η : ℝ}
    (hm : 0 < m)
    (hm2 : m ≤ 2)
    (hmR : m ≤ γR)
    (hmj : ∀ (j : Fin (J + 1)), j ≠ 0 → m ≤ γ j)
    (hw : ↑d / (8 * β) < η ∧ η < min (1 / 2) (1 - ↑d / (4 * m)))
    (hoff : MeasOffB bF 𝓑)
    {Ω : ℕ → Type u_1}
    {mΩ : (N : ℕ) → MeasurableSpace (Ω N)}
    {P : (N : ℕ) → Measure (Ω N)}
    [x25 : ∀ (N : ℕ), IsProbabilityMeasure (P N)]
    {Ω' : Type u_2}
    {mΩ' : MeasurableSpace Ω'}
    {P' : Measure Ω'}
    [x29 : IsProbabilityMeasure P']
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ (N : ℕ), HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N))
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 2))}
    (hY : HasLaw Y (multivariateGaussian 0 ((μ 0 ^ 2 * kappaChi D.χ D.L) • (gridGe (eF β) β γ (ℓ β 0) D.c)⁻¹)) P') :
    (gridGe (eF β) β γ (ℓ β 0) D.c).PosDef ∧
      TendstoInDistribution
        (fun (N : ℕ) (ω : Ω N) =>
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.aE (D.lamP (eF β 0) (ℓ β 0) β (μ 0)) N)))
            (WithLp.toLp 2 (D.errE bF (D.pilotRatio η) β μ N (ξ N ω).ofLp)))
        atTop Y P P' := …
```

**Proved by:** `Microergodic.thm_grid_b_paper_W` (`Microergodic/Grid/Theorem5Shift.lean`).

**Difference in form:** Model `GridModelDW` (model of (a) + Assumption D + compatible basis family) plus `MeasOffB` (as in Theorem 4); pilot window d/(8β) < η < min(1/2, 1 − d/(4m)), 0 < m ≤ min(2, γ_{J+1}, γ_j); gridded ratio pilot; normalization with the paper's λ_N(k) = −μ₀{2 log(|k|/N) − L_c(hk)}.

<a id="lem-peetre"></a>
## Supplement, Lemma (Peetre) — `lem:peetre`

**Paper:**

```latex
If $c(1+|\omega|)^{-s}\le g(\omega)\le C(1+|\omega|)^{-s}$ with $s\in\R$, then for all $\omega,\xi$,
$g(\omega)\le C'(1+|\omega-\xi|)^{|s|}g(\xi)$ and $g(\omega)\ge c'(1+|\omega-\xi|)^{-|s|}g(\xi)$.
```

**Lean** (`Microergodic.Paper.lem_peetre`):

```lean
theorem lem_peetre :
  (∀ {E : Type u_1}
      [x2 : SeminormedAddCommGroup E]
      {g : E → ℝ}
      {c : ℝ}
      {C : ℝ}
      {s : ℝ}
      (hc : 0 < c)
      (hs : 0 ≤ s)
      (hlow : ∀ (ω : E), c * (1 + ‖ω‖) ^ (-s) ≤ g ω)
      (hup : ∀ (ω : E), g ω ≤ C * (1 + ‖ω‖) ^ (-s))
      (ω : E)
      (ξ : E),
      g ω ≤ C / c * (1 + ‖ω - ξ‖) ^ s * g ξ) ∧
  (∀ {E : Type u_1}
      [x2 : SeminormedAddCommGroup E]
      {g : E → ℝ}
      {c : ℝ}
      {C : ℝ}
      {s : ℝ}
      (hc : 0 < c)
      (hs : 0 ≤ s)
      (hlow : ∀ (ω : E), c * (1 + ‖ω‖) ^ (-s) ≤ g ω)
      (hup : ∀ (ω : E), g ω ≤ C * (1 + ‖ω‖) ^ (-s))
      (ω : E)
      (ξ : E),
      c / C * (1 + ‖ω - ξ‖) ^ (-s) * g ξ ≤ g ω) := …
```

**Proved by:** `GaussianLean.peetre_upper` (`GaussianLean/Lattice/PeetreNonneg.lean`), `GaussianLean.peetre_lower` (`GaussianLean/Lattice/PeetreNonneg.lean`).

**Difference in form:** Stated for s ≥ 0 with the two bounds as separate statements (`peetre_upper`, `peetre_lower`); the case of every real s is `GaussianLean.Lattice.Peetre`.

<a id="lem-loc"></a>
## Supplement, Lemma (Localization) — `lem:loc`

**Paper:**

```latex
Under Assumption~\ref{ass:A}: (a) $v_k\asymp f(k)\asymp(1+|k|)^{-2\beta}$ for all $k\in\R^d$; (b) for every $M$,
\[
|\Sigma_{k\ell}|\le C_M(1+|k-\ell|)^{-M}\sqrt{v_kv_\ell},\qquad |\Pi_{k\ell}|\le C_M(1+|k+\ell|)^{-M}\sqrt{v_kv_\ell}.
\]
```

**Lean** (`Microergodic.Paper.lem_loc`):

```lean
theorem lem_loc
    {V : Type u_1}
    [x2 : NormedAddCommGroup V]
    [x3 : InnerProductSpace ℝ V]
    [x4 : FiniteDimensional ℝ V]
    [x5 : MeasurableSpace V]
    [x6 : BorelSpace V]
    {χ : V → ℂ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hs : HasCompactSupport χ)
    (hχ0 : ∃ (η : V), paperFT χ η ≠ 0)
    {f : V → ℝ}
    {c : ℝ}
    {C : ℝ}
    {s : ℝ}
    (hc : 0 < c)
    (hlow : ∀ (ω : V), c * (1 + ‖ω‖) ^ (-s) ≤ f ω)
    (hup : ∀ (ω : V), f ω ≤ C * (1 + ‖ω‖) ^ (-s))
    (hf : AEStronglyMeasurable f volume)
    {M : ℝ}
    (hM : 0 ≤ M) :
    (∃ (a : ℝ) (b : ℝ), 0 < a ∧ 0 < b ∧ ∀ (k : V), a * f k ≤ locVar f (paperFT χ) k ∧ locVar f (paperFT χ) k ≤ b * f k) ∧
      (∃ (K : ℝ),
          ∀ (k ℓ : V),
            ‖locCov f (paperFT χ) (paperFT χ) k ℓ‖ ≤
              K * (1 + ‖k - ℓ‖) ^ (-M) * √(locVar f (paperFT χ) k * locVar f (paperFT χ) ℓ)) ∧
        ∃ (K : ℝ),
          ∀ (k ℓ : V),
            ‖pseudoCov f (paperFT χ) k ℓ‖ ≤ K * (1 + ‖k + ℓ‖) ^ (-M) * √(locVar f (paperFT χ) k * locVar f (paperFT χ) ℓ) := …
```

**Proved by:** `GaussianLean.lem_loc_taper` (`GaussianLean/Fourier/Localization.lean`).

**Difference in form:** —

<a id="lem-smooth"></a>
## Supplement, Lemma (Smoothing preserves symbols) — `lem:smooth`

**Paper:**

```latex
Let $g$ be bounded, with $|\partial^ag(\omega)|\le C|\omega|^{-s-|a|}$ for $|\omega|\ge1$ and $|a|\le2$, where $s>0$. Then for
$|k|\ge4$,
\[
v_g(k):=\int g(\omega)|\hat\chi(\omega-k)|^2\,d\omega=\|\hat\chi\|_2^2\,g(k)+O(|k|^{-s-2}),\qquad
|\nabla_kv_g(k)|\le C|k|^{-s-1}.
\]
```

**Lean** (`Microergodic.Paper.lem_smooth`):

```lean
theorem lem_smooth
    {V : Type u_1}
    [x2 : NormedAddCommGroup V]
    [x3 : InnerProductSpace ℝ V]
    [x4 : FiniteDimensional ℝ V]
    [x5 : MeasurableSpace V]
    [x6 : BorelSpace V]
    {χ : V → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχs : HasCompactSupport χ)
    {g : V → ℝ}
    {C : ℝ}
    {s : ℝ}
    (hs : 0 < s)
    (hgm : AEStronglyMeasurable g volume)
    (hgb : ∀ (ω : V), |g ω| ≤ C)
    (hgd : ContDiffOn ℝ 2 g {ω : V | 1 < ‖ω‖})
    (hg1 : ∀ (ω : V), 1 < ‖ω‖ → ‖fderiv ℝ g ω‖ ≤ C * ‖ω‖ ^ (-s - 1))
    (hg2 : ∀ (ω : V), 1 < ‖ω‖ → ‖fderiv ℝ (fderiv ℝ g) ω‖ ≤ C * ‖ω‖ ^ (-s - 2)) :
    (∃ (K : ℝ),
        ∀ (k : V),
          4 ≤ ‖k‖ →
            |locVar g (paperFT fun (t : V) => ↑(χ t)) k - (∫ (η : V), ‖paperFT (fun (t : V) => ↑(χ t)) η‖ ^ 2) * g k| ≤
              K * ‖k‖ ^ (-s - 2)) ∧
      ∃ (K : ℝ),
        ∀ (k : V),
          4 ≤ ‖k‖ → ∃ (D : V →L[ℝ] ℝ), HasFDerivAt (locVar g (paperFT fun (t : V) => ↑(χ t))) D k ∧ ‖D‖ ≤ K * ‖k‖ ^ (-s - 1) := …
```

**Proved by:** `GaussianLean.lem_smooth_paper` (`GaussianLean/Fourier/SmoothingSymbols.lean`).

**Difference in form:** Derivatives are Fréchet derivatives on the open set {|ω| > 1}; g measurable (implicit in the paper).

<a id="lem-locstat"></a>
## Supplement, Lemma (Local stationarity) — `lem:locstat`

**Paper:**

```latex
Let $r_{k\ell}=\Sigma_{k\ell}/\sqrt{v_kv_\ell}$. For every $M$ there is $C_M$ such that for all $k\in\Lambda\setminus\{0\}$, $m\in\Lambda$,
\[
\big|\,|r_{k,k+m}|^2-|\rho_\chi(m)|^2\big|\le C_M(1+|m|)^{-M}\,|k|^{-1}.
\]
```

**Lean** (`Microergodic.Paper.lem_locstat`):

```lean
theorem lem_locstat
    {V : Type u_1}
    [x2 : NormedAddCommGroup V]
    [x3 : InnerProductSpace ℝ V]
    [x4 : FiniteDimensional ℝ V]
    [x5 : MeasurableSpace V]
    [x6 : BorelSpace V]
    {χ : V → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hs : HasCompactSupport χ)
    (hχ0 : ∃ (t : V), χ t ≠ (0 : ℝ))
    {f : V → ℝ}
    {c : ℝ}
    {C : ℝ}
    {s : ℝ}
    {L : ℝ}
    (hc : (0 : ℝ) < c)
    (hlow : ∀ (ω : V), c * ((1 : ℝ) + ‖ω‖) ^ (-s) ≤ f ω)
    (hup : ∀ (ω : V), f ω ≤ C * ((1 : ℝ) + ‖ω‖) ^ (-s))
    (hfm : Measurable f)
    (hfd : ∀ (ω : V), (1 : ℝ) < ‖ω‖ → DifferentiableAt ℝ f ω)
    (hL : ∀ (ω : V), (1 : ℝ) < ‖ω‖ → ‖fderiv ℝ f ω‖ ≤ L * ‖ω‖ ^ (-1 : ℝ) * f ω)
    {M : ℝ}
    (hM : (0 : ℝ) ≤ M) :
    ∃ (K : ℝ),
      ∀ (k m : V),
        k ≠ (0 : V) →
          |corrSq f (paperFT fun (t : V) => (↑(χ t) : ℂ)) k m -
                ‖∫ (t : V), (↑(χ t ^ (2 : ℕ)) : ℂ) * Complex.exp (-(↑(inner ℝ m t) : ℂ) * Complex.I)‖ ^ (2 : ℕ) /
                  (∫ (t : V), χ t ^ (2 : ℕ)) ^ (2 : ℕ)| ≤
            K * ((1 : ℝ) + ‖m‖) ^ (-M) * ‖k‖ ^ (-1 : ℝ) := …
```

**Proved by:** `GaussianLean.lem_locstat_paper` (`GaussianLean/Fourier/LocalStationarityWindow.lean`).

**Difference in form:** The gradient hypothesis is |∇f| ≤ L|ω|^{-1}f on |ω| > 1 (the paper's |∇ log f| ≤ C|ω|^{-1}); ρ_χ in the paper's χ² form.

<a id="lem-lattice"></a>
## Supplement, Lemma (Lattice sums) — `lem:lattice`

**Paper:**

```latex
Let $\rho=\sqrt d\,\pi/L$ be the half-diagonal of the cells $Q_k=k+(2\pi/L)[-\tfrac12,\tfrac12)^d$, $k\in\Lambda$. Let $\mathbb H=\{\omega_1>0\}$ and
$\Omega_N=\{\omega\in\mathbb H:K_0\le|\omega|\le N\}$, and assume $K_0>2\rho$. Let $F$ be $C^1$ on $\{|\omega|\ge K_0-2\rho\}$ (or on the part of it met by the cells used, as in Section~\ref{app:grid}). Then
\[
\Big|\sum_{k\in\KN}F(k)-\Big(\frac L{2\pi}\Big)^d\int_{\Omega_N}F\,d\omega\Big|\le\rho\sum_{k\in\KN}\ \sup_{Q_k}|\nabla F|
+\sum_{k\in\Lambda:\ \mathrm{dist}(k,\partial\Omega_N)\le\rho}\ \sup_{Q_k}|F|.
\]
In particular, if $F(\omega)=|\omega|^{-s}\varphi(\omega)$ with $s\le d$, $|\varphi|\le A$ and $|\nabla\varphi(\omega)|\le A|\omega|^{-1}$, then the
right-hand side is at most $CA\,e_{d-1-s}(N)$, where $e_a(N)=N^a$ for $a>0$, $e_0(N)=\log N$ and $e_a(N)=1$ for $a<0$. The same bound,
multiplied by $(\log N)^r$, holds for $r\ge0$ if $|\varphi(\omega)|+|\omega||\nabla\varphi(\omega)|\le A(1+|\log(|\omega|/N)|)^r$.
```

**Lean** (`Microergodic.Paper.lem_lattice`):

```lean
theorem lem_lattice :
  (∀ {d : ℕ}
      (hd : 0 < d)
      {L : ℝ}
      {K₀ : ℝ}
      {N : ℝ}
      (hL : 0 < L)
      (hK : 2 * (2 * π / L * √↑d / 2) < K₀)
      {F : Freq d → ℝ}
      (hFd : ∀ (ω : Freq d), K₀ - 2 * (2 * π / L * √↑d / 2) ≤ ‖ω‖ → DifferentiableAt ℝ F ω)
      (G : (Fin d → ℤ) → ℝ)
      (Fs : (Fin d → ℤ) → ℝ)
      (hG : ∀ m ∈ freqSet d L K₀ N, ∀ ω ∈ closedBall (freqPt L m) (2 * π / L * √↑d / 2), ‖fderiv ℝ F ω‖ ≤ G m)
      (B : Finset (Fin d → ℤ))
      (hB : ∀ (m : Fin d → ℤ), (closedBall (freqPt L m) (2 * π / L * √↑d / 2) ∩ frontier (OmegaN hd K₀ N)).Nonempty ↔ m ∈ B)
      (hFs : ∀ m ∈ B, ∀ ω ∈ latticeCell d (2 * π / L) m, |F ω| ≤ Fs m),
      |∑ m ∈ freqSet d L K₀ N, F (freqPt L m) - (L / (2 * π)) ^ d * ∫ (ω : Freq d) in OmegaN hd K₀ N, F ω| ≤
        2 * π / L * √↑d / 2 * ∑ m ∈ freqSet d L K₀ N, G m + ∑ m ∈ B, Fs m) ∧
  (∀ {d : ℕ}
      (hd : 0 < d)
      {L : ℝ}
      {K₀ : ℝ}
      (hL : 0 < L)
      (hK : 2 * (2 * π / L * √↑d / 2) < K₀)
      (s : ℝ),
      ∃ (C : ℝ),
        0 ≤ C ∧
          ∃ (N₀ : ℝ),
            ∀ (N : ℝ),
              N₀ ≤ N →
                ∀ (φ : Freq d → ℝ) (A : ℝ),
                  0 ≤ A →
                    (∀ (ω : Freq d),
                        K₀ - 2 * (2 * π / L * √↑d / 2) ≤ ‖ω‖ →
                          DifferentiableAt ℝ φ ω ∧ |φ ω| ≤ A ∧ ‖fderiv ℝ φ ω‖ ≤ A * ‖ω‖⁻¹) →
                      |∑ m ∈ freqSet d L K₀ N, ‖freqPt L m‖ ^ (-s) * φ (freqPt L m) -
                            (L / (2 * π)) ^ d * ∫ (ω : Freq d) in OmegaN hd K₀ N, ‖ω‖ ^ (-s) * φ ω| ≤
                        C * A * rateE (↑d - 1 - s) N) := …
```

**Proved by:** `GaussianLean.lem_lattice_paper` (`GaussianLean/Lattice/HalfAnnulusSums.lean`), `GaussianLean.lem_lattice_rate_phi` (`GaussianLean/Lattice/HalfAnnulusRates.lean`).

**Difference in form:** F differentiable (the paper: C¹); the gradient supremum is taken over B(k, ρ) ⊇ Q_k. Second conjunct: the "in particular" rate.

<a id="lem-G"></a>
## Supplement, Lemma (Riemann sums and the matrix G) — `lem:G`

**Paper:**

```latex
Let $D_N=\diag(H_N)$ and $\tilde H_N=D_N^{-1/2}H_ND_N^{-1/2}$. Then $D_{N,jj}$ has the asymptotics stated in
Theorem~\ref{thm:clt}, $D_{N,jj}\to\infty$ for every $j$, $\tilde H_N\to G$, and $G$ is positive definite.
```

**Lean** (`Microergodic.Paper.lem_G`):

```lean
theorem lem_G
    {d : ℕ}
    {J : ℕ}
    {L : ℝ}
    {K₀ : ℝ}
    {R : ℕ → ℝ}
    {e : Fin (J + 1) → Freq d → ℝ}
    {γ : Fin (J + 1) → ℝ}
    {a : (Fin d → ℤ) → Fin (J + 1) → ℝ}
    (H : ContGramSetup L K₀ R e γ a) :
    (∀ (j : Fin (J + 1)),
        ∃ c > 0,
          ∃ (C : ℝ),
            ∀ᶠ (N : ℕ) in atTop,
              c * envRate d (γ j) ↑N ≤ gramDiag (freqSet d L K₀ ↑N) a j ∧
                gramDiag (freqSet d L K₀ ↑N) a j ≤ C * envRate d (γ j) ↑N) ∧
      (∀ (j : Fin (J + 1)), Tendsto (fun (N : ℕ) => gramDiag (freqSet d L K₀ ↑N) a j) atTop atTop) ∧
        Tendsto (fun (N : ℕ) => normGram (freqSet d L K₀ ↑N) a) atTop (𝓝 (contG e γ)) ∧ (contG e γ).PosDef := …
```

**Proved by:** `Microergodic.lem_G_paper` (`Microergodic/Theorem3/LemmaG.lean`).

**Difference in form:** On the paper's frequency sets 𝒦_N with cutoff R_N → ∞.

<a id="lem-noconc"></a>
## Supplement, Lemma (No concentration) — `lem:noconc`

**Paper:**

```latex
$\sum_{k\in\KN}w(k)^2=O(1)$, and for every bounded function $\eta(k)\ge0$ with $\eta(k)\to0$ as $|k|\to\infty$,
$\sum_{k\in\KN}\eta(k)w(k)^2\to0$. Moreover, for each fixed $r>0$, the $w^2$-mass of the boundary layer
$\mathcal S_r=\{k\in\KN:\operatorname{dist}(k,\Lambda\setminus\KN)\le r\}$ tends to $0$, and $\max_{k\in\KN}w(k)\to0$.
```

**Lean** (`Microergodic.Paper.lem_noconc`):

```lean
theorem lem_noconc
    {d : ℕ}
    {n : ℕ}
    (hd : 0 < d)
    {L : ℝ}
    {K₀ : ℝ}
    (hL : 0 < L)
    (hK : 0 < K₀)
    {γ : Fin n → ℝ}
    (hγ : ∀ (i : Fin n), 0 ≤ γ i)
    (hγd : ∀ (i : Fin n), 2 * γ i ≤ ↑d)
    (abar : Fin n → (Fin d → ℤ) → ℝ)
    (Cg : Fin n → ℝ)
    (habar : ∀ (i : Fin n) (k : Fin d → ℤ), K₀ ≤ ‖freqPt L k‖ → |abar i k| ≤ Cg i * ‖freqPt L k‖ ^ (-γ i))
    (D : ℕ → Fin n → ℝ)
    (hD0 : ∀ (N : ℕ) (i : Fin n), 0 ≤ D N i)
    (hD : ∀ (i : Fin n), ∃ c > 0, ∀ᶠ (N : ℕ) in atTop, c * envRate d (γ i) ↑N ≤ D N i) :
    have W := fun (N : ℕ) (k : Fin d → ℤ) => ∑ i : Fin n, abar i k ^ 2 / D N i;
    (∃ (B : ℝ), ∀ᶠ (N : ℕ) in atTop, ∑ k ∈ freqSet d L K₀ ↑N, W N k ≤ B) ∧
      (∀ (η : (Fin d → ℤ) → ℝ),
          (∀ (k : Fin d → ℤ), 0 ≤ η k) →
            Tendsto η cofinite (𝓝 0) → Tendsto (fun (N : ℕ) => ∑ k ∈ freqSet d L K₀ ↑N, η k * W N k) atTop (𝓝 0)) ∧
        (∀ (r : ℝ), Tendsto (fun (N : ℕ) => ∑ k ∈ bdryLayer (2 * π / L) (freqSet d L K₀ ↑N) r, W N k) atTop (𝓝 0)) ∧
          ∀ δ > 0, ∀ᶠ (N : ℕ) in atTop, ∀ k ∈ freqSet d L K₀ ↑N, W N k ≤ δ := …
```

**Proved by:** `GaussianLean.lem_noconc` (`GaussianLean/Fourier/NoConcentrationSets.lean`).

**Difference in form:** Claim 4 stated for w(k)².

<a id="lem-qf"></a>
## Supplement, Lemma (CLT for Gaussian quadratic forms) — `lem:qf`

**Paper:**

```latex
Let $\xi_N\sim\mathcal N(0,S_N)$ in $\R^{n_N}$ and $M_N$ symmetric, and let $\tau_{N,i}$ be the eigenvalues of
$S_N^{1/2}M_NS_N^{1/2}$. If $\max_i|\tau_{N,i}|\to0$ and $2\sum_i\tau_{N,i}^2\to\sigma^2>0$, then
$\xi_N^\top M_N\xi_N-\E\,\xi_N^\top M_N\xi_N\Rightarrow\mathcal N(0,\sigma^2)$.
```

**Lean** (`Microergodic.Paper.lem_qf`):

```lean
theorem lem_qf
    {Ω : ℕ → Type u_1}
    {mΩ : (n : ℕ) → MeasurableSpace (Ω n)}
    {P : (n : ℕ) → Measure (Ω n)}
    [x4 : ∀ (n : ℕ), IsProbabilityMeasure (P n)]
    {Ω' : Type u_2}
    {mΩ' : MeasurableSpace Ω'}
    {P' : Measure Ω'}
    [x8 : IsProbabilityMeasure P']
    (d : ℕ → ℕ)
    (S : (N : ℕ) → Matrix (Fin (d N)) (Fin (d N)) ℝ)
    (M : (N : ℕ) → Matrix (Fin (d N)) (Fin (d N)) ℝ)
    (hS : ∀ (N : ℕ), (S N).PosSemidef)
    (hM : ∀ (N : ℕ), (M N)ᵀ = M N)
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (d N)))
    (hξ : ∀ (N : ℕ), HasLaw (ξ N) (multivariateGaussian 0 (S N)) (P N))
    (hmax : ∀ ε > 0,
      ∀ᶠ (N : ℕ) in atTop,
        ∀ (i : Fin (d N)),
          |(isHermitian_mul_mul_of_symm (CFC.sqrt (S N)) (M N) (transpose_cfcSqrt (S N)) (hM N)).eigenvalues i| ≤ ε)
    {σ2 : ℝ≥0}
    (hsum : Tendsto
      (fun (N : ℕ) =>
        2 *
          ∑ i : Fin (d N),
            (isHermitian_mul_mul_of_symm (CFC.sqrt (S N)) (M N) (transpose_cfcSqrt (S N)) (hM N)).eigenvalues i ^ 2)
      atTop (𝓝 ↑σ2))
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 σ2) P') :
    TendstoInDistribution
      (fun (N : ℕ) (ω : Ω N) => quadForm (M N) (ξ N ω) - ∫ (x : Ω N), (fun (ω : Ω N) => quadForm (M N) (ξ N ω)) x ∂P N)
      atTop Z P P' := …
```

**Proved by:** `GaussianLean.lem_qf_sqrt` (`GaussianLean/CLT/GaussianQuadForms.lean`).

**Difference in form:** σ² > 0 is not needed; the eigenvalues are those of S^{1/2} M S^{1/2}.

<a id="prop-oscill"></a>
## Supplement, Proposition (oscillating kernel) — `prop:oscill`

**Paper:**

```latex
Let $f$ satisfy Assumption~\ref{ass:A}, let $D$ be bounded, let $0<\gamma\le d/2$, and let $R_2>R_1>\operatorname{diam}D$. There is a continuous, radial,
real function $\Xi$ supported in $\{R_1\le|x|\le R_2\}$ such that, for all sufficiently small $\varepsilon>0$:
\begin{enumerate}
\item $K'=K+\varepsilon\Xi$ is a covariance function, with spectral density $f'=f+\varepsilon(2\pi)^{-d}\hat\Xi$ satisfying
Assumption~\ref{ass:A}, and $|f'-f|\le C|\omega|^{-2\beta-\gamma}$ for $|\omega|\ge1$;
\item $\int(f'/f-1)^2\,d\omega=\infty$;
\item the laws of $Y$ on $D$ under $K$ and under $K'$ coincide.
\end{enumerate}
```

**Lean** (`Microergodic.Paper.prop_oscill`):

```lean
theorem prop_oscill
    {d : ℕ}
    {f : Freq d → ℝ}
    {β : ℝ}
    {γ : ℝ}
    {c : ℝ}
    {C : ℝ}
    (hfm : Measurable f)
    (hc : 0 < c)
    (hf : ∀ (ω : Freq d), c * (1 + ‖ω‖) ^ (-(2 * β)) ≤ f ω ∧ f ω ≤ C * (1 + ‖ω‖) ^ (-(2 * β)))
    (hβ : ↑d / 2 < β)
    {D : Set (Freq d)}
    (hD : Bornology.IsBounded D)
    (hγ : 0 < γ)
    (hγd : γ ≤ ↑d / 2)
    {R₁ : ℝ}
    {R₂ : ℝ}
    (hR₁ : diam D < R₁)
    (hR₁₂ : R₁ < R₂) :
    ∃ (Ξ : Freq d → ℝ),
      Continuous Ξ ∧
        (∀ (x y : Freq d), ‖x‖ = ‖y‖ → Ξ x = Ξ y) ∧
          (∀ (x : Freq d), Ξ x ≠ 0 → R₁ ≤ ‖x‖ ∧ ‖x‖ ≤ R₂) ∧
            (∀ (ω : Freq d), paperFT (fun (x : Freq d) => ↑(Ξ x)) ω = ↑(cosFT Ξ ω)) ∧ OscillConclusion f Ξ β γ D := …
```

**Proved by:** `Microergodic.prop_oscill_radial_full` (`Microergodic/Supplement/OscillatingKernelRadial.lean`).

**Difference in form:** Ξ continuous, radial, supported in {R₁ ≤ |x| ≤ R₂}, every d ≥ 1; Hankel's expansion of the paper's proof is replaced by an energy method for the Bessel equation.

<a id="lem-pilot"></a>
## Supplement, Lemma (Pilot estimator) — `lem:pilot`

**Paper:**

```latex
Let $\mathcal R_N=\{k\in\Kp:N/2<|k|\le N\}$ and let $\tilde\beta=-\tfrac12\hat s$, where $\hat s$ is the ordinary least-squares slope of
$\log|X_k|^2$ on $\log|k|$ over $\mathcal R_N$. Under Assumptions~\ref{ass:A}--\ref{ass:B} in the isotropic case,
\[
\tilde\beta-\beta=O_P(N^{-d/2})+O(N^{-\min(\gamma_1,2)}),
\]
where $\gamma_1$ is to be read as $\gamma_{J+1}$ if $J=0$.
```

**Lean** (`Microergodic.Paper.lem_pilot`):

```lean
theorem lem_pilot
    {d : ℕ}
    {J : ℕ}
    {f : Freq d → ℝ}
    {c : Fin (J + (1 : ℕ)) → Freq d → ℝ}
    {R : Freq d → ℝ}
    {β : ℝ}
    {γ : Fin (J + (1 : ℕ)) → ℝ}
    {γR : ℝ}
    (hd : (0 : ℕ) < d)
    {J₀ : ℕ}
    (D : ContDesign d J₀)
    (hD : D.Admissible)
    (H : AssABJet f c R β γ γR)
    [x14 : IsFiniteMeasure (spectralMeasure volume f)]
    (hiso : ∃ (c₀ : ℝ), ∀ y ∈ sphere (0 : Freq d) (1 : ℝ), c (0 : Fin (J + (1 : ℕ))) y = c₀)
    {m : ℝ}
    (hm0 : (0 : ℝ) < m)
    (hm2 : m ≤ (2 : ℝ))
    (hmR : m ≤ γR)
    (hmj : ∀ (j : Fin (J + (1 : ℕ))), j ≠ (0 : Fin (J + (1 : ℕ))) → m ≤ γ j) :
    ∃ (U : ℕ → (Freq d → ℝ) → ℝ) (V : ℕ → ℝ),
      (∀ (N : ℕ) (ω : Freq d → ℝ), D.pilotLP (spectralMeasure volume f) N ω - β = U N ω + V N) ∧
        (IsBigOP (fun (x : ℕ) => gaussianField (spectralMeasure volume f)) atTop U fun (N : ℕ) =>
            D.R N ^ (-((↑d : ℝ) / (2 : ℝ)))) ∧
          ∃ (C : ℝ), ∀ᶠ (N : ℕ) in atTop, |V N| ≤ C * D.R N ^ (-m) := …
```

**Proved by:** `Microergodic.lem_pilot_AB` (`Microergodic/Supplement/PilotLemmasAB.lean`).

**Difference in form:** Hypotheses `AssABJet` are exactly Assumptions A–B (C² coefficients on the sphere, (B1), (B2) with derivative bounds on |ω| > 1), any admissible design, isotropic c₀; 0 < m ≤ min(2, γ_{J+1}, γ_j); the conclusion is β̃ − β = U_N + V_N with U_N = O_P(R_N^{-d/2}), |V_N| ≤ C R_N^{-m}.

<a id="lem-ratiopilot"></a>
## Supplement, Lemma (Ratio pilot) — `lem:ratiopilot`

**Paper:**

```latex
Let $\mathcal R'_N=\{k\in\Kp:N/4<|k|\le N/2\}$ and $\tilde\beta=-(2\log2)^{-1}(\#\mathcal R'_N)^{-1}\sum_{k\in\mathcal R'_N}\log(|X_{2k}|^2/|X_k|^2)$. Under
Assumptions~\ref{ass:A}--\ref{ass:B}, isotropic or not,
\[
\tilde\beta-\beta=O_P(N^{-d/2})+O(N^{-\min(\gamma_1,2)}),
\]
where $\gamma_1$ is to be read as $\gamma_{J+1}$ if $J=0$.
```

**Lean** (`Microergodic.Paper.lem_ratiopilot`):

```lean
theorem lem_ratiopilot
    {d : ℕ}
    {J : ℕ}
    {f : Freq d → ℝ}
    {c : Fin (J + (1 : ℕ)) → Freq d → ℝ}
    {R : Freq d → ℝ}
    {β : ℝ}
    {γ : Fin (J + (1 : ℕ)) → ℝ}
    {γR : ℝ}
    (hd : (0 : ℕ) < d)
    {J₀ : ℕ}
    (D : ContDesign d J₀)
    (hD : D.Admissible)
    (H : AssABJet f c R β γ γR)
    [x14 : IsFiniteMeasure (spectralMeasure volume f)]
    {m : ℝ}
    (hm0 : (0 : ℝ) < m)
    (hm2 : m ≤ (2 : ℝ))
    (hmR : m ≤ γR)
    (hmj : ∀ (j : Fin (J + (1 : ℕ))), j ≠ (0 : Fin (J + (1 : ℕ))) → m ≤ γ j) :
    ∃ (U : ℕ → (Freq d → ℝ) → ℝ) (V : ℕ → ℝ),
      (∀ (N : ℕ) (ω : Freq d → ℝ), D.pilotRatio (spectralMeasure volume f) N ω - β = U N ω + V N) ∧
        (IsBigOP (fun (x : ℕ) => gaussianField (spectralMeasure volume f)) atTop U fun (N : ℕ) =>
            D.R N ^ (-((↑d : ℝ) / (2 : ℝ)))) ∧
          ∃ (C : ℝ), ∀ᶠ (N : ℕ) in atTop, |V N| ≤ C * D.R N ^ (-m) := …
```

**Proved by:** `Microergodic.lem_ratiopilot_AB` (`Microergodic/Supplement/PilotLemmasAB.lean`).

**Difference in form:** As for `lem:pilot`, without isotropy.

<a id="prop-onestep"></a>
## Supplement, Proposition (one-step estimator) — `prop:onestep`

**Paper:**

```latex
Under Assumptions~\ref{ass:A}--\ref{ass:D}, with a basis compatible with $\theta$ and $K_0>0$ fixed, if $\tilde\beta-\beta=o_P(N^{-d/4}(\log N)^{-3/2})$,
then the conclusion of Theorem~\ref{thm:unknownbeta} holds. By Lemmas~\ref{lem:pilot} and~\ref{lem:ratiopilot}, this rate holds for the
log-periodogram pilot (isotropic case) and for the ratio pilot whenever $\min(\gamma_1,2)>d/4$; for the Mat\'ern family ($\gamma_1=2$) this means $d<8$.
```

**Lean** (`Microergodic.Paper.prop_onestep`):

```lean
theorem prop_onestep
    {d : ℕ}
    {J : ℕ}
    (D : ContDesign d J)
    (f : Freq d → ℝ)
    (μ : Fin (J + 1) → ℝ)
    (bF : ℝ → Fin (J + 1) → Freq d → ℝ)
    (eF : ℝ → Fin (J + 1) → Freq d → ℝ)
    (ℓ : ℝ → Fin (J + 1) → Freq d → ℝ)
    (𝓑 : Set ℝ)
    (β : ℝ)
    (γ : Fin (J + 1) → ℝ)
    (γR : ℝ)
    (M : ContModelD D f μ bF eF ℓ 𝓑 β γ γR)
    (hoff : MeasOffB bF 𝓑)
    [x15 : IsFiniteMeasure (spectralMeasure volume f)]
    (βt : ℕ → (Freq d → ℝ) → ℝ)
    (hβt : ∀ (N : ℕ), AEMeasurable (βt N) (gaussianField (spectralMeasure volume f)))
    (hpilot : IsLittleOP (fun (x : ℕ) => gaussianField (spectralMeasure volume f)) atTop (fun (N : ℕ) (ω : Freq d → ℝ) => βt N ω - β)
      fun (N : ℕ) => pilotRate (↑d) (D.R N))
    {Ω' : Type u_1}
    {mΩ' : MeasurableSpace Ω'}
    {P' : Measure Ω'}
    [x22 : IsProbabilityMeasure P']
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 2))}
    (hY : HasLaw Y (multivariateGaussian 0 ((μ 0 ^ 2 * D.kappa) • (extG (eF β) γ (ℓ β 0))⁻¹)) P') :
    (extG (eF β) γ (ℓ β 0)).PosDef ∧
      TendstoInDistribution
        (fun (N : ℕ) (ω : Freq d → ℝ) =>
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.aE (D.lamC bF β μ) N)))
            (WithLp.toLp 2 (D.errE bF (spectralMeasure volume f) βt β μ N ω)))
        atTop Y (fun (x : ℕ) => gaussianField (spectralMeasure volume f)) P' := …
```

**Proved by:** `Microergodic.thm_unknownbeta_pilot` (`Microergodic/Theorem3/SecondaryClaims.lean`).

**Difference in form:** Stated as Theorem 4's conclusion for any (a.e.-measurable) pilot at the paper's rate o_P(N^{-d/4}(log N)^{-3/2}), under `ContModelD` and `MeasOffB`; the pilots of Lemmas `lem:pilot`/`lem:ratiopilot` satisfy the rate (Theorem 4).

<a id="lem-disctaper"></a>
## Supplement, Lemma (Discrete taper) — `lem:disctaper`

**Paper:**

```latex
For $|\xi|_\infty\le\pi/h$ and every $M$, $|\hat\chi_h(\xi)-\hat\chi(\xi)|\le C_Mh^M$. For all $\xi$,
$|\hat\chi_h(\xi)|\le C_M\{1+\mathrm{dist}_h(\xi,0)\}^{-M}$, where $\mathrm{dist}_h$ is the distance modulo $(2\pi/h)\Z^d$.
```

**Lean** (`Microergodic.Paper.lem_disctaper`):

```lean
theorem lem_disctaper
    {d : ℕ}
    (hd : 0 < d)
    {χ : Freq d → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hs : HasCompactSupport χ)
    {h₀ : ℝ}
    (hh₀ : 0 < h₀)
    (M : ℝ) :
    ∃ (C : ℝ),
      ∀ (h : ℝ),
        0 < h →
          h ≤ h₀ →
            (∀ (ξ : Freq d),
                (∀ (i : Fin d), |ξ.ofLp i| ≤ π / h) →
                  ‖latticeHat (fun (t : Freq d) => ↑(χ t)) h ξ - paperFT (fun (t : Freq d) => ↑(χ t)) ξ‖ ≤ C * h ^ M) ∧
              ∀ (ξ : Freq d), ‖latticeHat (fun (t : Freq d) => ↑(χ t)) h ξ‖ ≤ C * (1 + distH h ξ) ^ (-M) := …
```

**Proved by:** `GaussianLean.lem_disctaper_lattice` (`GaussianLean/Fourier/PoissonSummation.lean`).

**Difference in form:** χ̂_h is the lattice sum h^d ∑_{t ∈ hℤ^d} χ(t)e^{-i⟨ξ,t⟩} (`latticeHat`), as in the paper; its identification with the periodization of χ̂ (Poisson summation) is `GaussianLean.poisson_lattice`. Constants uniform for h ∈ (0, h₀].

<a id="lem-alias"></a>
## Supplement, Lemma (Aliased symbols) — `lem:alias`

**Paper:**

```latex
Let $g$ satisfy $|g(\omega)|\le C(1+|\omega|)^{-s}$ with $s>d$, and $|\partial^ag(\omega)|\le C|\omega|^{-s-|a|}$ for $|\omega|\ge1$,
$|a|\le2$. Then $g_h=\sum_pg(\cdot+2\pi p/h)$ satisfies, uniformly in $h$, $g_h=g+\tilde g_h$ on $U_h$ with
\[
|\tilde g_h(\omega)|\le Ch^{s},\qquad|\partial^a\tilde g_h(\omega)|\le Ch^{s+|a|}\quad(\omega\in U_h,\ |a|\le2).
\]
In particular, for $1\le|\omega|$ and $\omega\in U_h$, $|\partial^ag_h(\omega)|\le C|\omega|^{-s-|a|}$, and if $g\asymp(1+|\omega|)^{-s}$ (so $g\ge0$ and $\tilde g_h\ge0$) then
$g_h\asymp(1+|\omega|)^{-s}$ on $U_h$.
```

**Lean** (`Microergodic.Paper.lem_alias`):

```lean
theorem lem_alias
    {d : ℕ}
    {E : Type u_1}
    [x3 : NormedAddCommGroup E]
    [x4 : NormedSpace ℝ E]
    [x5 : CompleteSpace E]
    {g : Freq d → E}
    {g1 : Freq d → Freq d →L[ℝ] E}
    {g2 : Freq d → Freq d →L[ℝ] Freq d →L[ℝ] E}
    {s : ℝ}
    {C : ℝ}
    {c' : ℝ}
    {h : ℝ}
    (hs : ↑d < s)
    (hC : 0 ≤ C)
    (hg : ∀ (ξ : Freq d), 1 ≤ ‖ξ‖ → ‖g ξ‖ ≤ C * ‖ξ‖ ^ (-s))
    (hg1d : ∀ (ξ : Freq d), 1 ≤ ‖ξ‖ → HasFDerivAt g (g1 ξ) ξ)
    (hg1 : ∀ (ξ : Freq d), 1 ≤ ‖ξ‖ → ‖g1 ξ‖ ≤ C * ‖ξ‖ ^ (-(s + 1)))
    (hg2d : ∀ (ξ : Freq d), 1 ≤ ‖ξ‖ → HasFDerivAt g1 (g2 ξ) ξ)
    (hg2 : ∀ (ξ : Freq d), 1 ≤ ‖ξ‖ → ‖g2 ξ‖ ≤ C * ‖ξ‖ ^ (-(s + 2)))
    (hc' : c' < 2)
    (hh : 0 < h)
    (hh2 : h ≤ (2 - c') * π)
    {ω : Freq d}
    (hω : ‖ω‖ ≤ c' * π / h) :
    have κ := (2 - c') * π;
    ∑' (p : Fin d → ℤ), g (ω + latticePt d (2 * π / h) p) = g ω + aliasTail g h ω ∧
      ‖aliasTail g h ω‖ ≤ C * κ ^ (-s) * latticeZeta d s * h ^ s ∧
        (HasFDerivAt (aliasTail g h) (aliasTail g1 h ω) ω ∧
            ‖aliasTail g1 h ω‖ ≤ C * κ ^ (-(s + 1)) * latticeZeta d (s + 1) * h ^ (s + 1)) ∧
          (HasFDerivAt (aliasTail g1 h) (aliasTail g2 h ω) ω ∧
              ‖aliasTail g2 h ω‖ ≤ C * κ ^ (-(s + 2)) * latticeZeta d (s + 2) * h ^ (s + 2)) ∧
            (1 ≤ ‖ω‖ →
              ‖∑' (p : Fin d → ℤ), g (ω + latticePt d (2 * π / h) p)‖ ≤
                  (C + C * κ ^ (-s) * latticeZeta d s * (c' * π) ^ s) * ‖ω‖ ^ (-s) ∧
                HasFDerivAt (fun (y : Freq d) => ∑' (p : Fin d → ℤ), g (y + latticePt d (2 * π / h) p))
                    (g1 ω + aliasTail g1 h ω) ω ∧
                  ‖g1 ω + aliasTail g1 h ω‖ ≤
                      (C + C * κ ^ (-(s + 1)) * latticeZeta d (s + 1) * (c' * π) ^ (s + 1)) * ‖ω‖ ^ (-(s + 1)) ∧
                    HasFDerivAt (fun (y : Freq d) => g1 y + aliasTail g1 h y) (g2 ω + aliasTail g2 h ω) ω ∧
                      ‖g2 ω + aliasTail g2 h ω‖ ≤
                        (C + C * κ ^ (-(s + 2)) * latticeZeta d (s + 2) * (c' * π) ^ (s + 2)) * ‖ω‖ ^ (-(s + 2))) := …
```

**Proved by:** `GaussianLean.lem_alias_paper_range` (`GaussianLean/Fourier/AliasedSymbolsFullRange.lean`).

**Difference in form:** Range h ≤ (2 − c′)π; Fréchet derivatives instead of ∂^a.

<a id="lem-gridlambda"></a>
## Supplement, Lemma (Gridded smoothness regressor) — `lem:gridlambda`

**Paper:**

```latex
Under the assumptions of Theorem~\ref{thm:grid}(b), uniformly over $K_0\le|k|\le c\pi/h$,
\begin{gather*}
\lambda^h(k):=\sum_j\mu_j\frac{\partial_\beta B^h_j(k;\beta)}{B^h_0(k;\beta)}=-\mu_0\{2\log|k|-L_c(hk)\}+r^h_k,\\
|r^h_k|\le C|k|^{-\delta_*}\{1+\log(1/h)\},
\end{gather*}
and $|\nabla_k\lambda^h(k)|\le C|k|^{-1}$. Moreover, for $r\le3$ and uniformly for $\beta'$
near $\beta$, $|\partial^r_\beta B^h_j(k;\beta')|/B^h_0(k;\tilde\beta)\le C|k|^{-\gamma_j}\{1+\log(1/h)\}^r$.
```

**Lean** (`Microergodic.Paper.lem_gridlambda`):

```lean
theorem lem_gridlambda :
  (∀ {d : ℕ}
      {J : ℕ}
      {D : GridDesign d J}
      {f : Freq d → ℝ}
      {μ : Fin (J + 1) → ℝ}
      {bF : ℝ → Fin (J + 1) → Freq d → ℝ}
      {eF : ℝ → Fin (J + 1) → Freq d → ℝ}
      {ℓ : ℝ → Fin (J + 1) → Freq d → ℝ}
      {𝓑 : Set ℝ}
      {β : ℝ}
      {γ : Fin (J + 1) → ℝ}
      {γR : ℝ}
      (M : GridModelD D f μ bF eF ℓ 𝓑 β γ γR),
      ∃ (δ : ℝ),
        0 < δ ∧
          ∃ (C : ℝ),
            ∀ (N : ℕ),
              ∀ k ∈ D.K N,
                |D.dBb bF β N 0 k / D.Bb bF β N 0 k +
                      (2 * Real.log ‖freqPt D.L k‖ - Lc (eF β 0) (ℓ β 0) β (D.h N • freqPt D.L k))| ≤
                  C * ‖freqPt D.L k‖ ^ (-δ) * (1 + |Real.log (D.h N)|)) ∧
  (∀ {d : ℕ}
      {J : ℕ}
      {D : GridDesign d J}
      {f : Freq d → ℝ}
      {μ : Fin (J + 1) → ℝ}
      {bF : ℝ → Fin (J + 1) → Freq d → ℝ}
      {eF : ℝ → Fin (J + 1) → Freq d → ℝ}
      {ℓ : ℝ → Fin (J + 1) → Freq d → ℝ}
      {𝓑 : Set ℝ}
      {β : ℝ}
      {γ : Fin (J + 1) → ℝ}
      {γR : ℝ}
      (M : GridModelD D f μ bF eF ℓ 𝓑 β γ γR),
      GridLamGrad D bF β μ) := …
```

**Proved by:** `Microergodic.GridModelD.expansion0` (`Microergodic/Grid/LogCommutatorExpansion.lean`), `Microergodic.GridModelD.gridLamGrad` (`Microergodic/Grid/LambdaGradient.lean`).

**Difference in form:** Under `GridModelD`: the expansion of λ^h with the j = 0 log-commutator (first conjunct) and the gradient bound `GridLamGrad` (second); the β′-derivative bounds of the last sentence are `GridModelD` lemmas in `Microergodic/Grid/BetaDerivatives.lean`.

<a id="lem-gridpilot"></a>
## Supplement, Lemma (Gridded ratio pilot) — `lem:gridpilot`

**Paper:**

```latex
Let $M=\lfloor h^{-(1-\eta)}\rfloor$ with $\eta\in(0,1)$, $\mathcal R''_M=\{k\in\Kp:M/4<|k|\le M/2\}$ and
$\tilde\beta=-(2\log2)^{-1}(\#\mathcal R''_M)^{-1}\sum_{k\in\mathcal R''_M}\log(|X^h_{2k}|^2/|X^h_k|^2)$. Then
\[
\tilde\beta-\beta=O_P(M^{-d/2})+O(M^{-\min(\gamma_1,2)})+O((hM)^{2\beta}).
\]
In particular $\tilde\beta-\beta=o_P(h^{d/4}\{\log(1/h)\}^{-3/2})$ whenever $d/(8\beta)<\eta<\min\{\frac12,1-d/(4\min(\gamma_1,2))\}$; here and
above, $\gamma_1$ is read as $\gamma_{J+1}$ when $J=0$.
```

**Lean** (`Microergodic.Paper.lem_gridpilot`):

```lean
theorem lem_gridpilot
    {d : ℕ}
    {J : ℕ}
    {D : GridDesign d J}
    {f : Freq d → ℝ}
    {μ : Fin (J + 1) → ℝ}
    {bF : ℝ → Fin (J + 1) → Freq d → ℝ}
    {eF : ℝ → Fin (J + 1) → Freq d → ℝ}
    {ℓ : ℝ → Fin (J + 1) → Freq d → ℝ}
    {𝓑 : Set ℝ}
    {β : ℝ}
    {γ : Fin (J + 1) → ℝ}
    {γR : ℝ}
    (M : GridModelD D f μ bF eF ℓ 𝓑 β γ γR)
    {m : ℝ}
    {η : ℝ}
    (hη0 : 0 < η)
    (hη1 : η < 1)
    (hm0 : 0 < m)
    (hm2 : m ≤ 2)
    (hmR : m ≤ γR)
    (hmj : ∀ (j : Fin (J + 1)), j ≠ 0 → m ≤ γ j) :
    GridPilotFacts D f β m η := …
```

**Proved by:** `Microergodic.GridModelD.gridPilotFactsY` (`Microergodic/Grid/PilotFacts.lean`).

**Difference in form:** Under `GridModelD`, 0 < m ≤ min(2, γ_{J+1}, γ_j), 0 < η < 1; the conclusion is the structure `GridPilotFacts` (pilot decomposition and rates).

<a id="cor-familiesfull"></a>
## Supplement, Corollary (Other families, full statement) — `cor:familiesfull`

**Paper:**

```latex
Assumption~\ref{ass:B} holds in the following cases (Section~\ref{app:families}):
\begin{enumerate}
\item \emph{Generalized Cauchy} $\sigma^2(1+(|x|/a)^\delta)^{-\beta_c/\delta}$ with $\beta_c>d$ and $\delta\in(0,2)$ known, and $\theta=(\sigma^2,a)$
(Proposition~\ref{prop:gc}). Here $2\beta=d+\delta$. The jet
coefficients are proportional to $\sigma^2a^{-j\delta}$ with relative orders $(j-1)\delta$, for $j\delta\notin2\mathbb N$. Hence $\sigma^2$ and $a$
are separately microergodic iff some $j\ge2$ has $(j-1)\delta\le d/2$ and $j\delta\notin2\mathbb N$. They are then consistent and asymptotically
normal with the basis $b_j=\langle\omega\rangle^{-2\beta-\gamma_j}$, where $\langle\omega\rangle$ is smooth, positive, and equal to $|\omega|$ for
$|\omega|\ge1$; this basis satisfies Assumption~\ref{ass:C} with $T=I$.
For $\delta>d/2$ only $j=1$ is admissible and only
$\sigma^2a^{-\delta}$ is microergodic, in agreement with [BevilacquaFaouzi2019], who treat exactly this range, $\delta\in(d/2,2)$ with $d\le3$.
\item \emph{Mat\'ern mixtures} $\sum_l w_l\sigma_l^2M(\nu_l,\alpha_l)$, with $M$ the unit-variance Mat\'ern covariance, with $w_l>0$, known smoothness parameters $\nu_l$, and $\nu_1=\min_l\nu_l$ (Assumption~\ref{ass:B} requires
$\theta$-free orders; the estimation statements use the basis $\langle\omega\rangle^{-2\beta-\gamma_j}$ of item~1), where the weights and variances enter only through the products $w_l\sigma_l^2$: the jet has relative orders $\{2(\nu_l-\nu_1)+2j\}$, with coinciding orders
merged. Each jet coefficient of order $\gamma<d/2$ (respectively $=d/2$) is estimable at rate $N^{-(d/2-\gamma)}$ (respectively
$(\log N)^{-1/2}$). If no orders coincide, the coefficient of order $2(\nu_l-\nu_1)$ is $C_{\nu_l}w_l\sigma_l^2\alpha_l^{2\nu_l}$ (so $w_l$ and $\sigma_l^2$ are not separately identifiable). Under this hypothesis, $w_l\sigma_l^2$ is recovered from the jet when $\alpha_l$ is known, or is identified by a higher-order coefficient whose order is distinct from the others and at most
$d/2$. With unit gaps, in the setting of [MixtureIdent2023], the order $2$ is shared by the second component and the $\alpha_1^2$-term of the first, and
$d=4$ is the boundary case for this merged coefficient,
$C_{\nu_2}w_2\sigma_2^2\alpha_2^{2\nu_2}-(\nu_1+d/2)C_{\nu_1}w_1\sigma_1^2\alpha_1^{2\nu_1+2}$: in $d=4$ it is microergodic and estimable at rate $(\log N)^{-1/2}$ by
Theorem~\ref{thm:clt}.
\item \emph{Geometric anisotropy} $f(\omega)=C_\nu\phi\,(\alpha^2+|A\omega|^2)^{-\beta}$ with $A$ invertible (any factor $|\det A|$ arising from a different
normalization is absorbed into $\phi$). Assumption~\ref{ass:B} holds with direction-dependent
coefficients $c_j(\theta,y)\propto\alpha^{2j}|Ay|^{-2\beta-2j}$, $y\in S^{d-1}$, so Theorem~\ref{thm:dichotomy} applies with $A$ unknown: the
microergodic parameters are the functions of these coefficients. Since $c_0(y)\propto\phi\,(y^\top A^\top Ay)^{-\beta}$, the leading
coefficient identifies the matrix $\phi^{-1/\beta}A^\top A$ in every dimension, and when $d\ge4$ the ratio $c_1/c_0=-\beta\alpha^2|Ay|^{-2}$ identifies
$\alpha^{-2}A^\top A$ in addition. (The parametrization is redundant: $(A,\alpha)\mapsto(tA,t\alpha)$, with $\phi$ rescaled, leaves $f$ unchanged.)
\emph{Known shape.} Let $s=|\det A|^{2/d}$ and $\Omega=A^\top A/s$, so $\det\Omega=1$, and suppose $\Omega$ is known. Then
$f(\omega)=C_\nu\phi s^{-\beta}(\alpha^2/s+\omega^\top\Omega\omega)^{-\beta}$, and the basis $b_j=(\alpha_b^2+\omega^\top\Omega\omega)^{-\beta-j}$ satisfies
Assumption~\ref{ass:C} with $e_i(y)=(y^\top\Omega y)^{-\beta-i}$ and the same matrix $T$ as for Mat\'ern, and is compatible with $\theta$
(Section~\ref{app:families}). Theorem~\ref{thm:clt} applies with $\mu_0=C_\nu\phi s^{-\beta}$ and $\mu_1=-\mu_0\beta(\alpha^2/s-\alpha_b^2)$; in
particular, in $d=4$ the estimator $\hat\alpha_\Omega^2=\alpha_b^2-\hat\mu_1/(\beta\hat\mu_0)$ of $\alpha^2/s$ has exactly the limit of
Corollary~\ref{cor:matern}: $G=I$ for any known $\Omega$, since $\gamma_1=d/2$, and the normalization $\det\Omega=1$ fixes the constant of the
logarithmic rate, because $\int_{S^{d-1}}(y^\top\Omega y)^{-d/2}d\sigma(y)=|S^{d-1}|(\det\Omega)^{-1/2}=|S^{d-1}|$. Together with
$\Omega$, the amplitudes determine $\phi^{-1/\beta}A^\top A$ and $\alpha^{-2}A^\top A$. \emph{Unknown shape.} Estimation with $\Omega$
unknown requires estimating a nonlinear shape parameter jointly with the amplitudes, as for the smoothness in Section~\ref{sec:unknownbeta};
we leave it open. For $d>4$, [Anderes2010] gives strongly consistent quadratic-variation estimators of the normalized $A$, of
$\sigma^2\alpha^{2\nu}$ and of $\alpha$, without a limiting distribution.
\end{enumerate}
```

**Lean** (`Microergodic.Paper.cor_familiesfull`):

```lean
theorem cor_familiesfull :
  (∀ {d : ℕ}
      {δ : ℝ}
      {βc : ℝ}
      (hd : 0 < d)
      (hδ : 0 < δ)
      (h2 : δ < 2)
      (hβd : ↑d < βc)
      (θ : GCParam)
      (D : ContDesign d (gcFam d δ βc).J)
      (hD : D.Admissible)
      (hb : D.b = brkBasis (gcFam d δ βc).β (gcGam d δ βc))
      [x12 : IsFiniteMeasure (spectralMeasure volume (gcF d δ βc θ))]
      {Ω' : Type u_1}
      {mΩ' : MeasurableSpace Ω'}
      {P' : Measure Ω'}
      [x16 : IsProbabilityMeasure P']
      {Y : Ω' → EuclideanSpace ℝ (Fin ((gcFam d δ βc).J + 1))}
      (hY : HasLaw Y (multivariateGaussian 0 ((gcJet d δ βc θ 0 ^ 2 * D.kappa) • (contG (mDir (d := d) (gcFam d δ βc).J) (gcGam d δ βc))⁻¹))
        P'),
      (contG (mDir (d := d) (gcFam d δ βc).J) (gcGam d δ βc)).PosDef ∧
        TendstoInDistribution
            (fun (N : ℕ) (ω : Freq d → ℝ) =>
              (Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) D.a))
                (WithLp.toLp 2 (D.est (spectralMeasure volume (gcF d δ βc θ)) N ω) -
                  WithLp.toLp 2 fun (j : Fin ((gcFam d δ βc).J + 1)) => gcJet d δ βc θ ↑j))
            atTop Y (fun (x : ℕ) => gaussianField (spectralMeasure volume (gcF d δ βc θ))) P' ∧
          (∀ (j : Fin ((gcFam d δ βc).J + 1)),
              gcGam d δ βc j < ↑d / 2 →
                ∃ c > 0, Tendsto (fun (N : ℕ) => gramDiag (D.K N) D.a j / D.R N ^ (↑d - 2 * gcGam d δ βc j)) atTop (𝓝 c)) ∧
            ∀ (j : Fin ((gcFam d δ βc).J + 1)),
              gcGam d δ βc j = ↑d / 2 →
                ∃ c > 0, Tendsto (fun (N : ℕ) => gramDiag (D.K N) D.a j / Real.log (D.R N)) atTop (𝓝 c)) ∧
  (∀ {L : ℕ}
      {d : ℕ}
      {ν : Fin (L + 1) → ℝ}
      (hν : ∀ (l : Fin (L + 1)), 0 < ν l)
      (h0 : ∀ (l : Fin (L + 1)), ν 0 ≤ ν l)
      (hd : 0 < d)
      (θ : MixParam L)
      (D : ContDesign d (mixFam d ν).J)
      (hD : D.Admissible)
      (hb : D.b = brkBasis (mixFam d ν).β (mixGam d ν))
      [x11 : IsFiniteMeasure (spectralMeasure volume ((mixFam d ν).f θ))]
      {Ω' : Type u_1}
      {mΩ' : MeasurableSpace Ω'}
      {P' : Measure Ω'}
      [x15 : IsProbabilityMeasure P']
      {Y : Ω' → EuclideanSpace ℝ (Fin ((mixFam d ν).J + 1))}
      (hY : HasLaw Y (multivariateGaussian 0 ((mixJet d ν θ 0 ^ 2 * D.kappa) • (contG (mDir (d := d) (mixFam d ν).J) (mixGam d ν))⁻¹)) P'),
      (contG (mDir (d := d) (mixFam d ν).J) (mixGam d ν)).PosDef ∧
        TendstoInDistribution
            (fun (N : ℕ) (ω : Freq d → ℝ) =>
              (Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) D.a))
                (WithLp.toLp 2 (D.est (spectralMeasure volume ((mixFam d ν).f θ)) N ω) -
                  WithLp.toLp 2 fun (j : Fin ((mixFam d ν).J + 1)) => mixJet d ν θ ↑j))
            atTop Y (fun (x : ℕ) => gaussianField (spectralMeasure volume ((mixFam d ν).f θ))) P' ∧
          (∀ (j : Fin ((mixFam d ν).J + 1)),
              mixGam d ν j < ↑d / 2 →
                ∃ c > 0, Tendsto (fun (N : ℕ) => gramDiag (D.K N) D.a j / D.R N ^ (↑d - 2 * mixGam d ν j)) atTop (𝓝 c)) ∧
            ∀ (j : Fin ((mixFam d ν).J + 1)),
              mixGam d ν j = ↑d / 2 → ∃ c > 0, Tendsto (fun (N : ℕ) => gramDiag (D.K N) D.a j / Real.log (D.R N)) atTop (𝓝 c)) ∧
  (∀ {d : ℕ}
      {ν : ℝ}
      {J : ℕ}
      (hd : 0 < d)
      (hJ : 4 * J ≤ d)
      (hJ' : d < 4 * (J + 1))
      (hν : 0 < ν)
      (θ : AnisoParam d)
      {B : Matrix (Fin d) (Fin d) ℝ}
      (hB : B.det ≠ 0)
      {s : ℝ}
      (hs : 0 < s)
      (hshape : θ.Aᵀ * θ.A = s • (Bᵀ * B))
      {αb2 : ℝ}
      (hA : 0 < αb2)
      (D : ContDesign d J)
      (hD : D.Admissible)
      (hb : D.b = aBasis (bEquiv B hB) αb2 J (ν + ↑d / 2))
      [x19 : IsFiniteMeasure (spectralMeasure volume ((anisoFam d ν).f θ))]
      {Ω' : Type u_1}
      {mΩ' : MeasurableSpace Ω'}
      {P' : Measure Ω'}
      [x23 : IsProbabilityMeasure P']
      {Y : Ω' → EuclideanSpace ℝ (Fin (J + 1))}
      (hY : HasLaw Y
        (multivariateGaussian 0
          ((mMu (maternCnu d ν * θ.φ * s ^ (-(ν + ↑d / 2))) (θ.α ^ 2 / s) αb2 (ν + ↑d / 2) J 0 ^ 2 * D.kappa) •
            (contG (aDir (bEquiv B hB) J (ν + ↑d / 2)) (mGamma J))⁻¹))
        P'),
      (contG (aDir (bEquiv B hB) J (ν + ↑d / 2)) (mGamma J)).PosDef ∧
        TendstoInDistribution
          (fun (N : ℕ) (ω : Freq d → ℝ) =>
            (Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) D.a))
              (WithLp.toLp 2 (D.est (spectralMeasure volume ((anisoFam d ν).f θ)) N ω) -
                WithLp.toLp 2 (mMu (maternCnu d ν * θ.φ * s ^ (-(ν + ↑d / 2))) (θ.α ^ 2 / s) αb2 (ν + ↑d / 2) J)))
          atTop Y (fun (x : ℕ) => gaussianField (spectralMeasure volume ((anisoFam d ν).f θ))) P') := …
```

**Proved by:** `Microergodic.cor_families_gc_clt_design` (`Microergodic/Families/AnyDesign.lean`), `Microergodic.cor_families_mixture_clt_design` (`Microergodic/Families/AnyDesign.lean`), `Microergodic.cor_families_aniso_clt_design` (`Microergodic/Families/AnyDesign.lean`).

**Difference in form:** The estimation statements, for any admissible design: generalized Cauchy and Matérn mixtures with the bracket basis ⟨ω⟩^{-2β-γ_j}, geometric anisotropy with known shape; the identification statements are those of `cor:families`.

<a id="lem-homog"></a>
## Supplement, Lemma (Homogeneous symbol estimate) — `lem:homog`

**Paper:**

```latex
Let $g$ be supported in $\{|x|\le1/2\}$, smooth on $\{x\ne0\}$, with $|\partial^ag(x)|\le C|x|^{s-|a|}$ for $|a|\le d+\lceil s\rceil+4$,
where $s>-d$. Then for $|\omega|\ge1$ and $|b|\le2$, $|\partial^b\hat g(\omega)|\le C'|\omega|^{-d-s-|b|}$.
```

**Lean** (`Microergodic.Paper.lem_homog`):

```lean
theorem lem_homog
    {V : Type u_1}
    [x2 : NormedAddCommGroup V]
    [x3 : InnerProductSpace ℝ V]
    [x4 : FiniteDimensional ℝ V]
    [x5 : MeasurableSpace V]
    [x6 : BorelSpace V]
    (hn : 0 < Module.finrank ℝ V)
    {g : V → ℂ}
    {s : ℝ}
    {C : ℝ}
    {L : ℕ}
    (ha : 0 < s + ↑(Module.finrank ℝ V))
    (hL : s + ↑(Module.finrank ℝ V) < ↑L)
    (hsupp : ∀ (x : V), 1 / 2 < ‖x‖ → g x = 0)
    (hgd : ContDiffOn ℝ (↑L) g {x : V | x ≠ 0})
    (hbd : ∀ i ≤ L, ∀ (x : V), x ≠ 0 → ‖iteratedFDeriv ℝ i g x‖ ≤ C * ‖x‖ ^ (s - ↑i)) :
    ∃ (K : ℝ), ∀ (ω : V), 1 ≤ ‖ω‖ → ‖FourierTransform.fourier g ω‖ ≤ K * ‖ω‖ ^ (-(s + ↑(Module.finrank ℝ V))) := …
```

**Proved by:** `GaussianLean.lem_homog_paper` (`GaussianLean/Fourier/HomogeneousPartition.lean`).

**Difference in form:** Mathlib's Fourier convention (constant (2π)^{s+d}); g is C^L on {x ≠ 0} for any L > s + |b| + d (the paper's L = d + ⌈s⌉ + 4 qualifies); stated for b = 0 (the cases |b| = 1, 2 are `lem_homog_paper_b1`, `lem_homog_paper_b2`).

<a id="lem-power"></a>
## Supplement, Lemma (Power terms) — `lem:power`

**Paper:**

```latex
Let $\zeta\in C_c^\infty$ be radial with $\zeta=1$ near $0$, and let $s>-d$, $s\notin\{0,2,4,\dots\}$. Then $(2\pi)^{-d}\widehat{\zeta|\cdot|^s}(\omega)=c_{d,s}|\omega|^{-d-s}+O(|\omega|^{-M})$
for $|\omega|\ge1$, with matching bounds for two derivatives and
\[
c_{d,s}=\frac{2^{s}\Gamma(\frac{d+s}{2})}{\pi^{d/2}\Gamma(-\frac s2)}.
\]
If $s\in\{0,2,4,\dots\}$, then $\zeta|\cdot|^s$ is smooth and its transform is $O(|\omega|^{-M})$.
```

**Lean** (`Microergodic.Paper.lem_power`):

```lean
theorem lem_power
    {V : Type u_1}
    [x2 : NormedAddCommGroup V]
    [x3 : InnerProductSpace ℝ V]
    [x4 : FiniteDimensional ℝ V]
    [x5 : MeasurableSpace V]
    [x6 : BorelSpace V]
    {ζ : V → ℝ}
    {s : ℝ}
    [x9 : Nontrivial V]
    (hζ : IsCutoff ζ)
    (hs : -dimR V < s)
    (hk : ∀ (k : ℕ), s ≠ 2 * ↑k)
    (M : ℝ) :
    ∃ (C : ℝ),
      ∀ k ≤ 2,
        ∀ (ξ : V),
          1 ≤ ‖ξ‖ →
            ‖iteratedFDeriv ℝ k
                  (fun (ξ : V) => ↑((2 * π) ^ (-dimR V)) * powFT ζ s ξ - ↑(cPow (dimR V) s) * ↑(‖ξ‖ ^ (-(dimR V + s)))) ξ‖ ≤
              C * ‖ξ‖ ^ (-M) := …
```

**Proved by:** `GaussianLean.lem_power` (`GaussianLean/PowerTerms/FourierPower.lean`).

**Difference in form:** —

<a id="prop-gc"></a>
## Supplement, Proposition (Generalized Cauchy) — `prop:gc`

**Paper:**

```latex
Let $K(x)=\sigma^2(1+(|x|/a)^\delta)^{-\beta_c/\delta}$ with $0<\delta<2$ and $\beta_c>d$ known, and $\theta=(\sigma^2,a)$. Then Assumptions~\ref{ass:A}--\ref{ass:B} hold with
$2\beta=d+\delta$. The jet terms are indexed by $j\ge1$ with $j\delta\notin2\mathbb N$, have relative order $\gamma=(j-1)\delta$,
and have coefficients
\[
c^{(j)}=\sigma^2a^{-j\delta}\binom{-\beta_c/\delta}{j}c_{d,j\delta}.
\]
In particular $\sigma^2$ and $a$ are separately microergodic iff there is $j\ge2$ with $(j-1)\delta\le d/2$ and $j\delta\notin2\mathbb N$.
```

**Lean** (`Microergodic.Paper.prop_gc`):

```lean
theorem prop_gc :
  (∀ {d : ℕ}
      {δ : ℝ}
      {βc : ℝ}
      (hd : 0 < d)
      (hδ : 0 < δ)
      (h2 : δ < 2)
      (hβd : ↑d < βc)
      (hpos : GCPos d δ βc)
      (hB : GCB1 d δ βc),
      (gcFam d δ βc).AssumptionA) ∧
  (∀ {d : ℕ}
      {δ : ℝ}
      {βc : ℝ}
      (hd : 0 < d)
      (hδ : 0 < δ)
      (h2 : δ < 2)
      (hβd : ↑d < βc)
      (hB : GCB1 d δ βc),
      (gcFam d δ βc).AssumptionB_paper) ∧
  (∀ {d : ℕ}
      {δ : ℝ}
      {βc : ℝ}
      (hd : 0 < d)
      (hδ : 0 < δ)
      (h2 : δ < 2)
      (hβd : ↑d < βc)
      {D : Set (Freq d)}
      (hD : Bornology.IsBounded D)
      (hDi : (interior D).Nonempty)
      {X : Type u_1}
      (g : GCParam → X),
      IsMicroergodic (gcLawU hd hδ h2 hβd) D g ↔
        ∀ (θ θ' : GCParam), (∀ (j : ℕ), GCJet (↑d) δ j → gcCoef d δ βc θ j = gcCoef d δ βc θ' j) → g θ = g θ') := …
```

**Proved by:** `Microergodic.gcFam_assumptionA` (`Microergodic/Families/GeneralizedCauchyAB.lean`), `Microergodic.gcFam_assumptionB_paper` (`Microergodic/Families/GeneralizedCauchyAB.lean`), `Microergodic.cor_families_gc_microergodic_iff_uncond` (`Microergodic/Families/GeneralizedCauchyB1.lean`).

**Difference in form:** Assumption A (positivity `gcPos`), Assumption B (`AssumptionB_paper`, expansion `gcB1`) and the separate-microergodicity criterion, for the generalized Cauchy family `gcFam`.
