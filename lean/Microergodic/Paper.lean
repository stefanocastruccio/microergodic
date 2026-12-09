import Mathlib
import GaussianLean.CLT.GaussianQuadForms
import GaussianLean.Fourier.AliasedSymbolsFullRange
import GaussianLean.Fourier.HomogeneousPartition
import GaussianLean.Fourier.LocalStationarityWindow
import GaussianLean.Fourier.Localization
import GaussianLean.Fourier.NoConcentrationSets
import GaussianLean.Fourier.PoissonSummation
import GaussianLean.Fourier.SmoothingSymbols
import GaussianLean.Lattice.HalfAnnulusRates
import GaussianLean.Lattice.HalfAnnulusSums
import GaussianLean.Lattice.PeetreNonneg
import GaussianLean.PowerTerms.FourierPower
import Microergodic.Families.AnisotropyAB
import Microergodic.Families.AnyDesign
import Microergodic.Families.GeneralizedCauchyAB
import Microergodic.Families.GeneralizedCauchyB1
import Microergodic.Families.MaternAllDimensions
import Microergodic.Families.MixturesAB
import Microergodic.Families.RemainingClaims
import Microergodic.Grid.LambdaGradient
import Microergodic.Grid.LogCommutatorExpansion
import Microergodic.Grid.PilotFacts
import Microergodic.Grid.Theorem5Shift
import Microergodic.Supplement.OscillatingKernelRadial
import Microergodic.Supplement.PilotLemmasAB
import Microergodic.Theorem1.JetDichotomy
import Microergodic.Theorem2.L2OperatorForm
import Microergodic.Theorem2.SquareRootForm
import Microergodic.Theorem3.AsymptoticNormality
import Microergodic.Theorem3.LemmaG
import Microergodic.Theorem3.SecondaryClaims
import Microergodic.Theorem4.PaperNormalization

/-!
# The paper's numbered statements

One theorem per numbered statement of the paper and its supplement (Theorem 5 split into parts (a) and (b)), in the
order of the paper. Each docstring quotes the paper's statement (LaTeX source) and names the library theorem that proves
it; each statement below is that theorem's statement written out in full, and the proof is the library theorem itself.
When the paper statement has several parts proved by separate library theorems, the Lean statement is their conjunction.
Whether each Lean statement says what the paper says is checked by reading; see `STATEMENTS.md`.
-/

universe u u_1 u_2

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean Microergodic Finset Metric Real Set
open scoped Topology NNReal ENNReal MatrixOrder

set_option linter.unusedVariables false

namespace Microergodic.Paper

/-- **Theorem 1 (Jet dichotomy)**, paper label `thm:dichotomy`.

Paper statement:

```latex
Let the family $\{f_\theta\}$ satisfy Assumption~\ref{ass:A} and part (B1) of Assumption~\ref{ass:B}, let $\theta,\theta'\in\Theta$, and let
$D\subset\R^d$ be bounded. If
$M_d(\theta)=M_d(\theta')$, then $P_\theta|_D$ and $P_{\theta'}|_D$ are equivalent. If $M_d(\theta)\ne M_d(\theta')$ and $D$ has nonempty
interior, they are mutually singular.
```

Proved by `Microergodic.thm_dichotomy_paper`. -/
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
            θ θ' D) :=
  @Microergodic.thm_dichotomy_paper d Θ F hA hB heven hmeas θ θ' D hD

/-- **Theorem 2 (Fisher information along the jet)**, paper label `thm:fisher`.

Paper statement:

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

Proved by `Microergodic.thm_fisher_L2_sqrt`, `Microergodic.thm_fisher_L2_uniform` (one conjunct each). -/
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
                                ∫⁻ (ω : Freq d), ENNReal.ofReal ((g ω / F.f θ ω) ^ 2) < ∞) :=
  ⟨@Microergodic.thm_fisher_L2_sqrt, @Microergodic.thm_fisher_L2_uniform⟩

/-- **Theorem 3 (Asymptotic normality)**, paper label `thm:clt`.

Paper statement:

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

Proved by `Microergodic.thm_clt_full2`. -/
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
        atTop Y (fun (x : ℕ) => gaussianField (spectralMeasure volume f)) P' :=
  @Microergodic.thm_clt_full2 d J D f μ e β γ γR M x11 Ω' mΩ' P' x15 Y hY

/-- **Corollary 1 (Matérn in every dimension)**, paper label `cor:materall`.

Paper statement:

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

Proved by `Microergodic.cor_materall_ident_le3`, `Microergodic.cor_materall_ident_ge4`, `Microergodic.cor_materall_c2`, `Microergodic.cor_materall_phi_rate`, `Microergodic.cor_materall_range_design` (one conjunct each). -/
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
            (𝓝 c)) :=
  ⟨@Microergodic.cor_materall_ident_le3, @Microergodic.cor_materall_ident_ge4, @Microergodic.cor_materall_c2, @Microergodic.cor_materall_phi_rate, @Microergodic.cor_materall_range_design⟩

/-- **Corollary 2 (Matérn range in d = 4)**, paper label `cor:matern`.

Paper statement:

```latex
In the setting of Theorem~\ref{thm:clt} (continuous data on $D$, fixed taper $\chi$, $K_0>0$, frequency cutoff $N$), let $d=4$, $\nu>0$, $\beta=\nu+2$, and use the basis $b_j=(\alpha_b^2+|\omega|^2)^{-\beta-j}$, $j=0,1$, with a fixed $\alpha_b>0$. Then
$\gamma_1=2=d/2$, $\mu_0=C_\nu\phi$ with $\phi=\sigma^2\alpha^{2\nu}$, and
$\mu_1=-\mu_0\beta(\alpha^2-\alpha_b^2)$. The estimator $\hat\alpha^2=\alpha_b^2-\hat\mu_1/(\beta\hat\mu_0)$ satisfies
\[
\sqrt{\log N}\,(\hat\alpha^2-\alpha^2)\ \Rightarrow\ \mathcal N\Big(0,\ \frac{16\pi^2\int\chi^4}{\beta^2(\int\chi^2)^2}\Big).
\]
```

Proved by `Microergodic.cor_matern_matern_design`. -/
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
            atTop Z (fun (x : ℕ) => gaussianField (spectralMeasure volume (mDensity C0 α2 (ν + 2)))) P' :=
  @Microergodic.cor_matern_matern_design A C0 α2 ν hA hC hα hν D hD hcube hb Ω' mΩ' P' x16 Z hZ

/-- **Corollary 3 (Other families)**, paper label `cor:families`.

Paper statement:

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

Proved by `Microergodic.cor_families_gc_microergodic_iff_uncond`, `Microergodic.cor_families_gc_delta`, `Microergodic.cor_families_mixture`, `Microergodic.cor_families_aniso`, `Microergodic.cor_families_aniso_explicit_design` (one conjunct each). -/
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
              atTop Z (fun (x : ℕ) => gaussianField (spectralMeasure volume ((anisoFam 4 ν).f θ))) P') :=
  ⟨@Microergodic.cor_families_gc_microergodic_iff_uncond, @Microergodic.cor_families_gc_delta, @Microergodic.cor_families_mixture, @Microergodic.cor_families_aniso, @Microergodic.cor_families_aniso_explicit_design⟩

/-- **Theorem 4 (Unknown smoothness)**, paper label `thm:unknownbeta`.

Paper statement:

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

Proved by `Microergodic.thm_unknownbeta_paper`, `Microergodic.thm_unknownbeta_paper_ratio` (one conjunct each). -/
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
          atTop Y (fun (x : ℕ) => gaussianField (spectralMeasure volume f)) P') :=
  ⟨@Microergodic.thm_unknownbeta_paper, @Microergodic.thm_unknownbeta_paper_ratio⟩

/-- **Corollary 4 (Matérn, d = 4, unknown smoothness)**, paper label `cor:materbeta`.

Paper statement:

```latex
Corollary~\ref{cor:matern} holds with $\nu$ unknown, the log-periodogram pilot of Lemma~\ref{lem:pilot} (valid since $d=4<8$), the basis
$(\alpha_b^2+|\omega|^2)^{-\beta-j}$ (which satisfies Assumption~\ref{ass:D}), and $\hat\alpha^2=\alpha_b^2-\hat\mu_1/(\hat\beta\hat\mu_0)$: the limit
$\mathcal N(0,16\pi^2\int\chi^4/\{\beta^2(\int\chi^2)^2\})$ is unchanged.
```

Proved by `Microergodic.cor_materbeta_matern_design`. -/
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
      atTop Z (fun (x : ℕ) => gaussianField (spectralMeasure volume (mDensity C0 α2 (ν + 2)))) P' :=
  @Microergodic.cor_materbeta_matern_design A C0 α2 ν hA hC hα hν D hD hcube hb Ω' mΩ' P' x16 Z hZ

/-- **Theorem 5(a) (Observations on a grid, known smoothness)**, paper label `thm:grid`.

Paper statement:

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

Proved by `Microergodic.thm_grid_a_W`. -/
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
        atTop Y P P' :=
  @Microergodic.thm_grid_a_W d J D f μ e β γ γR M Ω mΩ P x14 Ω' mΩ' P' x18 ξ hξ Y hY

/-- **Theorem 5(b) (Observations on a grid, unknown smoothness)**, paper label `thm:grid`.

Paper statement:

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

Proved by `Microergodic.thm_grid_b_paper_W`. -/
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
        atTop Y P P' :=
  @Microergodic.thm_grid_b_paper_W d J D f μ bF eF ℓ 𝓑 β γ γR M m η hm hm2 hmR hmj hw hoff Ω mΩ P x25 Ω' mΩ' P' x29 ξ hξ Y hY

/-- **Supplement, Lemma (Peetre)**, paper label `lem:peetre`.

Paper statement:

```latex
If $c(1+|\omega|)^{-s}\le g(\omega)\le C(1+|\omega|)^{-s}$ with $s\in\R$, then for all $\omega,\xi$,
$g(\omega)\le C'(1+|\omega-\xi|)^{|s|}g(\xi)$ and $g(\omega)\ge c'(1+|\omega-\xi|)^{-|s|}g(\xi)$.
```

Proved by `GaussianLean.peetre_upper`, `GaussianLean.peetre_lower` (one conjunct each). -/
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
      c / C * (1 + ‖ω - ξ‖) ^ (-s) * g ξ ≤ g ω) :=
  ⟨@GaussianLean.peetre_upper, @GaussianLean.peetre_lower⟩

/-- **Supplement, Lemma (Localization)**, paper label `lem:loc`.

Paper statement:

```latex
Under Assumption~\ref{ass:A}: (a) $v_k\asymp f(k)\asymp(1+|k|)^{-2\beta}$ for all $k\in\R^d$; (b) for every $M$,
\[
|\Sigma_{k\ell}|\le C_M(1+|k-\ell|)^{-M}\sqrt{v_kv_\ell},\qquad |\Pi_{k\ell}|\le C_M(1+|k+\ell|)^{-M}\sqrt{v_kv_\ell}.
\]
```

Proved by `GaussianLean.lem_loc_taper`. -/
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
            ‖pseudoCov f (paperFT χ) k ℓ‖ ≤ K * (1 + ‖k + ℓ‖) ^ (-M) * √(locVar f (paperFT χ) k * locVar f (paperFT χ) ℓ) :=
  @GaussianLean.lem_loc_taper V x2 x3 x4 x5 x6 χ hχ hs hχ0 f c C s hc hlow hup hf M hM

/-- **Supplement, Lemma (Smoothing preserves symbols)**, paper label `lem:smooth`.

Paper statement:

```latex
Let $g$ be bounded, with $|\partial^ag(\omega)|\le C|\omega|^{-s-|a|}$ for $|\omega|\ge1$ and $|a|\le2$, where $s>0$. Then for
$|k|\ge4$,
\[
v_g(k):=\int g(\omega)|\hat\chi(\omega-k)|^2\,d\omega=\|\hat\chi\|_2^2\,g(k)+O(|k|^{-s-2}),\qquad
|\nabla_kv_g(k)|\le C|k|^{-s-1}.
\]
```

Proved by `GaussianLean.lem_smooth_paper`. -/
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
          4 ≤ ‖k‖ → ∃ (D : V →L[ℝ] ℝ), HasFDerivAt (locVar g (paperFT fun (t : V) => ↑(χ t))) D k ∧ ‖D‖ ≤ K * ‖k‖ ^ (-s - 1) :=
  @GaussianLean.lem_smooth_paper V x2 x3 x4 x5 x6 χ hχ hχs g C s hs hgm hgb hgd hg1 hg2

/-- **Supplement, Lemma (Local stationarity)**, paper label `lem:locstat`.

Paper statement:

```latex
Let $r_{k\ell}=\Sigma_{k\ell}/\sqrt{v_kv_\ell}$. For every $M$ there is $C_M$ such that for all $k\in\Lambda\setminus\{0\}$, $m\in\Lambda$,
\[
\big|\,|r_{k,k+m}|^2-|\rho_\chi(m)|^2\big|\le C_M(1+|m|)^{-M}\,|k|^{-1}.
\]
```

Proved by `GaussianLean.lem_locstat_paper`. -/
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
            K * ((1 : ℝ) + ‖m‖) ^ (-M) * ‖k‖ ^ (-1 : ℝ) :=
  @GaussianLean.lem_locstat_paper V x2 x3 x4 x5 x6 χ hχ hs hχ0 f c C s L hc hlow hup hfm hfd hL M hM

/-- **Supplement, Lemma (Lattice sums)**, paper label `lem:lattice`.

Paper statement:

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

Proved by `GaussianLean.lem_lattice_paper`, `GaussianLean.lem_lattice_rate_phi` (one conjunct each). -/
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
                        C * A * rateE (↑d - 1 - s) N) :=
  ⟨@GaussianLean.lem_lattice_paper, @GaussianLean.lem_lattice_rate_phi⟩

/-- **Supplement, Lemma (Riemann sums and the matrix G)**, paper label `lem:G`.

Paper statement:

```latex
Let $D_N=\diag(H_N)$ and $\tilde H_N=D_N^{-1/2}H_ND_N^{-1/2}$. Then $D_{N,jj}$ has the asymptotics stated in
Theorem~\ref{thm:clt}, $D_{N,jj}\to\infty$ for every $j$, $\tilde H_N\to G$, and $G$ is positive definite.
```

Proved by `Microergodic.lem_G_paper`. -/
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
        Tendsto (fun (N : ℕ) => normGram (freqSet d L K₀ ↑N) a) atTop (𝓝 (contG e γ)) ∧ (contG e γ).PosDef :=
  @Microergodic.lem_G_paper d J L K₀ R e γ a H

/-- **Supplement, Lemma (No concentration)**, paper label `lem:noconc`.

Paper statement:

```latex
$\sum_{k\in\KN}w(k)^2=O(1)$, and for every bounded function $\eta(k)\ge0$ with $\eta(k)\to0$ as $|k|\to\infty$,
$\sum_{k\in\KN}\eta(k)w(k)^2\to0$. Moreover, for each fixed $r>0$, the $w^2$-mass of the boundary layer
$\mathcal S_r=\{k\in\KN:\operatorname{dist}(k,\Lambda\setminus\KN)\le r\}$ tends to $0$, and $\max_{k\in\KN}w(k)\to0$.
```

Proved by `GaussianLean.lem_noconc`. -/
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
          ∀ δ > 0, ∀ᶠ (N : ℕ) in atTop, ∀ k ∈ freqSet d L K₀ ↑N, W N k ≤ δ :=
  @GaussianLean.lem_noconc d n hd L K₀ hL hK γ hγ hγd abar Cg habar D hD0 hD

/-- **Supplement, Lemma (CLT for Gaussian quadratic forms)**, paper label `lem:qf`.

Paper statement:

```latex
Let $\xi_N\sim\mathcal N(0,S_N)$ in $\R^{n_N}$ and $M_N$ symmetric, and let $\tau_{N,i}$ be the eigenvalues of
$S_N^{1/2}M_NS_N^{1/2}$. If $\max_i|\tau_{N,i}|\to0$ and $2\sum_i\tau_{N,i}^2\to\sigma^2>0$, then
$\xi_N^\top M_N\xi_N-\E\,\xi_N^\top M_N\xi_N\Rightarrow\mathcal N(0,\sigma^2)$.
```

Proved by `GaussianLean.lem_qf_sqrt`. -/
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
      atTop Z P P' :=
  @GaussianLean.lem_qf_sqrt Ω mΩ P x4 Ω' mΩ' P' x8 d S M hS hM ξ hξ hmax σ2 hsum Z hZ

/-- **Supplement, Proposition (oscillating kernel)**, paper label `prop:oscill`.

Paper statement:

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

Proved by `Microergodic.prop_oscill_radial_full`. -/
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
            (∀ (ω : Freq d), paperFT (fun (x : Freq d) => ↑(Ξ x)) ω = ↑(cosFT Ξ ω)) ∧ OscillConclusion f Ξ β γ D :=
  @Microergodic.prop_oscill_radial_full d f β γ c C hfm hc hf hβ D hD hγ hγd R₁ R₂ hR₁ hR₁₂

/-- **Supplement, Lemma (Pilot estimator)**, paper label `lem:pilot`.

Paper statement:

```latex
Let $\mathcal R_N=\{k\in\Kp:N/2<|k|\le N\}$ and let $\tilde\beta=-\tfrac12\hat s$, where $\hat s$ is the ordinary least-squares slope of
$\log|X_k|^2$ on $\log|k|$ over $\mathcal R_N$. Under Assumptions~\ref{ass:A}--\ref{ass:B} in the isotropic case,
\[
\tilde\beta-\beta=O_P(N^{-d/2})+O(N^{-\min(\gamma_1,2)}),
\]
where $\gamma_1$ is to be read as $\gamma_{J+1}$ if $J=0$.
```

Proved by `Microergodic.lem_pilot_AB`. -/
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
          ∃ (C : ℝ), ∀ᶠ (N : ℕ) in atTop, |V N| ≤ C * D.R N ^ (-m) :=
  @Microergodic.lem_pilot_AB d J f c R β γ γR hd J₀ D hD H x14 hiso m hm0 hm2 hmR hmj

/-- **Supplement, Lemma (Ratio pilot)**, paper label `lem:ratiopilot`.

Paper statement:

```latex
Let $\mathcal R'_N=\{k\in\Kp:N/4<|k|\le N/2\}$ and $\tilde\beta=-(2\log2)^{-1}(\#\mathcal R'_N)^{-1}\sum_{k\in\mathcal R'_N}\log(|X_{2k}|^2/|X_k|^2)$. Under
Assumptions~\ref{ass:A}--\ref{ass:B}, isotropic or not,
\[
\tilde\beta-\beta=O_P(N^{-d/2})+O(N^{-\min(\gamma_1,2)}),
\]
where $\gamma_1$ is to be read as $\gamma_{J+1}$ if $J=0$.
```

Proved by `Microergodic.lem_ratiopilot_AB`. -/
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
          ∃ (C : ℝ), ∀ᶠ (N : ℕ) in atTop, |V N| ≤ C * D.R N ^ (-m) :=
  @Microergodic.lem_ratiopilot_AB d J f c R β γ γR hd J₀ D hD H x14 m hm0 hm2 hmR hmj

/-- **Supplement, Proposition (one-step estimator)**, paper label `prop:onestep`.

Paper statement:

```latex
Under Assumptions~\ref{ass:A}--\ref{ass:D}, with a basis compatible with $\theta$ and $K_0>0$ fixed, if $\tilde\beta-\beta=o_P(N^{-d/4}(\log N)^{-3/2})$,
then the conclusion of Theorem~\ref{thm:unknownbeta} holds. By Lemmas~\ref{lem:pilot} and~\ref{lem:ratiopilot}, this rate holds for the
log-periodogram pilot (isotropic case) and for the ratio pilot whenever $\min(\gamma_1,2)>d/4$; for the Mat\'ern family ($\gamma_1=2$) this means $d<8$.
```

Proved by `Microergodic.thm_unknownbeta_pilot`. -/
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
        atTop Y (fun (x : ℕ) => gaussianField (spectralMeasure volume f)) P' :=
  @Microergodic.thm_unknownbeta_pilot d J D f μ bF eF ℓ 𝓑 β γ γR M hoff x15 βt hβt hpilot Ω' mΩ' P' x22 Y hY

/-- **Supplement, Lemma (Discrete taper)**, paper label `lem:disctaper`.

Paper statement:

```latex
For $|\xi|_\infty\le\pi/h$ and every $M$, $|\hat\chi_h(\xi)-\hat\chi(\xi)|\le C_Mh^M$. For all $\xi$,
$|\hat\chi_h(\xi)|\le C_M\{1+\mathrm{dist}_h(\xi,0)\}^{-M}$, where $\mathrm{dist}_h$ is the distance modulo $(2\pi/h)\Z^d$.
```

Proved by `GaussianLean.lem_disctaper_lattice`. -/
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
              ∀ (ξ : Freq d), ‖latticeHat (fun (t : Freq d) => ↑(χ t)) h ξ‖ ≤ C * (1 + distH h ξ) ^ (-M) :=
  @GaussianLean.lem_disctaper_lattice d hd χ hχ hs h₀ hh₀ M

/-- **Supplement, Lemma (Aliased symbols)**, paper label `lem:alias`.

Paper statement:

```latex
Let $g$ satisfy $|g(\omega)|\le C(1+|\omega|)^{-s}$ with $s>d$, and $|\partial^ag(\omega)|\le C|\omega|^{-s-|a|}$ for $|\omega|\ge1$,
$|a|\le2$. Then $g_h=\sum_pg(\cdot+2\pi p/h)$ satisfies, uniformly in $h$, $g_h=g+\tilde g_h$ on $U_h$ with
\[
|\tilde g_h(\omega)|\le Ch^{s},\qquad|\partial^a\tilde g_h(\omega)|\le Ch^{s+|a|}\quad(\omega\in U_h,\ |a|\le2).
\]
In particular, for $1\le|\omega|$ and $\omega\in U_h$, $|\partial^ag_h(\omega)|\le C|\omega|^{-s-|a|}$, and if $g\asymp(1+|\omega|)^{-s}$ (so $g\ge0$ and $\tilde g_h\ge0$) then
$g_h\asymp(1+|\omega|)^{-s}$ on $U_h$.
```

Proved by `GaussianLean.lem_alias_paper_range`. -/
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
                        (C + C * κ ^ (-(s + 2)) * latticeZeta d (s + 2) * (c' * π) ^ (s + 2)) * ‖ω‖ ^ (-(s + 2))) :=
  @GaussianLean.lem_alias_paper_range d E x3 x4 x5 g g1 g2 s C c' h hs hC hg hg1d hg1 hg2d hg2 hc' hh hh2 ω hω

/-- **Supplement, Lemma (Gridded smoothness regressor)**, paper label `lem:gridlambda`.

Paper statement:

```latex
Under the assumptions of Theorem~\ref{thm:grid}(b), uniformly over $K_0\le|k|\le c\pi/h$,
\begin{gather*}
\lambda^h(k):=\sum_j\mu_j\frac{\partial_\beta B^h_j(k;\beta)}{B^h_0(k;\beta)}=-\mu_0\{2\log|k|-L_c(hk)\}+r^h_k,\\
|r^h_k|\le C|k|^{-\delta_*}\{1+\log(1/h)\},
\end{gather*}
and $|\nabla_k\lambda^h(k)|\le C|k|^{-1}$. Moreover, for $r\le3$ and uniformly for $\beta'$
near $\beta$, $|\partial^r_\beta B^h_j(k;\beta')|/B^h_0(k;\tilde\beta)\le C|k|^{-\gamma_j}\{1+\log(1/h)\}^r$.
```

Proved by `Microergodic.GridModelD.expansion0`, `Microergodic.GridModelD.gridLamGrad` (one conjunct each). -/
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
      GridLamGrad D bF β μ) :=
  ⟨@Microergodic.GridModelD.expansion0, @Microergodic.GridModelD.gridLamGrad⟩

/-- **Supplement, Lemma (Gridded ratio pilot)**, paper label `lem:gridpilot`.

Paper statement:

```latex
Let $M=\lfloor h^{-(1-\eta)}\rfloor$ with $\eta\in(0,1)$, $\mathcal R''_M=\{k\in\Kp:M/4<|k|\le M/2\}$ and
$\tilde\beta=-(2\log2)^{-1}(\#\mathcal R''_M)^{-1}\sum_{k\in\mathcal R''_M}\log(|X^h_{2k}|^2/|X^h_k|^2)$. Then
\[
\tilde\beta-\beta=O_P(M^{-d/2})+O(M^{-\min(\gamma_1,2)})+O((hM)^{2\beta}).
\]
In particular $\tilde\beta-\beta=o_P(h^{d/4}\{\log(1/h)\}^{-3/2})$ whenever $d/(8\beta)<\eta<\min\{\frac12,1-d/(4\min(\gamma_1,2))\}$; here and
above, $\gamma_1$ is read as $\gamma_{J+1}$ when $J=0$.
```

Proved by `Microergodic.GridModelD.gridPilotFactsY`. -/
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
    GridPilotFacts D f β m η :=
  @Microergodic.GridModelD.gridPilotFactsY d J D f μ bF eF ℓ 𝓑 β γ γR M m η hη0 hη1 hm0 hm2 hmR hmj

/-- **Supplement, Corollary (Other families, full statement)**, paper label `cor:familiesfull`.

Paper statement:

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

Proved by `Microergodic.cor_families_gc_clt_design`, `Microergodic.cor_families_mixture_clt_design`, `Microergodic.cor_families_aniso_clt_design` (one conjunct each). -/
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
          atTop Y (fun (x : ℕ) => gaussianField (spectralMeasure volume ((anisoFam d ν).f θ))) P') :=
  ⟨@Microergodic.cor_families_gc_clt_design, @Microergodic.cor_families_mixture_clt_design, @Microergodic.cor_families_aniso_clt_design⟩

/-- **Supplement, Lemma (Homogeneous symbol estimate)**, paper label `lem:homog`.

Paper statement:

```latex
Let $g$ be supported in $\{|x|\le1/2\}$, smooth on $\{x\ne0\}$, with $|\partial^ag(x)|\le C|x|^{s-|a|}$ for $|a|\le d+\lceil s\rceil+4$,
where $s>-d$. Then for $|\omega|\ge1$ and $|b|\le2$, $|\partial^b\hat g(\omega)|\le C'|\omega|^{-d-s-|b|}$.
```

Proved by `GaussianLean.lem_homog_paper`. -/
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
    ∃ (K : ℝ), ∀ (ω : V), 1 ≤ ‖ω‖ → ‖FourierTransform.fourier g ω‖ ≤ K * ‖ω‖ ^ (-(s + ↑(Module.finrank ℝ V))) :=
  @GaussianLean.lem_homog_paper V x2 x3 x4 x5 x6 hn g s C L ha hL hsupp hgd hbd

/-- **Supplement, Lemma (Power terms)**, paper label `lem:power`.

Paper statement:

```latex
Let $\zeta\in C_c^\infty$ be radial with $\zeta=1$ near $0$, and let $s>-d$, $s\notin\{0,2,4,\dots\}$. Then $(2\pi)^{-d}\widehat{\zeta|\cdot|^s}(\omega)=c_{d,s}|\omega|^{-d-s}+O(|\omega|^{-M})$
for $|\omega|\ge1$, with matching bounds for two derivatives and
\[
c_{d,s}=\frac{2^{s}\Gamma(\frac{d+s}{2})}{\pi^{d/2}\Gamma(-\frac s2)}.
\]
If $s\in\{0,2,4,\dots\}$, then $\zeta|\cdot|^s$ is smooth and its transform is $O(|\omega|^{-M})$.
```

Proved by `GaussianLean.lem_power`. -/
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
              C * ‖ξ‖ ^ (-M) :=
  @GaussianLean.lem_power V x2 x3 x4 x5 x6 ζ s x9 hζ hs hk M

/-- **Supplement, Proposition (Generalized Cauchy)**, paper label `prop:gc`.

Paper statement:

```latex
Let $K(x)=\sigma^2(1+(|x|/a)^\delta)^{-\beta_c/\delta}$ with $0<\delta<2$ and $\beta_c>d$ known, and $\theta=(\sigma^2,a)$. Then Assumptions~\ref{ass:A}--\ref{ass:B} hold with
$2\beta=d+\delta$. The jet terms are indexed by $j\ge1$ with $j\delta\notin2\mathbb N$, have relative order $\gamma=(j-1)\delta$,
and have coefficients
\[
c^{(j)}=\sigma^2a^{-j\delta}\binom{-\beta_c/\delta}{j}c_{d,j\delta}.
\]
In particular $\sigma^2$ and $a$ are separately microergodic iff there is $j\ge2$ with $(j-1)\delta\le d/2$ and $j\delta\notin2\mathbb N$.
```

Proved by `Microergodic.gcFam_assumptionA`, `Microergodic.gcFam_assumptionB_paper`, `Microergodic.cor_families_gc_microergodic_iff_uncond` (one conjunct each). -/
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
        ∀ (θ θ' : GCParam), (∀ (j : ℕ), GCJet (↑d) δ j → gcCoef d δ βc θ j = gcCoef d δ βc θ' j) → g θ = g θ') :=
  ⟨@Microergodic.gcFam_assumptionA, @Microergodic.gcFam_assumptionB_paper, @Microergodic.cor_families_gc_microergodic_iff_uncond⟩
end Microergodic.Paper
