import Mathlib
import Microergodic.Grid.WindowCell
import GaussianLean.Fourier.Smoothing

/-!
# The limit `|ρ_χ|²` of the local stationarity on the grid, and the quotient algebra of Lemma `lem:locstat`
(paper: Section `app:grid`, "Uniform versions", item 3; proof of Lemma `lem:locstat`)

* `alg_main`, `vv_bound`: the perturbation bound for `|Σ|²/(v v') - |P|²/p₀²` used in the proof of `lem:locstat`.
* `rho_close`: `| |T_h[χ²](m)|²/T_h[χ²](0)² - |ρ_χ(m)|² | ≤ K h (1+|m|)^{-M}` for `|m| ≤ 2cπ/h`, from the
  Riemann-sum bound `|T_h[χ²] - ∫χ²e^{i·t}| ≤ C(1+|m|)h` (`latticeFT_sub_invFT_le`), the decay of the lattice sum
  (`latticeFT_sq_le_perWeight`, Lemma `lem:disctaper`) and the decay of the Fourier transform of `χ²`.
-/

open MeasureTheory Filter GaussianLean Set Complex
open scoped Real Topology ComplexConjugate RealInnerProductSpace

namespace Microergodic

variable {d : ℕ}

/-- **The quotient perturbation bound** of the proof of Lemma `lem:locstat`. -/
lemma alg_main {S P : ℂ} {a vx vy p0 e1 e2 e3 e4 c0 : ℝ} (ha : 0 < a) (hp0 : 0 < p0) (hc0 : 0 < c0)
    (hS : ‖S - (a : ℂ) * P‖ ≤ a * e1) (hSb : ‖S‖ ≤ a * e4) (hP : ‖P‖ ≤ e2)
    (hv : |vx * vy - a ^ 2 * p0 ^ 2| ≤ a ^ 2 * e3) (hden : a ^ 2 * c0 ≤ vx * vy) :
    |‖S‖ ^ 2 / (vx * vy) - ‖P‖ ^ 2 / p0 ^ 2| ≤ e1 * (e4 + e2) / c0 + e2 ^ 2 * e3 / (c0 * p0 ^ 2) := by
  have hV : 0 < vx * vy := lt_of_lt_of_le (by positivity) hden
  have he1 : 0 ≤ e1 := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hS) ha
  have he2 : 0 ≤ e2 := (norm_nonneg _).trans hP
  have he3 : 0 ≤ e3 := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hv) (by positivity)
  have he4 : 0 ≤ e4 := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hSb) ha
  have hnaP : ‖(a : ℂ) * P‖ = a * ‖P‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  have h1 : |‖S‖ ^ 2 - a ^ 2 * ‖P‖ ^ 2| ≤ a ^ 2 * (e1 * (e4 + e2)) := by
    have e : ‖S‖ ^ 2 - a ^ 2 * ‖P‖ ^ 2 = (‖S‖ - ‖(a : ℂ) * P‖) * (‖S‖ + ‖(a : ℂ) * P‖) := by
      rw [hnaP]; ring
    rw [e, abs_mul]
    have t1 : |‖S‖ - ‖(a : ℂ) * P‖| ≤ a * e1 := (abs_norm_sub_norm_le _ _).trans hS
    have t2 : |‖S‖ + ‖(a : ℂ) * P‖| ≤ a * e4 + a * e2 := by
      rw [abs_of_nonneg (by positivity), hnaP]
      exact add_le_add hSb (mul_le_mul_of_nonneg_left hP ha.le)
    calc |‖S‖ - ‖(a : ℂ) * P‖| * |‖S‖ + ‖(a : ℂ) * P‖| ≤ (a * e1) * (a * e4 + a * e2) :=
          mul_le_mul t1 t2 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have e : ‖S‖ ^ 2 / (vx * vy) - ‖P‖ ^ 2 / p0 ^ 2 =
      (p0 ^ 2 * (‖S‖ ^ 2 - a ^ 2 * ‖P‖ ^ 2) + ‖P‖ ^ 2 * (a ^ 2 * p0 ^ 2 - vx * vy)) / ((vx * vy) * p0 ^ 2) := by
    rw [div_sub_div _ _ hV.ne' (by positivity)]; congr 1; ring
  have hVp : 0 < (vx * vy) * p0 ^ 2 := mul_pos hV (by positivity)
  rw [e, abs_div, abs_of_pos hVp, div_le_iff₀ hVp]
  have h2 : |p0 ^ 2 * (‖S‖ ^ 2 - a ^ 2 * ‖P‖ ^ 2) + ‖P‖ ^ 2 * (a ^ 2 * p0 ^ 2 - vx * vy)| ≤
      p0 ^ 2 * (a ^ 2 * (e1 * (e4 + e2))) + e2 ^ 2 * (a ^ 2 * e3) := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    · rw [abs_mul, abs_of_nonneg (by positivity), abs_sub_comm]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hP 2) hv (abs_nonneg _) (by positivity)
  refine h2.trans ?_
  have hden' : a ^ 2 * c0 * p0 ^ 2 ≤ vx * vy * p0 ^ 2 := mul_le_mul_of_nonneg_right hden (by positivity)
  have hX : 0 ≤ e1 * (e4 + e2) / c0 + e2 ^ 2 * e3 / (c0 * p0 ^ 2) := by positivity
  calc p0 ^ 2 * (a ^ 2 * (e1 * (e4 + e2))) + e2 ^ 2 * (a ^ 2 * e3)
      = (e1 * (e4 + e2) / c0 + e2 ^ 2 * e3 / (c0 * p0 ^ 2)) * (a ^ 2 * c0 * p0 ^ 2) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hden' hX

/-- `|v v' - a²p₀²| ≤ a²((p₀+e_x)e_y + p₀e_x)` from `|v - ap₀| ≤ ae_x`, `|v' - ap₀| ≤ ae_y`. -/
lemma vv_bound {vx vy a p0 ex ey : ℝ} (ha : 0 ≤ a) (hp0 : 0 ≤ p0) (hx : |vx - a * p0| ≤ a * ex)
    (hy : |vy - a * p0| ≤ a * ey) : |vx * vy - a ^ 2 * p0 ^ 2| ≤ a ^ 2 * ((p0 + ex) * ey + p0 * ex) := by
  have hex : 0 ≤ a * ex := (abs_nonneg _).trans hx
  have hap : 0 ≤ a * p0 := mul_nonneg ha hp0
  have hvx : |vx| ≤ a * p0 + a * ex := by
    have := abs_sub_abs_le_abs_sub vx (a * p0)
    rw [abs_of_nonneg hap] at this; linarith
  have e : vx * vy - a ^ 2 * p0 ^ 2 = vx * (vy - a * p0) + a * p0 * (vx - a * p0) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hap]
  have t1 : |vx| * |vy - a * p0| ≤ (a * p0 + a * ex) * (a * ey) :=
    mul_le_mul hvx hy (abs_nonneg _) (add_nonneg hap hex)
  have t2 : a * p0 * |vx - a * p0| ≤ a * p0 * (a * ex) := mul_le_mul_of_nonneg_left hx hap
  have e2 : (a * p0 + a * ex) * (a * ey) + a * p0 * (a * ex) = a ^ 2 * ((p0 + ex) * ey + p0 * ex) := by ring
  linarith

lemma paperInvFT_eq_paperFT_neg (g : Freq d → ℂ) (x : Freq d) : paperInvFT g x = paperFT g (-x) := by
  rw [paperInvFT, paperFT]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [inner_neg_right, Complex.ofReal_neg, neg_neg]

lemma norm_paperFT_neg_real (χr : Freq d → ℝ) (m : Freq d) :
    ‖paperFT (fun t => (χr t : ℂ)) (-m)‖ = ‖∫ t, (χr t : ℂ) * Complex.exp (-(⟪m, t⟫ : ℂ) * Complex.I)‖ := by
  rw [paperFT_neg_real, Complex.norm_conj, paperFT]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only
  rw [real_inner_comm]; ring

/-- **The lattice ratio is close to `|ρ_χ|²`.** For `χ ∈ C_c^∞` with `∫χ² > 0`, `c < 1` and `M ≥ 0`, there are `K`
and `h₁ > 0` with `| |T_h[χ²](m)|²/(Re T_h[χ²](0))² - |∫χ²e^{-im·t}|²/(∫χ²)² | ≤ K h (1+|m|)^{-M}` for
`h ≤ h₁`, `|m| ≤ 2cπ/h`. -/
theorem rho_close {χ : Freq d → ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hs : HasCompactSupport χ)
    (hI0 : 0 < ∫ t, χ t ^ 2) {c : ℝ} (hc0 : 0 ≤ c) (hc : c < 1) {M : ℝ} (hM : 0 ≤ M) :
    ∃ K h₁, 0 < h₁ ∧ ∀ h, 0 < h → h ≤ h₁ → ∀ m : Freq d, ‖m‖ ≤ 2 * c * π / h →
      |‖latticeFT (fun t => χ t ^ 2) h m‖ ^ 2 / ((latticeFT (fun t => χ t ^ 2) h 0).re *
          (latticeFT (fun t => χ t ^ 2) h 0).re) -
        ‖∫ t, ((χ t ^ 2 : ℝ) : ℂ) * Complex.exp (-(⟪m, t⟫ : ℂ) * Complex.I)‖ ^ 2 / (∫ t, χ t ^ 2) ^ 2| ≤
        K * h * (1 + ‖m‖) ^ (-M) := by
  have hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => χ t ^ 2) := hχ.pow 2
  have hgs : HasCompactSupport (fun t => χ t ^ 2) := hs.comp_left (g := fun x : ℝ => x ^ 2) (by norm_num)
  have hgc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => ((χ t ^ 2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hg
  have hgcs : HasCompactSupport (fun t => ((χ t ^ 2 : ℝ) : ℂ)) := hgs.comp_left Complex.ofReal_zero
  set I0 := ∫ t, χ t ^ 2
  set M₂ := M + 1
  obtain ⟨CR, hCR⟩ := latticeFT_sub_invFT_le hg hgs
  obtain ⟨CL, hCL0, hCL⟩ := latticeFT_sq_le_perWeight hg hgs (M := 2 * M₂ + d) (by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith)
  obtain ⟨KI, hKI0, hKI⟩ := (paperFT_rapidDecay hgc hgcs).nonneg_const M₂
  have hCR0 : 0 ≤ CR := by
    have := (norm_nonneg _).trans (hCR 1 one_pos le_rfl 0)
    nlinarith [norm_nonneg (0 : Freq d)]
  have hκ : 0 < (2 - 2 * c) * π := mul_pos (by linarith) Real.pi_pos
  set h₁ := min 1 (min ((2 - 2 * c) * π) (I0 / (2 * (CR + 1))))
  have hh₁ : 0 < h₁ := lt_min one_pos (lt_min hκ (by positivity))
  set s := 2 * M₂ + d
  set Z := ((2 - 2 * c) * π) ^ (-s) * latticeZeta d s
  have hZ : 0 ≤ Z := mul_nonneg (Real.rpow_nonneg hκ.le _) (tsum_nonneg fun p => Real.rpow_nonneg (norm_nonneg _) _)
  set KL := Real.sqrt (CL * (1 + Z * (1 + 2 * c * π) ^ s))
  set c0 := (I0 / 2) ^ 2
  set e3K := (I0 + CR) * CR + I0 * CR
  set K := CR * (KL + KI) / c0 + KI ^ 2 * e3K / (c0 * I0 ^ 2)
  refine ⟨K, h₁, hh₁, fun h hh hhh m hm => ?_⟩
  have hh1 : h ≤ 1 := hhh.trans (min_le_left _ _)
  have hh2 : h ≤ (2 - 2 * c) * π := hhh.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hh3 : h ≤ I0 / (2 * (CR + 1)) := hhh.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hμ : 1 ≤ 1 + ‖m‖ := by linarith [norm_nonneg m]
  have hμ0 : 0 < 1 + ‖m‖ := by linarith
  -- the Fourier side
  have hPm' : paperInvFT (fun t => ((χ t ^ 2 : ℝ) : ℂ)) m = paperFT (fun t => ((χ t ^ 2 : ℝ) : ℂ)) (-m) :=
    paperInvFT_eq_paperFT_neg _ _
  have hPm : ‖paperInvFT (fun t => ((χ t ^ 2 : ℝ) : ℂ)) m‖ =
      ‖∫ t, ((χ t ^ 2 : ℝ) : ℂ) * Complex.exp (-(⟪m, t⟫ : ℂ) * Complex.I)‖ := by
    rw [hPm']; exact norm_paperFT_neg_real (fun t => χ t ^ 2) m
  have hP2 : ‖paperInvFT (fun t => ((χ t ^ 2 : ℝ) : ℂ)) m‖ ≤ KI * (1 + ‖m‖) ^ (-M₂) := by
    rw [hPm']
    have := hKI (-m); rwa [norm_neg] at this
  have hI0c : paperInvFT (fun t => ((χ t ^ 2 : ℝ) : ℂ)) 0 = (I0 : ℂ) := by
    unfold paperInvFT
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, I0]
    exact integral_complex_ofReal
  -- the lattice side
  have hL0 : |(latticeFT (fun t => χ t ^ 2) h 0).re - I0| ≤ CR * h := by
    have := hCR h hh hh1 0
    rw [norm_zero, add_zero, mul_one, hI0c] at this
    calc |(latticeFT (fun t => χ t ^ 2) h 0).re - I0| = |(latticeFT (fun t => χ t ^ 2) h 0 - (I0 : ℂ)).re| := by simp
      _ ≤ ‖latticeFT (fun t => χ t ^ 2) h 0 - (I0 : ℂ)‖ := Complex.abs_re_le_norm _
      _ ≤ _ := this
  have hL0lo : I0 / 2 ≤ (latticeFT (fun t => χ t ^ 2) h 0).re := by
    have : CR * h ≤ I0 / 2 := by
      have h4 : CR * h ≤ (CR + 1) * h := by nlinarith
      have h5 : (CR + 1) * h ≤ I0 / 2 := by
        rw [le_div_iff₀ (by positivity : (0:ℝ) < 2 * (CR + 1))] at hh3; nlinarith
      linarith
    have := (abs_le.1 hL0).1; linarith
  have hLm : ‖latticeFT (fun t => χ t ^ 2) h m‖ ≤ KL * (1 + ‖m‖) ^ (-M₂) := by
    have h1 := hCL h hh hh1 m
    obtain ⟨hsum, hpk⟩ := tsum_peaks_le (k := m) (s := s) (c := 2 * c)
      (by simp only [s, M₂]; linarith) (by linarith) hh hh2 hm
    have hr : 1 + ‖m‖ ≤ (1 + 2 * c * π) / h := by
      rw [le_div_iff₀ hh]; rw [le_div_iff₀ hh] at hm; nlinarith [norm_nonneg m]
    have hs0 : 0 ≤ s := by simp only [s, M₂]; positivity
    have hhs := rpow_le_of_le_div hh (by positivity) (by positivity) hr hs0
    have hpw : perWeight d (2 * π / h) s m ≤ (1 + Z * (1 + 2 * c * π) ^ s) * (1 + ‖m‖) ^ (-s) := by
      refine hpk.trans ?_
      have := mul_le_mul_of_nonneg_left hhs hZ
      simp only [Z] at this ⊢; nlinarith
    have hsq : ‖latticeFT (fun t => χ t ^ 2) h m‖ ^ 2 ≤ (CL * (1 + Z * (1 + 2 * c * π) ^ s)) * ((1 + ‖m‖) ^ (-M₂)) ^ 2 := by
      refine h1.trans ?_
      have e1 : ((1 + ‖m‖) ^ (-M₂)) ^ 2 = (1 + ‖m‖) ^ (-(2 * M₂)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hμ0.le]; ring_nf
      have e2 : (1 + ‖m‖) ^ (-s) ≤ (1 + ‖m‖) ^ (-(2 * M₂)) :=
        Real.rpow_le_rpow_of_exponent_le hμ (by simp only [s]; linarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)])
      rw [e1, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hpw.trans (mul_le_mul_of_nonneg_left e2 (by positivity))) hCL0
    have hK : 0 ≤ CL * (1 + Z * (1 + 2 * c * π) ^ s) := by positivity
    calc ‖latticeFT (fun t => χ t ^ 2) h m‖ = Real.sqrt (‖latticeFT (fun t => χ t ^ 2) h m‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((CL * (1 + Z * (1 + 2 * c * π) ^ s)) * ((1 + ‖m‖) ^ (-M₂)) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = _ := by rw [Real.sqrt_mul hK, Real.sqrt_sq (by positivity)]
  -- assemble with `alg_main` (`a = 1`)
  have hS : ‖latticeFT (fun t => χ t ^ 2) h m - ((1 : ℝ) : ℂ) * paperInvFT (fun t => ((χ t ^ 2 : ℝ) : ℂ)) m‖ ≤ 1 * (CR * (1 + ‖m‖) * h) := by
    rw [Complex.ofReal_one, one_mul, one_mul]; exact hCR h hh hh1 m
  have hv := vv_bound (vx := (latticeFT (fun t => χ t ^ 2) h 0).re) (vy := (latticeFT (fun t => χ t ^ 2) h 0).re) (a := 1) (p0 := I0) (ex := CR * h) (ey := CR * h)
    zero_le_one hI0.le (by rw [one_mul, one_mul]; exact hL0) (by rw [one_mul, one_mul]; exact hL0)
  have hden : (1 : ℝ) ^ 2 * c0 ≤ (latticeFT (fun t => χ t ^ 2) h 0).re * (latticeFT (fun t => χ t ^ 2) h 0).re := by
    rw [one_pow, one_mul]; simp only [c0]; nlinarith
  have key := alg_main (S := latticeFT (fun t => χ t ^ 2) h m) (P := paperInvFT (fun t => ((χ t ^ 2 : ℝ) : ℂ)) m) (a := 1) (vx := (latticeFT (fun t => χ t ^ 2) h 0).re) (vy := (latticeFT (fun t => χ t ^ 2) h 0).re) (p0 := I0)
    (e1 := CR * (1 + ‖m‖) * h) (e2 := KI * (1 + ‖m‖) ^ (-M₂)) (e4 := KL * (1 + ‖m‖) ^ (-M₂))
    one_pos hI0 (by positivity) hS (by rw [one_mul]; exact hLm) hP2 hv hden
  rw [hPm] at key
  refine key.trans ?_
  -- the powers of `1 + |m|`
  have hpow : (1 + ‖m‖) * (1 + ‖m‖) ^ (-M₂) = (1 + ‖m‖) ^ (-M) := by
    rw [show -M = 1 + -M₂ by simp only [M₂]; ring, Real.rpow_add hμ0, Real.rpow_one]
  have hpow2 : ((1 + ‖m‖) ^ (-M₂)) ^ 2 ≤ (1 + ‖m‖) ^ (-M) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hμ0.le]
    exact Real.rpow_le_rpow_of_exponent_le hμ (by push_cast; simp only [M₂]; linarith)
  have he3 : ((I0 + CR * h) * (CR * h) + I0 * (CR * h)) ≤ e3K * h := by
    simp only [e3K]
    have : CR * h * (CR * h) ≤ CR * (CR * h) := by
      have := mul_le_mul_of_nonneg_left hh1 (by positivity : 0 ≤ CR * (CR * h)); nlinarith
    nlinarith
  have hc0 : 0 < c0 := by positivity
  have t1 : CR * (1 + ‖m‖) * h * (KL * (1 + ‖m‖) ^ (-M₂) + KI * (1 + ‖m‖) ^ (-M₂)) / c0 =
      CR * (KL + KI) / c0 * h * ((1 + ‖m‖) * (1 + ‖m‖) ^ (-M₂)) := by ring
  have t2 : (KI * (1 + ‖m‖) ^ (-M₂)) ^ 2 * ((I0 + CR * h) * (CR * h) + I0 * (CR * h)) /
      (c0 * I0 ^ 2) ≤ KI ^ 2 * e3K / (c0 * I0 ^ 2) * h * (1 + ‖m‖) ^ (-M) := by
    rw [mul_pow, div_le_iff₀ (by positivity)]
    have hq : 0 ≤ ((1 + ‖m‖) ^ (-M₂)) ^ 2 := by positivity
    calc KI ^ 2 * ((1 + ‖m‖) ^ (-M₂)) ^ 2 * ((I0 + CR * h) * (CR * h) + I0 * (CR * h))
        ≤ KI ^ 2 * (1 + ‖m‖) ^ (-M) * (e3K * h) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow2 (by positivity)) he3 (by positivity) (by positivity)
      _ = _ := by field_simp
  rw [t1, hpow]
  calc CR * (KL + KI) / c0 * h * (1 + ‖m‖) ^ (-M) +
        (KI * (1 + ‖m‖) ^ (-M₂)) ^ 2 * ((I0 + CR * h) * (CR * h) + I0 * (CR * h)) / (c0 * I0 ^ 2)
      ≤ CR * (KL + KI) / c0 * h * (1 + ‖m‖) ^ (-M) + KI ^ 2 * e3K / (c0 * I0 ^ 2) * h * (1 + ‖m‖) ^ (-M) :=
        add_le_add le_rfl t2
    _ = _ := by simp only [K]; ring

end Microergodic
