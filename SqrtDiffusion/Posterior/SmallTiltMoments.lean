import SqrtDiffusion.Posterior.ExponentialMoments
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-! Real-exponent small complex tilts under arbitrary bounded finite mass.
The precise constants and full real-q scope were independently reviewed by
`upper_hygiene` and approved by the coordinator before implementation. -/
noncomputable section
open MeasureTheory Set
namespace SqrtDiffusion.Posterior
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Finite-mass Holder interpolation of a nonnegative exponential statistic. -/
theorem integral_exp_mul_le_mass_rpow (T : Ω → ℝ) (hTm : Measurable T)
    (hT : ∀ x, 0 ≤ T x) (hI : Integrable (fun x => Real.exp (T x)) μ)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    (∫ x, Real.exp (α*T x) ∂μ) ≤
      (μ.real univ)^(1-α) * (∫ x, Real.exp (T x) ∂μ)^α := by
  by_cases hμ : μ = 0
  · subst μ
    simp only [integral_zero_measure]
    exact mul_nonneg (Real.rpow_nonneg measureReal_nonneg _)
      (Real.rpow_nonneg (le_refl 0) _)
  let : NeZero μ := ⟨hμ⟩
  have hm := measureReal_univ_pos (μ := μ)
  have hαI : Integrable (fun x => Real.exp (α*T x)) μ := by
    apply hI.mono' (by fun_prop)
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (mul_le_of_le_one_left (hT x) hα.2)
  have heq (x) : (Real.exp (T x))^α = Real.exp (α*T x) := by
    rw [← Real.exp_mul]
    congr 1
    ring
  have hj := (Real.concaveOn_rpow hα.1 hα.2).le_map_average
    (Real.continuous_rpow_const hα.1).continuousOn isClosed_Ici
    (Filter.Eventually.of_forall fun x => (Real.exp_pos (T x)).le) hI
    (hαI.congr (Filter.Eventually.of_forall fun x => (heq x).symm))
  have hj' : (∫ x, Real.exp (α*T x) ∂μ) / μ.real univ ≤
      ((∫ x, Real.exp (T x) ∂μ) / μ.real univ)^α := by
    simpa only [average_eq, smul_eq_mul, heq, div_eq_mul_inv, mul_comm] using hj
  calc
    _ ≤ ((∫ x, Real.exp (T x) ∂μ) / μ.real univ)^α * μ.real univ :=
      (div_le_iff₀ hm).mp hj'
    _ = _ := by
      rw [Real.div_rpow (integral_nonneg fun x => Real.exp_nonneg (T x)) hm.le,
        Real.rpow_sub hm, Real.rpow_one]
      ring


/-- A uniform scaled exponential moment; the constants depend only on the
original exponent and mass bound, not the exponential-moment budget K. -/
theorem smallTilt_scaled_exp_integral_le
    (Θ : Ω → ℝ) (hΘm : Measurable Θ) (hΘ : ∀ x, 0 ≤ Θ x)
    {κ K M : ℝ} (hκ : 0 < κ) (hK : 1 ≤ K) (hM : 1 ≤ M)
    (hmass : μ.real univ ≤ M)
    (hexp : Integrable (fun x => Real.exp (κ*Θ x)) μ)
    (hbudget : (∫ x, Real.exp (κ*Θ x) ∂μ) ≤ Real.exp K) :
    (∫ x, Real.exp (κ/4*(Θ x/K)) ∂μ) ≤ M*Real.exp (1/4) := by
  let α : ℝ := 1/(4*K)
  have hK0 : 0 < K := by linarith
  have hα : α ∈ Icc (0 : ℝ) 1 := by
    dsimp [α]
    constructor
    · positivity
    · rw [div_le_one (by positivity)]
      linarith
  have hbase := integral_exp_mul_le_mass_rpow (fun x => κ*Θ x)
    (measurable_const.mul hΘm) (fun x => mul_nonneg hκ.le (hΘ x)) hexp hα
  have hmassfactor : (μ.real univ)^(1-α) ≤ M := by
    by_cases hm : μ.real univ ≤ 1
    · exact (Real.rpow_le_one (measureReal_nonneg) hm (by linarith [hα.2])).trans hM
    · have hb := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hm)
        (show 1-α ≤ 1 by linarith [hα.1])
      rw [Real.rpow_one] at hb
      exact hb.trans hmass
  have hexpfactor : (∫ x, Real.exp (κ*Θ x) ∂μ)^α ≤ Real.exp (1/4) := by
    have hb := Real.rpow_le_rpow (integral_nonneg fun x => Real.exp_nonneg (κ*Θ x)) hbudget hα.1
    have he : (Real.exp K)^α = Real.exp (1/4) := by
      rw [← Real.exp_mul]
      congr 1
      dsimp [α]
      field_simp
    exact hb.trans_eq he
  have heq (x) : α*(κ*Θ x) = κ/4*(Θ x/K) := by dsimp [α]; ring
  simp_rw [heq] at hbase
  exact hbase.trans (mul_le_mul hmassfactor hexpfactor (by positivity) (by linarith))


/-- Pointwise real-order small-tilt domination with a fixed exponential slack. -/
theorem smallTilt_pointwise_rpow_le {κ q ε X : ℝ} (hκ : 0 < κ) (hq : 1 ≤ q)
    (hε : 0 ≤ ε) (hεsmall : ε ≤ κ/(8*q)) (hX : 0 ≤ X)
    (g : ℂ) (hg : ‖g‖ ≤ ε*(1+X)) :
    ‖Complex.exp g - 1‖^q ≤
      ε^q * momentFactor q (κ/8) * Real.exp (κ/4*(1+X)) := by
  have hq0 : 0 < q := by linarith
  have hεq : ε*q ≤ κ/8 := by
    have hh := (le_div_iff₀ (show 0 < 8*q by positivity)).mp hεsmall
    nlinarith
  have hnorm : ‖Complex.exp g - 1‖ ≤ ε*(1+X)*Real.exp (ε*(1+X)) :=
    (norm_cexp_sub_one_le_mul_exp g).trans
      (mul_le_mul hg (Real.exp_le_exp.mpr hg) (Real.exp_nonneg _) (by positivity))
  calc
    _ ≤ (ε*(1+X)*Real.exp (ε*(1+X)))^q :=
      Real.rpow_le_rpow (norm_nonneg _) hnorm hq0.le
    _ = ε^q * ((1+X)^q * Real.exp ((ε*q)*(1+X))) := by
      rw [Real.mul_rpow (by positivity) (Real.exp_nonneg _),
        Real.mul_rpow hε (by positivity), ← Real.exp_mul]
      have he : ε*(1+X)*q = (ε*q)*(1+X) := by ring
      rw [he]
      ring
    _ ≤ ε^q * ((momentFactor q (κ/8)*Real.exp (κ/8*(1+X))) *
        Real.exp ((ε*q)*(1+X))) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (rpow_le_momentFactor_exp (by positivity) hq0.le
          (show 0 < κ/8 by positivity)) (Real.exp_nonneg _)) (Real.rpow_nonneg hε _)
    _ = ε^q * momentFactor q (κ/8) * Real.exp ((κ/8+ε*q)*(1+X)) := by
      rw [add_mul, Real.exp_add]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
        (mul_nonneg (Real.rpow_nonneg hε _) (momentFactor_nonneg hq0.le (by positivity)))
      nlinarith

/-- Frozen `eq:small-tilt-moments`, for every real q>=1 and bounded finite
mass. Integrability is derived from the original exponential moment. -/
theorem small_tilt_moments_real_order
    (Θ : Ω → ℝ) (hΘm : Measurable Θ) (hΘ : ∀ x, 0 ≤ Θ x)
    (g : Ω → ℂ) (hgm : Measurable g)
    {κ K M q ε : ℝ} (hκ : 0 < κ) (hK : 1 ≤ K) (hM : 1 ≤ M)
    (hmass : μ.real univ ≤ M) (hq : 1 ≤ q) (hε : 0 ≤ ε)
    (hεsmall : ε ≤ min 1 (κ/(8*q)))
    (hg : ∀ x, ‖g x‖ ≤ ε*(1+Θ x/K))
    (hexp : Integrable (fun x => Real.exp (κ*Θ x)) μ)
    (hbudget : (∫ x, Real.exp (κ*Θ x) ∂μ) ≤ Real.exp K) :
    Integrable (fun x => ‖Complex.exp (g x)-1‖^q) μ ∧
    (∫ x, ‖Complex.exp (g x)-1‖^q ∂μ) ≤
      (M*(8*q/κ)^q*Real.exp ((κ+1)/4))*ε^q := by
  have hK0 : 0 < K := by linarith
  have hi : Integrable (fun x => Real.exp (κ/4*(Θ x/K))) μ := by
    apply hexp.mono' (by fun_prop)
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have hh := div_le_self (hΘ x) hK
    nlinarith [div_nonneg (hΘ x) hK0.le]
  let C : ℝ := ε^q*momentFactor q (κ/8)*Real.exp (κ/4)
  have hq0 : 0 ≤ q := by linarith
  have hC : 0 ≤ C := by dsimp [C]; positivity [momentFactor_nonneg hq0 (by positivity : 0 < κ/8)]
  have hpoint (x) : ‖Complex.exp (g x)-1‖^q ≤ C*Real.exp (κ/4*(Θ x/K)) := by
    have hh := smallTilt_pointwise_rpow_le hκ hq hε (hεsmall.trans (min_le_right _ _))
      (div_nonneg (hΘ x) hK0.le) (g x) (hg x)
    have he : κ/4*(1+Θ x/K) = κ/4 + κ/4*(Θ x/K) := by ring
    simpa only [he, Real.exp_add, C, mul_assoc] using hh
  have hmajor := hi.const_mul C
  have hf : Integrable (fun x => ‖Complex.exp (g x)-1‖^q) μ := by
    apply hmajor.mono' ((hgm.cexp.sub measurable_const).norm.pow_const q).aestronglyMeasurable
    filter_upwards [] with x
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact hpoint x
  refine ⟨hf, ?_⟩
  have hb := smallTilt_scaled_exp_integral_le Θ hΘm hΘ hκ hK hM hmass hexp hbudget
  have hfac : momentFactor q (κ/8) = (8*q/κ)^q := by
    unfold momentFactor
    congr 1
    ring
  calc
    _ ≤ ∫ x, C*Real.exp (κ/4*(Θ x/K)) ∂μ := integral_mono hf hmajor hpoint
    _ = C*(∫ x, Real.exp (κ/4*(Θ x/K)) ∂μ) := integral_const_mul _ _
    _ ≤ C*(M*Real.exp (1/4)) := mul_le_mul_of_nonneg_left hb hC
    _ = _ := by
      dsimp [C]
      rw [hfac]
      have he : Real.exp ((κ+1)/4) = Real.exp (κ/4)*Real.exp (1/4) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [he]
      ring

end SqrtDiffusion.Posterior
