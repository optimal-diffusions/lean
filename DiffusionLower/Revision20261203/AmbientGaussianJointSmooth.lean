import DiffusionLower.Revision20261203.CompactJointSmooth
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Joint smoothness of Gaussian heating of an arbitrary probability law.
The tilted Gaussian chart proves uniform domination of every parameter
derivative, without assuming compact support of the logistic prior. -/

open MeasureTheory Filter Real Set ProbabilityTheory
open scoped ContDiff Topology

namespace DiffusionLower.Revision20261203

noncomputable section

private def chartMomentTerm (n : ℕ) (p : ℝ × ℝ) (y : ℝ) : ℝ :=
  y^n*exp (-p.1*y^2+p.2*y)

private def chartMoment (μ : Measure ℝ) (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  ∫ y, chartMomentTerm n p y ∂μ

private theorem chartMomentTerm_bound {c C : ℝ} (hc : 0 < c) (_hC : 0 ≤ C) {p : ℝ × ℝ}
    (hp1 : c ≤ p.1) (hp2 : |p.2| ≤ C) (n : ℕ) (y : ℝ) :
    ‖chartMomentTerm n p y‖ ≤ (1+2/c)^n*n.factorial * exp (1+C^2/(2*c)) := by
  let u := (c/2)*y^2
  have hu : 0 ≤ u := by unfold u; positivity
  have hA : p.2*y ≤ C*|y| := (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hp2 (abs_nonneg _))
  have hB : C*|y| ≤ (c/2)*y^2+C^2/(2*c) := by
    have he : ((c/2)*y^2+C^2/(2*c)-C*|y|)*(2*c) = (c*|y|-C)^2 := by
      rw [sub_sq, mul_pow, sq_abs]
      field_simp
      ring
    apply sub_nonneg.mp
    apply (mul_nonneg_iff_of_pos_right (show 0 < 2*c by positivity)).1
    rw [he]
    exact sq_nonneg _
  have hp : -p.1*y^2+p.2*y ≤ C^2/(2*c)-u := by
    unfold u
    nlinarith [mul_le_mul_of_nonneg_right hp1 (sq_nonneg y)]
  have hQ : |y| ≤ (1+2/c)*(1+u) := by
    have he : (2/c)*u=y^2 := by unfold u; field_simp
    have hy : |y| ≤ 1+y^2 := by nlinarith [sq_nonneg (|y|-1/2),sq_abs y]
    nlinarith [div_nonneg (by norm_num : (0:ℝ) ≤ 2) hc.le]
  have hpow : |y|^n ≤ (1+2/c)^n*(1+u)^n := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hQ _
  have hE : (1+u)^n * exp (-u) ≤ n.factorial*exp 1 := by
    have H := (div_le_iff₀ (show 0 < (n.factorial:ℝ) by positivity)).1
      (pow_div_factorial_le_exp (1+u) (by positivity) n)
    have J := mul_le_mul_of_nonneg_right H (exp_pos (-u)).le
    rw [mul_right_comm (exp (1+u)), ← exp_add, add_neg_cancel_right] at J
    simpa only [mul_comm (exp 1)] using J
  have hExp : exp (-p.1*y^2+p.2*y) ≤ exp (C^2/(2*c))*exp (-u) := by
    rw [← exp_add]
    exact exp_le_exp.mpr hp
  unfold chartMomentTerm
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (exp_pos _)]
  calc
    _ ≤ ((1+2/c)^n*(1+u)^n)*(exp (C^2/(2*c))*exp (-u)) :=
      mul_le_mul hpow hExp (exp_pos _).le (by positivity)
    _ = ((1+2/c)^n*exp (C^2/(2*c)))*((1+u)^n*exp (-u)) := by ring
    _ ≤ ((1+2/c)^n*exp (C^2/(2*c)))*(n.factorial*exp 1) :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    _ = _ := by rw [exp_add]; ring

private def chartMomentDerivative (n : ℕ) (p : ℝ × ℝ) (y : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  (-chartMomentTerm (n+2) p y) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    chartMomentTerm (n+1) p y • ContinuousLinearMap.snd ℝ ℝ ℝ

private theorem chartMomentTerm_deriv (n : ℕ) (p : ℝ × ℝ) (y : ℝ) :
    HasFDerivAt (fun q => chartMomentTerm n q y) (chartMomentDerivative n p y) p := by
  let A : (ℝ × ℝ) →L[ℝ] ℝ :=
    (-y^2) • ContinuousLinearMap.fst ℝ ℝ ℝ + y • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hA (q : ℝ × ℝ) : A q = -q.1*y^2+q.2*y := by
    change (-y^2)*q.1+y*q.2 = _
    ring
  have he : (fun q => chartMomentTerm n q y) = fun q => y^n*exp (A q) := by
    funext q
    rw [hA]
    rfl
  rw [he]
  have H := A.hasFDerivAt (x := p)
  have hh := H.exp.const_mul (y^n)
  apply hh.congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  simp only [smul_apply,smul_eq_mul]
  change y^n * (exp (A p)*A v) = -chartMomentTerm (n+2) p y*v.1+
    chartMomentTerm (n+1) p y*v.2
  rw [hA,hA]
  simp only [chartMomentTerm,pow_add,pow_one]
  ring

private theorem chartMoment_hasFDerivAt (μ : Measure ℝ) [IsFiniteMeasure μ]
    (n : ℕ) (p : ℝ × ℝ) (hp : 0 < p.1) :
    HasFDerivAt (chartMoment μ n)
      ((-chartMoment μ (n+2) p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        chartMoment μ (n+1) p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  let c := p.1/2
  let C := |p.2|+1
  let V := {q : ℝ × ℝ | c < q.1 ∧ |q.2| < C}
  let B := fun n : ℕ => (1+2/c)^n*n.factorial * exp (1+C^2/(2*c))
  have hc : 0 < c := by unfold c; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  have hpV : p ∈ V := ⟨by unfold c; linarith, by unfold C; linarith⟩
  have hVo : IsOpen V := (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)
  have hV := hVo.mem_nhds hpV
  have hB (j : ℕ) (q : ℝ × ℝ) (hq : q ∈ V) (y : ℝ) :
      ‖chartMomentTerm j q y‖ ≤ B j :=
    chartMomentTerm_bound hc hC hq.1.le hq.2.le j y
  have hC0 (j : ℕ) (q : ℝ × ℝ) : Continuous (chartMomentTerm j q) := by
    unfold chartMomentTerm
    fun_prop
  have hC1 (q : ℝ × ℝ) : Continuous (chartMomentDerivative n q) := by
    unfold chartMomentDerivative
    exact ((hC0 _ q).neg.smul continuous_const).add ((hC0 _ q).smul continuous_const)
  have hI (j : ℕ) : Integrable (chartMomentTerm j p) μ :=
    (integrable_const (B j)).mono (hC0 _ _).aestronglyMeasurable (Eventually.of_forall
      (fun y => (hB j p hpV y).trans (le_abs_self _)))
  let P := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Q := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hD : HasFDerivAt (chartMoment μ n) (∫ y, chartMomentDerivative n p y ∂μ) p :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun q y => chartMomentTerm n q y) (F' := fun q y => chartMomentDerivative n q y)
      (bound := fun _ => B (n+2)*‖P‖+B (n+1)*‖Q‖) hV
      (Eventually.of_forall (fun q => (hC0 _ q).aestronglyMeasurable)) (hI n)
      (hC1 p).aestronglyMeasurable
      (Eventually.of_forall (fun y q hq => by
        change ‖(-chartMomentTerm (n+2) q y) • P+chartMomentTerm (n+1) q y • Q‖ ≤ _
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul,norm_smul,norm_neg]
        exact add_le_add (mul_le_mul_of_nonneg_right (hB _ q hq _) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (hB _ q hq _) (norm_nonneg _))))
      (integrable_const _) (Eventually.of_forall fun y q _ => chartMomentTerm_deriv n q y)
  apply hD.congr_fderiv
  unfold chartMomentDerivative
  have hI1 : Integrable (fun y => (-chartMomentTerm (n+2) p y) • P) μ :=
    (hI _).neg.smul_const _
  have hI2 : Integrable (fun y => chartMomentTerm (n+1) p y • Q) μ := (hI _).smul_const _
  rw [integral_add hI1 hI2,
    integral_smul_const, integral_smul_const, integral_neg]
  rfl

private theorem chartMoment_joint_smooth (μ : Measure ℝ) [IsFiniteMeasure μ] (j : ℕ) :
    ContDiffOn ℝ ∞ (chartMoment μ j) scalarPositiveTime := by
  rw [contDiffOn_infty]
  intro m
  revert j
  induction m with
  | zero =>
    intro j
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun p hp => (chartMoment_hasFDerivAt μ j p hp).continuousAt.continuousWithinAt
  | succ m ih =>
    intro j
    rw [show ((m+1:ℕ):WithTop ℕ∞) = (m:WithTop ℕ∞)+1 by push_cast; ring,
      contDiffOn_succ_iff_fderiv_of_isOpen isOpen_scalarPositiveTime]
    refine ⟨fun p hp => (chartMoment_hasFDerivAt μ j p hp).differentiableAt.differentiableWithinAt,
      fun h => absurd h (by simp), ?_⟩
    refine ((((ih (j+2)).neg.smul
      (contDiffOn_const (c := ContinuousLinearMap.fst ℝ ℝ ℝ))).add
      ((ih (j+1)).smul (contDiffOn_const (c := ContinuousLinearMap.snd ℝ ℝ ℝ))))).congr
      (fun p hp => ?_)
    exact (chartMoment_hasFDerivAt μ j p hp).fderiv

theorem actual_gaussian_heat_joint_smooth (μ : Measure ℝ) [IsFiniteMeasure μ] (δ : ℝ) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => compactHeatDensity μ δ q.1 q.2) scalarPositiveTime := by
  let f := fun p : ℝ × ℝ => (1/(2*p.1), p.2/p.1)
  let g := fun p : ℝ × ℝ => ((sqrt (2*Real.pi*p.1))⁻¹)*exp (-(p.2^2)/(2*p.1))
  let ν := μ.map (fun y => sqrt δ*y)
  let _ : IsFiniteMeasure ν := Measure.isFiniteMeasure_map μ _
  have hf : ContDiffOn ℝ ∞ f scalarPositiveTime := by
    have ht0 (p : ℝ × ℝ) (hp : p ∈ scalarPositiveTime) : 0 < p.1 := hp
    exact (contDiffOn_const.div
      (by fun_prop : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => 2*p.1) scalarPositiveTime)
      (fun p hp => (mul_pos (by norm_num) (ht0 p hp)).ne')).prodMk
      (contDiffOn_snd.div contDiffOn_fst (fun p hp => (ht0 p hp).ne'))
  have hg : ContDiffOn ℝ ∞ g scalarPositiveTime := by
    intro p hp
    have ht : 0 < p.1 := hp
    have hL : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => 2*Real.pi*p.1) p := by fun_prop
    have hR : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => 2*p.1) p := by fun_prop
    exact ((hL.sqrt (by positivity : 0 < 2*Real.pi*p.1).ne').inv
      (sqrt_pos.mpr (by positivity : 0 < 2*Real.pi*p.1)).ne' |>.mul
      (((contDiff_snd.contDiffAt.pow 2).neg.div hR (by positivity : 0 < 2*p.1).ne').exp)).contDiffWithinAt
  have hmaps : MapsTo f scalarPositiveTime scalarPositiveTime := fun p hp => by
    have ht : 0 < p.1 := hp
    change 0 < 1/(2*p.1)
    positivity
  refine (hg.mul ((chartMoment_joint_smooth ν 0).comp hf hmaps)).congr (fun p hp => ?_)
  have ht : 0 < p.1 := hp
  change compactHeatDensity μ δ p.1 p.2 = g p * chartMoment ν 0 (f p)
  unfold compactHeatDensity chartMoment ν
  rw [integral_map (by fun_prop) (by unfold chartMomentTerm; fun_prop), ← integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  change gaussianPDFReal (sqrt δ*y) p.1.toNNReal p.2 =
    g p*chartMomentTerm 0 (f p) (sqrt δ*y)
  unfold g f chartMomentTerm
  simp only [gaussianPDFReal, Real.coe_toNNReal _ ht.le, pow_zero,one_mul]
  rw [mul_assoc (sqrt (2*Real.pi*p.1))⁻¹, ← exp_add]
  congr 2
  field_simp [ht.ne']
  ring

end
end DiffusionLower.Revision20261203
