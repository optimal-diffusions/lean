import SqrtDiffusion.November.RebuiltIntrinsicMark
import SqrtDiffusion.Legacy.Channel.IntrinsicMoments

/-! G43 for the actual absolute Lyapunov potential and joint posterior fluctuation. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal
open SqrtDiffusion.Channel SqrtDiffusion.November
namespace DiffusionLower.CurrentManuscript
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
set_option maxHeartbeats 650000

def occupationMomentMark (μ : Measure E) [IsProbabilityMeasure μ] (s u : ℝ) (z : E) : ℝ :=
  operatorTrace (posteriorCovariance μ u z)+|occupationPotential μ (1/64) s u z|+
    rebuiltTiltTheta μ s u z

theorem measurable_occupation_tilted_theta (μ : Measure E) [IsProbabilityMeasure μ] (s u : ℝ) :
    Measurable (rebuiltTiltTheta μ s u) := by
  let g : E → ℝ × E := fun z => (u+log s,s • z)
  have mg : Measurable g := by fun_prop
  let κ := (posteriorKernel μ).comap g mg
  have h := (measurable_posteriorTheta_fixed μ u).stronglyMeasurable.integral_kernel_prod_right'
    (κ:=κ)
  convert h.measurable using 1
  funext z
  rfl

theorem measurable_occupation_moment_mark (μ : Measure E) [IsProbabilityMeasure μ] (s u : ℝ) :
    Measurable (occupationMomentMark μ s u) := by
  have hM : Measurable (posteriorMean μ u) := by
    change Measurable ((fun p : ℝ × E => posteriorMean μ p.1 p.2) ∘ fun z => (u,z))
    exact (measurable_posteriorMean μ).comp measurable_prodMk_left
  have hH : Measurable (fun z => operatorTrace (posteriorCovariance μ u z)) := by
    change Measurable ((fun p : ℝ × E => operatorTrace (posteriorCovariance μ p.1 p.2)) ∘ fun z => (u,z))
    exact (measurable_trace_posteriorCovariance μ).comp measurable_prodMk_left
  have hN : Measurable (normalizer μ u) := by
    change Measurable ((fun p : ℝ × E => normalizer μ p.1 p.2) ∘ fun z => (u,z))
    exact (measurable_normalizer μ).comp measurable_prodMk_left
  let g : E → ℝ × E := fun z => (u+log s,s • z)
  have mg : Measurable g := by fun_prop
  have hNs : Measurable (fun z => normalizer μ (u+log s) (s • z)) := by
    change Measurable ((fun p : ℝ × E => normalizer μ p.1 p.2) ∘ g)
    exact (measurable_normalizer μ).comp mg
  have hV : Measurable (occupationPotential μ (1/64) s u) := by
    unfold occupationPotential
    exact (hH.add (((measurable_id.sub hM).norm.pow_const 2).const_mul _)).sub
      ((hNs.log.sub hN.log).const_mul _)
  have hAbs : Measurable (fun z => |occupationPotential μ (1/64) s u z|) := by
    simpa only [Real.norm_eq_abs] using hV.norm
  exact (hH.add hAbs).add (measurable_occupation_tilted_theta μ s u)

theorem occupation_moment_mark_nonneg (μ : Measure E) [IsProbabilityMeasure μ] (s u : ℝ) (z : E) :
    0≤occupationMomentMark μ s u z :=
  add_nonneg (add_nonneg (trace_posteriorCovariance_nonneg μ u z) (abs_nonneg _))
    (integral_nonneg (fun x => posteriorTheta_nonneg μ u z x))

theorem occupation_moment_mark_exponential (μ : Measure E) [IsProbabilityMeasure μ]
    {s u δ D : ℝ} (hs : 0<s) (hprec : s^2=1-(1/64:ℝ)) (hδ : 0<δ)
    (hu : u≤-log δ/2) (hD : intrinsicDimension (Fintype.card ι) δ μ.support≤D) :
    Integrable (fun z => exp (occupationMomentMark μ s u z/256)) (outputLaw μ u) ∧
      (∫z,exp (occupationMomentMark μ s u z/256) ∂outputLaw μ u)≤exp (16*D) := by
  let M := posteriorThetaExponentialMoment μ u
  have hBound z : exp (occupationMomentMark μ s u z/256)≤M z := by
    have hh := rebuilt_intrinsic_mark μ hs hprec u z
    have hMark : occupationMomentMark μ s u z≤256*log (M z) := hh.2
    calc
      _ ≤ exp (log (M z)) := exp_le_exp.2 (by linarith)
      _ = _ := exp_log (lt_of_lt_of_le zero_lt_one hh.1)
  have hMeas := ((measurable_occupation_moment_mark μ s u).div_const 256).exp
  have hInt : Integrable (fun z => exp (occupationMomentMark μ s u z/256)) (outputLaw μ u) :=
    (integrable_posteriorThetaExponentialMoment μ u).mono' hMeas.aestronglyMeasurable
      (ae_of_all _ fun z => (Real.norm_of_nonneg (exp_pos _).le).le.trans (hBound z))
  refine ⟨hInt,(integral_mono hInt (integrable_posteriorThetaExponentialMoment μ u) hBound).trans ?_⟩
  rw [integral_posteriorThetaExponentialMoment]
  exact (joint_theta_exp_le_intrinsic μ hδ hu).trans (exp_le_exp.2 (by linarith))

theorem occupation_moment_mark_Lq (μ : Measure E) [IsProbabilityMeasure μ]
    {s u δ D q : ℝ} (hs : 0<s) (hprec : s^2=1-(1/64:ℝ)) (hδ : 0<δ)
    (hu : u≤-log δ/2) (hD : intrinsicDimension (Fintype.card ι) δ μ.support≤D) (hq : 1≤q) :
    MemLp (occupationMomentMark μ s u) (ENNReal.ofReal q) (outputLaw μ u) ∧
      eLpNorm (occupationMomentMark μ s u) (ENNReal.ofReal q) (outputLaw μ u)≤
        ENNReal.ofReal (8192*(D+q)) := by
  obtain ⟨hi,hb⟩ := occupation_moment_mark_exponential μ hs hprec hδ hu hD
  have hD0 : 0≤D := (zero_le_one.trans (one_le_intrinsicDimension (Fintype.card ι) δ μ.support)).trans hD
  have hh := eLpNorm_le_of_exponential (outputLaw μ u) (occupationMomentMark μ s u)
    (measurable_occupation_moment_mark μ s u) (occupation_moment_mark_nonneg μ s u)
    (by norm_num : (0:ℝ)<256) (by positivity : 0≤16*D) hq hi hb
  refine ⟨lt_of_le_of_lt hh ENNReal.ofReal_lt_top,hh.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  nlinarith

theorem occupation_source_moment_bounds (μ : Measure E) [IsProbabilityMeasure μ]
    {s u δ D q : ℝ} (hs : 0<s) (hprec : s^2=1-(1/64:ℝ)) (hδ : 0<δ)
    (hu : u≤-log δ/2) (hD : intrinsicDimension (Fintype.card ι) δ μ.support≤D) (hq : 2≤q) :
    MemLp (occupationMomentMark μ s u) (ENNReal.ofReal q) (outputLaw μ u) ∧
    MemLp (fun p : E × E => ‖posteriorFluctuation μ u p.1 p.2‖^2)
      (ENNReal.ofReal q) (jointLaw μ u) ∧
    eLpNorm (occupationMomentMark μ s u) (ENNReal.ofReal q) (outputLaw μ u)+
      eLpNorm (fun p : E × E => ‖posteriorFluctuation μ u p.1 p.2‖^2)
        (ENNReal.ofReal q) (jointLaw μ u)≤ENNReal.ofReal (10240*(D+q)) := by
  obtain ⟨hm,hBound⟩ := occupation_moment_mark_Lq μ hs hprec hδ hu hD (by linarith)
  obtain ⟨hU,_,hJoint⟩ := joint_intrinsic_moment_bounds μ hδ hu hq
  refine ⟨hm,hU,?_⟩
  have hUbound := (le_add_right le_rfl).trans hJoint
  apply (add_le_add hBound hUbound).trans
  have hD0 : 0≤D := (zero_le_one.trans (one_le_intrinsicDimension (Fintype.card ι) δ μ.support)).trans hD
  rw [←ENNReal.ofReal_add (show 0≤8192*(D+q) by positivity)
    (show 0≤2048*(intrinsicDimension (Fintype.card ι) δ μ.support+q) by
      have := one_le_intrinsicDimension (Fintype.card ι) δ μ.support; positivity)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith

end DiffusionLower.CurrentManuscript
