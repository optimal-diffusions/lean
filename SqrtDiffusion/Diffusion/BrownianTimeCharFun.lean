import SqrtDiffusion.Diffusion.BrownianFiniteGaussian
import SqrtDiffusion.Diffusion.BrownianTimeApproximation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Bounded characteristic-function convergence along actual continuous paths

The dominating function is the constant one. No moment or covariance limit is
inferred merely from almost-sure convergence.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion.Brownian
open MeasureTheory ProbabilityTheory WithLp Filter Set
open scoped RealInnerProductSpace BigOperators Topology

variable {ι : Type*} [Fintype ι]

def seriesValues (t : ι → Icc (0:ℝ) 1) (ω : Seed) : EuclideanSpace ℝ ι :=
  toLp 2 (fun i => seriesPath ω (t i))

omit [Fintype ι] in
theorem measurable_seriesValues (t : ι → Icc (0:ℝ) 1) : Measurable (seriesValues t) := by
  exact (MeasurableEquiv.toLp 2 (ι → ℝ)).measurable.comp
    (Measurable.of_eval (fun i => (ContinuousMap.measurable_eval (t i)).comp measurable_seriesPath))

omit [Fintype ι] in
theorem tendsto_seriesValues (t : ι → Icc (0:ℝ) 1) (ω : Seed) :
    Tendsto (fun m => seriesValues (fun i => dyadicTime m (t i)) ω) atTop
      (𝓝 (seriesValues t ω)) := by
  apply (PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).continuousAt.tendsto.comp
  exact tendsto_pi_nhds.mpr (fun i => (seriesPath ω).continuous.continuousAt.tendsto.comp
    (tendsto_dyadicTime (t i)))

theorem tendsto_charFun_seriesValues (t : ι → Icc (0:ℝ) 1) (v : EuclideanSpace ℝ ι) :
    Tendsto (fun m => charFun (seedMeasure.map
      (seriesValues (fun i => dyadicTime m (t i)))) v) atTop
      (𝓝 (charFun (seedMeasure.map (seriesValues t)) v)) := by
  simp_rw [charFun_apply,integral_map (measurable_seriesValues _).aemeasurable
    (show AEStronglyMeasurable (fun x : EuclideanSpace ℝ ι =>
      Complex.exp ((inner ℝ x v:ℂ)*Complex.I)) _ from by fun_prop)]
  apply tendsto_integral_of_dominated_convergence (fun _ : Seed => (1:ℝ))
  · intro m
    exact ((Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
        continuous_const)).measurable.comp (measurable_seriesValues _)).aestronglyMeasurable
  · exact integrable_const 1
  · intro m
    exact ae_of_all _ (fun _ => le_of_eq (Complex.norm_exp_ofReal_mul_I _))
  · exact ae_of_all _ (fun ω => Complex.continuous_exp.continuousAt.tendsto.comp
      (((tendsto_seriesValues t ω).inner tendsto_const_nhds).ofReal.mul tendsto_const_nhds))

end SqrtDiffusion.Diffusion.Brownian
