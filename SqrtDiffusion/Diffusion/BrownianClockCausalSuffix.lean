import SqrtDiffusion.Diffusion.BrownianClockPathLaw
noncomputable section
open MeasureTheory ProbabilityTheory Set WithLp
namespace SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Algorithm.Execution
variable {eta h : ℝ} (heta : 0 < eta) (hh : 0 ≤ h)
variable {ι : Type*} [Fintype ι]

/-- Vector form of the existing coordinatewise damped clock evaluation. -/
def dampedClockVector (w : VectorPath 0 (correctorClock eta h) ι) (u : ℝ) : EuclideanSpace ℝ ι :=
  Real.exp (-eta * (projIcc 0 h hh u : ℝ)) • w (physicalClockNode heta hh u)

theorem continuous_dampedClockVector (w : VectorPath 0 (correctorClock eta h) ι) :
    Continuous (dampedClockVector heta hh w) := by
  change Continuous (fun u => toLp 2 (fun i => dampedClockValue heta hh i u w))
  exact (PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).comp
    (continuous_pi (fun i => continuous_dampedClockValue heta hh i w))

theorem dampedClockPathTransform_vector_apply
    (w : VectorPath 0 (correctorClock eta h) ι) (t : Icc 0 h) :
    dampedClockPathTransform heta hh w t =
      dampedClockVector heta hh w t + eta • ∫ u in 0..(t:ℝ), dampedClockVector heta hh w u := by
  apply PiLp.ext
  intro i
  have he := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => ℝ) i).intervalIntegral_comp_comm
    ((continuous_dampedClockVector heta hh w).intervalIntegrable (μ := volume) 0 t)
  change (∫ u in 0..(t:ℝ), dampedClockValue heta hh i u w) =
    (∫ u in 0..(t:ℝ), dampedClockVector heta hh w u) i at he
  change dampedClockIntegralValue heta hh i eta t w = _
  simp only [dampedClockIntegralValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [he]
  rfl

include heta in
private theorem exponential_suffix_cancel (r t : ℝ) :
    Real.exp (-eta*t) - Real.exp (-eta*r) +
      eta * ∫ u in r..t, Real.exp (-eta*u) = 0 := by
  rw [intervalIntegral.integral_comp_mul_left (f := Real.exp) (neg_ne_zero.mpr heta.ne'),
    integral_exp]
  simp only [smul_eq_mul]
  field_simp
  ring

/-- Causal suffix identity for the literal vector path transform. Every integral is an
ordinary Bochner interval integral; no Brownian or initial-zero premise occurs. -/
theorem dampedClockPathTransform_suffix
    (w : VectorPath 0 (correctorClock eta h) ι) (r t : Icc 0 h) (hrt : r ≤ t) :
    dampedClockPathTransform heta hh w t - dampedClockPathTransform heta hh w r =
      Real.exp (-eta*(t:ℝ)) • (w (physicalClockNode heta hh t) - w (physicalClockNode heta hh r)) +
      eta • ∫ u in (r:ℝ)..(t:ℝ), Real.exp (-eta*u) •
        (w (physicalClockNode heta hh u) - w (physicalClockNode heta hh r)) := by
  let X := dampedClockVector heta hh w
  have hX := continuous_dampedClockVector heta hh w
  have ha : Continuous (fun u : ℝ => Real.exp (-eta*u)) := by fun_prop
  have hi := intervalIntegral.integral_add_adjacent_intervals
    (hX.intervalIntegrable (μ := volume) 0 r) (hX.intervalIntegrable (μ := volume) r t)
  have hd : (∫ u in (r:ℝ)..(t:ℝ), Real.exp (-eta*u) •
      (w (physicalClockNode heta hh u) - w (physicalClockNode heta hh r))) =
      (∫ u in (r:ℝ)..(t:ℝ), X u) -
        (∫ u in (r:ℝ)..(t:ℝ), Real.exp (-eta*u)) • w (physicalClockNode heta hh r) := by
    have hg : IntervalIntegrable (fun u : ℝ => Real.exp (-eta*u) •
        w (physicalClockNode heta hh r)) volume r t :=
      (ha.smul continuous_const).intervalIntegrable r t
    rw [← intervalIntegral.integral_smul_const,
      ← intervalIntegral.integral_sub (hX.intervalIntegrable (μ := volume) r t) hg]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (show (r:ℝ) ≤ (t:ℝ) from hrt)] at hu
    have hu' : u ∈ Icc 0 h := ⟨r.property.1.trans hu.1, hu.2.trans t.property.2⟩
    simp only [dampedClockVector, projIcc_of_mem hh hu', smul_sub]
  rw [dampedClockPathTransform_vector_apply, dampedClockPathTransform_vector_apply, hd]
  have hx (v : Icc 0 h) : X v = Real.exp (-eta*(v:ℝ)) • w (physicalClockNode heta hh v) := by
    simp only [X, dampedClockVector, projIcc_of_mem hh v.property]
  change X t + eta • (∫ u in 0..(t:ℝ), X u) - (X r + eta • (∫ u in 0..(r:ℝ), X u)) = _
  rw [← hi, hx t, hx r]
  have hc := exponential_suffix_cancel heta (r:ℝ) t
  have he : Real.exp (-eta*(r:ℝ)) = Real.exp (-eta*(t:ℝ)) +
      eta * ∫ u in (r:ℝ)..(t:ℝ), Real.exp (-eta*u) := by linarith
  rw [he]
  dsimp only [X]
  module
end SqrtDiffusion.Diffusion.Brownian
