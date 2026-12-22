import DiffusionLower.Revision20261203.CompactHeatLaws
import DiffusionLower.Smoothness.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Joint C∞ smoothness on strictly positive noise times, using the
unchanged compact-carrier theorem from the old formalization. -/

open ProbabilityTheory MeasureTheory Set
open scoped ContDiff

namespace DiffusionLower.Revision20261203

def scalarPositiveTime : Set (ℝ × ℝ) := {q | 0 < q.1}

theorem isOpen_scalarPositiveTime : IsOpen scalarPositiveTime :=
  isOpen_lt continuous_const continuous_fst

theorem compact_heat_density_joint_smooth (μ : Measure ℝ) [IsFiniteMeasure μ]
    {R : ℝ} (hCar : ∀ᵐ y ∂μ, y ∈ Icc (0:ℝ) R) (δ : ℝ) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => compactHeatDensity μ δ q.1 q.2)
      scalarPositiveTime := by
  apply DiffusionLower.contDiffOn_integral_of_compact_carrier isOpen_scalarPositiveTime
    isCompact_Icc (mem_ae_iff.1 hCar)
    (fun q y => gaussianPDFReal (Real.sqrt δ*y) (Real.toNNReal q.1) q.2)
  let t := fun q : (ℝ × ℝ) × ℝ => q.1.1
  let D := fun q : (ℝ × ℝ) × ℝ => q.1.2 - Real.sqrt δ*q.2
  have htd : ContDiff ℝ ∞ t := contDiff_fst.comp contDiff_fst
  have hDd : ContDiff ℝ ∞ D := by
    unfold D
    fun_prop
  have hd1' : ContDiff ℝ ∞ (fun q => 2*Real.pi*t q) := by fun_prop
  have hd2' : ContDiff ℝ ∞ (fun q => 2*t q) := by fun_prop
  intro q hq
  have hq0 : 0 < t q := hq.1
  have hd1 := (hd1'.contDiffAt.sqrt
    (mul_pos (by positivity) hq0).ne').inv
    (Real.sqrt_pos.mpr (mul_pos (by positivity) hq0)).ne'
  have hd2 := ((((hDd.contDiffAt.pow 2).neg).div hd2'.contDiffAt
      (mul_ne_zero (by norm_num) hq0.ne')).exp)
  refine (hd1.mul hd2).contDiffWithinAt.congr ?_ ?_
  · intro q hq
    have hq0 : 0 < t q := hq.1
    simp only [gaussianPDFReal, t, D, Real.coe_toNNReal _ hq0.le, Pi.inv_apply, Pi.div_apply]
  · simp only [gaussianPDFReal, t, D, Real.coe_toNNReal _ hq0.le, Pi.inv_apply, Pi.div_apply]

/-- The exact scalar score, not just its separate x- and t-regularity,
is jointly smooth. Positivity is proved for each of our actual mixtures. -/
theorem compact_heat_score_joint_smooth (μ : Measure ℝ) [IsFiniteMeasure μ]
    {R : ℝ} (hCar : ∀ᵐ y ∂μ, y ∈ Icc (0:ℝ) R) (δ : ℝ)
    (hPos : ∀ t > 0, ∀ x, 0 < compactHeatDensity μ δ t x) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ =>
      deriv (fun x => Real.log (compactHeatDensity μ δ q.1 x)) q.2) scalarPositiveTime := by
  let U := scalarPositiveTime
  let f := fun q : ℝ × ℝ => Real.log (compactHeatDensity μ δ q.1 q.2)
  have hU : IsOpen U := isOpen_scalarPositiveTime
  have hf : ContDiffOn ℝ ∞ f U :=
    (compact_heat_density_joint_smooth μ hCar δ).log (fun q hq => (hPos _ hq _).ne')
  let v : ℝ × ℝ := (0,1)
  have hF : ContDiffOn ℝ ∞
      (fun q => fderivWithin ℝ f U q v) U :=
    (hf.fderivWithin hU.uniqueDiffOn (by simp)).clm_apply contDiffOn_const
  apply hF.congr
  intro q hq
  have hDF : DifferentiableAt ℝ f q :=
    ((hf.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp))
  rw [fderivWithin_eq_fderiv (hU.uniqueDiffOn q hq) hDF]
  have hline : HasDerivAt (fun x => (q.1,x)) v q.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  exact (hDF.hasFDerivAt.comp_hasDerivAt_of_eq q.2 hline (by cases q; rfl)).deriv

end DiffusionLower.Revision20261203
