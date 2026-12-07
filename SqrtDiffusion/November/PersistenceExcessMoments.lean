import SqrtDiffusion.November.PersistenceBadSnapshot
import SqrtDiffusion.November.PersistenceCrossedMeans
open MeasureTheory ProbabilityTheory Real Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- A one-sided excess of measures controls the mean without the reverse
likelihood ratio. The square is tested after translating by either sign of t. -/
theorem persistence_mean_from_excess {Ω : Type*} [MeasurableSpace Ω]
    (μ ν ξ : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsFiniteMeasure ξ]
    {c : ℝ} (hc : 0≤c) (dom : ν≤ENNReal.ofReal c • μ+ξ) (A : Ω→ℝ)
    (hμ : MemLp A 2 μ) (hξ : MemLp A 2 ξ) (center : ∫ x,A x ∂μ=0) (t : ℝ) (ht : 0≤t) :
    2*t*|∫ x,A x ∂ν|≤ c*(∫ x,(A x)^2 ∂μ)+2*(∫ x,(A x)^2 ∂ξ)+
      (c-1+2*ξ.real univ)*t^2 := by
  let κ := ENNReal.ofReal c • μ+ξ
  have ia : Integrable A κ := ((hμ.integrable (by norm_num)).smul_measure ENNReal.ofReal_ne_top).add_measure (hξ.integrable (by norm_num))
  have isq : Integrable (fun x => (A x)^2) κ := (hμ.integrable_sq.smul_measure ENNReal.ofReal_ne_top).add_measure hξ.integrable_sq
  have hν : MemLp A 2 ν := (memLp_two_iff_integrable_sq (ia.mono_measure dom).aestronglyMeasurable).mpr (isq.mono_measure dom)
  have test (b : ℝ) : 2*b*(∫ x,A x ∂ν)≤c*(∫ x,(A x)^2 ∂μ)+2*(∫ x,(A x)^2 ∂ξ)+(c-1+2*ξ.real univ)*b^2 := by
    let G := fun x => (A x)^2+2*b*A x+b^2
    have ig (r : Measure Ω) [IsFiniteMeasure r] (hr : MemLp A 2 r) : Integrable G r :=
      (hr.integrable_sq.add ((hr.integrable (by norm_num)).const_mul _)).add (integrable_const _)
    have calcG (r : Measure Ω) [IsFiniteMeasure r] (hr : MemLp A 2 r) :
        (∫ x,G x ∂r)=(∫ x,(A x)^2 ∂r)+2*b*(∫ x,A x ∂r)+r.real univ*b^2 := by
      dsimp only [G]
      rw [integral_add (show Integrable (fun x => (A x)^2+2*b*A x) r from hr.integrable_sq.add ((hr.integrable (by norm_num)).const_mul _)) (integrable_const (b^2)),
        integral_add hr.integrable_sq ((hr.integrable (by norm_num)).const_mul _),integral_const_mul,integral_const,smul_eq_mul]
    have cmp := integral_mono_measure dom (f:=G) (ae_of_all _ fun x => by dsimp [G];nlinarith only [sq_nonneg (A x+b)])
      (((ig μ hμ).smul_measure ENNReal.ofReal_ne_top).add_measure (ig ξ hξ))
    rw [integral_add_measure ((ig μ hμ).smul_measure ENNReal.ofReal_ne_top) (ig ξ hξ),integral_smul_measure,
      ENNReal.toReal_ofReal hc,smul_eq_mul,calcG μ hμ,calcG ν hν,center,probReal_univ,probReal_univ] at cmp
    have err : (∫ x,G x ∂ξ)≤2*(∫ x,(A x)^2 ∂ξ)+2*b^2*ξ.real univ := by
      have cmp' := integral_mono (ig ξ hξ) ((hξ.integrable_sq.const_mul 2).add (integrable_const (2*b^2))) (fun x => by
        dsimp only [G,Pi.add_apply];nlinarith only [sq_nonneg (A x-b)])
      simp only [Pi.add_apply] at cmp'
      rw [integral_add (hξ.integrable_sq.const_mul 2) (integrable_const (2*b^2)),integral_const_mul,integral_const,smul_eq_mul] at cmp'
      linarith only [cmp']
    nlinarith only [cmp,err,integral_nonneg (μ:=ν) (f:=fun x => (A x)^2) (fun x => sq_nonneg (A x))]
  rw [←abs_of_nonneg (show 0≤2*t by positivity),←abs_mul,abs_le]
  constructor
  · nlinarith only [test (-t)]
  · exact test t

/-- Frobenius contraction under positive excess. The initial term retains
the tensor norm; only the excess is charged in trace norm. -/
theorem persistence_tensor_from_excess {Ω : Type*} [MeasurableSpace Ω]
    (μ ν ξ : Measure Ω) {c : ℝ} (hc : 0≤c) (dom : ν≤ENNReal.ofReal c • μ+ξ) (U : Ω→E)
    (iμ : Integrable (fun x => persistenceOuter (U x)) μ) (iξ : Integrable (fun x => persistenceOuter (U x)) ξ) :
    ‖∫ x,persistenceOuter (U x) ∂ν‖≤c*‖∫ x,persistenceOuter (U x) ∂μ‖+∫ x,‖U x‖^2 ∂ξ := by
  let T := fun x => persistenceOuter (U x)
  let m := ∫ x,T x ∂ν
  have both := (iμ.smul_measure (c:=ENNReal.ofReal c) ENNReal.ofReal_ne_top).add_measure iξ
  have iν := both.mono_measure dom
  have pos x : 0≤⟪m,T x⟫_ℝ := by
    rw [real_inner_comm];dsimp only [m];rw [←integral_inner (𝕜:=ℝ) iν]
    exact integral_nonneg fun y => (persistence_outer_inner (U x) (U y)).symm ▸ sq_nonneg _
  have d := integral_mono_measure dom (ae_of_all _ pos) (both.const_inner (𝕜:=ℝ) m)
  rw [integral_inner iν,integral_add_measure ((iμ.const_inner (𝕜:=ℝ) m).smul_measure ENNReal.ofReal_ne_top)
    (iξ.const_inner (𝕜:=ℝ) m),integral_smul_measure,ENNReal.toReal_ofReal hc,smul_eq_mul,integral_inner iμ,integral_inner iξ] at d
  change ⟪m,m⟫_ℝ≤c*⟪m,∫ x,T x ∂μ⟫_ℝ+⟪m,∫ x,T x ∂ξ⟫_ℝ at d
  rw [real_inner_self_eq_norm_sq] at d
  have e : ‖∫ x,T x ∂ξ‖≤∫ x,‖U x‖^2 ∂ξ := by simpa only [T,persistence_outer_norm] using norm_integral_le_integral_norm (μ:=ξ) T
  have hi := d.trans (add_le_add (mul_le_mul_of_nonneg_left (real_inner_le_norm m _) hc)
    ((real_inner_le_norm m _).trans (mul_le_mul_of_nonneg_left e (norm_nonneg m))))
  by_cases h : 0<‖m‖
  · apply (le_of_mul_le_mul_left (a:=‖m‖) _ h)
    change ‖m‖*‖m‖≤‖m‖*(c*‖∫ x,T x ∂μ‖+_)
    nlinarith only [hi]
  · change ‖m‖≤_
    exact (le_of_not_gt h).trans (add_nonneg (mul_nonneg hc (norm_nonneg _)) (integral_nonneg fun x => sq_nonneg ‖U x‖))
end SqrtDiffusion.November
