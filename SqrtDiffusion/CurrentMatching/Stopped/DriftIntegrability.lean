import SqrtDiffusion.CurrentMatching.Stopped.MeanEnergy
import SqrtDiffusion.Diffusion.ReverseDriftRegularity

/-! Ordinary space-time integrability in the displayed Fokker–Planck argument,
derived from the actual channel second moments. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.CurrentMatching.Stopped
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

private theorem integral_norm_le_one_add_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → E} (hv : MemLp v 2 μ) :
    (∫ x,‖v x‖ ∂μ)≤1+∫ x,‖v x‖^2 ∂μ := by
  calc
    _ ≤ ∫ x,1+‖v x‖^2 ∂μ :=
      integral_mono (hv.integrable (by norm_num)).norm
        ((integrable_const 1).add hv.integrable_norm_pow')
        (fun x => by nlinarith [sq_nonneg (‖v x‖-1)])
    _ = _ := by rw [integral_add (integrable_const 1) hv.integrable_norm_pow']; simp

theorem memLp_reverseDrift_output (hp : MemLp id 2 prior) (eta u : ℝ) :
    MemLp (reverseDrift prior eta u) 2 (outputLaw prior u) :=
  ((memLp_posteriorMean_output prior hp u).const_smul (1+eta)).sub
    ((memLp_channelOutput_two prior hp u).const_smul eta)

theorem measurable_integral_reverseDrift_norm (hp : MemLp id 2 prior) (eta : ℝ) :
    Measurable (fun u => ∫ z,‖reverseDrift prior eta u z‖ ∂outputLaw prior u) := by
  have hparam : Measurable (fun p : ℝ × (E × E) => (p.1,Real.exp p.1 • p.2.1+p.2.2)):=
    measurable_fst.prodMk ((measurable_fst.exp.smul measurable_snd.fst).add measurable_snd.snd)
  have hm : Measurable (fun p : ℝ × (E × E) =>
      ‖reverseDrift prior eta p.1 (Real.exp p.1 • p.2.1+p.2.2)‖):=
    ((measurable_reverseDrift_joint prior hp eta).comp hparam).norm
  have H:=hm.stronglyMeasurable.integral_prod_right' (ν:=prior.prod (stdGaussian E))
  have he : (fun u => ∫ z,‖reverseDrift prior eta u z‖ ∂outputLaw prior u)=
      fun u => ∫ p : E × E,‖reverseDrift prior eta u (Real.exp u • p.1+p.2)‖ ∂prior.prod (stdGaussian E) := by
    funext u
    rw [outputLaw,scaledOutput,integral_map (by fun_prop) (by
      exact ((measurable_reverseDrift_joint prior hp eta).comp (measurable_const.prodMk measurable_id)).norm.aestronglyMeasurable)]
  rw [he]
  exact H.measurable

theorem integral_reverseDrift_norm_le (hp : MemLp id 2 prior) (eta u : ℝ) :
    (∫ z,‖reverseDrift prior eta u z‖ ∂outputLaw prior u)≤
      |1+eta| *(1+Real.exp (2*u)*(∫ x,‖x‖^2 ∂prior))+
      |eta| *(1+Real.exp (2*u)*(∫ x,‖x‖^2 ∂prior)+(Fintype.card ι:ℝ)) := by
  have hm:=memLp_posteriorMean_output prior hp u
  have hx:=memLp_channelOutput_two prior hp u
  have hmI:= (hm.integrable (by norm_num)).norm
  have hxI : Integrable (fun z : E => ‖z‖) (outputLaw prior u):=
    (hx.integrable (by norm_num)).norm
  have hBound : Integrable (fun z : E => |1+eta| *‖posteriorMean prior u z‖+|eta| *‖z‖) (outputLaw prior u):=
    (hmI.const_mul _).add (hxI.const_mul _)
  calc
    _ ≤ ∫ z,|1+eta| *‖posteriorMean prior u z‖+|eta| *‖z‖ ∂outputLaw prior u := by
      apply integral_mono ((memLp_reverseDrift_output prior hp eta u).integrable (by norm_num)).norm
        hBound
      intro z
      change ‖(1+eta) • posteriorMean prior u z-eta • z‖≤_
      calc
        _ ≤ ‖(1+eta) • posteriorMean prior u z‖+‖eta • z‖:=norm_sub_le _ _
        _ = _ := by rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    _ = |1+eta| *(∫ z,‖posteriorMean prior u z‖ ∂outputLaw prior u)+
        |eta| *(∫ z,‖z‖ ∂outputLaw prior u) := by
      rw [integral_add (f:=fun z : E => |1+eta| *‖posteriorMean prior u z‖)
        (g:=fun z : E => |eta| *‖z‖) (hmI.const_mul _) (hxI.const_mul _),integral_const_mul,integral_const_mul]
    _ ≤ |1+eta| *(1+∫ z,‖posteriorMean prior u z‖^2 ∂outputLaw prior u)+
        |eta| *(1+∫ z,‖z‖^2 ∂outputLaw prior u) := by
      exact add_le_add (mul_le_mul_of_nonneg_left (integral_norm_le_one_add_sq hm) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (integral_norm_le_one_add_sq hx) (abs_nonneg _))
    _ ≤ _ := by
      rw [integral_output_norm_sq prior hp u]
      have H:=mul_le_mul_of_nonneg_left
        (add_le_add_left (integral_posteriorMean_norm_sq_le prior hp u) 1) (abs_nonneg (1+eta))
      linarith

theorem intervalIntegrable_reverseDrift_norm (hp : MemLp id 2 prior) (eta : ℝ)
    {a b : ℝ} (hab : a≤b) :
    IntervalIntegrable (fun u => ∫ z,‖reverseDrift prior eta u z‖ ∂outputLaw prior u) volume a b := by
  let C:=|1+eta| *(1+Real.exp (2*b)*(∫ x,‖x‖^2 ∂prior))+
    |eta| *(1+Real.exp (2*b)*(∫ x,‖x‖^2 ∂prior)+(Fintype.card ι:ℝ))
  apply (intervalIntegrable_const (c:=C)).mono_fun'
    (measurable_integral_reverseDrift_norm prior hp eta).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
  rw [uIoc_of_le hab] at hu
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  apply (integral_reverseDrift_norm_le prior hp eta u).trans
  dsimp [C]
  have hM : 0≤∫ x,‖x‖^2 ∂prior:=integral_nonneg (fun _ => sq_nonneg _)
  gcongr
  all_goals linarith [hu.2]

theorem intervalIntegrable_reverseDrift_norm_add_eta (hp : MemLp id 2 prior) (eta : ℝ)
    {a b : ℝ} (hab : a≤b) :
    IntervalIntegrable (fun u => ∫ z,‖reverseDrift prior eta u z‖+eta ∂outputLaw prior u) volume a b := by
  have he : (fun u => ∫ z,‖reverseDrift prior eta u z‖+eta ∂outputLaw prior u)=
      fun u => (∫ z,‖reverseDrift prior eta u z‖ ∂outputLaw prior u)+eta := by
    funext u
    rw [integral_add ((memLp_reverseDrift_output prior hp eta u).integrable (by norm_num)).norm (integrable_const eta)]
    simp
  rw [he]
  exact (intervalIntegrable_reverseDrift_norm prior hp eta hab).add intervalIntegrable_const

end SqrtDiffusion.CurrentMatching.Stopped
