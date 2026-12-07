import SqrtDiffusion.November.CorrectedDriverFiniteLaw
import Mathlib.MeasureTheory.Measure.Real

set_option warningAsError true
set_option maxHeartbeats 1000000
open MeasureTheory ProbabilityTheory Real Set Filter
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal Topology
noncomputable section
namespace SqrtDiffusion.November.CorrectedDriver
variable {ι : Type*} [Fintype ι] {a b : ℝ}
local notation "E" => EuclideanSpace ℝ ι
variable (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]

def loss (l : ℝ) : ℝ := max 0 (1-exp (-l))

private theorem loss_mem (l : ℝ) : loss l∈Icc 0 1 := ⟨le_max_left ..,max_le (by norm_num) (by linarith [exp_pos (-l)])⟩

private theorem loss_continuous : Continuous loss := continuous_const.max (continuous_const.sub (continuous_exp.comp (continuous_id.neg : Continuous (fun x : ℝ => -x))))

private theorem overlap_bound {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (l : X→ℝ) (ml : Measurable l)
    (idν : ν=μ.withDensity (fun x => ENNReal.ofReal (exp (-l x)))) (S : Set X) (mS : MeasurableSet S) :
    |μ.real S-ν.real S|≤∫ x, loss (l x) ∂μ := by
  let d := fun x => ENNReal.ofReal (exp (-l x))
  let e := fun x => ENNReal.ofReal (loss (l x))
  have me : Measurable e := (loss_continuous.measurable.comp ml).ennreal_ofReal
  have hb : (1 : X→ℝ≥0∞)≤ᵐ[μ] d+e := ae_of_all _ fun x => by
    change 1≤ENNReal.ofReal (exp (-(l x)))+ENNReal.ofReal (loss (l x))
    rw [←ENNReal.ofReal_add (exp_pos _).le (loss_mem _).1,←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by dsimp [loss];linarith [le_max_right 0 (1-exp (-l x))])
  have le := withDensity_mono hb
  rw [withDensity_one,withDensity_add_right _ me,←idν] at le
  let I := ∫ x,loss (l x) ∂μ
  have int : Integrable (fun x => loss (l x)) μ :=
    (integrable_const (μ:=μ) (1:ℝ)).mono' ((loss_continuous.measurable.comp ml).aestronglyMeasurable)
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (loss_mem _).1];exact (loss_mem _).2)
  have mass : μ.withDensity e univ=ENNReal.ofReal I := by
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact (ofReal_integral_eq_lintegral_ofReal int (ae_of_all _ fun x => (loss_mem _).1)).symm
  have hI : 0≤I := integral_nonneg (fun x => (loss_mem (l x)).1)
  have one (A : Set X) : μ.real A≤ν.real A+I := by
    have aux : μ A≤ν A+ENNReal.ofReal I := (le A).trans
      (by rw [Measure.add_apply];exact add_le_add le_rfl ((measure_mono (subset_univ A)).trans_eq mass))
    have toR := (ENNReal.toReal_le_toReal (measure_ne_top _ _) (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,ENNReal.ofReal_ne_top⟩)).mpr aux
    rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hI] at toR
    exact toR
  have aS := one S
  have bS := one Sᶜ
  rw [probReal_compl_eq_one_sub mS,probReal_compl_eq_one_sub mS] at bS
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Uniform measurable-event comparison, even when the full nodal event
changes with n. The rate-free limit suffices for identifying path laws. -/
theorem nodal_event_gap_tendsto {D η : ℝ} (hD : 0≤D)
    (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D) (ep : 0<η) (hab : a<b)
    (A : (n : ℕ) → Set (Fin (2^n+1)→E)) (ma : ∀ n, MeasurableSet (A n)) :
    let Pf := (outputLaw π₀ a).prod (vectorPathLaw hab.le ι)
    let Pb := (outputLaw π₀ b).prod (vectorPathLaw hab.le ι)
    Tendsto (fun n => |(Pf.map (forwardNodes π₀ η hab.le n)).real (A n)-
      (Pb.map (reversedNodes π₀ η hab.le n)).real (A n)|) atTop (𝓝 0) := by
  intro Pf Pb
  have h₂ := memLp_prior_of_nn_moment π₀ hm
  let X := forwardNodes π₀ η hab.le
  let Y := reversedNodes π₀ η hab.le
  let l := logQuotient π₀ η hab.le
  have mX := forwardNodes_measurable π₀ h₂ η hab.le
  have ml := logQuotient_measurable π₀ h₂ η hab.le
  let F := fun n w => loss (l n (X n w))
  have mF n : Measurable (F n) := loss_continuous.measurable.comp ((ml n).comp (mX n))
  have cF : ∀ᵐ w ∂Pf,Tendsto (fun n => F n w) atTop (𝓝 0) := by
    filter_upwards [logQuotient_forward_ae π₀ hD hm ep hab] with w hw
    have t := (loss_continuous.tendsto (0:ℝ)).comp hw
    rw [show loss 0=0 by simp [loss]] at t
    exact t
  have lim := tendsto_integral_of_dominated_convergence (μ:=Pf) (F:=F) (f:=fun _ => (0:ℝ))
    (fun _ => (1:ℝ)) (fun n => (mF n).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ fun w => by rw [Real.norm_eq_abs,abs_of_nonneg (loss_mem _).1];exact (loss_mem _).2) cF
  rw [integral_zero] at lim
  apply squeeze_zero (fun n => abs_nonneg _) _ lim
  intro n
  have bound := overlap_bound (Pf.map (X n)) (Pb.map (Y n)) (l n) (ml n) (reversedNodes_law π₀ h₂ ep hab n) (A n) (ma n)
  have trans : (∫ x,loss (l n x) ∂Pf.map (X n)) = ∫ w,F n w ∂Pf :=
    integral_map (μ:=Pf) (φ:=X n) (f:=fun x => loss (l n x)) (mX n).aemeasurable
      (loss_continuous.measurable.comp (ml n)).aestronglyMeasurable
  exact bound.trans_eq trans

end SqrtDiffusion.November.CorrectedDriver
