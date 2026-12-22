import DiffusionLower.Revision20261203.PreprocessingSineCalibratedEndpoint
import DiffusionLower.Revision20261203.PreprocessingSineApproxFinalLip
import DiffusionLower.Revision20261203.PreprocessingSineTrueLip
import DiffusionLower.Revision20261203.PreprocessingSineTrueSmooth
import DiffusionLower.Revision20261203.PreprocessingSinePhysicalMetrics
import DiffusionLower.Model.RevisedPromises

/-! The physical grid witnesses satisfy the original admissibility,
the stronger all-positive-time pointwise guarantee, joint smoothness
of both scores, and absolute spatial C/t. -/
open MeasureTheory ProbabilityTheory Set Real SqrtDiffusion
open scoped ENNReal NNReal ContDiff

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1600000

variable {r : ℕ} {η δ : ℝ}

theorem sinePaper_width_bound (r : ℕ) (hη : 0<η) (hη1 : η≤1) :
    ((r:ℝ)*sineAbsCutoffLip/sinePaperH r)*sqrt (2*sinePaperT r η)≤1 := by
  have H := sine_abs_scale_numeric r hη hη1 sineAbsCutoffLip_spec.1
  dsimp only at H
  obtain ⟨_,hh,hT,_,_,hLo,_,_,_,_,hEarly,_⟩ := H
  let M := (r:ℝ)*sineAbsCutoffLip/sinePaperH r
  let T := sinePaperT r η
  have hM : 0≤M := div_nonneg (mul_nonneg (Nat.cast_nonneg _) sineAbsCutoffLip_spec.1) hh.le
  have hSmall : 2*M*sqrt T≤1 := by
    have hA : 0≤4*(r:ℝ)*exp (-(sinePaperH r)^2/(2*T)) := by positivity
    have hB : 0≤2*(r:ℝ)*exp (-(sinePaperH r)^2/(8*T)) := by positivity
    have hC : 0≤2*sineAbsLo η+exp (-(sineAbsHi η)^2/16) := by positivity
    change 2*M*sqrt T+4*(r:ℝ)*exp (-(sinePaperH r)^2/(2*T))+
      2*(r:ℝ)*exp (-(sinePaperH r)^2/(8*T))+(2*sineAbsLo η+exp (-(sineAbsHi η)^2/16))≤η at hEarly
    linarith only [hEarly,hη1,hA,hB,hC]
  have hT0 : 0<T := hT
  have hS : sqrt (2*T)≤2*sqrt T := (sq_le_sq₀ (sqrt_nonneg _) (by positivity)).1 (by
    rw [sq_sqrt (by positivity : 0≤2*T),mul_pow,sq_sqrt hT0.le]
    linarith only [hT0])
  exact (mul_le_mul_of_nonneg_left hS hM).trans (by nlinarith only [hSmall])

def sinePaperPrior (X : SineBooks r (sinePaperK r η δ)) : Measure (Euc (r+1)) :=
  physicalSinePrior (sinePaperH r) (fun j => (X j).1)
    (fun j => sinePaperM r η*sinePaperB r η^((X j).2:ℕ))

def sinePaperField (X : SineBooks r (sinePaperK r η δ)) : Field (r+1) :=
  sinePhysicalField (sinePaperH r) (sinePaperT r η) (sineAbsLo η) (sineAbsHi η)
    (sinePaperM r η) (sinePaperB r η) X

theorem sinePaperH_pos (r : ℕ) : 0<sinePaperH r := by
  unfold sinePaperH sineAbsMask
  positivity

def sinePaperInput (hδ : 0<δ) (hη : 0<η) (hη1 : η≤1)
    (X : SineBooks r (sinePaperK r η δ)) : Input (r+1) (r+1:ℕ) δ η := by
  let P := sinePaperPrior X
  let S := sinePaperField X
  let hh := sinePaperH_pos r
  let sgn := fun j : Orthant r => (X j).1
  let w := fun j : Orthant r => sinePaperM r η*sinePaperB r η^((X j).2:ℕ)
  let _ : IsProbabilityMeasure P := physicalSinePrior_probability hh sgn w
  refine ⟨P,S,⟨inferInstance,?_,?_⟩,⟨?_,?_⟩⟩
  · have H : (∫ x : Euc (r+1), ‖x‖^2 ∂P)=(r+1:ℕ) :=
      physicalSinePrior_actual_second_moment hh sgn w
    have HInt : Integrable (fun x : Euc (r+1) => ‖x‖^2) P :=
      (physicalSinePrior_memLp hh sgn w).norm.integrable_sq
    rw [← ofReal_integral_eq_lintegral_ofReal HInt
      (Filter.Eventually.of_forall fun _ => sq_nonneg _),H,ENNReal.ofReal_natCast]
  · exact SqrtDiffusion.Channel.intrinsicDimension_le_dimension (by omega : 1≤r+1) δ _
  · have H := sinePhysicalField_joint_measurable (r:=r) (k:=sinePaperK r η δ)
      (sinePaperH r) (sinePaperT r η) (sineAbsLo η) (sineAbsHi η) (sinePaperM r η) (sinePaperB r η)
    exact H.comp (measurable_const.prodMk measurable_id)
  · intro t ht
    have ht0 := hδ.trans_le ht
    let _ := isProbabilityMeasure_smoothed P t
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal (η^2) ∂smoothed P t := by
        apply lintegral_mono
        intro x
        change ENNReal.ofReal t*ENNReal.ofReal (‖S t x-exactScore P t x‖^2)≤ENNReal.ofReal (η^2)
        rw [← ENNReal.ofReal_mul ht0.le]
        apply ENNReal.ofReal_le_ofReal
        have H := pow_le_pow_left₀ (by positivity : 0≤sqrt t*‖S t x-exactScore P t x‖)
          (sinePaper_true_score_calibrated hη hη1 X ht0 x) 2
        rw [mul_pow,sq_sqrt ht0.le] at H
        exact H
      _ = _ := by rw [lintegral_const,measure_univ,mul_one]

theorem sinePaper_admitted_joint_pointwise_and_spatial
    (hδ : 0<δ) (hη : 0<η) (hη1 : η≤1) (X : SineBooks r (sinePaperK r η δ)) :
    let I := sinePaperInput hδ hη hη1 X
    I∈revisedPointwiseClass (r+1) (r+1:ℕ) δ η ∧
    IsSmoothField (r+1) I.field ∧ IsSmoothField (r+1) (exactScore I.prior) ∧
    (∀ t>0, ∀ y z, ‖I.field t y-I.field t z‖≤(45/t)*‖y-z‖) ∧
    (∀ t>0, ∀ y z, ‖exactScore I.prior t y-exactScore I.prior t z‖≤(4/t)*‖y-z‖) := by
  intro I
  let hh := sinePaperH_pos r
  let sgn := fun j : Orthant r => (X j).1
  let w := fun j : Orthant r => sinePaperM r η*sinePaperB r η^((X j).2:ℕ)
  have H := sine_abs_scale_numeric r hη hη1 sineAbsCutoffLip_spec.1
  dsimp only at H
  obtain ⟨_,_,hT,_,hM,_,_,hB,_,_,_,_⟩ := H
  have hB' := hB.trans_le (sinePaperB_ge_primitive r hη hη1)
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro t ht y
    exact sinePaper_true_score_calibrated hη hη1 X (hδ.trans_le ht) y
  · exact sinePhysicalField_joint_smooth hh _ _ _ _ _ X
  · exact sine_exactPhysicalScore_joint_smooth hh sgn w
  · intro t ht y z
    exact sinePhysicalField_spatial_uniform hh ht hT sineAbsCutoffLip_spec.1
      (zero_le_one.trans hM) (zero_lt_one.trans hB').le (sinePaper_width_bound r hη hη1)
      sineAbsCutoffLip_spec.2 _ _ X y z
  · intro t ht y z
    exact sine_exactPhysicalScore_spatial_uniform hh ht sgn w y z

end
end DiffusionLower.Revision20261203
