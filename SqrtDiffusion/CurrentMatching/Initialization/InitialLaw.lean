import SqrtDiffusion.Algorithm.Execution.InitializationEntropy
import SqrtDiffusion.Algorithm.Execution.InitializationTransfer
import SqrtDiffusion.Algorithm.DigestionNativeInitial

/-! The actual source start time gives its printed KL and Hellinger
initialization budgets, from the source finite second-moment assumption. -/
noncomputable section
namespace SqrtDiffusion.CurrentMatching.Initialization
open MeasureTheory ProbabilityTheory InformationTheory
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.Algorithm.Execution
open scoped ENNReal
variable {d : ℕ} (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior]

theorem initial_kl (p : Parameters) (hd : 1≤d) (hε : 0<p.epsilon)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal (d:ℝ)) :
    klDiv (SqrtDiffusion.Channel.outputLaw prior (p.config d).a)
      (stdGaussian (EuclideanSpace ℝ (Fin d)))≤ENNReal.ofReal (p.epsilon^2/8) := by
  have hd0 : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
  have hI : Integrable (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖^2) prior :=
    (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      (.of_forall fun x => sq_nonneg ‖x‖)).mp (ne_of_lt (hm.trans_lt ENNReal.ofReal_lt_top))
  have hMem : MemLp id 2 prior := (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr hI
  have hOrd : (∫ x,‖x‖^2 ∂prior)≤(d:ℝ) := by
    apply (ENNReal.ofReal_le_ofReal_iff hd0.le).mp
    rw [ofReal_integral_eq_lintegral_ofReal hI (.of_forall fun x => sq_nonneg ‖x‖)]
    exact hm
  have hT : 0<4*(d:ℝ)/p.epsilon^2 := by positivity
  have he : (Real.exp (p.config d).a)^2=p.epsilon^2/(4*(d:ℝ)) := by
    change (Real.exp (-Real.log (4*(d:ℝ)/p.epsilon^2)/2))^2=_
    rw [pow_two,← Real.exp_add,
      show -Real.log (4*(d:ℝ)/p.epsilon^2)/2+
        (-Real.log (4*(d:ℝ)/p.epsilon^2)/2)=-Real.log (4*(d:ℝ)/p.epsilon^2) by ring,
      Real.exp_neg,Real.exp_log hT,inv_div]
  apply (klDiv_outputLaw_initialization_le prior hMem (p.config d).a).trans
  apply ENNReal.ofReal_le_ofReal
  rw [he]
  calc
    _ ≤ (p.epsilon^2/(4*(d:ℝ))/2)*(d:ℝ) :=
      mul_le_mul_of_nonneg_left hOrd (by positivity)
    _ = _ := by field_simp; ring

theorem initial_distances (p : Parameters) (hd : 1≤d) (hε : 0<p.epsilon)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal (d:ℝ)) :
    klDiv (SqrtDiffusion.Channel.outputLaw prior (p.config d).a)
      (stdGaussian (EuclideanSpace ℝ (Fin d)))≠∞ ∧
    Real.sqrt (squaredHellinger (SqrtDiffusion.Channel.outputLaw prior (p.config d).a)
      (stdGaussian (EuclideanSpace ℝ (Fin d))))≤p.epsilon/Real.sqrt 8 := by
  have H := initialization_distance_bounds _ _ (p.epsilon^2/8) (by positivity)
    (initial_kl prior p hd hε hm)
  refine ⟨H.1,?_⟩
  have hRoot : Real.sqrt (p.epsilon^2/8)=p.epsilon/Real.sqrt 8 := by
    rw [Real.sqrt_div (sq_nonneg _),Real.sqrt_sq hε.le]
  exact (Real.sqrt_le_sqrt H.2.1).trans_eq hRoot

end SqrtDiffusion.CurrentMatching.Initialization
