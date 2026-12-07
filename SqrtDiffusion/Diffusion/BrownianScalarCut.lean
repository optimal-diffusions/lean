import SqrtDiffusion.Diffusion.BrownianRestriction
import SqrtDiffusion.Diffusion.ContinuousPathIndependence
import Mathlib.Probability.Independence.CharacteristicFunction

/-! # Deterministic-cut factorization of the complete scalar paths -/
noncomputable section
namespace SqrtDiffusion.Diffusion.Brownian
open MeasureTheory ProbabilityTheory Set

variable {a b c : ℝ} (hac : a ≤ c) (hcb : c ≤ b)

def pastPath (w : ScalarPath a b) : ScalarPath a c := forcingRestriction le_rfl hcb w

def futurePath (w : ScalarPath a b) : ScalarPath c b :=
  centeredRestriction hac le_rfl hcb w

theorem measurable_pastPath : Measurable (pastPath (a := a) hcb) :=
  measurable_forcingRestriction le_rfl hcb

theorem measurable_futurePath : Measurable (futurePath hac hcb) :=
  measurable_centeredRestriction hac le_rfl hcb

theorem scalarPathLaw_past :
    (scalarPathLaw (hac.trans hcb)).map (pastPath (a := a) hcb) = scalarPathLaw hac := by
  rw [← scalarPathLaw_centeredRestriction (a := a) le_rfl hcb hac (hac.trans hcb)]
  apply Measure.map_congr
  filter_upwards [scalarPathLaw_initial (hac.trans hcb)] with w hw
  ext t
  simp only [pastPath,forcingRestriction_apply,centeredRestriction_apply,hw,sub_zero]

theorem scalarPathLaw_future :
    (scalarPathLaw (hac.trans hcb)).map (futurePath hac hcb) = scalarPathLaw hcb :=
  scalarPathLaw_centeredRestriction hac le_rfl hcb (hac.trans hcb)

theorem cut_isGaussianProcess :
    IsGaussianProcess (Sum.elim (fun s (w : ScalarPath a b) => pastPath (a := a) hcb w s)
      (fun t w => futurePath hac hcb w t)) (scalarPathLaw (hac.trans hcb)) := by
  classical
  apply (scalar_isGaussianProcess (hac.trans hcb)).of_isGaussianProcess
  intro q
  cases q with
  | inl s =>
    let u : Icc a b := ⟨s.val,s.property.1,s.property.2.trans hcb⟩
    refine ⟨{u},ContinuousLinearMap.proj ⟨u,by simp⟩,?_⟩
    intro w
    rfl
  | inr t =>
    let u : Icc a b := ⟨t.val,hac.trans t.property.1,t.property.2⟩
    let v : Icc a b := ⟨c,hac,hcb⟩
    refine ⟨{u,v},ContinuousLinearMap.proj ⟨u,by simp⟩ -
      ContinuousLinearMap.proj ⟨v,by simp⟩,?_⟩
    intro w
    rfl

theorem cut_covariance_zero (s : Icc a c) (t : Icc c b) :
    cov[fun w : ScalarPath a b => pastPath (a := a) hcb w s,
      fun w => futurePath hac hcb w t;scalarPathLaw (hac.trans hcb)] = 0 := by
  change cov[fun w : ScalarPath a b => w ⟨s.val,s.property.1,s.property.2.trans hcb⟩,
    fun w => w ⟨t.val,hac.trans t.property.1,t.property.2⟩-w ⟨c,hac,hcb⟩;
    scalarPathLaw (hac.trans hcb)] = 0
  rw [covariance_fun_sub_right (scalar_eval_hasGaussianLaw _ _).memLp_two
    (scalar_eval_hasGaussianLaw _ _).memLp_two (scalar_eval_hasGaussianLaw _ _).memLp_two,
    scalar_eval_covariance,scalar_eval_covariance]
  rw [min_eq_left (sub_le_sub_right (s.property.2.trans t.property.1) a),
    min_eq_left (sub_le_sub_right s.property.2 a),sub_self]

theorem past_future_independent :
    IndepFun (pastPath (a := a) hcb) (futurePath hac hcb) (scalarPathLaw (hac.trans hcb)) := by
  apply indepFun_continuousPaths
  exact (cut_isGaussianProcess hac hcb).indepFun_of_covariance_eq_zero
    (fun s => ((ContinuousMap.measurable_eval s).comp (measurable_pastPath hcb)).aemeasurable)
    (fun t => ((ContinuousMap.measurable_eval t).comp (measurable_futurePath hac hcb)).aemeasurable)
    (cut_covariance_zero hac hcb)

theorem scalarPathLaw_cut :
    (scalarPathLaw (hac.trans hcb)).map
      (fun w => (pastPath (a := a) hcb w,futurePath hac hcb w)) =
      (scalarPathLaw hac).prod (scalarPathLaw hcb) := by
  rw [(past_future_independent hac hcb).map_prod_eq_prod_map_map
    (measurable_pastPath hcb).aemeasurable (measurable_futurePath hac hcb).aemeasurable,
    scalarPathLaw_past,scalarPathLaw_future]

end SqrtDiffusion.Diffusion.Brownian
