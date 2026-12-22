import DiffusionLower.Revision20261203.PreprocessingSineActualOracle
import DiffusionLower.Revision20261203.PreprocessingSineNoisyTest

/-! Joint Borel oracle for the literal physical orthant-sine score, and
the zero blind signed statistic under the real iid private law. -/

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2000000

variable {r k : ℕ}

abbrev SineParam (k : ℕ) := Bool × Fin k

def sineParameterLaw (k : ℕ) : Measure (SineParam k) :=
  sineRandomSign.prod (sineFrequencyIndexLaw k)

theorem sineParameterLaw_probability (hk : 0<k) : IsProbabilityMeasure (sineParameterLaw k) := by
  let _ := isProbabilityMeasure_sineRandomSign
  let _ := sineFrequencyIndexLaw_probability hk
  exact inferInstanceAs (IsProbabilityMeasure (sineRandomSign.prod (sineFrequencyIndexLaw k)))

theorem orthantForOutput_measurable (r : ℕ) : Measurable (trueOrthant (r:=r)) :=
  measurable_to_countable' measurableSet_trueOrthant_fiber

def sineBridgeBorel (h : ℝ) (j : Orthant r) (q : Query r) : ℝ :=
  ∫ g, orthantMask h j ((1/(1+q.1)) • q.2 + sqrt (q.1/(1+q.1)) • g)
    ∂stdGaussian (Euc r)

theorem sineBridgeBorel_measurable (h : ℝ) (j : Orthant r) : Measurable (sineBridgeBorel h j) := by
  let F := fun p : Query r × Euc r => (1/(1+p.1.1)) • p.1.2+sqrt (p.1.1/(1+p.1.1)) • p.2
  have hF : Measurable F := by unfold F; fun_prop
  exact (((orthantMask_measurable h j).comp hF).stronglyMeasurable.integral_prod_right').measurable

def sineNativeCorrectionBorel (h T lo hi M B : ℝ) (j : Orthant r)
    (p : SineParam k × Query r × ℝ) : ℝ :=
  let t := p.2.1.1
  let z := p.2.1.2
  let x := p.2.2
  let a := sineBridgeBorel h j p.2.1
  let w := M*B^(p.1.2:ℕ)
  let sg := orthantSign p.1.1
  sineTimeGate T t*sineWireGate h t j z*sineFrequencyGate lo hi (sqrt (t/(1+t))*w)*
    (a*sineNativeSlope w sg t x/(2+a*sineNativeValue w sg t x))

theorem sineNativeCorrectionBorel_measurable (h T lo hi M B : ℝ) (j : Orthant r) :
    Measurable (sineNativeCorrectionBorel (k:=k) h T lo hi M B j) := by
  let S := SineParam k × Query r × ℝ
  let a := fun p : S => sineBridgeBorel h j p.2.1
  let w := fun p : S => M*B^(p.1.2:ℕ)
  let sg := fun p : S => orthantSign p.1.1
  have ha : Measurable a := (sineBridgeBorel_measurable h j).comp (measurable_fst.comp measurable_snd)
  have hw : Measurable w := (measurable_of_countable (fun i : Fin k => M*B^(i:ℕ))).comp
    (measurable_snd.comp measurable_fst)
  have hs : Measurable sg := (measurable_of_countable orthantSign).comp
    (measurable_fst.comp measurable_fst)
  have hG (i : Fin r) : Measurable (fun p : S =>
      Dense.cutoff (orthantSign (j i)*p.2.1.2 i / ((1+p.2.1.1)*h/4))) :=
    Dense.contDiff_cutoff.continuous.measurable.comp (by fun_prop)
  have hg : Measurable (fun p : S => sineWireGate h p.2.1.1 j p.2.1.2) := by
    unfold sineWireGate orthantMask
    exact Finset.measurable_prod Finset.univ (fun i _ => hG i)
  have hT : Measurable (fun p : S => sineTimeGate T p.2.1.1) := by
    unfold sineTimeGate
    exact Dense.contDiff_cutoff.continuous.measurable.comp (by fun_prop)
  have he : Measurable (fun p : S => sqrt (p.2.1.1/(1+p.2.1.1))*w p) := by fun_prop
  have hf : Measurable (fun p : S => sineFrequencyGate lo hi (sqrt (p.2.1.1/(1+p.2.1.1))*w p)) := by
    unfold sineFrequencyGate
    apply Measurable.mul <;> apply Dense.contDiff_cutoff.continuous.measurable.comp <;> fun_prop
  have hb : Measurable (fun p : S => sineNativeSlope (w p) (sg p) p.2.1.1 p.2.2) := by
    unfold sineNativeSlope
    fun_prop
  have hc : Measurable (fun p : S => sineNativeValue (w p) (sg p) p.2.1.1 p.2.2) := by
    unfold sineNativeValue
    fun_prop
  exact (((hT.mul hg).mul hf).mul ((ha.mul hb).div (measurable_const.add (ha.mul hc))))

theorem sineNativePayloadApprox_joint_measurable (h T lo hi M B : ℝ) :
    Measurable (fun p : (Orthant r → SineParam k) × Query r × ℝ =>
      sineNativePayloadApprox h T lo hi M B p.1 p.2.1.1 p.2.1.2 p.2.2) := by
  classical
  let S := (Orthant r → SineParam k) × Query r × ℝ
  let f := fun p : S => sineNativePayloadApprox h T lo hi M B p.1 p.2.1.1 p.2.1.2 p.2.2
  let g := fun i : Orthant r => fun p : S =>
    if trueOrthant p.2.1.2=i then sineNativeCorrectionBorel h T lo hi M B i (p.1 i,p.2) else 0
  have hG (i : Orthant r) : Measurable (g i) := by
    let X : S → SineParam k × Query r × ℝ := fun p => (p.1 i,p.2)
    have hX : Measurable X := ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
    have hE : MeasurableSet {p : S | trueOrthant p.2.1.2=i} :=
      (measurableSet_trueOrthant_fiber i).preimage (by fun_prop)
    exact ((sineNativeCorrectionBorel_measurable h T lo hi M B i).comp hX).ite hE measurable_const
  have hEq : f=fun p => if 0<p.2.1.1 then ∑ i, g i p else 0 := by
    funext p
    by_cases hT : 0<p.2.1.1
    · unfold f
      rw [sineNativePayloadApprox,ite_eq_left hT,ite_eq_left hT,
        Finset.sum_eq_single (trueOrthant p.2.1.2)]
      · simp only [g,ite_eq_left rfl,sineNativeCorrection,sineNativeCorrectionBorel,sineBridgeBorel,
          physicalBridgeOrthantWeight_actual hT]
      · intro i _ hi
        simp [g,Ne.symm hi]
      · exact fun h => (h (Finset.mem_univ _)).elim
    · simp [f,sineNativePayloadApprox,hT]
  change Measurable f
  rw [hEq]
  exact (Finset.measurable_sum _ (fun i _ => hG i)).ite (measurableSet_lt measurable_const (by fun_prop))
    measurable_const

theorem sineSignedTest_iid_blind_mean (hk : 0<k) (F : Fin k → ℝ)
    (δ : ℝ) (U : Finset (Orthant r)) (y : Euc r × ℝ) :
    (∫ C, sineSignedTest (fun i => (C i).1) (fun i => F (C i).2) δ U y
      ∂Measure.pi (fun _ : Orthant r => sineParameterLaw k))=0 := by
  let _ := sineParameterLaw_probability hk
  let j := trueOrthant y.1
  let g := fun p : SineParam k => orthantSign p.1*sin (F p.2*(y.2/(1+δ)))
  have hg : Measurable g := measurable_of_countable _
  have hmap := measurePreserving_eval (fun _ : Orthant r => sineParameterLaw k) j
  by_cases hJ : j∈U
  · have hEq (C : Orthant r → SineParam k) :
        sineSignedTest (fun i => (C i).1) (fun i => F (C i).2) δ U y=g (C j) := by
      unfold sineSignedTest g
      rw [ite_eq_left (show trueOrthant y.1∈U from hJ)]
      congr 2
      ring
    simp_rw [hEq]
    change (∫ C, g ((Function.eval j) C) ∂Measure.pi (fun _ : Orthant r => sineParameterLaw k))=0
    rw [← integral_map hmap.measurable.aemeasurable hg.aestronglyMeasurable,hmap.map_eq]
    exact sine_hidden_reference_signed_mean_zero F _
  · simp [sineSignedTest,show trueOrthant y.1∉U from hJ]

end
end DiffusionLower.Revision20261203
