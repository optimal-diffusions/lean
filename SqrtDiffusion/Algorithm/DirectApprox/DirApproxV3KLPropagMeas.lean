import SqrtDiffusion.ExpG.Predictor.RhoJ.RhoGood
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxWireNode
import SqrtDiffusion.Algorithm.RetainedAssembly.Measurability
import SqrtDiffusion.Algorithm.Execution.CoarseTrajectoryMeasurable

/-!
# Measurability of the record-free good set `RhoGood` at a general exponent

`{z | RhoGood ϑ cρ prior hJ s h Cstar eps L b d1 z m}` is a finite intersection of constant-parameter
conditions and preimages of measurable sets under the measurable maps `z ↦ coarseTrajectoryEuler`,
`z ↦ coarsePotentialPoint cρ hJ prior s h Cstar z (k,a)`.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory InformationTheory
open scoped ENNReal

namespace SqrtDiffusion.RhoJ.ExpG
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Predictor

section Aux

variable {ι : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The potential auxiliary point of the `ρ_J` construction is a measurable function of the starting point. -/
theorem measurable_rhoJ_coarsePotentialPoint (cρ : ℝ) [RhoJOK J cρ] (hJ : 2 ≤ J) (s h Cstar : ℝ)
    (k : Fin J × HullIndex J) :
    Measurable (fun z : EuclideanSpace ℝ ι => RhoJ.coarsePotentialPoint cρ hJ prior s h Cstar z k) := by
  have hz : Measurable (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) := measurable_id
  have hm : Measurable (fun z : EuclideanSpace ℝ ι => Channel.posteriorMean prior s z) :=
    (Channel.measurable_posteriorMean prior).comp (measurable_const.prodMk measurable_id)
  have hv := measurable_coarsePotentialValues hJ prior s h hz k.1
  unfold RhoJ.coarsePotentialPoint RhoJ.coarseAuxPoint
  have he : Measurable (fun z : EuclideanSpace ℝ ι => directEulerCurve s z
      (Channel.posteriorMean prior s z) (s + 3 * h)) :=
    measurable_id.add (hm.const_smul (Real.exp (s + 3 * h - s) - 1))
  exact he.add ((measurable_coarseCoefficient hJ hv k.2.1.1 k.2.1.2).const_smul
    (hullAuxSign k.2.2 * (Cstar * h * (J : ℝ) ^ 2 * (rhoJ cρ J) ^ k.2.1.2.val)))

end Aux

variable {ι : Type*} [Fintype ι]

/-- The record-free good set `RhoGood` (at any exponent `ϑ`) is measurable. -/
theorem measurableSet_rhoGood {J : ℕ} (ϑ : ℝ) (cρ : ℝ) [RhoJOK J cρ]
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior] (hJ : 2 ≤ J)
    (s h Cstar eps L b d1 : ℝ) (m : ℕ) :
    MeasurableSet {z : EuclideanSpace ℝ ι |
      ExpG.RhoGood ϑ cρ prior hJ s h Cstar eps L b d1 z m} := by
  have hz : Measurable (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) := measurable_id
  have hE : Measurable (coarseTrajectoryEuler prior s h) :=
    Algorithm.Execution.measurable_coarseTrajectoryEuler prior s h
  have hA : ∀ k : Fin J × HullIndex J, Measurable
      (fun z : EuclideanSpace ℝ ι => RhoJ.coarsePotentialPoint cρ hJ prior s h Cstar z k) :=
    fun k => measurable_rhoJ_coarsePotentialPoint prior cρ hJ s h Cstar k
  have hs : MeasurableSet {z : EuclideanSpace ℝ ι | PosteriorExpMoment prior s z ϑ (16 * d1)} :=
    Algorithm.DirectApprox.measurableSet_posteriorExpMoment_general prior s ϑ _ hz
  have he : MeasurableSet {z : EuclideanSpace ℝ ι |
      PosteriorExpMoment prior (s + 3 * h) (coarseTrajectoryEuler prior s h z) ϑ (16 * d1)} :=
    Algorithm.DirectApprox.measurableSet_posteriorExpMoment_general prior _ ϑ _ hE
  have hcs : MeasurableSet {z : EuclideanSpace ℝ ι |
      Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ 12 * L} :=
    measurableSet_le (RetainedComparison.approxAsm_measurable_covFrob prior s hz) measurable_const
  have hce : MeasurableSet {z : EuclideanSpace ℝ ι |
      Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s + 3 * h)
        (coarseTrajectoryEuler prior s h z))) ≤ 12 * L} :=
    measurableSet_le (RetainedComparison.approxAsm_measurable_covFrob prior _ hE) measurable_const
  have hmean : ∀ x : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι, Measurable x →
      Measurable (fun z => ‖Tests.testedMeanOffset prior s (Real.exp (3 * h)) z (x z)‖ ^ 2) :=
    fun x hx => ((Tests.measurable_historyTestedMeanOffset prior (fun _ => s)
      (fun _ => Real.exp (3 * h)) id x measurable_const measurable_const hz hx).norm).pow_const 2
  have hme : MeasurableSet {z : EuclideanSpace ℝ ι |
      ‖Tests.testedMeanOffset prior s (Real.exp (3 * h)) z (coarseTrajectoryEuler prior s h z)‖ ^ 2
        ≤ 3 * L} :=
    measurableSet_le (hmean _ hE) measurable_const
  have hkl : MeasurableSet {z : EuclideanSpace ℝ ι |
      klDiv (Channel.posterior prior s z)
        (Channel.posterior prior (s + 3 * h) (coarseTrajectoryEuler prior s h z)) ≤
        ENNReal.ofReal (2 / b)} := by
    have hm : Measurable (fun z : EuclideanSpace ℝ ι => klDiv (Channel.posterior prior s z)
        (Channel.posterior prior (s + 3 * h) (coarseTrajectoryEuler prior s h z))) := by
      have h0 := (RetainedComparison.approxAsm_measurable_toReal_klDiv prior s (s + 3 * h) hz hE).ennreal_ofReal
      convert h0 using 1
      funext z
      simp only [id_eq]
      rw [ENNReal.ofReal_toReal (klDiv_posterior_pair_ne_top prior s (s + 3 * h) z _)]
    exact measurableSet_le hm measurable_const
  have haux : ∀ (k : Fin J) (a : HullIndex J), MeasurableSet {z : EuclideanSpace ℝ ι |
      AuxMomentCert prior s (Real.exp (3 * h)) L z
        (RhoJ.coarsePotentialPoint cρ hJ prior s h Cstar z (k, a)) ∧
      PosteriorExpMoment prior (s + 3 * h) (RhoJ.coarsePotentialPoint cρ hJ prior s h Cstar z (k, a))
        ϑ (16 * d1)} := by
    intro k a
    have hx := hA (k, a)
    refine MeasurableSet.inter ?_ (Algorithm.DirectApprox.measurableSet_posteriorExpMoment_general prior _ ϑ _ hx)
    have h1 : MeasurableSet {z : EuclideanSpace ℝ ι | Real.sqrt (frobeniusSq (Tests.testedSecondMomentMatrix
        prior s (Real.exp (3 * h)) z (RhoJ.coarsePotentialPoint cρ hJ prior s h Cstar z (k, a)))) ≤ 3 * L} :=
      measurableSet_le (Tests.measurable_historyTestedFrobeniusSq prior (fun _ => s)
        (fun _ => Real.exp (3 * h)) id _ measurable_const measurable_const hz hx).sqrt measurable_const
    have h2 : MeasurableSet {z : EuclideanSpace ℝ ι | Real.sqrt (frobeniusSq (Tests.testedBaseCovariance
        prior s (Real.exp (3 * h)) (RhoJ.coarsePotentialPoint cρ hJ prior s h Cstar z (k, a)))) ≤ 3 * L} := by
      refine measurableSet_le ?_ measurable_const
      unfold frobeniusSq
      refine (Finset.measurable_sum _ (fun i _ => Finset.measurable_sum _ (fun j _ => ?_))).sqrt
      change Measurable (fun z => ((Real.exp (3 * h))⁻¹ ^ 2 * channelCovarianceMatrix prior
        (s + Real.log (Real.exp (3 * h))) (RhoJ.coarsePotentialPoint cρ hJ prior s h Cstar z (k, a)) i j) ^ 2)
      exact (measurable_const.mul (Tests.measurable_historyChannelCovarianceEntry prior
        (fun _ => s + Real.log (Real.exp (3 * h))) _ measurable_const hx i j)).pow_const 2
    have h3 : MeasurableSet {z : EuclideanSpace ℝ ι | ‖Tests.testedMeanOffset prior s (Real.exp (3 * h)) z
        (RhoJ.coarsePotentialPoint cρ hJ prior s h Cstar z (k, a))‖ ^ 2 ≤ 3 * L} :=
      measurableSet_le (hmean _ hx) measurable_const
    exact (h1.inter (h2.inter h3))
  have hauxall : MeasurableSet {z : EuclideanSpace ℝ ι | ∀ k : Fin J, k.val < m → ∀ a : HullIndex J,
      AuxMomentCert prior s (Real.exp (3 * h)) L z
        (RhoJ.coarsePotentialPoint cρ hJ prior s h Cstar z (k, a)) ∧
      PosteriorExpMoment prior (s + 3 * h) (RhoJ.coarsePotentialPoint cρ hJ prior s h Cstar z (k, a))
        ϑ (16 * d1)} := by
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun k => ?_
    by_cases hk : k.val < m
    · convert MeasurableSet.iInter (fun a : HullIndex J => haux k a) using 1
      ext z
      simp [hk]
    · convert MeasurableSet.univ using 1
      ext z
      simp [hk]
  by_cases hθ : 0 < ϑ ∧ ϑ ≤ 1 / 32
  · have hset : {z : EuclideanSpace ℝ ι | ExpG.RhoGood ϑ cρ prior hJ s h Cstar eps L b d1 z m} =
        {z | PosteriorExpMoment prior s z ϑ (16 * d1)} ∩
        ({z | PosteriorExpMoment prior (s + 3 * h) (coarseTrajectoryEuler prior s h z) ϑ (16 * d1)} ∩
        ({z | Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ 12 * L} ∩
        ({z | Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s + 3 * h)
          (coarseTrajectoryEuler prior s h z))) ≤ 12 * L} ∩
        ({z | ‖Tests.testedMeanOffset prior s (Real.exp (3 * h)) z (coarseTrajectoryEuler prior s h z)‖ ^ 2
          ≤ 3 * L} ∩
        ({z | klDiv (Channel.posterior prior s z)
          (Channel.posterior prior (s + 3 * h) (coarseTrajectoryEuler prior s h z)) ≤
          ENNReal.ofReal (2 / b)} ∩
        {z | ∀ k : Fin J, k.val < m → ∀ a : HullIndex J,
          AuxMomentCert prior s (Real.exp (3 * h)) L z
            (RhoJ.coarsePotentialPoint cρ hJ prior s h Cstar z (k, a)) ∧
          PosteriorExpMoment prior (s + 3 * h)
            (RhoJ.coarsePotentialPoint cρ hJ prior s h Cstar z (k, a)) ϑ (16 * d1)}))))) := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      exact ⟨fun hg => ⟨hg.exp_start, hg.exp_euler, hg.cov_start, hg.cov_euler, hg.mean_euler,
          hg.kl_euler, hg.aux⟩,
        fun hg => ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2.1,
          hg.2.2.2.2.2.2, hθ.1, hθ.2⟩⟩
    rw [hset]
    exact hs.inter (he.inter (hcs.inter (hce.inter (hme.inter (hkl.inter hauxall)))))
  · have : {z : EuclideanSpace ℝ ι | ExpG.RhoGood ϑ cρ prior hJ s h Cstar eps L b d1 z m} = ∅ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hg => hθ ⟨hg.theta_pos, hg.theta_le⟩
    rw [this]
    exact MeasurableSet.empty

end SqrtDiffusion.RhoJ.ExpG
