import SqrtDiffusion.Algorithm.Execution.ReachedKLMeasurable
import SqrtDiffusion.Algorithm.Execution.ReachedKLSourceProbability

/-! Actual source flat-seed law adapters. The Gaussian projection is the original
pre-draw law. Unused future draws cannot change the actual prefix exception. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram SqrtDiffusion.Parameters SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Algorithm.DirectApprox.KLSchedGuards
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem prefixKLReplicaFailure_run_congr_gauss
    (prior : Measure E) [IsProbabilityMeasure prior] (P : DirApproxParams)
    (s h η : ℝ) (z : E) (sd td : DirApproxV3KLSeeds P ι) (score : ℝ→E→E)
    (ha : 0<P.a) (hg : sd.gauss=td.gauss) :
    prefixKLReplicaFailure prior P s h z η (run score (dirApproxV3KLPrefixProgram P s h z sd)).1↔
      prefixKLReplicaFailure prior P s h z η (run score (dirApproxV3KLPrefixProgram P s h z td)).1 := by
  rw [prefixKLReplicaFailure_run_iff prior P s h z sd score ha η,
    prefixKLReplicaFailure_run_iff prior P s h z td score ha η]
  rw [prefixKLTestReached_run_iff P s h z sd score ha,
    prefixKLTestReached_run_iff P s h z td score ha]
  have hdirs (j : Fin (P.J+2)) : dirApproxV3KLDirs sd j=dirApproxV3KLDirs td j := by
    funext i
    exact congrFun (congrFun hg i) j
  simp only [dirApproxV3KLEulerPotentialRecord,dirApproxV3KLEulerRecordOf,hdirs,hg]

section Source
variable [DecidableEq ι]
variable {S : DirApproxSchedData} (G : DirKLSchedCal S) {h : ℝ} (hlo : S.hF≤h) (hhi : h≤S.hC)
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (hprior : (∫⁻x,ENNReal.ofReal (‖x‖^2)∂prior)≠∞)
    (score : ℝ→(EuclideanSpace ℝ ι)→(EuclideanSpace ℝ ι)) (hscore : Measurable (Function.uncurry score)) (s : ℝ)
    (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ] (hmu : μ≤Channel.outputLaw prior s)
    (umax εsc c_rep : ℝ) (hrep : 0<c_rep)
    (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) umax εsc)
    (hu : s+3*h+Real.log (Oracle.queryScale (S.prec h))≤umax)
include G hlo hhi hprior hscore hmu hrep hass hu

theorem prefixKLReplicaFailure_source_seed_retained_le :
    let ν := μ.restrict (dirKLPredStart S h prior score s)
    let P := schedParams S h
    (ν.prod (dirApproxV3KLSeedLaw P ι))
      ({q | prefixKLReplicaFailure prior P s h q.1 (c_rep/S.L2)
        (run score (dirApproxV3KLPrefixProgram P s h q.1 (dirApproxV3KLToSeeds q.2))).1} ∩
        dirKLPredRetKL S h prior score s)≤
      ENNReal.ofReal ((576*Real.exp 3*(S.J:ℝ)*S.L2^2/(S.c.ca*c_rep^2))*S.sched.barH h*εsc^2/S.eta) := by
  let A := dirKLPredStart S h prior score s
  let ν := μ.restrict A
  let zeroSeeds : (EuclideanSpace ℝ ι)→DirApproxV3KLSeeds (schedParams S h) ι := fun _ => ⟨0,0,0,0⟩
  let f : (EuclideanSpace ℝ ι) × DirApproxV3KLFlat (schedParams S h) ι→(EuclideanSpace ℝ ι) × (Fin S.J→Fin (S.J+2)→(EuclideanSpace ℝ ι)) :=
    fun q => (q.1,fun i j => (dirApproxV3KLToSeeds q.2).gauss i j)
  let R := Tests.klRetentionAll prior s (Real.exp (3*h)) (S.prec h) S.J S.J id
    (fun z => Oracle.normalizedField score s z) (dirKLPredBarX S h prior s)
  let B : Set ((EuclideanSpace ℝ ι) × (Fin S.J→Fin (S.J+2)→(EuclideanSpace ℝ ι))) := {p |
    prefixKLReplicaFailure prior (schedParams S h) s h p.1 (c_rep/S.L2)
      (run score (dirApproxV3KLPrefixProgram (schedParams S h) s h p.1
        {(zeroSeeds p.1) with gauss := p.2})).1}
  have hGm : Measurable (fun g : DirApproxV3KLFlat (schedParams S h) ι =>
      fun i j => (dirApproxV3KLToSeeds g).gauss i j) :=
    measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
      dirApproxV3KL_measurable_gauss (schedParams S h) measurable_id i j
  have hfm : Measurable f := measurable_fst.prodMk (hGm.comp measurable_snd)
  have hmap : (ν.prod (dirApproxV3KLSeedLaw (schedParams S h) ι)).map f=
      ν.prod (Tests.klArrayLaw (ι := ι) S.J S.J) := by
    have he := Measure.map_prod_map ν (dirApproxV3KLSeedLaw (schedParams S h) ι)
      (f := id) (g := fun g : DirApproxV3KLFlat (schedParams S h) ι =>
        fun i j => (dirApproxV3KLToSeeds g).gauss i j) measurable_id hGm
    rw [Measure.map_id,dirKL_seedLaw_map_gauss] at he
    exact he.symm
  have hA : MeasurableSet A := measurableSet_dirKLPredStart S h prior score s hscore
  have hsupport : ∀ᵐq ∂ν.prod (dirApproxV3KLSeedLaw (schedParams S h) ι),q.1∈A := by
    dsimp only [ν]
    rw [Measure.restrict_prod_eq_prod_univ]
    exact (ae_restrict_mem (hA.prod MeasurableSet.univ)).mono fun q hq => hq.1
  have hbound := prefixKLReplicaFailure_source_retained_le G hlo hhi prior hprior score hscore s
    μ hmu zeroSeeds umax εsc c_rep hrep hass hu
  refine (measure_mono_ae ?_).trans ((Measure.le_map_apply hfm.aemeasurable (B∩R)).trans ?_)
  · filter_upwards [hsupport] with q hq
    intro hp
    refine ⟨?_,hp.2 hq⟩
    exact (prefixKLReplicaFailure_run_congr_gauss prior (schedParams S h) s h (c_rep/S.L2) q.1
      (dirApproxV3KLToSeeds q.2) {(zeroSeeds q.1) with gauss := (f q).2} score (S.prec_pos h) rfl).1 hp.1
  · rw [hmap]
    exact (Measure.le_restrict_apply R B).trans hbound

theorem prefixKLReplicaFailure_source_seed_measure_le
    (hκ : S.X.κ≤1/64) (hκmix : S.X.κmix≤1) :
    let ν := μ.restrict (dirKLPredStart S h prior score s)
    let P := schedParams S h
    (ν.prod (dirApproxV3KLSeedLaw P ι))
      {q | prefixKLReplicaFailure prior P s h q.1 (c_rep/S.L2)
        (run score (dirApproxV3KLPrefixProgram P s h q.1 (dirApproxV3KLToSeeds q.2))).1}≤
      dirKLPredRandBound S h ν+
        ENNReal.ofReal ((576*Real.exp 3*(S.J:ℝ)*S.L2^2/(S.c.ca*c_rep^2))*S.sched.barH h*εsc^2/S.eta) := by
  let ν := μ.restrict (dirKLPredStart S h prior score s)
  let Bad : Set ((EuclideanSpace ℝ ι) × DirApproxV3KLFlat (schedParams S h) ι) :=
    {q | prefixKLReplicaFailure prior (schedParams S h) s h q.1 (c_rep/S.L2)
      (run score (dirApproxV3KLPrefixProgram (schedParams S h) s h q.1 (dirApproxV3KLToSeeds q.2))).1}
  have hν : ν≤Channel.outputLaw prior s := Measure.restrict_le_self.trans hmu
  have hret := dirKLPred_retAll_compl_le G hlo hhi hκ hκmix prior hprior score hscore s
    ν hν umax εsc hass hu
  have hgood := prefixKLReplicaFailure_source_seed_retained_le G hlo hhi prior hprior score hscore s
    μ hmu umax εsc c_rep hrep hass hu
  have hsub : Bad⊆(dirKLPredRetAll S h prior score s)ᶜ ∪
      (Bad∩dirKLPredRetKL S h prior score s) := by
    intro q hq
    by_cases hr : q∈dirKLPredRetAll S h prior score s
    · exact Or.inr ⟨hq,hr.1⟩
    · exact Or.inl hr
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add hret hgood))

end Source
end SqrtDiffusion.Algorithm.Execution
