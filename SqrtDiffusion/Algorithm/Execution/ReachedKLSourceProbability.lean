import SqrtDiffusion.Algorithm.Execution.ReachedKLConsumers
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLPredCertCleanArith

/-! Source-derived retained probability for the actual reached KL-replica event.
The starting restriction is before the Gaussian draw, not a restriction on a
later test decision. Operational event measurability and discarded retention
loss remain separate obligations. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram SqrtDiffusion.Parameters SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Algorithm.DirectApprox.KLSchedGuards
theorem prefixKLReplicaFailure_source_retained_le
 {S:DirApproxSchedData}(G:DirKLSchedCal S){h:ℝ}(hlo:S.hF≤h) (hhi:h≤S.hC)
 {ι:Type*}[Fintype ι][DecidableEq ι]
 (prior:Measure (EuclideanSpace ℝ ι))[IsProbabilityMeasure prior]
 (hprior:(∫⁻x,ENNReal.ofReal (‖x‖^2)∂prior)≠∞)
 (score:ℝ→EuclideanSpace ℝ ι→EuclideanSpace ℝ ι)
 (hscore:Measurable (Function.uncurry score)) (s:ℝ)
 (μ:Measure (EuclideanSpace ℝ ι))[IsFiniteMeasure μ](hmu:μ≤Channel.outputLaw prior s)
 (baseSeeds:EuclideanSpace ℝ ι→DirApproxV3KLSeeds (schedParams S h) ι)
 (umax εsc c_rep:ℝ) (hrep:0<c_rep)
 (hass:ScoreErrorAssumption prior (Oracle.normalizedField score) umax εsc)
 (hu:s+3*h+Real.log (Oracle.queryScale (S.prec h))≤umax):
 let ν:=μ.restrict (dirKLPredStart S h prior score s)
 let P:=schedParams S h
 ((ν.prod (Tests.klArrayLaw (ι:=ι) S.J S.J)).restrict
   (Tests.klRetentionAll prior s (Real.exp (3*h)) (S.prec h) S.J S.J
     (fun z=>z) (fun z=>Oracle.normalizedField score s z) (dirKLPredBarX S h prior s)))
   {p | let sd := {(baseSeeds p.1) with gauss:=p.2}
     prefixKLReplicaFailure prior P s h p.1 (c_rep/S.L2)
       (run score (dirApproxV3KLPrefixProgram P s h p.1 sd)).1} ≤
 ENNReal.ofReal ((576*Real.exp 3*(S.J:ℝ)*S.L2^2/(S.c.ca*c_rep^2))*
   S.sched.barH h*εsc^2/S.eta)
 := by
  let ν := μ.restrict (dirKLPredStart S h prior score s)
  let trB := S.prec h*(16*S.d1/dirKLPredTheta)
  let Bδ := (Oracle.queryScale (S.prec h)*((Real.exp (3*h)-1)*S.Ec h)/Real.sqrt (S.prec h))^2
  have Gd := dirKLPred_guards G hlo hhi
  have hh : 0≤h := (S.sched.hF_pos.trans_le hlo).le
  have h3 := S.three_h_le_log_two hlo hhi
  have hmarg : ((Real.exp (3*h)-1)*S.Ec h/Real.sqrt (S.prec h)+
      Real.sqrt (S.prec h)*(Real.exp (3*h)*S.Ec h+385*Real.sqrt (17*S.d1)))^2≤1/S.L1 := by
    have hJ0 : 0<S.J := S.sched.common.J_pos
    exact Gd.hmargin ⟨.eulerCov 0,⟨0,by show 0<2*S.J;omega⟩⟩ (by simp)
  have hyp := dirKLPred_klScoreHyp hlo hhi prior hprior score hscore s μ hmu
    Gd.Num Gd.hcfpos umax εsc hass hu hmarg
  have hcache : Measurable (fun z => Oracle.normalizedField score s z) :=
    (Oracle.measurable_normalizedField hscore).comp (measurable_const.prodMk measurable_id)
  have hp2 : MemLp id 2 prior := memLp_id_two_of_lintegral_norm_sq_ne_top prior hprior
  have hb : ∀j,Measurable (dirKLPredBarX S h prior s j) :=
    fun j => Posterior.measurable_eulerMap prior hp2 s _
  have htr0 : 0≤trB := by
    dsimp [trB]
    have := S.prec_pos h
    have := S.sched.common.one_lt_d1
    unfold dirKLPredTheta
    positivity
  have hB0 : 0≤Bδ := sq_nonneg _
  have hbound := dirApproxV3KL_replica_firstFailure_le_sched S hh h3 ν prior
    (Oracle.normalizedField score) s S.L1 1 (Real.exp 1) trB Bδ εsc c_rep
    S.L1_pos one_pos (Real.exp_pos 1).le htr0 hB0 hrep id
    (fun z => Oracle.normalizedField score s z) (dirKLPredBarX S h prior s)
    measurable_id hcache hb hyp
  refine (measure_mono ?_).trans (hbound.trans ?_)
  · intro p hp
    have hbad := (prefixKLReplicaFailure_run_iff prior (schedParams S h) s h p.1
      {(baseSeeds p.1) with gauss := p.2} score (S.prec_pos h) (c_rep/S.L2)).1 hp
    exact hbad.2
  · apply ENNReal.ofReal_le_ofReal
    obtain ⟨htr,hB⟩ := dirKLPred_margin_facts G hlo hhi
    have hL1 : 1≤S.L1 := by have := S.L1_ge;linarith
    have hinv : 1/(2*S.L1)≤1/2 := by
      apply (div_le_div_iff₀ (by positivity : 0<2*S.L1) (by norm_num : (0:ℝ)<2)).2
      linarith
    have hexp : Real.exp 1*Real.exp (1+1/(2*S.L1)+trB/2)≤Real.exp 3 := by
      rw [←Real.exp_add]
      apply Real.exp_le_exp.mpr
      change trB≤1 at htr
      linarith
    have hcoeff : 288*(Real.exp 1*Real.exp (1+1/(2*S.L1)+trB/2))*(1+Bδ)≤576*Real.exp 3 := by
      change Bδ≤1 at hB
      calc _≤288*Real.exp 3*2 := by
             gcongr
             linarith
           _=576*Real.exp 3 := by ring
    have hca := S.c.ca_pos
    have heta := S.sched.eta_pos
    have hbar : 0≤S.sched.barH h := (S.sched.barH_pos h).le
    have hfactor : 0≤(S.J:ℝ)*(S.L2^2/(S.c.ca*c_rep^2))*S.sched.barH h*εsc^2/S.eta := by positivity
    have hout := mul_le_mul_of_nonneg_right hcoeff hfactor
    convert hout using 1 <;> ring

end SqrtDiffusion.Algorithm.Execution
