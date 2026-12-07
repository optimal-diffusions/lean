import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLAsmWitness
import SqrtDiffusion.ExpG.AsmExp
open MeasureTheory ProbabilityTheory Set Filter Asymptotics
open scoped ENNReal RealInnerProductSpace Topology


/-! Consistency witness for the exponent-generic assembly at `ϑ = 1/32` (independent reviewer): extends the committed
`DirApproxV3KLAsmWitness` (calibrated schedule `S2`, Dirac prior, zero score): `inputs0Exp` inhabits `DirApproxV3KLAsmExpInputs ... (1/32)`,
and `dirKLAsm_certificates_sched_exp`, `dirKLAsm_residual_sched_exp`, `dirKLAsm_completeness_exp` and `dirKL_predictorCertificate_coarse_exp` are
instantiated.  No witness at `ϑ < 1/32` (the committed witness has `knS.c = 1/2880 > ϑ/90`; the ϑ-calibration `DirectCoarseResidualCalibrationExp`
and the guards at the smaller exponent would have to be re-established).  Dirac: consistency, not tightness. -/

set_option maxHeartbeats 6400000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.defProp false
namespace SqrtDiffusion.Algorithm.DirectApprox.KLAsmWitness
open SqrtDiffusion SqrtDiffusion.Algorithm.DirectApprox SqrtDiffusion.Parameters SqrtDiffusion.Algorithm.Execution
open SqrtDiffusion.Algorithm.DirectApprox.CompExists SqrtDiffusion.Algorithm.DirectApprox.SchedExists SqrtDiffusion.Predictor SqrtDiffusion.Posterior

lemma rcc_eq (L D Q δ Ec : ℝ) :
    SqrtDiffusion.RhoJ.ExpG.retainedTrajCCBudget (1/32) L D Q δ Ec = retainedTrajCCBudget L D Q δ Ec := by
  unfold SqrtDiffusion.RhoJ.ExpG.retainedTrajCCBudget retainedTrajCCBudget
  ring

lemma smc_eq : SqrtDiffusion.RhoJ.ExpG.coarseStartupMeanConstant (1/32) = coarseStartupMeanConstant := rfl

lemma hcal32 : SqrtDiffusion.RhoJ.ExpG.DirectCoarseResidualCalibrationExp (1/32) S.c S.X.Cstar := by
  refine ⟨S.coarseCal.1, ?_⟩
  have h := S.coarseCal.2
  have e : SqrtDiffusion.RhoJ.ExpG.directCoarseResidualLogConstantExp (1/32) S.c = directCoarseResidualLogConstant S.c := by
    unfold SqrtDiffusion.RhoJ.ExpG.directCoarseResidualLogConstantExp
    apply max_eq_left
    rw [smc_eq]
    unfold directCoarseResidualLogConstant
    exact le_max_right _ _
  rw [e]; exact h


lemma hKn32 : 3 * ((2 * (1/32:ℝ) / 15) * (1 / 2 * S.Ec hc0 ^ 2) + Real.log 4 +
      SqrtDiffusion.RhoJ.ExpG.retainedTrajCCBudget (1/32) (12 * S.tol hc0) (16 * S.d1) (coarseTrajectoryQ (NN + 1) S.L2)
        (coarseTrajectoryDelta (NN + 1) S.L2 hc0 (S.tol hc0) S.X.Cstar) (S.Ec hc0)) +
      (S.Ec hc0 + 4 * dirWireDataBound NN S.L2 (S.tol hc0) (S.Ec hc0) (S.epsN hc0) * hc0) ^ 2 ≤ knS.K := by
  show _ ≤ Knode
  unfold Knode
  rw [rcc_eq]
  apply le_of_eq
  congr 3
  norm_num

noncomputable def inputs0Exp (s : ℝ) :
    DirApproxV3KLAsmExpInputs S hc0 P0 (Channel.outputLaw P0 s) s sc NN (1/32) where
  hϑlo := by unfold SqrtDiffusion.RhoJ.ExpG.thetaLo; norm_num
  hϑhi := le_rfl
  hNJ := hNJ'
  hscore := sc_meas
  hmu := le_rfl
  hcρJ := hcρJ0
  k := kS
  hGs := kS_guards
  hGf := kS_guards
  hkc := rfl
  hstart_exp := ⟨le_rfl, le_rfl⟩
  hexp_chain := ⟨le_rfl, le_rfl⟩
  kn := knS
  kv := knS
  hGn := gn_guards
  hGv := gn_guards
  hknc := rfl
  hkvc := rfl
  hκn := (inputs0 s).hκn
  hcn0 := (inputs0 s).hcn0
  hcn := by norm_num [knS]
  hκv := (inputs0 s).hκv
  hcv0 := (inputs0 s).hcv0
  hcv := by norm_num [knS]
  hKn := hKn32
  hKv := hKn32
  hεnB := hεnB_gen knS rfl rfl rfl rfl
  hεv := hεnB_gen knS rfl rfl rfl rfl
  hEcK := hEcK0
  Rs := RsS
  hK1 := Knode_ge_one
  hRs := Real.sqrt_nonneg _
  hKR := hKR0
  hradius := hrad0
  hD := hD0
  hDq := hDq0
  hκL := hκL0
  hh2 := hh2_0
  kl := klS
  hkl := (inputs0 s).hkl
  hk0 := hk0_0
  hcal := hcal32
  hJc := S.sched.common.J_pos
  fail := fail0 knS knS kS klS s klS_eta


noncomputable def wit_certificates_exp (s : ℝ) (q : E × DirApproxV3KLFlat Pc (Fin S.data.d)) :=
  dirKLAsm_certificates_sched_exp S P0 (Channel.outputLaw P0 s) s sc compBoundsX (inputs0Exp s) S2_hF_le_hC le_rfl q
    (good_univ s q) (decisions0 Pc hκm0 hκk0 hκr0 s hc0 (schedParams_two_le_J S hc0) q)

noncomputable def wit_residual_exp (s : ℝ) (q : E × DirApproxV3KLFlat Pc (Fin S.data.d)) :=
  dirKLAsm_residual_sched_exp S P0 (Channel.outputLaw P0 s) s sc (inputs0Exp s) S2_hF_lt_hC le_rfl compBoundsX compExtraX q
    (good_univ s q) (decisions0 Pc hκm0 hκk0 hκr0 s hc0 (schedParams_two_le_J S hc0) q)
    (wit_resid Pc hκr0 s hc0 q.1 (schedParams_two_le_J S hc0) (schedParams_Nval_pos S hc0) (dirApproxV3KLToSeeds q.2))

theorem wit_completeness_exp (s : ℝ) (q : E × DirApproxV3KLFlat Pc (Fin S.data.d)) :
    (dirApproxV3KLCoarsePotential Pc (schedParams_two_le_J S hc0) (schedParams_Nval_pos S hc0) s hc0 q.1
      (dirApproxV3KLToSeeds q.2) sc).accepted = true :=
  dirKLAsm_completeness_exp S P0 (Channel.outputLaw P0 s) s sc compBoundsX (inputs0Exp s) S2_hF_le_hC le_rfl q
    (good_univ s q) (rej0 s q) (rejKL0 s q) (by rw [cov0, frob0, Real.sqrt_zero]; have := hκm0; show 0 ≤ Pc.κmom * Pc.L / 4; positivity)
    (fun l => by rw [cache0, target0]; have := hκm0; show 0 ≤ Pc.κmom * Pc.L / 20; positivity)
    (fun kk pp => by rw [cache0, target0]; have := hκm0; show 0 ≤ Pc.κmom * Pc.L / 20; positivity)
    (by rw [klForward0]) le_rfl
    (schedComp_hexact_wide S P0 s hc0 q.1 S2_hF_le_hC le_rfl (wit_wide s hc0 q.1))

noncomputable def wit_package_exp (s : ℝ) :=
  dirKL_predictorCertificate_coarse_exp S P0 (Channel.outputLaw P0 s) s sc (inputs0Exp s) S2_hF_lt_hC le_rfl (c0' := 0)
    hmarginS

#check @wit_certificates_exp

end SqrtDiffusion.Algorithm.DirectApprox.KLAsmWitness
