import SqrtDiffusion
import Lean.Util.CollectAxioms
import Lean.Elab.Command
import Lean.Compiler.Old

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option pp.all true
set_option pp.deepTerms true
set_option pp.maxSteps 1000000000
set_option pp.universes true
set_option pp.explicit true
set_option pp.proofs true
set_option pp.fullNames true
set_option pp.notation false

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  let mut bad : Nat := 0
  let mut compilerHelpers : Nat := 0
  for (name, info) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      let owner := env.header.moduleNames[idx.toNat]!
      if (`SqrtDiffusion).isPrefixOf owner || (`DiffusionLower).isPrefixOf owner then
        match info with
        | .axiomInfo _ =>
          logInfo m!"CUSTOM_AXIOM\t{owner}\t{name}"
          bad := bad + 1
        | _ => pure ()
        if info.isUnsafe then
          logInfo m!"UNSAFE_DECL\t{owner}\t{name}"
          bad := bad + 1
        if info.isPartial then
          -- Lean emits these code-generation implementations for ordinary safe
          -- recursive definitions. Reject unexplained partial definitions;
          -- require the corresponding safe logical definition in this module.
          let some parent := Lean.Compiler.isUnsafeRecName? name |
            throwError "UNEXPLAINED PARTIAL {owner} {name}"
          let some parentInfo := env.find? parent |
            throwError "MISSING SAFE PARENT {owner} {name} {parent}"
          match parentInfo with
          | .defnInfo v =>
            unless v.safety == .safe do throwError "NONSAFE PARENT {owner} {name} {parent}"
          | _ => throwError "NONDEFINITION PARENT {owner} {name} {parent}"
          unless env.getModuleIdxFor? parent == some idx do
            throwError "WRONG PARENT MODULE {owner} {name} {parent}"
          unless info.type == parentInfo.type do
            throwError "MISMATCHED PARENT TYPE {owner} {name} {parent}"
          compilerHelpers := compilerHelpers + 1
          logInfo m!"GENERATED_PARTIAL_HELPER\t{owner}\t{name}\t{parent}"
        let axioms ← Lean.collectAxioms name
        for ax in axioms do
          unless allowed.contains ax do
            logInfo m!"UNEXPECTED_AXIOM\t{owner}\t{name}\t{ax}"
            bad := bad + 1
        count := count + 1
        let axText := String.intercalate "," (axioms.toList.map toString)
        logInfo m!"INDEPENDENT_DECL\t{owner}\t{name}\t{axText}"
        let typeText ← (m!"{info.type}").toString
        if typeText.contains '⋯' then
          throwError "TRUNCATED TYPE {owner} {name}"
        logInfo m!"FULL_TYPE\t{owner}\t{name}\t{typeText}"
  for m in env.header.moduleNames do
    if (`SqrtDiffusion).isPrefixOf m || (`DiffusionLower).isPrefixOf m then
      logInfo m!"INDEPENDENT_MODULE\t{m}"
  let roots := #[
    `SqrtDiffusion.Algorithm.V3PhysicalHeadline.thm_main_finite_exists,
    `SqrtDiffusion.Algorithm.V3PhysicalHeadline.cor_sqrt_finite,
    `SqrtDiffusion.Algorithm.V3PhysicalHeadline.thm_kl_oracle_exists,
    `SqrtDiffusion.Algorithm.V3PhysicalHeadline.thm_kl_exists_terminates,
    `SqrtDiffusion.Algorithm.V3PhysicalHeadline.samplerOutput,
    `SqrtDiffusion.Algorithm.V3PhysicalHeadline.piDelta,
    `SqrtDiffusion.Algorithm.V3PhysicalHeadline.TerminatesWithin,
    `SqrtDiffusion.Algorithm.V3PhysicalHeadline.klRunOf,
    `SqrtDiffusion.Algorithm.V3PhysicalKL.thm_kl_v3_instrumented,
    `SqrtDiffusion.Algorithm.V3PhysicalKL.auxStatement_v3,
    `SqrtDiffusion.Algorithm.V3PhysicalKL.Aux.auxiliary_kl_v3,
    `SqrtDiffusion.Algorithm.V3PhysicalClaimAWire.main_theorem_v3_wired_with_cap,
    `SqrtDiffusion.Algorithm.V3General.bounded_drift_physical,
    `SqrtDiffusion.Simulation.PhysicalTime.physicalTarget_to_output_renyi_bound]
  for root in roots do
    let some info := env.find? root | throwError "MISSING ROOT {root}"
    let axioms ← Lean.collectAxioms root
    logInfo m!"ROOT_TYPE\t{root}\t{info.type}"
    let axText := String.intercalate "," (axioms.toList.map toString)
    logInfo m!"ROOT_AXIOMS\t{root}\t{axText}"
  unless count > 0 do throwError "EMPTY AUDIT"
  logInfo m!"INDEPENDENT_SUMMARY count={count} compilerHelpers={compilerHelpers} failures={bad}"
  unless bad == 0 do throwError "AUDIT FAILED: {bad} violations"
  logInfo m!"INDEPENDENT_PASS count={count}"
