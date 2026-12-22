import SqrtDiffusion.CurrentUpper.SourceProjectedNativeRow

/-! The native projected decision and the all-candidate augmented decision
have the same actual selected level/cache/finite-tape recording law. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.NovemberGridPadding
open SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.NovemberGridPadding.GaussianSelector
variable {d N J q : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)

theorem sourceProjectedDraw_row (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score)) (x : State N X) :
    ((probeLaw (ι:=Fin d) q).prod (nativeNodalLaw d)).map (fun w => sourceProjectedDraw (J:=J) c score (x,w))=
      (seededReadout (probeLaw (ι:=Fin d) q) (c.nativeSelector (J:=J) score)
        (c.nativeSelector_measurable hab hN score hs) ⊗ₖ sourceFiniteRecording (NP:=c.Jp*c.m) c score hs) x := by
  have h:=seededRound_joint_row (probeLaw (ι:=Fin d) q) (nativeNodalLaw d)
    (c.nativeSelector (N:=N) (J:=J) score) (sourceProjectedRecorder (NP:=c.Jp*c.m) c c.m score)
    (c.nativeSelector_measurable hab hN score hs) (measurable_sourceProjectedRecorder (NP:=c.Jp*c.m) c c.m score hs) x
  rw [sourceProjectedRecording_eq] at h
  exact h

theorem sourceCandidateDraw_row (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score)) (x : State N X) :
    ((probeLaw (ι:=Fin d) q).prod (sourceGridNoiseLaw d J (c.Jp*c.m))).map
      (fun w => sourceGridDraw c score (x,w))=
      (seededReadout (probeLaw (ι:=Fin d) q) (c.nativeSelector (J:=J) score)
        (c.nativeSelector_measurable hab hN score hs) ⊗ₖ sourceFiniteRecording c score hs) x := by
  have h:=sourceGridDraw_row (N:=N) (J:=J) (q:=q) (NP:=c.Jp*c.m) c hab hN score hs x
  rw [sourceCandidateRecording_eq] at h
  exact h

end SqrtDiffusion.CurrentUpper
