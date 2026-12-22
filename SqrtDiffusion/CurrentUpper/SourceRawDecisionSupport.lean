import SqrtDiffusion.CurrentUpper.SourceRawRecording

/-! The common raw recording is supported on the actual deterministic
selector decision, for every incoming state and every raw predictor array. -/
noncomputable section
set_option synthInstance.maxSize 2048
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.NovemberGridPadding
open SqrtDiffusion.NovemberGridPadding.SinglePath
variable {d N J q : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)

theorem sourceRawRecording_selector_ae (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score))
    (x : State N X) (hx : x.1.val<N) :
    let row:=sourceRawRecording (N:=N) (J:=J) (q:=q) (NP:=c.Jp*c.m) c hab hN score hs
    ∀ᵐa ∂paddedRecording row.fst row.condKernel 0 x,a=sourceRawDraw c score (x,a.2):=by
  intro row
  have he : paddedRecording row.fst row.condKernel 0 x=
      (sourceAugmentedNoiseLaw d J q (c.Jp*c.m)).map (fun w => sourceRawDraw c score (x,w)):=by
    rw [paddedRecording_active _ _ _ _ hx]
    exact (sourceRawDraw_row c hab hN score hs x).symm
  have hm : Measurable (fun w : SourceAugmentedNoise d J q (c.Jp*c.m) => sourceRawDraw c score (x,w)):=
    (measurable_sourceRawDraw c hab hN score hs).comp measurable_prodMk_left
  have hset : MeasurableSet {a : Draw J (SourceAugmentedNoise d J q (c.Jp*c.m)) |
      a=sourceRawDraw c score (x,a.2)}:=
    measurableSet_eq_fun measurable_id
      ((measurable_sourceRawDraw c hab hN score hs).comp (measurable_const.prodMk measurable_snd))
  rw [he]
  exact (ae_map_iff hm.aemeasurable hset).2 (.of_forall fun _ => rfl)

end SqrtDiffusion.CurrentUpper
