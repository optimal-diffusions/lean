import SqrtDiffusion.CurrentUpper.SourceFiniteTape
import SqrtDiffusion.Algorithm.DigestionNativeKernelLaw

/-! The current comparison row retains the shared deterministic cache and
one independent finite predictor tape at every feasible dyadic length. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.NovemberGridPadding
open SqrtDiffusion.NovemberGridPadding.SinglePath SqrtDiffusion.NovemberGridPadding.GaussianSelector
open SqrtDiffusion.Algorithm.UniformDyadicSelector
open SqrtDiffusion.Predictor SqrtDiffusion.Predictor.NovemberCausal
open scoped ENNReal

abbrev SourceGridNoise (d J NP : ℕ) := Level J → Fin NP → EuclideanSpace ℝ (Fin d)
abbrev SourceGridData (d NP : ℕ) := EuclideanSpace ℝ (Fin d) × (Fin NP → EuclideanSpace ℝ (Fin d))

def sourceGridNoiseLaw (d J NP : ℕ) : Measure (SourceGridNoise d J NP) :=
  Measure.pi (fun _ : Level J => Measure.pi (fun _ : Fin NP => stdGaussian (EuclideanSpace ℝ (Fin d))))

instance (d J NP : ℕ) : IsProbabilityMeasure (sourceGridNoiseLaw d J NP) := by
  unfold sourceGridNoiseLaw
  infer_instance

def sourceGridRecorder (c : ProgramConfig) {d N J NP : ℕ}
    (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (v : (State N (EuclideanSpace ℝ (Fin d)) × Level J) × SourceGridNoise d J NP) : SourceGridData d NP :=
  (SqrtDiffusion.Oracle.normalizedField score (uniformClock c.a c.b v.1.1.1) v.1.1.2,v.2 v.1.2)

theorem measurable_sourceGridRecorder (c : ProgramConfig) {d N J NP : ℕ}
    (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hs : Measurable (Function.uncurry score)) :
    Measurable (sourceGridRecorder c (N:=N) (J:=J) (NP:=NP) score) := by
  have ht : Measurable (fun v : (State N (EuclideanSpace ℝ (Fin d)) × Level J) × SourceGridNoise d J NP =>
      uniformClock c.a c.b v.1.1.1):=
    (measurable_of_countable (uniformClock (N:=N) c.a c.b)).comp measurable_fst.fst.fst
  have he : Measurable (fun v : Level J × SourceGridNoise d J NP => v.2 v.1):=
    measurable_from_prod_countable_right fun j => measurable_pi_apply j
  exact ((SqrtDiffusion.Oracle.measurable_normalizedField hs).comp
    (ht.prodMk measurable_fst.fst.snd)).prodMk
      (he.comp (measurable_fst.snd.prodMk measurable_snd))

def sourceGridDraw (c : ProgramConfig) {d N J q NP : ℕ}
    (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :=
  seededRound (c.nativeSelector (N:=N) (J:=J) (q:=q) score)
    (sourceGridRecorder c (NP:=NP) score)

theorem measurable_sourceGridDraw (c : ProgramConfig) {d N J q NP : ℕ}
    (hab : c.a<c.b) (hN : 0<N)
    (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hs : Measurable (Function.uncurry score)) :
    Measurable (sourceGridDraw c (N:=N) (J:=J) (q:=q) (NP:=NP) score) :=
  measurable_seededRound _ _ (c.nativeSelector_measurable hab hN score hs)
    (measurable_sourceGridRecorder c score hs)

theorem sourceGridDraw_row (c : ProgramConfig) {d N J q NP : ℕ}
    (hab : c.a<c.b) (hN : 0<N)
    (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hs : Measurable (Function.uncurry score)) (x : State N (EuclideanSpace ℝ (Fin d))) :
    ((probeLaw (ι:=Fin d) q).prod (sourceGridNoiseLaw d J NP)).map
      (fun w => sourceGridDraw c score (x,w))=
      (seededReadout (probeLaw (ι:=Fin d) q) (c.nativeSelector score)
          (c.nativeSelector_measurable hab hN score hs) ⊗ₖ
        seededReadout (sourceGridNoiseLaw d J NP) (sourceGridRecorder c score)
          (measurable_sourceGridRecorder c score hs)) x :=
  seededRound_joint_row _ _ _ _ (c.nativeSelector_measurable hab hN score hs)
    (measurable_sourceGridRecorder c score hs) x

theorem sourceGridNoiseLaw_eval (d J NP : ℕ) (j : Level J) :
    (sourceGridNoiseLaw d J NP).map (fun w => w j)=
      Measure.pi (fun _ : Fin NP => stdGaussian (EuclideanSpace ℝ (Fin d))) :=
  (measurePreserving_eval (fun _ : Level J =>
    Measure.pi (fun _ : Fin NP => stdGaussian (EuclideanSpace ℝ (Fin d)))) j).map_eq

/-- The retained label yields precisely the current startup-free predictor,
with the cache computed at the incoming state and the selected length's tape. -/
theorem sourceGridRecorder_oracle (c : ProgramConfig) {d N J NP r : ℕ}
    (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (v : (State N (EuclideanSpace ℝ (Fin d)) × Level J) × SourceGridNoise d J NP)
    (mesh : NodalMesh r) (a : ℝ) :
    let datum:=sourceGridRecorder c score v
    sourceFiniteNodalOracle mesh (uniformClock c.a c.b v.1.1.1) a datum.1
      (SqrtDiffusion.Oracle.normalizedField score) datum.2=
    sourceFiniteNodalOracle mesh (uniformClock c.a c.b v.1.1.1) a
      (SqrtDiffusion.Oracle.normalizedField score (uniformClock c.a c.b v.1.1.1) v.1.1.2)
      (SqrtDiffusion.Oracle.normalizedField score) (v.2 v.1.2) := rfl

theorem sourceGridDraw_forced_fine (c : ProgramConfig) {d N J q NP : ℕ}
    (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : State N (EuclideanSpace ℝ (Fin d))) (hx : x.1.val<N)
    (hcap : capacity J x.1.val hx=0)
    (w : (Fin q → EuclideanSpace ℝ (Fin d)) × SourceGridNoise d J NP) :
    (sourceGridDraw c score (x,w)).1=0 := by
  apply Fin.ext
  have h:=fixedSeeded_selector_level (uniformClock c.a c.b) (c.hf N) c.precision c.sigma
    (Function.uncurry (SqrtDiffusion.Oracle.normalizedField score)) (sourceGridRecorder c score) x w hx
  exact h.trans (chooseLevel_forced hx (c.hf N) c.sigma _ hcap)

end SqrtDiffusion.CurrentUpper
