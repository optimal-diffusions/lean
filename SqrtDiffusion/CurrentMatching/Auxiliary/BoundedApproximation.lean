import SqrtDiffusion.CurrentMatching.Auxiliary.Uniqueness
import SqrtDiffusion.Algorithm.IntervalACBorelWeakSampler
import SqrtDiffusion.Simulation.PhysicalBlock.ProgramLaw

/-! A jointly measurable, finite-seed approximation for every bounded Borel
labelled drift. The endpoint is the literal physical subdivision sampler. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.CurrentMatching.Auxiliary
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Algorithm SqrtDiffusion.Algorithm.V3General
open SqrtDiffusion.Algorithm.Execution ScoreProgram
open SqrtDiffusion.Simulation SqrtDiffusion.Simulation.PhysicalTime
open SqrtDiffusion.Simulation.OneCoin (Seed subdivisionSeedLaw)
variable {L : Type*} [MeasurableSpace L] {d : ℕ} {h : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin d)

@[simp] theorem intervalACDerivative_const (x : E) :
    intervalACDerivative h (fun _ => x)=(fun _ => 0) := by
  funext t
  simp [intervalACDerivative]
  intro _ _
  rfl

@[simp] theorem intervalACExtension_const (x : E) :
    intervalACExtension h (fun _ => x)=(fun _ => x) := by
  funext t
  simp [intervalACExtension]

@[simp] theorem intervalACReferenceDrift_const (x : E) (f : ℝ → E → E) :
    intervalACReferenceDrift h 0 (fun _ => x) f=f := by
  funext t y
  simp [intervalACReferenceDrift]

def projectedField (hh : 0≤h) (f : L → ℝ → E → E) (l : L) (u : ℝ) (y : E) : E :=
  f l (projIcc 0 h hh u) y

theorem measurable_projectedField (hh : 0≤h) (f : L → ℝ → E → E)
    (hf : Measurable (fun p : (L × Icc (0:ℝ) h) × E => f p.1.1 p.1.2 p.2)) :
    Measurable (fun p : (L × ℝ) × E => projectedField hh f p.1.1 p.1.2 p.2) :=
  hf.comp ((measurable_fst.fst.prodMk ((continuous_projIcc (a:=0) (b:=h) (h:=hh)).measurable.comp measurable_fst.snd)).prodMk measurable_snd)

abbrev approximationOrder (beta eta h epsilon : ℝ) : ℝ:=physMomentOrder 512 beta eta h epsilon
abbrev approximationDepth (beta eta h epsilon : ℝ) : ℕ:=physDepth 512 (approximationOrder beta eta h epsilon)
abbrev approximationBlocks (beta eta h epsilon : ℝ) : ℕ:=physBlockCount 512 beta eta h (approximationOrder beta eta h epsilon)
abbrev ApproximationSeed (d : ℕ) (beta eta h epsilon : ℝ) :=
  Fin (approximationBlocks beta eta h epsilon) → Seed d (approximationDepth beta eta h epsilon)

def boundedApproximationEndpoint (hh : 0≤h) (f : L → ℝ → E → E) (start : L → E)
    (beta eta epsilon : ℝ) (v : L × ApproximationSeed d beta eta h epsilon) : E :=
  (run (fun _ _ => (0:E)) (physPrescribedProgram d
    (fun u y => .done (projectedField hh f v.1 u y)) eta 0 (fun _ => start v.1)
    512 beta h (approximationOrder beta eta h epsilon) (start v.1) v.2)).1.1

theorem measurable_boundedApproximationEndpoint (hh : 0≤h) (f : L → ℝ → E → E)
    (start : L → E) (beta eta epsilon : ℝ)
    (hf : Measurable (fun p : (L × Icc (0:ℝ) h) × E => f p.1.1 p.1.2 p.2))
    (hx : Measurable start) :
    Measurable (boundedApproximationEndpoint hh f start beta eta epsilon) := by
  exact PhysicalBlock.measurable_equalBlocksProgram_endpoint d
    (approximationDepth beta eta h epsilon) (approximationBlocks beta eta h epsilon)
    (fun l u y => .done (projectedField hh f l u y)) (fun _ _ => (0:E)) eta 0 h
    (fun l _ => start l) (measurable_projectedField hh f hf) (hx.comp measurable_fst) start hx

def boundedApproximationKernel (hh : 0≤h) (f : L → ℝ → E → E) (start : L → E)
    (beta eta epsilon : ℝ)
    (hf : Measurable (fun p : (L × Icc (0:ℝ) h) × E => f p.1.1 p.1.2 p.2))
    (hx : Measurable start) : Kernel L E :=
  SqrtDiffusion.CurrentMatching.OutputRandomization.kernel
    (subdivisionSeedLaw d (approximationDepth beta eta h epsilon) (approximationBlocks beta eta h epsilon))
    (boundedApproximationEndpoint hh f start beta eta epsilon)
    (measurable_boundedApproximationEndpoint hh f start beta eta epsilon hf hx)

instance (hh : 0≤h) (f : L → ℝ → E → E) (start : L → E) (beta eta epsilon : ℝ)
    (hf : Measurable (fun p : (L × Icc (0:ℝ) h) × E => f p.1.1 p.1.2 p.2)) (hx : Measurable start) :
    IsMarkovKernel (boundedApproximationKernel hh f start beta eta epsilon hf hx) :=
  by
    let : IsProbabilityMeasure (subdivisionSeedLaw d (approximationDepth beta eta h epsilon)
      (approximationBlocks beta eta h epsilon)):=by unfold subdivisionSeedLaw; infer_instance
    exact inferInstanceAs (IsMarkovKernel (SqrtDiffusion.CurrentMatching.OutputRandomization.kernel _ _ _))

end SqrtDiffusion.CurrentMatching.Auxiliary
