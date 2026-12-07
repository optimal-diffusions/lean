import SqrtDiffusion.Simulation.PhysicalBlock.ParameterizedMeasurable
import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Markov kernel of one equal physical block

`SqrtDiffusion.Simulation.NestedOneCoinKernel` turns the clock-side local step
into an actual Markov kernel: the fixed independent seed law is drawn and the
literal executor is run on it. This file is the physical analogue, for one block
of the equal-physical-block subdivision
(`PhysicalTimeSubdivisionProgram.subdivision`).

Two things differ from the clock-side construction.

* The block is run with the re-centred guide `blockGuide d alpha (gamma (label p)) (a p) (x p)`
  (`BlockGuide`), so the block's starting state enters through the guide rather
  than as a separate initial state of the executor. Accordingly the row formula
  is `PhysicalTime.outputLaw`, which carries no starting-state argument.
* Joint measurability is supplied by
  `measurable_execute_output_blockGuide_family` (`ParameterizedMeasurable`), so the
  label, the block's absolute starting time, its length and its starting state
  may all vary measurably with the retained parameter.

Everything here is the literal executor: all validity guards, the acceptance
decision and the independent reference fallback are retained pointwise, and the
facts below hold for every real `eta`, `alpha` and block length because the
executor is total. No accuracy, query-count or diffusion-identification
conclusion is asserted.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace SqrtDiffusion.Simulation.PhysicalTime

open OneCoin (E Seed seedLaw)

variable {P Λ : Type*} [MeasurableSpace P] [MeasurableSpace Λ]
variable (d m : ℕ) (f : Λ → ℝ → E d → E d) (eta alpha : ℝ) (gamma : Λ → ℝ → E d)
variable (label : P → Λ) (a h : P → ℝ) (x : P → E d)

/-- Literal output of one physical block on the retained parameter and its fresh
seed: the drift is read at the absolute time `a p + u` and the guide is
re-centred at the block's own starting point `(a p, x p)`. -/
def parameterizedOutput (p : P × Seed d m) : E d :=
  (execute d m (fun u y => f (label p.1) (a p.1 + u) y) eta alpha (h p.1)
    (blockGuide d alpha (gamma (label p.1)) (a p.1) (x p.1)) p.2).2.1

variable (hf : Measurable (fun p : (Λ × ℝ) × E d => f p.1.1 p.1.2 p.2))
variable (hgamma : Measurable (fun p : Λ × ℝ => gamma p.1 p.2))
variable (hlabel : Measurable label) (ha : Measurable a) (hh : Measurable h)
variable (hx : Measurable x)

include hf hgamma hlabel ha hh hx in
/-- The map used to push the actual fresh seed forward is jointly measurable. -/
theorem measurable_parameterizedOutput :
    Measurable (parameterizedOutput d m f eta alpha gamma label a h x) :=
  measurable_execute_output_blockGuide_family d m f hf eta alpha hgamma
    (fun p : P × Seed d m => label p.1) (fun p => a p.1) (fun p => h p.1)
    (fun p => x p.1) Prod.snd (hlabel.comp measurable_fst) (ha.comp measurable_fst)
    (hh.comp measurable_fst) (hx.comp measurable_fst) measurable_snd

/-- Draw the fixed independent seed and run the literal physical block. -/
def parameterizedKernel : Kernel P (E d) :=
  (Kernel.prod Kernel.id (Kernel.const P (seedLaw d m))).map
    (parameterizedOutput d m f eta alpha gamma label a h x)

include hf hgamma hlabel ha hh hx in
/-- Probability is supplied by the actual seed law, with no assumed transition
oracle. -/
theorem parameterizedKernel_isMarkov :
    IsMarkovKernel (parameterizedKernel d m f eta alpha gamma label a h x) :=
  Kernel.IsMarkovKernel.map _
    (measurable_parameterizedOutput d m f eta alpha gamma label a h x
      hf hgamma hlabel ha hh hx)

include hf hgamma hlabel ha hh hx in
/-- Every row is exactly the existing physical output law, at the time-translated
drift and the re-centred guide. -/
theorem parameterizedKernel_apply (p : P) :
    parameterizedKernel d m f eta alpha gamma label a h x p =
      outputLaw d m (fun u y => f (label p) (a p + u) y) eta alpha (h p)
        (blockGuide d alpha (gamma (label p)) (a p) (x p)) := by
  have hm := measurable_parameterizedOutput d m f eta alpha gamma label a h x
    hf hgamma hlabel ha hh hx
  rw [parameterizedKernel, Kernel.map_apply _ hm, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map hm measurable_prodMk_left]
  rfl

include hf hgamma hlabel ha hh hx in
/-- The row written through the physical reference mean: the block's guide is the
conditional reference mean from its own starting point. -/
theorem parameterizedKernel_apply_referenceMean (p : P) :
    parameterizedKernel d m f eta alpha gamma label a h x p =
      outputLaw d m (fun u y => f (label p) (a p + u) y) eta alpha (h p)
        (fun u => referenceMean d alpha (gamma (label p)) (a p) (a p + u) (x p)) := by
  have hguide : (fun u => referenceMean d alpha (gamma (label p)) (a p) (a p + u) (x p))
      = blockGuide d alpha (gamma (label p)) (a p) (x p) :=
    funext fun u => (blockGuide_eq_referenceMean d alpha (gamma (label p)) (a p) (x p) u).symm
  rw [parameterizedKernel_apply d m f eta alpha gamma label a h x
    hf hgamma hlabel ha hh hx p, hguide]

/-- The full input parameter is retained literally, including all history labels. -/
def retainedParameterizedKernel : Kernel P (P × E d) :=
  (Kernel.prod Kernel.id (Kernel.const P (seedLaw d m))).map
    (fun q : P × Seed d m => (q.1, parameterizedOutput d m f eta alpha gamma label a h x q))

include hf hgamma hlabel ha hh hx in
theorem retainedParameterizedKernel_isMarkov :
    IsMarkovKernel (retainedParameterizedKernel d m f eta alpha gamma label a h x) :=
  Kernel.IsMarkovKernel.map _
    (measurable_fst.prodMk
      (measurable_parameterizedOutput d m f eta alpha gamma label a h x
        hf hgamma hlabel ha hh hx))

include hf hgamma hlabel ha hh hx in
/-- Pointwise retained-row formula under the same independent seed law. -/
theorem retainedParameterizedKernel_apply_seed (p : P) :
    retainedParameterizedKernel d m f eta alpha gamma label a h x p =
      (seedLaw d m).map (fun q =>
        (p, (execute d m (fun u y => f (label p) (a p + u) y) eta alpha (h p)
          (blockGuide d alpha (gamma (label p)) (a p) (x p)) q).2.1)) := by
  have hm := measurable_fst.prodMk
    (measurable_parameterizedOutput d m f eta alpha gamma label a h x
      hf hgamma hlabel ha hh hx)
  rw [retainedParameterizedKernel, Kernel.map_apply _ hm, Kernel.prod_apply,
    Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map hm measurable_prodMk_left]
  rfl

include hf hgamma hlabel ha hh hx in
/-- Retaining a parameter changes no local output law and does not average the
label. -/
theorem retainedParameterizedKernel_apply (p : P) :
    retainedParameterizedKernel d m f eta alpha gamma label a h x p =
      (outputLaw d m (fun u y => f (label p) (a p + u) y) eta alpha (h p)
        (blockGuide d alpha (gamma (label p)) (a p) (x p))).map (fun y => (p, y)) := by
  rw [retainedParameterizedKernel_apply_seed d m f eta alpha gamma label a h x
    hf hgamma hlabel ha hh hx]
  have hm : Measurable (fun q : Seed d m =>
      (execute d m (fun u y => f (label p) (a p + u) y) eta alpha (h p)
        (blockGuide d alpha (gamma (label p)) (a p) (x p)) q).2.1) :=
    (measurable_parameterizedOutput d m f eta alpha gamma label a h x
      hf hgamma hlabel ha hh hx).comp (measurable_prodMk_left (x := p))
  rw [outputLaw, Measure.map_map measurable_prodMk_left hm]
  rfl

end SqrtDiffusion.Simulation.PhysicalTime

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace SqrtDiffusion.Simulation.PhysicalTime

open OneCoin (E Seed seedLaw)

variable {Λ : Type*} [MeasurableSpace Λ]
variable (d m : ℕ) (f : Λ → ℝ → E d → E d) (eta alpha delta : ℝ) (gamma : Λ → ℝ → E d)

/-- One block of the equal-physical-block subdivision, as a kernel on the
subdivision's own parameter `BlockParam d Λ = Λ × ℝ × E d`: the retained label,
the block's absolute starting time and the previous block's endpoint. The block
length is the fixed `delta` of `PhysicalTimeSubdivisionProgram.subdivision`. -/
def blockKernel : Kernel (BlockParam d Λ) (E d) :=
  parameterizedKernel d m f eta alpha gamma Prod.fst (fun p => p.2.1)
    (fun _ => delta) (fun p => p.2.2)

/-- The same block kernel with the whole input parameter retained. -/
def retainedBlockKernel : Kernel (BlockParam d Λ) (BlockParam d Λ × E d) :=
  retainedParameterizedKernel d m f eta alpha gamma Prod.fst (fun p => p.2.1)
    (fun _ => delta) (fun p => p.2.2)

variable (hf : Measurable (fun p : (Λ × ℝ) × E d => f p.1.1 p.1.2 p.2))
variable (hgamma : Measurable (fun p : Λ × ℝ => gamma p.1 p.2))

include hf hgamma in
theorem blockKernel_isMarkov :
    IsMarkovKernel (blockKernel d m f eta alpha delta gamma) :=
  parameterizedKernel_isMarkov d m f eta alpha gamma _ _ _ _ hf hgamma
    measurable_fst measurable_snd.fst measurable_const measurable_snd.snd

include hf hgamma in
theorem retainedBlockKernel_isMarkov :
    IsMarkovKernel (retainedBlockKernel d m f eta alpha delta gamma) :=
  retainedParameterizedKernel_isMarkov d m f eta alpha gamma _ _ _ _ hf hgamma
    measurable_fst measurable_snd.fst measurable_const measurable_snd.snd

include hf hgamma in
/-- Each row is the physical output law of the head block of `subdivision`, run
from the retained parameter's absolute time and endpoint. -/
theorem blockKernel_apply (p : BlockParam d Λ) :
    blockKernel d m f eta alpha delta gamma p =
      outputLaw d m (fun u y => f p.1 (p.2.1 + u) y) eta alpha delta
        (blockGuide d alpha (gamma p.1) p.2.1 p.2.2) :=
  parameterizedKernel_apply d m f eta alpha gamma _ _ _ _ hf hgamma
    measurable_fst measurable_snd.fst measurable_const measurable_snd.snd p

include hf hgamma in
theorem retainedBlockKernel_apply (p : BlockParam d Λ) :
    retainedBlockKernel d m f eta alpha delta gamma p =
      (outputLaw d m (fun u y => f p.1 (p.2.1 + u) y) eta alpha delta
        (blockGuide d alpha (gamma p.1) p.2.1 p.2.2)).map (fun y => (p, y)) :=
  retainedParameterizedKernel_apply d m f eta alpha gamma _ _ _ _ hf hgamma
    measurable_fst measurable_snd.fst measurable_const measurable_snd.snd p

include hf hgamma in
/-- The row is the pushforward of the actual seed law under the literal head
block of `PhysicalTimeSubdivisionProgram.subdivision`. -/
theorem retainedBlockKernel_apply_seed (p : BlockParam d Λ) :
    retainedBlockKernel d m f eta alpha delta gamma p =
      (seedLaw d m).map (fun q =>
        (p, (execute d m (fun u y => f p.1 (p.2.1 + u) y) eta alpha delta
          (blockGuide d alpha (gamma p.1) p.2.1 p.2.2) q).2.1)) :=
  retainedParameterizedKernel_apply_seed d m f eta alpha gamma _ _ _ _ hf hgamma
    measurable_fst measurable_snd.fst measurable_const measurable_snd.snd p

end SqrtDiffusion.Simulation.PhysicalTime

