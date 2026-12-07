import SqrtDiffusion.Algorithm.V3GridSchedule
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLFirstExc
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLBoundaryStep
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLProgMeasurable
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! # The v3 sampler: items of the adaptive partition and the record of one round

`docs/implementation/V3-sampler.md`; `top_down_proof.tex`, Section 3.1 (*The adaptive loop*, Algorithm `alg:sampler`).

The partition `𝒯` of the adaptive loop only ever contains one *current* interval at the current time `s` and unrefined
intervals to its right.  The current interval is a coded `Item`:

* `(0, i, n)`: the coarse potential interval `⟨i, n⟩ : Σ _ : ℕ, ℕ` of `V3Grid.ofReference S.sched`;
* `(1, b, 0)`: the boundary interval `b`;
* `(2, 0, 0)`: `done`.

After an accepted interval, the interval of `𝒯` starting at its right endpoint is the unrefined right sibling of an
ancestor, or the next root, or the first boundary interval, or the next boundary interval (`nextItem`).  After a
rejected coarse interval of length `> 2 h_f` it is the left half (`leftChild`).

The record `Rec S` of one round is `(phase, cur, z, Q, halt, exc, dflt, sd)`:

* `phase`: what the next round does (`0` initialization, `1` predictor and tests of the budget rule and the local step,
  `2` corrector, `3` halting, `4` end);
* `cur`: the current interval; `z`: the current state at the time `start cur`;
* `Q`: the number of reservations of `A_loc` made so far (the query count is `A_loc · Q`);
* `halt`: `0`, `1` (budget exhausted) or `2` (rejection of a coarse step of length at most `2 h_f`);
* `exc`: the first exception has occurred (a step whose history is in the per-step exception);
* `dflt`: the default output `0` has been returned (implementation only);
* `sd`: the seeds of the predictor and tests of the current step.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal Classical

namespace SqrtDiffusion.Algorithm.V3Sampler

open SqrtDiffusion SqrtDiffusion.Algorithm SqrtDiffusion.Algorithm.DirectApprox SqrtDiffusion.Parameters
  SqrtDiffusion.Algorithm.Execution

section Instances

instance fiberStdBorel (P : DirApproxParams) (ι : Type) [Fintype ι] (σ : DirApproxV3KLSlot P) :
    StandardBorelSpace (DirApproxV3KLFiber P ι σ) := by
  cases σ
  · exact (inferInstance : StandardBorelSpace PUnit)
  all_goals first
    | exact (inferInstance : StandardBorelSpace (Fin P.Jcov → EuclideanSpace ℝ ι))
    | exact (inferInstance : StandardBorelSpace (EuclideanSpace ℝ ι))

instance fiberInhabited (P : DirApproxParams) (ι : Type) [Fintype ι] (σ : DirApproxV3KLSlot P) :
    Inhabited (DirApproxV3KLFiber P ι σ) := by
  cases σ
  · exact (inferInstance : Inhabited PUnit)
  all_goals first
    | exact (inferInstance : Inhabited (Fin P.Jcov → EuclideanSpace ℝ ι))
    | exact (inferInstance : Inhabited (EuclideanSpace ℝ ι))

end Instances

variable (S : DirApproxSchedData)

/-- The state space `ℝ^d`. -/
abbrev Pt : Type := EuclideanSpace ℝ (Fin S.data.d)

/-- The deterministic grid. -/
abbrev Gr : V3Grid := V3Grid.ofReference S.sched

/-- The seeds of the predictor and tests of a coarse step, for every coarse depth `i < D`. -/
abbrev Seeds : Type :=
  ∀ i : Fin (Gr S).fineDepth, DirApproxV3KLFlat (schedParams S ((Gr S).mesh i)) (Fin S.data.d)

/-- The law of the seeds: independent seeds at every depth. -/
def seedLaw : Measure (Seeds S) :=
  Measure.pi fun i : Fin (Gr S).fineDepth =>
    dirApproxV3KLSeedLaw (schedParams S ((Gr S).mesh i)) (Fin S.data.d)

instance : IsProbabilityMeasure (seedLaw S) := by
  unfold seedLaw
  infer_instance

/-- The seeds of a coarse step at depth `p.1`. -/
def seedAt (sd : Seeds S) (p : Σ _ : ℕ, ℕ) : DirApproxV3KLFlat (schedParams S ((Gr S).mesh p.1)) (Fin S.data.d) :=
  if hp : p.1 < (Gr S).fineDepth then sd ⟨p.1, hp⟩ else default

instance : Inhabited (Seeds S) := ⟨fun _ => default⟩

/-- A coded interval of the partition: `(0, i, n)` coarse, `(1, b, 0)` boundary, `(2, 0, 0)` done. -/
abbrev Item : Type := ℕ × ℕ × ℕ

namespace Item

/-- The coarse interval `⟨i, n⟩`. -/
def coarse (p : Σ _ : ℕ, ℕ) : Item := (0, p.1, p.2)

/-- The boundary interval `b`. -/
def bnd (b : ℕ) : Item := (1, b, 0)

/-- No interval left. -/
def done : Item := (2, 0, 0)

/-- The coarse interval coded by an item. -/
def toCoarse (c : Item) : Σ _ : ℕ, ℕ := ⟨c.2.1, c.2.2⟩

/-- An item is *valid* if it is a potential interval of the grid. -/
def valid (c : Item) : Prop :=
  (c.1 = 0 ∧ toCoarse c ∈ (Gr S).coarse) ∨ (c.1 = 1 ∧ c.2.1 < (Gr S).boundaryCount ∧ c.2.2 = 0)

/-- The starting time of an item (`u_max` for the invalid ones and `done`). -/
def start (c : Item) : ℝ :=
  if valid S c then (if c.1 = 0 then (Gr S).start (toCoarse c) else ((Gr S).boundaryPiece c.2.1).left)
  else (Gr S).uMax

/-- The right endpoint of an item (`u_max` for the invalid ones and `done`). -/
def stop (c : Item) : ℝ :=
  if valid S c then (if c.1 = 0 then (Gr S).stop (toCoarse c) else ((Gr S).boundaryPiece c.2.1).right)
  else (Gr S).uMax

/-- The interval of `𝒯` starting at the right endpoint of an accepted item. -/
def next (c : Item) : Item :=
  if c.1 = 0 then
    (if c.2.1 - min (padicValNat 2 (c.2.2 + 1)) c.2.1 = 0 ∧
        (Gr S).rootCount ≤ (c.2.2 + 1) / 2 ^ (min (padicValNat 2 (c.2.2 + 1)) c.2.1) then bnd 0
     else (0, c.2.1 - min (padicValNat 2 (c.2.2 + 1)) c.2.1,
       (c.2.2 + 1) / 2 ^ (min (padicValNat 2 (c.2.2 + 1)) c.2.1)))
  else if c.1 = 1 then (if c.2.1 + 1 < (Gr S).boundaryCount then bnd (c.2.1 + 1) else done)
  else done

/-- The first item of the initial partition. -/
def init : Item := if 0 < (Gr S).rootCount then coarse ⟨0, 0⟩ else bnd 0

/-- The left half of a coarse item. -/
def left (c : Item) : Item := (0, c.2.1 + 1, 2 * c.2.2)

/-- The depth-`i` mesh of a coarse item is above `2 h_f`: a rejection refines it. -/
def refinable (c : Item) : Prop := 2 * S.hF < (Gr S).mesh c.2.1

end Item

/-- The record of one round: `(phase, cur, z, Q, halt, exc, dflt, sd)`. -/
abbrev Rec : Type := ℕ × Item × Pt S × ℕ × ℕ × Bool × Bool × Seeds S

namespace Rec
variable {S}
/-- What the next round does. -/
abbrev phase (r : Rec S) : ℕ := r.1
abbrev cur (r : Rec S) : Item := r.2.1
abbrev z (r : Rec S) : Pt S := r.2.2.1
abbrev Q (r : Rec S) : ℕ := r.2.2.2.1
abbrev halt (r : Rec S) : ℕ := r.2.2.2.2.1
abbrev exc (r : Rec S) : Bool := r.2.2.2.2.2.1
abbrev dflt (r : Rec S) : Bool := r.2.2.2.2.2.2.1
abbrev sd (r : Rec S) : Seeds S := r.2.2.2.2.2.2.2

/-- Build a record. -/
abbrev mk (ph : ℕ) (c : Item) (z : Pt S) (Q halt : ℕ) (exc dflt : Bool) (sd : Seeds S) : Rec S :=
  (ph, c, z, Q, halt, exc, dflt, sd)

end Rec

instance : Inhabited (Rec S) := ⟨Rec.mk 0 Item.done 0 0 0 false false default⟩

instance : MeasurableSpace.CountablyGenerated (Rec S) := inferInstance

end SqrtDiffusion.Algorithm.V3Sampler
