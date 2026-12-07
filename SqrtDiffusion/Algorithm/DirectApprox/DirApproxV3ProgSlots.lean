import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3ProgNoninterference
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxProgSlots

/-! # `main_upper_v3`: the probability space of the coarse step: slots, ranks, flat seed family

The instantiation of the generic fresh-seed machinery (`RetainedAssembly/StagewiseSeeds.lean`, `StagewiseFirstFailure.lean`) for
the v3 coarse step.  A slot is one fresh draw of the step, named by the stage that reads it, **now with a first slot `cache`**:
the raw evaluation `m̂_s(z)` is a score evaluation of the step but has no randomness, so its fibre is the trivial space with
the Dirac law.  The slots are linearly ordered by execution rank (`dirApproxV3SlotLinearOrder`):

  `cache`, starting covariance run, Euler look-ahead covariance run, mixed-time test, Picard node `(k, i, j)`
  (shared endpoints are never read), auxiliary covariance run `(k, p)`, validation node `(i, j)`.

The fibres are one Gaussian pair per probe, one Gaussian per Picard node and validation node, and a Gaussian pair for the mixed-time
test.  The stage-by-stage first-failure bookkeeping (`approxAsm_fresh_fubini`, `approxAsm_union_fail_le`) applies to this slot
type unchanged.
-/
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory ProbabilityTheory
open SqrtDiffusion.Algorithm.RetainedAssembly
universe u

/-- A slot is one fresh draw of the v3 coarse local step, named by the stage that reads it. -/
inductive DirApproxV3Slot (P : DirApproxParams) : Type
  | cache | startCov | eulerCov | mixed
  | node (k : Fin P.K) (i j : Fin P.J)
  | auxCov (k : Fin P.K) (p : Posterior.HullIndex P.J)
  | validation (i : Fin P.J) (j : Fin (P.Nval + 1))
  deriving DecidableEq, Fintype

section Slots
variable (P : DirApproxParams)

/-- The execution rank of a slot: stage, round, sub-stage, position. -/
def dirApproxV3Rank : DirApproxV3Slot P → DirApproxRank
  | .cache => dirApproxMkRank 0 0 0 0
  | .startCov => dirApproxMkRank 0 0 0 1
  | .eulerCov => dirApproxMkRank 0 0 0 2
  | .mixed => dirApproxMkRank 0 0 0 3
  | .node k i j => dirApproxMkRank 1 k.val 0 (finProdFinEquiv (i, j)).val
  | .auxCov k p => dirApproxMkRank 1 k.val 1 (coarseAuxOrdinal P.J p).val
  | .validation i j => dirApproxMkRank 2 0 0 (finProdFinEquiv (i, j)).val

theorem dirApproxV3Rank_injective : Function.Injective (dirApproxV3Rank P) := by
  intro a b h
  cases a <;> cases b <;>
    simp only [dirApproxV3Rank, dirApproxMkRank, toLex_inj, Prod.mk.injEq] at h
  all_goals first
    | rfl
    | (exfalso; simp at h; done)
    | (obtain ⟨-, h1, -, h2⟩ := h
       obtain rfl := Fin.ext h1
       have h3 := finProdFinEquiv.injective (Fin.ext h2)
       rw [Prod.mk.injEq] at h3
       obtain ⟨rfl, rfl⟩ := h3
       rfl)
    | (obtain ⟨-, h1, -, h2⟩ := h
       obtain rfl := Fin.ext h1
       congr 1
       exact (coarseAuxOrdinal P.J).injective (Fin.ext h2))
    | (obtain ⟨-, -, -, h2⟩ := h
       have h3 := finProdFinEquiv.injective (Fin.ext h2)
       rw [Prod.mk.injEq] at h3
       obtain ⟨rfl, rfl⟩ := h3
       rfl)

end Slots

instance dirApproxV3SlotLinearOrder (P : DirApproxParams) : LinearOrder (DirApproxV3Slot P) :=
  LinearOrder.lift' (dirApproxV3Rank P) (dirApproxV3Rank_injective P)

/-! ### Fibers and laws -/

section Fibers
variable (P : DirApproxParams) (ι : Type u) [Fintype ι]

/-- The draw of a slot: nothing for the cache, a Gaussian for a node or validation node, Gaussian pairs for the probes and the
mixed-time test. -/
@[reducible] def DirApproxV3Fiber : DirApproxV3Slot P → Type u
  | .cache => PUnit
  | .startCov => Fin P.Jcov → DirApproxPairSeed ι
  | .eulerCov => Fin P.Jcov → DirApproxPairSeed ι
  | .mixed => DirApproxPairSeed ι
  | .node _ _ _ => EuclideanSpace ℝ ι
  | .auxCov _ _ => Fin P.Jcov → DirApproxPairSeed ι
  | .validation _ _ => EuclideanSpace ℝ ι

instance dirApproxV3FiberSpace (σ : DirApproxV3Slot P) : MeasurableSpace (DirApproxV3Fiber P ι σ) :=
  match σ with
  | .cache => inferInstanceAs (MeasurableSpace PUnit)
  | .startCov => inferInstanceAs (MeasurableSpace (Fin P.Jcov → DirApproxPairSeed ι))
  | .eulerCov => inferInstanceAs (MeasurableSpace (Fin P.Jcov → DirApproxPairSeed ι))
  | .mixed => inferInstanceAs (MeasurableSpace (DirApproxPairSeed ι))
  | .node _ _ _ => inferInstanceAs (MeasurableSpace (EuclideanSpace ℝ ι))
  | .auxCov _ _ => inferInstanceAs (MeasurableSpace (Fin P.Jcov → DirApproxPairSeed ι))
  | .validation _ _ => inferInstanceAs (MeasurableSpace (EuclideanSpace ℝ ι))

/-- The law of `J_cov` independent pairs of standard Gaussians. -/
def dirApproxV3GaussProbes (J : ℕ) : Measure (Fin J → DirApproxPairSeed ι) :=
  Measure.pi fun _ : Fin J => dirApproxGaussPair ι

def dirApproxV3Law (σ : DirApproxV3Slot P) : Measure (DirApproxV3Fiber P ι σ) :=
  match σ with
  | .cache => Measure.dirac PUnit.unit
  | .startCov => dirApproxV3GaussProbes ι P.Jcov
  | .eulerCov => dirApproxV3GaussProbes ι P.Jcov
  | .mixed => dirApproxGaussPair ι
  | .node _ _ _ => stdGaussian (EuclideanSpace ℝ ι)
  | .auxCov _ _ => dirApproxV3GaussProbes ι P.Jcov
  | .validation _ _ => stdGaussian (EuclideanSpace ℝ ι)

instance dirApproxV3GaussProbes_prob (J : ℕ) : IsProbabilityMeasure (dirApproxV3GaussProbes ι J) := by
  unfold dirApproxV3GaussProbes; infer_instance

instance dirApproxV3Law_prob (σ : DirApproxV3Slot P) : IsProbabilityMeasure (dirApproxV3Law P ι σ) := by
  cases σ <;> (unfold dirApproxV3Law; infer_instance)

/-- The flat seed family. -/
abbrev DirApproxV3Flat := ∀ σ : DirApproxV3Slot P, DirApproxV3Fiber P ι σ

def dirApproxV3SeedLaw : Measure (DirApproxV3Flat P ι) := Measure.pi (dirApproxV3Law P ι)

instance dirApproxV3SeedLaw_prob : IsProbabilityMeasure (dirApproxV3SeedLaw P ι) := by
  unfold dirApproxV3SeedLaw; infer_instance

/-- **The fresh draw of every slot** (generic machinery, `approxAsm_measurePreserving_histFresh`): under the product law the draw
of slot `t` is a `dirApproxV3Law`-draw independent of the starting point and of the draws of earlier slots. -/
theorem dirApproxV3Slot_measurePreserving_histFresh {H : Type*} [MeasurableSpace H] (μ : Measure H)
    [IsFiniteMeasure μ] (t : DirApproxV3Slot P) :
    MeasurePreserving (approxAsmHistFresh (G := DirApproxV3Fiber P ι) t)
      (μ.prod (dirApproxV3SeedLaw P ι))
      ((μ.prod (approxAsmPastLaw (dirApproxV3Law P ι) t)).prod (dirApproxV3Law P ι t)) :=
  approxAsm_measurePreserving_histFresh (dirApproxV3Law P ι) μ t

end Fibers

/-! ### Flat seeds and actual seeds -/

section ToSeeds
variable {P : DirApproxParams} {ι : Type u} [Fintype ι]

/-- The actual seeds of the program read off a flat seed family on the first `K_Pic` rounds; the unread rounds `k ≥ K_Pic` are
set to zero. -/
def dirApproxV3ToSeeds (f : DirApproxV3Flat P ι) : DirApproxV3Seeds P ι where
  startCov := f .startCov
  eulerCov := f .eulerCov
  mixed := f .mixed
  rounds k i j := if hk : k < P.K then f (.node ⟨k, hk⟩ i j) else 0
  auxCov k p := if hk : k < P.K then f (.auxCov ⟨k, hk⟩ p) else fun _ => (0, 0)
  residual i j := f (.validation i j)

/-- The flat seed family of actual seeds (forgetting the rounds `k ≥ K_Pic`). -/
def dirApproxV3OfSeeds (sd : DirApproxV3Seeds P ι) : DirApproxV3Flat P ι :=
  fun σ => match σ with
  | .cache => PUnit.unit
  | .startCov => sd.startCov
  | .eulerCov => sd.eulerCov
  | .mixed => sd.mixed
  | .node k i j => sd.rounds k i j
  | .auxCov k p => sd.auxCov k p
  | .validation i j => sd.residual i j

theorem dirApproxV3_ofSeeds_toSeeds (f : DirApproxV3Flat P ι) :
    dirApproxV3OfSeeds (dirApproxV3ToSeeds f) = f := by
  funext σ
  cases σ <;> simp [dirApproxV3OfSeeds, dirApproxV3ToSeeds]

variable (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ) (z : EuclideanSpace ℝ ι)
  (sd : DirApproxV3Seeds P ι)

/-- **The program reads only the first `K_Pic` rounds.**  Replacing every unread draw by zero does not change the program. -/
theorem dirApproxV3CoarseProgram_truncate :
    dirApproxV3CoarseProgram P hJ hNv s h z sd =
      dirApproxV3CoarseProgram P hJ hNv s h z (dirApproxV3ToSeeds (dirApproxV3OfSeeds sd)) :=
  dirApproxV3CoarseProgram_congr P hJ hNv s h z sd _ rfl rfl rfl
    (fun k hk => by funext i j; simp [dirApproxV3ToSeeds, dirApproxV3OfSeeds, hk])
    (fun k hk => by funext p; simp [dirApproxV3ToSeeds, dirApproxV3OfSeeds, hk]) rfl

end ToSeeds

/-! ### Laws of the coordinates -/

section Measurability
variable (P : DirApproxParams) {ι : Type u} [Fintype ι]

/-- The law of the draw of every slot is its law, and the other slots are integrated out. -/
theorem dirApproxV3_seedLaw_map_eval (σ : DirApproxV3Slot P) :
    (dirApproxV3SeedLaw P ι).map (fun f => f σ) = dirApproxV3Law P ι σ :=
  (measurePreserving_eval (dirApproxV3Law P ι) σ).map_eq

end Measurability

end SqrtDiffusion.Algorithm.Execution
