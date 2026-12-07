import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLProgAccepted
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3ProgSlots

/-! # `main_upper_v3` with the forward KL stage: the probability space of the coarse step

Slots, ranks and the flat seed family for the coarse step with the forward KL stage, in the style of `DirApproxV3ProgSlots.lean`.  A
slot is one fresh draw of the step, named by the stage that reads it.  The slots are linearly ordered by execution rank
(`dirApproxV3KLSlotLinearOrder`):

  `cache`, starting covariance run (`j = 0`), Euler second moment tests `eulerCov l` (the point `j = l + 1`, `l < J + 1`; the
  last slot is the Euler look-ahead), Picard node `(k, i, j)`, auxiliary covariance run `(k, p)`, validation node `(i, j)`.

There is **no mixed-time slot and no slot for the forward KL test**: the KL test reads the stored arrays only, so its decision
closes at the last Euler slot (`dirApproxV3KLDecision`).  The fibres are `PUnit` for the cache, one standard Gaussian vector
`G_{j,i}` per probe (the program reads the antithetic pair `(G, -G)`), and one Gaussian per node and validation node.
-/
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory ProbabilityTheory
open SqrtDiffusion.Algorithm.RetainedAssembly
universe u

/-- A slot is one fresh draw of the coarse local step with the forward KL stage, named by the stage that reads it. -/
inductive DirApproxV3KLSlot (P : DirApproxParams) : Type
  | cache | startCov
  | eulerCov (l : Fin (P.J + 1))
  | node (k : Fin P.K) (i j : Fin P.J)
  | auxCov (k : Fin P.K) (p : Posterior.HullIndex P.J)
  | validation (i : Fin P.J) (j : Fin (P.Nval + 1))
  deriving DecidableEq, Fintype

section Slots
variable (P : DirApproxParams)

/-- The execution rank of a slot: stage, round, sub-stage, position. -/
def dirApproxV3KLRank : DirApproxV3KLSlot P → DirApproxRank
  | .cache => dirApproxMkRank 0 0 0 0
  | .startCov => dirApproxMkRank 0 0 0 1
  | .eulerCov l => dirApproxMkRank 0 0 1 l.val
  | .node k i j => dirApproxMkRank 1 k.val 0 (finProdFinEquiv (i, j)).val
  | .auxCov k p => dirApproxMkRank 1 k.val 1 (coarseAuxOrdinal P.J p).val
  | .validation i j => dirApproxMkRank 2 0 0 (finProdFinEquiv (i, j)).val

theorem dirApproxV3KLRank_injective : Function.Injective (dirApproxV3KLRank P) := by
  intro a b h
  cases a <;> cases b <;>
    simp only [dirApproxV3KLRank, dirApproxMkRank, toLex_inj, Prod.mk.injEq] at h
  all_goals first
    | rfl
    | (exfalso; simp at h; done)
    | (obtain ⟨-, -, -, h2⟩ := h
       congr 1
       exact Fin.ext h2)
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

instance dirApproxV3KLSlotLinearOrder (P : DirApproxParams) : LinearOrder (DirApproxV3KLSlot P) :=
  LinearOrder.lift' (dirApproxV3KLRank P) (dirApproxV3KLRank_injective P)

/-! ### Fibers and laws -/

section Fibers
variable (P : DirApproxParams) (ι : Type u) [Fintype ι]

/-- The draw of a slot: nothing for the cache, `J_cov` Gaussian directions for a probe stage, a Gaussian for a node or
validation node. -/
@[reducible] def DirApproxV3KLFiber : DirApproxV3KLSlot P → Type u
  | .cache => PUnit
  | .startCov => Fin P.Jcov → EuclideanSpace ℝ ι
  | .eulerCov _ => Fin P.Jcov → EuclideanSpace ℝ ι
  | .node _ _ _ => EuclideanSpace ℝ ι
  | .auxCov _ _ => Fin P.Jcov → EuclideanSpace ℝ ι
  | .validation _ _ => EuclideanSpace ℝ ι

instance dirApproxV3KLFiberSpace (σ : DirApproxV3KLSlot P) : MeasurableSpace (DirApproxV3KLFiber P ι σ) :=
  match σ with
  | .cache => inferInstanceAs (MeasurableSpace PUnit)
  | .startCov => inferInstanceAs (MeasurableSpace (Fin P.Jcov → EuclideanSpace ℝ ι))
  | .eulerCov _ => inferInstanceAs (MeasurableSpace (Fin P.Jcov → EuclideanSpace ℝ ι))
  | .node _ _ _ => inferInstanceAs (MeasurableSpace (EuclideanSpace ℝ ι))
  | .auxCov _ _ => inferInstanceAs (MeasurableSpace (Fin P.Jcov → EuclideanSpace ℝ ι))
  | .validation _ _ => inferInstanceAs (MeasurableSpace (EuclideanSpace ℝ ι))

/-- The law of `J_cov` independent standard Gaussian directions. -/
def dirApproxV3KLGaussProbes (J : ℕ) : Measure (Fin J → EuclideanSpace ℝ ι) :=
  Measure.pi fun _ : Fin J => stdGaussian (EuclideanSpace ℝ ι)

def dirApproxV3KLLaw (σ : DirApproxV3KLSlot P) : Measure (DirApproxV3KLFiber P ι σ) :=
  match σ with
  | .cache => Measure.dirac PUnit.unit
  | .startCov => dirApproxV3KLGaussProbes ι P.Jcov
  | .eulerCov _ => dirApproxV3KLGaussProbes ι P.Jcov
  | .node _ _ _ => stdGaussian (EuclideanSpace ℝ ι)
  | .auxCov _ _ => dirApproxV3KLGaussProbes ι P.Jcov
  | .validation _ _ => stdGaussian (EuclideanSpace ℝ ι)

instance dirApproxV3KLGaussProbes_prob (J : ℕ) : IsProbabilityMeasure (dirApproxV3KLGaussProbes ι J) := by
  unfold dirApproxV3KLGaussProbes; infer_instance

instance dirApproxV3KLLaw_prob (σ : DirApproxV3KLSlot P) : IsProbabilityMeasure (dirApproxV3KLLaw P ι σ) := by
  cases σ <;> (unfold dirApproxV3KLLaw; infer_instance)

/-- The flat seed family. -/
abbrev DirApproxV3KLFlat := ∀ σ : DirApproxV3KLSlot P, DirApproxV3KLFiber P ι σ

def dirApproxV3KLSeedLaw : Measure (DirApproxV3KLFlat P ι) := Measure.pi (dirApproxV3KLLaw P ι)

instance dirApproxV3KLSeedLaw_prob : IsProbabilityMeasure (dirApproxV3KLSeedLaw P ι) := by
  unfold dirApproxV3KLSeedLaw; infer_instance

/-- **The fresh draw of every slot** (generic machinery, `approxAsm_measurePreserving_histFresh`): under the product law the draw
of slot `t` is a `dirApproxV3KLLaw`-draw independent of the starting point and of the draws of earlier slots. -/
theorem dirApproxV3KLSlot_measurePreserving_histFresh {H : Type*} [MeasurableSpace H] (μ : Measure H)
    [IsFiniteMeasure μ] (t : DirApproxV3KLSlot P) :
    MeasurePreserving (approxAsmHistFresh (G := DirApproxV3KLFiber P ι) t)
      (μ.prod (dirApproxV3KLSeedLaw P ι))
      ((μ.prod (approxAsmPastLaw (dirApproxV3KLLaw P ι) t)).prod (dirApproxV3KLLaw P ι t)) :=
  approxAsm_measurePreserving_histFresh (dirApproxV3KLLaw P ι) μ t

end Fibers

/-! ### Flat seeds and actual seeds -/

section ToSeeds
variable {P : DirApproxParams} {ι : Type u} [Fintype ι]

/-- The actual seeds of the program read off a flat seed family on the first `K_Pic` rounds; the unread rounds `k ≥ K_Pic` are
set to zero.  The direction `G_{j,i}` is the `i`-th direction of the slot `startCov` at `j = 0` and of the slot `eulerCov (j-1)`
for `j ≥ 1`. -/
def dirApproxV3KLToSeeds (f : DirApproxV3KLFlat P ι) : DirApproxV3KLSeeds P ι where
  gauss i j := Fin.cases (f .startCov i) (fun l => f (.eulerCov l) i) j
  rounds k i j := if hk : k < P.K then f (.node ⟨k, hk⟩ i j) else 0
  auxGauss k p := if hk : k < P.K then f (.auxCov ⟨k, hk⟩ p) else fun _ => 0
  residual i j := f (.validation i j)

/-- The flat seed family of actual seeds (forgetting the rounds `k ≥ K_Pic`). -/
def dirApproxV3KLOfSeeds (sd : DirApproxV3KLSeeds P ι) : DirApproxV3KLFlat P ι :=
  fun σ => match σ with
  | .cache => PUnit.unit
  | .startCov => fun i => sd.gauss i 0
  | .eulerCov l => fun i => sd.gauss i l.succ
  | .node k i j => sd.rounds k i j
  | .auxCov k p => sd.auxGauss k p
  | .validation i j => sd.residual i j

theorem dirApproxV3KL_ofSeeds_toSeeds (f : DirApproxV3KLFlat P ι) :
    dirApproxV3KLOfSeeds (dirApproxV3KLToSeeds f) = f := by
  funext σ
  cases σ <;> simp [dirApproxV3KLOfSeeds, dirApproxV3KLToSeeds]

variable (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ) (z : EuclideanSpace ℝ ι)
  (sd : DirApproxV3KLSeeds P ι)

end ToSeeds

/-! ### Laws of the coordinates -/

section Measurability
variable (P : DirApproxParams) {ι : Type u} [Fintype ι]

/-- The law of the draw of every slot is its law, and the other slots are integrated out. -/
theorem dirApproxV3KL_seedLaw_map_eval (σ : DirApproxV3KLSlot P) :
    (dirApproxV3KLSeedLaw P ι).map (fun f => f σ) = dirApproxV3KLLaw P ι σ :=
  (measurePreserving_eval (dirApproxV3KLLaw P ι) σ).map_eq

end Measurability

end SqrtDiffusion.Algorithm.Execution
