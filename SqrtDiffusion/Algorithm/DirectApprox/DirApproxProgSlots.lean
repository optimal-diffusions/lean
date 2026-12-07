import SqrtDiffusion.Algorithm.DirectApprox.DirApproxProgMeasurable
import SqrtDiffusion.Algorithm.RetainedAssembly.StagewiseFirstFailure

/-! # The probability space of the direct approximate coarse step: slots, ranks, flat seed family

The instantiation of the generic fresh-seed machinery (`RetainedAssembly/StagewiseSeeds.lean`,
`StagewiseFirstFailure.lean`, which are algorithm-free and are not reproved) for the direct coarse step.

`DirApproxCoarseSeeds` carries every Gaussian draw the step may read.  Its round-indexed families are
`ℕ`-indexed but only the rounds `k < K_Pic` are read (`dirApproxCoarseProgram_truncate`).  The draws are
modeled by the finite flat family `DirApproxFlat P ι = ∀ σ : DirApproxSlot P, DirApproxFiber σ` with one
independent standard Gaussian block per slot (a fresh draw the program may read) and the product law
`dirApproxSeedLaw`.  The slots are linearly ordered by execution rank (`dirApproxSlotLinearOrder`):

  starting covariance test, Euler look-ahead covariance test, mixed-time test,
  Picard node `(k, i, j)` (round `k`, panel `i`, node `j`; shared endpoints are never read),
  auxiliary covariance test `(k, p)`, validation node `(i, j)`.

There is no slot for the cache (it is the first probe of the starting test), the Euler look-ahead estimate
or the estimates at auxiliary points.  The stage-by-stage first-failure bookkeeping (the retained sets,
`approxAsm_fresh_fubini`, `approxAsm_union_fail_le`) applies to this slot type unchanged; the stage hook, the
virtual chain and the probability of the false decision events are not instantiated here
(`docs/implementation/T5-direct-approx-program.md`).
-/
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory ProbabilityTheory
open SqrtDiffusion.Algorithm.RetainedAssembly
universe u

/-- A slot is one fresh Gaussian draw of the coarse local step, named by the stage that reads it. -/
inductive DirApproxSlot (P : DirApproxParams) : Type
  | startCov | eulerCov | mixed
  | node (k : Fin P.K) (i j : Fin P.J)
  | auxCov (k : Fin P.K) (p : Posterior.HullIndex P.J)
  | validation (i : Fin P.J) (j : Fin (P.Nval + 1))
  deriving DecidableEq, Fintype

section Slots
variable (P : DirApproxParams)

/-- The execution rank of a slot: stage, round, sub-stage, position. -/
abbrev DirApproxRank := ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ

def dirApproxMkRank (a b c d : ℕ) : DirApproxRank := toLex (a, toLex (b, toLex (c, d)))

def dirApproxRank : DirApproxSlot P → DirApproxRank
  | .startCov => dirApproxMkRank 0 0 0 0
  | .eulerCov => dirApproxMkRank 0 0 0 1
  | .mixed => dirApproxMkRank 0 0 0 2
  | .node k i j => dirApproxMkRank 1 k.val 0 (finProdFinEquiv (i, j)).val
  | .auxCov k p => dirApproxMkRank 1 k.val 1 (coarseAuxOrdinal P.J p).val
  | .validation i j => dirApproxMkRank 2 0 0 (finProdFinEquiv (i, j)).val

theorem dirApproxRank_injective : Function.Injective (dirApproxRank P) := by
  intro a b h
  cases a <;> cases b <;>
    simp only [dirApproxRank, dirApproxMkRank, toLex_inj, Prod.mk.injEq] at h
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

instance dirApproxSlotLinearOrder (P : DirApproxParams) : LinearOrder (DirApproxSlot P) :=
  LinearOrder.lift' (dirApproxRank P) (dirApproxRank_injective P)

/-! ### Fibers and laws -/

section Fibers
variable (P : DirApproxParams) (ι : Type u) [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

abbrev DirApproxPairSeed := EuclideanSpace ℝ ι × EuclideanSpace ℝ ι
abbrev DirApproxCovSeed (J : ℕ) := EuclideanSpace ℝ ι × (Fin J → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)

@[reducible] def DirApproxFiber : DirApproxSlot P → Type u
  | .startCov => DirApproxCovSeed ι P.Jcov
  | .eulerCov => DirApproxCovSeed ι P.Jcov
  | .mixed => DirApproxPairSeed ι
  | .node _ _ _ => DirApproxPairSeed ι
  | .auxCov _ _ => DirApproxCovSeed ι P.Jcov
  | .validation _ _ => DirApproxPairSeed ι

instance dirApproxFiberSpace (σ : DirApproxSlot P) : MeasurableSpace (DirApproxFiber P ι σ) :=
  match σ with
  | .startCov => inferInstanceAs (MeasurableSpace (DirApproxCovSeed ι P.Jcov))
  | .eulerCov => inferInstanceAs (MeasurableSpace (DirApproxCovSeed ι P.Jcov))
  | .mixed => inferInstanceAs (MeasurableSpace (DirApproxPairSeed ι))
  | .node _ _ _ => inferInstanceAs (MeasurableSpace (DirApproxPairSeed ι))
  | .auxCov _ _ => inferInstanceAs (MeasurableSpace (DirApproxCovSeed ι P.Jcov))
  | .validation _ _ => inferInstanceAs (MeasurableSpace (DirApproxPairSeed ι))

/-- The law of a pair of independent standard Gaussians `(G₀, G₁)`. -/
def dirApproxGaussPair : Measure (DirApproxPairSeed ι) := (stdGaussian E).prod (stdGaussian E)

/-- The law of the anchor draw and `J` pairs of independent standard Gaussians. -/
def dirApproxGaussCov (J : ℕ) : Measure (DirApproxCovSeed ι J) :=
  (stdGaussian E).prod (Measure.pi fun _ : Fin J => dirApproxGaussPair ι)

def dirApproxLaw (σ : DirApproxSlot P) : Measure (DirApproxFiber P ι σ) :=
  match σ with
  | .startCov => dirApproxGaussCov ι P.Jcov
  | .eulerCov => dirApproxGaussCov ι P.Jcov
  | .mixed => dirApproxGaussPair ι
  | .node _ _ _ => dirApproxGaussPair ι
  | .auxCov _ _ => dirApproxGaussCov ι P.Jcov
  | .validation _ _ => dirApproxGaussPair ι

instance dirApproxGaussPair_prob : IsProbabilityMeasure (dirApproxGaussPair ι) := by
  unfold dirApproxGaussPair; infer_instance

instance dirApproxGaussCov_prob (J : ℕ) : IsProbabilityMeasure (dirApproxGaussCov ι J) := by
  unfold dirApproxGaussCov; infer_instance

instance dirApproxLaw_prob (σ : DirApproxSlot P) : IsProbabilityMeasure (dirApproxLaw P ι σ) := by
  cases σ <;> (unfold dirApproxLaw; infer_instance)

/-- The flat seed family. -/
abbrev DirApproxFlat := ∀ σ : DirApproxSlot P, DirApproxFiber P ι σ

def dirApproxSeedLaw : Measure (DirApproxFlat P ι) := Measure.pi (dirApproxLaw P ι)

instance dirApproxSeedLaw_prob : IsProbabilityMeasure (dirApproxSeedLaw P ι) := by
  unfold dirApproxSeedLaw; infer_instance

/-- **The fresh draw of every slot** (generic machinery, `approxAsm_measurePreserving_histFresh`): under the
product law the draw of slot `t` is a `dirApproxLaw`-draw independent of the starting point and of the draws
of earlier slots. -/
theorem dirApproxSlot_measurePreserving_histFresh {H : Type*} [MeasurableSpace H] (μ : Measure H)
    [IsFiniteMeasure μ] (t : DirApproxSlot P) :
    MeasurePreserving (approxAsmHistFresh (G := DirApproxFiber P ι) t)
      (μ.prod (dirApproxSeedLaw P ι))
      ((μ.prod (approxAsmPastLaw (dirApproxLaw P ι) t)).prod (dirApproxLaw P ι t)) :=
  approxAsm_measurePreserving_histFresh (dirApproxLaw P ι) μ t

end Fibers

/-! ### Flat seeds and actual seeds -/

section ToSeeds
variable {P : DirApproxParams} {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The actual seeds of the program read off a flat seed family on the first `K_Pic` rounds; the unread rounds
`k ≥ K_Pic` are set to zero. -/
def dirApproxToSeeds (f : DirApproxFlat P ι) : DirApproxCoarseSeeds P ι where
  startCov := f .startCov
  eulerCov := f .eulerCov
  mixed := f .mixed
  rounds k i j := if hk : k < P.K then f (.node ⟨k, hk⟩ i j) else 0
  auxCov k p := if hk : k < P.K then f (.auxCov ⟨k, hk⟩ p) else (0, fun _ => 0)
  residual i j := f (.validation i j)

/-- The flat seed family of actual seeds (forgetting the rounds `k ≥ K_Pic`). -/
def dirApproxOfSeeds (sd : DirApproxCoarseSeeds P ι) : DirApproxFlat P ι :=
  fun σ => match σ with
  | .startCov => sd.startCov
  | .eulerCov => sd.eulerCov
  | .mixed => sd.mixed
  | .node k i j => sd.rounds k i j
  | .auxCov k p => sd.auxCov k p
  | .validation i j => sd.residual i j

theorem dirApprox_ofSeeds_toSeeds (f : DirApproxFlat P ι) :
    dirApproxOfSeeds (dirApproxToSeeds f) = f := by
  funext σ
  cases σ <;> simp [dirApproxOfSeeds, dirApproxToSeeds]

variable (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ) (z : EuclideanSpace ℝ ι)
  (sd : DirApproxCoarseSeeds P ι)

/-- **The program reads only the first `K_Pic` rounds.**  Replacing every unread draw by zero does not change
the program. -/
theorem dirApproxCoarseProgram_truncate :
    dirApproxCoarseProgram P hJ hNv s h z sd =
      dirApproxCoarseProgram P hJ hNv s h z (dirApproxToSeeds (dirApproxOfSeeds sd)) :=
  dirApproxCoarseProgram_congr P hJ hNv s h z sd _ rfl rfl rfl
    (fun k hk => by funext i j; simp [dirApproxToSeeds, dirApproxOfSeeds, hk])
    (fun k hk => by funext p; simp [dirApproxToSeeds, dirApproxOfSeeds, hk]) rfl

end ToSeeds

/-! ### Measurability and laws of the coordinates -/

section Measurability
variable (P : DirApproxParams) {ι : Type u} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω]

theorem dirApprox_measurable_toSeeds_field {F : Ω → DirApproxFlat P ι} (hF : Measurable F)
    (σ : DirApproxSlot P) : Measurable (fun ω => F ω σ) :=
  (measurable_pi_apply σ).comp hF

/-- **The actual seeds are measurable in the flat seed family.** -/
theorem dirApprox_seedsMeasurable {F : Ω → DirApproxFlat P ι} (hF : Measurable F) :
    DirApproxSeedsMeasurable P (fun ω => dirApproxToSeeds (F ω)) where
  startCov := dirApprox_measurable_toSeeds_field P hF .startCov
  eulerCov := dirApprox_measurable_toSeeds_field P hF .eulerCov
  mixed := dirApprox_measurable_toSeeds_field P hF .mixed
  rounds k i j := by
    by_cases hk : k < P.K
    · simp only [dirApproxToSeeds, hk, dite_true]
      exact dirApprox_measurable_toSeeds_field P hF (.node ⟨k, hk⟩ i j)
    · simp only [dirApproxToSeeds, hk, dite_false]
      exact measurable_const
  auxCov k p := by
    by_cases hk : k < P.K
    · simp only [dirApproxToSeeds, hk, dite_true]
      exact dirApprox_measurable_toSeeds_field P hF (.auxCov ⟨k, hk⟩ p)
    · simp only [dirApproxToSeeds, hk, dite_false]
      exact measurable_const
  residual i j := dirApprox_measurable_toSeeds_field P hF (.validation i j)

/-- The law of the draw of every slot is its Gaussian law, and the other slots are integrated out. -/
theorem dirApprox_seedLaw_map_eval (σ : DirApproxSlot P) :
    (dirApproxSeedLaw P ι).map (fun f => f σ) = dirApproxLaw P ι σ :=
  (measurePreserving_eval (dirApproxLaw P ι) σ).map_eq

end Measurability

/-! ### Measurable starting point and flat seeds: the decision and the stored curve -/

section Decision
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ) {ι : Type u} [Fintype ι]
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
  (hscore : Measurable (Function.uncurry score))
  {H : Type*} [MeasurableSpace H] {z : H → EuclideanSpace ℝ ι} (hz : Measurable z)

include hscore hz in
/-- **The decision of the coarse step is measurable on `H × flat seeds`.** -/
theorem dirApprox_measurable_accepted :
    Measurable (fun q : H × DirApproxFlat P ι =>
      (dirApproxCoarsePotential P hJ hNv s h (z q.1) (dirApproxToSeeds q.2) score).accepted) :=
  dirApproxMeasurable_coarse_accepted score hscore P hJ hNv s h
    (z := fun q : H × DirApproxFlat P ι => z q.1) (sd := fun q => dirApproxToSeeds q.2)
    (hz.comp measurable_fst)
    (dirApprox_seedsMeasurable P (F := fun q : H × DirApproxFlat P ι => q.2) measurable_snd)

include hscore hz in
/-- **The stored predictor returned by the coarse step is measurable on `H × flat seeds`.** -/
theorem dirApprox_measurable_stored :
    Measurable (fun q : H × DirApproxFlat P ι =>
      (dirApproxCoarsePotential P hJ hNv s h (z q.1) (dirApproxToSeeds q.2) score).stored) :=
  dirApproxMeasurable_coarse_stored score hscore P hJ hNv s h
    (z := fun q : H × DirApproxFlat P ι => z q.1) (sd := fun q => dirApproxToSeeds q.2)
    (hz.comp measurable_fst)
    (dirApprox_seedsMeasurable P (F := fun q : H × DirApproxFlat P ι => q.2) measurable_snd)

end Decision

end SqrtDiffusion.Algorithm.Execution
