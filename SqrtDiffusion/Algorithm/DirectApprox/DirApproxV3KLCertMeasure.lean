import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLCertGood
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxCertGoodMeasure

/-!
# `main_upper_v3` with the forward KL program: measurability, dependence and the union bound over the second moment slots

Retarget of `DirApproxCertGoodMeasure.lean` (plan: `docs/implementation/T5-v3-kl-chain.md`, Section 1.2).  The false acceptance
events `dirKLFlag` of the slots of the coarse step with the forward KL stage are measurable, depend only on the starting point and
the draws up to their own slot, and enter the generic first-failure accounting `approxAsm_union_fail_le` unchanged:

* `dirKL_measurableSet_conclSet`, `dirKL_dependsThrough_conclSet`: the conclusion at `σ` is measurable and reads `z` and the draws
  of the slots `≤ σ` (the cache and the Euler points read no draw at all);
* `dirKL_measurableSet_flag`, `dirKL_dependsThrough_flag`, `dirKL_union_flag_le`: the union bound
  `(μ ⊗ ν)(⋃_σ reach σ ∩ flag σ) ≤ ∑_σ δ_σ (μ ⊗ ν)(retained set of σ)`;
* `dirKL_measurableSet_klFlag`: the false acceptance event of the forward KL test is measurable (its probability is a global
  bound, `DirApproxV3KLPropKL.lean`);
* `dirKL_slice_le_of_sound`: stage budget from a soundness statement.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory InformationTheory
open scoped RealInnerProductSpace ENNReal BigOperators

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Algorithm.Execution
open SqrtDiffusion.Algorithm.RetainedAssembly
universe u

/-! ### Measurability of the virtual chain -/

section Meas

variable {ι : Type u} [Fintype ι]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hscore : Measurable (Function.uncurry score))

include hscore

theorem dirKL_measurable_cache :
    Measurable (fun q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι => dirApproxV3Cache score s q.1) :=
  dirApproxV3Measurable_cache score hscore s measurable_fst

theorem dirKL_measurable_eulerPoint (j : Fin (P.J + 2)) :
    Measurable (fun q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι =>
      dirApproxV3KLPoint P h q.1 (dirApproxV3Cache score s q.1) j) := by
  have hc := dirKL_measurable_cache P s score hscore (ι := ι)
  unfold dirApproxV3KLPoint Tests.approxKLPoint
  exact measurable_fst.add (hc.const_smul (Tests.approxKLScale (Real.exp (3 * h)) P.J j - 1))

theorem dirKL_measurable_lookAheadPoint :
    Measurable (fun q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι =>
      Tests.cachedEulerPoint q.1 (dirApproxV3Cache score s q.1) (Real.exp (3 * h))) := by
  have hc := dirKL_measurable_cache P s score hscore (ι := ι)
  unfold Tests.cachedEulerPoint
  exact measurable_fst.add (hc.const_smul (Real.exp (3 * h) - 1))

theorem dirKL_measurable_auxPoint (k : ℕ) (p : Posterior.HullIndex P.J) :
    Measurable (fun q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι =>
      dirApproxV3VAuxPoint P hJ s h score q.1 (dirApproxV3KLToSeeds q.2).toV3 k p) := by
  have hsd := dirApproxV3KL_seedsMeasurable_prod (P := P) (ι := ι)
  have hc := dirKL_measurable_cache P s score hscore (ι := ι)
  have hrd : Measurable (fun q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι =>
      dirApproxV3VRoundData P hJ s h score q.1 (dirApproxV3KLToSeeds q.2).toV3 k) :=
    dirApproxV3Measurable_roundData score hscore hJ s h P.a measurable_fst hc
      (dirApproxV3Measurable_storedRecurrence score hscore hJ s h P.a measurable_fst hc
        (g := fun q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι => (dirApproxV3KLToSeeds q.2).toV3.rounds)
        (fun k i j => hsd.rounds k i j) k)
      (g := fun q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι => (dirApproxV3KLToSeeds q.2).toV3.rounds k)
      (fun i j => hsd.rounds k i j)
  unfold dirApproxV3VAuxPoint dirApproxAuxQueryPoint Tests.cachedEulerPoint
  exact (measurable_fst.add (hc.const_smul (Real.exp (3 * h) - 1))).add
    ((measurable_coarseCoefficient hJ hrd p.1.1 p.1.2).const_smul
      (Posterior.hullAuxSign p.2 * (P.Cstar * h * (P.J : ℝ) ^ 2 * P.ρ ^ p.1.2.val)))

/-- The decision of the forward KL test is measurable. -/
theorem dirKL_measurable_klDecision :
    Measurable (fun q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι =>
      dirApproxV3KLVKLDecision P s h score q.1 (dirApproxV3KLToSeeds q.2)) := by
  have hc := dirKL_measurable_cache P s score hscore (ι := ι)
  simp only [dirApproxV3KLVKLDecision_eq_field score P]
  exact approxMeasurable_accepts (dirApproxV3KLMeasurable_fieldStatistic score hscore s _ P.a P.J P.Jcov
    measurable_fst hc (fun i j => dirApproxV3KL_measurable_gauss P (F := fun q : EuclideanSpace ℝ ι ×
      DirApproxV3KLFlat P ι => q.2) measurable_snd i j)) _ _

end Meas

/-! ### Conclusion and flag sets -/

section Sets

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (Ec k0 : ℝ)

include hJ in
theorem dirKL_measurableSet_conclSet (hscore : Measurable (Function.uncurry score))
    (σ : DirApproxV3KLSlot P) : MeasurableSet (dirKLConclSet prior P hJ s h score Ec σ) := by
  have hc := dirKL_measurable_cache P s score hscore (ι := ι)
  cases σ with
  | cache =>
    have h2 : Measurable (fun q : (EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι) => ‖dirApproxV3Cache score s q.1 - Channel.posteriorMean prior s q.1‖) :=
      (hc.sub (RetainedComparison.approxAsm_measurable_posteriorMean prior s measurable_fst)).norm
    exact measurableSet_le h2 measurable_const
  | startCov =>
    exact measurableSet_le (RetainedComparison.approxAsm_measurable_covFrob prior s measurable_fst)
      measurable_const
  | eulerCov l =>
    exact measurableSet_le (dirCert_measurable_momTarget prior s _ hc
      (dirKL_measurable_eulerPoint P s h score hscore l.succ)) measurable_const
  | node k i j => exact MeasurableSet.univ
  | auxCov k p =>
    exact measurableSet_le (dirCert_measurable_momTarget prior s _ hc
      (dirKL_measurable_auxPoint P hJ s h score hscore k p)) measurable_const
  | validation i j => exact MeasurableSet.univ

/-- **The conclusion at `σ` reads only the starting point and the draws of the slots `≤ σ`.** -/
theorem dirKL_dependsThrough_conclSet (σ : DirApproxV3KLSlot P) :
    ApproxAsmDependsThrough σ (dirKLConclSet prior P hJ s h score Ec σ) := by
  intro x f f' hff
  simp only [dirKLConclSet, Set.mem_ofPred_eq]
  cases σ with
  | cache => simp only [dirKLConclusion]
  | startCov => simp only [dirKLConclusion]
  | eulerCov l => simp only [dirKLConclusion]
  | node k i j => simp only [dirKLConclusion]
  | auxCov k p =>
    have hr : ∀ j, j ≤ k.val →
        (dirApproxV3KLToSeeds f).toV3.rounds j = (dirApproxV3KLToSeeds f').toV3.rounds j := by
      intro j hj
      have hjk : j < P.K := lt_of_le_of_lt hj k.2
      exact dirApproxV3KL_toSeeds_rounds_congr P f f' ⟨j, hjk⟩
        (fun i i' => hff _ (dirApproxV3KL_node_le_auxCov ⟨j, hjk⟩ k hj i i' p))
    have hpoint : dirApproxV3VAuxPoint P hJ s h score x (dirApproxV3KLToSeeds f).toV3 k p =
        dirApproxV3VAuxPoint P hJ s h score x (dirApproxV3KLToSeeds f').toV3 k p := by
      unfold dirApproxV3VAuxPoint
      rw [dirApproxV3VRoundData_congr P hJ s h score x _ _ k hr]
    simp only [dirKLConclusion, hpoint]
  | validation i j => simp only [dirKLConclusion]

variable (side : DirApproxV3KLSlot P → Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι)) (klSide : Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι))

include hJ in
theorem dirKL_measurableSet_flag (hscore : Measurable (Function.uncurry score))
    (hside : ∀ σ, MeasurableSet (side σ)) (σ : DirApproxV3KLSlot P) :
    MeasurableSet (dirKLFlag prior P hJ s h score Ec side σ) :=
  ((dirApproxV3KL_measurableSet_decisionSet score hscore P hJ s h σ).inter (hside σ)).inter
    (dirKL_measurableSet_conclSet prior P hJ s h score Ec hscore σ).compl

theorem dirKL_dependsThrough_flag (hside : ∀ σ, ApproxAsmDependsThrough σ (side σ))
    (σ : DirApproxV3KLSlot P) :
    ApproxAsmDependsThrough σ (dirKLFlag prior P hJ s h score Ec side σ) := by
  have h1 := dirApproxV3KL_dependsThrough_decisionSet P hJ s h score σ
  have h2 := dirKL_dependsThrough_conclSet prior P hJ s h score Ec σ
  intro x f f' hff
  have a1 := h1 x f f' hff
  have a2 := hside σ x f f' hff
  have a3 := h2 x f f' hff
  simp only [dirKLFlag, Set.mem_inter_iff, Set.mem_compl_iff]
  rw [a1, a2, a3]

/-- The false acceptance event of the forward KL test is measurable (given a measurable side condition). -/
theorem dirKL_measurableSet_klFlag (hscore : Measurable (Function.uncurry score)) (hkl : MeasurableSet klSide) :
    MeasurableSet (dirKLKLFlag prior P s h score k0 klSide) := by
  have hc := dirKL_measurable_cache P s score hscore (ι := ι)
  have h1 : MeasurableSet {q : (EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι) | dirApproxV3KLVKLDecision P s h score q.1 (dirApproxV3KLToSeeds q.2) = true} :=
    dirKL_measurable_klDecision P s h score hscore (measurableSet_singleton true)
  have h3 : MeasurableSet {q : (EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι) | dirKLKLConclusion prior s h score k0 q.1} := by
    unfold dirKLKLConclusion
    exact measurableSet_le (RetainedComparison.approxAsm_measurable_toReal_klDiv prior s (s + 3 * h)
      measurable_fst (dirKL_measurable_lookAheadPoint P s h score hscore)) measurable_const
  exact (h1.inter hkl).inter h3.compl

/-- A base point of the flat seed family (all draws zero), used by the fresh-seed machinery. -/
def dirKLZeroFlat : DirApproxV3KLFlat P ι :=
  dirApproxV3KLOfSeeds
    { gauss := fun _ _ => 0, rounds := fun _ _ _ => 0, auxGauss := fun _ _ _ => 0, residual := fun _ _ => 0 }

include hJ in
/-- **Union bound over the second moment slots.**  Let `μ` be a finite measure of starting points and `ν = dirApproxV3KLSeedLaw`.
If `δ σ` bounds the fresh-draw probability of the false acceptance event at every retained history (reached, earlier tests
accepted, no earlier false acceptance), then the probability that some reached slot has a false acceptance is at most
`∑_σ δ σ (μ ⊗ ν)(retained set of σ)`.  (The forward KL event is *not* in this union: see `dirKLKLFlag`.) -/
theorem dirKL_union_flag_le (hscore : Measurable (Function.uncurry score))
    (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ]
    (hside : ∀ σ, MeasurableSet (side σ)) (hsided : ∀ σ, ApproxAsmDependsThrough σ (side σ))
    (δ : DirApproxV3KLSlot P → ℝ≥0∞)
    (hδ : ∀ σ, ∀ q ∈ approxAsmRetained (G := DirApproxV3KLFiber P ι)
        (dirApproxV3KLReach P hJ s h score) (dirKLFlag prior P hJ s h score Ec side) σ,
      approxAsmSlice (dirApproxV3KLLaw P ι) σ (dirKLFlag prior P hJ s h score Ec side σ) q ≤ δ σ) :
    (μ.prod (dirApproxV3KLSeedLaw P ι))
        (⋃ σ, dirApproxV3KLReach P hJ s h score σ ∩ dirKLFlag prior P hJ s h score Ec side σ) ≤
      ∑ σ, δ σ * (μ.prod (dirApproxV3KLSeedLaw P ι))
        (approxAsmRetained (G := DirApproxV3KLFiber P ι) (dirApproxV3KLReach P hJ s h score)
          (dirKLFlag prior P hJ s h score Ec side) σ) :=
  approxAsm_union_fail_le (G := DirApproxV3KLFiber P ι) (dirApproxV3KLLaw P ι) μ (dirKLZeroFlat P)
    (dirApproxV3KLReach P hJ s h score) (dirKLFlag prior P hJ s h score Ec side)
    (fun σ => dirApproxV3KL_measurableSet_reach score hscore P hJ s h σ)
    (fun σ => dirKL_measurableSet_flag prior P hJ s h score Ec side hscore hside σ)
    (fun σ => dirApproxV3KL_dependsBefore_reach P hJ s h score σ)
    (fun σ => dirKL_dependsThrough_flag prior P hJ s h score Ec side hsided σ) δ hδ

/-- **Stage budget from a soundness statement.**  If, at the history `q`, every fresh draw `g` of the slot `σ` for which the
false acceptance event occurs lies in a set `Bad` of fresh-draw probability at most `δ`, then the slice of the false
acceptance event at `q` has probability at most `δ`. -/
theorem dirKL_slice_le_of_sound (σ : DirApproxV3KLSlot P) (q : (EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι))
    (Bad : Set (DirApproxV3KLFiber P ι σ)) (δ : ℝ≥0∞) (hBad : dirApproxV3KLLaw P ι σ Bad ≤ δ)
    (hsound : ∀ g, (q.1, Function.update q.2 σ g) ∈ dirKLFlag prior P hJ s h score Ec side σ → g ∈ Bad) :
    approxAsmSlice (dirApproxV3KLLaw P ι) σ (dirKLFlag prior P hJ s h score Ec side σ) q ≤ δ := by
  unfold approxAsmSlice
  refine le_trans (measure_mono ?_) hBad
  intro g hg
  have hg' : (q.1, Function.update q.2 σ g) ∈ dirKLFlag prior P hJ s h score Ec side σ := by
    have e : @Function.update _ _ (fun a b => LinearOrder.toDecidableEq a b) q.2 σ g =
        Function.update q.2 σ g := by
      congr 1
      exact Subsingleton.elim _ _
    have hg2 : (q.1, @Function.update _ _ (fun a b => LinearOrder.toDecidableEq a b) q.2 σ g) ∈
        dirKLFlag prior P hJ s h score Ec side σ := hg
    rwa [e] at hg2
  exact hsound g hg'

end Sets

end SqrtDiffusion.Algorithm.DirectApprox
