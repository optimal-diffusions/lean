import SqrtDiffusion.Algorithm.DirectApprox.DirApproxCertGood
import SqrtDiffusion.Algorithm.RetainedAssembly.Measurability

/-!
# Direct route, certificate transfer: measurability and the union bound over the stages

Continuation of `DirApproxCertGood.lean`.  The false acceptance events `dirCertFlag` of the stages of the
direct coarse step are measurable, depend only on the starting point and the draws up to their own stage,
and therefore enter the generic first-failure accounting of
`RetainedAssembly/StagewiseFirstFailure.lean` unchanged:

* `dirCert_measurable_momTarget`: `w ↦ |A_{u,x(w)}|_F` is measurable for a measurable cache and point;
* `dirCert_measurableSet_conclSet`: every conclusion set is measurable;
* `dirCert_dependsThrough_conclSet`: the conclusion at `σ` reads `z` and the draws of slots `≤ σ`;
* `dirCert_measurableSet_flag`, `dirCert_dependsThrough_flag`: the same for the false acceptance events,
  given measurable side events depending through their slot;
* `dirCert_union_flag_le`: `(μ ⊗ ν)(⋃_σ reach σ ∩ flag σ) ≤ ∑_σ δ_σ (μ ⊗ ν)(retained set of σ)`, where `δ_σ` bounds
  the fresh-draw probability of the false acceptance event at every retained history;
* `dirCert_positiveTested_of_notMem_union`: outside this union, at histories at which the tests of round `k`
  were reached and accepted, the transfer hypotheses hold (`PositiveTrajectoryTested`).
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

section Meas

variable {ι : Type u} [Fintype ι] {H : Type*} [MeasurableSpace H]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

theorem dirCert_measurable_momEntry (s v : ℝ) {cache x : H → EuclideanSpace ℝ ι}
    (hc : Measurable cache) (hx : Measurable x) (i j : ι) :
    Measurable (fun w => Tests.approxMomMatrix prior s v (cache w) (x w) i j) := by
  have hC := Tests.measurable_historyChannelCovarianceEntry prior (fun _ : H => s + Real.log v) x
    measurable_const hx i j
  have hm : Measurable (fun w => Channel.posteriorMean prior (s + Real.log v) (x w)) :=
    (Channel.measurable_posteriorMean prior).comp (measurable_const.prodMk hx)
  have hζ : Measurable (fun w => Tests.approxMomOffset prior s v (cache w) (x w)) := by
    unfold Tests.approxMomOffset Tests.testedBaseMean
    exact ((measurable_const (a := v⁻¹)).smul hm).sub hc
  change Measurable (fun w => (v⁻¹) ^ 2 * Posterior.channelCovarianceMatrix prior (s + Real.log v) (x w) i j +
    Tests.approxMomOffset prior s v (cache w) (x w) i * Tests.approxMomOffset prior s v (cache w) (x w) j)
  exact (measurable_const.mul hC).add
    (((PiLp.continuous_apply 2 _ i).measurable.comp hζ).mul
      ((PiLp.continuous_apply 2 _ j).measurable.comp hζ))

theorem dirCert_measurable_momTarget (s v : ℝ) {cache x : H → EuclideanSpace ℝ ι}
    (hc : Measurable cache) (hx : Measurable x) :
    Measurable (fun w => Tests.approxMomTarget prior s v (cache w) (x w)) := by
  unfold Tests.approxMomTarget frobeniusSq
  exact (Finset.measurable_sum _ (fun i _ => Finset.measurable_sum _ (fun j _ =>
    (dirCert_measurable_momEntry prior s v hc hx i j).pow_const 2))).sqrt

/-- `w ↦ J(ν_{s,z(w)}, ν_{u,x(w)}).toReal` is measurable (KL in both directions). -/
theorem dirCert_measurable_toReal_jeffreys (s u : ℝ) {z x : H → EuclideanSpace ℝ ι}
    (hz : Measurable z) (hx : Measurable x) :
    Measurable (fun w => (jeffreysDiv (Channel.posterior prior s (z w))
      (Channel.posterior prior u (x w))).toReal) := by
  have h1 := RetainedComparison.approxAsm_measurable_toReal_klDiv prior s u hz hx
  have h2 := RetainedComparison.approxAsm_measurable_toReal_klDiv prior u s hx hz
  have : (fun w => (jeffreysDiv (Channel.posterior prior s (z w))
      (Channel.posterior prior u (x w))).toReal) = fun w =>
      (klDiv (Channel.posterior prior s (z w)) (Channel.posterior prior u (x w))).toReal +
        (klDiv (Channel.posterior prior u (x w)) (Channel.posterior prior s (z w))).toReal := by
    funext w
    unfold jeffreysDiv
    rw [ENNReal.toReal_add (klDiv_posterior_pair_ne_top prior _ _ _ _)
      (klDiv_posterior_pair_ne_top prior _ _ _ _)]
  rw [this]
  exact h1.add h2

end Meas

section Sets

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (Ec j0 : ℝ)

local notation "Ω" => EuclideanSpace ℝ ι × DirApproxFlat P ι

include hJ in
theorem dirCert_measurableSet_conclSet
    (hscore : Measurable (Function.uncurry score)) (σ : DirApproxSlot P) :
    MeasurableSet (dirCertConclSet prior P hJ s h score Ec j0 σ) := by
  have hc := dirApprox_measurable_cache P s score hscore (ι := ι)
  have hzE := dirApprox_measurable_eulerPoint P s h score hscore (ι := ι)
  cases σ with
  | startCov =>
    have h1 : Measurable (fun q : Ω => Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s q.1))) :=
      RetainedComparison.approxAsm_measurable_covFrob prior s measurable_fst
    have h2 : Measurable (fun q : Ω => ‖dirApproxVCache P s score q.1 (dirApproxToSeeds q.2) -
        Channel.posteriorMean prior s q.1‖) :=
      (hc.sub (RetainedComparison.approxAsm_measurable_posteriorMean prior s measurable_fst)).norm
    exact (measurableSet_le h1 measurable_const).inter (measurableSet_le h2 measurable_const)
  | eulerCov =>
    exact measurableSet_le (dirCert_measurable_momTarget prior s _ hc hzE) measurable_const
  | mixed =>
    exact measurableSet_le (dirCert_measurable_toReal_jeffreys prior s (s + 3 * h) measurable_fst hzE)
      measurable_const
  | node k i j => exact MeasurableSet.univ
  | auxCov k p =>
    exact measurableSet_le (dirCert_measurable_momTarget prior s _ hc
      (dirApprox_measurable_auxPoint P hJ s h score hscore k p)) measurable_const
  | validation i j => exact MeasurableSet.univ

end Sets

section Depend

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (Ec j0 : ℝ)

include hJ in
/-- **The conclusion at `σ` reads only the starting point and the draws of the slots `≤ σ`.** -/
theorem dirCert_dependsThrough_conclSet (σ : DirApproxSlot P) :
    ApproxAsmDependsThrough σ (dirCertConclSet prior P hJ s h score Ec j0 σ) := by
  intro x f f' hff
  have hc : (dirApproxToSeeds f).startCov = (dirApproxToSeeds f').startCov :=
    hff .startCov (dirApprox_startCov_le σ)
  have hcache := dirApproxVCache_congr P s score x _ _ hc
  have hE := dirApproxVEulerPoint_congr P s h score x _ _ hc
  simp only [dirCertConclSet, Set.mem_ofPred_eq]
  cases σ with
  | startCov => simp only [dirCertConclusion, hcache]
  | eulerCov => simp only [dirCertConclusion, hcache, hE]
  | mixed => simp only [dirCertConclusion, hE]
  | node k i j => simp only [dirCertConclusion]
  | auxCov k p =>
    have hr : ∀ j, j ≤ k.val → (dirApproxToSeeds f).rounds j = (dirApproxToSeeds f').rounds j := by
      intro j hj
      have hjk : j < P.K := lt_of_le_of_lt hj k.2
      exact dirApprox_toSeeds_rounds_congr P f f' ⟨j, hjk⟩
        (fun i i' => hff _ (dirApprox_node_le_auxCov ⟨j, hjk⟩ k hj i i' p))
    have hpoint : dirApproxVAuxPoint P hJ s h score x (dirApproxToSeeds f) k p =
        dirApproxVAuxPoint P hJ s h score x (dirApproxToSeeds f') k p := by
      unfold dirApproxVAuxPoint
      rw [dirApproxVRoundData_congr P hJ s h score x _ _ hc k hr, hcache]
    simp only [dirCertConclusion, hcache, hpoint]
  | validation k i => simp only [dirCertConclusion]

end Depend

section Flags

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (Ec j0 : ℝ)
variable (side : DirApproxSlot P → Set (EuclideanSpace ℝ ι × DirApproxFlat P ι))

include hJ in
theorem dirCert_measurableSet_flag (hscore : Measurable (Function.uncurry score))
    (hside : ∀ σ, MeasurableSet (side σ)) (σ : DirApproxSlot P) :
    MeasurableSet (dirCertFlag prior P hJ s h score Ec j0 side σ) :=
  ((dirApprox_measurableSet_decisionSet P hJ s h score hscore σ).inter (hside σ)).inter
    (dirCert_measurableSet_conclSet prior P hJ s h score Ec j0 hscore σ).compl

theorem dirCert_dependsThrough_flag (hside : ∀ σ, ApproxAsmDependsThrough σ (side σ))
    (σ : DirApproxSlot P) :
    ApproxAsmDependsThrough σ (dirCertFlag prior P hJ s h score Ec j0 side σ) := by
  have h1 := dirApprox_dependsThrough_decisionSet P hJ s h score σ
  have h2 := dirCert_dependsThrough_conclSet prior P hJ s h score Ec j0 σ
  intro x f f' hff
  have a1 := h1 x f f' hff
  have a2 := hside σ x f f' hff
  have a3 := h2 x f f' hff
  simp only [dirCertFlag, Set.mem_inter_iff, Set.mem_compl_iff]
  rw [a1, a2, a3]

/-- A base point of the flat seed family (all draws zero), used by the fresh-seed machinery. -/
def dirCertZeroFlat : DirApproxFlat P ι :=
  dirApproxOfSeeds
    { startCov := (0, fun _ => (0, 0)), eulerCov := (0, fun _ => (0, 0)), mixed := (0, 0)
      rounds := fun _ _ _ => (0, 0), auxCov := fun _ _ => (0, fun _ => (0, 0))
      residual := fun _ _ => (0, 0) }

include hJ in
/-- **Union bound over the stages** (the generic first-failure accounting at the slots of the direct coarse
step).  Let `μ` be a finite measure of starting points and `ν = dirApproxSeedLaw`.  If `δ σ` bounds the
fresh-draw probability of the false acceptance event at every retained history (reached, earlier tests
accepted, no earlier false acceptance), then the probability that some reached stage has a false acceptance
is at most `∑_σ δ σ (μ ⊗ ν)(retained set of σ)`. -/
theorem dirCert_union_flag_le (hscore : Measurable (Function.uncurry score))
    (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ]
    (hside : ∀ σ, MeasurableSet (side σ)) (hsided : ∀ σ, ApproxAsmDependsThrough σ (side σ))
    (δ : DirApproxSlot P → ℝ≥0∞)
    (hδ : ∀ σ, ∀ q ∈ approxAsmRetained (G := DirApproxFiber P ι)
        (dirApproxReach P hJ s h score) (dirCertFlag prior P hJ s h score Ec j0 side) σ,
      approxAsmSlice (dirApproxLaw P ι) σ (dirCertFlag prior P hJ s h score Ec j0 side σ) q ≤ δ σ) :
    (μ.prod (dirApproxSeedLaw P ι))
        (⋃ σ, dirApproxReach P hJ s h score σ ∩ dirCertFlag prior P hJ s h score Ec j0 side σ) ≤
      ∑ σ, δ σ * (μ.prod (dirApproxSeedLaw P ι))
        (approxAsmRetained (G := DirApproxFiber P ι) (dirApproxReach P hJ s h score)
          (dirCertFlag prior P hJ s h score Ec j0 side) σ) :=
  approxAsm_union_fail_le (G := DirApproxFiber P ι) (dirApproxLaw P ι) μ (dirCertZeroFlat P)
    (dirApproxReach P hJ s h score) (dirCertFlag prior P hJ s h score Ec j0 side)
    (fun σ => dirApprox_measurableSet_reach P hJ s h score hscore σ)
    (fun σ => dirCert_measurableSet_flag prior P hJ s h score Ec j0 side hscore hside σ)
    (fun σ => dirApprox_dependsBefore_reach P hJ s h score σ)
    (fun σ => dirCert_dependsThrough_flag prior P hJ s h score Ec j0 side hsided σ) δ hδ

/-- **The transfer outside the union of false acceptance events.**  Let `q = (z, f)` be a history at which
every slot of round `k` is reached and its test accepted, the side conditions hold there, and
`q` lies outside `⋃_σ reach σ ∩ flag σ`.  Then the exact posteriors at the virtual auxiliary points satisfy
`PositiveTrajectoryTested` (under the deterministic hypotheses of `dirCert_virtual_positiveTested`). -/
theorem dirCert_positiveTested_of_notMem_union (q : EuclideanSpace ℝ ι × DirApproxFlat P ι)
    (k : Fin P.K)
    (hq : q ∉ ⋃ σ, dirApproxReach P hJ s h score σ ∩ dirCertFlag prior P hJ s h score Ec j0 side σ)
    (hreach : ∀ σ, DirCertSlots P k σ → q ∈ dirApproxReach P hJ s h score σ)
    (hacc : ∀ σ, DirCertSlots P k σ → q ∈ dirApproxDecisionSet P hJ s h score σ)
    (hsides : ∀ σ, DirCertSlots P k σ → q ∈ side σ)
    (hh : 0 ≤ h) (h3 : 3 * h ≤ Real.log 2)
    (r Lc D Q δ rate : ℝ)
    (hexp_start : PosteriorExpMoment prior s q.1 (1 / 32) D)
    (hexp_tested : ∀ p : HullIndex P.J, PosteriorExpMoment prior (s + 3 * h)
      (dirApproxVAuxPoint P hJ s h score q.1 (dirApproxToSeeds q.2) k p) (1 / 32) D)
    (hshift : ∀ p : HullIndex P.J, ‖dirCertAuxShift P.J h P.Cstar P.ρ
      (coarseCoefficient hJ (dirApproxVRoundData P hJ s h score q.1 (dirApproxToSeeds q.2) k)) p‖ ≤ r)
    (hr : 0 ≤ r)
    (hLc : 0 < Lc) (hcov : 44 * (P.κmom * P.L) ≤ Lc) (hD : 1 ≤ D)
    (hQ0 : 0 ≤ Q) (hQ : Q ≤ trajKLThreshold) (hδ : (Real.exp (3 * h) - 1) * Ec + r ≤ δ)
    (hrate : j0 + 6 * r * Real.sqrt (11 * (P.κmom * P.L)) + 2 * r * Ec ≤ rate)
    (hsum : 2 * (P.J : ℝ) ^ 2 * rate ≤ Q) :
    PositiveTrajectoryTested prior s q.1 (hullTestedTime s h)
      (fun p => dirApproxVAuxPoint P hJ s h score q.1 (dirApproxToSeeds q.2) k p) Lc D Q δ := by
  refine dirCert_positiveTested_of_good prior P hJ s h score Ec j0 side q k hacc hsides
    (fun σ hσ hf => hq (Set.mem_iUnion.mpr ⟨σ, hreach σ hσ, hf⟩)) hh h3 r Lc D Q δ rate hexp_start
    hexp_tested hshift hr hLc hcov hD hQ0 hQ hδ hrate hsum

/-- **Stage budget from a soundness statement.**  If, at the history `q`, every fresh draw `g` of the stage `σ`
for which the false acceptance event occurs lies in a set `Bad` of fresh-draw probability at most `δ`
(the Gaussian exceptional set of the test: `Tests.approxMomGaussianBad` and the anchor exception, outside which
acceptance with the prescribed score error bounds gives the conclusion, `Tests.approxMom_gaussian_guarantee`),
then the slice of the false acceptance event at `q` has probability at most `δ`. -/
theorem dirCert_slice_le_of_sound (σ : DirApproxSlot P) (q : EuclideanSpace ℝ ι × DirApproxFlat P ι)
    (Bad : Set (DirApproxFiber P ι σ)) (δ : ℝ≥0∞) (hBad : dirApproxLaw P ι σ Bad ≤ δ)
    (hsound : ∀ g, (q.1, Function.update q.2 σ g) ∈ dirCertFlag prior P hJ s h score Ec j0 side σ →
      g ∈ Bad) :
    approxAsmSlice (dirApproxLaw P ι) σ (dirCertFlag prior P hJ s h score Ec j0 side σ) q ≤ δ :=
  by
    unfold approxAsmSlice
    refine le_trans (measure_mono ?_) hBad
    intro g hg
    have hg' : (q.1, Function.update q.2 σ g) ∈ dirCertFlag prior P hJ s h score Ec j0 side σ := by
      have e : @Function.update _ _ (fun a b => LinearOrder.toDecidableEq a b) q.2 σ g =
          Function.update q.2 σ g := by
        congr 1
        exact Subsingleton.elim _ _
      have hg2 : (q.1, @Function.update _ _ (fun a b => LinearOrder.toDecidableEq a b) q.2 σ g) ∈
          dirCertFlag prior P hJ s h score Ec j0 side σ := hg
      rwa [e] at hg2
    exact hsound g hg'

end Flags

end SqrtDiffusion.Algorithm.DirectApprox
