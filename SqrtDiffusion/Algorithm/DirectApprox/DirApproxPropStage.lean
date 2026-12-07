import SqrtDiffusion.Algorithm.DirectApprox.DirApproxPropMom

/-!
# Direct route, propagation: stage budgets of the second moment tests and the union bound

Manuscript: proof of `lem:propagation` ("New tests and certificates") and of `prop:predictor-certificate` (i),
direct construction.  This module instantiates the hypothesis `hδ` of `dirCert_union_flag_le`
(`DirApproxCertGoodMeasure.lean`) for the starting test, the Euler look-ahead test and the `2 J²` auxiliary tests
of every round, in terms of explicit score and localization side conditions:

* `dirPropSide`: the side-condition family.  At a second moment slot it is
  `dirPropMomSetOf`: the exponential moment bound `PosteriorExpMoment prior u x (1/32) K` at the tested nominal
  point (the localization side condition: it depends on the history only) **and** the score side conditions
  `DirPropMomScore` (prescribed score error at the anchor query, prescribed returned-estimate errors at the
  `2 J_cov` probe queries; they depend on the draw of the slot).  At the mixed-time slot the side condition is
  a parameter; at slots without a test it is `univ`.
* `dirProp_slice_startCov/eulerCov/auxCov`: at **every** history `q` the fresh-draw probability of the false
  acceptance event `dirCertFlag` of the slot is at most `dirPropMomBudget P k`
  (`κ_A^{-p} + (2^{-p} + 2 e^{-J_cov/16}) + κ_p^{-p}`).  The probability of the score side conditions failing is
  *not* part of this budget: it is the first-failure event of `prop:predictor-certificate` (ii), which needs
  the domination bookkeeping of `T5-direct-propagation.md`.
* `dirProp_union_flag_le`: the probability that some reached stage has a false acceptance (outside the first
  score or localization exception) is at most `μ(univ) · ∑_σ δ_σ`, with the mixed-time budget `δ_mix` an input.

The side conditions, the guards `DirPropMomGuards` and the Euler/auxiliary points are exactly those of the
program of `DirApproxProg*.lean`; no hypothesis of the first-exception analysis is hidden in the budgets.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory ProbabilityTheory Set Classical
open scoped RealInnerProductSpace ENNReal BigOperators

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Algorithm.Execution
open SqrtDiffusion.Algorithm.RetainedAssembly
universe u

/-! ### The nominal points of the stages do not read their own draw -/

section Depend

variable {ι : Type u} [Fintype ι]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (z : EuclideanSpace ℝ ι)

theorem dirProp_node_lt_auxCov {P : DirApproxParams} (j kk : Fin P.K) (hjk : j ≤ kk) (i i' : Fin P.J)
    (p : Posterior.HullIndex P.J) : (.node j i i' : DirApproxSlot P) < .auxCov kk p :=
  lt_of_le_of_ne (dirApprox_node_le_auxCov j kk hjk i i' p) (by nofun)

variable {P}

theorem dirProp_startCov_lt_of_ne {σ : DirApproxSlot P} (hσ : σ ≠ .startCov) :
    (.startCov : DirApproxSlot P) < σ :=
  lt_of_le_of_ne (dirApprox_startCov_le σ) (Ne.symm hσ)

theorem dirProp_cache_congr_before {σ : DirApproxSlot P} (hσ : σ ≠ .startCov)
    {f f' : DirApproxFlat P ι} (hff : ∀ u, u < σ → f u = f' u) :
    dirApproxVCache P s score z (dirApproxToSeeds f) = dirApproxVCache P s score z (dirApproxToSeeds f') :=
  dirApproxVCache_congr P s score z _ _ (hff .startCov (dirProp_startCov_lt_of_ne hσ))

theorem dirProp_eulerPoint_congr_before {f f' : DirApproxFlat P ι}
    (hff : ∀ u, u < (.eulerCov : DirApproxSlot P) → f u = f' u) :
    dirApproxVEulerPoint P s h score z (dirApproxToSeeds f) =
      dirApproxVEulerPoint P s h score z (dirApproxToSeeds f') :=
  dirApproxVEulerPoint_congr P s h score z _ _
    (hff .startCov (dirProp_startCov_lt_of_ne (by nofun)))

theorem dirProp_auxPoint_congr_before (kk : Fin P.K) (p : Posterior.HullIndex P.J) {f f' : DirApproxFlat P ι}
    (hff : ∀ u, u < (.auxCov kk p : DirApproxSlot P) → f u = f' u) :
    dirApproxVAuxPoint P hJ s h score z (dirApproxToSeeds f) kk p =
      dirApproxVAuxPoint P hJ s h score z (dirApproxToSeeds f') kk p := by
  have hc : (dirApproxToSeeds f).startCov = (dirApproxToSeeds f').startCov :=
    hff .startCov (dirProp_startCov_lt_of_ne (by nofun))
  have hr : ∀ j, j ≤ kk.val → (dirApproxToSeeds f).rounds j = (dirApproxToSeeds f').rounds j := by
    intro j hj
    have hjk : j < P.K := lt_of_le_of_lt hj kk.2
    exact dirApprox_toSeeds_rounds_congr P f f' ⟨j, hjk⟩
      (fun i i' => hff _ (dirProp_node_lt_auxCov ⟨j, hjk⟩ kk hj i i' p))
  unfold dirApproxVAuxPoint
  rw [dirApproxVRoundData_congr P hJ s h score z _ _ hc kk hr, dirApproxVCache_congr P s score z _ _ hc]

end Depend

/-! ### The side conditions -/

section Side

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k : DirPropConsts)

local notation "Ω" => EuclideanSpace ℝ ι × DirApproxFlat P ι

/-- **Localization and score side conditions of a second moment slot**, as a set of `(z, flat seeds)`: the
exponential moment bound at the tested nominal point `x` and time `u`, and the score side conditions of the
slot's own draw `g`. -/
def dirPropMomSetOf (u : ℝ) (x : Ω → EuclideanSpace ℝ ι) (g : Ω → DirApproxCovSeed ι P.Jcov) : Set Ω :=
  {q | PosteriorExpMoment prior u (x q) (1 / 32) k.K ∧
    DirPropMomScore prior P k (Oracle.normalizedField score) u (x q) (g q)}

/-- **The side-condition family of the direct coarse step.**  Second moment slots carry
`dirPropMomSetOf`; the mixed-time slot carries the parameter `mixedSide`; the Picard nodes and the validation
nodes carry no test and no condition. -/
def dirPropSide (mixedSide : Set Ω) : DirApproxSlot P → Set Ω
  | .startCov => dirPropMomSetOf prior P score k s (fun q => q.1) (fun q => q.2 .startCov)
  | .eulerCov => dirPropMomSetOf prior P score k (s + 3 * h)
      (fun q => dirApproxVEulerPoint P s h score q.1 (dirApproxToSeeds q.2)) (fun q => q.2 .eulerCov)
  | .mixed => mixedSide
  | .node _ _ _ => univ
  | .auxCov kk p => dirPropMomSetOf prior P score k (s + 3 * h)
      (fun q => dirApproxVAuxPoint P hJ s h score q.1 (dirApproxToSeeds q.2) kk p)
      (fun q => q.2 (.auxCov kk p))
  | .validation _ _ => univ

variable {prior P k}

theorem measurableSet_dirPropMomScore {field : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hfield : Measurable (Function.uncurry field)) (u : ℝ) {Ω' : Type*} [MeasurableSpace Ω']
    {x : Ω' → EuclideanSpace ℝ ι} {g : Ω' → DirApproxCovSeed ι P.Jcov}
    (hx : Measurable x) (hg : Measurable g) :
    MeasurableSet {q | DirPropMomScore prior P k field u (x q) (g q)} := by
  have hg1 : Measurable (fun q => (g q).1) := measurable_fst.comp hg
  have hg2 : Measurable (fun q => (g q).2) := measurable_snd.comp hg
  have hanchor : Measurable (fun q => Oracle.anchorEstimate field u P.a (x q) (g q).1) :=
    (Oracle.measurable_anchorEstimate hfield).comp
      (show Measurable (fun q => ((u, P.a), (x q, (g q).1, (0 : EuclideanSpace ℝ ι)))) from by fun_prop)
  have hq : Measurable (fun q => Oracle.anchorQuery P.a (x q) (g q).1) := by
    unfold Oracle.anchorQuery; fun_prop
  have h1 : Measurable (fun q => Oracle.anchorScoreError prior field u P.a (x q) (g q).1) := by
    unfold Oracle.anchorScoreError
    have a1 : Measurable (fun q => field (u - Real.log (Oracle.queryScale P.a))
        (Oracle.anchorQuery P.a (x q) (g q).1)) := hfield.comp (measurable_const.prodMk hq)
    have a2 : Measurable (fun q => Channel.posteriorMean prior (u - Real.log (Oracle.queryScale P.a))
        (Oracle.anchorQuery P.a (x q) (g q).1)) :=
      (Oracle.measurable_posteriorMean prior).comp (measurable_const.prodMk hq)
    exact (a1.sub a2).norm
  have hf : Measurable (field (u + Real.log (Oracle.queryScale P.a))) :=
    hfield.comp (measurable_const.prodMk measurable_id)
  have hm : Measurable (Channel.posteriorMean prior (u + Real.log (Oracle.queryScale P.a))) :=
    (Oracle.measurable_posteriorMean prior).comp (measurable_const.prodMk measurable_id)
  have hcomp (i : Fin P.Jcov) (sel : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
      (hsel : Measurable sel) :
      MeasurableSet {q | ‖Tests.covarianceProbeEstimate field u P.a (x q) (Oracle.anchorEstimate field u P.a (x q) (g q).1)
          (sel ((g q).2 i)) -
        Tests.covarianceProbeEstimate (Channel.posteriorMean prior) u P.a (x q)
          (Oracle.anchorEstimate field u P.a (x q) (g q).1) (sel ((g q).2 i))‖ ≤
          k.cCov * Real.sqrt P.a * P.L} := by
    have hgi : Measurable (fun q => sel ((g q).2 i)) :=
      hsel.comp ((measurable_pi_apply i).comp hg2)
    exact measurableSet_le
      ((Tests.measurable_covarianceHistoryProbeEstimate field u P.a _ _ _ hx hanchor hgi hf).sub
        (Tests.measurable_covarianceHistoryProbeEstimate (Channel.posteriorMean prior) u P.a _ _ _ hx hanchor
          hgi hm)).norm measurable_const
  have hset : {q | DirPropMomScore prior P k field u (x q) (g q)} =
      {q | Oracle.anchorScoreError prior field u P.a (x q) (g q).1 ≤ k.δ0} ∩
        ⋂ i : Fin P.Jcov, ({q | ‖Tests.covarianceProbeEstimate field u P.a (x q)
            (Oracle.anchorEstimate field u P.a (x q) (g q).1) ((g q).2 i).1 -
          Tests.covarianceProbeEstimate (Channel.posteriorMean prior) u P.a (x q)
            (Oracle.anchorEstimate field u P.a (x q) (g q).1) ((g q).2 i).1‖ ≤
            k.cCov * Real.sqrt P.a * P.L} ∩
          {q | ‖Tests.covarianceProbeEstimate field u P.a (x q)
            (Oracle.anchorEstimate field u P.a (x q) (g q).1) ((g q).2 i).2 -
          Tests.covarianceProbeEstimate (Channel.posteriorMean prior) u P.a (x q)
            (Oracle.anchorEstimate field u P.a (x q) (g q).1) ((g q).2 i).2‖ ≤
            k.cCov * Real.sqrt P.a * P.L}) := by
    ext q
    simp only [DirPropMomScore, Tests.covarianceReturnedErrorBounds, mem_ofPred_eq, mem_inter_iff,
      mem_iInter]
  rw [hset]
  exact (measurableSet_le h1 measurable_const).inter
    (MeasurableSet.iInter fun i => (hcomp i Prod.fst measurable_fst).inter (hcomp i Prod.snd measurable_snd))

theorem measurableSet_dirPropMomSetOf (hscore : Measurable (Function.uncurry score)) (u : ℝ)
    {x : Ω → EuclideanSpace ℝ ι} {g : Ω → DirApproxCovSeed ι P.Jcov}
    (hx : Measurable x) (hg : Measurable g) :
    MeasurableSet (dirPropMomSetOf prior P score k u x g) := by
  unfold dirPropMomSetOf
  have : {q | PosteriorExpMoment prior u (x q) (1 / 32) k.K ∧
      DirPropMomScore prior P k (Oracle.normalizedField score) u (x q) (g q)} =
      {q | PosteriorExpMoment prior u (x q) (1 / 32) k.K} ∩
        {q | DirPropMomScore prior P k (Oracle.normalizedField score) u (x q) (g q)} := rfl
  rw [this]
  exact (RetainedComparison.approxAsm_measurableSet_expMoment prior u k.K hx).inter
    (measurableSet_dirPropMomScore (Oracle.measurable_normalizedField hscore) u hx hg)

end Side

/-! ### The stage budgets -/

section Budget

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k : DirPropConsts)

/-- The exceptional set of a second moment stage when the localization side condition holds at the tested
point, and the empty set otherwise (then no draw can satisfy the side conditions). -/
def dirPropMomBadOrEmpty (field : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (u : ℝ)
    (x : EuclideanSpace ℝ ι) (i₀ : Fin P.Jcov) : Set (DirApproxCovSeed ι P.Jcov) :=
  if PosteriorExpMoment prior u x (1 / 32) k.K then dirPropMomBad prior P k field u x i₀ else ∅

variable {prior P k}

theorem dirPropMomBadOrEmpty_measure_le (hG : DirPropMomGuards P k)
    {field : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hfield : Measurable (Function.uncurry field))
    (u : ℝ) (x : EuclideanSpace ℝ ι) (i₀ : Fin P.Jcov) :
    dirApproxGaussCov ι P.Jcov (dirPropMomBadOrEmpty prior P k field u x i₀) ≤ dirPropMomBudget P k := by
  unfold dirPropMomBadOrEmpty
  split_ifs with hloc
  · exact dirPropMomBad_measure_le hG hfield u x i₀ hloc
  · simp

theorem dirPropMomBadOrEmpty_of_mem {field : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : ℝ}
    {x : EuclideanSpace ℝ ι} {i₀ : Fin P.Jcov} {g : DirApproxCovSeed ι P.Jcov}
    (hloc : PosteriorExpMoment prior u x (1 / 32) k.K) (hg : g ∈ dirPropMomBad prior P k field u x i₀) :
    g ∈ dirPropMomBadOrEmpty prior P k field u x i₀ := by
  unfold dirPropMomBadOrEmpty
  simp only [hloc, ↓reduceIte]
  exact hg

variable (mixedSide : Set (EuclideanSpace ℝ ι × DirApproxFlat P ι)) (Ec j0 : ℝ)

/-- A false acceptance at the Euler look-ahead slot, with the draw of the slot replaced by `g`, lies in the
exceptional set (and the localization side condition holds at the Euler point). -/
theorem dirProp_euler_flag_subset (hG : DirPropMomGuards P k) (hh : 0 ≤ h) (h3 : 3 * h ≤ Real.log 2)
    (f : DirApproxFlat P ι) (z : EuclideanSpace ℝ ι) (g : DirApproxCovSeed ι P.Jcov)
    (hmem : (z, Function.update f (.eulerCov : DirApproxSlot P) g) ∈
      dirCertFlag prior P hJ s h score Ec j0 (dirPropSide prior P hJ s h score k mixedSide) .eulerCov) :
    g ∈ dirPropMomBadOrEmpty prior P k (Oracle.normalizedField score) (s + 3 * h)
      (dirApproxVEulerPoint P s h score z (dirApproxToSeeds f)) ⟨0, hG.hJ⟩ := by
  obtain ⟨⟨hdec, hside⟩, hncl⟩ := hmem
  set f' := Function.update f (.eulerCov : DirApproxSlot P) g with hf'
  have hg : (dirApproxToSeeds f').eulerCov = g := by simp [dirApproxToSeeds, hf']
  have hbefore : ∀ u, u < (.eulerCov : DirApproxSlot P) → f u = f' u := fun u hu => by
    simp [hf', Function.update_of_ne hu.ne]
  have hxE := dirProp_eulerPoint_congr_before s h score z hbefore
  have hcache := dirProp_cache_congr_before s score z (σ := .eulerCov) (by nofun) hbefore
  have hdec' : dirApproxDecision P hJ s h score z (dirApproxToSeeds f') .eulerCov = true := hdec
  have hacc : dirApproxVEulerStat P s h score z (dirApproxToSeeds f') ≤ P.κmom * P.L := by
    have : approxAccepts (dirApproxVEulerStat P s h score z (dirApproxToSeeds f')) P.κmom P.L = true :=
      hdec'
    exact (approxAccepts_iff _ _ _).1 this
  rw [dirCert_eulerStat_eq P s h score z (dirApproxToSeeds f') hG.hJ, hg] at hacc
  have hside' : PosteriorExpMoment prior (s + 3 * h) (dirApproxVEulerPoint P s h score z (dirApproxToSeeds f'))
      (1 / 32) k.K ∧ DirPropMomScore prior P k (Oracle.normalizedField score) (s + 3 * h)
      (dirApproxVEulerPoint P s h score z (dirApproxToSeeds f')) g := by
    have h1 := hside
    change PosteriorExpMoment prior (s + 3 * h) (dirApproxVEulerPoint P s h score z (dirApproxToSeeds f'))
      (1 / 32) k.K ∧ DirPropMomScore prior P k (Oracle.normalizedField score) (s + 3 * h)
      (dirApproxVEulerPoint P s h score z (dirApproxToSeeds f')) (f' .eulerCov) at h1
    simpa [hf'] using h1
  have hncl' : ¬ Tests.approxMomTarget prior s (Real.exp (3 * h)) (dirApproxVCache P s score z (dirApproxToSeeds f'))
      (dirApproxVEulerPoint P s h score z (dirApproxToSeeds f')) ≤ 11 * (P.κmom * P.L) := hncl
  have hv1 : 1 ≤ Real.exp (3 * h) := Real.one_le_exp (by linarith)
  have hv2 : Real.exp (3 * h) ≤ 2 := by
    calc Real.exp (3 * h) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 h3
      _ = 2 := Real.exp_log (by norm_num)
  rw [hxE]
  exact dirPropMomBadOrEmpty_of_mem hside'.1
    (dirProp_mom_flag_subset hG (field := Oracle.normalizedField score) s (Real.exp (3 * h)) (s + 3 * h)
      (by rw [Real.log_exp]) hv1 hv2 _ _ ⟨0, hG.hJ⟩ hside'.1 g hacc hside'.2 hncl')

/-- A false acceptance at the auxiliary slot `(kk, p)`, with the draw of the slot replaced by `g`, lies in
the exceptional set. -/
theorem dirProp_aux_flag_subset (hG : DirPropMomGuards P k) (hh : 0 ≤ h) (h3 : 3 * h ≤ Real.log 2)
    (kk : Fin P.K) (p : Posterior.HullIndex P.J)
    (f : DirApproxFlat P ι) (z : EuclideanSpace ℝ ι) (g : DirApproxCovSeed ι P.Jcov)
    (hmem : (z, Function.update f (.auxCov kk p : DirApproxSlot P) g) ∈
      dirCertFlag prior P hJ s h score Ec j0 (dirPropSide prior P hJ s h score k mixedSide) (.auxCov kk p)) :
    g ∈ dirPropMomBadOrEmpty prior P k (Oracle.normalizedField score) (s + 3 * h)
      (dirApproxVAuxPoint P hJ s h score z (dirApproxToSeeds f) kk p) ⟨0, hG.hJ⟩ := by
  obtain ⟨⟨hdec, hside⟩, hncl⟩ := hmem
  set f' := Function.update f (.auxCov kk p : DirApproxSlot P) g with hf'
  have hg : (dirApproxToSeeds f').auxCov kk p = g := by simp [dirApproxToSeeds, hf', kk.2]
  have hbefore : ∀ u, u < (.auxCov kk p : DirApproxSlot P) → f u = f' u := fun u hu => by
    simp [hf', Function.update_of_ne hu.ne]
  have hxA := dirProp_auxPoint_congr_before hJ s h score z kk p hbefore
  have hcache := dirProp_cache_congr_before s score z (σ := .auxCov kk p) (by nofun) hbefore
  have hdec' : dirApproxDecision P hJ s h score z (dirApproxToSeeds f') (.auxCov kk p) = true := hdec
  have hacc : dirApproxVAuxStat P hJ s h score z (dirApproxToSeeds f') kk p ≤ P.κmom * P.L := by
    have : approxAccepts (dirApproxVAuxStat P hJ s h score z (dirApproxToSeeds f') kk p) P.κmom P.L = true :=
      hdec'
    exact (approxAccepts_iff _ _ _).1 this
  rw [dirCert_auxStat_eq P hJ s h score z (dirApproxToSeeds f') hG.hJ kk p, hg] at hacc
  have hside' : PosteriorExpMoment prior (s + 3 * h)
      (dirApproxVAuxPoint P hJ s h score z (dirApproxToSeeds f') kk p) (1 / 32) k.K ∧
      DirPropMomScore prior P k (Oracle.normalizedField score) (s + 3 * h)
      (dirApproxVAuxPoint P hJ s h score z (dirApproxToSeeds f') kk p) g := by
    have h1 := hside
    change PosteriorExpMoment prior (s + 3 * h)
      (dirApproxVAuxPoint P hJ s h score z (dirApproxToSeeds f') kk p) (1 / 32) k.K ∧
      DirPropMomScore prior P k (Oracle.normalizedField score) (s + 3 * h)
      (dirApproxVAuxPoint P hJ s h score z (dirApproxToSeeds f') kk p) (f' (.auxCov kk p)) at h1
    simpa [hf'] using h1
  have hncl' : ¬ Tests.approxMomTarget prior s (Real.exp (3 * h)) (dirApproxVCache P s score z (dirApproxToSeeds f'))
      (dirApproxVAuxPoint P hJ s h score z (dirApproxToSeeds f') kk p) ≤ 11 * (P.κmom * P.L) := hncl
  have hv1 : 1 ≤ Real.exp (3 * h) := Real.one_le_exp (by linarith)
  have hv2 : Real.exp (3 * h) ≤ 2 := by
    calc Real.exp (3 * h) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 h3
      _ = 2 := Real.exp_log (by norm_num)
  rw [hxA]
  exact dirPropMomBadOrEmpty_of_mem hside'.1
    (dirProp_mom_flag_subset hG (field := Oracle.normalizedField score) s (Real.exp (3 * h)) (s + 3 * h)
      (by rw [Real.log_exp]) hv1 hv2 _ _ ⟨0, hG.hJ⟩ hside'.1 g hacc hside'.2 hncl')

/-- The cache is the first positive probe of the starting run. -/
theorem dirProp_cache_eq_retained (hc : 0 < P.Jcov) (z : EuclideanSpace ℝ ι) (sd : DirApproxCoarseSeeds P ι) :
    dirApproxVCache P s score z sd =
      Tests.approxMomRetainedProbe (Oracle.normalizedField score) s P.a z
        (Oracle.anchorEstimate (Oracle.normalizedField score) s P.a z sd.startCov.1) P.Jcov ⟨0, hc⟩
        sd.startCov.2 := by
  unfold dirApproxVCache dirApproxFirstProbe Tests.approxMomRetainedProbe
  simp only [hc, dite_true]
  rfl

/-- A false acceptance at the starting slot, with the draw of the slot replaced by `g`, lies in the
exceptional set, provided `E_c` dominates the retained-probe accuracy. -/
theorem dirProp_start_flag_subset' (hG : DirPropMomGuards P k)
    (hEc : Tests.approxMomProbeOffset P.a k.p (1 / 32) k.R k.cCov P.L k.κp +
      Tests.approxMomProbeSlope P.a k.p (1 / 32) k.κp * (3 * (P.κmom * P.L)) ≤ Ec)
    (f : DirApproxFlat P ι) (z : EuclideanSpace ℝ ι) (g : DirApproxCovSeed ι P.Jcov)
    (hmem : (z, Function.update f (.startCov : DirApproxSlot P) g) ∈
      dirCertFlag prior P hJ s h score Ec j0 (dirPropSide prior P hJ s h score k mixedSide) .startCov) :
    g ∈ dirPropMomBadOrEmpty prior P k (Oracle.normalizedField score) s z ⟨0, hG.hJ⟩ := by
  obtain ⟨⟨hdec, hside⟩, hncl⟩ := hmem
  set f' := Function.update f (.startCov : DirApproxSlot P) g with hf'
  have hg : (dirApproxToSeeds f').startCov = g := by simp [dirApproxToSeeds, hf']
  have hdec' : dirApproxDecision P hJ s h score z (dirApproxToSeeds f') .startCov = true := hdec
  have hacc : (dirApproxVStart P s score z (dirApproxToSeeds f')).run.statistic ≤ P.κmom * P.L := by
    have : approxAccepts (dirApproxVStart P s score z (dirApproxToSeeds f')).run.statistic P.κmom P.L =
      true := hdec'
    exact (approxAccepts_iff _ _ _).1 this
  rw [dirCert_startStat_eq P s score z (dirApproxToSeeds f'), hg] at hacc
  have hside' : PosteriorExpMoment prior s z (1 / 32) k.K ∧
      DirPropMomScore prior P k (Oracle.normalizedField score) s z g := by
    have h1 := hside
    change PosteriorExpMoment prior s z (1 / 32) k.K ∧
      DirPropMomScore prior P k (Oracle.normalizedField score) s z (f' .startCov) at h1
    simpa [hf'] using h1
  have hncl' : ¬ (Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ 3 * (P.κmom * P.L) ∧
      ‖dirApproxVCache P s score z (dirApproxToSeeds f') - Channel.posteriorMean prior s z‖ ≤ Ec) := hncl
  rw [dirProp_cache_eq_retained s score hG.hJ z (dirApproxToSeeds f')] at hncl'
  have hg1 : (dirApproxToSeeds f').startCov = g := hg
  rw [hg1] at hncl'
  exact dirPropMomBadOrEmpty_of_mem hside'.1
    (dirProp_start_flag_subset hG (field := Oracle.normalizedField score) s z ⟨0, hG.hJ⟩ Ec hEc hside'.1 g hacc
      hside'.2 hncl')

theorem dirProp_slice_startCov (hG : DirPropMomGuards P k) (hscore : Measurable (Function.uncurry score))
    (hEc : Tests.approxMomProbeOffset P.a k.p (1 / 32) k.R k.cCov P.L k.κp +
      Tests.approxMomProbeSlope P.a k.p (1 / 32) k.κp * (3 * (P.κmom * P.L)) ≤ Ec)
    (q : EuclideanSpace ℝ ι × DirApproxFlat P ι) :
    approxAsmSlice (dirApproxLaw P ι) .startCov
      (dirCertFlag prior P hJ s h score Ec j0 (dirPropSide prior P hJ s h score k mixedSide) .startCov) q ≤
      dirPropMomBudget P k :=
  dirCert_slice_le_of_sound prior P hJ s h score Ec j0 (dirPropSide prior P hJ s h score k mixedSide)
    .startCov q (dirPropMomBadOrEmpty prior P k (Oracle.normalizedField score) s q.1 ⟨0, hG.hJ⟩)
    (dirPropMomBudget P k)
    (dirPropMomBadOrEmpty_measure_le hG (Oracle.measurable_normalizedField hscore) s q.1 ⟨0, hG.hJ⟩)
    (fun g hg => dirProp_start_flag_subset' hJ s h score mixedSide Ec j0 hG hEc q.2 q.1 g hg)

theorem dirProp_slice_eulerCov (hG : DirPropMomGuards P k) (hscore : Measurable (Function.uncurry score))
    (hh : 0 ≤ h) (h3 : 3 * h ≤ Real.log 2) (q : EuclideanSpace ℝ ι × DirApproxFlat P ι) :
    approxAsmSlice (dirApproxLaw P ι) .eulerCov
      (dirCertFlag prior P hJ s h score Ec j0 (dirPropSide prior P hJ s h score k mixedSide) .eulerCov) q ≤
      dirPropMomBudget P k :=
  dirCert_slice_le_of_sound prior P hJ s h score Ec j0 (dirPropSide prior P hJ s h score k mixedSide)
    .eulerCov q (dirPropMomBadOrEmpty prior P k (Oracle.normalizedField score) (s + 3 * h)
      (dirApproxVEulerPoint P s h score q.1 (dirApproxToSeeds q.2)) ⟨0, hG.hJ⟩)
    (dirPropMomBudget P k)
    (dirPropMomBadOrEmpty_measure_le hG (Oracle.measurable_normalizedField hscore) _ _ ⟨0, hG.hJ⟩)
    (fun g hg => dirProp_euler_flag_subset hJ s h score mixedSide Ec j0 hG hh h3 q.2 q.1 g hg)

theorem dirProp_slice_auxCov (hG : DirPropMomGuards P k) (hscore : Measurable (Function.uncurry score))
    (hh : 0 ≤ h) (h3 : 3 * h ≤ Real.log 2) (kk : Fin P.K) (p : Posterior.HullIndex P.J)
    (q : EuclideanSpace ℝ ι × DirApproxFlat P ι) :
    approxAsmSlice (dirApproxLaw P ι) (.auxCov kk p)
      (dirCertFlag prior P hJ s h score Ec j0 (dirPropSide prior P hJ s h score k mixedSide) (.auxCov kk p))
      q ≤ dirPropMomBudget P k :=
  dirCert_slice_le_of_sound prior P hJ s h score Ec j0 (dirPropSide prior P hJ s h score k mixedSide)
    (.auxCov kk p) q (dirPropMomBadOrEmpty prior P k (Oracle.normalizedField score) (s + 3 * h)
      (dirApproxVAuxPoint P hJ s h score q.1 (dirApproxToSeeds q.2) kk p) ⟨0, hG.hJ⟩)
    (dirPropMomBudget P k)
    (dirPropMomBadOrEmpty_measure_le hG (Oracle.measurable_normalizedField hscore) _ _ ⟨0, hG.hJ⟩)
    (fun g hg => dirProp_aux_flag_subset hJ s h score mixedSide Ec j0 hG hh h3 kk p q.2 q.1 g hg)

/-- At the slots without a test the conclusion is `True`, so the false acceptance event is empty. -/
theorem dirProp_flag_eq_empty_of_notest (σ : DirApproxSlot P) (hσ : ∀ z sd, dirCertConclusion prior P hJ s h score Ec j0 σ z sd)
    (side : DirApproxSlot P → Set (EuclideanSpace ℝ ι × DirApproxFlat P ι)) :
    dirCertFlag prior P hJ s h score Ec j0 side σ = ∅ := by
  ext q
  simp only [dirCertFlag, dirCertConclSet, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, mem_empty_iff_false,
    iff_false]
  exact fun hq => hq.2 (hσ _ _)

theorem dirProp_slice_node (kk : Fin P.K) (i i' : Fin P.J) (q : EuclideanSpace ℝ ι × DirApproxFlat P ι) :
    approxAsmSlice (dirApproxLaw P ι) (.node kk i i')
      (dirCertFlag prior P hJ s h score Ec j0 (dirPropSide prior P hJ s h score k mixedSide) (.node kk i i'))
      q ≤ 0 := by
  rw [dirProp_flag_eq_empty_of_notest hJ s h score Ec j0 (.node kk i i') (fun _ _ => trivial)]
  simp [approxAsmSlice]

theorem dirProp_slice_validation (i : Fin P.J) (j : Fin (P.Nval + 1))
    (q : EuclideanSpace ℝ ι × DirApproxFlat P ι) :
    approxAsmSlice (dirApproxLaw P ι) (.validation i j)
      (dirCertFlag prior P hJ s h score Ec j0 (dirPropSide prior P hJ s h score k mixedSide) (.validation i j))
      q ≤ 0 := by
  rw [dirProp_flag_eq_empty_of_notest hJ s h score Ec j0 (.validation i j) (fun _ _ => trivial)]
  simp [approxAsmSlice]

end Budget

/-! ### Measurability and dependence of the side conditions; the union bound -/

section Union

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k : DirPropConsts)
variable (mixedSide : Set (EuclideanSpace ℝ ι × DirApproxFlat P ι))

/-- The stage budgets: the second moment budget at the starting, Euler and auxiliary slots, the parameter
`δmix` at the mixed-time slot, and `0` at the slots without a test. -/
def dirPropStageBudget (δmix : ℝ≥0∞) : DirApproxSlot P → ℝ≥0∞
  | .startCov => dirPropMomBudget P k
  | .eulerCov => dirPropMomBudget P k
  | .mixed => δmix
  | .node _ _ _ => 0
  | .auxCov _ _ => dirPropMomBudget P k
  | .validation _ _ => 0

variable {prior P k mixedSide}

theorem measurableSet_dirPropSide (hscore : Measurable (Function.uncurry score))
    (hmix : MeasurableSet mixedSide) (σ : DirApproxSlot P) :
    MeasurableSet (dirPropSide prior P hJ s h score k mixedSide σ) := by
  cases σ with
  | startCov =>
    exact measurableSet_dirPropMomSetOf score hscore s measurable_fst
      ((measurable_pi_apply (.startCov : DirApproxSlot P)).comp measurable_snd)
  | eulerCov =>
    exact measurableSet_dirPropMomSetOf score hscore (s + 3 * h) (dirApprox_measurable_eulerPoint P s h score hscore)
      ((measurable_pi_apply (.eulerCov : DirApproxSlot P)).comp measurable_snd)
  | mixed => exact hmix
  | node kk i i' => exact MeasurableSet.univ
  | auxCov kk p =>
    exact measurableSet_dirPropMomSetOf score hscore (s + 3 * h)
      (dirApprox_measurable_auxPoint P hJ s h score hscore kk p)
      ((measurable_pi_apply (.auxCov kk p : DirApproxSlot P)).comp measurable_snd)
  | validation i j => exact MeasurableSet.univ

theorem dirPropSide_dependsThrough (hmix : ApproxAsmDependsThrough (.mixed : DirApproxSlot P) mixedSide)
    (σ : DirApproxSlot P) :
    ApproxAsmDependsThrough σ (dirPropSide prior P hJ s h score k mixedSide σ) := by
  intro z f f' hff
  cases σ with
  | startCov =>
    have hg : f .startCov = f' .startCov := hff _ le_rfl
    simp only [dirPropSide, dirPropMomSetOf, mem_ofPred_eq, hg]
  | eulerCov =>
    have hg : f .eulerCov = f' .eulerCov := hff _ le_rfl
    have hxE := dirProp_eulerPoint_congr_before s h score z (f := f) (f' := f') (fun u hu => hff u hu.le)
    simp only [dirPropSide, dirPropMomSetOf, mem_ofPred_eq, hg, hxE]
  | mixed => exact hmix z f f' hff
  | node kk i i' => simp [dirPropSide]
  | auxCov kk p =>
    have hg : f (.auxCov kk p) = f' (.auxCov kk p) := hff _ le_rfl
    have hxA := dirProp_auxPoint_congr_before hJ s h score z kk p (f := f) (f' := f') (fun u hu => hff u hu.le)
    simp only [dirPropSide, dirPropMomSetOf, mem_ofPred_eq, hg, hxA]
  | validation i j => simp [dirPropSide]

variable (Ec j0 : ℝ)

include hJ in
/-- **Union bound for the false acceptance events of the direct coarse step, with explicit side
conditions.**  Let `μ` be a finite measure of starting points and `ν = dirApproxSeedLaw`.  Under the guards
`DirPropMomGuards` and a mixed-time budget `δmix` (a hypothesis: the fresh-draw probability of the false
acceptance at the mixed-time slot, at every history), the probability that some reached stage has a false
acceptance (accepted, localization and score side conditions hold, conclusion fails) is at most
`μ(univ) · ∑_σ δ_σ`; the second moment slots contribute `dirPropMomBudget P k` each. -/
theorem dirProp_union_flag_le (hG : DirPropMomGuards P k) (hscore : Measurable (Function.uncurry score))
    (hh : 0 ≤ h) (h3 : 3 * h ≤ Real.log 2)
    (hEc : Tests.approxMomProbeOffset P.a k.p (1 / 32) k.R k.cCov P.L k.κp +
      Tests.approxMomProbeSlope P.a k.p (1 / 32) k.κp * (3 * (P.κmom * P.L)) ≤ Ec)
    (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ]
    (hmS : MeasurableSet mixedSide) (hmD : ApproxAsmDependsThrough (.mixed : DirApproxSlot P) mixedSide)
    (δmix : ℝ≥0∞)
    (hmix : ∀ q : EuclideanSpace ℝ ι × DirApproxFlat P ι,
      approxAsmSlice (dirApproxLaw P ι) .mixed
        (dirCertFlag prior P hJ s h score Ec j0 (dirPropSide prior P hJ s h score k mixedSide) .mixed) q ≤
        δmix) :
    (μ.prod (dirApproxSeedLaw P ι))
        (⋃ σ, dirApproxReach P hJ s h score σ ∩
          dirCertFlag prior P hJ s h score Ec j0 (dirPropSide prior P hJ s h score k mixedSide) σ) ≤
      μ univ * ∑ σ, dirPropStageBudget P k δmix σ := by
  refine (dirCert_union_flag_le prior P hJ s h score Ec j0 (dirPropSide prior P hJ s h score k mixedSide)
    hscore μ (measurableSet_dirPropSide hJ s h score hscore hmS) (dirPropSide_dependsThrough hJ s h score hmD)
    (dirPropStageBudget P k δmix) ?_).trans ?_
  · intro σ q _
    cases σ with
    | startCov => exact dirProp_slice_startCov hJ s h score mixedSide Ec j0 hG hscore hEc q
    | eulerCov => exact dirProp_slice_eulerCov hJ s h score mixedSide Ec j0 hG hscore hh h3 q
    | mixed => exact hmix q
    | node kk i i' => exact dirProp_slice_node hJ s h score mixedSide Ec j0 kk i i' q
    | auxCov kk p => exact dirProp_slice_auxCov hJ s h score mixedSide Ec j0 hG hscore hh h3 kk p q
    | validation i j => exact dirProp_slice_validation hJ s h score mixedSide Ec j0 i j q
  · have hmass : ∀ A : Set (EuclideanSpace ℝ ι × DirApproxFlat P ι),
        (μ.prod (dirApproxSeedLaw P ι)) A ≤ μ univ := fun A => by
      refine (measure_mono (subset_univ A)).trans ?_
      have := Measure.prod_prod (μ := μ) (ν := dirApproxSeedLaw P ι) univ univ
      rw [Set.univ_prod_univ, measure_univ (μ := dirApproxSeedLaw P ι), mul_one] at this
      exact this.le
    calc _ ≤ ∑ σ, dirPropStageBudget P k δmix σ * μ univ :=
          Finset.sum_le_sum fun σ _ => mul_le_mul' le_rfl (hmass _)
      _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun σ _ => mul_comm _ _

end Union

end SqrtDiffusion.Algorithm.DirectApprox
