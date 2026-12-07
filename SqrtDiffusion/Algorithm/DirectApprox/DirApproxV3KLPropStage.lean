import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLPropMom
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxWireNode

/-!
# `main_upper_v3` with the forward KL program: stage budgets of the second moment slots and the union bound

Retarget of `DirApproxPropStage.lean` (plan: `docs/implementation/T5-v3-kl-chain.md`, Section 1.3).  This module instantiates the
hypothesis `hδ` of `dirKL_union_flag_le` (`DirApproxV3KLCertMeasure.lean`) for the starting test, the second moment tests at the
`J + 1` Euler quadrature points and the `2 J²` auxiliary tests of every round:

* `dirKLSide`: the side-condition family.  At a second moment slot it is `DirKLMomSide` at the slot's nominal point: the
  exponential moment bound (exponent `c_s` at the starting point, `c_f` at the forward points), the anchor accuracy and the
  prescribed returned-estimate errors of the slot's own antithetic probes.  At the cache slot it is the cache accuracy
  `|m̂_s(z) − m_s(z)| ≤ E_c` (the raw score error: no test, empty false acceptance event).  Nodes and validation: `univ`.
* `dirKL_slice_startCov/eulerCov/auxCov`: at **every** history `q` the fresh-draw probability of the false acceptance event of the
  slot is at most `dirKLMomBudget P k = (2^{-p} + 2e^{-J_cov/16}) + κ_p^{-p}`.  The probability of the side conditions failing is
  the first-failure event of `prop:predictor-certificate` (ii), not part of this budget.
* `dirKL_union_flag_le_slots`: the probability that some reached slot has a false acceptance is at most
  `μ(univ) · ∑_σ dirKLStageBudget σ`.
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

/-! ### Scales of the quadrature points -/

section Scales

variable (P : DirApproxParams) {h : ℝ}

/-- For `3h ≤ log 2` every quadrature scale `v_j` lies in `[1, 2]`. -/
theorem dirKL_scale_bounds (hh : 0 ≤ h) (h3 : 3 * h ≤ Real.log 2) (j : Fin (P.J + 2)) :
    1 ≤ dirApproxV3KLScale P h j ∧ dirApproxV3KLScale P h j ≤ 2 := by
  obtain ⟨hv1, hv2⟩ := dirCert_scale_bounds hh h3
  exact ⟨Tests.one_le_approxKLScale hv1 P.J j, (Tests.approxKLScale_le hv1 P.J j).trans hv2⟩

end Scales

/-! ### The side conditions -/

section Side

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k : DirKLConsts)

/-- The side condition `DirKLMomSide` at a nominal point `x`, anchor and draw depending on `(z, flat seeds)`, as a set. -/
def dirKLMomSetOf (c K u : ℝ) (x anchor : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι → EuclideanSpace ℝ ι)
    (g : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι → Fin P.Jcov → EuclideanSpace ℝ ι) :
    Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι) :=
  {q | DirKLMomSide prior P k (Oracle.normalizedField score) c K u (x q) (anchor q) (g q)}

/-- **The side-condition family of the coarse step with the forward KL stage.** -/
def dirKLSide (Ec : ℝ) :
    DirApproxV3KLSlot P → Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι)
  | .cache => {q | ‖dirApproxV3Cache score s q.1 - Channel.posteriorMean prior s q.1‖ ≤ Ec}
  | .startCov => dirKLMomSetOf prior P score k k.cs k.Ks s (fun q => q.1)
      (fun q => dirApproxV3Cache score s q.1) (fun q => q.2 .startCov)
  | .eulerCov l => dirKLMomSetOf prior P score k k.cf k.Kf (dirApproxV3KLTime P s h l.succ)
      (fun q => dirApproxV3KLPoint P h q.1 (dirApproxV3Cache score s q.1) l.succ)
      (fun q => dirApproxV3KLCenter P h (dirApproxV3Cache score s q.1) l.succ) (fun q => q.2 (.eulerCov l))
  | .node _ _ _ => univ
  | .auxCov kk p => dirKLMomSetOf prior P score k k.cf k.Kf (s + 3 * h)
      (fun q => dirApproxV3VAuxPoint P hJ s h score q.1 (dirApproxV3KLToSeeds q.2).toV3 kk p)
      (fun q => dirApproxV3LookAheadCenter h (dirApproxV3Cache score s q.1)) (fun q => q.2 (.auxCov kk p))
  | .validation _ _ => univ

variable {prior P k}

theorem measurableSet_dirKLMomSide {field : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hfield : Measurable (Function.uncurry field)) (c K u : ℝ) {Ω' : Type*} [MeasurableSpace Ω']
    {x anchor : Ω' → EuclideanSpace ℝ ι} {g : Ω' → Fin P.Jcov → EuclideanSpace ℝ ι}
    (hx : Measurable x) (hβ : Measurable anchor) (hg : Measurable g) :
    MeasurableSet {q | DirKLMomSide prior P k field c K u (x q) (anchor q) (g q)} := by
  have hf : Measurable (field (u + Real.log (Oracle.queryScale P.a))) :=
    hfield.comp (measurable_const.prodMk measurable_id)
  have hm : Measurable (Channel.posteriorMean prior (u + Real.log (Oracle.queryScale P.a))) :=
    (Oracle.measurable_posteriorMean prior).comp (measurable_const.prodMk measurable_id)
  have hcomp (i : Fin P.Jcov) (sgn : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hsgn : Measurable sgn) :
      MeasurableSet {q | ‖Tests.covarianceProbeEstimate field u P.a (x q) (anchor q) (sgn (g q i)) -
        Tests.covarianceProbeEstimate (Channel.posteriorMean prior) u P.a (x q) (anchor q) (sgn (g q i))‖ ≤
          k.cCov * Real.sqrt P.a * P.L} := by
    have hgi : Measurable (fun q => sgn (g q i)) := hsgn.comp ((measurable_pi_apply i).comp hg)
    exact measurableSet_le
      ((Tests.measurable_covarianceHistoryProbeEstimate field u P.a _ _ _ hx hβ hgi hf).sub
        (Tests.measurable_covarianceHistoryProbeEstimate (Channel.posteriorMean prior) u P.a _ _ _ hx hβ hgi
          hm)).norm measurable_const
  have hset : {q | DirKLMomSide prior P k field c K u (x q) (anchor q) (g q)} =
      {q | PosteriorExpMoment prior u (x q) c K} ∩ ({q | ‖anchor q - Channel.posteriorMean prior u (x q)‖ ≤ k.R} ∩
        ⋂ i : Fin P.Jcov, ({q | ‖Tests.covarianceProbeEstimate field u P.a (x q) (anchor q) (g q i) -
          Tests.covarianceProbeEstimate (Channel.posteriorMean prior) u P.a (x q) (anchor q) (g q i)‖ ≤
            k.cCov * Real.sqrt P.a * P.L} ∩
          {q | ‖Tests.covarianceProbeEstimate field u P.a (x q) (anchor q) (-g q i) -
            Tests.covarianceProbeEstimate (Channel.posteriorMean prior) u P.a (x q) (anchor q) (-g q i)‖ ≤
              k.cCov * Real.sqrt P.a * P.L})) := by
    ext q
    simp only [DirKLMomSide, Tests.covarianceReturnedErrorBoundsA, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  rw [hset]
  exact (measurableSet_posteriorExpMoment_general prior u c K hx).inter
    ((measurableSet_le (hβ.sub ((Oracle.measurable_posteriorMean prior).comp
      (measurable_const.prodMk hx))).norm measurable_const).inter
      (MeasurableSet.iInter fun i => (hcomp i id measurable_id).inter (hcomp i Neg.neg measurable_neg)))

theorem measurableSet_dirKLMomSetOf (hscore : Measurable (Function.uncurry score)) (c K u : ℝ)
    {x anchor : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι → EuclideanSpace ℝ ι}
    {g : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι → Fin P.Jcov → EuclideanSpace ℝ ι}
    (hx : Measurable x) (hβ : Measurable anchor) (hg : Measurable g) :
    MeasurableSet (dirKLMomSetOf prior P score k c K u x anchor g) :=
  measurableSet_dirKLMomSide (Oracle.measurable_normalizedField hscore) c K u hx hβ hg

end Side

/-! ### The slots do not read their own draw: the nominal points and the cache -/

section Depend

variable {ι : Type u} [Fintype ι]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (z : EuclideanSpace ℝ ι)

theorem dirKL_toSeeds_gauss_update_start (f : DirApproxV3KLFlat P ι) (g : Fin P.Jcov → EuclideanSpace ℝ ι) (i : Fin P.Jcov) :
    (dirApproxV3KLToSeeds (Function.update f (.startCov : DirApproxV3KLSlot P) g)).gauss i 0 = g i := by
  simp [dirApproxV3KLToSeeds]

theorem dirKL_toSeeds_gauss_update_euler (f : DirApproxV3KLFlat P ι) (l : Fin (P.J + 1))
    (g : Fin P.Jcov → EuclideanSpace ℝ ι) (i : Fin P.Jcov) :
    (dirApproxV3KLToSeeds (Function.update f (.eulerCov l : DirApproxV3KLSlot P) g)).gauss i l.succ = g i := by
  simp [dirApproxV3KLToSeeds]

theorem dirKL_toSeeds_auxGauss_update (f : DirApproxV3KLFlat P ι) (kk : Fin P.K) (p : Posterior.HullIndex P.J)
    (g : Fin P.Jcov → EuclideanSpace ℝ ι) :
    (dirApproxV3KLToSeeds (Function.update f (.auxCov kk p : DirApproxV3KLSlot P) g)).auxGauss kk p = g := by
  simp [dirApproxV3KLToSeeds, kk.2]

/-- The executed auxiliary point does not read the draw of the auxiliary slot (nor later slots). -/
theorem dirKL_auxPoint_congr_before (kk : Fin P.K) (p : Posterior.HullIndex P.J) {f f' : DirApproxV3KLFlat P ι}
    (hff : ∀ u, u < (.auxCov kk p : DirApproxV3KLSlot P) → f u = f' u) :
    dirApproxV3VAuxPoint P hJ s h score z (dirApproxV3KLToSeeds f).toV3 kk p =
      dirApproxV3VAuxPoint P hJ s h score z (dirApproxV3KLToSeeds f').toV3 kk p := by
  have hr : ∀ j, j ≤ kk.val →
      (dirApproxV3KLToSeeds f).toV3.rounds j = (dirApproxV3KLToSeeds f').toV3.rounds j := by
    intro j hj
    have hjk : j < P.K := lt_of_le_of_lt hj kk.2
    exact dirApproxV3KL_toSeeds_rounds_congr P f f' ⟨j, hjk⟩
      (fun i i' => hff _ (lt_of_le_of_ne (dirApproxV3KL_node_le_auxCov ⟨j, hjk⟩ kk hj i i' p) (by nofun)))
  unfold dirApproxV3VAuxPoint
  rw [dirApproxV3VRoundData_congr P hJ s h score z _ _ kk hr]

end Depend

/-! ### The stage budgets -/

section Budget

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k : DirKLConsts) (Ec k0 : ℝ)

variable {prior P k}

/-- A false acceptance at the Euler slot `l` (point `j = l + 1`), with the draw of the slot replaced by `g`, lies in the
exceptional set. -/
theorem dirKL_euler_flag_subset (hG : DirKLMomGuards P k k.cf k.Kf) (hh : 0 ≤ h) (h3 : 3 * h ≤ Real.log 2)
    (l : Fin (P.J + 1)) (f : DirApproxV3KLFlat P ι) (z : EuclideanSpace ℝ ι) (g : Fin P.Jcov → EuclideanSpace ℝ ι)
    (hmem : (z, Function.update f (.eulerCov l : DirApproxV3KLSlot P) g) ∈
      dirKLFlag prior P hJ s h score Ec (dirKLSide prior P hJ s h score k Ec) (.eulerCov l)) :
    g ∈ dirKLMomBadOrEmpty prior P k k.cf k.Kf (dirApproxV3KLTime P s h l.succ)
      (dirApproxV3KLPoint P h z (dirApproxV3Cache score s z) l.succ)
      (dirApproxV3KLCenter P h (dirApproxV3Cache score s z) l.succ) ⟨0, hG.hJ⟩ := by
  obtain ⟨⟨hdec, hside⟩, hncl⟩ := hmem
  set f' := Function.update f (.eulerCov l : DirApproxV3KLSlot P) g with hf'
  have hdirs : dirApproxV3KLDirs (dirApproxV3KLToSeeds f') l.succ = g := by
    funext i
    exact dirKL_toSeeds_gauss_update_euler P f l g i
  have hdec' : dirApproxV3KLDecision P hJ s h score z (dirApproxV3KLToSeeds f') (.eulerCov l) = true := hdec
  have hacc : approxAccepts (dirApproxV3KLVEulerStat P s h score z (dirApproxV3KLToSeeds f') l) P.κmom P.L =
      true := by
    simp only [dirApproxV3KLDecision, Bool.and_eq_true] at hdec'
    exact hdec'.1
  have hacc' := (approxAccepts_iff _ _ _).1 hacc
  rw [dirKL_eulerStat_eq P s h score z _ hG.ha hG.hJ l, hdirs] at hacc'
  have hside' : DirKLMomSide prior P k (Oracle.normalizedField score) k.cf k.Kf (dirApproxV3KLTime P s h l.succ)
      (dirApproxV3KLPoint P h z (dirApproxV3Cache score s z) l.succ)
      (dirApproxV3KLCenter P h (dirApproxV3Cache score s z) l.succ) g := by
    have h1 := hside
    change DirKLMomSide prior P k (Oracle.normalizedField score) k.cf k.Kf (dirApproxV3KLTime P s h l.succ)
      (dirApproxV3KLPoint P h z (dirApproxV3Cache score s z) l.succ)
      (dirApproxV3KLCenter P h (dirApproxV3Cache score s z) l.succ) (f' (.eulerCov l)) at h1
    simpa [hf'] using h1
  have hncl' : ¬ Tests.approxMomTarget prior s (dirApproxV3KLScale P h l.succ) (dirApproxV3Cache score s z)
      (dirApproxV3KLPoint P h z (dirApproxV3Cache score s z) l.succ) ≤ 11 * (P.κmom * P.L) := hncl
  obtain ⟨hv1, hv2⟩ := dirKL_scale_bounds P hh h3 l.succ
  exact dirKLMomBadOrEmpty_of_mem hside'.1 hside'.2.1
    (dirKL_mom_flag_subset hG s (dirApproxV3KLScale P h l.succ) (dirApproxV3KLTime P s h l.succ) rfl hv1 hv2 _ _ _
      ⟨0, hG.hJ⟩ hside'.1 hside'.2.1 g hacc' hside'.2.2 hncl')

/-- A false acceptance at the auxiliary slot `(kk, p)`, with the draw of the slot replaced by `g`, lies in the exceptional set. -/
theorem dirKL_aux_flag_subset (hG : DirKLMomGuards P k k.cf k.Kf) (hh : 0 ≤ h) (h3 : 3 * h ≤ Real.log 2)
    (kk : Fin P.K) (p : Posterior.HullIndex P.J) (f : DirApproxV3KLFlat P ι) (z : EuclideanSpace ℝ ι)
    (g : Fin P.Jcov → EuclideanSpace ℝ ι)
    (hmem : (z, Function.update f (.auxCov kk p : DirApproxV3KLSlot P) g) ∈
      dirKLFlag prior P hJ s h score Ec (dirKLSide prior P hJ s h score k Ec) (.auxCov kk p)) :
    g ∈ dirKLMomBadOrEmpty prior P k k.cf k.Kf (s + 3 * h)
      (dirApproxV3VAuxPoint P hJ s h score z (dirApproxV3KLToSeeds f).toV3 kk p)
      (dirApproxV3LookAheadCenter h (dirApproxV3Cache score s z)) ⟨0, hG.hJ⟩ := by
  obtain ⟨⟨hdec, hside⟩, hncl⟩ := hmem
  set f' := Function.update f (.auxCov kk p : DirApproxV3KLSlot P) g with hf'
  have hbefore : ∀ u, u < (.auxCov kk p : DirApproxV3KLSlot P) → f u = f' u := fun u hu => by
    simp [hf', Function.update_of_ne hu.ne]
  have hxA := dirKL_auxPoint_congr_before P hJ s h score z kk p hbefore
  have hdec' : dirApproxV3KLDecision P hJ s h score z (dirApproxV3KLToSeeds f') (.auxCov kk p) = true := hdec
  have hacc : approxAccepts (dirApproxV3KLVAuxStat P s h score z (dirApproxV3KLToSeeds f') hJ kk p) P.κmom P.L =
      true := by
    simpa only [dirApproxV3KLDecision] using hdec'
  have hacc' := (approxAccepts_iff _ _ _).1 hacc
  rw [dirKL_auxStat_eq P s h score z _ hJ hG.ha hG.hJ kk p, dirKL_toSeeds_auxGauss_update P f kk p g] at hacc'
  have hside' : DirKLMomSide prior P k (Oracle.normalizedField score) k.cf k.Kf (s + 3 * h)
      (dirApproxV3VAuxPoint P hJ s h score z (dirApproxV3KLToSeeds f').toV3 kk p)
      (dirApproxV3LookAheadCenter h (dirApproxV3Cache score s z)) g := by
    have h1 := hside
    change DirKLMomSide prior P k (Oracle.normalizedField score) k.cf k.Kf (s + 3 * h)
      (dirApproxV3VAuxPoint P hJ s h score z (dirApproxV3KLToSeeds f').toV3 kk p)
      (dirApproxV3LookAheadCenter h (dirApproxV3Cache score s z)) (f' (.auxCov kk p)) at h1
    simpa [hf'] using h1
  have hncl' : ¬ Tests.approxMomTarget prior s (Real.exp (3 * h)) (dirApproxV3Cache score s z)
      (dirApproxV3VAuxPoint P hJ s h score z (dirApproxV3KLToSeeds f').toV3 kk p) ≤ 11 * (P.κmom * P.L) := hncl
  obtain ⟨hv1, hv2⟩ := dirCert_scale_bounds hh h3
  rw [← hxA] at hside' hncl' hacc'
  exact dirKLMomBadOrEmpty_of_mem hside'.1 hside'.2.1
    (dirKL_mom_flag_subset hG s (Real.exp (3 * h)) (s + 3 * h) (by rw [Real.log_exp]) hv1 hv2 _ _ _
      ⟨0, hG.hJ⟩ hside'.1 hside'.2.1 g hacc' hside'.2.2 hncl')

/-- A false acceptance at the starting slot, with the draw of the slot replaced by `g`, lies in the exceptional set. -/
theorem dirKL_start_flag_subset' (hG : DirKLMomGuards P k k.cs k.Ks)
    (f : DirApproxV3KLFlat P ι) (z : EuclideanSpace ℝ ι) (g : Fin P.Jcov → EuclideanSpace ℝ ι)
    (hmem : (z, Function.update f (.startCov : DirApproxV3KLSlot P) g) ∈
      dirKLFlag prior P hJ s h score Ec (dirKLSide prior P hJ s h score k Ec) .startCov) :
    g ∈ (if PosteriorExpMoment prior s z k.cs k.Ks ∧
        ‖dirApproxV3Cache score s z - Channel.posteriorMean prior s z‖ ≤ k.R then
      Tests.covarianceGaussianBadA prior s P.a k.p k.cs k.C₀ k.rate k.D k.B z (dirApproxV3Cache score s z) P.Jcov
      else ∅) := by
  obtain ⟨⟨hdec, hside⟩, hncl⟩ := hmem
  set f' := Function.update f (.startCov : DirApproxV3KLSlot P) g with hf'
  have hdec' : dirApproxV3KLDecision P hJ s h score z (dirApproxV3KLToSeeds f') .startCov = true := hdec
  have hacc : approxAccepts (dirApproxV3KLVStart P s score z (dirApproxV3KLToSeeds f')).run.statistic P.κmom P.L =
      true := by
    simpa only [dirApproxV3KLDecision] using hdec'
  have hacc' := (approxAccepts_iff _ _ _).1 hacc
  have hdirs : dirApproxV3KLDirs (dirApproxV3KLToSeeds f') 0 = g := by
    funext i
    exact dirKL_toSeeds_gauss_update_start P f g i
  rw [dirKL_startStat_eq P s score z _ hG.ha, hdirs] at hacc'
  have hside' : DirKLMomSide prior P k (Oracle.normalizedField score) k.cs k.Ks s z (dirApproxV3Cache score s z) g := by
    have h1 := hside
    change DirKLMomSide prior P k (Oracle.normalizedField score) k.cs k.Ks s z (dirApproxV3Cache score s z)
      (f' .startCov) at h1
    simpa [hf'] using h1
  have hncl' : ¬ Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ 3 * (P.κmom * P.L) := hncl
  have hcond : PosteriorExpMoment prior s z k.cs k.Ks ∧
      ‖dirApproxV3Cache score s z - Channel.posteriorMean prior s z‖ ≤ k.R := ⟨hside'.1, hside'.2.1⟩
  simp only [hcond, and_self, ↓reduceIte]
  exact dirKL_start_flag_subset hG s z _ hside'.1 hside'.2.1 g hacc' hside'.2.2 hncl'

/-- Slice at the starting slot. -/
theorem dirKL_slice_startCov (hG : DirKLMomGuards P k k.cs k.Ks) (q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι) :
    approxAsmSlice (dirApproxV3KLLaw P ι) .startCov
      (dirKLFlag prior P hJ s h score Ec (dirKLSide prior P hJ s h score k Ec) .startCov) q ≤ dirKLMomBudget P k := by
  refine dirKL_slice_le_of_sound prior P hJ s h score Ec (dirKLSide prior P hJ s h score k Ec) .startCov q
    (if PosteriorExpMoment prior s q.1 k.cs k.Ks ∧
        ‖dirApproxV3Cache score s q.1 - Channel.posteriorMean prior s q.1‖ ≤ k.R then
      Tests.covarianceGaussianBadA prior s P.a k.p k.cs k.C₀ k.rate k.D k.B q.1 (dirApproxV3Cache score s q.1) P.Jcov
      else ∅) (dirKLMomBudget P k) ?_
    (fun g hg => dirKL_start_flag_subset' hJ s h score Ec hG q.2 q.1 g hg)
  show dirApproxV3KLGaussProbes ι P.Jcov _ ≤ _
  split_ifs with hloc
  · exact dirKLStartBad_measure_le hG s q.1 _ hloc.1 hloc.2
  · simp

/-- Slice at an Euler slot. -/
theorem dirKL_slice_eulerCov (hG : DirKLMomGuards P k k.cf k.Kf) (hh : 0 ≤ h) (h3 : 3 * h ≤ Real.log 2)
    (l : Fin (P.J + 1)) (q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι) :
    approxAsmSlice (dirApproxV3KLLaw P ι) (.eulerCov l)
      (dirKLFlag prior P hJ s h score Ec (dirKLSide prior P hJ s h score k Ec) (.eulerCov l)) q ≤
      dirKLMomBudget P k :=
  dirKL_slice_le_of_sound prior P hJ s h score Ec (dirKLSide prior P hJ s h score k Ec) (.eulerCov l) q
    (dirKLMomBadOrEmpty prior P k k.cf k.Kf (dirApproxV3KLTime P s h l.succ)
      (dirApproxV3KLPoint P h q.1 (dirApproxV3Cache score s q.1) l.succ)
      (dirApproxV3KLCenter P h (dirApproxV3Cache score s q.1) l.succ) ⟨0, hG.hJ⟩)
    (dirKLMomBudget P k) (dirKLMomBadOrEmpty_measure_le hG _ _ _ _)
    (fun g hg => dirKL_euler_flag_subset hJ s h score Ec hG hh h3 l q.2 q.1 g hg)

/-- Slice at an auxiliary slot. -/
theorem dirKL_slice_auxCov (hG : DirKLMomGuards P k k.cf k.Kf) (hh : 0 ≤ h) (h3 : 3 * h ≤ Real.log 2)
    (kk : Fin P.K) (p : Posterior.HullIndex P.J) (q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι) :
    approxAsmSlice (dirApproxV3KLLaw P ι) (.auxCov kk p)
      (dirKLFlag prior P hJ s h score Ec (dirKLSide prior P hJ s h score k Ec) (.auxCov kk p)) q ≤
      dirKLMomBudget P k :=
  dirKL_slice_le_of_sound prior P hJ s h score Ec (dirKLSide prior P hJ s h score k Ec) (.auxCov kk p) q
    (dirKLMomBadOrEmpty prior P k k.cf k.Kf (s + 3 * h)
      (dirApproxV3VAuxPoint P hJ s h score q.1 (dirApproxV3KLToSeeds q.2).toV3 kk p)
      (dirApproxV3LookAheadCenter h (dirApproxV3Cache score s q.1)) ⟨0, hG.hJ⟩)
    (dirKLMomBudget P k) (dirKLMomBadOrEmpty_measure_le hG _ _ _ _)
    (fun g hg => dirKL_aux_flag_subset hJ s h score Ec hG hh h3 kk p q.2 q.1 g hg)

/-- At the slots without a test the conclusion is `True` (or equal to the side condition at the cache), so the false acceptance
event is empty. -/
theorem dirKL_flag_eq_empty (σ : DirApproxV3KLSlot P)
    (hσ : ∀ z sd, dirKLConclusion prior P hJ s h score Ec σ z sd)
    (side : DirApproxV3KLSlot P → Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι)) :
    dirKLFlag prior P hJ s h score Ec side σ = ∅ := by
  ext q
  simp only [dirKLFlag, dirKLConclSet, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false]
  exact fun hq => hq.2 (hσ _ _)

theorem dirKL_slice_node (kk : Fin P.K) (i i' : Fin P.J) (q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι) :
    approxAsmSlice (dirApproxV3KLLaw P ι) (.node kk i i')
      (dirKLFlag prior P hJ s h score Ec (dirKLSide prior P hJ s h score k Ec) (.node kk i i')) q ≤ 0 := by
  rw [dirKL_flag_eq_empty hJ s h score Ec (.node kk i i') (fun _ _ => trivial)]
  simp [approxAsmSlice]

theorem dirKL_slice_validation (i : Fin P.J) (j : Fin (P.Nval + 1)) (q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι) :
    approxAsmSlice (dirApproxV3KLLaw P ι) (.validation i j)
      (dirKLFlag prior P hJ s h score Ec (dirKLSide prior P hJ s h score k Ec) (.validation i j)) q ≤ 0 := by
  rw [dirKL_flag_eq_empty hJ s h score Ec (.validation i j) (fun _ _ => trivial)]
  simp [approxAsmSlice]

/-- At the cache slot the side condition is the conclusion: no false acceptance. -/
theorem dirKL_slice_cache (q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι) :
    approxAsmSlice (dirApproxV3KLLaw P ι) .cache
      (dirKLFlag prior P hJ s h score Ec (dirKLSide prior P hJ s h score k Ec) .cache) q ≤ 0 := by
  have : dirKLFlag prior P hJ s h score Ec (dirKLSide prior P hJ s h score k Ec) .cache = ∅ := by
    ext q'
    simp only [dirKLFlag, dirKLConclSet, dirKLSide, dirKLConclusion, mem_inter_iff, mem_compl_iff, mem_ofPred_eq,
      mem_empty_iff_false, iff_false]
    exact fun hq => hq.2 hq.1.2
  rw [this]
  simp [approxAsmSlice]

end Budget

/-! ### Measurability and dependence of the side conditions; the union bound -/

section Union

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k : DirKLConsts) (Ec k0 : ℝ)

/-- The stage budgets: the second moment budget at the starting, Euler and auxiliary slots, `0` elsewhere. -/
def dirKLStageBudget : DirApproxV3KLSlot P → ℝ≥0∞
  | .cache => 0
  | .startCov => dirKLMomBudget P k
  | .eulerCov _ => dirKLMomBudget P k
  | .node _ _ _ => 0
  | .auxCov _ _ => dirKLMomBudget P k
  | .validation _ _ => 0

variable {prior P k}

theorem measurableSet_dirKLSide (hscore : Measurable (Function.uncurry score)) (σ : DirApproxV3KLSlot P) :
    MeasurableSet (dirKLSide prior P hJ s h score k Ec σ) := by
  cases σ with
  | cache =>
    exact measurableSet_le ((dirKL_measurable_cache P s score hscore).sub
      (RetainedComparison.approxAsm_measurable_posteriorMean prior s measurable_fst)).norm measurable_const
  | startCov =>
    exact measurableSet_dirKLMomSetOf score hscore _ _ _ measurable_fst (dirKL_measurable_cache P s score hscore)
      ((measurable_pi_apply (.startCov : DirApproxV3KLSlot P)).comp measurable_snd)
  | eulerCov l =>
    have hc := dirKL_measurable_cache P s score hscore (ι := ι)
    exact measurableSet_dirKLMomSetOf score hscore _ _ _ (dirKL_measurable_eulerPoint P s h score hscore l.succ)
      (by
        unfold dirApproxV3KLCenter dirApproxV3KLScale
        exact hc.const_smul (Tests.approxKLScale (Real.exp (3 * h)) P.J (l.succ : ℕ)))
      ((measurable_pi_apply (.eulerCov l : DirApproxV3KLSlot P)).comp measurable_snd)
  | node kk i i' => exact MeasurableSet.univ
  | auxCov kk p =>
    have hc := dirKL_measurable_cache P s score hscore (ι := ι)
    exact measurableSet_dirKLMomSetOf score hscore _ _ _ (dirKL_measurable_auxPoint P hJ s h score hscore kk p)
      (by
        unfold dirApproxV3LookAheadCenter
        exact hc.const_smul (Real.exp (3 * h)))
      ((measurable_pi_apply (.auxCov kk p : DirApproxV3KLSlot P)).comp measurable_snd)
  | validation i j => exact MeasurableSet.univ

theorem dirKLSide_dependsThrough (σ : DirApproxV3KLSlot P) :
    ApproxAsmDependsThrough σ (dirKLSide prior P hJ s h score k Ec σ) := by
  intro z f f' hff
  cases σ with
  | cache => simp [dirKLSide]
  | startCov =>
    have hg : f .startCov = f' .startCov := hff _ le_rfl
    simp only [dirKLSide, dirKLMomSetOf, mem_ofPred_eq, hg]
  | eulerCov l =>
    have hg : f (.eulerCov l) = f' (.eulerCov l) := hff _ le_rfl
    simp only [dirKLSide, dirKLMomSetOf, mem_ofPred_eq, hg]
  | node kk i i' => simp [dirKLSide]
  | auxCov kk p =>
    have hg : f (.auxCov kk p) = f' (.auxCov kk p) := hff _ le_rfl
    have hxA := dirKL_auxPoint_congr_before P hJ s h score z kk p (f := f) (f' := f') (fun u hu => hff u hu.le)
    simp only [dirKLSide, dirKLMomSetOf, mem_ofPred_eq, hg, hxA]
  | validation i j => simp [dirKLSide]

include hJ in
/-- **Union bound for the false acceptance events of the second moment slots, with explicit side conditions.**  Let `μ` be a
finite measure of starting points and `ν = dirApproxV3KLSeedLaw`.  Under the guards `DirKLMomGuards`, the probability that some
reached slot has a false acceptance (accepted, localization, anchor and score side conditions hold, conclusion fails) is at most
`μ(univ) · ∑_σ δ_σ`; the second moment slots contribute `dirKLMomBudget P k` each.  The forward KL event is separate
(`dirKLKLFlag`). -/
theorem dirKL_union_flag_le_slots (hGs : DirKLMomGuards P k k.cs k.Ks) (hGf : DirKLMomGuards P k k.cf k.Kf)
    (hscore : Measurable (Function.uncurry score)) (hh : 0 ≤ h) (h3 : 3 * h ≤ Real.log 2)
    (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ] :
    (μ.prod (dirApproxV3KLSeedLaw P ι))
        (⋃ σ, dirApproxV3KLReach P hJ s h score σ ∩
          dirKLFlag prior P hJ s h score Ec (dirKLSide prior P hJ s h score k Ec) σ) ≤
      μ univ * ∑ σ, dirKLStageBudget P k σ := by
  refine (dirKL_union_flag_le prior P hJ s h score Ec (dirKLSide prior P hJ s h score k Ec) hscore μ
    (measurableSet_dirKLSide hJ s h score Ec hscore) (dirKLSide_dependsThrough hJ s h score Ec)
    (dirKLStageBudget P k) ?_).trans ?_
  · intro σ q _
    cases σ with
    | cache => exact dirKL_slice_cache hJ s h score Ec q
    | startCov => exact dirKL_slice_startCov hJ s h score Ec hGs q
    | eulerCov l => exact dirKL_slice_eulerCov hJ s h score Ec hGf hh h3 l q
    | node kk i i' => exact dirKL_slice_node hJ s h score Ec kk i i' q
    | auxCov kk p => exact dirKL_slice_auxCov hJ s h score Ec hGf hh h3 kk p q
    | validation i j => exact dirKL_slice_validation hJ s h score Ec i j q
  · have hmass : ∀ A : Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι),
        (μ.prod (dirApproxV3KLSeedLaw P ι)) A ≤ μ univ := fun A => by
      refine (measure_mono (subset_univ A)).trans ?_
      have := Measure.prod_prod (μ := μ) (ν := dirApproxV3KLSeedLaw P ι) univ univ
      rw [Set.univ_prod_univ, measure_univ (μ := dirApproxV3KLSeedLaw P ι), mul_one] at this
      exact this.le
    calc _ ≤ ∑ σ, dirKLStageBudget P k σ * μ univ :=
          Finset.sum_le_sum fun σ _ => mul_le_mul' le_rfl (hmass _)
      _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun σ _ => mul_comm _ _

end Union

end SqrtDiffusion.Algorithm.DirectApprox
