import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLPropLaw
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLPropStage
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxPropMixed
import SqrtDiffusion.Tests.ApproxMoment.KLTest
import SqrtDiffusion.Tests.ApproxMoment.KLSoundTarget

/-!
# `main_upper_v3` with the forward KL program: the budget of the forward KL test (a global bound)

The forward KL test reads the direction arrays of the starting point and of all `J + 1` Euler points, so its false acceptance is
**not** a slice event of the last Euler slot (given the earlier arrays the last array cannot repair an atypical history).  Its
probability is bounded over the whole product of arrays (`docs/implementation/T5-v3-kl-chain.md`, Section 0, point 2):

* `dirKLKLLoc`: the history side condition: the forward moment conditions `mixedTimeMomentConditions` at every quadrature scale
  `v_j` (`j = 0, …, J+1`), with the precision condition of the Gaussian tilt estimates; a function of `z` alone (the cache is a raw
  evaluation).
* `dirKLKLSide`: `dirKLKLLoc` and the score side condition `|Ŝ_KL − S_KL| ≤ η` (median of the replicas of the score field versus of the
  exact replicas on the same arrays; its probability is `klStatisticError_probability_le`, a first-failure event).
* `dirKLKLBad`: the replica event `|S_KL − S*_KL| > δ` (exact-score median versus the quadrature target `S*_KL`).
* `dirKL_klFlag_subset` (deterministic): accepted ∧ side ∧ ¬(forward KL certificate `≤ k₀`) implies `z ∈ Loc` and the array lies in
  `dirKLKLBad z`, provided the dyadic certificate `hdy` (`S*_KL ≤ κℓ + η + δ ⇒ KL ≤ k₀`, `lem:dyadic-kl-certificate`; owned by the
  KL soundness agent) holds.
* `dirKL_klFlag_measure_le`: `(μ ⊗ ν)(dirKLKLFlag) ≤ μ(univ) · exp(−9J_cov/32)`, from `Tests.approxKLExactStatistic_close_except` and the
  identification of the law of the arrays (`dirKL_seedLaw_map_gauss`).
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory ProbabilityTheory Set InformationTheory
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Algorithm.Execution
universe u

/-! ### Measurability of the exact-score KL objects -/

section Meas

variable {ι : Type u} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω]

omit [Fintype ι] in
/-- The forward KL statistic of any jointly measurable field is measurable (generalization of
`dirApproxV3KLMeasurable_fieldStatistic`, which is for `Oracle.normalizedField score`). -/
theorem dirKL_measurable_fieldStatistic [Fintype ι] (field : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hfield : Measurable (Function.uncurry field)) (s vp ah : ℝ) (J Jc : ℕ)
    {z cache : Ω → EuclideanSpace ℝ ι} {G : Ω → Fin Jc → Fin (J + 2) → EuclideanSpace ℝ ι}
    (hz : Measurable z) (hc : Measurable cache) (hG : ∀ i j, Measurable (fun ω => G ω i j)) :
    Measurable (fun ω => Tests.approxKLFieldStatistic field s vp ah J Jc (z ω) (cache ω) (G ω)) := by
  unfold Tests.approxKLFieldStatistic
  have hmed := dirApproxV3KLMeasurable_median Jc
  refine hmed.comp (measurable_pi_iff.mpr fun i => ?_)
  unfold Tests.approxKLFieldReplica Tests.approxKLReplica Tests.approxKLNodeComponent Tests.approxKLComponent
    Tests.approxKLZeta
  have hsm : ∀ (c : ℝ) {f : Ω → EuclideanSpace ℝ ι}, Measurable f → Measurable (fun ω => c • f ω) :=
    fun c f hf => hf.const_smul c
  have hpt (j : Fin (J + 2)) : Measurable (fun ω => Tests.approxKLPoint vp J (z ω) (cache ω) j) := by
    unfold Tests.approxKLPoint
    exact hz.add (hsm (Tests.approxKLScale vp J j - 1) hc)
  have hpr (j : Fin (J + 2)) (sg : ℝ) : Measurable (fun ω => Tests.approxKLProbe field
      s vp ah J (z ω) (cache ω) j (sg • G ω i j)) := by
    unfold Tests.approxKLProbe
    exact Tests.measurable_covarianceHistoryProbeEstimate field _ ah _ _ _ (hpt j)
      (hsm (Tests.approxKLScale vp J j) hc) (hsm sg (hG i j))
      (hfield.comp (measurable_const.prodMk measurable_id))
  have hpr' (j : Fin (J + 2)) : Measurable (fun ω => Tests.approxKLProbe field
      s vp ah J (z ω) (cache ω) j (-(G ω i j))) := by
    have := hpr j (-1)
    simpa using this
  have hpr1 (j : Fin (J + 2)) : Measurable (fun ω => Tests.approxKLProbe field
      s vp ah J (z ω) (cache ω) j (G ω i j)) := by
    have := hpr j 1
    simpa using this
  have hnode (j : Fin (J + 2)) : Measurable (fun ω =>
      ⟪(z ω - cache ω), (1 / 2 : ℝ) • ((Tests.approxKLScale vp J j)⁻¹ • Tests.approxKLProbe
        field s vp ah J (z ω) (cache ω) j (G ω i j) - cache ω +
        ((Tests.approxKLScale vp J j)⁻¹ • Tests.approxKLProbe field s vp ah J
          (z ω) (cache ω) j (-(G ω i j)) - cache ω))⟫ -
      Tests.approxKLScale vp J j / (2 * Real.sqrt (Tests.approxKLPrecision vp ah J j)) *
        ⟪G ω i j, ((Tests.approxKLScale vp J j)⁻¹ • Tests.approxKLProbe field s vp ah J
          (z ω) (cache ω) j (G ω i j) - cache ω) -
          ((Tests.approxKLScale vp J j)⁻¹ • Tests.approxKLProbe field s vp ah J
          (z ω) (cache ω) j (-(G ω i j)) - cache ω)⟫) := by
    have a1 : Measurable (fun ω => (Tests.approxKLScale vp J j)⁻¹ • Tests.approxKLProbe
        field s vp ah J (z ω) (cache ω) j (G ω i j) - cache ω) :=
      (hsm _ (hpr1 j)).sub hc
    have a2 : Measurable (fun ω => (Tests.approxKLScale vp J j)⁻¹ • Tests.approxKLProbe
        field s vp ah J (z ω) (cache ω) j (-(G ω i j)) - cache ω) :=
      (hsm _ (hpr' j)).sub hc
    exact ((hz.sub hc).inner (hsm (1 / 2 : ℝ) (a1.add a2))).sub
      (Measurable.const_mul ((hG i j).inner (a1.sub a2)) _)
  exact (measurable_const.mul ((Finset.measurable_sum _ fun j _ => (hnode j).const_mul _).sub (hnode 0)))

/-- The quadrature target `S*_KL` is measurable in `z` and the cache. -/
theorem dirKL_measurable_klTarget (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (s vp : ℝ) (J : ℕ) {z cache : Ω → EuclideanSpace ℝ ι} (hz : Measurable z) (hc : Measurable cache) :
    Measurable (fun ω => Tests.approxKLTarget prior s vp J (z ω) (cache ω)) := by
  unfold Tests.approxKLTarget Tests.approxKLScalar
  refine Finset.measurable_sum _ fun j _ => Measurable.const_mul ?_ _
  have ho (v : ℝ) := Tests.measurable_historyMeanOffset prior s v z cache hz hc
  have ht (v : ℝ) := Tests.measurable_historyCovarianceTrace prior s v z cache hz hc
  have hn (v : ℝ) : Measurable (fun ω => ‖Tests.mixedTimeMeanOffset prior s (z ω) (cache ω) v‖ ^ 2) :=
    (ho v).norm.pow_const 2
  exact (Measurable.const_mul ((hz.sub hc).inner ((ho _).sub (ho _))) _).sub
    (Measurable.const_mul (((ht _).add (hn _)).sub ((ht _).add (hn _))) _)

end Meas

/-! ### The KL slot -/

section KL

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (P : DirApproxParams) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

/-- **The history side condition of the forward KL test** (a function of `z`): the forward moment conditions at every
quadrature scale and the precision conditions of the Gaussian tilt estimates. -/
def dirKLKLLoc (c0 C0 rate D L : ℝ) (z : EuclideanSpace ℝ ι) : Prop :=
  (∀ j : Fin (P.J + 2), Tests.mixedTimeMomentConditions prior s z (dirApproxV3Cache score s z)
    (Tests.approxKLScale (Real.exp (3 * h)) P.J j) c0 C0 D L) ∧
  ∀ j : Fin (P.J + 2), Tests.approxKLPrecision (Real.exp (3 * h)) P.a P.J j * 2 ^ 2 * D ≤
    Posterior.conditioningPrecisionThreshold (c0 / 2)
      (Posterior.conditioningRadiusCoefficient (c0 / 2) (C0 + c0) rate)

/-- **The side-condition set of the forward KL test**: `dirKLKLLoc` and the score side condition `|Ŝ_KL − S_KL| ≤ η`. -/
def dirKLKLSide (c0 C0 rate D L η : ℝ) : Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι) :=
  {q | dirKLKLLoc prior P s h score c0 C0 rate D L q.1 ∧
    |Tests.approxKLFieldStatistic (Oracle.normalizedField score) s (Real.exp (3 * h)) P.a P.J P.Jcov q.1
        (dirApproxV3Cache score s q.1) (dirApproxV3KLToSeeds q.2).gauss -
      Tests.approxKLExactStatistic prior s (Real.exp (3 * h)) P.a P.J P.Jcov q.1
        (dirApproxV3Cache score s q.1) (dirApproxV3KLToSeeds q.2).gauss| ≤ η}

/-- **The replica event**: the exact-score median is farther than `δ` from the quadrature target `S*_KL`. -/
def dirKLKLBad (δ : ℝ) (z cache : EuclideanSpace ℝ ι) : Set (Fin P.Jcov → Fin (P.J + 2) → EuclideanSpace ℝ ι) :=
  {Gs | δ < |Tests.approxKLExactStatistic prior s (Real.exp (3 * h)) P.a P.J P.Jcov z cache Gs -
    Tests.approxKLTarget prior s (Real.exp (3 * h)) P.J z cache|}

variable {prior P}

/-- **Deterministic core.**  A false acceptance of the forward KL test (accepted, side condition, forward KL certificate
`≤ k₀` fails) forces the array into the replica event, given the dyadic certificate
`S*_KL ≤ κ_mix ℓ_mix + η + δ ⇒ KL ≤ k₀` (`hdy`). -/
theorem dirKL_klFlag_subset (c0 C0 rate D L η δ k0 : ℝ)
    (hdy : ∀ z, dirKLKLLoc prior P s h score c0 C0 rate D L z →
      Tests.approxKLTarget prior s (Real.exp (3 * h)) P.J z (dirApproxV3Cache score s z) ≤
        P.κmix * P.ℓmix + η + δ → dirKLKLConclusion prior s h score k0 z)
    (q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι)
    (hq : q ∈ dirKLKLFlag prior P s h score k0 (dirKLKLSide prior P s h score c0 C0 rate D L η)) :
    dirKLKLLoc prior P s h score c0 C0 rate D L q.1 ∧
      (dirApproxV3KLToSeeds q.2).gauss ∈ dirKLKLBad prior P s h δ q.1 (dirApproxV3Cache score s q.1) := by
  obtain ⟨⟨hacc, hside⟩, hncl⟩ := hq
  have hacc' : Tests.approxKLFieldStatistic (Oracle.normalizedField score) s (Real.exp (3 * h)) P.a P.J P.Jcov q.1
      (dirApproxV3Cache score s q.1) (dirApproxV3KLToSeeds q.2).gauss ≤ P.κmix * P.ℓmix := by
    have := hacc
    simp only [mem_ofPred_eq, dirApproxV3KLVKLDecision_eq_field score P] at this
    exact (approxAccepts_iff _ _ _).1 this
  refine ⟨hside.1, ?_⟩
  by_contra hnb
  simp only [dirKLKLBad, mem_ofPred_eq, not_lt] at hnb
  apply hncl
  refine hdy q.1 hside.1 ?_
  have h1 := hside.2
  rw [abs_le] at h1 hnb
  linarith [h1.1, h1.2, hnb.1, hnb.2]

/-- **The dyadic certificate discharges `hdy`** (`lem:dyadic-kl-certificate`, `Tests.approxKLTarget_certificate`): from the starting moment `(κ, K₀)`, the raw cache
error `|m̂ − m_s(z)|² ≤ d₁` and `3h ≤ τ_*(κ)`, `S*_KL ≤ T` implies `KL(ν_{s,z}‖ν_{s+3h,Z^E}) ≤ T + 18h²K_H`. -/
theorem dirKL_klConclusion_of_target {κ K0 d1 T : ℝ} (hκ : 0 < κ) (hK0 : 0 ≤ K0) (hh0 : 0 ≤ h)
    (h3 : 3 * h ≤ forwardMomentsTauStar κ) (hJ1 : 1 ≤ P.J) (z : EuclideanSpace ℝ ι)
    (hm : PosteriorExpMoment prior s z κ K0)
    (hcache : ‖dirApproxV3Cache score s z - Channel.posteriorMean prior s z‖ ^ 2 ≤ d1)
    (ht : Tests.approxKLTarget prior s (Real.exp (3 * h)) P.J z (dirApproxV3Cache score s z) ≤ T) :
    dirKLKLConclusion prior s h score (T + Tests.klDyadicLower κ K0 d1 h) z := by
  have := (Tests.approxKLTarget_certificate prior hκ hK0 hm hcache hh0 h3 P.J hJ1).1
  unfold dirKLKLConclusion
  have e : (klDiv (Channel.posterior prior s z) (Channel.posterior prior (s + 3 * h)
      (Tests.cachedEulerPoint z (dirApproxV3Cache score s z) (Real.exp (3 * h))))).toReal =
      Tests.approxKLForward prior s h z (dirApproxV3Cache score s z) := rfl
  rw [e]
  linarith


/-- The event `E` (history in `Loc`, array in the replica event) is measurable. -/
theorem dirKL_measurableSet_klEvent (hscore : Measurable (Function.uncurry score)) (c0 C0 rate D L δ : ℝ) :
    MeasurableSet {q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι |
      dirKLKLLoc prior P s h score c0 C0 rate D L q.1 ∧
        (dirApproxV3KLToSeeds q.2).gauss ∈ dirKLKLBad prior P s h δ q.1 (dirApproxV3Cache score s q.1)} := by
  have hc := dirKL_measurable_cache P s score hscore (ι := ι)
  have hz : Measurable (fun q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι => q.1) := measurable_fst
  have hloc1 : MeasurableSet {q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι | ∀ j : Fin (P.J + 2),
      Tests.mixedTimeMomentConditions prior s q.1 (dirApproxV3Cache score s q.1)
        (Tests.approxKLScale (Real.exp (3 * h)) P.J j) c0 C0 D L} := by
    have : {q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι | ∀ j : Fin (P.J + 2),
      Tests.mixedTimeMomentConditions prior s q.1 (dirApproxV3Cache score s q.1)
        (Tests.approxKLScale (Real.exp (3 * h)) P.J j) c0 C0 D L} = ⋂ j : Fin (P.J + 2), {q |
      Tests.mixedTimeMomentConditions prior s q.1 (dirApproxV3Cache score s q.1)
        (Tests.approxKLScale (Real.exp (3 * h)) P.J j) c0 C0 D L} := by
      ext q; simp
    rw [this]
    exact MeasurableSet.iInter fun j => measurableSet_mixedMomentConditions prior s _ c0 C0 D L hz hc
  have hloc2 : MeasurableSet {_q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι | ∀ j : Fin (P.J + 2),
      Tests.approxKLPrecision (Real.exp (3 * h)) P.a P.J j * 2 ^ 2 * D ≤
        Posterior.conditioningPrecisionThreshold (c0 / 2)
          (Posterior.conditioningRadiusCoefficient (c0 / 2) (C0 + c0) rate)} := MeasurableSet.const _
  have hloc : MeasurableSet {q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι |
      dirKLKLLoc prior P s h score c0 C0 rate D L q.1} := hloc1.inter hloc2
  have hG : ∀ i j, Measurable (fun q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι =>
      (dirApproxV3KLToSeeds q.2).gauss i j) := fun i j =>
    dirApproxV3KL_measurable_gauss P (F := fun q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι => q.2)
      measurable_snd i j
  have hstat := dirKL_measurable_fieldStatistic (Channel.posteriorMean prior)
    ((Channel.measurable_posteriorMean prior)) s (Real.exp (3 * h)) P.a P.J P.Jcov hz hc hG
  have htarget := dirKL_measurable_klTarget prior s (Real.exp (3 * h)) P.J hz hc
  have hbad : MeasurableSet {q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι |
      (dirApproxV3KLToSeeds q.2).gauss ∈ dirKLKLBad prior P s h δ q.1 (dirApproxV3Cache score s q.1)} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (hstat.sub htarget))
  exact hloc.inter hbad

/-- **The forward KL budget (global bound).**  Under the forward moment conditions and the replica margin
`8·budget² ≤ δ²` (`eq:forward-kl-parameter-margin`) and the dyadic certificate `hdy`,
`(μ ⊗ ν)(false acceptance of the forward KL test) ≤ μ(univ) · exp(−9J_cov/32)`. -/
theorem dirKL_klFlag_measure_le (hscore : Measurable (Function.uncurry score)) (hh : 0 ≤ h)
    (h3 : 3 * h ≤ Real.log 2) (c0 C0 rate D L η δ k0 : ℝ)
    (hah : 0 < P.a) (hc0 : 0 < c0) (hD : 1 ≤ D) (hrate : 0 ≤ rate) (hK0 : 1 ≤ C0 * D) (hL : 1 ≤ L)
    (hLD : L ≤ D) (hδ : 0 < δ)
    (hB : 8 * (Tests.approxKLReplicaBudget (Real.exp (3 * h)) P.a P.J c0 C0 rate D 2 L) ^ 2 ≤ δ ^ 2)
    (hdy : ∀ z, dirKLKLLoc prior P s h score c0 C0 rate D L z →
      Tests.approxKLTarget prior s (Real.exp (3 * h)) P.J z (dirApproxV3Cache score s z) ≤
        P.κmix * P.ℓmix + η + δ → dirKLKLConclusion prior s h score k0 z)
    (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ] :
    (μ.prod (dirApproxV3KLSeedLaw P ι))
        (dirKLKLFlag prior P s h score k0 (dirKLKLSide prior P s h score c0 C0 rate D L η)) ≤
      μ univ * ENNReal.ofReal (Real.exp (-(9 * (P.Jcov : ℝ) / 32))) := by
  obtain ⟨hv1, hv2⟩ := dirCert_scale_bounds hh h3
  set E := {q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι |
      dirKLKLLoc prior P s h score c0 C0 rate D L q.1 ∧
        (dirApproxV3KLToSeeds q.2).gauss ∈ dirKLKLBad prior P s h δ q.1 (dirApproxV3Cache score s q.1)} with hE
  have hsub : dirKLKLFlag prior P s h score k0 (dirKLKLSide prior P s h score c0 C0 rate D L η) ⊆ E :=
    fun q hq => dirKL_klFlag_subset s h score c0 C0 rate D L η δ k0 hdy q hq
  have hEm := dirKL_measurableSet_klEvent (prior := prior) (P := P) s h score hscore c0 C0 rate D L δ
  refine (measure_mono hsub).trans ?_
  rw [Measure.prod_apply hEm]
  have hG : Measurable (fun f : DirApproxV3KLFlat P ι => fun i j => (dirApproxV3KLToSeeds f).gauss i j) :=
    measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
      dirApproxV3KL_measurable_gauss P (F := fun f : DirApproxV3KLFlat P ι => f) measurable_id i j
  have hpt : ∀ z : EuclideanSpace ℝ ι, dirApproxV3KLSeedLaw P ι (Prod.mk z ⁻¹' E) ≤
      ENNReal.ofReal (Real.exp (-(9 * (P.Jcov : ℝ) / 32))) := by
    intro z
    by_cases hloc : dirKLKLLoc prior P s h score c0 C0 rate D L z
    · have hsub2 : Prod.mk z ⁻¹' E ⊆ (fun f : DirApproxV3KLFlat P ι => fun i j =>
          (dirApproxV3KLToSeeds f).gauss i j) ⁻¹'
          dirKLKLBad prior P s h δ z (dirApproxV3Cache score s z) := fun f hf => hf.2
      refine (measure_mono hsub2).trans ?_
      refine (Measure.le_map_apply hG.aemeasurable _).trans ?_
      rw [dirKL_seedLaw_map_gauss P ι]
      exact Tests.approxKLExactStatistic_close_except prior s (Real.exp (3 * h)) P.a c0 C0 rate D L δ P.J P.Jcov z
        (dirApproxV3Cache score s z) hv1 hv2 hah hc0 hD hrate hK0 hL hLD hloc.1 hloc.2 hδ hB
    · have : Prod.mk z ⁻¹' E = ∅ := by
        ext f; simp only [hE, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        exact fun h => absurd h hloc
      rw [this]; simp
  calc ∫⁻ z, dirApproxV3KLSeedLaw P ι (Prod.mk z ⁻¹' E) ∂μ
      ≤ ∫⁻ _z, ENNReal.ofReal (Real.exp (-(9 * (P.Jcov : ℝ) / 32))) ∂μ := lintegral_mono hpt
    _ = μ univ * ENNReal.ofReal (Real.exp (-(9 * (P.Jcov : ℝ) / 32))) := by
        rw [lintegral_const]; ring

end KL

end SqrtDiffusion.Algorithm.DirectApprox
