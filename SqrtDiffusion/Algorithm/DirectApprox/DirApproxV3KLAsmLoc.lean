import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLPropUnion

/-!
# End-to-end assembly (v3, forward KL): the corrected side condition of the forward KL test (defect D2)

`docs/implementation/T5-v3-assembly.md`, item (c).  `dirKLKLLoc` of `DirApproxV3KLPropKL.lean` has only the forward moment conditions
at the quadrature scales and the precision condition; `dirKL_klConclusion_of_target` (the dyadic certificate) additionally needs the
starting exponential moment `PosteriorExpMoment prior s z κ K₀` and the raw cache accuracy `‖m̂ - m_s(z)‖² ≤ d₁`.  Here:

* `dirKLKLLocFull`: `dirKLKLLoc` together with the two missing conditions, a function of `z` alone (the cache is a raw evaluation);
* `dirKLKLSideFull`: the corresponding side set with the score side condition `|Ŝ_KL - S_KL| ≤ η`;
* `dirKL_klFlag_measure_le_full`: the false acceptance event of the forward KL test with this side set has measure at most
  `μ(univ)·exp(−9J_cov/32)`, with **no** hypothesis `hdy`: it is discharged by `dirKL_klConclusion_of_target`
  (`k₀ = κ_mix ℓ_mix + η + δ + klDyadicLower κ K₀ d₁ h`);
* `dirKL_union_total_le_full`: the total false acceptance probability (second moment slots and forward KL test).
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory Set InformationTheory
open scoped RealInnerProductSpace ENNReal BigOperators

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Algorithm.Execution
universe u

section Full

variable {ι : Type u} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (P : DirApproxParams) (s h : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

/-- **The corrected history side condition of the forward KL test** (defect D2 of the KL chain review): `dirKLKLLoc`, the starting
exponential moment `(κ, K₀)` and the raw cache accuracy `‖m̂_s(z) - m_s(z)‖² ≤ d₁`. -/
def dirKLKLLocFull (c0 C0 rate D L κ K0 d1 : ℝ) (z : EuclideanSpace ℝ ι) : Prop :=
  dirKLKLLoc prior P s h score c0 C0 rate D L z ∧ PosteriorExpMoment prior s z κ K0 ∧
    ‖dirApproxV3Cache score s z - Channel.posteriorMean prior s z‖ ^ 2 ≤ d1

/-- The side-condition set of the forward KL test with the corrected `Loc`. -/
def dirKLKLSideFull (c0 C0 rate D L κ K0 d1 η : ℝ) : Set (EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι) :=
  {q | dirKLKLLocFull prior P s h score c0 C0 rate D L κ K0 d1 q.1 ∧
    |Tests.approxKLFieldStatistic (Oracle.normalizedField score) s (Real.exp (3 * h)) P.a P.J P.Jcov q.1
        (dirApproxV3Cache score s q.1) (dirApproxV3KLToSeeds q.2).gauss -
      Tests.approxKLExactStatistic prior s (Real.exp (3 * h)) P.a P.J P.Jcov q.1
        (dirApproxV3Cache score s q.1) (dirApproxV3KLToSeeds q.2).gauss| ≤ η}

variable {prior P}

/-- The corrected side set is contained in the old one. -/
theorem dirKLKLSideFull_subset (c0 C0 rate D L κ K0 d1 η : ℝ) :
    dirKLKLSideFull prior P s h score c0 C0 rate D L κ K0 d1 η ⊆ dirKLKLSide prior P s h score c0 C0 rate D L η :=
  fun _ hq => ⟨hq.1.1, hq.2⟩

/-- **Deterministic core with the corrected side condition.**  A false acceptance of the forward KL test (accepted, corrected side
condition, forward KL certificate `≤ k₀ = κ_mix ℓ_mix + η + δ + klDyadicLower κ K₀ d₁ h` fails) forces the array into the replica
event, with the dyadic certificate proved (not assumed). -/
theorem dirKL_klFlag_subset_full {κ K0 d1 : ℝ} (c0 C0 rate D L η δ : ℝ) (hκ : 0 < κ) (hK0 : 0 ≤ K0) (hh0 : 0 ≤ h)
    (h3 : 3 * h ≤ forwardMomentsTauStar κ) (hJ1 : 1 ≤ P.J)
    (q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι)
    (hq : q ∈ dirKLKLFlag prior P s h score
      (P.κmix * P.ℓmix + η + δ + Tests.klDyadicLower κ K0 d1 h)
      (dirKLKLSideFull prior P s h score c0 C0 rate D L κ K0 d1 η)) :
    dirKLKLLoc prior P s h score c0 C0 rate D L q.1 ∧
      (dirApproxV3KLToSeeds q.2).gauss ∈ dirKLKLBad prior P s h δ q.1 (dirApproxV3Cache score s q.1) := by
  obtain ⟨⟨hacc, hside⟩, hncl⟩ := hq
  have hacc' : Tests.approxKLFieldStatistic (Oracle.normalizedField score) s (Real.exp (3 * h)) P.a P.J P.Jcov q.1
      (dirApproxV3Cache score s q.1) (dirApproxV3KLToSeeds q.2).gauss ≤ P.κmix * P.ℓmix := by
    have := hacc
    simp only [mem_ofPred_eq, dirApproxV3KLVKLDecision_eq_field score P] at this
    exact (approxAccepts_iff _ _ _).1 this
  refine ⟨hside.1.1, ?_⟩
  by_contra hnb
  simp only [dirKLKLBad, mem_ofPred_eq, not_lt] at hnb
  apply hncl
  have h1 := hside.2
  rw [abs_le] at h1 hnb
  have ht : Tests.approxKLTarget prior s (Real.exp (3 * h)) P.J q.1 (dirApproxV3Cache score s q.1) ≤
      P.κmix * P.ℓmix + η + δ := by
    linarith [h1.1, h1.2, hnb.1, hnb.2]
  exact dirKL_klConclusion_of_target (P := P) s h score hκ hK0 hh0 h3 hJ1 q.1 hside.1.2.1 hside.1.2.2 ht

/-- **The replica event** `E = {q | Loc_old(z) ∧ the arrays lie in the replica event of `dirKLKLBad`}` has measure at most
`μ(univ)·exp(−9J_cov/32)` (`Tests.approxKLExactStatistic_close_except` and the law of the arrays), under the replica margin
`8·budget² ≤ δ²` (`eq:forward-kl-parameter-margin`).  Both the false acceptance and the false rejection of the forward KL test lie in it. -/
theorem dirKL_klEvent_measure_le (hscore : Measurable (Function.uncurry score)) (hh : 0 ≤ h)
    (h3 : 3 * h ≤ Real.log 2) (c0 C0 rate D L δ : ℝ)
    (hah : 0 < P.a) (hc0 : 0 < c0) (hD : 1 ≤ D) (hrate : 0 ≤ rate) (hK0' : 1 ≤ C0 * D) (hL : 1 ≤ L)
    (hLD : L ≤ D) (hδ : 0 < δ)
    (hB : 8 * (Tests.approxKLReplicaBudget (Real.exp (3 * h)) P.a P.J c0 C0 rate D 2 L) ^ 2 ≤ δ ^ 2)
    (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ] :
    (μ.prod (dirApproxV3KLSeedLaw P ι))
        {q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι |
          dirKLKLLoc prior P s h score c0 C0 rate D L q.1 ∧
            (dirApproxV3KLToSeeds q.2).gauss ∈ dirKLKLBad prior P s h δ q.1 (dirApproxV3Cache score s q.1)} ≤
      μ univ * ENNReal.ofReal (Real.exp (-(9 * (P.Jcov : ℝ) / 32))) := by
  obtain ⟨hv1, hv2⟩ := dirCert_scale_bounds hh h3
  set E := {q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι |
      dirKLKLLoc prior P s h score c0 C0 rate D L q.1 ∧
        (dirApproxV3KLToSeeds q.2).gauss ∈ dirKLKLBad prior P s h δ q.1 (dirApproxV3Cache score s q.1)} with hE
  have hEm := dirKL_measurableSet_klEvent (prior := prior) (P := P) s h score hscore c0 C0 rate D L δ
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
        (dirApproxV3Cache score s z) hv1 hv2 hah hc0 hD hrate hK0' hL hLD hloc.1 hloc.2 hδ hB
    · have : Prod.mk z ⁻¹' E = ∅ := by
        ext f; simp only [hE, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        exact fun h => absurd h hloc
      rw [this]; simp
  calc ∫⁻ z, dirApproxV3KLSeedLaw P ι (Prod.mk z ⁻¹' E) ∂μ
      ≤ ∫⁻ _z, ENNReal.ofReal (Real.exp (-(9 * (P.Jcov : ℝ) / 32))) ∂μ := lintegral_mono hpt
    _ = μ univ * ENNReal.ofReal (Real.exp (-(9 * (P.Jcov : ℝ) / 32))) := by
        rw [lintegral_const]; ring

/-- **The forward KL budget (global bound) with the corrected side condition and no dyadic hypothesis.**  Under the replica
margin `8·budget² ≤ δ²` (`eq:forward-kl-parameter-margin`), the quadrature margin and the parameter guards,
`(μ ⊗ ν)(false acceptance of the forward KL test) ≤ μ(univ) · exp(−9J_cov/32)`. -/
theorem dirKL_klFlag_measure_le_full {κ K0 d1 : ℝ} (hscore : Measurable (Function.uncurry score)) (hh : 0 ≤ h)
    (h3 : 3 * h ≤ Real.log 2) (hκ : 0 < κ) (hK0 : 0 ≤ K0) (h3κ : 3 * h ≤ forwardMomentsTauStar κ)
    (hJ1 : 1 ≤ P.J) (c0 C0 rate D L η δ : ℝ)
    (hah : 0 < P.a) (hc0 : 0 < c0) (hD : 1 ≤ D) (hrate : 0 ≤ rate) (hK0' : 1 ≤ C0 * D) (hL : 1 ≤ L)
    (hLD : L ≤ D) (hδ : 0 < δ)
    (hB : 8 * (Tests.approxKLReplicaBudget (Real.exp (3 * h)) P.a P.J c0 C0 rate D 2 L) ^ 2 ≤ δ ^ 2)
    (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ] :
    (μ.prod (dirApproxV3KLSeedLaw P ι))
        (dirKLKLFlag prior P s h score (P.κmix * P.ℓmix + η + δ + Tests.klDyadicLower κ K0 d1 h)
          (dirKLKLSideFull prior P s h score c0 C0 rate D L κ K0 d1 η)) ≤
      μ univ * ENNReal.ofReal (Real.exp (-(9 * (P.Jcov : ℝ) / 32))) := by
  have hsub : dirKLKLFlag prior P s h score (P.κmix * P.ℓmix + η + δ + Tests.klDyadicLower κ K0 d1 h)
      (dirKLKLSideFull prior P s h score c0 C0 rate D L κ K0 d1 η) ⊆
      {q : EuclideanSpace ℝ ι × DirApproxV3KLFlat P ι |
        dirKLKLLoc prior P s h score c0 C0 rate D L q.1 ∧
          (dirApproxV3KLToSeeds q.2).gauss ∈ dirKLKLBad prior P s h δ q.1 (dirApproxV3Cache score s q.1)} :=
    fun q hq => dirKL_klFlag_subset_full s h score c0 C0 rate D L η δ hκ hK0 hh h3κ hJ1 q hq
  exact (measure_mono hsub).trans (dirKL_klEvent_measure_le s h score hscore hh h3 c0 C0 rate D L δ hah hc0 hD hrate
    hK0' hL hLD hδ hB μ)

variable (k : DirKLConsts) (Ec : ℝ) (hJ : 2 ≤ P.J)

include hJ in
/-- **Total false acceptance probability of the coarse step, with the corrected forward KL side condition**: the second moment slots and
the forward KL test (`dirKL_union_total_le` with `hdy` proved). -/
theorem dirKL_union_total_le_full {κ K0 d1 : ℝ} (hGs : DirKLMomGuards P k k.cs k.Ks)
    (hGf : DirKLMomGuards P k k.cf k.Kf)
    (hscore : Measurable (Function.uncurry score)) (hh : 0 ≤ h) (h3 : 3 * h ≤ Real.log 2)
    (hκ : 0 < κ) (hK0 : 0 ≤ K0) (h3κ : 3 * h ≤ forwardMomentsTauStar κ) (hJ1 : 1 ≤ P.J)
    (c0 C0 rate D L η δ : ℝ)
    (hah : 0 < P.a) (hc0 : 0 < c0) (hD : 1 ≤ D) (hrate : 0 ≤ rate) (hK0' : 1 ≤ C0 * D) (hL : 1 ≤ L)
    (hLD : L ≤ D) (hδ : 0 < δ)
    (hB : 8 * (Tests.approxKLReplicaBudget (Real.exp (3 * h)) P.a P.J c0 C0 rate D 2 L) ^ 2 ≤ δ ^ 2)
    (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ] :
    (μ.prod (dirApproxV3KLSeedLaw P ι))
        ((⋃ σ, dirApproxV3KLReach P hJ s h score σ ∩
          dirKLFlag prior P hJ s h score Ec (dirKLSide prior P hJ s h score k Ec) σ) ∪
          dirKLKLFlag prior P s h score (P.κmix * P.ℓmix + η + δ + Tests.klDyadicLower κ K0 d1 h)
            (dirKLKLSideFull prior P s h score c0 C0 rate D L κ K0 d1 η)) ≤
      μ univ * (∑ σ, dirKLStageBudget P k σ + ENNReal.ofReal (Real.exp (-(9 * (P.Jcov : ℝ) / 32)))) := by
  refine (measure_union_le _ _).trans ?_
  rw [mul_add]
  exact add_le_add (dirKL_union_flag_le_slots hJ s h score Ec hGs hGf hscore hh h3 μ)
    (dirKL_klFlag_measure_le_full s h score hscore hh h3 hκ hK0 h3κ hJ1 c0 C0 rate D L η δ hah hc0 hD hrate hK0' hL
      hLD hδ hB μ)

end Full

end SqrtDiffusion.Algorithm.DirectApprox
