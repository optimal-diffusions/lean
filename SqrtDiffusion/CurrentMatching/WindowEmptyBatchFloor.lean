import SqrtDiffusion.CurrentMatching.WindowFirstQueryFloor
import SqrtDiffusion.CurrentMatching.PreprocessingFirstPublic

/-! The empty clean batch recovers the same no-preprocessing constant floor. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Set
open scoped ENNReal
namespace SqrtDiffusion.CurrentMatching.WindowPreprocessing
open DiffusionLower DiffusionLower.CurrentManuscript DiffusionLower.Revision20261203 Preprocessing KernelCompiler

theorem trainingLaw_zero {d : ℕ} (P : Measure (Euc d)) [IsProbabilityMeasure P] :
    trainingLaw 0 P=Measure.dirac (0:PairData d 0) := by
  ext E hE
  by_cases h : (0:PairData d 0)∈E
  · have he : E=univ := Set.eq_univ_of_forall (fun x => (Subsingleton.elim x 0).symm ▸ h)
    simp only [he,measure_univ]
  · have he : E=∅ := by
      ext x
      constructor
      · intro hx
        exact (h ((Subsingleton.elim x 0) ▸ hx)).elim
      · simp only [mem_empty_iff_false,false_implies]
    simp only [he,measure_empty]

private theorem empty_metric_congr {d : ℕ} (P Q R : Measure (Euc d))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R] (h : Q=R) :
    totalVariationDistance P Q=totalVariationDistance P R := by subst R; rfl

theorem public_empty_batch_floor {d : ℕ} (hd : 1≤d) {δ esc τ : ℝ}
    (hδ : 0<δ) (hδ1 : δ≤1) (he : 0≤esc) (hτ : τ≤1/4)
    (T : PublicTwoStage d 0) (S : Set (Input d d δ esc))
    (hClass : allTimePointwiseClass d d δ esc⊆S)
    (hTerm : ∀ I∈S, publicTerminates T I)
    (hRisk : ∀ I∈S, publicCleanLoss false T I≤τ) :
    ENNReal.ofReal (1/8)≤publicFreshCountOn T S := by
  obtain ⟨A⟩ := exists_realization T
  let B := firstProgram (prepProgram A) (freshProgram A)
  let μ := (Measure.dirac (0:PairData d 0)).prod (tapeLaw.prod tapeLaw)
  have hCount (I : Input d d δ esc) : B.expectedCount I.positiveOracle μ=publicFreshCount T I := by
    have H := public_first_count A I
    rw [trainingLaw_zero] at H
    simpa only [Nat.cast_zero,zero_add] using H
  have hSup : positiveCountOn B μ S=publicFreshCountOn T S := by
    unfold positiveCountOn publicFreshCountOn
    congr 1
    funext I
    exact hCount I.val
  rw [← hSup]
  apply constant_query_tv_quarter B μ (show 0<d by omega) (by exact_mod_cast hd) hδ hδ1
  · intro b
    exact hClass (literalSignInput_allTimePointwise (show 0<d by omega) (by exact_mod_cast hd) hδ hδ1 he b)
  · intro I
    have H := public_first_terminates A I.val (hTerm I.val I.property)
    rw [trainingLaw_zero] at H
    exact H
  · intro I
    let _ := programCleanKernel_markov B (tapeLaw.prod tapeLaw) I.val.positiveOracle I.val.measurable_positiveOracle
    have hOut : positiveOutput B μ I.val=programCleanKernel B (tapeLaw.prod tapeLaw) I.val.positiveOracle 0 := by
      rw [programCleanKernel_apply B _ _ I.val.measurable_positiveOracle 0]
      change μ.map (B.result I.val.positiveOracle)=_
      rw [show μ=(Measure.dirac (0:PairData d 0)).prod (tapeLaw.prod tapeLaw) from rfl,
        Measure.dirac_prod,Measure.map_map (B.measurable_result' I.val.measurable_positiveOracle) measurable_prodMk_left]
      rfl
    have hLoss := public_first_clean_law A I.val (hTerm I.val I.property)
    rw [trainingLaw_zero] at hLoss
    have hAt : programCleanKernel B (tapeLaw.prod tapeLaw) I.val.positiveOracle 0=publicCleanKernel T I.val 0 := by
      obtain ⟨D,hD⟩ := hLoss.exists
      simpa only [show D=0 from Subsingleton.elim D 0] using hD
    have hRiskAt : totalVariationDistance I.val.target (publicCleanKernel T I.val 0)≤τ := by
      have H := hRisk I.val I.property
      change (∫ D, totalVariationDistance I.val.target (publicCleanKernel T I.val D) ∂trainingLaw 0 I.val.prior)≤τ at H
      rwa [trainingLaw_zero,integral_dirac] at H
    exact (empty_metric_congr I.val.target _ _ (hOut.trans hAt)).le.trans (hRiskAt.trans hτ)

end SqrtDiffusion.CurrentMatching.WindowPreprocessing
