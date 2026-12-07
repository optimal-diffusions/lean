import DiffusionLower.Dense.RevisedOracleEnergy
import DiffusionLower.Cloud.RevisedPosterior

/-!
# Agreement and joint measurability of the literal revised dense oracle

The true posterior of the atom-and-Gaussian target yields the exact score
formula, not a proxy. The oracle equals the fixed reference off the exact
likelihood-or-loss revealing set of (4.8).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace DiffusionLower.Dense.Revised
noncomputable section

open DiffusionLower.Dense (cloudSize cloudSize_pos omega cutoff cutoff_le_one cutoff_nonneg
  cutoff_of_le_one cutoff_of_two_le contDiff_cutoff)

theorem integrable_gaussianKernel_smul_id {d : ℕ} (μ : Measure (Euc d))
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) {t : ℝ} (ht : 0 < t) (x : Euc d) :
    Integrable (fun y => gaussianKernel d t (x - y) • y) μ := by
  change Integrable ((fun y => gaussianKernel d t (x - y)) • id) μ
  apply (hμ.integrable (by norm_num)).bdd_smul (PhysicalChannel.densityConstant d t)
    (by unfold gaussianKernel; fun_prop)
  filter_upwards [] with y
  rw [Real.norm_eq_abs, abs_of_pos (gaussianKernel_pos ht _),
    PhysicalChannel.gaussianKernel_eq_quadratic ht]
  exact mul_le_of_le_one_right (PhysicalChannel.densityConstant_pos ht).le
    (SqrtDiffusion.Channel.quadraticWeight_le_one _ _ _)

/-- The actual posterior first moment written as a normalized physical integral. -/
theorem posteriorMean_eq_weighted_integral {d : ℕ} (μ : Measure (Euc d))
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) {t : ℝ} (ht : 0 < t) (x : Euc d) :
    PhysicalChannel.posteriorMean μ t x = (smoothedDensity μ t x)⁻¹ •
      ∫ y, gaussianKernel d t (x - y) • y ∂μ := by
  have _hi := integrable_gaussianKernel_smul_id μ hμ ht x
  rw [PhysicalChannel.posteriorMean, PhysicalChannel.posterior_eq_withDensity μ ht x,
    integral_withDensity_eq_integral_toReal_smul]
  · simp_rw [ENNReal.toReal_ofReal (div_nonneg (gaussianKernel_pos ht _).le
      (PhysicalChannel.smoothedDensity_pos μ ht x).le), div_eq_inv_mul, mul_smul]
    exact integral_smul _ _
  · unfold gaussianKernel smoothedDensity
    fun_prop
  · exact Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top

private theorem memLp_id_prior {d M : ℕ} (C : Book d M) (beta : ℝ)
    [IsProbabilityMeasure (prior C beta)] : MemLp (id : Euc d → Euc d) 2 (prior C beta) :=
  MemLp.of_bound (by fun_prop) _ (ae_norm_prior_le C beta)

theorem posteriorMean_prior {d M : ℕ} (hd : 0 < d) (hM : 1 ≤ M) (C : Book d M)
    {beta t : ℝ} (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1 / 2)
    (ht : 0 < t) (x : Euc d) :
    PhysicalChannel.posteriorMean (prior C beta) t x = referenceMean d t x +
      (omega M beta / likelihoodRatio C beta t x) • fullNumerator C t x := by
  let _ := Cloud.Revised.isProbabilityMeasure_reference hd
  let _ := isProbabilityMeasure_prior hd hM C hbeta (by linarith)
  have hg := referenceDensity_pos hd ht x
  have hL : 0 < likelihoodRatio C beta t x :=
    lt_of_lt_of_le (by norm_num) (half_le_likelihoodRatio hd C hbeta hbeta' ht x)
  have href : (∫ y, gaussianKernel d t (x - y) • y ∂Cloud.Revised.reference d) =
      referenceDensity d t x • referenceMean d t x := by
    rw [referenceMean, posteriorMean_eq_weighted_integral _ (Cloud.Revised.memLp_reference (show 1 ≤ d from hd)) ht]
    rw [smul_smul]
    change _ = (referenceDensity d t x * (referenceDensity d t x)⁻¹) • _
    rw [mul_inv_cancel₀ hg.ne', one_smul]
  rw [posteriorMean_eq_weighted_integral _ (memLp_id_prior C beta) ht,
    integral_prior C hbeta (by linarith) _
      (integrable_gaussianKernel_smul_id _ (Cloud.Revised.memLp_reference (show 1 ≤ d from hd)) ht x), href,
    smoothedDensity_prior hd C hbeta (by linarith) ht x]
  have hweight (ij : WordIndex M) : atomWeight M beta ij *
      gaussianKernel d t (x - (C ij : Euc d)) =
      omega M beta * referenceDensity d t x * likelihoodWeight C t x ij := by
    change (omega M beta / (cloudSize M ij.1 : ℝ)) *
      gaussianKernel d t (x - (C ij : Euc d)) = _
    unfold likelihoodWeight
    have hn : (cloudSize M ij.1 : ℝ) ≠ 0 := by exact_mod_cast (cloudSize_pos M ij.1).ne'
    field_simp [hn, hg.ne']
  simp only [smul_smul, hweight]
  have hword (ij : WordIndex M) : (C ij : Euc d) =
      posteriorResidual C t x ij + referenceMean d t x := by
    unfold posteriorResidual
    abel
  simp_rw [hword, smul_add]
  rw [Finset.sum_add_distrib, ← Finset.sum_smul]
  have hsum : (∑ ij, omega M beta * referenceDensity d t x * likelihoodWeight C t x ij) =
      omega M beta * referenceDensity d t x * ∑ ij, likelihoodWeight C t x ij := by
    rw [Finset.mul_sum]
  rw [hsum]
  have hv : (∑ ij, (omega M beta * referenceDensity d t x * likelihoodWeight C t x ij) •
      posteriorResidual C t x ij) =
      (omega M beta * referenceDensity d t x) • fullNumerator C t x := by
    simp only [fullNumerator, Finset.smul_sum, smul_smul]
  rw [hv]
  have hcoef : (1 - beta) * referenceDensity d t x +
      omega M beta * referenceDensity d t x * ∑ ij, likelihoodWeight C t x ij =
      likelihoodRatio C beta t x * referenceDensity d t x := by
    unfold likelihoodRatio
    ring
  rw [add_comm ((omega M beta * referenceDensity d t x) • fullNumerator C t x),
    ← smul_add, ← add_assoc, ← add_smul, hcoef, smul_add, smul_smul, smul_smul,
    inv_mul_cancel₀ (mul_pos hL hg).ne', one_smul]
  congr 1
  field_simp [hL.ne', hg.ne']

/-- The source's score decomposition for the literal target and reference scores. -/
theorem exactScore_prior {d M : ℕ} (hd : 0 < d) (hM : 1 ≤ M) (C : Book d M)
    {beta t : ℝ} (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1 / 2)
    (ht : 0 < t) (x : Euc d) :
    exactScore (prior C beta) t x = exactScore (Cloud.Revised.reference d) t x +
      (omega M beta / (t * likelihoodRatio C beta t x)) • fullNumerator C t x := by
  let _ := Cloud.Revised.isProbabilityMeasure_reference hd
  let _ := isProbabilityMeasure_prior hd hM C hbeta (by linarith)
  rw [PhysicalChannel.exactScore_eq _ (memLp_id_prior C beta) ht,
    PhysicalChannel.exactScore_eq _ (Cloud.Revised.memLp_reference (show 1 ≤ d from hd)) ht,
    posteriorMean_prior hd hM C hbeta hbeta' ht x]
  rw [add_sub_right_comm, smul_add, smul_smul]
  have hc : t⁻¹ * (omega M beta / likelihoodRatio C beta t x) =
      omega M beta / (t * likelihoodRatio C beta t x) := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [hc]
  rfl

theorem measurable_fullNumerator {d M : ℕ} (hd : 0 < d) :
    Measurable (fun p : Book d M × Query d => fullNumerator p.1 p.2.1 p.2.2) := by
  exact Finset.measurable_sum _ fun ij _ =>
    (measurable_likelihoodWeight hd ij).smul (measurable_posteriorResidual hd ij)

theorem measurable_gate {d M : ℕ} (hd : 0 < d) (beta K E : ℝ) :
    Measurable (fun p : Book d M × ℝ => gate p.1 beta K E p.2) := by
  exact measurable_const.sub (contDiff_cutoff.continuous.measurable.comp
    ((measurable_const.mul (measurable_loss hd beta K)).div_const E))

/-- Joint Borel measurability in every private word, variance, and query point. -/
theorem measurable_oracle {d M : ℕ} (hd : 0 < d) (hM : 1 ≤ M) {beta : ℝ}
    (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1 / 2) (K E : ℝ) :
    Measurable (fun p : Book d M × Query d => oracle p.1 beta K E p.2.1 p.2.2) := by
  have ht : Measurable (fun p : Book d M × Query d => p.2.1) := measurable_fst.comp measurable_snd
  have hx : Measurable (fun p : Book d M × Query d => p.2.2) := measurable_snd.comp measurable_snd
  have hmap : Measurable (fun p : Book d M × Query d => (p.1, p.2.1)) :=
    measurable_fst.prodMk ht
  have hg := Measurable.comp (g := fun p : Book d M × ℝ => gate p.1 beta K E p.2)
    (f := fun p : Book d M × Query d => (p.1, p.2.1)) (measurable_gate hd beta K E) hmap
  have hden := ht.mul (measurable_likelihoodRatio hd beta)
  have hs := ht.inv.smul (((measurable_referenceMean hd).comp measurable_snd).sub hx)
  have hfull : Measurable (fun p : Book d M × Query d =>
      (omega M beta / (p.2.1 * likelihoodRatio p.1 beta p.2.1 p.2.2)) •
        fullNumerator p.1 p.2.1 p.2.2) :=
    (measurable_const.div hden).smul (measurable_fullNumerator hd)
  have hrem : Measurable (fun p : Book d M × Query d =>
      (gate p.1 beta K E p.2.1 * omega M beta /
        (p.2.1 * likelihoodRatio p.1 beta p.2.1 p.2.2)) •
        removedNumerator p.1 K p.2.1 p.2.2) :=
    ((hg.mul_const (omega M beta)).div hden).smul (measurable_removedNumerator hd K)
  let f : Book d M × Query d → Euc d := fun p => if 0 < p.2.1 then
      p.2.1⁻¹ • (referenceMean d p.2.1 p.2.2 - p.2.2) +
        (omega M beta / (p.2.1 * likelihoodRatio p.1 beta p.2.1 p.2.2)) •
          fullNumerator p.1 p.2.1 p.2.2 -
        (gate p.1 beta K E p.2.1 * omega M beta /
          (p.2.1 * likelihoodRatio p.1 beta p.2.1 p.2.2)) •
          removedNumerator p.1 K p.2.1 p.2.2 else 0
  have hi : Measurable f :=
    Measurable.ite (measurableSet_lt measurable_const ht)
    ((hs.add hfull).sub hrem) measurable_const
  have heq : (fun p : Book d M × Query d => oracle p.1 beta K E p.2.1 p.2.2) = f := by
    funext p
    dsimp only [f]
    unfold oracle
    split_ifs with hp
    · let _ := Cloud.Revised.isProbabilityMeasure_reference hd
      rw [exactScore_prior hd hM p.1 hbeta hbeta' hp p.2.2,
        PhysicalChannel.exactScore_eq (Cloud.Revised.reference d) (Cloud.Revised.memLp_reference (show 1 ≤ d from hd)) hp]
      rfl
    · rfl
  rw [heq]
  exact hi

theorem measurableSet_revealingSet {d M : ℕ} (hd : 0 < d) (C : Book d M)
    (beta K E : ℝ) : MeasurableSet (revealingSet C beta K E) := by
  apply (measurableSet_lt measurable_const measurable_fst).inter
  apply MeasurableSet.union
  · have h : MeasurableSet (⋃ ij : WordIndex M,
        {q : Query d | K < likelihoodWeight C q.1 q.2 ij}) :=
      MeasurableSet.iUnion fun ij => measurableSet_lt measurable_const
        ((measurable_likelihoodWeight hd ij).comp
          (show Measurable (fun q : Query d => (C, q)) from by fun_prop))
    have he : {q : Query d | ∃ ij, K < likelihoodWeight C q.1 q.2 ij} =
        ⋃ ij : WordIndex M, {q : Query d | K < likelihoodWeight C q.1 q.2 ij} := by
      ext q
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    change MeasurableSet {q : Query d | ∃ ij, K < likelihoodWeight C q.1 q.2 ij}
    rw [he]
    exact h
  · exact measurableSet_lt measurable_const
      ((measurable_loss hd beta K).comp
        (show Measurable (fun q : Query d => (C, q.1)) from by fun_prop))

/-- The revealing event is Borel jointly in the private book and the query. -/
theorem measurableSet_joint_revealingSet {d M : ℕ} (hd : 0 < d)
    (beta K E : ℝ) :
    MeasurableSet {p : Book d M × Query d | p.2 ∈ revealingSet p.1 beta K E} := by
  have hw : MeasurableSet {p : Book d M × Query d |
      ∃ ij, K < likelihoodWeight p.1 p.2.1 p.2.2 ij} := by
    have he : {p : Book d M × Query d | ∃ ij, K < likelihoodWeight p.1 p.2.1 p.2.2 ij} =
        ⋃ ij : WordIndex M, {p : Book d M × Query d |
          K < likelihoodWeight p.1 p.2.1 p.2.2 ij} := by
      ext p
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    rw [he]
    exact MeasurableSet.iUnion fun ij =>
      measurableSet_lt measurable_const (measurable_likelihoodWeight hd ij)
  have hmap : Measurable (fun p : Book d M × Query d => (p.1, p.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hL := Measurable.comp (g := fun p : Book d M × ℝ => loss p.1 beta K p.2)
    (f := fun p : Book d M × Query d => (p.1, p.2.1)) (measurable_loss hd beta K) hmap
  exact (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)).inter
    (hw.union (measurableSet_lt measurable_const hL))

/-- Outside the explicit revealing set, the supplied score is the reference score. -/
theorem oracle_eq_reference_of_not_mem {d M : ℕ} (hd : 0 < d) (hM : 1 ≤ M) (C : Book d M)
    {beta K t E : ℝ} (hbeta : 0 ≤ beta) (hbeta' : beta ≤ 1 / 2)
    (hK : 0 < K) (hE : 0 < E) (ht : 0 < t) (x : Euc d)
    (hnot : (t, x) ∉ revealingSet C beta K E) :
    oracle C beta K E t x = exactScore (Cloud.Revised.reference d) t x := by
  have hw (ij : WordIndex M) : likelihoodWeight C t x ij ≤ K := by
    by_contra h
    exact hnot ⟨ht, Or.inl ⟨ij, lt_of_not_ge h⟩⟩
  have hL : loss C beta K t ≤ E / 2 := by
    by_contra h
    exact hnot ⟨ht, Or.inr (lt_of_not_ge h)⟩
  have hg : gate C beta K E t = 1 := by
    unfold gate
    rw [cutoff_of_le_one ((div_le_iff₀ hE).mpr (by linarith))]
    ring
  have hV : removedNumerator C K t x = fullNumerator C t x := by
    apply Finset.sum_congr rfl
    intro ij _
    rw [cutoff_of_le_one ((div_le_iff₀ hK).mpr (by simpa using hw ij))]
    simp
  rw [oracle, ite_eq_left ht, exactScore_prior hd hM C hbeta hbeta' ht x, hg, hV, one_mul]
  abel


end
end DiffusionLower.Dense.Revised
