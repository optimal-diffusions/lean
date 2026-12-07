import SqrtDiffusion.Algorithm.NovemberGridSelectorResidualTail
import SqrtDiffusion.Oracle.EstimateQueryDomination
import SqrtDiffusion.Oracle.LocalizationCoupling

/-! The actual shifted learned query in one probe has a dominated retained
law. Only pre-bank start restrictions enter; we do not thin by the level
chosen by these queries. -/

open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Diffusion
open scoped ENNReal
noncomputable section

namespace SqrtDiffusion.NovemberGridPadding.GaussianSelector

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

def cachedMean (oracle : ℝ × E → E) (s : ℝ) (z : E) := oracle (s,z)

def actualQuery (oracle : ℝ × E → E) (s a : ℝ) (p : E × E) : E :=
  Oracle.estimateQuery a p.1 (cachedMean oracle s p.1) p.2

def actualRetention (prior : Measure E) [IsProbabilityMeasure prior]
    (oracle : ℝ × E → E) (s a : ℝ) : Set (E × E) :=
  Oracle.estimateQueryRetention prior s a id (fun _ => 0) (cachedMean oracle s)

omit [Fintype ι] in
theorem measurable_cachedMean (oracle : ℝ × E → E) (ho : Measurable oracle) (s : ℝ) :
    Measurable (cachedMean oracle s) :=
  ho.comp (measurable_const.prodMk measurable_id)

omit [Fintype ι] in
theorem actualQuery_eq_displaced (oracle : ℝ × E → E) (s a : ℝ) :
    actualQuery oracle s a = Oracle.displacedEstimateQuery a (id : E → E) (fun _ => 0)
      (cachedMean oracle s) := by
  funext p
  simp [actualQuery, Oracle.displacedEstimateQuery]

theorem measurable_actualQuery (oracle : ℝ × E → E) (ho : Measurable oracle) (s a : ℝ) :
    Measurable (actualQuery oracle s a) := by
  have h := Oracle.measurable_displacedEstimateQuery a (id : E → E)
    (fun _ : E => (0 : E)) (cachedMean oracle s)
    measurable_id measurable_const (measurable_cachedMean oracle ho s)
  rw [actualQuery_eq_displaced]
  exact h

/-- Project the retained pair to the physical actual shifted query. The
learned oracle is evaluated at the exact query location of the new selector. -/
theorem retainedActualQuery_le_outputLaw (M : Measure E) [IsFiniteMeasure M]
    (prior : Measure E) [IsProbabilityMeasure prior] (s a L c traceBudget : ℝ)
    (ha : 0 < a) (hL : 0 < L) (hc : 0 < c) (hT : 0 ≤ traceBudget)
    (oracle : ℝ × E → E) (ho : Measurable oracle)
    (hsmall : ∀ᵐ z ∂M, ‖Oracle.estimateHistoryShift prior s a id
      (fun _ : E => (0 : E)) (cachedMean oracle s) z‖ ^ 2 ≤ c/L)
    (htrace : ∀ᵐ z ∂M, a * Matrix.trace (Posterior.channelCovarianceMatrix prior s z) ≤ traceBudget)
    (hM : M ≤ Channel.outputLaw prior s) :
    (((M.prod (stdGaussian E)).restrict (actualRetention prior oracle s a)).map
      (actualQuery oracle s a)) ≤ ENNReal.ofReal (Real.exp (1 + c/(2*L) + traceBudget/2)) •
        Channel.outputLaw prior (s + Real.log (Oracle.queryScale a)) := by
  have hM' : M.map (id : E → E) ≤ ENNReal.ofReal 1 • Channel.outputLaw prior s := by simpa using hM
  have h := Oracle.retained_estimate_pair_domination M prior s a L c 1 traceBudget
    ha hL hc (by norm_num) hT (id : E → E) (fun _ => 0) (cachedMean oracle s)
    measurable_id measurable_const (measurable_cachedMean oracle ho s) hsmall htrace hM'
  have hproj := Measure.map_mono h measurable_snd
  rw [Measure.map_map measurable_snd (Oracle.measurable_displacedEstimatePair a (id : E → E)
    (fun _ => 0) (cachedMean oracle s) measurable_id measurable_const (measurable_cachedMean oracle ho s)),
    Measure.map_smul, Oracle.localizationCoupling_second_marginal prior s a ha] at hproj
    <;> try exact measurable_snd.aemeasurable
  rw [actualQuery_eq_displaced]
  exact hproj.trans_eq (by simp)

def learnedErrorSq (prior : Measure E) [IsFiniteMeasure prior]
    (oracle : ℝ × E → E) (t : ℝ) (z : E) : ℝ≥0∞ :=
  ENNReal.ofReal (‖oracle (t,z) - Channel.posteriorMean prior t z‖ ^ 2)

theorem measurable_learnedErrorSq (prior : Measure E) [IsProbabilityMeasure prior]
    (oracle : ℝ × E → E) (ho : Measurable oracle) (t : ℝ) :
    Measurable (learnedErrorSq prior oracle t) :=
  (((ho.sub (Channel.measurable_posteriorMean prior)).comp
    ((measurable_const (a := t)).prodMk measurable_id)).norm.pow_const (2 : ℕ)).ennreal_ofReal

/-- Single-coordinate second moment on the retained bank; this can be
averaged before Markov rather than applying a union bound to score errors. -/
theorem retainedActualQuery_errorL2 (M : Measure E) [IsFiniteMeasure M]
    (prior : Measure E) [IsProbabilityMeasure prior] (s a L c traceBudget : ℝ)
    (ha : 0 < a) (hL : 0 < L) (hc : 0 < c) (hT : 0 ≤ traceBudget)
    (oracle : ℝ × E → E) (ho : Measurable oracle)
    (hsmall : ∀ᵐ z ∂M, ‖Oracle.estimateHistoryShift prior s a id
      (fun _ : E => (0 : E)) (cachedMean oracle s) z‖ ^ 2 ≤ c/L)
    (htrace : ∀ᵐ z ∂M, a * Matrix.trace (Posterior.channelCovarianceMatrix prior s z) ≤ traceBudget)
    (hM : M ≤ Channel.outputLaw prior s) (ε₂ : ℝ≥0∞)
    (herr : ∫⁻ z, learnedErrorSq prior oracle (s + Real.log (Oracle.queryScale a)) z
      ∂Channel.outputLaw prior (s + Real.log (Oracle.queryScale a)) ≤ ε₂) :
    ∫⁻ p in actualRetention prior oracle s a,
      learnedErrorSq prior oracle (s + Real.log (Oracle.queryScale a)) (actualQuery oracle s a p)
      ∂M.prod (stdGaussian E) ≤ ENNReal.ofReal
        (Real.exp (1 + c/(2*L) + traceBudget/2)) * ε₂ := by
  let t := s + Real.log (Oracle.queryScale a)
  let k := ENNReal.ofReal (Real.exp (1 + c/(2*L) + traceBudget/2))
  have hh := retainedActualQuery_le_outputLaw M prior s a L c traceBudget ha hL hc hT
    oracle ho hsmall htrace hM
  rw [← lintegral_map (measurable_learnedErrorSq prior oracle ho t)
      (measurable_actualQuery oracle ho s a)]
  calc
    _ ≤ ∫⁻ z, learnedErrorSq prior oracle t z ∂k • Channel.outputLaw prior t :=
      lintegral_mono' hh le_rfl
    _ = k * ∫⁻ z, learnedErrorSq prior oracle t z ∂Channel.outputLaw prior t := by
      rw [lintegral_smul_measure]
      rfl
    _ ≤ _ := mul_le_mul' le_rfl herr

/-- Averaging over a jointly retained bank: each summand is bounded
using only its own retention condition, with no number-of-probes loss. -/
theorem bank_average_retained_le {q : ℕ} (hq : 0 < q)
    (M : Measure E) [IsFiniteMeasure M] (A : Set (E × E)) (hA : MeasurableSet A)
    (G : E × E → ℝ≥0∞) (hG : Measurable G) (C : ℝ≥0∞)
    (hC : ∫⁻ p in A, G p ∂M.prod (stdGaussian E) ≤ C) :
    ∫⁻ p in {p : E × (Fin q → E) | ∀ j, (p.1,p.2 j) ∈ A},
      ((q : ℝ≥0∞)⁻¹ * ∑ j : Fin q, G (p.1,p.2 j)) ∂M.prod (probeLaw q) ≤ C := by
  let B := {p : E × (Fin q → E) | ∀ j, (p.1,p.2 j) ∈ A}
  let ρ : Fin q → E × (Fin q → E) → E × E := fun j p => (p.1,p.2 j)
  let L := M.prod (probeLaw (ι := ι) q)
  have hρ (j : Fin q) : Measurable (ρ j) :=
    measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)
  have hmap (j : Fin q) : L.map (ρ j) = M.prod (stdGaussian E) := by
    have he := Measure.map_prod_map M (probeLaw (ι := ι) q) measurable_id (measurable_pi_apply j)
    have hm : (probeLaw (ι := ι) q).map (fun g : Fin q → E => g j) = stdGaussian E :=
      (measurePreserving_eval (fun _ : Fin q => stdGaussian E) j).map_eq
    rw [Measure.map_id, hm] at he
    exact he.symm
  have hsub (j : Fin q) : B ⊆ ρ j ⁻¹' A := fun _ p => p j
  have hine (j : Fin q) : ∫⁻ p, G (ρ j p) ∂ L.restrict B ≤ C := by
    calc
      _ ≤ ∫⁻ p, G (ρ j p) ∂ L.restrict (ρ j ⁻¹' A) :=
        lintegral_mono' (Measure.restrict_mono (hsub j) le_rfl) le_rfl
      _ = ∫⁻ p in A, G p ∂M.prod (stdGaussian E) := by
        rw [← lintegral_map hG (hρ j), ← Measure.restrict_map (hρ j) hA, hmap]
      _ ≤ C := hC
  have hGsum : Measurable fun p : E × (Fin q → E) => ∑ j, G (ρ j p) :=
    Finset.measurable_sum _ (fun j _ => hG.comp (hρ j))
  change (∫⁻ p, (q : ℝ≥0∞)⁻¹ * ∑ j, G (ρ j p) ∂L.restrict B) ≤ C
  rw [lintegral_const_mul'' _ hGsum.aemeasurable,
    lintegral_finsetSum Finset.univ (f := fun j p => G (ρ j p)) (fun j _ => hG.comp (hρ j))]
  calc
    _ ≤ (q : ℝ≥0∞)⁻¹ * ∑ _ : Fin q, C := mul_le_mul' le_rfl (Finset.sum_le_sum (fun j _ => hine j))
    _ = C := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast hq.ne') (ENNReal.natCast_ne_top q), one_mul]

/-- The entire learned squared-error bank is controlled by the same
one-coordinate shifted-query budget on the jointly retained event. -/
theorem retainedActualBank_errorL2 {q : ℕ} (hq : 0 < q)
    (M : Measure E) [IsFiniteMeasure M]
    (prior : Measure E) [IsProbabilityMeasure prior] (s a L c traceBudget : ℝ)
    (ha : 0 < a) (hL : 0 < L) (hc : 0 < c) (hT : 0 ≤ traceBudget)
    (oracle : ℝ × E → E) (ho : Measurable oracle)
    (hsmall : ∀ᵐ z ∂M, ‖Oracle.estimateHistoryShift prior s a id
      (fun _ : E => (0 : E)) (cachedMean oracle s) z‖ ^ 2 ≤ c/L)
    (htrace : ∀ᵐ z ∂M, a * Matrix.trace (Posterior.channelCovarianceMatrix prior s z) ≤ traceBudget)
    (hM : M ≤ Channel.outputLaw prior s) (ε₂ : ℝ≥0∞)
    (herr : ∫⁻ z, learnedErrorSq prior oracle (s + Real.log (Oracle.queryScale a)) z
      ∂Channel.outputLaw prior (s + Real.log (Oracle.queryScale a)) ≤ ε₂) :
    let A := actualRetention prior oracle s a
    let t := s + Real.log (Oracle.queryScale a)
    ∫⁻ p in {p : E × (Fin q → E) | ∀ j, (p.1,p.2 j) ∈ A},
      ((q : ℝ≥0∞)⁻¹ * ∑ j : Fin q, learnedErrorSq prior oracle t
        (actualQuery oracle s a (p.1,p.2 j))) ∂M.prod (probeLaw q) ≤
        ENNReal.ofReal (Real.exp (1 + c/(2*L) + traceBudget/2)) * ε₂ := by
  dsimp only
  refine bank_average_retained_le hq M (actualRetention prior oracle s a) ?_
    (fun p => learnedErrorSq prior oracle (s + Real.log (Oracle.queryScale a)) (actualQuery oracle s a p)) ?_ _ ?_
  · exact Oracle.measurableSet_estimateQueryRetention prior s a id _ _ measurable_id measurable_const
      (measurable_cachedMean oracle ho s)
  · exact (measurable_learnedErrorSq prior oracle ho _).comp (measurable_actualQuery oracle ho s a)
  · exact retainedActualQuery_errorL2 M prior s a L c traceBudget ha hL hc hT
      oracle ho hsmall htrace hM ε₂ herr

end SqrtDiffusion.NovemberGridPadding.GaussianSelector
