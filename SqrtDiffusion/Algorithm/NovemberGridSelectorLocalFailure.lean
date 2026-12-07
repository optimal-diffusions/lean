import SqrtDiffusion.Algorithm.NovemberGridSelectorTraceBudget

/-! Markov on the learned bank after retaining it, and exact visit-mass
accounting for the pointwise Gaussian bank tail. -/

open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Diffusion
open scoped ENNReal
noncomputable section

namespace SqrtDiffusion.NovemberGridPadding.GaussianSelector

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

def retainedBank {q : ℕ} (prior : Measure E) [IsProbabilityMeasure prior]
    (oracle : ℝ × E → E) (s a : ℝ) : Set (E × (Fin q → E)) :=
  {p | ∀ j, (p.1,p.2 j) ∈ actualRetention prior oracle s a}

def learnedBankSq {q : ℕ} (prior : Measure E) [IsProbabilityMeasure prior]
    (oracle : ℝ × E → E) (s a : ℝ) (p : E × (Fin q → E)) : ℝ≥0∞ :=
  (q : ℝ≥0∞)⁻¹ * ∑ j : Fin q, learnedErrorSq prior oracle
    (s + Real.log (Oracle.queryScale a)) (actualQuery oracle s a (p.1,p.2 j))

theorem measurableSet_retainedBank {q : ℕ} (prior : Measure E) [IsProbabilityMeasure prior]
    (oracle : ℝ × E → E) (ho : Measurable oracle) (s a : ℝ) :
    MeasurableSet (retainedBank (q := q) prior oracle s a) := by
  have hA : MeasurableSet (actualRetention prior oracle s a) :=
    Oracle.measurableSet_estimateQueryRetention prior s a id _ _ measurable_id measurable_const
      (measurable_cachedMean oracle ho s)
  rw [show retainedBank (q := q) prior oracle s a =
      ⋂ j : Fin q, (fun p : E × (Fin q → E) => (p.1,p.2 j)) ⁻¹' actualRetention prior oracle s a by
        ext p; simp [retainedBank]]
  exact MeasurableSet.iInter (fun j => hA.preimage
    (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)))

theorem measurable_learnedBankSq {q : ℕ} (prior : Measure E) [IsProbabilityMeasure prior]
    (oracle : ℝ × E → E) (ho : Measurable oracle) (s a : ℝ) :
    Measurable (learnedBankSq (q := q) prior oracle s a) := by
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro j _
  exact (measurable_learnedErrorSq prior oracle ho _).comp
    ((measurable_actualQuery oracle ho s a).comp
      (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)))

theorem retainedBank_bad_le {q : ℕ} (M : Measure E)
    (prior : Measure E) [IsProbabilityMeasure prior]
    (oracle : ℝ × E → E) (ho : Measurable oracle) (s a : ℝ)
    (r B : ℝ≥0∞) (hr : r ≠ 0) (hrt : r ≠ ⊤)
    (hB : ∫⁻ p in retainedBank (q := q) prior oracle s a,
      learnedBankSq prior oracle s a p ∂M.prod (probeLaw q) ≤ B) :
    (M.prod (probeLaw q)) (retainedBank (q := q) prior oracle s a ∩
       {p | r < learnedBankSq prior oracle s a p}) ≤ B/r := by
  let A := retainedBank (q := q) prior oracle s a
  let P := M.prod (probeLaw (ι := ι) q)
  let f := learnedBankSq (q := q) prior oracle s a
  have hf : Measurable f := measurable_learnedBankSq prior oracle ho s a
  have hS : MeasurableSet {p | r ≤ f p} := measurableSet_le measurable_const hf
  have hm := mul_meas_ge_le_lintegral (μ := P.restrict A) hf r
  change P (A ∩ {p | r < f p}) ≤ _
  apply (ENNReal.le_div_iff_mul_le (Or.inl hr) (Or.inl hrt)).2
  rw [mul_comm]
  calc
    _ ≤ r * P ({p | r ≤ f p} ∩ A) :=
      mul_le_mul' le_rfl (measure_mono (by
        intro p hp
        have hlt : r < f p := hp.2
        exact ⟨hlt.le,hp.1⟩))
    _ = r * (P.restrict A) {p | r ≤ f p} := by rw [Measure.restrict_apply hS]
    _ ≤ B := hm.trans hB

theorem idealBad_le_visitMass [DecidableEq ι] {q : ℕ} (hq : 0 < q)
    (M : Measure E) [IsFiniteMeasure M]
    (A : E → Matrix ι ι ℝ) (hA : ∀ z, (A z).PosSemidef)
    (hB : MeasurableSet (idealBad (q := q) A)) :
    (M.prod (probeLaw q)) (idealBad A) ≤
      ENNReal.ofReal (2 * Real.exp (-(q : ℝ) / 256)) * M Set.univ := by
  rw [Measure.prod_apply hB]
  calc
    _ ≤ ∫⁻ _ : E, ENNReal.ofReal (2 * Real.exp (-(q : ℝ) / 256)) ∂M :=
      lintegral_mono fun z => idealBank_tight_tail (A z) (hA z) q hq
    _ = _ := lintegral_const _

end SqrtDiffusion.NovemberGridPadding.GaussianSelector
