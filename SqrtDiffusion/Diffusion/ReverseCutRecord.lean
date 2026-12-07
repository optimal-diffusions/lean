import SqrtDiffusion.Diffusion.ReversePathHistory
import SqrtDiffusion.Diffusion.ReverseSolutionCut

/-! # The complete earlier record, including all Brownian and solution past -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian
open scoped ENNReal
variable {ι : Type*} [Fintype ι] {H : Type*} [MeasurableSpace H]

abbrev ReversePastRecord (a c : ℝ) (ι H : Type*) [Fintype ι] :=
  H × VectorPath a c ι × VectorPath a c ι

def reverseRecordEndpoint {a c : ℝ} (hac : a ≤ c) (r : ReversePastRecord a c ι H) :
    EuclideanSpace ℝ ι := r.2.2 ⟨c,hac,le_rfl⟩

theorem measurable_reverseRecordEndpoint {a c : ℝ} (hac : a ≤ c) :
    Measurable (reverseRecordEndpoint (ι := ι) (H := H) hac) :=
  (ContinuousMap.measurable_eval _).comp (measurable_snd.comp measurable_snd)

variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {D eta a b c : ℝ} (hD : 0 ≤ D)
variable (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal D)
variable (heta : 0 ≤ eta) (hac : a ≤ c) (hcb : c ≤ b)

def reversePastRecord (x : H → EuclideanSpace ℝ ι) (p : H × VectorPath a c ι) :
    ReversePastRecord a c ι H :=
  (p.1,p.2,reverseSolutionPath prior hD hm heta hac (x p.1,p.2))

theorem measurable_reversePastRecord (x : H → EuclideanSpace ℝ ι) (hx : Measurable x) :
    Measurable (reversePastRecord prior hD hm heta hac x) := by
  apply measurable_fst.prodMk
  apply measurable_snd.prodMk
  simpa only [Function.comp_def] using
    (measurable_reverseSolutionPath prior hD hm heta hac).comp
      ((hx.comp measurable_fst).prodMk measurable_snd)

def reversePastLaw (μ : Measure H) (x : H → EuclideanSpace ℝ ι) :
    Measure (ReversePastRecord a c ι H) :=
  (μ.prod (vectorPathLaw hac ι)).map (reversePastRecord prior hD hm heta hac x)

instance reversePastLaw_isFinite (μ : Measure H) [IsFiniteMeasure μ]
    (x : H → EuclideanSpace ℝ ι) : IsFiniteMeasure (reversePastLaw prior hD hm heta hac μ x) := by
  unfold reversePastLaw
  infer_instance

def reverseCutRun (x : H → EuclideanSpace ℝ ι) (p : H × VectorPath a b ι) :
    ReversePastRecord a c ι H × VectorPath c b ι :=
  ((p.1,vectorPast (a := a) hcb p.2,
      forcingRestriction le_rfl hcb (reverseSolutionPath prior hD hm heta (hac.trans hcb) (x p.1,p.2))),
    forcingRestriction hac le_rfl (reverseSolutionPath prior hD hm heta (hac.trans hcb) (x p.1,p.2)))

theorem measurable_reverseCutRun (x : H → EuclideanSpace ℝ ι) (hx : Measurable x) :
    Measurable (reverseCutRun prior hD hm heta hac hcb x) := by
  have hz : Measurable (fun p : H × VectorPath a b ι =>
      reverseSolutionPath prior hD hm heta (hac.trans hcb) (x p.1,p.2)) := by
    simpa only [Function.comp_def] using
      (measurable_reverseSolutionPath prior hD hm heta (hac.trans hcb)).comp
        ((hx.comp measurable_fst).prodMk measurable_snd)
  exact (measurable_fst.prodMk (((measurable_vectorPast hcb).comp measurable_snd).prodMk
    ((measurable_forcingRestriction le_rfl hcb).comp hz))).prodMk
      ((measurable_forcingRestriction hac le_rfl).comp hz)

def reverseIndependentCutRun (x : H → EuclideanSpace ℝ ι)
    (p : (H × VectorPath a c ι) × VectorPath c b ι) :
    ReversePastRecord a c ι H × VectorPath c b ι :=
  let r := reversePastRecord prior hD hm heta hac x p.1
  (r,reverseSolutionPath prior hD hm heta hcb (reverseRecordEndpoint hac r,p.2))

theorem measurable_reverseIndependentCutRun (x : H → EuclideanSpace ℝ ι) (hx : Measurable x) :
    Measurable (reverseIndependentCutRun prior hD hm heta hac hcb x) := by
  have hr : Measurable (fun p : (H × VectorPath a c ι) × VectorPath c b ι =>
      reversePastRecord prior hD hm heta hac x p.1) :=
    (measurable_reversePastRecord prior hD hm heta hac x hx).comp measurable_fst
  apply hr.prodMk
  simpa only [Function.comp_def] using
    (measurable_reverseSolutionPath prior hD hm heta hcb).comp
      (((measurable_reverseRecordEndpoint hac).comp hr).prodMk measurable_snd)

omit [MeasurableSpace H] in
theorem reverseCutRun_eq_independent (x : H → EuclideanSpace ℝ ι)
    (p : H × VectorPath a b ι) :
    reverseCutRun prior hD hm heta hac hcb x p =
      reverseIndependentCutRun prior hD hm heta hac hcb x
        ((p.1,vectorPast (a := a) hcb p.2),vectorFuture hac hcb p.2) := by
  simp only [reverseCutRun,reverseIndependentCutRun,reversePastRecord,reverseRecordEndpoint]
  rw [reverseSolutionPath_past prior hD hm heta hac hcb,
    reverseSolutionPath_future prior hD hm heta hac hcb]

end SqrtDiffusion.Diffusion
