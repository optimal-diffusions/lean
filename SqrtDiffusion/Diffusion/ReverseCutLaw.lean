import SqrtDiffusion.Diffusion.ReverseCutRecord

/-! # Full retained-history cut law derived from the constructed Brownian product law -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian
open scoped ENNReal
variable {ι : Type*} [Fintype ι] {H : Type*} [MeasurableSpace H]
variable {a b c : ℝ} (hac : a ≤ c) (hcb : c ≤ b)

/-- Initial history and the whole Brownian past are retained before drawing the future. -/
theorem reverseBrownianHistory_cut (μ : Measure H) [IsFiniteMeasure μ] :
    (μ.prod (vectorPathLaw (hac.trans hcb) ι)).map
      (fun p => ((p.1,vectorPast (a := a) hcb p.2),vectorFuture hac hcb p.2)) =
      (μ.prod (vectorPathLaw hac ι)).prod (vectorPathLaw hcb ι) := by
  let cut : VectorPath a b ι → VectorPath a c ι × VectorPath c b ι :=
    fun w => (vectorPast (a := a) hcb w,vectorFuture hac hcb w)
  have hc : Measurable cut := (measurable_vectorPast hcb).prodMk (measurable_vectorFuture hac hcb)
  have hp := (Measure.map_prod_map μ (vectorPathLaw (hac.trans hcb) ι) measurable_id hc).symm
  rw [Measure.map_id,show (vectorPathLaw (hac.trans hcb) ι).map cut = _ from
    vectorPathLaw_cut hac hcb] at hp
  calc
    _ = ((μ.prod (vectorPathLaw (hac.trans hcb) ι)).map (Prod.map id cut)).map
        MeasurableEquiv.prodAssoc.symm := by
      rw [Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable (measurable_id.prodMap hc)]
      rfl
    _ = (μ.prod ((vectorPathLaw hac ι).prod (vectorPathLaw hcb ι))).map
        MeasurableEquiv.prodAssoc.symm := by rw [hp]
    _ = _ := by
      rw [← Measure.prodAssoc_prod,MeasurableEquiv.map_symm_map]

variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {D eta : ℝ} (hD : 0 ≤ D)
variable (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal D)
variable (heta : 0 ≤ eta)

/-- The equality retains the original history, complete Brownian past, complete solution
past, and complete future solution. Only the Brownian future is independent. -/
theorem reverseCutLaw (μ : Measure H) [IsFiniteMeasure μ]
    (x : H → EuclideanSpace ℝ ι) (hx : Measurable x) :
    (μ.prod (vectorPathLaw (hac.trans hcb) ι)).map
      (reverseCutRun prior hD hm heta hac hcb x) =
      reversePastLaw prior hD hm heta hac μ x ⊗ₘ
        (reversePathKernel prior hD hm heta hcb).comap
          (reverseRecordEndpoint hac) (measurable_reverseRecordEndpoint hac) := by
  have hr := measurable_reversePastRecord prior hD hm heta hac x hx
  have hI := measurable_reverseIndependentCutRun prior hD hm heta hac hcb x hx
  have hcut : Measurable (fun p : H × VectorPath a b ι =>
      ((p.1,vectorPast (a := a) hcb p.2),vectorFuture hac hcb p.2)) :=
    (measurable_fst.prodMk ((measurable_vectorPast hcb).comp measurable_snd)).prodMk
      ((measurable_vectorFuture hac hcb).comp measurable_snd)
  calc
    _ = ((μ.prod (vectorPathLaw (hac.trans hcb) ι)).map
        (fun p => ((p.1,vectorPast (a := a) hcb p.2),vectorFuture hac hcb p.2))).map
          (reverseIndependentCutRun prior hD hm heta hac hcb x) := by
      rw [Measure.map_map hI hcut]
      congr 1
      funext p
      exact reverseCutRun_eq_independent prior hD hm heta hac hcb x p
    _ = ((μ.prod (vectorPathLaw hac ι)).prod (vectorPathLaw hcb ι)).map
        (reverseIndependentCutRun prior hD hm heta hac hcb x) := by
      rw [reverseBrownianHistory_cut]
    _ = reverseHistoryLaw prior hD hm heta hcb
        (reversePastLaw prior hD hm heta hac μ x) (reverseRecordEndpoint hac) := by
      unfold reverseHistoryLaw reversePastLaw
      have hp := Measure.map_prod_map (μ.prod (vectorPathLaw hac ι)) (vectorPathLaw hcb ι) hr measurable_id
      simp only [Measure.map_id] at hp
      rw [hp]
      rw [Measure.map_map (measurable_reverseHistoryRun prior hD hm heta hcb
        (reverseRecordEndpoint hac) (measurable_reverseRecordEndpoint hac)) (hr.prodMap measurable_id)]
      rfl
    _ = _ := reverseHistoryLaw_eq_compProd prior hD hm heta hcb _ _
      (measurable_reverseRecordEndpoint hac)

end SqrtDiffusion.Diffusion
