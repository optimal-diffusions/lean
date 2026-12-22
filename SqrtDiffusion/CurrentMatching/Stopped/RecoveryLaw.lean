import SqrtDiffusion.CurrentMatching.Stopped.RoundedConvergence
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A single common Brownian continuation kernel recovers the full law
from its frozen image. Only the actual filtered driver and the literal
post-stop reconstruction identity enter the generic receiver. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace SqrtDiffusion.CurrentMatching.Stopped
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
variable {ι : Type*} [Fintype ι] {a b : ℝ}
variable (hab : a<b)
variable (T : Unit × VectorPath a b ι → Icc a b)
variable (hT : IsStoppingTime (brownianHistoryFiltration hab.le) (finiteTau T))
variable (Q : Measure (Unit × VectorPath a b ι))
variable (B : Unit × VectorPath a b ι → VectorPath a b ι)
variable (hB : IsFilteredBrownianPath hab.le (brownianHistoryFiltration hab.le) Q B)
variable (hRec : ∀ᵐ omega ∂Q,reconstruct hab.le (finiteTau T)
  (freeze hab.le (finiteTau T) omega,B omega)=omega)

set_option maxHeartbeats 1600000 in
include hT hB hRec in
theorem recovered_law : Q=(Q.prod (vectorPathLaw hab.le ι)).map
    (fun p => reconstruct hab.le (finiteTau T) (freeze hab.le (finiteTau T) p.1,p.2)) := by
  let : IsProbabilityMeasure Q:=hB.probability
  have hFreeze:=measurable_freeze hab.le (finiteTau T) hT
  have hReconstruct:=measurable_reconstruct hab.le (finiteTau T) hT
  have hLimitMeas : Measurable (fun p : (Unit × VectorPath a b ι) × VectorPath a b ι =>
      reconstruct hab.le (finiteTau T) (freeze hab.le (finiteTau T) p.1,p.2)) :=
    hReconstruct.comp ((hFreeze.comp measurable_fst).prodMk measurable_snd)
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  rw [integral_map hLimitMeas.aemeasurable g.continuous.aestronglyMeasurable]
  have hLeftMeas (n : ℕ) : Measurable (fun omega => roundedReconstruct hab T n (omega,B omega)) :=
    (measurable_roundedReconstruct hab T hT n).comp (measurable_id.prodMk hB.measurable)
  have hLeft:=tendsto_integral_of_dominated_convergence (μ:=Q) (fun _ => ‖g‖)
    (fun n => (g.continuous.measurable.comp (hLeftMeas n)).aestronglyMeasurable)
    (integrable_const _) (fun _ => ae_of_all _ (fun _ => g.norm_coe_le_norm _))
    (by
      filter_upwards [hRec] with omega hRec
      have H:=(g.continuous.tendsto _).comp (roundedReconstruct_tendsto hab T hT omega (B omega))
      simpa only [hRec,Function.comp_def] using H)
  have hRight:=tendsto_integral_of_dominated_convergence (μ:=Q.prod (vectorPathLaw hab.le ι)) (fun _ => ‖g‖)
    (fun n => (g.continuous.measurable.comp (measurable_roundedReconstruct hab T hT n)).aestronglyMeasurable)
    (integrable_const _) (fun _ => ae_of_all _ (fun _ => g.norm_coe_le_norm _))
    (ae_of_all _ fun p => (g.continuous.tendsto _).comp (roundedReconstruct_tendsto hab T hT p.1 p.2))
  simp only [Function.comp_def] at hLeft hRight
  have hEq (n : ℕ) : (∫ omega,g (roundedReconstruct hab T n (omega,B omega)) ∂Q)=
      ∫ p,g (roundedReconstruct hab T n p) ∂Q.prod (vectorPathLaw hab.le ι) := by
    have H:=congrArg (fun μ : Measure (Unit × VectorPath a b ι) => ∫ w,g w ∂μ)
      (rounded_law hab T hT Q B hB n)
    rw [integral_map (hLeftMeas n).aemeasurable g.continuous.aestronglyMeasurable,
      integral_map (measurable_roundedReconstruct hab T hT n).aemeasurable g.continuous.aestronglyMeasurable] at H
    exact H
  have hEqFun : (fun n => ∫ omega,g (roundedReconstruct hab T n (omega,B omega)) ∂Q)=
      (fun n => ∫ p,g (roundedReconstruct hab T n p) ∂Q.prod (vectorPathLaw hab.le ι)):=funext hEq
  rw [hEqFun] at hLeft
  exact tendsto_nhds_unique hLeft hRight

set_option maxHeartbeats 1200000 in
include hT hB hRec in
theorem continuationKernel_recovers : continuationKernel hab.le (finiteTau T) hT ∘ₘ
    (Q.map (freeze hab.le (finiteTau T)))=Q := by
  let : IsProbabilityMeasure Q:=hB.probability
  have hFreeze:=measurable_freeze hab.le (finiteTau T) hT
  have hReconstruct:=measurable_reconstruct hab.le (finiteTau T) hT
  rw [continuationKernel_comp]
  have hProd : (Q.map (freeze hab.le (finiteTau T))).prod (vectorPathLaw hab.le ι)=
      (Q.prod (vectorPathLaw hab.le ι)).map (Prod.map (freeze hab.le (finiteTau T)) id) := by
    simpa only [Measure.map_id] using Measure.map_prod_map Q (vectorPathLaw hab.le ι) hFreeze measurable_id
  rw [hProd,Measure.map_map hReconstruct (hFreeze.prodMap measurable_id)]
  have hEta : reconstruct hab.le (finiteTau T) ∘ Prod.map (freeze hab.le (finiteTau T)) id=
      (fun p : (Unit × VectorPath a b ι) × VectorPath a b ι =>
        reconstruct hab.le (finiteTau T) (freeze hab.le (finiteTau T) p.1,p.2)) := by
    funext p
    rfl
  rw [hEta]
  exact (recovered_law hab T hT Q B hB hRec).symm

end SqrtDiffusion.CurrentMatching.Stopped
