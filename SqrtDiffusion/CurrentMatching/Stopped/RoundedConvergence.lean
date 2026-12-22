import SqrtDiffusion.CurrentMatching.Stopped.RoundedLaw

/-! Uniform continuity of each individual continuous driver removes the
extra flat segment between exit and its rounded-up deterministic cut. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace SqrtDiffusion.CurrentMatching.Stopped
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] [TopologicalSpace H] {a b : ℝ}

omit [MeasurableSpace H] in
theorem continuous_reconstructAt_time (w : H × VectorPath a b ι) (B : VectorPath a b ι) :
    Continuous (fun r : Icc a b => reconstructAt r (w,B)) := by
  change Continuous (fun r : Icc a b => (w.1,w.2+(B-stoppedAt r B)))
  apply continuous_const.prodMk
  exact continuous_const.add (continuous_const.sub
    (continuous_stoppedAt.comp (continuous_const.prodMk continuous_id)))

theorem roundedReconstruct_tendsto (hab : a<b) (T : H × VectorPath a b ι → Icc a b)
    (hT : IsStoppingTime (brownianHistoryFiltration hab.le) (finiteTau T))
    (omega : H × VectorPath a b ι) (B : VectorPath a b ι) :
    Tendsto (fun n => roundedReconstruct hab T n (omega,B)) atTop
      (𝓝 (reconstruct hab.le (finiteTau T) (freeze hab.le (finiteTau T) omega,B))) := by
  have hTime : T (freeze hab.le (finiteTau T) omega)=T omega :=
    WithTop.coe_injective (freeze_stopping hab.le (finiteTau T) hT omega)
  have H:=(continuous_reconstructAt_time (freeze hab.le (finiteTau T) omega) B).tendsto (T omega)
  have hConv:=H.comp (tendsto_roundTime hab (T omega))
  have hEq : reconstructAt (T omega) (freeze hab.le (finiteTau T) omega,B)=
      reconstruct hab.le (finiteTau T) (freeze hab.le (finiteTau T) omega,B) := by
    change (omega.1,(freeze hab.le (finiteTau T) omega).2+(B-stoppedAt (T omega) B))=
      (omega.1,(freeze hab.le (finiteTau T) omega).2+B-stoppedAt (T (freeze hab.le (finiteTau T) omega)) B)
    rw [hTime]
    congr 1
    abel
  rw [hEq] at hConv
  exact hConv

end SqrtDiffusion.CurrentMatching.Stopped
