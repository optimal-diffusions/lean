import SqrtDiffusion.CurrentMatching.Stopped.Freeze
import SqrtDiffusion.CurrentMatching.OutputRandomization

/-! The common continuation kernel adds an independent standard Brownian
future after the same stopping time, to the already frozen path. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.CurrentMatching.Stopped
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b : ℝ}

def stoppedAt (r : Icc a b) (w : VectorPath a b ι) : VectorPath a b ι :=
  ⟨fun t => w (min t r),w.continuous.comp (continuous_id.min continuous_const)⟩

theorem continuous_stoppedAt : Continuous (fun p : VectorPath a b ι × Icc a b => stoppedAt p.2 p.1) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_eval.comp (continuous_fst.fst.prodMk (continuous_snd.min continuous_fst.snd))

def reconstruct (hab : a≤b) (tau : H × VectorPath a b ι → WithTop (Icc a b))
    (p : (H × VectorPath a b ι) × VectorPath a b ι) : H × VectorPath a b ι :=
  (p.1.1,p.1.2+p.2-stoppedAt (clippedTime hab tau p.1) p.2)

theorem measurable_reconstruct (hab : a≤b)
    (tau : H × VectorPath a b ι → WithTop (Icc a b))
    (htau : IsStoppingTime (brownianHistoryFiltration hab) tau) : Measurable (reconstruct hab tau) := by
  apply measurable_fst.fst.prodMk
  exact (measurable_fst.snd.add measurable_snd).sub
    (continuous_stoppedAt.measurable.comp
      (measurable_snd.prodMk ((htau.measurable'.untopD ⟨b,hab,le_rfl⟩).comp measurable_fst)))

def continuationKernel (hab : a≤b)
    (tau : H × VectorPath a b ι → WithTop (Icc a b))
    (htau : IsStoppingTime (brownianHistoryFiltration hab) tau) :
    Kernel (H × VectorPath a b ι) (H × VectorPath a b ι) :=
  SqrtDiffusion.CurrentMatching.OutputRandomization.kernel (vectorPathLaw hab ι)
    (reconstruct hab tau) (measurable_reconstruct hab tau htau)

instance (hab : a≤b) (tau : H × VectorPath a b ι → WithTop (Icc a b))
    (htau : IsStoppingTime (brownianHistoryFiltration hab) tau) : IsMarkovKernel (continuationKernel hab tau htau) :=
  inferInstanceAs (IsMarkovKernel (SqrtDiffusion.CurrentMatching.OutputRandomization.kernel
    (vectorPathLaw hab ι) (reconstruct hab tau) (measurable_reconstruct hab tau htau)))

theorem continuationKernel_comp (hab : a≤b) (tau : H × VectorPath a b ι → WithTop (Icc a b))
    (htau : IsStoppingTime (brownianHistoryFiltration hab) tau)
    (P : Measure (H × VectorPath a b ι)) [SFinite P] :
    continuationKernel hab tau htau ∘ₘ P=(P.prod (vectorPathLaw hab ι)).map (reconstruct hab tau) :=
  SqrtDiffusion.CurrentMatching.OutputRandomization.kernel_comp P (vectorPathLaw hab ι)
    (reconstruct hab tau) (measurable_reconstruct hab tau htau)

end SqrtDiffusion.CurrentMatching.Stopped
