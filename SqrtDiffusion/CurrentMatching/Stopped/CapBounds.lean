import SqrtDiffusion.CurrentMatching.Stopped.Cap
import SqrtDiffusion.Algorithm.V3GeneralDriftComparison

noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.CurrentMatching.Stopped
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Algorithm.V3General
variable {ι H : Type*} [Fintype ι] {a b K : ℝ}

theorem norm_stopCoeff_clipped_le (hab : a≤b)
    (tau : H × VectorPath a b ι → WithTop (Icc a b))
    (Theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (hK : 0≤K) (hb : ∀ t omega,‖stopCoeff tau Theta t omega‖≤K) :
    ∀ t omega,‖stopCoeff (fun w => (clippedTime hab tau w : WithTop (Icc a b))) Theta t omega‖≤K := by
  classical
  intro t omega
  have hTau : (clippedTime hab tau omega : WithTop (Icc a b))≤tau omega := by
    rw [clippedTime_coe]
    exact min_le_left _ _
  unfold stopCoeff
  split_ifs with ht
  · simpa only [norm_zero] using hK
  · have hNot : ¬tau omega≤(t : WithTop (Icc a b)):=fun h => ht (hTau.trans h)
    simpa only [stopCoeff,hNot,ite_false] using hb t omega

end SqrtDiffusion.CurrentMatching.Stopped
