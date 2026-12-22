import SqrtDiffusion.CurrentMatching.Stopped.Reconstruction
import SqrtDiffusion.Diffusion.BrownianCompensatedPath

/-! The literal ordinary drift primitive is constant after a finite stop.
Consequently adding the recovered Brownian future reconstructs the path. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.CurrentMatching.Stopped
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian ProgressiveAverage
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b K : ℝ}
variable (hab : a≤b)
variable (T : H × VectorPath a b ι → Icc a b)
variable (Theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
variable (hTheta : IsProgressive (brownianHistoryFiltration hab) Theta)
variable (hK : 0≤K) (hb : ∀ t omega,‖Theta t omega‖≤K)
variable (hAfter : ∀ t omega,T omega≤t → Theta t omega=0)

include hAfter in
theorem drift_constant_after_stop (omega : H × VectorPath a b ι) (t : Icc a b) :
    brownianDriftPath hab Theta hTheta hK hb omega t=
      brownianDriftPath hab Theta hTheta hK hb omega (min t (T omega)) := by
  rw [brownianDriftPath_apply,brownianDriftPath_apply,← integral_indicator measurableSet_Icc,
    ← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => by
    by_cases hLeft : u∈Icc a t.val
    · by_cases hRight : u∈Icc a (min t (T omega)).val
      · simp only [indicator_of_mem hLeft,indicator_of_mem hRight]
      · have hNot : ¬u≤(min t (T omega)).val := fun h => hRight ⟨hLeft.1,h⟩
        have hMin : min t.val (T omega).val<u:=lt_of_not_ge hNot
        have hTu : (T omega).val≤u := ((min_lt_iff.mp hMin).resolve_left (not_lt.mpr hLeft.2)).le
        have hu : u∈Icc a b:=⟨hLeft.1,hLeft.2.trans t.property.2⟩
        simp only [indicator_of_mem hLeft,indicator_of_notMem hRight,intervalZero,hu,dite_true]
        exact hAfter ⟨u,hu⟩ omega hTu
    · have hRight : u∉Icc a (min t (T omega)).val := by
        intro h
        exact hLeft ⟨h.1,h.2.trans (min_le_left t (T omega))⟩
      simp only [indicator_of_notMem hLeft,indicator_of_notMem hRight]

include hAfter in
theorem reconstruct_freeze_compensated
    (hT : IsStoppingTime (brownianHistoryFiltration hab) (fun w => (T w : WithTop (Icc a b)))) (omega : H × VectorPath a b ι) :
    reconstruct hab (fun w => (T w : WithTop (Icc a b)))
      (freeze hab (fun w => (T w : WithTop (Icc a b))) omega,
        brownianCompensatedPath hab Theta hTheta hK hb 1 omega)=omega := by
  have hTime : T (freeze hab (fun w => (T w : WithTop (Icc a b))) omega)=T omega := by
    exact WithTop.coe_injective (freeze_stopping hab _ hT omega)
  let D:=brownianDriftPath hab Theta hTheta hK hb omega
  let B:=brownianCompensatedPath hab Theta hTheta hK hb 1 omega
  have hEval (u : Icc a b) : B u=omega.2 u-D u := by
    simp only [B,brownianCompensatedPath,D,one_smul,ContinuousMap.sub_apply]
  refine Prod.ext rfl ?_
  apply ContinuousMap.ext
  intro t
  have hD:=drift_constant_after_stop hab T Theta hTheta hK hb hAfter omega t
  change (freeze hab (fun w => (T w : WithTop (Icc a b))) omega).2 t+
    B t-B (min t (T (freeze hab (fun w => (T w : WithTop (Icc a b))) omega)))=omega.2 t
  rw [hTime,hEval,hEval]
  change omega.2 (min t (T omega))+(omega.2 t-D t)-(omega.2 (min t (T omega))-D (min t (T omega)))=omega.2 t
  change D t=D (min t (T omega)) at hD
  rw [hD]
  abel

end SqrtDiffusion.CurrentMatching.Stopped
