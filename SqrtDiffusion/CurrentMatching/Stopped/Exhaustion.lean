import SqrtDiffusion.CurrentMatching.Stopped.Boundary
import DiffusionLower.Revision20261203.PreprocessingExactCap

/-! Actual frozen physical laws converge in TV by finite continuous-path
supnorms alone. No moment, drift growth or nonexplosion certificate is added. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace SqrtDiffusion.CurrentMatching.Stopped
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
variable {ι : Type*} [Fintype ι] {h : ℝ}

def frozenLaw (hh : 0≤h) (R : ℝ) (_hR : 0<R) (P : Measure (VectorPath 0 h ι)) : Measure (VectorPath 0 h ι) :=
  P.map (physicalFreeze hh R)

instance (hh : 0≤h) (R : ℝ) (hR : 0<R) (P : Measure (VectorPath 0 h ι)) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (frozenLaw hh R hR P) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_physicalFreeze hh hR).aemeasurable).2 inferInstance

theorem tv_frozenLaw_le (hh : 0≤h) (R : ℝ) (hR : 0<R)
    (P : Measure (VectorPath 0 h ι)) [IsProbabilityMeasure P] :
    SqrtDiffusion.totalVariationDistance (frozenLaw hh R hR P) P≤P.real {w | R≤‖w‖} := by
  have H:=DiffusionLower.Revision20261203.tv_of_same_seed_disagreement P (physicalFreeze hh R) id
    (measurable_physicalFreeze hh hR) measurable_id (B:={w | R≤‖w‖})
    (fun w hw => physicalFreeze_no_exit hh hR w (not_le.mp hw))
  simpa only [frozenLaw,Measure.map_id] using H

theorem tendsto_spatial_tail (_hh : 0≤h) (P : Measure (VectorPath 0 h ι)) [IsFiniteMeasure P] :
    Tendsto (fun n : ℕ => P {w | (n:ℝ)+1≤‖w‖}) atTop (𝓝 0) := by
  let A : ℕ → Set (VectorPath 0 h ι):=fun n => {w | (n:ℝ)+1≤‖w‖}
  have hA n : MeasurableSet (A n):=measurableSet_le measurable_const measurable_id.norm
  have hMono : Antitone A := by
    intro n m hnm w hw
    have hnm' : (n:ℝ)≤m:=by exact_mod_cast hnm
    dsimp [A] at hw ⊢
    linarith
  have hEmpty : (⋂ n,A n)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨N,hN⟩:=exists_nat_gt ‖w‖
    have H:=mem_iInter.mp hw N
    dsimp [A] at H
    linarith
  have H:=tendsto_measure_iInter_atTop (fun n => (hA n).nullMeasurableSet) hMono
    (by exact ⟨0,measure_ne_top P _⟩)
  simpa only [hEmpty,measure_empty,Function.comp_def,A] using H

theorem tendsto_tv_frozenLaw (hh : 0≤h) (P : Measure (VectorPath 0 h ι)) [IsProbabilityMeasure P] :
    Tendsto (fun n : ℕ => SqrtDiffusion.totalVariationDistance
      (frozenLaw hh ((n:ℝ)+1) (by positivity) P) P) atTop (𝓝 0) := by
  have H:= (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendsto_spatial_tail hh P)
  simp only [ENNReal.toReal_zero] at H
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H
    (fun n => SqrtDiffusion.totalVariationDistance_nonneg _ _)
    (fun n => tv_frozenLaw_le hh ((n:ℝ)+1) (by positivity) P)

end SqrtDiffusion.CurrentMatching.Stopped
