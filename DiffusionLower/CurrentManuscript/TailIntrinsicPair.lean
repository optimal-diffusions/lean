import DiffusionLower.CurrentManuscript.TailIntrinsicInputs
import DiffusionLower.CurrentManuscript.CommonFieldRisk
import DiffusionLower.CurrentManuscript.TailSmallEvents
import DiffusionLower.Revision20261203.FullFieldCommonOutput

/-! The actual two admissible current tail inputs with identical complete oracle fields. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace DiffusionLower.CurrentManuscript

structure CurrentIntrinsicTailPair (d : ℕ) (k δ esc β h : ℝ) where
  P : Input d k δ esc
  Q : Input d k δ esc
  same : P.field=Q.field
  spatialP : P ∈ allTimeIntrinsicSpatialClass d k δ esc 258
  spatialQ : Q ∈ allTimeIntrinsicSpatialClass d k δ esc 258
  event : Set (Euc d)
  event_measurable : MeasurableSet event
  event_q_small : Q.target.real event ≤ 3*β
  event_gap : h*β/8 ≤ Q.target.real event-P.target.real event

def currentIntrinsicTailPair {d : ℕ} (hd : 1 ≤ d) {δ R β h esc k : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (haR : Real.sqrt δ/4 < R)
    (hβ : 0 < β) (hβ' : β ≤ 1/4) (hR : R ≤ Real.sqrt ((d:ℝ)/(4*β)))
    (hJ : 1 ≤ Real.log (R/(Real.sqrt δ/4))) (hh : 0 ≤ h) (hh' : h ≤ 1)
    (hScore : 5*h^2*(β/Real.log (R/(Real.sqrt δ/4))) ≤ esc^2)
    (hk : 1 ≤ k) (hCover : 1+Real.log (1+R/Real.sqrt δ) ≤ k)
    (hJk : Real.log (R/(Real.sqrt δ/4)) ≤ k)
    (hβsmall : β ≤ Real.exp (-64))
    (hspan : -Real.log β ≤ 2*Real.log (R/(Real.sqrt δ/4))) : CurrentIntrinsicTailPair d k δ esc β h := by
  let v := 8*Real.sqrt δ*Real.log (1/β)
  have hScore0 : 5*(0:ℝ)^2*(β/Real.log (R/(Real.sqrt δ/4))) ≤ esc^2 := by
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_mul] using sq_nonneg esc
  let P := currentTailIntrinsicInput hd hδ hδ' haR hβ hβ' hR hJ (show (0:ℝ) ≤ 0 by rfl) (by norm_num) hScore0 hk hCover
  let Q := currentTailIntrinsicInput hd hδ hδ' haR hβ hβ' hR hJ hh hh' hScore hk hCover
  obtain ⟨hBg,hTail⟩ := current_tail_small_threshold_bounds hδ haR hβ hβsmall hspan
  obtain ⟨hq,hgap⟩ := current_tail_event_gap hd hδ haR hβ hβ' hh hh' hBg hTail
  refine ⟨P,Q,rfl,currentTailIntrinsicInput_spatial hd hδ hδ' haR hβ hβ' hR hJ _ _ _ hk hCover hspan hJk,
    currentTailIntrinsicInput_spatial hd hδ hδ' haR hβ hβ' hR hJ _ _ _ hk hCover hspan hJk,tailHalfspace hd v,
    measurableSet_tailHalfspace hd v,?_,?_⟩
  · exact hq
  · simpa only [P,Q,currentTailIntrinsicInput,Input.target,add_zero] using hgap

theorem CurrentIntrinsicTailPair.common_output_tv {d : ℕ} {k δ esc β h ε : ℝ}
    (W : CurrentIntrinsicTailPair d k δ esc β h) (M : Measure (Euc d)) [IsProbabilityMeasure M]
    (hP : SqrtDiffusion.totalVariationDistance W.P.target M ≤ ε)
    (hQ : SqrtDiffusion.totalVariationDistance W.Q.target M ≤ ε) : h*β ≤ 16*ε := by
  have hg : (3*h/8)*β/3 ≤ W.Q.target.real W.event-W.P.target.real W.event := by
    convert W.event_gap using 1
    ring
  have hh := Revision20261203.tv_common_law_event W.P.target W.Q.target M W.event_measurable hg hP hQ
  nlinarith [hh]

theorem CurrentIntrinsicTailPair.common_output_hellinger {d : ℕ} {k δ esc β h ε : ℝ}
    (W : CurrentIntrinsicTailPair d k δ esc β h) (hβ : 0 < β) (hh : 0 ≤ h) (hε : 0 ≤ ε)
    (M : Measure (Euc d)) [IsProbabilityMeasure M]
    (hP : SqrtDiffusion.squaredHellinger W.P.target M ≤ ε^2)
    (hQ : SqrtDiffusion.squaredHellinger W.Q.target M ≤ ε^2) : h^2*β ≤ 3072*ε^2 := by
  have hg : (3*h/8)*β/3 ≤ W.Q.target.real W.event-W.P.target.real W.event := by
    convert W.event_gap using 1
    ring
  have hh' := Revision20261203.hellinger_common_law_event W.P.target W.Q.target M W.event_measurable
    hβ (show 0 ≤ 3*h/8 by positivity) hε measureReal_nonneg W.event_q_small hg hP hQ
  nlinarith [hh']

end DiffusionLower.CurrentManuscript
