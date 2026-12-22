import SqrtDiffusion.Diffusion.ReverseSolutionPath
import SqrtDiffusion.Diffusion.ForcingRestrictionContinuity

/-! Actual continuous gluing and reverse-path appending with the centered
restriction of one unchanged global driving path. Repeated cuts are permitted. -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open Set MeasureTheory ProbabilityTheory Brownian
open scoped ENNReal

section Glue
variable {E : Type*} [NormedAddCommGroup E] {a c b : ℝ}

/-- Additive clamp gluing is a continuous full path before any matching premise. -/
def glueForcingPaths (hac : a≤c) (hcb : c≤b)
    (left : ForcingPath a c E) (right : ForcingPath c b E) : ForcingPath a b E where
  toFun u := forcingExtension hac left u+forcingExtension hcb right u-left ⟨c,hac,le_rfl⟩
  continuous_toFun := (((forcingExtension hac left).continuous.comp continuous_subtype_val).add
    ((forcingExtension hcb right).continuous.comp continuous_subtype_val)).sub continuous_const

theorem glueForcingPaths_left (hac : a≤c) (hcb : c≤b)
    (left : ForcingPath a c E) (right : ForcingPath c b E)
    (hmatch : left ⟨c,hac,le_rfl⟩=right ⟨c,le_rfl,hcb⟩) (t : Icc a c) :
    glueForcingPaths hac hcb left right ⟨t,t.2.1,t.2.2.trans hcb⟩=left t := by
  change forcingExtension hac left t+forcingExtension hcb right t-left ⟨c,hac,le_rfl⟩=left t
  rw [forcingExtension_of_mem hac left t.2]
  have he : forcingExtension hcb right t=right ⟨c,le_rfl,hcb⟩ := by
    simp only [forcingExtension,ContinuousMap.comp_apply,ContinuousMap.coe_mk,projIcc_of_le_left hcb t.2.2]
  rw [he,←hmatch]
  exact add_sub_cancel_right _ _

/-- The right restriction cancels the left endpoint literally; no match is needed. -/
theorem glueForcingPaths_right (hac : a≤c) (hcb : c≤b)
    (left : ForcingPath a c E) (right : ForcingPath c b E) (t : Icc c b) :
    glueForcingPaths hac hcb left right ⟨t,hac.trans t.2.1,t.2.2⟩=right t := by
  change forcingExtension hac left t+forcingExtension hcb right t-left ⟨c,hac,le_rfl⟩=right t
  rw [forcingExtension_of_mem hcb right t.2]
  have he : forcingExtension hac left t=left ⟨c,hac,le_rfl⟩ := by
    simp only [forcingExtension,ContinuousMap.comp_apply,ContinuousMap.coe_mk,projIcc_of_right_le hac t.2.1]
  rw [he]
  exact add_sub_cancel_left _ _

theorem continuous_glueForcingPaths (hac : a≤c) (hcb : c≤b) :
    Continuous (fun p : ForcingPath a c E × ForcingPath c b E => glueForcingPaths hac hcb p.1 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (ForcingPath a c E × ForcingPath c b E) × Icc a b =>
    p.1.1 (projIcc a c hac p.2)+p.1.2 (projIcc c b hcb p.2)-p.1.1 ⟨c,hac,le_rfl⟩)
  have hl : Continuous (fun p : (ForcingPath a c E × ForcingPath c b E) × Icc a b =>
      p.1.1 (projIcc a c hac p.2)) := continuous_eval.comp ((continuous_fst.fst).prodMk
    ((continuous_projIcc (h := hac)).comp continuous_snd.subtype_val))
  have hr : Continuous (fun p : (ForcingPath a c E × ForcingPath c b E) × Icc a b =>
      p.1.2 (projIcc c b hcb p.2)) := continuous_eval.comp ((continuous_fst.snd).prodMk
    ((continuous_projIcc (h := hcb)).comp continuous_snd.subtype_val))
  exact (hl.add hr).sub ((continuous_eval_const _).comp continuous_fst.fst)

end Glue
variable {ι : Type*} [Fintype ι] {a c b d : ℝ}

theorem measurable_glueForcingPaths (hac : a≤c) (hcb : c≤b) :
    Measurable (fun p : VectorPath a c ι × VectorPath c b ι => glueForcingPaths hac hcb p.1 p.2) :=
  (continuous_glueForcingPaths hac hcb).measurable

/-- Centered restriction is genuinely continuous in the entire original path. -/
theorem continuous_vectorCenteredRestriction (hac : a≤c) (hdb : d≤b) (hcd : c≤d) :
    Continuous (vectorCenteredRestriction (ι := ι) hac hdb hcd) := by
  unfold vectorCenteredRestriction
  exact (continuous_forcingRestriction hac hdb).sub
    (ContinuousMap.continuous_const'.comp (continuous_eval_const _))

section Append
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {D η : ℝ} (hD : 0≤D)
variable (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal D)
variable (hη : 0≤η) (hac : a≤c) (hcb : c≤b)

/-- Append the actual reverse solution driven by the centered restriction of
this same global path. Endpoint compatibility follows from its actual initial value. -/
def appendReversePath (left : VectorPath a c ι) (W : VectorPath a b ι) : VectorPath a b ι :=
  glueForcingPaths hac hcb left (reverseSolutionPath prior hD hm hη hcb
    (left ⟨c,hac,le_rfl⟩,vectorCenteredRestriction hac le_rfl hcb W))

theorem appendReversePath_left (left : VectorPath a c ι) (W : VectorPath a b ι) (t : Icc a c) :
    appendReversePath prior hD hm hη hac hcb left W ⟨t,t.2.1,t.2.2.trans hcb⟩=left t := by
  apply glueForcingPaths_left
  exact (reverseSolutionPath_initial prior hD hm hη hcb
    (left ⟨c,hac,le_rfl⟩,vectorCenteredRestriction hac le_rfl hcb W)).symm

theorem appendReversePath_right (left : VectorPath a c ι) (W : VectorPath a b ι) (t : Icc c b) :
    appendReversePath prior hD hm hη hac hcb left W ⟨t,hac.trans t.2.1,t.2.2⟩=
      reverseSolutionPath prior hD hm hη hcb
        (left ⟨c,hac,le_rfl⟩,vectorCenteredRestriction hac le_rfl hcb W) t :=
  glueForcingPaths_right hac hcb _ _ t

theorem continuous_appendReversePath :
    Continuous (fun p : VectorPath a c ι × VectorPath a b ι =>
      appendReversePath prior hD hm hη hac hcb p.1 p.2) := by
  have heval : Continuous (fun p : VectorPath a c ι × VectorPath a b ι => p.1 ⟨c,hac,le_rfl⟩) :=
    (continuous_eval_const (⟨c,hac,le_rfl⟩ : Icc a c)).comp continuous_fst
  have hrestrict : Continuous (fun p : VectorPath a c ι × VectorPath a b ι =>
      vectorCenteredRestriction hac (le_refl b) hcb p.2) :=
    (continuous_vectorCenteredRestriction hac (le_refl b) hcb).comp continuous_snd
  have hr : Continuous (fun p : VectorPath a c ι × VectorPath a b ι =>
      reverseSolutionPath prior hD hm hη hcb
        (p.1 ⟨c,hac,le_rfl⟩,vectorCenteredRestriction hac (le_refl b) hcb p.2)) :=
    (continuous_reverseSolutionPath prior hD hm hη hcb).comp (heval.prodMk hrestrict)
  exact (continuous_glueForcingPaths hac hcb).comp (continuous_fst.prodMk hr)

theorem appendReversePath_initial (left : VectorPath a c ι) (W : VectorPath a b ι) :
    appendReversePath prior hD hm hη hac hcb left W ⟨a,le_rfl,hac.trans hcb⟩=left ⟨a,le_rfl,hac⟩ :=
  appendReversePath_left prior hD hm hη hac hcb left W ⟨a,le_rfl,hac⟩

end Append
end SqrtDiffusion.Diffusion
