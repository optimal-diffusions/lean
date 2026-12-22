import DiffusionLower.Model.RevisedSimulation
import DiffusionLower.Cloud.Dilation

/-! A seed-preserving physical-to-native simulation for both score
programs in the labeled experiment. Every request performs exactly
one legal positive query, including when its time is below terminal
variance. The stored state is not recomputed during a fresh draw. -/

open MeasureTheory
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1300000

variable {d : ℕ} {δ : ℝ}

def dilationQuery (hδ : 0<δ) (q : PositiveQuery d) : PositiveQuery d :=
  ⟨(q.val.1/δ,(Real.sqrt δ)⁻¹ • q.val.2),div_pos q.property hδ⟩

theorem dilationQuery_measurable (hδ : 0<δ) : Measurable (dilationQuery (d:=d) hδ) := by
  apply Measurable.subtype_mk
  exact ((measurable_fst.comp measurable_subtype_coe).div_const δ).prodMk
    ((measurable_const (a:=(Real.sqrt δ)⁻¹)).smul (measurable_snd.comp measurable_subtype_coe))

def physicalReply (δ : ℝ) (f : PositiveQuery d → Euc d) (hδ : 0<δ) :
    PositiveQuery d → Euc d :=
  fun q => (Real.sqrt δ)⁻¹ • f (dilationQuery hδ q)

def nativePosition (δ : ℝ) (x : Euc d) : Euc d := (Real.sqrt δ)⁻¹ • x
def physicalPosition (δ : ℝ) (x : Euc d) : Euc d := Real.sqrt δ • x

theorem nativePosition_measurable : Measurable (nativePosition (d:=d) δ) :=
  (measurable_const (a:=(Real.sqrt δ)⁻¹)).smul measurable_id
theorem physicalPosition_measurable : Measurable (physicalPosition (d:=d) δ) :=
  (measurable_const (a:=Real.sqrt δ)).smul measurable_id

theorem nativePosition_physicalPosition (hδ : 0<δ) (x : Euc d) :
    nativePosition δ (physicalPosition δ x)=x := by
  simp [nativePosition,physicalPosition,smul_smul,(Real.sqrt_pos.2 hδ).ne']

variable {Ω O Z : Type*} [MeasurableSpace Ω] [MeasurableSpace O] [MeasurableSpace Z]

def undilateAlgorithm (A : Algorithm Ω (PositiveQuery d) (Euc d) O)
    (hδ : 0<δ) (g : O → Z) (hg : Measurable g) : Algorithm Ω (PositiveQuery d) (Euc d) Z :=
  A.simulate (fun p => (Real.sqrt δ)⁻¹ • p.2) (dilationQuery hδ)
    (dilationQuery_measurable hδ) ((measurable_const (a:=(Real.sqrt δ)⁻¹)).smul measurable_snd) g hg

theorem undilateAlgorithm_result (A : Algorithm Ω (PositiveQuery d) (Euc d) O)
    (hδ : 0<δ) (g : O → Z) (hg : Measurable g) (f : PositiveQuery d → Euc d) (ω : Ω) :
    (undilateAlgorithm A hδ g hg).result f ω=g (A.result (physicalReply δ f hδ) ω) :=
  A.result_simulate _ _ _ _ _ _ f ω

theorem undilateAlgorithm_count (A : Algorithm Ω (PositiveQuery d) (Euc d) O)
    (hδ : 0<δ) (g : O → Z) (hg : Measurable g) (f : PositiveQuery d → Euc d) (ω : Ω) :
    (undilateAlgorithm A hδ g hg).queryCount f ω=A.queryCount (physicalReply δ f hδ) ω := by
  classical
  unfold Algorithm.queryCount
  apply tsum_congr
  intro n
  have h : (undilateAlgorithm A hδ g hg).Active f ω n ↔ A.Active (physicalReply δ f hδ) ω n := by
    simp only [Algorithm.Active,undilateAlgorithm, Algorithm.stopped_simulate]
    rfl
  simp only [h]

theorem native_target_from_physical (hδ : 0<δ) (P : Measure (Euc d)) [IsProbabilityMeasure P] :
    (smoothed (Cloud.dilate (Real.sqrt δ) P) δ).map (nativePosition δ) = smoothed P 1 := by
  rw [Cloud.smoothed_dilate (Real.sqrt_pos.2 hδ) hδ,Real.sq_sqrt hδ.le,div_self hδ.ne']
  change (((smoothed P 1).map (physicalPosition δ)).map (nativePosition δ))=_
  rw [Measure.map_map nativePosition_measurable physicalPosition_measurable]
  have h : (nativePosition δ : Euc d → Euc d) ∘ physicalPosition δ=id :=
    funext (nativePosition_physicalPosition hδ)
  rw [h,Measure.map_id]

end
end DiffusionLower.Revision20261203
