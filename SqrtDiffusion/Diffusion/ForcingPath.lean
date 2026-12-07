import Mathlib.Topology.ContinuousMap.Interval
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.Compact

/-! # Fixed-interval continuous forcing and its endpoint extension -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open Set
variable {E : Type*} [NormedAddCommGroup E]

abbrev ForcingPath (a b : ℝ) (E : Type*) [TopologicalSpace E] := C(Icc a b, E)

/-- Endpoint projection is only an extension convention for interval integrals. -/
def forcingExtension {a b : ℝ} (hab : a ≤ b) (w : ForcingPath a b E) : C(ℝ, E) :=
  w.comp ⟨projIcc a b hab, continuous_projIcc⟩

@[simp] theorem forcingExtension_of_mem {a b : ℝ} (hab : a ≤ b)
    (w : ForcingPath a b E) {t : ℝ} (ht : t ∈ Icc a b) :
    forcingExtension hab w t = w ⟨t, ht⟩ := by
  simp [forcingExtension, projIcc, ht.1, ht.2]

 theorem forcingExtension_norm_le {a b : ℝ} (hab : a ≤ b)
    (w : ForcingPath a b E) (t : ℝ) : ‖forcingExtension hab w t‖ ≤ ‖w‖ :=
  w.norm_coe_le_norm _

/-- The actual forcing increment; arbitrary constant path offsets cancel. -/
def forcingIncrement {a b : ℝ} (hab : a ≤ b) (w : ForcingPath a b E) : C(ℝ, E) :=
  forcingExtension hab w - ContinuousMap.const ℝ (forcingExtension hab w a)

@[simp] theorem forcingIncrement_apply {a b : ℝ} (hab : a ≤ b)
    (w : ForcingPath a b E) (t : ℝ) :
    forcingIncrement hab w t = forcingExtension hab w t - forcingExtension hab w a := rfl

@[simp] theorem forcingIncrement_left {a b : ℝ} (hab : a ≤ b)
    (w : ForcingPath a b E) : forcingIncrement hab w a = 0 := sub_self _

 theorem forcingIncrement_norm_le {a b : ℝ} (hab : a ≤ b)
    (w : ForcingPath a b E) (t : ℝ) : ‖forcingIncrement hab w t‖ ≤ 2 * ‖w‖ := by
  calc
    _ ≤ ‖forcingExtension hab w t‖ + ‖forcingExtension hab w a‖ := norm_sub_le _ _
    _ ≤ ‖w‖ + ‖w‖ := add_le_add (forcingExtension_norm_le hab w t)
      (forcingExtension_norm_le hab w a)
    _ = _ := by ring

 theorem forcingIncrement_sub {a b : ℝ} (hab : a ≤ b)
    (w v : ForcingPath a b E) (t : ℝ) :
    forcingIncrement hab (w-v) t = forcingIncrement hab w t - forcingIncrement hab v t := by
  change (w _ - v _) - (w _ - v _) = (w _ - w _) - (v _ - v _)
  abel

 theorem forcingIncrement_norm_sub_le {a b : ℝ} (hab : a ≤ b)
    (w v : ForcingPath a b E) (t : ℝ) :
    ‖forcingIncrement hab w t - forcingIncrement hab v t‖ ≤ 2 * ‖w-v‖ := by
  rw [← forcingIncrement_sub]
  exact forcingIncrement_norm_le hab (w-v) t

end SqrtDiffusion.Diffusion
