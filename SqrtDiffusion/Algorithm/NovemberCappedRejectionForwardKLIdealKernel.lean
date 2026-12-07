import SqrtDiffusion.Algorithm.NovemberCappedRejectionForwardKLCCDR
import Mathlib.Probability.Kernel.Composition.Prod

/-! Jointly measurable marks and a state-dependent proposal kernel give
measurability of both ideal and capped rows; no separate assumptions about
the normalized/rejected output laws are needed. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace SqrtDiffusion.Simulation
variable {Y Ω E A : Type*} [MeasurableSpace Y] [MeasurableSpace Ω] [MeasurableSpace E]
  [MeasurableSpace A]

theorem measurable_singleAccepted_kernel (ν : Kernel Y Ω) [IsSFiniteKernel ν]
    (a : Y → Ω → Bool) (p : Y → Ω → E)
    (ha : Measurable (Function.uncurry a)) (hp : Measurable (Function.uncurry p)) :
    Measurable (fun y => singleAccepted (ν y) (a y) (p y)) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  let Z := ((Function.uncurry p) ⁻¹' s) ∩ ((Function.uncurry a) ⁻¹' {true})
  have hZ : MeasurableSet Z := (hp hs).inter (ha (measurableSet_singleton true))
  have h (y : Y) : singleAccepted (ν y) (a y) (p y) s = ν y (Prod.mk y ⁻¹' Z) := by
    have hpy : Measurable (p y) := hp.comp measurable_prodMk_left
    rw [singleAccepted,Measure.map_apply hpy hs, Measure.restrict_apply (hpy hs)]
    rfl
  simp_rw [h]
  exact Kernel.measurable_kernel_prodMk_left hZ

theorem measurable_normalizedAccepted_kernel (ν : Kernel Y Ω) [IsSFiniteKernel ν]
    (a : Y → Ω → Bool) (p : Y → Ω → E)
    (ha : Measurable (Function.uncurry a)) (hp : Measurable (Function.uncurry p)) :
    Measurable (fun y => normalizedAccepted (ν y) (a y) (p y)) := by
  have ha' : Measurable (fun y => ν y (acceptanceEvent (a y))) :=
    Kernel.measurable_kernel_prodMk_left (ha (measurableSet_singleton true))
  have h := measurable_singleAccepted_kernel ν a p ha hp
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp only [normalizedAccepted,Measure.smul_apply,smul_eq_mul]
  exact ha'.inv.mul ((Measure.measurable_coe hs).comp h)

theorem measurable_outputLaw_kernel (ν : Kernel Y Ω) [IsMarkovKernel ν]
    (a : Y → Ω → Bool) (p : Y → Ω → E) (fb : Y → E) (R : ℕ)
    (ha : Measurable (Function.uncurry a)) (hp : Measurable (Function.uncurry p)) (hf : Measurable fb) :
    Measurable (fun y => outputLaw (ν y) (a y) (p y) (fb y) R) := by
  have hq : Measurable (fun y => ν y (rejectionEvent (a y))) :=
    Kernel.measurable_kernel_prodMk_left (ha (measurableSet_singleton false))
  have h := measurable_singleAccepted_kernel ν a p ha hp
  induction R with
  | zero => simp only [outputLaw_zero]; exact Measure.measurable_dirac.comp hf
  | succ R ih =>
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have heq (y : Y) : outputLaw (ν y) (a y) (p y) (fb y) (R+1) s =
        singleAccepted (ν y) (a y) (p y) s +
        ν y (rejectionEvent (a y)) * outputLaw (ν y) (a y) (p y) (fb y) R s := by
      rw [outputLaw_succ (ν y) (a y) (p y) (fb y) (ha.comp measurable_prodMk_left)
        (hp.comp measurable_prodMk_left),Measure.add_apply,Measure.smul_apply,smul_eq_mul]
    simp_rw [heq]
    exact ((Measure.measurable_coe hs).comp h).add (hq.mul ((Measure.measurable_coe hs).comp ih))

namespace CCDR
theorem measurable_state_guardedAccept (keep : ℕ → Bool) (w : Y → E → A → ℝ)
    (hw : Measurable (fun z : (Y × E) × A => w z.1.1 z.1.2 z.2)) :
    Measurable (fun z : Y × (E × CountSeed A) => guardedAccept keep (w z.1) z.2) :=
  (measurable_guardedAccept keep (fun v : Y × E => w v.1 v.2) hw).comp
    ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)

theorem measurable_unboundedCCDRRow (q : Kernel Y E) [IsSFiniteKernel q]
    (μ : Measure A) [IsProbabilityMeasure μ] (w : Y → E → A → ℝ)
    (hw : Measurable (fun z : (Y × E) × A => w z.1.1 z.1.2 z.2)) :
    Measurable (fun y => unboundedCCDRRow (q y) μ (w y)) := by
  let ν := q.prod (Kernel.const Y (countSeedLaw μ))
  have h := measurable_normalizedAccepted_kernel ν (fun y => uncutAccept (w y))
    (fun _ => Prod.fst) (measurable_state_guardedAccept (fun _ => true) w hw) measurable_snd.fst
  simpa only [ν,Kernel.prod_apply,Kernel.const_apply,unboundedCCDRRow] using h

theorem measurable_finiteCCDRRow (q : Kernel Y E) [IsMarkovKernel q]
    (μ : Measure A) [IsProbabilityMeasure μ] (w : Y → E → A → ℝ)
    (fb : Y → E) (n R : ℕ)
    (hw : Measurable (fun z : (Y × E) × A => w z.1.1 z.1.2 z.2)) (hf : Measurable fb) :
    Measurable (fun y => finiteCCDRRow (q y) μ (w y) (fb y) n R) := by
  let ν := q.prod (Kernel.const Y (countSeedLaw μ))
  have h := measurable_outputLaw_kernel ν (fun y => cutAccept (w y) n)
    (fun _ => Prod.fst) fb R (measurable_state_guardedAccept (fun j => decide (j≤n)) w hw)
    measurable_snd.fst hf
  simpa only [ν,Kernel.prod_apply,Kernel.const_apply,finiteCCDRRow] using h

end CCDR
end SqrtDiffusion.Simulation
