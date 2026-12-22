import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-! Equality under a deterministic statistic with a single common
Markov recovery kernel. Both entropy data-processing directions are explicit. -/
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
namespace SqrtDiffusion.CurrentMatching.Stopped
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem klDiv_map_eq_of_common_recovery (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (S : X → Y) (hS : Measurable S) (K : Kernel Y X) [IsMarkovKernel K]
    (hP : K ∘ₘ (P.map S)=P) (hQ : K ∘ₘ (Q.map S)=Q) :
    klDiv (P.map S) (Q.map S)=klDiv P Q := by
  apply le_antisymm (klDiv_map_le P Q hS)
  have H:=klDiv_comp_right_le (P.map S) (Q.map S) K
  rwa [hP,hQ] at H

end SqrtDiffusion.CurrentMatching.Stopped
