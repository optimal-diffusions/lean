import SqrtDiffusion.CurrentUpper.GoodPrefixLinearity

/-! Sharp finite-horizon comparison: one auxiliary discarded mass plus
the sum of the local endpoint TV tolerances. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
variable {H L : Type*} [MeasurableSpace H] [MeasurableSpace L]
variable (D : Kernel H L) [IsMarkovKernel D]
variable (A S : Kernel (H×L) H) [IsMarkovKernel A] [IsMarkovKernel S]
variable {good : Set (H×L)} (hg : MeasurableSet good)

theorem decisionValue_le_good_add_missing (n : ℕ) (f : UnitTest H) (h : H) :
    decisionValue D A n f h≤goodDecisionValue D A hg n f h+
      (1-goodDecisionValue D A hg n UnitTest.one h) := by
  have hsum (y : H) : UnitTest.one y=f y+f.complement y:=by
    change (1:ℝ)=f y+(1-f y)
    ring
  have hfull:=decisionValue_add D A n f f.complement UnitTest.one hsum h
  have hgood:=goodDecisionValue_add D A hg n f f.complement UnitTest.one hsum h
  have hcomp:=goodDecisionValue_le_full D A hg n f.complement h
  rw [decisionValue_one] at hfull
  linarith only [hfull,hgood,hcomp]

/-- Applied to indicator tests on a full recorded history, this gives both
measurable-event inequalities, using the complement for the opposite sign. -/
theorem abs_decisionValue_sub_le (n : ℕ) (f : UnitTest H) (h : H)
    {epsilon : ℝ} (he : 0≤epsilon)
    (hTV : ∀ v∈good,totalVariationDistance (A v) (S v)≤epsilon) :
    |decisionValue D A n f h-decisionValue D S n f h|≤
      (n:ℝ)*epsilon+(1-goodDecisionValue D A hg n UnitTest.one h) := by
  have hupper (q : UnitTest H) : decisionValue D A n q h-decisionValue D S n q h≤
      (n:ℝ)*epsilon+(1-goodDecisionValue D A hg n UnitTest.one h):=by
    have hm:=decisionValue_le_good_add_missing D A hg n q h
    have hc:=goodDecisionValue_le D A S hg he hTV n q h
    linarith only [hm,hc]
  have hsum (y : H) : UnitTest.one y=f y+f.complement y:=by
    change (1:ℝ)=f y+(1-f y)
    ring
  have hA:=decisionValue_add D A n f f.complement UnitTest.one hsum h
  have hS:=decisionValue_add D S n f f.complement UnitTest.one hsum h
  rw [decisionValue_one] at hA hS
  exact abs_le.mpr ⟨by linarith only [hA,hS,hupper f.complement],hupper f⟩

end SqrtDiffusion.CurrentUpper
