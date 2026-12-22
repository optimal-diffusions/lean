import SqrtDiffusion.CurrentUpper.GoodPrefixStep

/-! Repeated common decisions: the auxiliary expectation is killed before
its first bad endpoint. The sampler expectation is never stopped. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
variable {H L : Type*} [MeasurableSpace H] [MeasurableSpace L]
variable (D : Kernel H L) [IsMarkovKernel D]
variable (K : Kernel (H×L) H) [IsMarkovKernel K]

def decisionValue : ℕ → UnitTest H → UnitTest H
  | 0,f => f
  | n+1,f => decisionStep D K (decisionValue n f)

def goodDecisionValue {good : Set (H×L)} (hg : MeasurableSet good) : ℕ → UnitTest H → UnitTest H
  | 0,f => f
  | n+1,f => goodDecisionStep D K hg (goodDecisionValue hg n f)

theorem goodDecisionValue_le (A S : Kernel (H×L) H) [IsMarkovKernel A] [IsMarkovKernel S]
    {good : Set (H×L)} (hg : MeasurableSet good) {epsilon : ℝ} (he : 0≤epsilon)
    (hTV : ∀ v∈good,totalVariationDistance (A v) (S v)≤epsilon)
    (n : ℕ) (f : UnitTest H) (h : H) :
    goodDecisionValue D A hg n f h≤decisionValue D S n f h+(n:ℝ)*epsilon := by
  induction n generalizing h with
  | zero => simp only [goodDecisionValue,decisionValue,Nat.cast_zero,zero_mul,add_zero]; exact le_rfl
  | succ n ih =>
    have hn : 0≤(n:ℝ)*epsilon:=mul_nonneg (Nat.cast_nonneg _) he
    have Hstep:=goodDecisionStep_le D A S hg (goodDecisionValue D A hg n f) (decisionValue D S n f)
      hn he ih hTV h
    simpa only [goodDecisionValue,decisionValue,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_assoc] using Hstep

theorem goodDecisionValue_le_full {good : Set (H×L)} (hg : MeasurableSet good)
    (n : ℕ) (f : UnitTest H) (h : H) :
    goodDecisionValue D K hg n f h≤decisionValue D K n f h := by
  have H:=goodDecisionValue_le D K K hg (epsilon:=0) le_rfl
    (fun v _ => (totalVariationDistance_self (K v)).le) n f h
  simpa only [mul_zero,add_zero] using H

end SqrtDiffusion.CurrentUpper
