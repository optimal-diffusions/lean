import SqrtDiffusion.CurrentUpper.GoodPrefixIteration

/-! Exact mass accounting for the killed auxiliary law. The missing mass
is the probability of at least one discarded decision, counted once. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set
variable {H L : Type*} [MeasurableSpace H] [MeasurableSpace L]
variable (D : Kernel H L) [IsMarkovKernel D]
variable (K : Kernel (H×L) H) [IsMarkovKernel K]

theorem decisionStep_add (f g q : UnitTest H) (hq : ∀ y,q y=f y+g y) (h : H) :
    decisionStep D K q h=decisionStep D K f h+decisionStep D K g h := by
  have he (v : H×L) : (∫ y,q y ∂K v)=(∫ y,f y ∂K v)+(∫ y,g y ∂K v):=by
    simp_rw [hq]
    exact integral_add (f.integrable _) (g.integrable _)
  change (∫ l,∫ y,q y ∂K (h,l) ∂D h)=_
  simp_rw [he]
  have hf : Integrable (fun l => ∫ y,f y ∂K (h,l)) (D h):=by
    let F : UnitTest L:=⟨fun l => ∫ y,f y ∂K (h,l),f.measurable.stronglyMeasurable.integral_kernel.measurable.comp measurable_prodMk_left,
      fun l => f.integral_nonneg (K (h,l)),fun l => f.integral_le_one (K (h,l))⟩
    exact F.integrable _
  have hg : Integrable (fun l => ∫ y,g y ∂K (h,l)) (D h):=by
    let G : UnitTest L:=⟨fun l => ∫ y,g y ∂K (h,l),g.measurable.stronglyMeasurable.integral_kernel.measurable.comp measurable_prodMk_left,
      fun l => g.integral_nonneg (K (h,l)),fun l => g.integral_le_one (K (h,l))⟩
    exact G.integrable _
  exact integral_add hf hg

theorem goodDecisionStep_add {good : Set (H×L)} (hgood : MeasurableSet good)
    (f g q : UnitTest H) (hq : ∀ y,q y=f y+g y) (h : H) :
    goodDecisionStep D K hgood q h=goodDecisionStep D K hgood f h+goodDecisionStep D K hgood g h := by
  have he (v : H×L) : (∫ y,q y ∂K v)=(∫ y,f y ∂K v)+(∫ y,g y ∂K v):=by
    simp_rw [hq]
    exact integral_add (f.integrable _) (g.integrable _)
  let makeTest (a : UnitTest H) : UnitTest L:=
    ⟨fun l => good.indicator (fun v => ∫ y,a y ∂K v) (h,l),
      (a.measurable.stronglyMeasurable.integral_kernel.measurable.indicator hgood).comp measurable_prodMk_left,
      fun l => by
        by_cases hv : (h,l)∈good
        · simpa only [indicator_of_mem hv] using a.integral_nonneg (K (h,l))
        · simp only [indicator_of_notMem hv]; exact le_rfl,
      fun l => by
        by_cases hv : (h,l)∈good
        · simpa only [indicator_of_mem hv] using a.integral_le_one (K (h,l))
        · simp only [indicator_of_notMem hv]; exact zero_le_one⟩
  change (∫ l,good.indicator (fun v => ∫ y,q y ∂K v) (h,l) ∂D h)=_
  simp_rw [he]
  rw [indicator_add]
  exact integral_add ((makeTest f).integrable _) ((makeTest g).integrable _)

theorem decisionValue_add (n : ℕ) (f g q : UnitTest H) (hq : ∀ y,q y=f y+g y) (h : H) :
    decisionValue D K n q h=decisionValue D K n f h+decisionValue D K n g h := by
  induction n generalizing h with
  | zero => exact hq h
  | succ n ih => exact decisionStep_add D K _ _ _ ih h

theorem goodDecisionValue_add {good : Set (H×L)} (hgood : MeasurableSet good)
    (n : ℕ) (f g q : UnitTest H) (hq : ∀ y,q y=f y+g y) (h : H) :
    goodDecisionValue D K hgood n q h=goodDecisionValue D K hgood n f h+goodDecisionValue D K hgood n g h := by
  induction n generalizing h with
  | zero => exact hq h
  | succ n ih => exact goodDecisionStep_add D K hgood _ _ _ ih h

theorem decisionValue_one (n : ℕ) (h : H) : decisionValue D K n UnitTest.one h=1 := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    change (∫ l,∫ y,decisionValue D K n UnitTest.one y ∂K (h,l) ∂D h)=1
    simp_rw [ih]
    simp

end SqrtDiffusion.CurrentUpper
