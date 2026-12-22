import SqrtDiffusion.CurrentMatching.KernelModel

/-! Boundary regressions for the native public policy definitions. -/
noncomputable section
open MeasureTheory ProbabilityTheory Function
open scoped ENNReal
namespace SqrtDiffusion.CurrentMatching.KernelCompiler
variable {L Q R O : Type*} [MeasurableSpace L] [MeasurableSpace Q]
  [MeasurableSpace R] [MeasurableSpace O]

/-- Stop immediately at the specified output. -/
def immediateStopPolicy (o : O) : Kernel (L × History Q R) (O ⊕ Q) :=
  Kernel.deterministic (fun _ => Sum.inl o) measurable_const

instance (o : O) : IsMarkovKernel (immediateStopPolicy (L:=L) (Q:=Q) (R:=R) o) := by
  unfold immediateStopPolicy
  infer_instance

theorem immediate_stop_boundary (q : Q) (o : O) (l : L) (f : Q → R) (hf : Measurable f)
    (s : Set O) (hs : MeasurableSet s) :
    publicQueryCount (immediateStopPolicy o) l f = 0 ∧
      publicOutputProbability (immediateStopPolicy o) l f s = Measure.dirac o s := by
  classical
  let F : ((L × History Q R) × unitInterval) → (O ⊕ Q) := fun _ => .inl o
  have hF : Measurable F := measurable_const
  have hrep (p : L × History Q R) : (volume : Measure unitInterval).map (fun u => F (p,u)) =
      immediateStopPolicy o p := by simp [F,immediateStopPolicy,Kernel.deterministic_apply]
  have hstate (w : Tape) (n : ℕ) : fieldState F q l f w (n+1) = .inl o := by
    induction n with
    | zero => rfl
    | succ n ih => rw [fieldState,ih,fieldStep_stopped]
  have hpow (n : ℕ) : (publicStep (immediateStopPolicy o) l f ^ (n+1)) (.inr []) =
      Measure.dirac (.inl o : State Q R O) := by
    rw [← fieldState_law (immediateStopPolicy o) F hF hrep q l f hf (n+1)]
    simp only [hstate]
    simp
  have hin : (Sum.inl o : State Q R O) ∈ Sum.inl '' s ↔ o ∈ s := by
    constructor
    · rintro ⟨a,ha,he⟩; exact Sum.inl.inj he ▸ ha
    · intro ho; exact ⟨o,ho,rfl⟩
  constructor
  · simp [publicQueryCount,hpow,Measure.dirac_apply' _ measurableSet_range_inr,Set.indicator]
  · simp only [publicOutputProbability,hpow,iSup_const,Measure.dirac_apply' _ hs.inl_image,Measure.dirac_apply' _ hs]
    change (if (Sum.inl o : State Q R O) ∈ Sum.inl '' s then (1 : ℝ≥0∞) else 0) =
      (if o ∈ s then (1 : ℝ≥0∞) else 0)
    rw [hin]

/-- Ask the same query forever. -/
def perpetualQueryPolicy (q : Q) : Kernel (L × History Q R) (O ⊕ Q) :=
  Kernel.deterministic (fun _ => Sum.inr q) measurable_const

instance (q : Q) : IsMarkovKernel (perpetualQueryPolicy (L:=L) (R:=R) (O:=O) q) := by
  unfold perpetualQueryPolicy
  infer_instance

theorem perpetual_query_boundary (q : Q) (l : L) (f : Q → R) (hf : Measurable f)
    (s : Set O) (hs : MeasurableSet s) :
    publicQueryCount (perpetualQueryPolicy (O:=O) q) l f = ⊤ ∧
      publicOutputProbability (perpetualQueryPolicy q) l f s = 0 := by
  let F : ((L × History Q R) × unitInterval) → (O ⊕ Q) := fun _ => .inr q
  have hF : Measurable F := measurable_const
  have hrep (p : L × History Q R) : (volume : Measure unitInterval).map (fun u => F (p,u)) =
      perpetualQueryPolicy q p := by simp [F,perpetualQueryPolicy,Kernel.deterministic_apply]
  have hstate (w : Tape) (n : ℕ) : ∃ h, fieldState F q l f w n = .inr h := by
    induction n with
    | zero => exact ⟨[],rfl⟩
    | succ n ih =>
      obtain ⟨h,hh⟩ := ih
      refine ⟨h++[(q,f q)],?_⟩
      simp [fieldState,hh,fieldStep,rawStep,action,historyOf,F]
  have hstateMeas (n : ℕ) : Measurable (fun w : Tape => fieldState F q l f w n) := by
    induction n with
    | zero => exact measurable_const
    | succ n ih =>
      exact (measurable_fieldStep F hF q l f hf).comp (ih.prodMk (measurable_pi_apply n))
  have hactive (n : ℕ) : ((publicStep (perpetualQueryPolicy q) l f ^ (n+1)) (.inr []))
      (Set.range (Sum.inr : History Q R → State Q R O)) = 1 := by
    rw [← fieldState_law (perpetualQueryPolicy q) F hF hrep q l f hf (n+1),
      Measure.map_apply (hstateMeas (n+1)) measurableSet_range_inr]
    have heq : (fun w : Tape => fieldState F q l f w (n+1)) ⁻¹' Set.range Sum.inr = Set.univ := by
      ext w
      obtain ⟨h,hh⟩ := hstate w (n+1)
      simp [hh]
    rw [heq,measure_univ]
  have houtput (n : ℕ) : ((publicStep (perpetualQueryPolicy q) l f ^ (n+1)) (.inr []))
      (Sum.inl '' s) = 0 := by
    rw [← fieldState_law (perpetualQueryPolicy q) F hF hrep q l f hf (n+1),
      Measure.map_apply (hstateMeas (n+1)) hs.inl_image]
    have heq : (fun w : Tape => fieldState F q l f w (n+1)) ⁻¹' (Sum.inl '' s) = ∅ := by
      ext w
      obtain ⟨h,hh⟩ := hstate w (n+1)
      simp [hh]
    rw [heq,measure_empty]
  exact ⟨by simpa only [publicQueryCount,hactive] using
    (ENNReal.tsum_const_eq_top_of_ne_zero (α:=ℕ) one_ne_zero),by simp [publicOutputProbability,houtput]⟩

/-- Ask exactly once and then return the specified output. -/
def oneQueryPolicy (q : Q) (o : O) : Kernel (L × History Q R) (O ⊕ Q) :=
  Kernel.deterministic (fun p => if p.2.length = 0 then .inr q else .inl o)
    (measurable_const.ite
      (((SqrtDiffusion.Algorithm.Execution.measurable_finiteList_length.comp measurable_snd).eq_const 0).setOf)
      measurable_const)

instance (q : Q) (o : O) : IsMarkovKernel (oneQueryPolicy (L:=L) (R:=R) q o) := by
  unfold oneQueryPolicy
  infer_instance

theorem one_query_boundary (q : Q) (o : O) (l : L) (f : Q → R) (hf : Measurable f)
    (s : Set O) (hs : MeasurableSet s) :
    publicQueryCount (oneQueryPolicy q o) l f = 1 ∧
      publicOutputProbability (oneQueryPolicy q o) l f s = Measure.dirac o s := by
  classical
  let F : ((L × History Q R) × unitInterval) → (O ⊕ Q) :=
    fun p => if p.1.2.length = 0 then .inr q else .inl o
  have hF : Measurable F := measurable_const.ite
    (((SqrtDiffusion.Algorithm.Execution.measurable_finiteList_length.comp measurable_fst.snd).eq_const 0).setOf)
    measurable_const
  have hrep (p : L × History Q R) : (volume : Measure unitInterval).map (fun u => F (p,u)) =
      oneQueryPolicy q o p := by
    change (volume : Measure unitInterval).map (fun _ => if p.2.length = 0 then Sum.inr q else Sum.inl o) = _
    rw [Measure.map_const]
    simp [oneQueryPolicy,Kernel.deterministic_apply]
  have hstate₁ (w : Tape) : fieldState F q l f w 1 = .inr [(q,f q)] := rfl
  have hstate (w : Tape) (n : ℕ) : fieldState F q l f w (n+2) = .inl o := by
    induction n with
    | zero => rfl
    | succ n ih => rw [fieldState,ih,fieldStep_stopped]
  have hpow₁ : (publicStep (oneQueryPolicy q o) l f ^ 1) (.inr []) =
      Measure.dirac (.inr [(q,f q)] : State Q R O) := by
    rw [← fieldState_law (oneQueryPolicy q o) F hF hrep q l f hf 1]
    simp only [hstate₁]
    simp
  have hpow (n : ℕ) : (publicStep (oneQueryPolicy q o) l f ^ (n+2)) (.inr []) =
      Measure.dirac (.inl o : State Q R O) := by
    rw [← fieldState_law (oneQueryPolicy q o) F hF hrep q l f hf (n+2)]
    simp only [hstate]
    simp
  constructor
  · unfold publicQueryCount
    have hz (n : ℕ) (hn : n ≠ 0) :
        ((publicStep (oneQueryPolicy q o) l f ^ (n+1)) (.inr []))
          (Set.range (Sum.inr : History Q R → State Q R O)) = 0 := by
      cases n with
      | zero => exact (hn rfl).elim
      | succ n => rw [hpow,Measure.dirac_apply' _ measurableSet_range_inr]; simp [Set.indicator]
    rw [tsum_eq_single 0 hz,hpow₁,Measure.dirac_apply' _ measurableSet_range_inr]
    simp [Set.indicator]
  · unfold publicOutputProbability
    have hdirac : (Measure.dirac (.inl o : State Q R O)) (Sum.inl '' s) = Measure.dirac o s := by
      rw [Measure.dirac_apply' _ hs.inl_image,Measure.dirac_apply' _ hs]
      change (if (Sum.inl o : State Q R O) ∈ Sum.inl '' s then (1 : ℝ≥0∞) else 0) = _
      apply if_congr ?_ rfl rfl
      constructor
      · rintro ⟨a,ha,he⟩; exact Sum.inl.inj he ▸ ha
      · intro ho; exact ⟨o,ho,rfl⟩
    apply le_antisymm
    · apply iSup_le
      intro n
      cases n with
      | zero =>
        rw [Nat.zero_add,hpow₁,Measure.dirac_apply' _ hs.inl_image]
        simp [Set.indicator]
      | succ n => rw [hpow,hdirac]
    · exact le_iSup_of_le 1 (by rw [hpow,hdirac])

end SqrtDiffusion.CurrentMatching.KernelCompiler
