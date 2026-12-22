import SqrtDiffusion.CurrentMatching.KernelParameters
import SqrtDiffusion.CurrentMatching.KernelOutputLaw

/-! Exactly N adaptive public score evaluations, saving only the completed
chronological query/reply triples. The stop branch uses no additional coin. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Algorithm.Execution
namespace SqrtDiffusion.CurrentMatching.Preprocessing
open KernelCompiler
variable {L Q R : Type*} [MeasurableSpace L] [MeasurableSpace Q] [MeasurableSpace R]

abbrev Saved (N : ℕ) (Q R : Type*) := Fin N → Q × R

def extract (N : ℕ) (q₀ : Q) (r₀ : R) (h : History Q R) : Saved N Q R :=
  fun i => h[i.val]?.getD (q₀,r₀)

theorem measurable_extract (N : ℕ) (q₀ : Q) (r₀ : R) : Measurable (extract N q₀ r₀) :=
  Measurable.of_eval fun i => measurable_finiteList_getD i.val (q₀,r₀)

def offlineAction (N : ℕ) (q₀ : Q) (r₀ : R)
    (G : ((L × History Q R) × unitInterval) → Q)
    (p : (L × History Q R) × unitInterval) : Saved N Q R ⊕ Q :=
  if p.1.2.length < N then .inr (G p) else .inl (extract N q₀ r₀ p.1.2)

theorem measurable_offlineAction (N : ℕ) (q₀ : Q) (r₀ : R)
    (G : ((L × History Q R) × unitInterval) → Q) (hG : Measurable G) :
    Measurable (offlineAction N q₀ r₀ G) := by
  exact Measurable.ite (measurableSet_lt (measurable_finiteList_length.comp measurable_fst.snd) measurable_const)
    (measurable_inr.comp hG)
    (measurable_inl.comp ((measurable_extract N q₀ r₀).comp measurable_fst.snd))

def offlinePolicy (N : ℕ) (q₀ : Q) (r₀ : R)
    (κ : Kernel (L × History Q R) Q) : Kernel (L × History Q R) (Saved N Q R ⊕ Q) :=
  Kernel.piecewise (measurableSet_lt (measurable_finiteList_length.comp measurable_snd) (measurable_const (a:=N)))
    (κ.map Sum.inr) (Kernel.deterministic (fun p => Sum.inl (extract N q₀ r₀ p.2))
      (measurable_inl.comp ((measurable_extract N q₀ r₀).comp measurable_snd)))

instance offlinePolicy_markov (N : ℕ) (q₀ : Q) (r₀ : R)
    (κ : Kernel (L × History Q R) Q) [IsMarkovKernel κ] : IsMarkovKernel (offlinePolicy N q₀ r₀ κ) := by
  let : IsMarkovKernel (κ.map (Sum.inr : Q → Saved N Q R ⊕ Q)) :=
    Kernel.IsMarkovKernel.map _ measurable_inr
  unfold offlinePolicy
  infer_instance

theorem offlineAction_represents (N : ℕ) (q₀ : Q) (r₀ : R)
    (κ : Kernel (L × History Q R) Q) [IsMarkovKernel κ]
    (G : ((L × History Q R) × unitInterval) → Q) (hG : Measurable G)
    (hrep : ∀ p, (volume : Measure unitInterval).map (fun u => G (p,u)) = κ p)
    (p : L × History Q R) :
    (volume : Measure unitInterval).map (fun u => offlineAction N q₀ r₀ G (p,u)) = offlinePolicy N q₀ r₀ κ p := by
  unfold offlinePolicy
  rw [Kernel.piecewise_apply]
  simp only [Set.mem_ofPred_eq,Function.comp_apply]
  by_cases hp : p.2.length < N
  · rw [ite_eq_left hp,Kernel.map_apply _ measurable_inr]
    have he : (fun u : unitInterval => offlineAction N q₀ r₀ G (p,u)) = Sum.inr ∘ (fun u => G (p,u)) := by
      funext u
      simp only [offlineAction,ite_eq_left hp,Function.comp_apply]
    have hGu : Measurable (fun u : unitInterval => G (p,u)) := hG.comp measurable_prodMk_left
    rw [he,← Measure.map_map measurable_inr hGu,hrep]
  · rw [ite_eq_right hp,Kernel.deterministic_apply]
    have he : (fun u : unitInterval => offlineAction N q₀ r₀ G (p,u)) = fun _ => Sum.inl (extract N q₀ r₀ p.2) := by
      funext u
      simp only [offlineAction,ite_eq_right hp]
    rw [he,Measure.map_const]
    simp

omit [MeasurableSpace L] [MeasurableSpace Q] [MeasurableSpace R] in
theorem offline_prefix (N : ℕ) (q₀ : Q) (r₀ : R)
    (G : ((L × History Q R) × unitInterval) → Q)
    (l : L) (f : Q → R) (w : Tape) (n : ℕ) (hn : n ≤ N) :
    ∃ h : History Q R, h.length = n ∧ fieldState (offlineAction N q₀ r₀ G) q₀ l f w n = .inr h := by
  induction n with
  | zero => exact ⟨[],rfl,rfl⟩
  | succ n ih =>
    obtain ⟨h,hlen,hstate⟩ := ih (by omega)
    let q := G ((l,h),w n)
    refine ⟨h++[(q,f q)],by simp only [List.length_append,List.length_singleton,hlen],?_⟩
    simp only [fieldState,fieldStep,hstate,rawStep,action,Sum.elim_inr,offlineAction,hlen,
      ite_eq_left (show n < N by omega),historyOf,Sum.elim_inr,id_eq]
    rfl

omit [MeasurableSpace L] [MeasurableSpace Q] [MeasurableSpace R] in
theorem offline_terminal (N : ℕ) (q₀ : Q) (r₀ : R)
    (G : ((L × History Q R) × unitInterval) → Q)
    (l : L) (f : Q → R) (w : Tape) :
    ∃ h : History Q R, h.length = N ∧
      fieldState (offlineAction N q₀ r₀ G) q₀ l f w N = .inr h ∧
      fieldState (offlineAction N q₀ r₀ G) q₀ l f w (N+1) = .inl (extract N q₀ r₀ h) := by
  obtain ⟨h,hlen,hstate⟩ := offline_prefix N q₀ r₀ G l f w N le_rfl
  refine ⟨h,hlen,hstate,?_⟩
  simp only [fieldState,fieldStep,hstate,rawStep,action,Sum.elim_inr,offlineAction,hlen,
    lt_self_iff_false,ite_false,Sum.elim_inl]

end SqrtDiffusion.CurrentMatching.Preprocessing
