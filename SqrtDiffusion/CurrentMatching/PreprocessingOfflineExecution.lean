import SqrtDiffusion.CurrentMatching.PreprocessingOffline

/-! The offline compiler stops after exactly N queries on every tape,
including N=0, and saves precisely its complete chronological history. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.CurrentMatching.Preprocessing
open KernelCompiler
variable {L Q R : Type*} [MeasurableSpace L] [MeasurableSpace Q] [MeasurableSpace R]

omit [MeasurableSpace L] [MeasurableSpace Q] [MeasurableSpace R] in
theorem extract_roundtrip (N : ℕ) (q₀ : Q) (r₀ : R) (h : History Q R) (hlen : h.length = N) :
    List.ofFn (extract N q₀ r₀ h) = h := by
  apply List.ext_getElem
  · simpa only [List.length_ofFn] using hlen.symm
  · intro i hi hj
    simp only [List.getElem_ofFn,extract,List.getElem?_eq_getElem hj,Option.getD_some]

theorem offline_stop_decisions (N : ℕ) (q₀ : Q) (r₀ : R)
    (G : ((L × History Q R) × unitInterval) → Q) (hG : Measurable G)
    (l : L) (f : Q → R) (w : Tape) :
    let F := offlineAction N q₀ r₀ G
    let hF := measurable_offlineAction N q₀ r₀ G hG
    let A := algorithm F hF q₀ (fun _ => (q₀,r₀)) l
    (∀ n < N, A.stopped f w n = false) ∧ A.stopped f w N = true := by
  dsimp only
  constructor
  · intro n hn
    obtain ⟨h,hlen,hs⟩ := offline_prefix N q₀ r₀ G l f w n hn.le
    rw [stopped_eq_action,hs]
    simp only [action,Sum.elim_inr,offlineAction,hlen,ite_eq_left hn,Sum.elim_inr]
  · obtain ⟨h,hlen,hs⟩ := offline_prefix N q₀ r₀ G l f w N le_rfl
    rw [stopped_eq_action,hs]
    simp only [action,Sum.elim_inr,offlineAction,hlen,lt_self_iff_false,ite_false,Sum.elim_inl]

theorem offline_fixed_run (N : ℕ) (q₀ : Q) (r₀ : R)
    (G : ((L × History Q R) × unitInterval) → Q) (hG : Measurable G)
    (l : L) (f : Q → R) (w : Tape) :
    let F := offlineAction N q₀ r₀ G
    let hF := measurable_offlineAction N q₀ r₀ G hG
    let A := algorithm F hF q₀ (fun _ => (q₀,r₀)) l
    A.Halts f w ∧ A.haltTime f w = N ∧ A.queryCount f w = (N:ENNReal) ∧
      ∃ h : History Q R, h.length = N ∧ fieldState F q₀ l f w N = .inr h ∧
        A.result f w = extract N q₀ r₀ h ∧ List.ofFn (A.result f w) = h := by
  dsimp only
  let F := offlineAction N q₀ r₀ G
  let hF := measurable_offlineAction N q₀ r₀ G hG
  let A := algorithm F hF q₀ (fun _ => (q₀,r₀)) l
  obtain ⟨hprev,hstop⟩ := offline_stop_decisions N q₀ r₀ G hG l f w
  have hhalt : A.Halts f w := ⟨N,hstop⟩
  have htime : A.haltTime f w = N := by
    rw [DiffusionLower.Algorithm.haltTime,dite_eq_left hhalt]
    apply (Nat.find_eq_iff hhalt).mpr
    exact ⟨hstop,fun n hn hh => Bool.noConfusion ((hprev n hn).symm.trans hh)⟩
  refine ⟨hhalt,htime,by rw [A.queryCount_eq_haltTime hhalt,htime],?_⟩
  obtain ⟨h,hlen,hstate,hterminal⟩ := offline_terminal N q₀ r₀ G l f w
  have hout : A.result f w = extract N q₀ r₀ h := by
    have hh := (state_output_iff F hF q₀ (fun _ => (q₀,r₀)) l f w {extract N q₀ r₀ h}).mp
      ⟨N,extract N q₀ r₀ h,Set.mem_singleton _,hterminal.symm⟩
    exact hh.2
  exact ⟨h,hlen,hstate,hout,by rw [hout]; exact extract_roundtrip N q₀ r₀ h hlen⟩

end SqrtDiffusion.CurrentMatching.Preprocessing
