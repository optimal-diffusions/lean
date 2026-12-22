import SqrtDiffusion.CurrentUpper.SourceAugmentedStateLaw
import SqrtDiffusion.Algorithm.NovemberImplementedSeedStateLaw

/-! Every original source endpoint family progresses to terminal by N fine cells and then absorbs. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper.Count
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.NovemberGridPadding
open SqrtDiffusion.NovemberGridPadding.SinglePath SqrtDiffusion.NovemberGridPadding.GaussianSelector
variable {d N J q : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)

def augmentedState (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N) (score : ℝ → X → X) (hs : Measurable (Function.uncurry score))
    (Q : Addr N J → Kernel (SourceFiniteLabels d (c.Jp*c.m)) X) : Kernel (State N X) (State N X) := decisionKernel (SourceAugmented.decision (d:=d) (N:=N) (J:=J) (q:=q) c)
  (SourceAugmented.completion c hab hN score hs Q)
instance augmentedState_markov (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score))
    (Q : Addr N J → Kernel (SourceFiniteLabels d (c.Jp*c.m)) X) [∀k,IsMarkovKernel (Q k)] : IsMarkovKernel (augmentedState (q:=q) c hab hN score hs Q):=by
  unfold augmentedState
  infer_instance

theorem augmentedState_terminal (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score))
    (Q : Addr N J → Kernel (SourceFiniteLabels d (c.Jp*c.m)) X) [∀k,IsMarkovKernel (Q k)] (x : State N X) (hx : x.1=terminal N) :
    augmentedState (q:=q) c hab hN score hs Q x=Measure.dirac x := by
  apply Measure.ext_of_lintegral
  intro f mf
  unfold augmentedState decisionKernel
  rw [Kernel.lintegral_map _ measurable_snd _ mf]
  change (∫⁻a, (f ∘ Prod.snd) a ∂(SourceAugmented.decision c ⊗ₖ SourceAugmented.completion c hab hN score hs Q) x)=_
  rw [Kernel.lintegral_compProd _ _ _ (mf.comp measurable_snd),lintegral_dirac' _ mf]
  have hc (u : SourceAugmentedNoise d J q (c.Jp*c.m)) :
      SourceAugmented.completion c hab hN score hs Q (x,u)=Measure.dirac x :=
    SourceAugmented.completion_terminal c hab hN score hs Q (x,u) (by rw [hx]; exact Nat.lt_irrefl N)
  change (∫⁻u, ∫⁻y, f y ∂SourceAugmented.completion c hab hN score hs Q (x,u) ∂SourceAugmented.decision c x)=f x
  simp_rw [hc,lintegral_dirac' _ mf]
  simp only [lintegral_const,measure_univ,mul_one]

theorem augmentedState_terminal_ae (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score))
    (Q : Addr N J → Kernel (SourceFiniteLabels d (c.Jp*c.m)) X) [∀k,IsMarkovKernel (Q k)] (mu : Measure X) [IsProbabilityMeasure mu] {n : ℕ} (hn : N≤n) :
    ∀ᵐ(x : State N X) ∂(mu.map (startTag (N:=N))).bind ((augmentedState (q:=q) c hab hN score hs Q)^n),x.1=terminal N := by
  let S:=seededReadout (probeLaw (ι:=Fin d) q) (c.nativeSelector (N:=N) (J:=J) score)
    (c.nativeSelector_measurable hab hN score hs)
  let R:=sourceFiniteRecording (N:=N) (J:=J) (NP:=c.Jp*c.m) c score hs
  let dummy : Draw J (SourceGridData d (c.Jp*c.m)):=0
  have hTerm:=sharedRecordingLaw_terminal_ae S R dummy (implementedLookup Q)
    (mu.map (startTag (N:=N))) hn
  have mE : MeasurableSet {x : State N X | x.1=terminal N}:=
    (measurableSet_singleton (terminal N)).preimage measurable_fst
  have hMap : ∀ᵐx ∂(implLaw S R dummy Q mu n).map (stateAt n),x.1=terminal N :=
    (ae_map_iff (measurable_stateAt n).aemeasurable mE).2 hTerm
  rw [implLaw_map_stateAt_eq_bind_pow] at hMap
  change ∀ᵐx ∂(mu.map (startTag (N:=N))).bind (sourceRecordedStateKernel (q:=q) c hab hN score hs Q^n),x.1=terminal N at hMap
  unfold augmentedState
  rw [sourceAugmentedStateKernel_eq_recorded]
  exact hMap

theorem augmentedState_after_grid (c : ProgramConfig) (hab : c.a<c.b) (hN : 0<N)
    (score : ℝ → X → X) (hs : Measurable (Function.uncurry score))
    (Q : Addr N J → Kernel (SourceFiniteLabels d (c.Jp*c.m)) X) [∀k,IsMarkovKernel (Q k)] (mu : Measure X) [IsProbabilityMeasure mu] {n : ℕ} (hn : N≤n) :
    (mu.map (startTag (N:=N))).bind (augmentedState (q:=q) c hab hN score hs Q^n)=
      (mu.map (startTag (N:=N))).bind (augmentedState (q:=q) c hab hN score hs Q^N) := by
  let T:=augmentedState (q:=q) c hab hN score hs Q
  let P:=(mu.map (startTag (N:=N))).bind (T^N)
  have hFix : P.bind T=P := by
    have hTerm:=augmentedState_terminal_ae (q:=q) c hab hN score hs Q mu (n:=N) le_rfl
    have hEq : ∀ᵐx ∂P,T x=Measure.dirac x:=hTerm.mono (fun x hx => augmentedState_terminal (q:=q) c hab hN score hs Q x hx)
    exact (Measure.bind_congr_right hEq).trans Measure.bind_dirac
  have hAll : ∀r,(mu.map (startTag (N:=N))).bind (T^(N+r))=P := by
    intro r
    induction r with
    | zero => simp only [Nat.add_zero]; rfl
    | succ r ih =>
      rw [show N+(r+1)=(N+r)+1 by omega,pow_succ']
      change (T ∘ₖ (T^(N+r))) ∘ₘ (mu.map (startTag (N:=N)))=P
      rw [←Measure.comp_assoc,ih]
      exact hFix
  obtain ⟨r,rfl⟩:=Nat.exists_eq_add_of_le hn
  exact hAll r

end SqrtDiffusion.CurrentUpper.Count
