import SqrtDiffusion.Algorithm.NovemberGridSelectedMarkov

/-! Product-tape resampling for the shared fresh selector/predictor draw.
The only tape independence premise is about deterministic tape cuts,
and the only program premise is the one-round live draw law. -/

open MeasureTheory ProbabilityTheory Finset Preorder Set
open scoped ENNReal
noncomputable section

namespace SqrtDiffusion.NovemberGridPadding.SinglePath

universe u
variable {N J : ℕ} {Z A Ξ : Type u} [MeasurableSpace Z] [MeasurableSpace A] [MeasurableSpace Ξ]
variable (D : State N Z × Ξ → Draw J A) (pad : Draw J A)

omit [MeasurableSpace Z] [MeasurableSpace A] [MeasurableSpace Ξ] in
theorem siteRun_tape_causal (x : Path N Z) (ξ ξ' : ℕ → Ξ) (i : ℕ)
    (h : ∀ k < i, ξ k = ξ' k) : siteRun D pad (x,ξ) i = siteRun D pad (x,ξ') i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have ht := ih (fun k hk => h k (by omega))
    have he := h i (Nat.lt_succ_self i)
    change nextSite (siteRun D pad (x,ξ) i) (drawAt D pad (x,ξ) i (siteRun D pad (x,ξ) i)).1 =
      nextSite (siteRun D pad (x,ξ') i) (drawAt D pad (x,ξ') i (siteRun D pad (x,ξ') i)).1
    rw [← ht]
    simp [drawAt, he]

omit [MeasurableSpace Ξ] in
theorem recorded_tape_causal (x : Path N Z) (ξ ξ' : ℕ → Ξ) (i : ℕ)
    (h : ∀ k < i, ξ k = ξ' k) : recorded D pad (x,ξ) i = recorded D pad (x,ξ') i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hp : ∀ k < i, ξ k = ξ' k := fun k hk => h k (by omega)
    have ht := siteRun_tape_causal D pad x ξ ξ' i hp
    have hc : current D pad (x,ξ) (i+1) = current D pad (x,ξ') (i+1) :=
      congrArg (readState x) (siteRun_tape_causal D pad x ξ ξ' (i+1) h)
    have hd : drawAt D pad (x,ξ) i (siteRun D pad (x,ξ) i) =
        drawAt D pad (x,ξ') i (siteRun D pad (x,ξ') i) := by
      rw [← ht]
      simp [drawAt, h i (Nat.lt_succ_self i)]
    rw [recorded, recorded, ih hp, hd, hc]

def tapePrefix (i : ℕ) (ξ : ℕ → Ξ) : Fin i → Ξ := fun j => ξ j.val

theorem measurable_tapePrefix (i : ℕ) : Measurable (tapePrefix (Ξ := Ξ) i) :=
  Measurable.of_eval fun j => measurable_pi_apply j.val

def extendTape (i : ℕ) (p : (Fin i → Ξ) × Ξ) (k : ℕ) : Ξ :=
  if h : k < i then p.1 ⟨k,h⟩ else p.2

theorem measurable_extendTape (i : ℕ) : Measurable (extendTape (Ξ := Ξ) i) := by
  apply Measurable.of_eval
  intro k
  by_cases h : k < i
  · simp only [extendTape, dite_eq_left h]
    exact (measurable_pi_apply (⟨k,h⟩ : Fin i)).comp measurable_fst
  · simpa [extendTape, h] using
      (measurable_snd : Measurable (Prod.snd : ((Fin i → Ξ) × Ξ) → Ξ))

/-- Definition of the fresh-cut identity of an independently prepared tape.
It contains no reference to the adaptive history or the state path. -/
def FreshCuts (T : Measure (ℕ → Ξ)) (τ : Measure Ξ) : Prop :=
  ∀ i, T.map (fun ξ => (tapePrefix i ξ,ξ i)) = (T.map (tapePrefix i)).prod τ

omit [MeasurableSpace Z] [MeasurableSpace A] in
theorem lintegral_fresh_cut (T : Measure (ℕ → Ξ)) (τ : Measure Ξ)
    [IsProbabilityMeasure τ] (hT : FreshCuts T τ) (i : ℕ)
    (F : (ℕ → Ξ) × Ξ → ℝ≥0∞) (hF : Measurable F)
    (hprefix : ∀ ξ ξ' w, (∀ k < i, ξ k = ξ' k) → F (ξ,w) = F (ξ',w)) :
    (∫⁻ ξ,F (ξ,ξ i) ∂T) = ∫⁻ ξ,∫⁻ w,F (ξ,w) ∂τ ∂T := by
  let G : (Fin i → Ξ) × Ξ → ℝ≥0∞ := fun p => F (extendTape i p,p.2)
  have hg : Measurable G := hF.comp ((measurable_extendTape i).prodMk measurable_snd)
  have hG (ξ : ℕ → Ξ) (w : Ξ) : G (tapePrefix i ξ,w) = F (ξ,w) := by
    apply hprefix
    intro k hk
    simp [extendTape, tapePrefix, hk]
  calc
    _ = ∫⁻ ξ,G (tapePrefix i ξ,ξ i) ∂T := lintegral_congr fun ξ => (hG ξ (ξ i)).symm
    _ = ∫⁻ p,G p ∂(T.map (fun ξ => (tapePrefix i ξ,ξ i))) :=
      (lintegral_map hg ((measurable_tapePrefix i).prodMk (measurable_pi_apply i))).symm
    _ = ∫⁻ a,∫⁻ w,G (a,w) ∂τ ∂(T.map (tapePrefix i)) := by
      rw [hT i, lintegral_prod _ hg.aemeasurable]
    _ = ∫⁻ ξ,∫⁻ w,G (tapePrefix i ξ,w) ∂τ ∂T :=
      lintegral_map hg.lintegral_prod_right' (measurable_tapePrefix i)
    _ = _ := lintegral_congr fun ξ => lintegral_congr (hG ξ)

variable (hD : Measurable D)

def effective (p : State N Z × Ξ) : Draw J A := if p.1.1.val < N then D p else pad

include hD in
theorem measurable_effective : Measurable (effective D pad) := by
  apply Measurable.ite
  · exact (measurable_activeSet (N := N) (Z := Z)).preimage measurable_fst
  · exact hD
  · exact measurable_const

abbrev Select := Kernel (State N Z) (Level J)
abbrev Predict := Kernel (State N Z × Level J) A

theorem effective_row (τ : Measure Ξ) [IsProbabilityMeasure τ]
    (selector : Select (N := N) (J := J) (Z := Z)) (predictor : Predict (N := N) (J := J) (Z := Z) (A := A))
    (hrow : ∀ x : State N Z, x.1.val < N →
      τ.map (fun w => D (x,w)) = (selector ⊗ₖ predictor) x)
    (x : State N Z) :
    τ.map (fun w => effective D pad (x,w)) = paddedRecording selector predictor pad x := by
  by_cases hx : x.1.val < N
  · have hf : (fun w => effective D pad (x,w)) = fun w => D (x,w) := by
      funext w
      simp [effective, hx]
    rw [hf, hrow x hx, paddedRecording_active _ _ _ _ hx]
  · have hf : (fun w => effective D pad (x,w)) = fun _ => pad := by
      funext w
      simp [effective, hx]
    rw [hf, paddedRecording_inactive _ _ _ _ hx, Measure.map_const]
    simp

include hD in
/-- Joint observed law before completing the endpoint, by the independent
fresh-tape cut. No own-law conditional version is needed. -/
theorem observed_joint_law (P : Measure (Path N Z)) [IsProbabilityMeasure P]
    (T : Measure (ℕ → Ξ)) [IsProbabilityMeasure T]
    (τ : Measure Ξ) [IsProbabilityMeasure τ] (hT : FreshCuts T τ)
    (selector : Select (N := N) (J := J) (Z := Z)) (predictor : Predict (N := N) (J := J) (Z := Z) (A := A))
    [IsMarkovKernel selector] [IsMarkovKernel predictor]
    (hrow : ∀ x : State N Z, x.1.val < N →
      τ.map (fun w => D (x,w)) = (selector ⊗ₖ predictor) x) (i : ℕ) :
    (P.prod T).map (fun v => observed D pad v i) =
      ((P.prod T).map (fun v => recorded D pad v i)) ⊗ₘ liftedRecording selector predictor pad i := by
  apply Measure.ext_of_lintegral
  intro U hU
  let f : Sample N Z Ξ × Ξ → ℝ≥0∞ := fun p =>
    U (recorded D pad p.1 i,effective D pad ((stateAt i (recorded D pad p.1 i)),p.2))
  have hm := measurable_recorded D pad hD i
  have hobs := measurable_observed D pad hD i
  have hf : Measurable f := hU.comp ((hm.comp measurable_fst).prodMk
    ((measurable_effective D pad hD).comp
      (((measurable_stateAt i).comp (hm.comp measurable_fst)).prodMk measurable_snd)))
  let g : History N J Z A i → ℝ≥0∞ := fun h =>
    ∫⁻ r,U (h,r) ∂liftedRecording selector predictor pad i h
  have hg : Measurable g := hU.lintegral_kernel_prod_right' (κ := liftedRecording selector predictor pad i)
  have hfst : Measurable (fun v : Sample N Z Ξ => f (v,v.2 i)) :=
    hf.comp (measurable_id.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hfresh (x : Path N Z) :
      (∫⁻ ξ, f ((x,ξ),ξ i) ∂T) = ∫⁻ ξ, ∫⁻ w, f ((x,ξ),w) ∂τ ∂T := by
    refine lintegral_fresh_cut T τ hT i (fun q : (ℕ → Ξ) × Ξ => f ((x,q.1),q.2)) ?_ ?_
    · exact hf.comp (((measurable_const.prodMk measurable_fst)).prodMk measurable_snd)
    · intro ξ ξ' w h
      simp only [f, recorded_tape_causal D pad x ξ ξ' i h]
  have hreadout (v : Sample N Z Ξ) : U (observed D pad v i) = f (v,v.2 i) := by
    simp only [observed, f, stateAt_recorded, current, drawAt, effective, readState]
  have hlocal (v : Sample N Z Ξ) : (∫⁻ w,f (v,w) ∂τ) = g (recorded D pad v i) := by
    let z := stateAt i (recorded D pad v i)
    let funw : Ξ → Draw J A := fun w => effective D pad (z,w)
    have hfunw : Measurable funw :=
      (measurable_effective D pad hD).comp (measurable_const.prodMk measurable_id)
    have hcomp : Measurable (fun r => U (recorded D pad v i,r)) :=
      hU.comp (measurable_const.prodMk measurable_id)
    change (∫⁻ w,U (recorded D pad v i,funw w) ∂τ) = _
    rw [← lintegral_map hcomp hfunw, effective_row D pad τ selector predictor hrow z]
    rfl
  rw [lintegral_map hU hobs, Measure.lintegral_compProd hU]
  change (∫⁻ v,U (observed D pad v i) ∂P.prod T) =
      ∫⁻ h,g h ∂((P.prod T).map (fun v => recorded D pad v i))
  rw [lintegral_map hg hm]
  simp only [hreadout]
  have hr : Measurable (fun v : Sample N Z Ξ => g (recorded D pad v i)) := hg.comp hm
  rw [lintegral_prod _ hfst.aemeasurable, lintegral_prod _ hr.aemeasurable]
  exact lintegral_congr fun x => (hfresh x).trans (lintegral_congr fun ξ => hlocal (x,ξ))

end SqrtDiffusion.NovemberGridPadding.SinglePath
