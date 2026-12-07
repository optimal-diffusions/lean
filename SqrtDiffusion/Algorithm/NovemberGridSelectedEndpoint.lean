import SqrtDiffusion.Algorithm.NovemberGridSelectedMarkov

/-! Conditional endpoint law of the global path read at the selected next
site. The external tape is independent of the path by the literal product
law; it can have any joint coordinate distribution for this conditional
endpoint theorem. -/

open MeasureTheory ProbabilityTheory Finset Preorder
open scoped ENNReal
noncomputable section

namespace SqrtDiffusion.NovemberGridPadding.SinglePath

universe u
variable {N J : ℕ} {Z A Ξ : Type u} [MeasurableSpace Z] [MeasurableSpace A] [MeasurableSpace Ξ]

def endpointInput (i : ℕ) (r : Observed N J Z A i) : (Site N × Site N) × Z :=
  let x := stateAt i r.1
  ((x.1,nextSite x.1 r.2.1),x.2)

theorem measurable_endpointInput (i : ℕ) :
    Measurable (endpointInput (N := N) (J := J) (Z := Z) (A := A) i) := by
  let s : Observed N J Z A i → Site N := fun r => (stateAt i r.1).1
  have hs : Measurable s := measurable_fst.comp ((measurable_stateAt i).comp measurable_fst)
  have hnext : Measurable (fun r : Observed N J Z A i => nextSite (s r) r.2.1) :=
    (measurable_of_finite (fun p : Site N × Level J => nextSite p.1 p.2)).comp
      (hs.prodMk (measurable_fst.comp measurable_snd))
  exact (hs.prodMk hnext).prodMk (measurable_snd.comp
    ((measurable_stateAt i).comp measurable_fst))

def selectedEndpoint (K : Site N × Site N → Kernel Z Z) (i : ℕ) :
    Kernel (Observed N J Z A i) Z :=
  (dispatch K).comap (endpointInput i) (measurable_endpointInput i)

instance (K : Site N × Site N → Kernel Z Z) [∀ ab, IsMarkovKernel (K ab)] (i : ℕ) :
    IsMarkovKernel (selectedEndpoint (J := J) (A := A) K i) := by
  unfold selectedEndpoint
  infer_instance

omit [MeasurableSpace Ξ] in
theorem selectedEndpoint_observed (K : Site N × Site N → Kernel Z Z)
    (D : State N Z × Ξ → Draw J A) (pad : Draw J A)
    (v : Sample N Z Ξ) (i : ℕ) :
    selectedEndpoint K i (observed D pad v i) =
      K (sitePair D pad v i) (current D pad v i).2 := by
  change K ((stateAt i (recorded D pad v i)).1,
      nextSite (stateAt i (recorded D pad v i)).1
        (drawAt D pad v i (siteRun D pad v i)).1) (stateAt i (recorded D pad v i)).2 = _
  rw [stateAt_recorded]
  rfl

variable (D : State N Z × Ξ → Draw J A) (pad : Draw J A) (hD : Measurable D)

def observedAndEndpoint (v : Sample N Z Ξ) (i : ℕ) : Observed N J Z A i × Z :=
  (observed D pad v i,v.1 (siteRun D pad v (i+1)))

include hD in
theorem measurable_observedAndEndpoint (i : ℕ) :
    Measurable (fun v : Sample N Z Ξ => observedAndEndpoint D pad v i) :=
  (measurable_observed D pad hD i).prodMk
    (measurable_eval.comp ((measurable_siteRun D pad hD (i+1)).prodMk measurable_fst))

include hD in
/-- The selected endpoint Markov kernel on the actual prior history and
fresh shared record. This proves the restricted tower on the product path
and tape law; it does not assume an adaptive trace law. -/
theorem observed_endpoint_joint_law (P : Measure (Path N Z)) [IsProbabilityMeasure P]
    (T : Measure (ℕ → Ξ)) [IsProbabilityMeasure T] (K : Site N × Site N → Kernel Z Z)
    [∀ ab, IsMarkovKernel (K ab)] (hK : DeterministicMarkov P K) (i : ℕ) :
    (P.prod T).map (fun v => observedAndEndpoint D pad v i) =
      ((P.prod T).map (fun v => observed D pad v i)) ⊗ₘ selectedEndpoint K i := by
  apply Measure.ext_of_lintegral
  intro U hU
  let g : Observed N J Z A i → ℝ≥0∞ := fun r => ∫⁻ z,U (r,z) ∂selectedEndpoint K i r
  have hg : Measurable g := hU.lintegral_kernel_prod_right' (κ := selectedEndpoint K i)
  have hm := measurable_observed D pad hD i
  have ho := measurable_observedAndEndpoint D pad hD i
  rw [lintegral_map hU ho, Measure.lintegral_compProd hU]
  change (∫⁻ v,U (observedAndEndpoint D pad v i) ∂P.prod T) =
    ∫⁻ r,g r ∂((P.prod T).map (fun v => observed D pad v i))
  have hmleft : Measurable (fun v : Sample N Z Ξ => U (observedAndEndpoint D pad v i)) :=
    hU.comp ho
  have hmright : Measurable (fun v : Sample N Z Ξ => g (observed D pad v i)) :=
    hg.comp hm
  rw [lintegral_map hg hm, lintegral_prod_symm' _ hmleft, lintegral_prod_symm' _ hmright]
  apply lintegral_congr
  intro ξ
  simpa only [g, observedAndEndpoint, selectedEndpoint_observed] using
    selected_lintegral_fixed_tape D pad hD P K hK ξ i U hU

end SqrtDiffusion.NovemberGridPadding.SinglePath
