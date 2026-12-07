import SqrtDiffusion.Algorithm.NovemberGridSeededRows
import SqrtDiffusion.Simulation.FiniteSeedIteration

/-! Finite independent addressed tapes and the padded implementation.
The row address is fixed by the recorded seed *before* reading any of the
corrector seeds. The actual selected address is integrated only once. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Algorithm.Execution
open scoped ENNReal
namespace SqrtDiffusion.NovemberGridPadding.SinglePath
universe u
variable {N J : ℕ} {Z W A : Type u} [MeasurableSpace Z] [MeasurableSpace W] [MeasurableSpace A]
variable {Q : Addr N J → Type u} [∀ k, MeasurableSpace (Q k)]

/-- An initialized seed consists of the original joint selector/predictor
seed and a separately initialized bank of corrector seeds. Each live
step uses exactly the one corrector seed at its chosen address. -/
def addressedSeedStep (D : State N Z × W → Draw J A) (r : ∀ k,(Z × A) × Q k → Z)
    (x : State N Z) (g : W × (∀ k,Q k)) : State N Z :=
  if x.1.val<N then
    let d := D (x,g.1)
    let k := (x.1,d.1)
    (nextSite x.1 d.1, r k ((x.2,d.2),g.2 k))
  else x

omit [MeasurableSpace Z] [MeasurableSpace W] [MeasurableSpace A] [(k : Addr N J) → MeasurableSpace (Q k)] in
theorem addressedSeedStep_terminal
    (D : State N Z × W → Draw J A) (r : ∀ k,(Z × A) × Q k → Z)
    (x : State N Z) (hx : x.1=terminal N) (g : W × (∀ k,Q k)) :
    addressedSeedStep D r x g = x := by
  simp [addressedSeedStep,hx,terminal]

theorem measurable_addressedSeedStep (D : State N Z × W → Draw J A) (hD : Measurable D)
    (r : ∀ k,(Z × A) × Q k → Z) (hr : ∀ k, Measurable (r k)) :
    Measurable (Function.uncurry (addressedSeedStep D r)) := by
  let S := State N Z × (W × (∀ k,Q k))
  let draw : S → Draw J A := fun p => D (p.1,p.2.1)
  let addr : S → Addr N J := fun p => (p.1.1,(draw p).1)
  have hd : Measurable draw := hD.comp (measurable_fst.prodMk measurable_snd.fst)
  have hk : Measurable addr := (measurable_fst.fst).prodMk hd.fst
  let read : Addr N J × S → State N Z := fun p =>
    (nextSite p.1.1 p.1.2, r p.1 ((p.2.1.2,(draw p.2).2), p.2.2.2 p.1))
  have hread : Measurable read := by
    apply measurable_from_prod_countable_right
    intro k
    change Measurable (fun p : S => (nextSite k.1 k.2, r k ((p.1.2,(draw p).2), p.2.2 k)))
    exact (measurable_const (a:=nextSite k.1 k.2)).prodMk ((hr k).comp
      ((measurable_fst.snd.prodMk hd.snd).prodMk ((measurable_pi_apply k).comp measurable_snd.snd)))
  have hactive : MeasurableSet {p : S | p.1.1.val<N} :=
    measurable_activeSet.preimage measurable_fst
  exact Measurable.ite hactive (hread.comp (hk.prodMk measurable_id)) measurable_fst

set_option maxHeartbeats 1500000 in
/-- The seed readout is the lifted-completion state kernel with the
same live recorded draw, also on terminal padding rows. -/
theorem addressedSeedStep_law
    (S : Kernel (State N Z) (Level J)) (P : Kernel (State N Z × Level J) A) (pad : Draw J A)
    [IsMarkovKernel S] [IsMarkovKernel P]
    (μ : Measure W) [IsProbabilityMeasure μ]
    (D : State N Z × W → Draw J A) (hD : Measurable D)
    (hRow : ∀ x : State N Z,x.1.val<N → μ.map (fun w => D (x,w)) = (S ⊗ₖ P) x)
    (ν : ∀ k, Measure (Q k)) [∀ k,IsProbabilityMeasure (ν k)]
    (r : ∀ k,(Z × A) × Q k → Z) (hr : ∀ k, Measurable (r k))
    (x : State N Z) :
    (μ.prod (Measure.pi ν)).map (addressedSeedStep D r x) =
      (((paddedRecording S P pad) ⊗ₖ paddedCompletion (implementedLookup
        (fun k => seededReadout (ν k) (r k) (hr k)))).map Prod.snd) x := by
  let L := paddedRecording S P pad
  let E := implementedLookup (fun k => seededReadout (ν k) (r k) (hr k))
  let C := paddedCompletion E
  let f := addressedSeedStep D r x
  have mf : Measurable f := (measurable_addressedSeedStep D hD r hr).comp measurable_prodMk_left
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_map hg mf, Kernel.lintegral_map _ measurable_snd _ hg]
  have hrow := Kernel.lintegral_compProd L C x
    (f:=fun p : Draw J A × State N Z => g p.2) (hg.comp measurable_snd)
  rw [hrow]
  change (∫⁻ y,g (f y) ∂μ.prod (Measure.pi ν)) = ∫⁻ d, ∫⁻ y,g y ∂C (x,d) ∂L x
  by_cases hx : x.1.val<N
  · have hDx : Measurable (fun w => D (x,w)) := hD.comp measurable_prodMk_left
    have hC : Measurable (fun d : Draw J A => ∫⁻ y,g y ∂C (x,d)) :=
      (hg.lintegral_kernel (κ:=C)).comp measurable_prodMk_left
    rw [show L x = μ.map (fun w => D (x,w)) from
      (paddedRecording_active S P pad x hx).trans (hRow x hx).symm,
      lintegral_map hC hDx]
    have hprod := lintegral_prod (μ:=μ) (ν:=Measure.pi ν) (fun y => g (f y)) (hg.comp mf).aemeasurable
    rw [hprod]
    apply lintegral_congr
    intro w
    let d := D (x,w)
    let k := (x.1,d.1)
    let F : Q k → State N Z := fun y => (nextSite x.1 d.1, r k ((x.2,d.2),y))
    have hF : Measurable F := measurable_const.prodMk ((hr k).comp measurable_prodMk_left)
    have hD₀ (ss : ∀ k,Q k) : f (w,ss) = F (ss k) := by
      simp only [f,addressedSeedStep,ite_eq_left hx]
      rfl
    have hC₀ : C (x,d) = (ν k).map F := by
      change paddedCompletion E (x,d) = _
      rw [paddedCompletion_active E (x,d) hx]
      change ((E (x,d)).map (Prod.mk (nextSite x.1 d.1))) = _
      rw [implementedLookup_apply, seededReadout_apply]
      change ((ν k).map (r k ∘ Prod.mk (x.2,d.2))).map (Prod.mk (nextSite x.1 d.1)) = _
      rw [Measure.map_map measurable_prodMk_left ((hr k).comp measurable_prodMk_left)]
      rfl
    change (∫⁻ ss,g (f (w,ss)) ∂Measure.pi ν) = ∫⁻ y,g y ∂C (x,d)
    simp_rw [hD₀]
    rw [hC₀, lintegral_map hg hF, ← (measurePreserving_eval ν k).map_eq]
    exact (lintegral_map (hg.comp hF)
      (show Measurable (Function.eval k : (∀ j,Q j) → Q k) from measurable_pi_apply k)).symm
  · have hxF : f = fun _ => x := by funext g; simp [f,addressedSeedStep,hx]
    have hc : ∀ d : Draw J A,C (x,d) = Measure.dirac x :=
      fun d => paddedCompletion_inactive E (x,d) hx
    simp only [hxF, hc, lintegral_dirac' _ hg, lintegral_const,
      measure_univ, mul_one]

end SqrtDiffusion.NovemberGridPadding.SinglePath
