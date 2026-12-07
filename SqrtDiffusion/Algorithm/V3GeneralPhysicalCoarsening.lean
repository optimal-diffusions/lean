import SqrtDiffusion.Algorithm.V3GeneralPhysicalRenyi
import SqrtDiffusion.Simulation.PhysicalBlock.BlockComposition

/-! Coarsening the proved full-prefix physical bound to finite observed states.
The retained label selects the guide throughout; no Markov premise is imposed
on the target path law. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
namespace SqrtDiffusion.Algorithm.V3General
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Diffusion.ProgressiveAverage
open SqrtDiffusion.Simulation
open SqrtDiffusion.Simulation.OneCoin (E)

/-- Physical affine coordinates at a finite list of physical times. -/
def physicalShearAt {H : Type*} (d n : ℕ) (alpha : ℝ) (gamma : H → ℝ → E d)
    (times : Fin n → ℝ) (a : H × (Fin n → E d)) : H × (Fin n → E d) :=
  (a.1,fun i => PhysicalTime.fromReduced d alpha (gamma a.1) (times i) (a.2 i))

theorem measurable_physicalShearAt {H : Type*} [MeasurableSpace H]
    (d n : ℕ) (alpha : ℝ) (gamma : H → ℝ → E d) (times : Fin n → ℝ)
    (hg : Measurable (fun p : H × ℝ => gamma p.1 p.2)) :
    Measurable (physicalShearAt (H := H) d n alpha gamma times) := by
  apply measurable_fst.prodMk (Measurable.of_eval fun i => ?_)
  exact (hg.comp (measurable_fst.prodMk measurable_const)).add (((measurable_pi_apply i).comp measurable_snd).const_smul (Real.exp (-alpha*times i)))

variable {d : ℕ} {H : Type*} [MeasurableSpace H] [StandardBorelSpace H] [Nonempty H]
variable (eta alpha h beta : ℝ) (gamma : H → ℝ → E d) (f : H → ℝ → E d → E d)
variable (heta : 0 < eta) (halpha : 0 ≤ alpha) (hh : 0 ≤ h) (hbeta : 0 ≤ beta)
variable (hg : Measurable (fun p : H × ℝ => gamma p.1 p.2))
variable (hfm : Measurable (fun q : (H × ℝ) × E d => f q.1.1 q.1.2 q.2))
variable (hfb : ∀ l u x, u ∈ Icc 0 h → ‖f l u x‖ ≤ beta)
variable (mu : Measure H) [IsProbabilityMeasure mu] (s : Icc 0 h)
local notation "Hc" => bdClock alpha h
local notation "hHc" => bdClock_nonneg halpha hh
local notation "D" => reducedDrift alpha h gamma f
local notation "hDm" => measurable_reducedDrift alpha h gamma f hg hfm
local notation "hDb" => norm_reducedDrift_le halpha hbeta gamma f hfb
local notation "Q" => genTilt eta Hc beta D hHc hbeta hDm hDb mu
attribute [local instance] isProbabilityMeasure_genTilt
local notation "cut" => physicalPrefixCut halpha s
local notation "Ω" => H × VectorPath 0 Hc (Fin d)
include heta halpha hh hbeta hg hfm hfb

theorem finiteObservedEndpoint_physical_renyi_bound
    {n : ℕ} (times : Fin n → Icc 0 (cut).val) (tau : Fin n → ℝ) (j : Fin n)
    (hj : (times j).val = (cut).val) (htau : tau j = s.val)
    (t : Icc (s : ℝ) h) (ht : (s : ℝ) < t.val)
    (p : ℝ) (hp : 2 ≤ p) (hbudget : beta^2*(t.val-s.val)/eta*p ≤ 1/50)
    (hsmall : 2*beta^2*(t.val-s.val)/eta ≤ 1/128) (m : ℕ) :
    let summary := physicalShearAt d n alpha gamma tau ∘
      scaledPrefixSummary (H := H) (d := d) cut (Real.sqrt (2*eta)) times
    let obs := summary ∘ prefixObservation cut
    let endpoint := fun v : Ω => PhysicalTime.fromReduced d alpha (gamma v.1) t
      (Real.sqrt (2*eta) • v.2
        ⟨bdClock alpha t,bdClock_nonneg halpha (s.property.1.trans t.property.1),
          monotone_bdClock halpha t.property.2⟩)
    let K := PhysicalTime.parameterizedKernel d m f eta alpha gamma
      (Prod.fst : H × (Fin n → E d) → H) (fun _ => s.val)
      (fun _ => t.val-s.val) (fun a : H × (Fin n → E d) => a.2 j)
    ∀ᵐ a ∂(Q).map obs,
      (condDistrib endpoint obs Q) a ≪ K a ∧
      Integrable (fun y => ((((condDistrib endpoint obs Q) a).rnDeriv (K a) y).toReal)^2) (K a) ∧
      Real.log (∫ y, ((((condDistrib endpoint obs Q) a).rnDeriv (K a) y).toReal)^2 ∂K a) ≤
        8*(1/4:ℝ)^m+8*(2:ℝ)^(-p-2) := by
  let summary := physicalShearAt d n alpha gamma tau ∘
    scaledPrefixSummary (H := H) (d := d) cut (Real.sqrt (2*eta)) times
  let Y := fun v : Ω => PhysicalTime.fromReduced d alpha (gamma v.1) t
    (Real.sqrt (2*eta) • v.2
      ⟨bdClock alpha t,bdClock_nonneg halpha (s.property.1.trans t.property.1),
        monotone_bdClock halpha t.property.2⟩)
  let endpoint := Y
  let K := PhysicalTime.parameterizedKernel d m f eta alpha gamma
    (Prod.fst : H × (Fin n → E d) → H) (fun _ => s.val)
    (fun _ => t.val-s.val) (fun a : H × (Fin n → E d) => a.2 j)
  have hx : Measurable (fun a : H × (Fin n → E d) => a.2 j) :=
    (measurable_pi_apply j).comp measurable_snd
  let : IsMarkovKernel K := PhysicalTime.parameterizedKernel_isMarkov d m f eta alpha gamma
    Prod.fst (fun _ => s.val) (fun _ => t.val-s.val) (fun a : H × (Fin n → E d) => a.2 j)
    hfm hg measurable_fst measurable_const measurable_const hx
  have hY : Measurable Y := by
    unfold Y PhysicalTime.fromReduced
    exact (hg.comp (measurable_fst.prodMk measurable_const)).add
      ((((ContinuousMap.measurable_eval
        (⟨bdClock alpha t,bdClock_nonneg halpha (s.property.1.trans t.property.1),
          monotone_bdClock halpha t.property.2⟩ : Icc (0:ℝ) Hc)).comp measurable_snd).const_smul
        (Real.sqrt (2*eta))).const_smul (Real.exp (-alpha*(t:ℝ))))
  have hsummary : Measurable summary := (measurable_physicalShearAt d n alpha gamma tau hg).comp
    (measurable_scaledPrefixSummary cut (Real.sqrt (2*eta)) times)
  apply OneCoin.condDistrib_coarsen_renyi_le Q (prefixObservation cut) endpoint summary
    (measurable_prefixObservation cut) hY hsummary K _
  filter_upwards [prefixEndpoint_physical_renyi_bound eta alpha h beta gamma f
    heta halpha hh hbeta hg hfm hfb mu s,
    condDistrib_comp (μ := Q) (measurable_prefixObservation cut).aemeasurable
      (measurable_id : Measurable (id : Ω → Ω)).aemeasurable hY,
    OneCoin.condDistrib_retained Q (prefixObservation cut)
      (Prod.snd : Ω → VectorPath 0 Hc (Fin d)) Prod.fst
      (measurable_prefixObservation cut) measurable_snd measurable_fst]
    with label hlocal he hretain
  have hb := hlocal t ht p hp hbudget hsmall m
  have htime : times j = ⟨(cut).val,(cut).property.1,le_rfl⟩ := Subtype.ext hj
  have hKrow := PhysicalTime.parameterizedKernel_apply d m f eta alpha gamma
    Prod.fst (fun _ => s.val) (fun _ => t.val-s.val) (fun a : H × (Fin n → E d) => a.2 j)
    hfm hg measurable_fst measurable_const measurable_const hx (summary label)
  change K (summary label) = _ at hKrow
  change (condDistrib endpoint (prefixObservation cut) Q) label = _ at he
  change (condDistrib (id : Ω → Ω) (prefixObservation cut) Q) label = _ at hretain
  rw [hKrow,he,Kernel.map_apply _ hY,hretain,Kernel.prod_apply,
    Kernel.deterministic_apply,Measure.dirac_prod,Measure.map_map hY measurable_prodMk_left]
  simpa only [summary,physicalShearAt,scaledPrefixSummary,Function.comp_def,htime,htau,Y] using hb

/-- Retaining the actual label and advanced physical clock preserves the
coarsened bound and gives precisely the frozen physical step-kernel row. -/
theorem finiteObservedState_physical_stepKernel_renyi_bound
    {n : ℕ} (times : Fin n → Icc 0 (cut).val) (tau : Fin n → ℝ) (j : Fin n)
    (hj : (times j).val = (cut).val) (htau : tau j = s.val)
    (t : Icc (s : ℝ) h) (ht : (s : ℝ) < t.val)
    (p : ℝ) (hp : 2 ≤ p) (hbudget : beta^2*(t.val-s.val)/eta*p ≤ 1/50)
    (hsmall : 2*beta^2*(t.val-s.val)/eta ≤ 1/128) (m : ℕ) :
    let summary := physicalShearAt d n alpha gamma tau ∘
      scaledPrefixSummary (H := H) (d := d) cut (Real.sqrt (2*eta)) times
    let obs := summary ∘ prefixObservation cut
    let endpoint := fun v : Ω => ((v.1,t.val),PhysicalTime.fromReduced d alpha (gamma v.1) t
      (Real.sqrt (2*eta) • v.2
        ⟨bdClock alpha t,bdClock_nonneg halpha (s.property.1.trans t.property.1),
          monotone_bdClock halpha t.property.2⟩))
    let K := fun a : H × (Fin n → E d) =>
      PhysicalBlock.physBlockStepKernel d m f eta alpha (t-s) gamma ((a.1,s.val),a.2 j)
    ∀ᵐ a ∂(Q).map obs,
      (condDistrib endpoint obs Q) a ≪ K a ∧
      Integrable (fun y => ((((condDistrib endpoint obs Q) a).rnDeriv (K a) y).toReal)^2) (K a) ∧
      Real.log (∫ y, ((((condDistrib endpoint obs Q) a).rnDeriv (K a) y).toReal)^2 ∂K a) ≤
        8*(1/4:ℝ)^m+8*(2:ℝ)^(-p-2) := by
  let summary := physicalShearAt d n alpha gamma tau ∘
    scaledPrefixSummary (H := H) (d := d) cut (Real.sqrt (2*eta)) times
  let obs := summary ∘ prefixObservation cut
  let endpoint := fun v : Ω => PhysicalTime.fromReduced d alpha (gamma v.1) t
    (Real.sqrt (2*eta) • v.2
      ⟨bdClock alpha t,bdClock_nonneg halpha (s.property.1.trans t.property.1),
        monotone_bdClock halpha t.property.2⟩)
  let g := fun a : H × (Fin n → E d) => (a.1,t.val)
  let K := PhysicalTime.parameterizedKernel d m f eta alpha gamma
    (Prod.fst : H × (Fin n → E d) → H) (fun _ => s.val)
    (fun _ => t.val-s.val) (fun a : H × (Fin n → E d) => a.2 j)
  have hx : Measurable (fun a : H × (Fin n → E d) => a.2 j) :=
    (measurable_pi_apply j).comp measurable_snd
  let : IsMarkovKernel K := PhysicalTime.parameterizedKernel_isMarkov d m f eta alpha gamma
    Prod.fst (fun _ => s.val) (fun _ => t.val-s.val) (fun a : H × (Fin n → E d) => a.2 j)
    hfm hg measurable_fst measurable_const measurable_const hx
  have hobs : Measurable obs := ((measurable_physicalShearAt d n alpha gamma tau hg).comp
    (measurable_scaledPrefixSummary cut (Real.sqrt (2*eta)) times)).comp (measurable_prefixObservation cut)
  have hend : Measurable endpoint := by
    unfold endpoint PhysicalTime.fromReduced
    exact (hg.comp (measurable_fst.prodMk measurable_const)).add ((((ContinuousMap.measurable_eval
      (⟨bdClock alpha t,bdClock_nonneg halpha (s.property.1.trans t.property.1),
        monotone_bdClock halpha t.property.2⟩ : Icc (0:ℝ) Hc)).comp measurable_snd).const_smul
      (Real.sqrt (2*eta))).const_smul (Real.exp (-alpha*(t:ℝ))))
  have hg' : Measurable g := measurable_fst.prodMk measurable_const
  have hret := OneCoin.condDistrib_retained_renyi_le Q obs endpoint g hobs hend hg' K _
    (finiteObservedEndpoint_physical_renyi_bound eta alpha h beta gamma f heta halpha hh hbeta
      hg hfm hfb mu s times tau j hj htau t ht p hp hbudget hsmall m)
  filter_upwards [hret] with a ha
  have he : PhysicalBlock.physBlockStepKernel d m f eta alpha (t-s) gamma ((a.1,s.val),a.2 j) =
      (Kernel.prod (Kernel.deterministic g hg') K) a := by
    rw [PhysicalBlock.physBlockStepKernel_apply d m f eta alpha (t-s) gamma hfm hg,
      Kernel.prod_apply,Kernel.deterministic_apply,Measure.dirac_prod]
    change _ = (K a).map (Prod.mk (g a))
    rw [show K a = _ from PhysicalTime.parameterizedKernel_apply d m f eta alpha gamma
      Prod.fst (fun _ => s.val) (fun _ => t.val-s.val) (fun a : H × (Fin n → E d) => a.2 j)
      hfm hg measurable_fst measurable_const measurable_const hx a]
    simp only [g,add_sub_cancel]
  dsimp only at ha ⊢
  rw [← he] at ha
  simpa only [obs,summary,endpoint,g,physicalShearAt,scaledPrefixSummary,Function.comp_def,prefixObservation] using ha

/-- Exact physical-grid specialization of the coarsened retained-state bound.
This is the formerly supplied hlocal, now proved from the actual target law. -/
theorem physicalGrid_stepKernel_renyi_bound
    (hhpos : 0 < h) (k n : ℕ) (hn : n < k)
    (p : ℝ) (hp : 2 ≤ p) (hbudget : beta^2*(h/(k:ℝ))/eta*p ≤ 1/50)
    (hsmall : 2*beta^2*(h/(k:ℝ))/eta ≤ 1/128) (m : ℕ) :
    let obs := PhysicalBlock.physShear gamma alpha h k n ∘
      (scaledPrefixSummary (H := H) (d := d) (PhysicalBlock.physCut halpha hh le_rfl k n)
        (Real.sqrt (2*eta)) (PhysicalBlock.physPastTimes halpha hh le_rfl k n) ∘
        prefixObservation (PhysicalBlock.physCut halpha hh le_rfl k n))
    let endpoint := fun v : Ω => ((v.1,OneCoin.equalStepTime h k (n+1)),
      PhysicalBlock.bdPhysState halpha hh le_rfl gamma eta v
        (OneCoin.equalStepTime h k (n+1)))
    ∀ᵐ a ∂(Q).map obs,
      let P := (condDistrib endpoint obs Q) a
      let S := PhysicalBlock.physBlockStepKernel d m f eta alpha (h/(k:ℝ)) gamma
        ((a.1,OneCoin.equalStepTime h k n),a.2 (Fin.last n))
      P ≪ S ∧ Integrable (fun y => ((P.rnDeriv S y).toReal)^2) S ∧
        Real.log (∫ y, ((P.rnDeriv S y).toReal)^2 ∂S) ≤
          8*(1/4:ℝ)^m+8*(2:ℝ)^(-p-2) := by
  have hk : 0 < k := Nat.zero_lt_of_lt hn
  let a : Icc (0:ℝ) h := ⟨OneCoin.equalStepTime h k n,OneCoin.equalStepTime_mem hk hn.le hh le_rfl⟩
  let t : Icc (a:ℝ) h := OneCoin.equalStepFuture h h k n hk hn hh le_rfl
  have hgap : (t:ℝ)-(a:ℝ) = h/(k:ℝ) := OneCoin.equalStepTime_gap h k n
  have hpos : (a:ℝ) < t := by
    have : 0 < h/(k:ℝ) := div_pos hhpos (Nat.cast_pos.mpr hk)
    linarith
  have hcut : physicalPrefixCut halpha a = PhysicalBlock.physCut halpha hh le_rfl k n :=
    Subtype.ext (PhysicalBlock.physCut_val_of_le halpha hh le_rfl hk hn.le).symm
  let times : Fin (n+1) → Icc (0:ℝ) (physicalPrefixCut halpha a).val :=
    fun i => ⟨(PhysicalBlock.physPastTimes halpha hh le_rfl k n i).val,
      (PhysicalBlock.physPastTimes halpha hh le_rfl k n i).property.1,
      by rw [hcut]; exact (PhysicalBlock.physPastTimes halpha hh le_rfl k n i).property.2⟩
  have hj : (times (Fin.last n)).val = (physicalPrefixCut halpha a).val := by
    dsimp [times]
    rw [hcut]
    rfl
  have hb := finiteObservedState_physical_stepKernel_renyi_bound eta alpha h beta gamma f
    heta halpha hh hbeta hg hfm hfb mu a times
    (fun i : Fin (n+1) => OneCoin.equalStepTime h k i.val) (Fin.last n) hj rfl t hpos p hp
    (by rw [hgap]; exact hbudget) (by rw [hgap]; exact hsmall) m
  have hnode : (⟨bdClock alpha t,bdClock_nonneg halpha (a.property.1.trans t.property.1),
      monotone_bdClock halpha t.property.2⟩ : Icc (0:ℝ) Hc) =
      PhysicalBlock.bdPhysNode halpha hh le_rfl (OneCoin.equalStepTime h k (n+1)) := by
    apply Subtype.ext
    simp only [PhysicalBlock.bdPhysNode,projIcc_of_mem hh (OneCoin.equalStepTime_mem hk hn hh le_rfl)]
    rfl
  dsimp only at hb ⊢
  have hobs : (physicalShearAt d (n+1) alpha gamma (fun i => OneCoin.equalStepTime h k i.val) ∘
      scaledPrefixSummary (H := H) (d := d) (physicalPrefixCut halpha a) (Real.sqrt (2*eta)) times) ∘
      prefixObservation (physicalPrefixCut halpha a) =
      PhysicalBlock.physShear gamma alpha h k n ∘
      (scaledPrefixSummary (H := H) (d := d) (PhysicalBlock.physCut halpha hh le_rfl k n)
        (Real.sqrt (2*eta)) (PhysicalBlock.physPastTimes halpha hh le_rfl k n) ∘
        prefixObservation (PhysicalBlock.physCut halpha hh le_rfl k n)) := by
    rw [Function.comp_assoc,scaledPrefixSummary_comp,scaledPrefixSummary_comp]
    rfl
  rw [hobs,hgap] at hb
  have hend : (fun v : Ω => ((v.1,t.val),PhysicalTime.fromReduced d alpha (gamma v.1) t
      (Real.sqrt (2*eta) • v.2
        ⟨bdClock alpha t,bdClock_nonneg halpha (a.property.1.trans t.property.1),
          monotone_bdClock halpha t.property.2⟩))) =
      fun v : Ω => ((v.1,OneCoin.equalStepTime h k (n+1)),
        PhysicalBlock.bdPhysState halpha hh le_rfl gamma eta v
          (OneCoin.equalStepTime h k (n+1))) := by
    funext v
    simp only [PhysicalBlock.bdPhysState,PhysicalTime.fromReduced,hnode]
    rfl
  rw [hend] at hb
  exact hb

/-- The actual physical-grid target history versus the literal physical sampler
composition. All local accuracy hypotheses are discharged by the preceding chain. -/
theorem physicalGridHistory_renyi_bound
    (hhpos : 0 < h) (k : ℕ) (p : ℝ) (hp : 2 ≤ p)
    (hbudget : beta^2*(h/(k:ℝ))/eta*p ≤ 1/50)
    (hsmall : 2*beta^2*(h/(k:ℝ))/eta ≤ 1/128) (m : ℕ) :
    let K := PhysicalBlock.physBlockStepKernel d m f eta alpha (h/(k:ℝ)) gamma
    let Y := fun (i : ℕ) (v : Ω) =>
      ((v.1,OneCoin.equalStepTime h k i),
        PhysicalBlock.bdPhysState halpha hh le_rfl gamma eta v
          (OneCoin.equalStepTime h k i))
    let P := (Q).map (SqrtDiffusion.observedHistory Y k)
    let mu0 := (Q).map (SqrtDiffusion.observedHistory Y 0)
    let rows := fun (n : ℕ) => K.comap
      (fun a : (i : Finset.Iic n) → OneCoin.SubdivisionState d H =>
        a ⟨n,Finset.mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _)
    let S := SqrtDiffusion.finiteHistoryLaw
      (X := fun _ => OneCoin.SubdivisionState d H) mu0 rows k
    P ≪ S ∧ Integrable (fun y => ((P.rnDeriv S y).toReal)^2) S ∧
      Real.log (∫ y, ((P.rnDeriv S y).toReal)^2 ∂S) ≤
        k*(8*(1/4:ℝ)^m+8*(2:ℝ)^(-p-2)) := by
  let K := PhysicalBlock.physBlockStepKernel d m f eta alpha (h/(k:ℝ)) gamma
  let : IsMarkovKernel K := PhysicalBlock.physBlockStepKernel_isMarkov
    d m f eta alpha (h/(k:ℝ)) gamma hfm hg
  have hb := PhysicalBlock.physBlockHistory_renyi_le
    (d := d) (H := H) halpha hh le_rfl hg Q K
    (fun _ => 8*(1/4:ℝ)^m+8*(2:ℝ)^(-p-2)) k
    (fun n hn => physicalGrid_stepKernel_renyi_bound eta alpha h beta gamma f
      heta halpha hh hbeta hg hfm hfb mu hhpos k n hn p hp hbudget hsmall m)
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using hb

end SqrtDiffusion.Algorithm.V3General
