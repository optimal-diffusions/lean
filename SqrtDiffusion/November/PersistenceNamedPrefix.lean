import SqrtDiffusion.November.PersistencePrefixReturn
import SqrtDiffusion.November.PersistenceRecordedLoss

set_option warningAsError true
open MeasureTheory ProbabilityTheory Real Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open Finset Preorder
universe u
/-- Actual stopped program output at the finite transition horizon min(M,N).
Only the exact realization is used to compare its terminal coordinate to
the full terminal coordinate. -/
theorem persistence_named_prefix_return {N J : ℕ} {Z A Ξ : Type u} [MeasurableSpace Z]
    [MeasurableSpace A] [MeasurableSpace Ξ] {Y : Type*} [MeasurableSpace Y] [MeasurableEq Y] [Zero Y]
    (G : Measure (Path N Z)) [IsProbabilityMeasure G] (T : Measure (ℕ→Ξ)) [IsProbabilityMeasure T]
    (D : State N Z × Ξ→Draw J A) (pad : Draw J A) (hD : Measurable D)
    (Pₕ : Measure (History N J Z A N)) [IsProbabilityMeasure Pₕ]
    (law : (G.prod T).map (fun v => recorded D pad v N)=Pₕ)
    (S : Kernel (State N Z) (Level J)) (pred : Kernel (State N Z × Level J) A)
    [IsMarkovKernel S] [IsMarkovKernel pred] (approx : Addr N J → Kernel (Z×A) Z)
    [∀ i,IsMarkovKernel (approx i)] (ν : Measure Z) [IsProbabilityMeasure ν]
    (scale : Z→Y) (hs : Measurable scale) (M : ℕ) :
    let m := min M N
    let Q := implLaw S pred pad approx ν N
    let Qm := implLaw S pred pad approx ν m
    let terminal := fun h : History N J Z A N => scale (stateAt N h).2
    let hit := fun h : History N J Z A m => (stateAt m h).1.val=N
    let val := fun h : History N J Z A m => scale (stateAt m h).2
    let K := fun h : History N J Z A N => persistencePaidRows N (fun t => persistenceRecordedIndex N t h)
    ∀ {capRisk chain : ℝ},Pₕ.real {h | M<K h}≤capRisk → squaredHellinger Pₕ Q≤chain →
    Qm.real {h | ¬hit h}≤2*capRisk+2*chain ∧
    squaredHellinger (Pₕ.map terminal) (Qm.map ({h | hit h}.indicator val))≤2*chain+4*capRisk := by
  intro m Q Qm terminal hit val K capRisk chain cap histBound
  let cut : History N J Z A N→History N J Z A m := frestrictLe₂ (min_le_right M N)
  have hc : Measurable (cut : History N J Z A N→History N J Z A m) := measurable_frestrictLe₂ _
  let ok := cut ⁻¹' {h | hit h}
  have hm : Measurable (fun h : History N J Z A m => (stateAt m h).1.val) :=
    (Measurable.of_discrete.comp measurable_fst).comp (measurable_stateAt m)
  have hh : MeasurableSet {h | hit h} := measurableSet_eq_fun hm measurable_const
  have okm : MeasurableSet ok := hc hh
  have hval : Measurable val := hs.comp (measurable_snd.comp (measurable_stateAt m))
  have hterm : Measurable terminal := hs.comp (measurable_snd.comp (measurable_stateAt N))
  let record := fun v => recorded D pad v N
  have hr : Measurable record := measurable_recorded D pad hD N
  have restrict' (v : Sample N Z Ξ) : cut (record v)=recorded D pad v m := recorded_restrict D pad v _
  have aeRec (p : History N J Z A N→Prop) (meas : MeasurableSet {h | p h}) (point : ∀v,p (record v)) :
      ∀ᵐ h ∂Pₕ,p h := by
    rw [←law,ae_map_iff hr.aemeasurable meas]
    exact ae_of_all _ point
  have hK : Measurable K := persistence_measurable_paid_rows N _ (fun t => persistence_measurable_recorded_index N t)
  have miss : Pₕ.real okᶜ≤capRisk := by
    apply le_trans _ cap
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    apply aeRec _ (okm.compl.imp (measurableSet_lt measurable_const hK))
    intro v h
    have hi : (siteRun D pad v m).val≠N := by
      change ¬hit (cut (record v)) at h
      rw [restrict' v] at h
      simpa only [hit,stateAt_recorded,current,readState] using h
    exact persistence_incomplete_prefix D pad M v hi
  have same : ∀ᵐ h ∂Pₕ,h∈ok → (val ∘ cut) h=terminal h := by
    apply aeRec _ (okm.imp (measurableSet_eq_fun (hval.comp hc) hterm))
    intro v hv
    change hit (cut (record v)) at hv
    rw [restrict' v] at hv
    have hi : siteRun D pad v m=SqrtDiffusion.NovemberGridPadding.terminal N := by
      apply Fin.ext
      change (siteRun D pad v m).val = N
      simpa only [hit,stateAt_recorded,current,readState] using hv
    change val (cut (record v))=scale (stateAt N (recorded D pad v N)).2
    rw [restrict' v]
    simp only [val,stateAt_recorded,current,readState,hi,siteRun_terminal D pad v (le_rfl : N≤N)]
  have sub : Q.map cut=Qm := persistence_impl_prefix_map S pred pad approx ν _
  have out : Qm.map ({h | hit h}.indicator val)=Q.map (ok.indicator (val ∘ cut)) := by
    rw [←sub,Measure.map_map (hval.indicator hh) hc]
    rfl
  constructor
  · change Qm.real ({h | hit h}ᶜ) ≤ _
    rw [←sub,map_measureReal_apply hc hh.compl]
    exact (measureReal_le_two_mul_add_two_mul_squaredHellinger Pₕ Q okᶜ).trans (by linarith)
  · simp only [out]
    exact (persistence_prefix_transfer Pₕ Q okm (hval.comp hc) hterm same).trans (by linarith)

end SqrtDiffusion.November
