import DiffusionLower.Revision20261203.PreprocessingLabeledDataExposure
import DiffusionLower.Revision20261203.PreprocessingLabeledMovingHistory

/-! Measurable exposed-history cells jointly in the real training and
algorithm seeds. This is the exact version needed to integrate the
fixed-seed Gibbs/score coupling over the original experiment. -/

open MeasureTheory Set
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2200000

variable {I X W D Ω Q R O : Type*} [Fintype I] [DecidableEq I]
  [MeasurableSpace I] [MeasurableSingletonClass I] [MeasurableSpace X]
  [MeasurableSpace W] [MeasurableSpace D] [MeasurableSpace Ω] [MeasurableSpace Q]
  [MeasurableSpace R] [MeasurableSpace O]

theorem joint_exposed_history_cells {N : ℕ}
    (A : Algorithm (D × Ω) Q R O) (data : W × (I → X) → D) (hD : Measurable data)
    (j : W → Fin N → I) (hJ : ∀ i, Measurable (fun w => j w i))
    (seed : W → Ω) (hSeed : Measurable seed)
    (F : (I → X) → Q → R) (hF : Measurable (fun p : (I → X) × Q => F p.1 p.2))
    (pick : Q → Option I) (hPick : ∀ i, MeasurableSet {q | pick q=some i}) (E : Finset I) :
    MeasurableSet {p : W × (I → X) |
      exposedThroughOffline A (j p.1) (seed p.1) (data p) (F p.2) pick=E} := by
  classical
  let S := W × (I → X)
  let h := fun p : S => (p.2,(data p,seed p.1))
  have hh : Measurable h := measurable_snd.prodMk (hD.prodMk (hSeed.comp measurable_fst))
  let Halt := {p : S | A.Halts (F p.2) (data p,seed p.1)}
  have hHalt : MeasurableSet Halt := (A.measurableSet_halts hF).preimage hh
  let T := fun u : I => {p : S | u∈selectedTrainingLabels (j p.1)}
  have hT (u : I) : MeasurableSet (T u) := by
    have H : T u=⋃ i : Fin N, {p : S | j p.1 i=u} := by
      ext p
      simp [T,selectedTrainingLabels]
    rw [H]
    exact MeasurableSet.iUnion (fun i =>
      (hJ i) (measurableSet_singleton u) |>.preimage measurable_fst)
  let U := fun u : I => {p : S | ∃ n, A.Active (F p.2) (data p,seed p.1) n ∧
      pick (A.nthQuery (F p.2) (data p,seed p.1) n)=some u}
  have hU (u : I) : MeasurableSet (U u) := by
    have he : U u=⋃ n : ℕ,
        {p : S | A.Active (F p.2) (data p,seed p.1) n} ∩
        {p : S | pick (A.nthQuery (F p.2) (data p,seed p.1) n)=some u} := by ext p; simp [U]
    rw [he]
    apply MeasurableSet.iUnion
    intro n
    have hActive := (A.measurableSet_active hF n).preimage hh
    let g := fun v : (I → X) × (D × Ω) => A.nthQuery (F v.1) v.2 n
    have hg : Measurable g := A.measurable_nthQuery hF n
    have hQ : Measurable (g ∘ h) := hg.comp hh
    have hSel : MeasurableSet {p : S | pick (A.nthQuery (F p.2) (data p,seed p.1) n)=some u} :=
      (hPick u).preimage hQ
    exact hActive.inter hSel
  let moved := fun p : S => exposedThroughOffline A (j p.1) (seed p.1) (data p) (F p.2) pick
  let V := fun u : I => {p : S | u∈moved p}
  have hV (u : I) : MeasurableSet (V u) := by
    have he : V u=(Halt ∩ (T u ∪ U u)) ∪ Haltᶜ := by
      ext p
      by_cases H : A.Halts (F p.2) (data p,seed p.1)
      · simp [V,moved,Halt,H,T,U,exposedThroughOffline]
      · simp [V,moved,Halt,H,exposedThroughOffline]
    rw [he]
    exact (hHalt.inter ((hT u).union (hU u))).union hHalt.compl
  have he : {p : S | moved p=E}=⋂ l : I, if l∈E then V l else (V l)ᶜ := by
    ext p
    simp only [mem_ofPred_eq,mem_iInter]
    constructor
    · intro he l
      by_cases hl : l∈E <;> simp [V,he,hl]
    · intro he
      ext l
      specialize he l
      by_cases hl : l∈E <;> simp_all [V]
  change MeasurableSet {p : S | moved p=E}
  rw [he]
  exact MeasurableSet.iInter (fun l => by split_ifs; exacts [hV l,(hV l).compl])

end
end DiffusionLower.Revision20261203
