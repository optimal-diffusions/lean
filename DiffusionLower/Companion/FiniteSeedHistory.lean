import SqrtDiffusion.Probability.AbsorbingKernel
import SqrtDiffusion.Algorithm.Execution.DispatchMeasureComposition
import Mathlib.MeasureTheory.Constructions.Pi

/-! # Full histories from a finite product of fresh seeds

Initialization uses the separate initial seed and ignores row zero. Subsequent
rows are consumed in order. The law theorem retains the complete prefix,
including its dummy coordinate, rather than only its terminal state.
-/

noncomputable section
namespace DiffusionLower.Companion.FiniteSeedHistory
open MeasureTheory ProbabilityTheory Finset
open SqrtDiffusion SqrtDiffusion.Algorithm.Execution

universe u v w
variable {X : Type u} {Z : Type v} {Q : Type w}
  [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Q]

abbrev History (n : ℕ) := Finset.Iic n → X

def last (n : ℕ) (h : History (X := X) n) : X := h ⟨n, mem_Iic.mpr le_rfl⟩

def build (dummy : X) (init : Z → X) (step : ℕ → X → Q → X) :
    (n : ℕ) → Z → (Fin n → Q) → History (X := X) n
  | 0, _, _ => fun _ => dummy
  | n + 1, z, rows =>
      let prev :=  build dummy init step n z (fun i => rows i.castSucc)
      historyAppend (X := fun _ => X) n prev (if n = 0 then init z else step n (last n prev) (rows (Fin.last n)))

theorem measurable_build (dummy : X) (init : Z → X) (hi : Measurable init)
    (step : ℕ → X → Q → X) (hs : ∀ n, Measurable (Function.uncurry (step n))) (n : ℕ) :
    Measurable (fun p : Z × (Fin n → Q) => build dummy init step n p.1 p.2) := by
  induction n with
  | zero => simpa only [build] using (measurable_const : Measurable (fun _ : Z × (Fin 0 → Q) => (fun _ : Iic 0 => dummy)))
  | succ n ih =>
    have hp : Measurable (fun p : Z × (Fin (n + 1) → Q) =>
        build dummy init step n p.1 (fun i => p.2 i.castSucc)) :=
      ih.comp (measurable_fst.prodMk (Measurable.of_eval fun i =>
        (measurable_pi_apply i.castSucc).comp measurable_snd))
    have hnxt : Measurable (fun p : Z × (Fin (n + 1) → Q) =>
        if n = 0 then init p.1 else step n
          (last n (build dummy init step n p.1 (fun i => p.2 i.castSucc))) (p.2 (Fin.last n))) := by
      by_cases hn : n = 0
      · simpa only [hn, ite_true, Function.comp_def] using hi.comp (measurable_fst : Measurable
          (Prod.fst : Z × (Fin (n + 1) → Q) → Z))
      · simp only [hn, ite_false]
        exact (hs n).comp (((measurable_pi_apply _).comp hp).prodMk
          ((measurable_pi_apply (Fin.last n)).comp measurable_snd))
    exact (measurable_historyAppend (X := fun _ => X) n).comp (hp.prodMk hnxt)

/-- Split off the final row while keeping the initial seed and all previous rows. -/
theorem split_law (μ : Measure Z) [IsProbabilityMeasure μ]
    (ν : Measure Q) [IsProbabilityMeasure ν] (n : ℕ) :
    (μ.prod (Measure.pi fun _ : Fin (n + 1) => ν)).map
      (fun p => ((p.1, fun i : Fin n => p.2 i.castSucc), p.2 (Fin.last n))) =
        (μ.prod (Measure.pi fun _ : Fin n => ν)).prod ν := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Q) (Fin.last n)).trans
    MeasurableEquiv.prodComm
  have he : (Measure.pi fun _ : Fin (n + 1) => ν).map e =
      (Measure.pi fun _ : Fin n => ν).prod ν := by
    rw [MeasurableEquiv.coe_trans, ← Measure.map_map MeasurableEquiv.prodComm.measurable
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Q) (Fin.last n)).measurable]
    rw [(measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) (Fin.last n)).map_eq]
    exact Measure.prod_swap
  have hp := Measure.map_prod_map μ (Measure.pi fun _ : Fin (n + 1) => ν) measurable_id e.measurable
  rw [Measure.map_id, he] at hp
  have ha := (measurePreserving_prodAssoc μ (Measure.pi fun _ : Fin n => ν) ν).symm.map_eq
  rw [hp, Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
    (measurable_id.prodMap e.measurable)] at ha
  refine Eq.trans ?_ ha
  congr 1
  funext p
  change ((p.1, fun i => p.2 i.castSucc), p.2 (Fin.last n)) =
    ((p.1, fun i => p.2 ((Fin.last n).succAbove i)), p.2 (Fin.last n))
  simp only [Fin.succAbove_last_apply]

/-- Exact full-history law. Only local one-step representations are premises. -/
theorem build_law (dummy : X) (init : Z → X) (hi : Measurable init)
    (step : ℕ → X → Q → X) (hs : ∀ n, Measurable (Function.uncurry (step n)))
    (μ : Measure Z) [IsProbabilityMeasure μ] (ν : Measure Q) [IsProbabilityMeasure ν]
    (κ : (n : ℕ) → Kernel (History (X := X) n) X) [∀ n, IsMarkovKernel (κ n)]
    (hzero : ∀ h, κ 0 h = μ.map init)
    (hstep : ∀ n h, κ (n + 1) h = ν.map (step (n + 1) (last (n + 1) h))) (n : ℕ) :
    (μ.prod (Measure.pi fun _ : Fin n => ν)).map (fun p => build dummy init step n p.1 p.2) =
      finiteHistoryLaw (X := fun _ => X) (Measure.dirac (fun _ : Iic 0 => dummy)) κ n := by
  induction n with
  | zero => simp [build]
  | succ n ih =>
    rw [finiteHistoryLaw_succ_historyStep]
    cases n with
    | zero =>
      change (μ.prod (Measure.pi fun _ : Fin 1 => ν)).map
        ((fun z => historyAppend (X := fun _ => X) 0 (fun _ => dummy) (init z)) ∘ Prod.fst) = _
      have hm : Measurable (fun z => historyAppend (X := fun _ => X) 0 (fun _ => dummy) (init z)) :=
        (measurable_historyAppend_left (X := fun _ => X) 0 (fun _ => dummy)).comp hi
      rw [← Measure.map_map hm measurable_fst]
      simp only [Measure.map_fst_prod, measure_univ, one_smul]
      rw [finiteHistoryLaw_zero, Measure.dirac_bind (historyStep (X := fun _ => X) (κ 0)).measurable, historyStep_apply (X := fun _ => X), hzero]
      rw [Measure.map_map (measurable_historyAppend_left (X := fun _ => X) 0 _) hi]
      rfl
    | succ n =>
      let G : History (X := X) (n + 1) × Q → History (X := X) (n + 2) := fun p =>
        historyAppend (X := fun _ => X) (n + 1) p.1 (step (n + 1) (last (n + 1) p.1) p.2)
      have hG : Measurable G := (measurable_historyAppend (X := fun _ => X) (n + 1)).comp
        (measurable_fst.prodMk ((hs (n + 1)).comp
          (((measurable_pi_apply _).comp measurable_fst).prodMk measurable_snd)))
      have hb := measurable_build dummy init hi step hs (n + 1)
      have hsplit : Measurable (fun p : Z × (Fin (n + 2) → Q) =>
          ((p.1, fun i : Fin (n + 1) => p.2 i.castSucc), p.2 (Fin.last (n + 1)))) :=
        (measurable_fst.prodMk (Measurable.of_eval fun i =>
          (measurable_pi_apply i.castSucc).comp measurable_snd)).prodMk
          ((measurable_pi_apply _).comp measurable_snd)
      calc
        _ = ((μ.prod (Measure.pi fun _ : Fin (n + 1) => ν)).prod ν).map
            (fun p => G (build dummy init step (n + 1) p.1.1 p.1.2, p.2)) := by
          rw [← split_law μ ν (n + 1)]
          have hm : Measurable (fun p : (Z × (Fin (n + 1) → Q)) × Q =>
              G (build dummy init step (n + 1) p.1.1 p.1.2, p.2)) := hG.comp (hb.prodMap measurable_id)
          rw [Measure.map_map hm hsplit]
          rfl
        _ = (((μ.prod (Measure.pi fun _ : Fin (n + 1) => ν)).map
            (fun p => build dummy init step (n + 1) p.1 p.2)).prod ν).map G := by
          have hprod := Measure.map_prod_map (μ.prod (Measure.pi fun _ : Fin (n + 1) => ν)) ν hb measurable_id
          simp only [Measure.map_id] at hprod
          rw [hprod, Measure.map_map hG (hb.prodMap measurable_id)]
          rfl
        _ = ((finiteHistoryLaw (X := fun _ => X) (Measure.dirac (fun _ : Iic 0 => dummy)) κ (n + 1)).prod ν).map G := by rw [ih]
        _ = _ := by
          rw [dispatch_prod_map _ _ G hG]
          congr 1
          funext h
          rw [historyStep_apply (X := fun _ => X), hstep]
          have hm : Measurable (step (n + 1) (last (n + 1) h)) :=
            (hs (n + 1)).comp (measurable_prodMk_left (x := last (n + 1) h))
          rw [Measure.map_map (measurable_historyAppend_left (X := fun _ => X) (n + 1) h) hm]
          rfl

end DiffusionLower.Companion.FiniteSeedHistory
