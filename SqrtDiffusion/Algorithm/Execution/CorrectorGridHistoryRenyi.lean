import SqrtDiffusion.Algorithm.Execution.CorrectorRetainedObservationRenyi
import SqrtDiffusion.Algorithm.Execution.CorrectorSubdivisionLocalRenyi
import SqrtDiffusion.Probability.ActualFiniteHistory
import SqrtDiffusion.Probability.FiniteHistoryRenyi

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
namespace SqrtDiffusion.Simulation.OneCoin
variable {H E Ω : Type*} [MeasurableSpace H] [MeasurableSpace E] [MeasurableSpace Ω]
/-- Reinsert the same label and deterministic clocks in every history coordinate. -/
def retainedHistoryCoordinates (times : ℕ → ℝ) (n : ℕ)
    (a : H × (Fin (n+1) → E)) : (i : Finset.Iic n) → (H × ℝ) × E :=
  fun i => ((a.1,times i.val),a.2 ⟨i.val,Nat.lt_succ_of_le (Finset.mem_Iic.mp i.property)⟩)
@[fun_prop] theorem measurable_retainedHistoryCoordinates (times : ℕ → ℝ) (n : ℕ) :
    Measurable (retainedHistoryCoordinates (H := H) (E := E) times n) := by
  apply Measurable.of_eval
  intro i
  exact (measurable_fst.prodMk measurable_const).prodMk
    ((measurable_pi_apply _).comp measurable_snd)
omit [MeasurableSpace H] [MeasurableSpace E] in
theorem retainedHistoryCoordinates_last (times : ℕ → ℝ) (n : ℕ)
    (a : H × (Fin (n+1) → E)) :
    retainedHistoryCoordinates times n a ⟨n,Finset.mem_Iic.mpr le_rfl⟩ =
      ((a.1,times n),a.2 (Fin.last n)) := rfl
omit [MeasurableSpace H] [MeasurableSpace E] [MeasurableSpace Ω] in
/-- The actual observed history is exactly the expanded finite summary. -/
theorem observedHistory_retained_eq (label : Ω → H) (state : ℕ → Ω → E)
    (times : ℕ → ℝ) (n : ℕ) :
    SqrtDiffusion.observedHistory (fun i ω => ((label ω,times i),state i ω)) n =
      retainedHistoryCoordinates times n ∘
        (fun ω => (label ω,fun i : Fin (n+1) => state i.val ω)) := rfl
/-- Move the row bound into the exact `Iic n` coordinates of `finiteHistoryLaw`.
No Markov property is imposed on the actual process. -/
theorem observedHistory_retained_renyi_le
    [StandardBorelSpace H] [Nonempty H] [StandardBorelSpace E] [Nonempty E]
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (label : Ω → H) (state : ℕ → Ω → E) (times : ℕ → ℝ)
    (hl : Measurable label) (hs : ∀ i,Measurable (state i)) (n : ℕ)
    (K : Kernel ((H × ℝ) × E) ((H × ℝ) × E)) [IsMarkovKernel K] (ε : ℝ)
    (hlocal : ∀ᵐ a ∂ν.map (fun ω => (label ω,fun i : Fin (n+1) => state i.val ω)),
      let P := (condDistrib (fun ω => ((label ω,times (n+1)),state (n+1) ω))
        (fun ω => (label ω,fun i : Fin (n+1) => state i.val ω)) ν) a
      let Q := K ((a.1,times n),a.2 (Fin.last n))
      P ≪ Q ∧ Integrable (fun b => ((P.rnDeriv Q b).toReal)^2) Q ∧
        Real.log (∫ b,((P.rnDeriv Q b).toReal)^2 ∂Q) ≤ ε) :
    ∀ᵐ a ∂ν.map (SqrtDiffusion.observedHistory (fun i ω => ((label ω,times i),state i ω)) n),
      let P := (SqrtDiffusion.observedHistoryKernel ν
        (fun i ω => ((label ω,times i),state i ω)) n) a
      let Q := K (a ⟨n,Finset.mem_Iic.mpr le_rfl⟩)
      P ≪ Q ∧ Integrable (fun b => ((P.rnDeriv Q b).toReal)^2) Q ∧
        Real.log (∫ b,((P.rnDeriv Q b).toReal)^2 ∂Q) ≤ ε := by
  let last : ((i : Finset.Iic n) → (H × ℝ) × E) → (H × ℝ) × E :=
    fun a => a ⟨n,Finset.mem_Iic.mpr le_rfl⟩
  have hm : Measurable last := measurable_pi_apply _
  have hb := condDistrib_coarsen_renyi_le ν
    (fun ω => (label ω,fun i : Fin (n+1) => state i.val ω))
    (fun ω => ((label ω,times (n+1)),state (n+1) ω))
    (retainedHistoryCoordinates times n)
    (hl.prodMk (Measurable.of_eval (fun i => hs i.val)))
    ((hl.prodMk measurable_const).prodMk (hs (n+1)))
    (measurable_retainedHistoryCoordinates times n) (K.comap last hm) ε hlocal
  simpa only [observedHistory_retained_eq,SqrtDiffusion.observedHistoryKernel,
    Kernel.comap_apply,last] using hb
end SqrtDiffusion.Simulation.OneCoin

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace SqrtDiffusion.Simulation.OneCoin
theorem finiteHistory_likelihoodSquare_le_on_range {X : ℕ → Type*}
    [∀ n, MeasurableSpace (X n)] [∀ n, MeasurableSpace.CountablyGenerated (X n)]
    (μ : Measure (Π i : Finset.Iic 0, X i)) [IsProbabilityMeasure μ]
    (κ η : (n : ℕ) → Kernel (Π i : Finset.Iic n, X i) (X (n+1)))
    [∀ n, IsMarkovKernel (κ n)] [∀ n, IsMarkovKernel (η n)]
    (C : ℕ → ℝ≥0∞) (n : ℕ)
    (hAC : ∀ i < n, ∀ᵐ a ∂finiteHistoryLaw μ κ i, κ i a ≪ η i a)
    (hlocal : ∀ i < n, ∀ᵐ a ∂finiteHistoryLaw μ κ i,
      (∫⁻ b, ((κ i a).rnDeriv (η i a) b)^2 ∂η i a) ≤ C i) :
    finiteHistoryLaw μ κ n ≪ finiteHistoryLaw μ η n ∧
    (∫⁻ a, ((finiteHistoryLaw μ κ n).rnDeriv (finiteHistoryLaw μ η n) a)^2
      ∂finiteHistoryLaw μ η n) ≤ ∏ i ∈ Finset.range n, C i := by
  induction n with
  | zero =>
    simp only [finiteHistoryLaw_zero,Finset.range_zero,Finset.prod_empty]
    refine ⟨Measure.AbsolutelyContinuous.rfl,?_⟩
    calc
      _ = ∫⁻ _ : (Π i : Finset.Iic 0, X i), (1:ℝ≥0∞) ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [μ.rnDeriv_self] with a ha
        simp only [ha,one_pow]
      _ ≤ 1 := by simp
  | succ n ih =>
    have ih := ih (fun i hi => hAC i (Nat.lt_trans hi (Nat.lt_succ_self n)))
      (fun i hi => hlocal i (Nat.lt_trans hi (Nat.lt_succ_self n)))
    let e := MeasurableEquiv.piSingleton (X := X) n
    let j := MeasurableEquiv.IicProdIoc (X := X) n.le_succ
    let : MeasurableSpace.CountablyGenerated (Π i : Finset.Ioc n (n+1), X i) :=
      e.symm.measurableEmbedding.comap_eq ▸ MeasurableSpace.CountablyGenerated.comap e.symm
    let : IsMarkovKernel ((κ n).map e) := Kernel.IsMarkovKernel.map _ e.measurable
    let : IsMarkovKernel ((η n).map e) := Kernel.IsMarkovKernel.map _ e.measurable
    have ha : ∀ᵐ a ∂finiteHistoryLaw μ κ n, ((κ n).map e) a ≪ ((η n).map e) a := by
      filter_upwards [hAC n (Nat.lt_succ_self n)] with a ha
      simp only [Kernel.map_apply _ e.measurable]
      exact e.measurableEmbedding.absolutelyContinuous_map ha
    have hl : ∀ᵐ a ∂finiteHistoryLaw μ κ n,
        (∫⁻ b, ((((κ n).map e) a).rnDeriv (((η n).map e) a) b)^2 ∂((η n).map e) a) ≤ C n := by
      filter_upwards [hlocal n (Nat.lt_succ_self n)] with a ha
      simp only [Kernel.map_apply _ e.measurable]
      rw [likelihoodSquare_map_eq (κ n a) (η n a) e e.measurableEmbedding]
      exact ha
    have hs := likelihoodSquare_compProd_le (finiteHistoryLaw μ κ n) (finiteHistoryLaw μ η n)
      ((κ n).map e) ((η n).map e) ih.1 ha (C n) hl
    rw [finiteHistoryLaw_succ,finiteHistoryLaw_succ]
    refine ⟨j.measurableEmbedding.absolutelyContinuous_map hs.1,?_⟩
    rw [likelihoodSquare_map_eq _ _ j j.measurableEmbedding]
    calc
      _ ≤ C n * (∏ i ∈ Finset.range n, C i) := hs.2.trans (by simpa only [mul_comm] using mul_le_mul_left ih.2 (C n))
      _ = ∏ i ∈ Finset.range (n+1), C i := by rw [Finset.prod_range_succ,mul_comm]

theorem finiteHistory_renyi_le_on_range {X : ℕ → Type*}
    [∀ n, MeasurableSpace (X n)] [∀ n, MeasurableSpace.CountablyGenerated (X n)]
    (μ : Measure (Π i : Finset.Iic 0, X i)) [IsProbabilityMeasure μ]
    (κ η : (n : ℕ) → Kernel (Π i : Finset.Iic n, X i) (X (n+1)))
    [∀ n, IsMarkovKernel (κ n)] [∀ n, IsMarkovKernel (η n)]
    (ε : ℕ → ℝ) (n : ℕ)
    (hlocal : ∀ i < n, ∀ᵐ a ∂finiteHistoryLaw μ κ i,
      κ i a ≪ η i a ∧
      Integrable (fun b => (((κ i a).rnDeriv (η i a) b).toReal)^2) (η i a) ∧
      Real.log (∫ b, (((κ i a).rnDeriv (η i a) b).toReal)^2 ∂η i a) ≤ ε i) :
    finiteHistoryLaw μ κ n ≪ finiteHistoryLaw μ η n ∧
    Integrable (fun a => (((finiteHistoryLaw μ κ n).rnDeriv (finiteHistoryLaw μ η n) a).toReal)^2)
      (finiteHistoryLaw μ η n) ∧
    Real.log (∫ a, (((finiteHistoryLaw μ κ n).rnDeriv (finiteHistoryLaw μ η n) a).toReal)^2
      ∂finiteHistoryLaw μ η n) ≤ ∑ i ∈ Finset.range n, ε i := by
  have h := finiteHistory_likelihoodSquare_le_on_range μ κ η (fun n => ENNReal.ofReal (Real.exp (ε n))) n
    (fun i hi => (hlocal i hi).mono fun _ ha => ha.1)
    (fun i hi => (hlocal i hi).mono fun a ha => likelihoodSquare_le_exp_of_renyi
      (κ i a) (η i a) ha.1 (ε i) ha.2.1 ha.2.2)
  have hp : (∏ i ∈ Finset.range n, ENNReal.ofReal (Real.exp (ε i))) =
      ENNReal.ofReal (Real.exp (∑ i ∈ Finset.range n, ε i)) := by
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos (ε i)).le),Real.exp_sum]
  exact ⟨h.1,likelihoodSquare_renyi_le _ _ h.1 _ (h.2.trans_eq hp)⟩

end SqrtDiffusion.Simulation.OneCoin

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
namespace SqrtDiffusion.Simulation.OneCoin
variable {H E Ω : Type*} [MeasurableSpace H] [MeasurableSpace E] [MeasurableSpace Ω]
    [StandardBorelSpace H] [Nonempty H] [StandardBorelSpace E] [Nonempty E]
/-- Compose the actual retained process using only its target-history local bounds
at the finitely many steps before the requested horizon. -/
theorem actualRetainedHistory_renyi_le
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (label : Ω → H) (state : ℕ → Ω → E) (times : ℕ → ℝ)
    (hl : Measurable label) (hs : ∀ i,Measurable (state i))
    (K : Kernel ((H × ℝ) × E) ((H × ℝ) × E)) [IsMarkovKernel K]
    (ε : ℕ → ℝ) (N : ℕ)
    (hlocal : ∀ n < N, ∀ᵐ a ∂ν.map (fun ω => (label ω,fun i : Fin (n+1) => state i.val ω)),
      let P := (condDistrib (fun ω => ((label ω,times (n+1)),state (n+1) ω))
        (fun ω => (label ω,fun i : Fin (n+1) => state i.val ω)) ν) a
      let Q := K ((a.1,times n),a.2 (Fin.last n))
      P ≪ Q ∧ Integrable (fun b => ((P.rnDeriv Q b).toReal)^2) Q ∧
        Real.log (∫ b,((P.rnDeriv Q b).toReal)^2 ∂Q) ≤ ε n) :
    let Y := fun (i : ℕ) (ω : Ω) => ((label ω,times i),state i ω)
    let P := ν.map (SqrtDiffusion.observedHistory Y N)
    let μ₀ := ν.map (SqrtDiffusion.observedHistory Y 0)
    let η := fun (n : ℕ) => K.comap
      (fun a : (i : Finset.Iic n) → (H × ℝ) × E => a ⟨n,Finset.mem_Iic.mpr le_rfl⟩)
      (measurable_pi_apply _)
    let Q := SqrtDiffusion.finiteHistoryLaw (X := fun _ => (H × ℝ) × E) μ₀ η N
    P ≪ Q ∧ Integrable (fun a => ((P.rnDeriv Q a).toReal)^2) Q ∧
      Real.log (∫ a,((P.rnDeriv Q a).toReal)^2 ∂Q) ≤ ∑ i ∈ Finset.range N,ε i := by
  let Y := fun (i : ℕ) (ω : Ω) => ((label ω,times i),state i ω)
  have hY : ∀ i,Measurable (Y i) := fun i => (hl.prodMk measurable_const).prodMk (hs i)
  let μ₀ := ν.map (SqrtDiffusion.observedHistory Y 0)
  let κ := SqrtDiffusion.observedHistoryKernel ν Y
  let η := fun (n : ℕ) => K.comap
    (fun a : (i : Finset.Iic n) → (H × ℝ) × E => a ⟨n,Finset.mem_Iic.mpr le_rfl⟩)
    (measurable_pi_apply _)
  let : IsProbabilityMeasure μ₀ := inferInstance
  have hb := finiteHistory_renyi_le_on_range (X := fun _ => (H × ℝ) × E) μ₀ κ η ε N (fun n hn => by
    have ha := observedHistory_retained_renyi_le ν label state times hl hs n K (ε n) (hlocal n hn)
    rw [SqrtDiffusion.map_observedHistory_eq_finiteHistoryLaw ν Y hY n] at ha
    exact ha)
  dsimp only [μ₀,κ] at hb
  rw [← SqrtDiffusion.map_observedHistory_eq_finiteHistoryLaw ν Y hY N] at hb
  exact hb
end SqrtDiffusion.Simulation.OneCoin

noncomputable section
namespace SqrtDiffusion.Algorithm.Execution.CorrectorV3
open MeasureTheory ProbabilityTheory Set ScoreProgram Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Diffusion.ProgressiveAverage
open SqrtDiffusion.Simulation.OneCoin
variable {d : ℕ} {H : Type*} [MeasurableSpace H] [StandardBorelSpace H] [Nonempty H]
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
variable (z m : H → EuclideanSpace ℝ (Fin d)) (stored : H → CorrectorStored J (Fin d))
variable (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
variable (heta : 0 < eta) (hh : 0 ≤ h) (hR : 0 ≤ R)
variable (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored)
variable (hscore : Measurable (Function.uncurry score))
variable (μ : Measure H) [IsProbabilityMeasure μ]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "horizon" => correctorClock_nonneg heta hh
local notation "Ω" => H × VectorPath 0 (correctorClock eta h) (Fin d)
local notation "Θ" => brownianCoefficient hJ s h eta R z m stored score
local notation "hprog" => isProgressive_brownianCoefficient hJ s h eta R z m stored score heta hh hz hm hp hscore
local notation "hK" => div_nonneg hR (Real.sqrt_nonneg (2 * eta))
local notation "hbound" => norm_brownianCoefficient_le hJ s h eta R z m stored score heta hR
local notation "Q" => auxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
local instance : IsProbabilityMeasure Q :=
  isProbabilityMeasure_auxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
/-- Law-side prescribed-grid instantiation, retaining the full label and all
observed states through the current cut. -/
theorem prescribedGridState_stepKernel_renyi_bound
    (C T p : ℝ) (hC : 128 ≤ C) (hT : 0 < T)
    (hTB : T ≤ correctorClock eta h) (hporder : 2 ≤ p)
    (n : ℕ) (hn : n < subdivisionCount C R eta T p) :
    let k := subdivisionCount C R eta T p
    let hk : 0 < k := by
      have H := SqrtDiffusion.Simulation.driftSubdivisionCount_pos C (R/eta) (eta*T) p
      exact_mod_cast H
    let cut := equalStepCut T (correctorClock eta h) k n hk hn.le hT.le hTB
    let t := equalStepFuture T (correctorClock eta h) k n hk hn hT.le hTB
    let times := equalStepPastTimes T (correctorClock eta h) k n hk hn.le hT.le hTB
    let obs := scaledPrefixSummary (H := H) (d := d) cut (Real.sqrt (2*eta)) times ∘ prefixObservation cut
    let endpoint := fun v : Ω => ((v.1,t.val),Real.sqrt (2*eta) • v.2 (prefixFutureTime cut t))
    let K := fun a : H × (Fin (n+1) → E) =>
      subdivisionStepKernel d (truncationDepth C p) (stateDrift hJ s h eta R z m stored score)
        eta (fun _ => t.val-cut.val) ((a.1,cut.val),a.2 (Fin.last n))
    ∀ᵐ a ∂(Q).map obs,
      (condDistrib endpoint obs Q) a ≪ K a ∧
      Integrable (fun y => ((((condDistrib endpoint obs Q) a).rnDeriv (K a) y).toReal)^2) (K a) ∧
      Real.log (∫ y, ((((condDistrib endpoint obs Q) a).rnDeriv (K a) y).toReal)^2 ∂K a) ≤
        8*((1/2:ℝ)^(truncationDepth C p))^2+8*(2:ℝ)^(-p-2) := by
  let k := subdivisionCount C R eta T p
  have hk : 0 < k := by
    have H := SqrtDiffusion.Simulation.driftSubdivisionCount_pos C (R/eta) (eta*T) p
    exact_mod_cast H
  let cut := equalStepCut T (correctorClock eta h) k n hk hn.le hT.le hTB
  let t := equalStepFuture T (correctorClock eta h) k n hk hn hT.le hTB
  let times := equalStepPastTimes T (correctorClock eta h) k n hk hn.le hT.le hTB
  have hgap : t.val-cut.val = T/(k:ℝ) := equalStepFuture_gap _ _ _ _ _ _ _ _
  have hg := subdivision_local_gates C R eta T p hC heta hT hporder
  have ht : cut.val < t.val := sub_pos.mp (by rw [hgap]; exact hg.1)
  exact finiteObservedState_stepKernel_renyi_bound hJ s h eta R z m stored score
    heta hh hR hz hm hp hscore μ cut times (Fin.last n) rfl t ht p hporder
    (by rw [hgap]; exact hg.2.1) (by rw [hgap]; exact hg.2.2) (truncationDepth C p)
end SqrtDiffusion.Algorithm.Execution.CorrectorV3

noncomputable section
namespace SqrtDiffusion.Algorithm.Execution.CorrectorV3
open MeasureTheory ProbabilityTheory Set ScoreProgram Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Diffusion.ProgressiveAverage
open SqrtDiffusion.Simulation.OneCoin
variable {d : ℕ} {H : Type*} [MeasurableSpace H] [StandardBorelSpace H] [Nonempty H]
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
variable (z m : H → EuclideanSpace ℝ (Fin d)) (stored : H → CorrectorStored J (Fin d))
variable (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
variable (heta : 0 < eta) (hh : 0 ≤ h) (hR : 0 ≤ R)
variable (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored)
variable (hscore : Measurable (Function.uncurry score))
variable (μ : Measure H) [IsProbabilityMeasure μ]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "horizon" => correctorClock_nonneg heta hh
local notation "Ω" => H × VectorPath 0 (correctorClock eta h) (Fin d)
local notation "Θ" => brownianCoefficient hJ s h eta R z m stored score
local notation "hprog" => isProgressive_brownianCoefficient hJ s h eta R z m stored score heta hh hz hm hp hscore
local notation "hK" => div_nonneg hR (Real.sqrt_nonneg (2 * eta))
local notation "hbound" => norm_brownianCoefficient_le hJ s h eta R z m stored score heta hR
local notation "Q" => auxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
local instance : IsProbabilityMeasure Q :=
  isProbabilityMeasure_auxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
theorem sourceGridState_stepKernel_renyi_bound
    (C T ε : ℝ) (hC : 512 ≤ C) (hT : 0 < T)
    (hTB : T ≤ correctorClock eta h) (hε : 0 < ε) (hεhi : ε < 1/4)
    (n : ℕ) (hn : n < subdivisionCount C R eta T (sourceMomentOrder C R eta T ε)) :
    let p := sourceMomentOrder C R eta T ε
    let k := subdivisionCount C R eta T p
    let hk : 0 < k := by
      have H := SqrtDiffusion.Simulation.driftSubdivisionCount_pos C (R/eta) (eta*T) p
      exact_mod_cast H
    let cut := equalStepCut T (correctorClock eta h) k n hk hn.le hT.le hTB
    let t := equalStepFuture T (correctorClock eta h) k n hk hn hT.le hTB
    let times := equalStepPastTimes T (correctorClock eta h) k n hk hn.le hT.le hTB
    let obs := scaledPrefixSummary (H := H) (d := d) cut (Real.sqrt (2*eta)) times ∘ prefixObservation cut
    let endpoint := fun v : Ω => ((v.1,t.val),Real.sqrt (2*eta) • v.2 (prefixFutureTime cut t))
    let K := fun a : H × (Fin (n+1) → E) =>
      subdivisionStepKernel d (truncationDepth C p) (stateDrift hJ s h eta R z m stored score)
        eta (fun _ => t.val-cut.val) ((a.1,cut.val),a.2 (Fin.last n))
    ∀ᵐ a ∂(Q).map obs,
      (condDistrib endpoint obs Q) a ≪ K a ∧
      Integrable (fun y => ((((condDistrib endpoint obs Q) a).rnDeriv (K a) y).toReal)^2) (K a) ∧
      Real.log (∫ y, ((((condDistrib endpoint obs Q) a).rnDeriv (K a) y).toReal)^2 ∂K a) ≤
        ε^2/(k:ℝ) := by
  let p := sourceMomentOrder C R eta T ε
  let k := subdivisionCount C R eta T p
  have hporder : 2 ≤ p := sourceMomentOrder_two_le C R eta T ε hC heta hT hε hεhi
  have hk : 0 < (k:ℝ) := SqrtDiffusion.Simulation.driftSubdivisionCount_pos _ _ _ _
  have hbudget := source_accumulated_error C R eta T ε hC heta hT hε hεhi
  have hlocal := prescribedGridState_stepKernel_renyi_bound hJ s h eta R z m stored score
    heta hh hR hz hm hp hscore μ C T p (by linarith) hT hTB hporder n hn
  filter_upwards [hlocal] with v hv
  refine ⟨hv.1,hv.2.1,hv.2.2.trans ?_⟩
  apply (le_div_iff₀ hk).mpr
  simpa only [mul_comm] using hbudget
end SqrtDiffusion.Algorithm.Execution.CorrectorV3

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
namespace SqrtDiffusion.Simulation.OneCoin
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
/-- Extend a finite grid by its terminal point so the process is genuinely indexed by all naturals. -/
def equalStepPathState {H : Type*} {d : ℕ} (σ T B : ℝ) (k : ℕ)
    (hk : 0 < k) (hT : 0 ≤ T) (hTB : T ≤ B) (n : ℕ)
    (v : H × VectorPath 0 B (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  σ • v.2 (equalStepCut T B k (min n k) hk (Nat.min_le_right _ _) hT hTB)
theorem measurable_equalStepPathState {H : Type*} [MeasurableSpace H] {d : ℕ}
    (σ T B : ℝ) (k : ℕ) (hk : 0 < k) (hT : 0 ≤ T) (hTB : T ≤ B) (n : ℕ) :
    Measurable (equalStepPathState (H := H) (d := d) σ T B k hk hT hTB n) :=
  ((ContinuousMap.measurable_eval _).comp measurable_snd).const_smul σ
theorem equalStepPathState_at {H : Type*} {d : ℕ}
    (σ T B : ℝ) (k : ℕ) (hk : 0 < k) (hT : 0 ≤ T) (hTB : T ≤ B)
    (n : ℕ) (hn : n ≤ k) (v : H × VectorPath 0 B (Fin d)) :
    equalStepPathState σ T B k hk hT hTB n v =
      σ • v.2 (equalStepCut T B k n hk hn hT hTB) := by
  simp only [equalStepPathState,Nat.min_eq_left hn]
theorem equalStep_summary_eq {H : Type*} [MeasurableSpace H] {d : ℕ}
    (σ T B : ℝ) (k n : ℕ) (hk : 0 < k) (hn : n ≤ k) (hT : 0 ≤ T) (hTB : T ≤ B) :
    scaledPrefixSummary (H := H) (d := d) (equalStepCut T B k n hk hn hT hTB) σ
      (equalStepPastTimes T B k n hk hn hT hTB) ∘ prefixObservation (equalStepCut T B k n hk hn hT hTB) =
    (fun v : H × VectorPath 0 B (Fin d) =>
      (v.1,fun i : Fin (n+1) => equalStepPathState σ T B k hk hT hTB i.val v)) := by
  funext v
  apply Prod.ext
  · rfl
  funext i
  change _ = equalStepPathState σ T B k hk hT hTB i.val v
  rw [equalStepPathState_at σ T B k hk hT hTB i.val
    ((Nat.le_of_lt_succ i.isLt).trans hn) v]
  rfl
theorem equalStep_endpoint_eq {H : Type*} {d : ℕ}
    (σ T B : ℝ) (k n : ℕ) (hk : 0 < k) (hn : n < k) (hT : 0 ≤ T) (hTB : T ≤ B) :
    (fun v : H × VectorPath 0 B (Fin d) =>
      ((v.1,(equalStepFuture T B k n hk hn hT hTB).val),
        σ • v.2 (prefixFutureTime (equalStepCut T B k n hk hn.le hT hTB)
          (equalStepFuture T B k n hk hn hT hTB)))) =
    (fun v => ((v.1,equalStepTime T k (n+1)),equalStepPathState σ T B k hk hT hTB (n+1) v)) := by
  funext v
  rw [equalStepPathState_at σ T B k hk hT hTB (n+1) hn v]
  rfl
theorem subdivisionStepKernel_isMarkov (d M : ℕ) {L : Type*} [MeasurableSpace L]
    (f : L → ℝ → E d → E d) (eta : ℝ) (δ : L → ℝ)
    (hf : Measurable (fun p : (L × ℝ) × E d => f p.1.1 p.1.2 p.2))
    (hδ : Measurable δ) : IsMarkovKernel (subdivisionStepKernel d M f eta δ) := by
  let : IsMarkovKernel (retainedParameterizedKernel d M f eta
      (fun p : SubdivisionState d L => p.1.1) (fun p => p.1.2)
      (fun p => δ p.1.1) Prod.snd) := retainedParameterizedKernel_isMarkov d M f eta
        (fun p : SubdivisionState d L => p.1.1) (fun p => p.1.2)
        (fun p => δ p.1.1) Prod.snd hf measurable_fst.fst measurable_fst.snd
        (hδ.comp measurable_fst.fst) measurable_snd
  exact Kernel.IsMarkovKernel.map _ (measurable_subdivisionStateUpdate d hδ)
end SqrtDiffusion.Simulation.OneCoin

noncomputable section
namespace SqrtDiffusion.Algorithm.Execution.CorrectorV3
open MeasureTheory ProbabilityTheory Set ScoreProgram Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Diffusion.ProgressiveAverage
open SqrtDiffusion.Simulation.OneCoin
variable {d : ℕ} {H : Type*} [MeasurableSpace H] [StandardBorelSpace H] [Nonempty H]
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
variable (z m : H → EuclideanSpace ℝ (Fin d)) (stored : H → CorrectorStored J (Fin d))
variable (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
variable (heta : 0 < eta) (hh : 0 ≤ h) (hR : 0 ≤ R)
variable (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored)
variable (hscore : Measurable (Function.uncurry score))
variable (μ : Measure H) [IsProbabilityMeasure μ]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "horizon" => correctorClock_nonneg heta hh
local notation "Ω" => H × VectorPath 0 (correctorClock eta h) (Fin d)
local notation "Θ" => brownianCoefficient hJ s h eta R z m stored score
local notation "hprog" => isProgressive_brownianCoefficient hJ s h eta R z m stored score heta hh hz hm hp hscore
local notation "hK" => div_nonneg hR (Real.sqrt_nonneg (2 * eta))
local notation "hbound" => norm_brownianCoefficient_le hJ s h eta R z m stored score heta hR
local notation "Q" => auxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
local instance : IsProbabilityMeasure Q :=
  isProbabilityMeasure_auxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
/-- The actual normalized bounded corrector retained grid law satisfies the full
prescribed error budget against its literal one-coin history law. -/
theorem sourceGridHistory_stepKernel_renyi_bound
    (C T ε : ℝ) (hC : 512 ≤ C) (hT : 0 < T)
    (hTB : T ≤ correctorClock eta h) (hε : 0 < ε) (hεhi : ε < 1/4) :
    let p := sourceMomentOrder C R eta T ε
    let k := subdivisionCount C R eta T p
    let hk : 0 < k := by
      have H := SqrtDiffusion.Simulation.driftSubdivisionCount_pos C (R/eta) (eta*T) p
      exact_mod_cast H
    let state := equalStepPathState (H := H) (d := d) (Real.sqrt (2*eta)) T
      (correctorClock eta h) k hk hT.le hTB
    let Y := fun n (v : Ω) => ((v.1,equalStepTime T k n),state n v)
    let P := (Q).map (SqrtDiffusion.observedHistory Y k)
    let μ₀ := (Q).map (SqrtDiffusion.observedHistory Y 0)
    let K := subdivisionStepKernel d (truncationDepth C p)
      (stateDrift hJ s h eta R z m stored score) eta (fun _ => T/(k:ℝ))
    let rows := fun (n : ℕ) => K.comap
      (fun a : (i : Finset.Iic n) → (H × ℝ) × E => a ⟨n,Finset.mem_Iic.mpr le_rfl⟩)
      (measurable_pi_apply _)
    let S := SqrtDiffusion.finiteHistoryLaw (X := fun _ => (H × ℝ) × E) μ₀ rows k
    P ≪ S ∧ Integrable (fun a => ((P.rnDeriv S a).toReal)^2) S ∧
      Real.log (∫ a,((P.rnDeriv S a).toReal)^2 ∂S) ≤ ε^2 := by
  let p := sourceMomentOrder C R eta T ε
  let k := subdivisionCount C R eta T p
  have hk : 0 < k := by
    have H := SqrtDiffusion.Simulation.driftSubdivisionCount_pos C (R/eta) (eta*T) p
    exact_mod_cast H
  let state := equalStepPathState (H := H) (d := d) (Real.sqrt (2*eta)) T
    (correctorClock eta h) k hk hT.le hTB
  let K := subdivisionStepKernel d (truncationDepth C p)
    (stateDrift hJ s h eta R z m stored score) eta (fun _ => T/(k:ℝ))
  let : IsMarkovKernel K := subdivisionStepKernel_isMarkov d (truncationDepth C p)
    _ eta _ (measurable_stateDrift hJ s h eta R z m stored score hz hm hp hscore) measurable_const
  have hb := actualRetainedHistory_renyi_le Q (Prod.fst : Ω → H) state (equalStepTime T k)
    measurable_fst (fun n => measurable_equalStepPathState _ _ _ _ _ _ _ n) K
    (fun _ => ε^2/(k:ℝ)) k (fun n hn => by
      have ha := sourceGridState_stepKernel_renyi_bound hJ s h eta R z m stored score
        heta hh hR hz hm hp hscore μ C T ε hC hT hTB hε hεhi n hn
      have hobs := equalStep_summary_eq (H := H) (d := d) (Real.sqrt (2*eta)) T
        (correctorClock eta h) k n hk hn.le hT.le hTB
      have hend := equalStep_endpoint_eq (H := H) (d := d) (Real.sqrt (2*eta)) T
        (correctorClock eta h) k n hk hn hT.le hTB
      dsimp only at ha
      rw [hobs,hend] at ha
      rw [equalStepFuture_gap T (correctorClock eta h) k n hk hn hT.le hTB] at ha
      exact ha)
  refine ⟨hb.1,hb.2.1,hb.2.2.trans ?_⟩
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hk0 : (k:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
  field_simp [hk0]
  norm_num
end SqrtDiffusion.Algorithm.Execution.CorrectorV3
