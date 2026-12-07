import SqrtDiffusion.Algorithm.V3GeneralRenyi
import SqrtDiffusion.Simulation.NestedOneCoinFiniteHistory

/-! # Bounded-drift sampler: order-two Renyi bound for an arbitrary bounded Borel drift -/
set_option linter.unusedSectionVars false
noncomputable section
namespace SqrtDiffusion.Algorithm.V3General
open MeasureTheory ProbabilityTheory Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Diffusion.ProgressiveAverage
variable {d : ℕ} {H : Type*} [MeasurableSpace H]
variable (eta Hc R : ℝ)
variable (D : H → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
variable (heta : 0 < eta) (hHc : 0 ≤ Hc) (hR : 0 ≤ R)
variable (hDm : Measurable (fun p : (H × ℝ) × EuclideanSpace ℝ (Fin d) => D p.1.1 p.1.2 p.2))
variable (hDb : ∀ l u x, ‖D l u x‖ ≤ R)
include heta hHc hR hDm hDb
variable (μ : Measure H) [IsProbabilityMeasure μ]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "horizon" => hHc
local notation "Ω" => H × VectorPath 0 (Hc) (Fin d)
local notation "Θ" => brownianCoefficient eta Hc D
local notation "hprog" => isProgressive_brownianCoefficient eta Hc D hHc hDm
local notation "hK" => div_nonneg hR (Real.sqrt_nonneg (2 * eta))
local notation "hbound" => norm_brownianCoefficient_le eta Hc R D hDb
local notation "Q" => genTilt eta Hc R D hHc hR hDm hDb μ
local instance : IsProbabilityMeasure Q :=
  isProbabilityMeasure_genTilt eta Hc R D hHc hR hDm hDb μ
theorem genTilt_label_law : (Q).map (Prod.fst : Ω → H) = μ := by
  have hj := noisePath_joint_label_law eta Hc R D hHc hR hDm hDb μ
  have hw : Measurable (noisePath eta Hc R D hHc hR hDm hDb) :=
    measurable_brownianCompensatedPath horizon Θ hprog hK hbound 1
  have hf := congrArg (Measure.map (Prod.fst : Ω → H)) hj
  rw [Measure.map_map measurable_fst (measurable_fst.prodMk hw)] at hf
  simpa only [Function.comp_def,Measure.map_fst_prod,measure_univ,one_smul] using hf
/-- The actual initial retained state has precisely the executable label/zero initialization. -/
theorem genTilt_initial_state_law :
    (Q).map (fun v : Ω => ((v.1,(0:ℝ)),
      Real.sqrt (2*eta) • v.2 ⟨0,le_rfl,horizon⟩)) =
      μ.map (fun label => ((label,(0:ℝ)),(0:E))) := by
  have hz0 := brownianBaseline_initial_ae eta Hc R D hHc hR hDm hDb μ
  have he : (fun v : Ω => ((v.1,(0:ℝ)),Real.sqrt (2*eta) • v.2 ⟨0,le_rfl,horizon⟩)) =ᵐ[Q]
      (fun v => ((v.1,(0:ℝ)),(0:E))) := by
    filter_upwards [hz0] with v hv
    change Real.sqrt (2*eta) • v.2 ⟨0,le_rfl,horizon⟩ = 0 at hv
    rw [hv]
  rw [Measure.map_congr he]
  have hm0 : Measurable (fun label : H => ((label,(0:ℝ)),(0:E))) :=
    (measurable_id.prodMk measurable_const).prodMk measurable_const
  rw [show (fun v : Ω => ((v.1,(0:ℝ)),(0:E))) =
    (fun label : H => ((label,(0:ℝ)),(0:E))) ∘ Prod.fst from rfl,
    ← Measure.map_map hm0 measurable_fst,genTilt_label_law eta Hc R D heta hHc hR hDm hDb μ]
end SqrtDiffusion.Algorithm.V3General
noncomputable section
namespace SqrtDiffusion.Algorithm.V3General
open MeasureTheory ProbabilityTheory Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Diffusion.ProgressiveAverage
variable {d : ℕ} {H : Type*} [MeasurableSpace H]
variable (eta Hc R : ℝ)
variable (D : H → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
variable (heta : 0 < eta) (hHc : 0 ≤ Hc) (hR : 0 ≤ R)
variable (hDm : Measurable (fun p : (H × ℝ) × EuclideanSpace ℝ (Fin d) => D p.1.1 p.1.2 p.2))
variable (hDb : ∀ l u x, ‖D l u x‖ ≤ R)
include heta hHc hR hDm hDb
variable (μ : Measure H) [IsProbabilityMeasure μ]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "horizon" => hHc
local notation "Ω" => H × VectorPath 0 (Hc) (Fin d)
local notation "Θ" => brownianCoefficient eta Hc D
local notation "hprog" => isProgressive_brownianCoefficient eta Hc D hHc hDm
local notation "hK" => div_nonneg hR (Real.sqrt_nonneg (2 * eta))
local notation "hbound" => norm_brownianCoefficient_le eta Hc R D hDb
local notation "Q" => genTilt eta Hc R D hHc hR hDm hDb μ
local instance : IsProbabilityMeasure Q :=
  isProbabilityMeasure_genTilt eta Hc R D hHc hR hDm hDb μ
open SqrtDiffusion.Simulation.OneCoin
theorem genTilt_grid_initial_history_law
    (T : ℝ) (k : ℕ) (hk : 0 < k) (hT : 0 ≤ T) (hTB : T ≤ Hc) :
    (Q).map (SqrtDiffusion.observedHistory
      (fun n (v : Ω) => ((v.1,equalStepTime T k n),
        equalStepPathState (Real.sqrt (2*eta)) T (Hc) k hk hT hTB n v)) 0) =
    μ.map (fun label => (fun _ : Finset.Iic 0 => ((label,(0:ℝ)),(0:E)))) := by
  rw [SqrtDiffusion.map_observedHistory_zero _ _
    ((measurable_fst.prodMk measurable_const).prodMk
      (measurable_equalStepPathState _ _ _ _ _ _ _ 0))]
  have he : (Q).map (fun v : Ω => ((v.1,equalStepTime T k 0),
      equalStepPathState (Real.sqrt (2*eta)) T (Hc) k hk hT hTB 0 v)) =
      μ.map (fun label => ((label,(0:ℝ)),(0:E))) := by
    simpa only [equalStepPathState,equalStepCut,equalStepTime,Nat.zero_min,Nat.cast_zero,zero_mul] using
      genTilt_initial_state_law eta Hc R D heta hHc hR hDm hDb μ
  rw [he]
  have hm0 : Measurable (fun label : H => ((label,(0:ℝ)),(0:E))) :=
    (measurable_id.prodMk measurable_const).prodMk measurable_const
  have hm1 : Measurable (fun x : (H × ℝ) × E => (fun _ : Finset.Iic 0 => x)) :=
    Measurable.of_eval (fun _ => measurable_id)
  rw [Measure.map_map hm1 hm0]
  rfl
end SqrtDiffusion.Algorithm.V3General
noncomputable section
namespace SqrtDiffusion.Algorithm.V3General
open MeasureTheory ProbabilityTheory Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Diffusion.ProgressiveAverage
open SqrtDiffusion.Simulation.OneCoin
variable {d : ℕ} {H : Type*} [MeasurableSpace H] [StandardBorelSpace H] [Nonempty H]
variable (eta Hc R : ℝ)
variable (D : H → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
variable (heta : 0 < eta) (hHc : 0 ≤ Hc) (hR : 0 ≤ R)
variable (hDm : Measurable (fun p : (H × ℝ) × EuclideanSpace ℝ (Fin d) => D p.1.1 p.1.2 p.2))
variable (hDb : ∀ l u x, ‖D l u x‖ ≤ R)
include heta hHc hR hDm hDb
variable (μ : Measure H) [IsProbabilityMeasure μ]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "horizon" => hHc
local notation "Ω" => H × VectorPath 0 (Hc) (Fin d)
local notation "Θ" => brownianCoefficient eta Hc D
local notation "hprog" => isProgressive_brownianCoefficient eta Hc D hHc hDm
local notation "hK" => div_nonneg hR (Real.sqrt_nonneg (2 * eta))
local notation "hbound" => norm_brownianCoefficient_le eta Hc R D hDb
local notation "Q" => genTilt eta Hc R D hHc hR hDm hDb μ
local instance : IsProbabilityMeasure Q :=
  isProbabilityMeasure_genTilt eta Hc R D hHc hR hDm hDb μ
theorem sourceGridHistory_initialized_renyi_bound
    (C T ε : ℝ) (hC : 512 ≤ C) (hT : 0 < T)
    (hTB : T ≤ Hc) (hε : 0 < ε) (hεhi : ε < 1/4) :
    let p := sourceMomentOrder C R eta T ε
    let k := subdivisionCount C R eta T p
    let hk : 0 < k := by
      have H := SqrtDiffusion.Simulation.driftSubdivisionCount_pos C (R/eta) (eta*T) p
      exact_mod_cast H
    let state := equalStepPathState (H := H) (d := d) (Real.sqrt (2*eta)) T
      (Hc) k hk hT.le hTB
    let Y := fun n (v : Ω) => ((v.1,equalStepTime T k n),state n v)
    let P := (Q).map (SqrtDiffusion.observedHistory Y k)
    let μ₀ := μ.map (fun label => (fun _ : Finset.Iic 0 => ((label,(0:ℝ)),(0:E))))
    let K := subdivisionStepKernel d (truncationDepth C p)
      (D) eta (fun _ => T/(k:ℝ))
    let rows := fun (n : ℕ) => K.comap
      (fun a : (i : Finset.Iic n) → (H × ℝ) × E => a ⟨n,Finset.mem_Iic.mpr le_rfl⟩)
      (measurable_pi_apply _)
    let S := SqrtDiffusion.finiteHistoryLaw (X := fun _ => (H × ℝ) × E) μ₀ rows k
    P ≪ S ∧ Integrable (fun a => ((P.rnDeriv S a).toReal)^2) S ∧
      Real.log (∫ a,((P.rnDeriv S a).toReal)^2 ∂S) ≤ ε^2 := by
  have hb := sourceGridHistory_stepKernel_renyi_bound eta Hc R D heta hHc hR hDm hDb μ C T ε hC hT hTB hε hεhi
  dsimp only at hb ⊢
  have hk : 0 < subdivisionCount C R eta T (sourceMomentOrder C R eta T ε) := by
    have H := SqrtDiffusion.Simulation.driftSubdivisionCount_pos C (R/eta) (eta*T)
      (sourceMomentOrder C R eta T ε)
    exact_mod_cast H
  have hi := genTilt_grid_initial_history_law eta Hc R D heta hHc hR hDm hDb μ T (subdivisionCount C R eta T (sourceMomentOrder C R eta T ε)) hk hT.le hTB
  rw [hi] at hb
  exact hb
end SqrtDiffusion.Algorithm.V3General
noncomputable section
namespace SqrtDiffusion.Algorithm.V3General
open MeasureTheory ProbabilityTheory Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Diffusion.ProgressiveAverage
open SqrtDiffusion.Simulation.OneCoin
variable {d : ℕ} {H : Type*} [MeasurableSpace H] [StandardBorelSpace H] [Nonempty H]
variable (eta Hc R : ℝ)
variable (D : H → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
variable (heta : 0 < eta) (hHc : 0 ≤ Hc) (hR : 0 ≤ R)
variable (hDm : Measurable (fun p : (H × ℝ) × EuclideanSpace ℝ (Fin d) => D p.1.1 p.1.2 p.2))
variable (hDb : ∀ l u x, ‖D l u x‖ ≤ R)
include heta hHc hR hDm hDb
variable (μ : Measure H) [IsProbabilityMeasure μ]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "horizon" => hHc
local notation "Ω" => H × VectorPath 0 (Hc) (Fin d)
local notation "Θ" => brownianCoefficient eta Hc D
local notation "hprog" => isProgressive_brownianCoefficient eta Hc D hHc hDm
local notation "hK" => div_nonneg hR (Real.sqrt_nonneg (2 * eta))
local notation "hbound" => norm_brownianCoefficient_le eta Hc R D hDb
local notation "Q" => genTilt eta Hc R D hHc hR hDm hDb μ
local instance : IsProbabilityMeasure Q :=
  isProbabilityMeasure_genTilt eta Hc R D hHc hR hDm hDb μ
theorem sourceGridEndpoint_referenceHistory_bound
    (C T ε : ℝ) (hC : 512 ≤ C) (hT : 0 < T)
    (hTB : T ≤ Hc) (hε : 0 < ε) (hεhi : ε < 1/4) :
    let p := sourceMomentOrder C R eta T ε
    let k := subdivisionCount C R eta T p
    let P := (Q).map (fun v : Ω => ((v.1,T),Real.sqrt (2*eta) • v.2 ⟨T,hT.le,hTB⟩))
    let μ₀ := μ.map (fun label => (fun _ : Finset.Iic 0 => ((label,(0:ℝ)),(0:E))))
    let K := subdivisionStepKernel d (truncationDepth C p)
      (D) eta (fun _ => T/(k:ℝ))
    let : IsMarkovKernel K := subdivisionStepKernel_isMarkov d (truncationDepth C p)
      _ eta _ (hDm) measurable_const
    let rows := fun (n : ℕ) => K.comap
      (fun a : (i : Finset.Iic n) → (H × ℝ) × E => a ⟨n,Finset.mem_Iic.mpr le_rfl⟩)
      (measurable_pi_apply _)
    let S := (SqrtDiffusion.finiteHistoryLaw (X := fun _ => (H × ℝ) × E) μ₀ rows k).map
      (fun a : (i : Finset.Iic k) → (H × ℝ) × E => a ⟨k,Finset.mem_Iic.mpr le_rfl⟩)
    P ≪ S ∧ Integrable (fun a => ((P.rnDeriv S a).toReal)^2) S ∧
      Real.log (∫ a,((P.rnDeriv S a).toReal)^2 ∂S) ≤ ε^2 ∧
      totalVariationDistance P S ≤ ε := by
  let p := sourceMomentOrder C R eta T ε
  let k := subdivisionCount C R eta T p
  have hk : 0 < k := by
    have H := SqrtDiffusion.Simulation.driftSubdivisionCount_pos C (R/eta) (eta*T) p
    exact_mod_cast H
  let state := equalStepPathState (H := H) (d := d) (Real.sqrt (2*eta)) T
    (Hc) k hk hT.le hTB
  let Y := fun n (v : Ω) => ((v.1,equalStepTime T k n),state n v)
  have hY : ∀ n,Measurable (Y n) := fun n =>
    (measurable_fst.prodMk measurable_const).prodMk
      (measurable_equalStepPathState _ _ _ _ _ _ _ n)
  let P := (Q).map (SqrtDiffusion.observedHistory Y k)
  let μ₀ := μ.map (fun label => (fun _ : Finset.Iic 0 => ((label,(0:ℝ)),(0:E))))
  let K := subdivisionStepKernel d (truncationDepth C p)
    (D) eta (fun _ => T/(k:ℝ))
  let : IsMarkovKernel K := subdivisionStepKernel_isMarkov d (truncationDepth C p)
    _ eta _ (hDm) measurable_const
  let rows := fun (n : ℕ) => K.comap
    (fun a : (i : Finset.Iic n) → (H × ℝ) × E => a ⟨n,Finset.mem_Iic.mpr le_rfl⟩)
    (measurable_pi_apply _)
  let S := SqrtDiffusion.finiteHistoryLaw (X := fun _ => (H × ℝ) × E) μ₀ rows k
  let last := fun a : (i : Finset.Iic k) → (H × ℝ) × E => a ⟨k,Finset.mem_Iic.mpr le_rfl⟩
  have hb := sourceGridHistory_initialized_renyi_bound eta Hc R D heta hHc hR hDm hDb μ C T ε hC hT hTB hε hεhi
  change P ≪ S ∧ Integrable (fun a => ((P.rnDeriv S a).toReal)^2) S ∧
    Real.log (∫ a,((P.rnDeriv S a).toReal)^2 ∂S) ≤ ε^2 at hb
  have hm := renyi_map_le P S hb.1 last (measurable_pi_apply _) hb.2.1
  have ht : P.map last = (Q).map (fun v : Ω => ((v.1,T),Real.sqrt (2*eta) • v.2 ⟨T,hT.le,hTB⟩)) := by
    rw [show P.map last = (Q).map (Y k) from map_observedHistory_last Q Y hY k]
    congr 1
    funext v
    exact equalStepPathState_terminal _ _ _ _ _ _ _ v
  rw [ht] at hm
  have hlog := hm.2.2.trans hb.2.2
  exact ⟨hm.1,hm.2.1,hlog,totalVariation_le_of_renyi_sq _ _ hm.1 ε hε hεhi hm.2.1 hlog⟩
end SqrtDiffusion.Algorithm.V3General
noncomputable section
namespace SqrtDiffusion.Algorithm.V3General
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.Execution.ScoreProgram
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Simulation.OneCoin
variable {d : ℕ} {H : Type*} [MeasurableSpace H] [StandardBorelSpace H] [Nonempty H]
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem renyi_conclusion_congr {Ω : Type*} [MeasurableSpace Ω] (P S S' : Measure Ω)
    [hP : IsProbabilityMeasure P] (hS : IsProbabilityMeasure S) (hS' : IsProbabilityMeasure S')
    (ε : ℝ) (h : S = S')
    (hb : P ≪ S ∧ Integrable (fun a => ((P.rnDeriv S a).toReal)^2) S ∧
      Real.log (∫ a,((P.rnDeriv S a).toReal)^2 ∂S) ≤ ε^2 ∧
      @totalVariationDistance Ω _ P S hP hS ≤ ε) :
    P ≪ S' ∧ Integrable (fun a => ((P.rnDeriv S' a).toReal)^2) S' ∧
      Real.log (∫ a,((P.rnDeriv S' a).toReal)^2 ∂S') ≤ ε^2 ∧
      @totalVariationDistance Ω _ P S' hP hS' ≤ ε := by
  subst h
  exact hb

omit [StandardBorelSpace H] in
theorem bound_nonneg {β : ℝ} (D : H → ℝ → E → E)
    (hDb : ∀ l u x, ‖D l u x‖ ≤ β) : 0 ≤ β :=
  (norm_nonneg _).trans (hDb (Classical.arbitrary H) 0 0)

/-- Order-two Renyi and total-variation bound between the Girsanov tilt of an arbitrary
bounded Borel drift `D` (the law of the label and of `√(2 eta) W_T`, where `√(2 eta) W`
is the weak solution of `dX = D(label,t,X) dt + √(2 eta) dB`) and the law of the label and
the endpoint of the literal one-coin subdivision sampler. -/
theorem bounded_drift_general_renyi (eta Hc β : ℝ) (D : H → ℝ → E → E)
    (hDm : Measurable (fun p : (H × ℝ) × E => D p.1.1 p.1.2 p.2))
    (hDb : ∀ l u x, ‖D l u x‖ ≤ β) (heta : 0 < eta) (hHc : 0 ≤ Hc)
    (μ : Measure H) [IsProbabilityMeasure μ]
    (C T ε : ℝ) (hC : 512 ≤ C) (hT : 0 < T) (hTB : T ≤ Hc) (hε : 0 < ε) (hεhi : ε < 1/4) :
    let p := sourceMomentOrder C β eta T ε
    let k := subdivisionCount C β eta T p
    let M := truncationDepth C p
    let : IsProbabilityMeasure (genTilt eta Hc β D hHc (bound_nonneg D hDb) hDm hDb μ) :=
      isProbabilityMeasure_genTilt eta Hc β D hHc (bound_nonneg D hDb) hDm hDb μ
    let : IsProbabilityMeasure (subdivisionSeedLaw d M k) := by
      unfold subdivisionSeedLaw; infer_instance
    let P := (genTilt eta Hc β D hHc (bound_nonneg D hDb) hDm hDb μ).map
      (fun v : H × VectorPath 0 Hc (Fin d) => ((v.1,T),Real.sqrt (2*eta) • v.2 ⟨T,hT.le,hTB⟩))
    let S := (μ.prod (subdivisionSeedLaw d M k)).map (fun z =>
      ((z.1,T),(subdivisionEndpoint d M k D eta (fun _ : H => T/(k:ℝ))
        (subdivisionInitialState d (fun _ : H => (0:ℝ)) (fun _ : H => (0:E)) z.1) z.2).2))
    P ≪ S ∧ Integrable (fun a => ((P.rnDeriv S a).toReal)^2) S ∧
      Real.log (∫ a,((P.rnDeriv S a).toReal)^2 ∂S) ≤ ε^2 ∧
      totalVariationDistance P S ≤ ε := by
  have := isProbabilityMeasure_genTilt eta Hc β D hHc (bound_nonneg D hDb) hDm hDb μ
  have : IsProbabilityMeasure (subdivisionSeedLaw d (truncationDepth C (sourceMomentOrder C β eta T ε))
      (subdivisionCount C β eta T (sourceMomentOrder C β eta T ε))) := by
    unfold subdivisionSeedLaw; infer_instance
  have hb := sourceGridEndpoint_referenceHistory_bound eta Hc β D heta hHc (bound_nonneg D hDb) hDm hDb μ
    C T ε hC hT hTB hε hεhi
  have hk : 0 < subdivisionCount C β eta T (sourceMomentOrder C β eta T ε) := by
    have H := SqrtDiffusion.Simulation.driftSubdivisionCount_pos C (β/eta) (eta*T)
      (sourceMomentOrder C β eta T ε)
    exact_mod_cast H
  have hk0 : ((subdivisionCount C β eta T (sourceMomentOrder C β eta T ε) : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt hk
  have hs := subdivisionHistoryLaw_map_last d (truncationDepth C (sourceMomentOrder C β eta T ε)) D eta
    (fun _ : H => T/((subdivisionCount C β eta T (sourceMomentOrder C β eta T ε) : ℕ) : ℝ))
    hDm measurable_const μ (fun _ => 0) (fun _ => 0) measurable_const measurable_const
    (subdivisionCount C β eta T (sourceMomentOrder C β eta T ε))
  have hinit : (μ.map (subdivisionInitialState d (fun _ : H => (0 : ℝ)) (fun _ => (0 : E)))).map
      SqrtDiffusion.FiniteHistoryTerminal.initialHistory =
      μ.map (fun label => (fun _ : Finset.Iic 0 => ((label,(0:ℝ)),(0:E)))) := by
    have hi : Measurable (subdivisionInitialState d (fun _ : H => (0 : ℝ)) (fun _ => (0 : E))) :=
      (measurable_id.prodMk measurable_const).prodMk measurable_const
    rw [Measure.map_map SqrtDiffusion.FiniteHistoryTerminal.measurable_initialHistory hi]
    rfl
  rw [subdivisionHistoryLaw, hinit] at hs
  have hfun : (fun z : H × (Fin (subdivisionCount C β eta T (sourceMomentOrder C β eta T ε)) →
        Seed d (truncationDepth C (sourceMomentOrder C β eta T ε))) =>
      ((z.1,T),(subdivisionEndpoint d (truncationDepth C (sourceMomentOrder C β eta T ε))
        (subdivisionCount C β eta T (sourceMomentOrder C β eta T ε)) D eta
        (fun _ : H => T/((subdivisionCount C β eta T (sourceMomentOrder C β eta T ε) : ℕ) : ℝ))
        (subdivisionInitialState d (fun _ : H => (0:ℝ)) (fun _ : H => (0:E)) z.1) z.2).2)) =
      (fun z => subdivisionEndpoint d (truncationDepth C (sourceMomentOrder C β eta T ε))
        (subdivisionCount C β eta T (sourceMomentOrder C β eta T ε)) D eta
        (fun _ : H => T/((subdivisionCount C β eta T (sourceMomentOrder C β eta T ε) : ℕ) : ℝ))
        (subdivisionInitialState d (fun _ : H => (0:ℝ)) (fun _ : H => (0:E)) z.1) z.2) := by
    funext z
    simp only [subdivisionEndpoint, subdivisionInitialState]
    congr 2
    field_simp
    ring
  unfold SqrtDiffusion.FiniteHistoryTerminal.historyKernel SqrtDiffusion.FiniteHistoryTerminal.last at hs
  dsimp only at hb ⊢
  have hS0 : IsProbabilityMeasure (Measure.map (fun a => a ⟨subdivisionCount C β eta T (sourceMomentOrder C β eta T ε), Finset.mem_Iic.mpr le_rfl⟩)
      (SqrtDiffusion.finiteHistoryLaw (X := fun _ => (H × ℝ) × E)
        (μ.map (fun label => (fun _ : Finset.Iic 0 => ((label,(0:ℝ)),(0:E)))))
        (fun n => (subdivisionStepKernel d (truncationDepth C (sourceMomentOrder C β eta T ε)) D eta
          (fun _ => T/((subdivisionCount C β eta T (sourceMomentOrder C β eta T ε) : ℕ) : ℝ))).comap
            (fun a : (i : Finset.Iic n) → (H × ℝ) × E => a ⟨n,Finset.mem_Iic.mpr le_rfl⟩)
            (measurable_pi_apply _))
        (subdivisionCount C β eta T (sourceMomentOrder C β eta T ε)))) := by
    rw [hs]; infer_instance
  exact renyi_conclusion_congr _ _ _ hS0 inferInstance ε (by rw [hfun, ← hs]) hb

omit [StandardBorelSpace H] [Nonempty H] in
theorem measurable_oracleSubdivisionOutput (eta : ℝ) (score : ℝ → E → E)
    (drift : H → ℝ → E → ScoreProgram (Fin d) E)
    (hDm : Measurable (fun p : (H × ℝ) × E => (run score (drift p.1.1 p.1.2 p.2)).1))
    (M k : ℕ) (T : ℝ) :
    Measurable (fun v : H × (Fin k → Seed d M) =>
      ((v.1,T),(run score (executeSubdivisionOracle d M k (drift v.1) eta (T/(k:ℝ)) 0 0 v.2)).1.1)) := by
  have hi : Measurable (fun v : H × (Fin k → Seed d M) => (((v.1,(0:ℝ)),(0:E)),v.2)) :=
    (((measurable_fst.prodMk measurable_const).prodMk measurable_const).prodMk measurable_snd)
  have he := (measurable_subdivisionEndpoint d M k
    (fun label u y => (run score (drift label u y)).1) eta (fun _ : H => T/(k:ℝ))
    hDm measurable_const).comp hi
  apply (measurable_fst.prodMk measurable_const).prodMk
  convert he.snd using 1
  funext v
  rw [run_executeSubdivisionOracle]
  rfl

/-- The same bound for the actual typed oracle run of a program drift `drift` against an
arbitrary score oracle `score`; the drift field is `D l u y = (run score (drift l u y)).1`. -/
theorem bounded_drift_general_renyi_oracle (eta Hc β : ℝ) (score : ℝ → E → E)
    (drift : H → ℝ → E → ScoreProgram (Fin d) E)
    (hDm : Measurable (fun p : (H × ℝ) × E => (run score (drift p.1.1 p.1.2 p.2)).1))
    (hDb : ∀ l u x, ‖(run score (drift l u x)).1‖ ≤ β)
    (heta : 0 < eta) (hHc : 0 ≤ Hc)
    (μ : Measure H) [IsProbabilityMeasure μ]
    (C T ε : ℝ) (hC : 512 ≤ C) (hT : 0 < T) (hTB : T ≤ Hc) (hε : 0 < ε) (hεhi : ε < 1/4) :
    let p := sourceMomentOrder C β eta T ε
    let k := subdivisionCount C β eta T p
    let M := truncationDepth C p
    let : IsProbabilityMeasure (genTilt eta Hc β (fun l u y => (run score (drift l u y)).1)
      hHc (bound_nonneg (fun l u y => (run score (drift l u y)).1) hDb) hDm hDb μ) := isProbabilityMeasure_genTilt eta Hc β _ hHc (bound_nonneg (fun l u y => (run score (drift l u y)).1) hDb) hDm hDb μ
    let : IsProbabilityMeasure (subdivisionSeedLaw d M k) := by
      unfold subdivisionSeedLaw; infer_instance
    let P := (genTilt eta Hc β (fun l u y => (run score (drift l u y)).1)
      hHc (bound_nonneg (fun l u y => (run score (drift l u y)).1) hDb) hDm hDb μ).map
      (fun v : H × VectorPath 0 Hc (Fin d) => ((v.1,T),Real.sqrt (2*eta) • v.2 ⟨T,hT.le,hTB⟩))
    let S := (μ.prod (subdivisionSeedLaw d M k)).map (fun v =>
      ((v.1,T),(run score (executeSubdivisionOracle d M k (drift v.1) eta (T/(k:ℝ)) 0 0 v.2)).1.1))
    let : IsProbabilityMeasure S := (Measure.isProbabilityMeasure_map_iff
      (measurable_oracleSubdivisionOutput eta score drift hDm M k T).aemeasurable).mpr inferInstance
    P ≪ S ∧ Integrable (fun a => ((P.rnDeriv S a).toReal)^2) S ∧
      Real.log (∫ a,((P.rnDeriv S a).toReal)^2 ∂S) ≤ ε^2 ∧
      totalVariationDistance P S ≤ ε := by
  have hG1 := bounded_drift_general_renyi eta Hc β (fun l u y => (run score (drift l u y)).1)
    hDm hDb heta hHc μ C T ε hC hT hTB hε hεhi
  have hinst := isProbabilityMeasure_genTilt eta Hc β (fun l u y => (run score (drift l u y)).1)
    hHc (bound_nonneg (fun l u y => (run score (drift l u y)).1) hDb) hDm hDb μ
  have hseed : IsProbabilityMeasure (subdivisionSeedLaw d
      (truncationDepth C (sourceMomentOrder C β eta T ε))
      (subdivisionCount C β eta T (sourceMomentOrder C β eta T ε))) := by
    unfold subdivisionSeedLaw; infer_instance
  have hSo := (Measure.isProbabilityMeasure_map_iff
      (measurable_oracleSubdivisionOutput eta score drift hDm
        (truncationDepth C (sourceMomentOrder C β eta T ε))
        (subdivisionCount C β eta T (sourceMomentOrder C β eta T ε)) T).aemeasurable).mpr
      (inferInstance : IsProbabilityMeasure (μ.prod (subdivisionSeedLaw d
        (truncationDepth C (sourceMomentOrder C β eta T ε))
        (subdivisionCount C β eta T (sourceMomentOrder C β eta T ε)))))
  have hSg := (Measure.isProbabilityMeasure_map_iff
      (show AEMeasurable _ (μ.prod (subdivisionSeedLaw d
        (truncationDepth C (sourceMomentOrder C β eta T ε))
        (subdivisionCount C β eta T (sourceMomentOrder C β eta T ε)))) from
        (measurable_oracleSubdivisionOutput eta score drift hDm
        (truncationDepth C (sourceMomentOrder C β eta T ε))
        (subdivisionCount C β eta T (sourceMomentOrder C β eta T ε)) T).aemeasurable)).mpr inferInstance
  dsimp only at hG1 ⊢
  refine renyi_conclusion_congr _ _ _ inferInstance hSo ε ?_ hG1
  congr 1
  funext v
  simp only [subdivisionEndpoint, subdivisionInitialState]
  rw [run_executeSubdivisionOracle]

/-- Weak-solution facts for the tilt of a bounded Borel drift: the tilt is a probability
measure equivalent to the Wiener reference, the compensated driver is a Brownian motion
independent of the label, and `√(2 eta) W` solves
`dX = D(label,t,X) dt + √(2 eta) dB` pathwise, with `B` the compensated driver;
it starts at zero almost surely. -/
theorem genTilt_weak_solution (eta Hc R : ℝ) (D : H → ℝ → E → E)
    (hDm : Measurable (fun p : (H × ℝ) × E => D p.1.1 p.1.2 p.2))
    (hDb : ∀ l u x, ‖D l u x‖ ≤ R) (hR : 0 ≤ R) (heta : 0 < eta) (hHc : 0 ≤ Hc)
    (μ : Measure H) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (genTilt eta Hc R D hHc hR hDm hDb μ) ∧
    ((genTilt eta Hc R D hHc hR hDm hDb μ ≪ μ.prod (vectorPathLaw hHc (Fin d))) ∧
      (μ.prod (vectorPathLaw hHc (Fin d)) ≪ genTilt eta Hc R D hHc hR hDm hDb μ)) ∧
    (genTilt eta Hc R D hHc hR hDm hDb μ).map
      (fun ω => (ω.1, noisePath eta Hc R D hHc hR hDm hDb ω)) =
      μ.prod (vectorPathLaw hHc (Fin d)) ∧
    (∀ ω : H × VectorPath 0 Hc (Fin d), ∀ t : Icc 0 Hc,
      genBaseline eta Hc t ω - genBaseline eta Hc ⟨0, le_rfl, hHc⟩ ω =
        Real.sqrt (2 * eta) • (noisePath eta Hc R D hHc hR hDm hDb ω t -
          noisePath eta Hc R D hHc hR hDm hDb ω ⟨0, le_rfl, hHc⟩) +
        ∫ u in Icc 0 t.val, D ω.1 u (brownianScaledExtendedValue hHc (Real.sqrt (2 * eta)) u ω)) ∧
    (∀ᵐ ω ∂genTilt eta Hc R D hHc hR hDm hDb μ, genBaseline eta Hc ⟨0, le_rfl, hHc⟩ ω = 0) := by
  refine ⟨isProbabilityMeasure_genTilt eta Hc R D hHc hR hDm hDb μ,
    genTilt_equivalent eta Hc R D hHc hR hDm hDb μ,
    noisePath_joint_label_law eta Hc R D hHc hR hDm hDb μ, ?_,
    brownianBaseline_initial_ae eta Hc R D hHc hR hDm hDb μ⟩
  intro ω t
  rw [noisePath_equation eta Hc R D heta hHc hR hDm hDb ω t]
  congr 1
  apply setIntegral_congr_fun measurableSet_Icc
  intro u hu
  have hU : u ∈ Icc (0:ℝ) Hc := ⟨hu.1, hu.2.trans t.property.2⟩
  show ProgressiveAverage.intervalZero (baselineDrift eta Hc D) (⟨u, hU⟩ : Icc 0 Hc).val ω = _
  rw [ProgressiveAverage.intervalZero_of_mem]
  simp only [baselineDrift, genBaseline, brownianScaledExtendedValue, projIcc_of_mem hHc hU,
    brownianValue]

/-- Sanity check: the corrector's `stateDrift` is the instance `D := stateDrift ...`,
`Hc := correctorClock eta h` of the general tilt, definitionally. -/
theorem genTilt_stateDrift_eq {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
    (z m : H → E) (stored : H → CorrectorStored J (Fin d))
    (score : ℝ → E → E) (heta : 0 < eta) (hh : 0 ≤ h) (hR : 0 ≤ R)
    (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored)
    (hscore : Measurable (Function.uncurry score)) (μ : Measure H) [IsProbabilityMeasure μ] :
    genTilt eta (correctorClock eta h) R
      (CorrectorV3.stateDrift hJ s h eta R z m stored score)
      (correctorClock_nonneg heta hh) hR
      (CorrectorV3.measurable_stateDrift hJ s h eta R z m stored score hz hm hp hscore)
      (CorrectorV3.norm_stateDrift_le hJ s h eta R z m stored score heta hR) μ =
    CorrectorV3.auxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ := rfl

/-- The general bound, instantiated at the corrector's drift, is a statement about the
corrector's `auxiliaryTilt` (by `genTilt_stateDrift_eq`). -/
theorem bounded_drift_general_renyi_corrector {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
    (z m : H → E) (stored : H → CorrectorStored J (Fin d))
    (score : ℝ → E → E) (heta : 0 < eta) (hh : 0 ≤ h) (hR : 0 ≤ R)
    (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored)
    (hscore : Measurable (Function.uncurry score)) (μ : Measure H) [IsProbabilityMeasure μ]
    (C T ε : ℝ) (hC : 512 ≤ C) (hT : 0 < T) (hTB : T ≤ correctorClock eta h)
    (hε : 0 < ε) (hεhi : ε < 1/4) :
    let p := sourceMomentOrder C R eta T ε
    let k := subdivisionCount C R eta T p
    let M := truncationDepth C p
    let : IsProbabilityMeasure (CorrectorV3.auxiliaryTilt hJ s h eta R z m stored score
      heta hh hR hz hm hp hscore μ) :=
      CorrectorV3.isProbabilityMeasure_auxiliaryTilt hJ s h eta R z m stored score
        heta hh hR hz hm hp hscore μ
    let : IsProbabilityMeasure (subdivisionSeedLaw d M k) := by
      unfold subdivisionSeedLaw; infer_instance
    let P := (CorrectorV3.auxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ).map
      (fun v : H × VectorPath 0 (correctorClock eta h) (Fin d) =>
        ((v.1,T),Real.sqrt (2*eta) • v.2 ⟨T,hT.le,hTB⟩))
    let S := (μ.prod (subdivisionSeedLaw d M k)).map (fun z' =>
      ((z'.1,T),(subdivisionEndpoint d M k (CorrectorV3.stateDrift hJ s h eta R z m stored score) eta
        (fun _ : H => T/(k:ℝ))
        (subdivisionInitialState d (fun _ : H => (0:ℝ)) (fun _ : H => (0:E)) z'.1) z'.2).2))
    P ≪ S ∧ Integrable (fun a => ((P.rnDeriv S a).toReal)^2) S ∧
      Real.log (∫ a,((P.rnDeriv S a).toReal)^2 ∂S) ≤ ε^2 ∧
      totalVariationDistance P S ≤ ε :=
  bounded_drift_general_renyi eta (correctorClock eta h) R
    (CorrectorV3.stateDrift hJ s h eta R z m stored score)
    (CorrectorV3.measurable_stateDrift hJ s h eta R z m stored score hz hm hp hscore)
    (CorrectorV3.norm_stateDrift_le hJ s h eta R z m stored score heta hR) heta
    (correctorClock_nonneg heta hh) μ C T ε hC hT hTB hε hεhi

end SqrtDiffusion.Algorithm.V3General
