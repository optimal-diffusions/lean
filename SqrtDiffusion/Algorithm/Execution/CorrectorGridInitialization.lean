import SqrtDiffusion.Algorithm.Execution.CorrectorGridHistoryRenyi

noncomputable section
namespace SqrtDiffusion.Algorithm.Execution.CorrectorV3
open MeasureTheory ProbabilityTheory Set ScoreProgram Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Diffusion.ProgressiveAverage
variable {d : ℕ} {H : Type*} [MeasurableSpace H]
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
theorem auxiliaryTilt_label_law : (Q).map (Prod.fst : Ω → H) = μ := by
  have hj := noisePath_joint_label_law hJ s h eta R z m stored score
    heta hh hR hz hm hp hscore μ
  have hw : Measurable (noisePath hJ s h eta R z m stored score heta hh hR hz hm hp hscore) :=
    measurable_brownianCompensatedPath horizon Θ hprog hK hbound 1
  have hf := congrArg (Measure.map (Prod.fst : Ω → H)) hj
  rw [Measure.map_map measurable_fst (measurable_fst.prodMk hw)] at hf
  simpa only [Function.comp_def,Measure.map_fst_prod,measure_univ,one_smul] using hf
/-- The actual initial retained state has precisely the executable label/zero initialization. -/
theorem auxiliaryTilt_initial_state_law :
    (Q).map (fun v : Ω => ((v.1,(0:ℝ)),
      Real.sqrt (2*eta) • v.2 ⟨0,le_rfl,horizon⟩)) =
      μ.map (fun label => ((label,(0:ℝ)),(0:E))) := by
  have hz0 := brownianBaseline_initial_ae hJ s h eta R z m stored score
    heta hh hR hz hm hp hscore μ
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
    ← Measure.map_map hm0 measurable_fst,auxiliaryTilt_label_law hJ s h eta R z m stored score
      heta hh hR hz hm hp hscore μ]
end SqrtDiffusion.Algorithm.Execution.CorrectorV3

noncomputable section
open MeasureTheory ProbabilityTheory
namespace SqrtDiffusion
/-- The initial history is the constant singleton history of the actual initial state. -/
theorem map_observedHistory_zero {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (ν : Measure Ω) (Y : ℕ → Ω → S) (hY : Measurable (Y 0)) :
    ν.map (observedHistory Y 0) =
      (ν.map (Y 0)).map (fun x => (fun _ : Finset.Iic 0 => x)) := by
  have hm : Measurable (fun x : S => (fun _ : Finset.Iic 0 => x)) :=
    Measurable.of_eval (fun _ => measurable_id)
  rw [Measure.map_map hm hY]
  congr 1
  funext ω i
  have hi : i.val = 0 := Nat.eq_zero_of_le_zero (Finset.mem_Iic.mp i.property)
  simp only [observedHistory,Function.comp_apply,hi]
end SqrtDiffusion

noncomputable section
namespace SqrtDiffusion.Algorithm.Execution.CorrectorV3
open MeasureTheory ProbabilityTheory Set ScoreProgram Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Diffusion.ProgressiveAverage
variable {d : ℕ} {H : Type*} [MeasurableSpace H]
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
open SqrtDiffusion.Simulation.OneCoin
theorem auxiliaryTilt_grid_initial_history_law
    (T : ℝ) (k : ℕ) (hk : 0 < k) (hT : 0 ≤ T) (hTB : T ≤ correctorClock eta h) :
    (Q).map (SqrtDiffusion.observedHistory
      (fun n (v : Ω) => ((v.1,equalStepTime T k n),
        equalStepPathState (Real.sqrt (2*eta)) T (correctorClock eta h) k hk hT hTB n v)) 0) =
    μ.map (fun label => (fun _ : Finset.Iic 0 => ((label,(0:ℝ)),(0:E)))) := by
  rw [SqrtDiffusion.map_observedHistory_zero _ _
    ((measurable_fst.prodMk measurable_const).prodMk
      (measurable_equalStepPathState _ _ _ _ _ _ _ 0))]
  have he : (Q).map (fun v : Ω => ((v.1,equalStepTime T k 0),
      equalStepPathState (Real.sqrt (2*eta)) T (correctorClock eta h) k hk hT hTB 0 v)) =
      μ.map (fun label => ((label,(0:ℝ)),(0:E))) := by
    simpa only [equalStepPathState,equalStepCut,equalStepTime,Nat.zero_min,Nat.cast_zero,zero_mul] using
      auxiliaryTilt_initial_state_law hJ s h eta R z m stored score
        heta hh hR hz hm hp hscore μ
  rw [he]
  have hm0 : Measurable (fun label : H => ((label,(0:ℝ)),(0:E))) :=
    (measurable_id.prodMk measurable_const).prodMk measurable_const
  have hm1 : Measurable (fun x : (H × ℝ) × E => (fun _ : Finset.Iic 0 => x)) :=
    Measurable.of_eval (fun _ => measurable_id)
  rw [Measure.map_map hm1 hm0]
  rfl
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
theorem sourceGridHistory_initialized_renyi_bound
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
    let μ₀ := μ.map (fun label => (fun _ : Finset.Iic 0 => ((label,(0:ℝ)),(0:E))))
    let K := subdivisionStepKernel d (truncationDepth C p)
      (stateDrift hJ s h eta R z m stored score) eta (fun _ => T/(k:ℝ))
    let rows := fun (n : ℕ) => K.comap
      (fun a : (i : Finset.Iic n) → (H × ℝ) × E => a ⟨n,Finset.mem_Iic.mpr le_rfl⟩)
      (measurable_pi_apply _)
    let S := SqrtDiffusion.finiteHistoryLaw (X := fun _ => (H × ℝ) × E) μ₀ rows k
    P ≪ S ∧ Integrable (fun a => ((P.rnDeriv S a).toReal)^2) S ∧
      Real.log (∫ a,((P.rnDeriv S a).toReal)^2 ∂S) ≤ ε^2 := by
  have hb := sourceGridHistory_stepKernel_renyi_bound hJ s h eta R z m stored score
    heta hh hR hz hm hp hscore μ C T ε hC hT hTB hε hεhi
  dsimp only at hb ⊢
  have hk : 0 < subdivisionCount C R eta T (sourceMomentOrder C R eta T ε) := by
    have H := SqrtDiffusion.Simulation.driftSubdivisionCount_pos C (R/eta) (eta*T)
      (sourceMomentOrder C R eta T ε)
    exact_mod_cast H
  have hi := auxiliaryTilt_grid_initial_history_law hJ s h eta R z m stored score
    heta hh hR hz hm hp hscore μ T (subdivisionCount C R eta T (sourceMomentOrder C R eta T ε)) hk hT.le hTB
  rw [hi] at hb
  exact hb
end SqrtDiffusion.Algorithm.Execution.CorrectorV3
