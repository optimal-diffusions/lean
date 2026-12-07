import SqrtDiffusion.Algorithm.Execution.CorrectorGridInitialization
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.Simulation.OneCoin
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
/-- The terminal state of the actual finite grid is evaluated at exactly T. -/
theorem equalStepPathState_terminal {H : Type*} {d : ℕ}
    (σ T B : ℝ) (k : ℕ) (hk : 0 < k) (hT : 0 ≤ T) (hTB : T ≤ B)
    (v : H × VectorPath 0 B (Fin d)) :
    ((v.1,equalStepTime T k k),equalStepPathState σ T B k hk hT hTB k v) =
      ((v.1,T),σ • v.2 ⟨T,hT,hTB⟩) := by
  have hclock : equalStepTime T k k = T := by
    have hk0 : (k:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
    unfold equalStepTime
    field_simp
  rw [equalStepPathState_at σ T B k hk hT hTB k le_rfl v,hclock]
  congr 2
  congr 1
  apply Subtype.ext
  exact hclock
/-- Actual history last-coordinate projection, independent of any reference Markov law. -/
theorem map_observedHistory_last {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (ν : Measure Ω) (Y : ℕ → Ω → S) (hY : ∀ i,Measurable (Y i)) (n : ℕ) :
    (ν.map (SqrtDiffusion.observedHistory Y n)).map
      (fun a : (i : Finset.Iic n) → S => a ⟨n,Finset.mem_Iic.mpr le_rfl⟩) = ν.map (Y n) := by
  rw [Measure.map_map (measurable_pi_apply _)
    (SqrtDiffusion.measurable_observedHistory Y hY n)]
  rfl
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
theorem sourceGridEndpoint_referenceHistory_bound
    (C T ε : ℝ) (hC : 512 ≤ C) (hT : 0 < T)
    (hTB : T ≤ correctorClock eta h) (hε : 0 < ε) (hεhi : ε < 1/4) :
    let p := sourceMomentOrder C R eta T ε
    let k := subdivisionCount C R eta T p
    let P := (Q).map (fun v : Ω => ((v.1,T),Real.sqrt (2*eta) • v.2 ⟨T,hT.le,hTB⟩))
    let μ₀ := μ.map (fun label => (fun _ : Finset.Iic 0 => ((label,(0:ℝ)),(0:E))))
    let K := subdivisionStepKernel d (truncationDepth C p)
      (stateDrift hJ s h eta R z m stored score) eta (fun _ => T/(k:ℝ))
    let : IsMarkovKernel K := subdivisionStepKernel_isMarkov d (truncationDepth C p)
      _ eta _ (measurable_stateDrift hJ s h eta R z m stored score hz hm hp hscore) measurable_const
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
    (correctorClock eta h) k hk hT.le hTB
  let Y := fun n (v : Ω) => ((v.1,equalStepTime T k n),state n v)
  have hY : ∀ n,Measurable (Y n) := fun n =>
    (measurable_fst.prodMk measurable_const).prodMk
      (measurable_equalStepPathState _ _ _ _ _ _ _ n)
  let P := (Q).map (SqrtDiffusion.observedHistory Y k)
  let μ₀ := μ.map (fun label => (fun _ : Finset.Iic 0 => ((label,(0:ℝ)),(0:E))))
  let K := subdivisionStepKernel d (truncationDepth C p)
    (stateDrift hJ s h eta R z m stored score) eta (fun _ => T/(k:ℝ))
  let : IsMarkovKernel K := subdivisionStepKernel_isMarkov d (truncationDepth C p)
    _ eta _ (measurable_stateDrift hJ s h eta R z m stored score hz hm hp hscore) measurable_const
  let rows := fun (n : ℕ) => K.comap
    (fun a : (i : Finset.Iic n) → (H × ℝ) × E => a ⟨n,Finset.mem_Iic.mpr le_rfl⟩)
    (measurable_pi_apply _)
  let S := SqrtDiffusion.finiteHistoryLaw (X := fun _ => (H × ℝ) × E) μ₀ rows k
  let last := fun a : (i : Finset.Iic k) → (H × ℝ) × E => a ⟨k,Finset.mem_Iic.mpr le_rfl⟩
  have hb := sourceGridHistory_initialized_renyi_bound hJ s h eta R z m stored score
    heta hh hR hz hm hp hscore μ C T ε hC hT hTB hε hεhi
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
end SqrtDiffusion.Algorithm.Execution.CorrectorV3
