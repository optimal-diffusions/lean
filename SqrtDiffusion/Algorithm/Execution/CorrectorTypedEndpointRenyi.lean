import SqrtDiffusion.Algorithm.Execution.CorrectorGridEndpoint
import SqrtDiffusion.Simulation.NestedOneCoinFiniteHistory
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
local notation "hprog" => isProgressive_brownianCoefficient hJ s h eta R z m stored score heta hh hz hm hp hscore
local notation "hK" => div_nonneg hR (Real.sqrt_nonneg (2 * eta))
local notation "hbound" => norm_brownianCoefficient_le hJ s h eta R z m stored score heta hR
local notation "Q" => auxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
local instance : IsProbabilityMeasure Q :=
  isProbabilityMeasure_auxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
omit [StandardBorelSpace H] [Nonempty H] in
include hz hm hp hscore in
theorem measurable_typedSubdivisionOutput (M k : ℕ) (T : ℝ) :
    Measurable (fun v : H × (Fin k → Seed d M) =>
      ((v.1,T),(run score (correctorSubdivisionOracle d M k hJ s h eta R
        (z v.1) (m v.1) (stored v.1) (T/(k:ℝ)) 0 0 v.2)).1.1)) := by
  have hi : Measurable (fun v : H × (Fin k → Seed d M) => (((v.1,(0:ℝ)),(0:E)),v.2)) :=
    (((measurable_fst.prodMk measurable_const).prodMk measurable_const).prodMk measurable_snd)
  have he := (measurable_subdivisionEndpoint d M k
    (stateDrift hJ s h eta R z m stored score) eta (fun _ : H => T/(k:ℝ))
    (measurable_stateDrift hJ s h eta R z m stored score hz hm hp hscore) measurable_const).comp
    hi
  apply (measurable_fst.prodMk measurable_const).prodMk
  convert he.snd using 1
  funext v
  rw [run_correctorSubdivisionOracle]
  rfl

/-- Actual transformed endpoint versus the literal typed subdivision execution. -/
theorem sourceGridEndpoint_typedSubdivision_bound
    (C T ε : ℝ) (hC : 512 ≤ C) (hT : 0 < T)
    (hTB : T ≤ correctorClock eta h) (hε : 0 < ε) (hεhi : ε < 1/4) :
    let p := sourceMomentOrder C R eta T ε
    let k := subdivisionCount C R eta T p
    let M := truncationDepth C p
    let P := (Q).map (fun v : Ω => ((v.1,T),Real.sqrt (2*eta) • v.2 ⟨T,hT.le,hTB⟩))
    let : IsProbabilityMeasure (subdivisionSeedLaw d M k) := by unfold subdivisionSeedLaw; infer_instance
    let S := (μ.prod (subdivisionSeedLaw d M k)).map (fun v =>
      ((v.1,T),(run score (correctorSubdivisionOracle d M k hJ s h eta R
        (z v.1) (m v.1) (stored v.1) (T/(k:ℝ)) 0 0 v.2)).1.1))
    let : IsProbabilityMeasure S := (Measure.isProbabilityMeasure_map_iff
      (measurable_typedSubdivisionOutput hJ s h eta R z m stored score hz hm hp hscore M k T).aemeasurable).mpr inferInstance
    P ≪ S ∧ Integrable (fun a => ((P.rnDeriv S a).toReal)^2) S ∧
      Real.log (∫ a,((P.rnDeriv S a).toReal)^2 ∂S) ≤ ε^2 ∧
      totalVariationDistance P S ≤ ε := by
  let p := sourceMomentOrder C R eta T ε
  let k := subdivisionCount C R eta T p
  let M := truncationDepth C p
  have hk : 0 < k := by
    have H := SqrtDiffusion.Simulation.driftSubdivisionCount_pos C (R/eta) (eta*T) p
    exact_mod_cast H
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
  have hclock : (0 : ℝ) + (k : ℝ) * (T/(k : ℝ)) = T := by field_simp [hk0]; ring
  have hinit : (μ.map (subdivisionInitialState d (fun _ : H => (0 : ℝ)) (fun _ => (0 : E)))).map
      SqrtDiffusion.FiniteHistoryTerminal.initialHistory =
      μ.map (fun label => (fun _ : Finset.Iic 0 => ((label,(0:ℝ)),(0:E)))) := by
    have hi : Measurable (subdivisionInitialState d (fun _ : H => (0 : ℝ)) (fun _ => (0 : E))) :=
      (measurable_id.prodMk measurable_const).prodMk measurable_const
    rw [Measure.map_map SqrtDiffusion.FiniteHistoryTerminal.measurable_initialHistory hi]
    rfl
  have hs := correctorSubdivisionOracle_finiteHistory_terminal_law d M hJ s h eta R
    z m stored score hz hm hp hscore (fun _ : H => T/(k:ℝ)) measurable_const μ
    (fun _ => 0) (fun _ => 0) measurable_const measurable_const k
  rw [subdivisionHistoryLaw,hinit] at hs
  simp only [hclock] at hs
  have hb := sourceGridEndpoint_referenceHistory_bound hJ s h eta R z m stored score
    heta hh hR hz hm hp hscore μ C T ε hC hT hTB hε hεhi
  unfold SqrtDiffusion.FiniteHistoryTerminal.historyKernel SqrtDiffusion.FiniteHistoryTerminal.last at hs
  dsimp only [p,k,M] at hs
  dsimp only at hb
  simpa only [hs] using hb
end SqrtDiffusion.Algorithm.Execution.CorrectorV3
