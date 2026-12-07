import SqrtDiffusion.November.CorrectedDriverPhysicalLimit
import SqrtDiffusion.November.PrefixPhysicalIto
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Measure.Portmanteau

set_option warningAsError true
set_option maxHeartbeats 1000000
open MeasureTheory ProbabilityTheory Real Set Filter
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal Topology
noncomputable section
namespace SqrtDiffusion.November.CorrectedDriver
variable {ι : Type*} [Fintype ι] {a b : ℝ}
local notation "E" => EuclideanSpace ℝ ι
local notation "Ω" => E × VectorPath a b ι
variable (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]

private theorem map_preimage_real {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (k : A→B) (mk : Measurable k) (s : Set B) (ms : MeasurableSet s) :
    (μ.map k).real s=μ.real (k ⁻¹' s) := by rw [measureReal_def,Measure.map_apply mk ms];rfl

theorem last_node_setwise {D η : ℝ} (hD : 0≤D)
    (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D) (ep : 0<η) (hab : a<b)
    (S : Set E) (mS : MeasurableSet S) :
    let P := (outputLaw π₀ a).prod (vectorPathLaw hab.le ι)
    Tendsto (fun n => (P.map (eulerState π₀ η hab.le n (2^n))).real S) atTop (𝓝 ((outputLaw π₀ b).real S)) := by
  intro P
  let h₂ := memLp_prior_of_nn_moment π₀ hm
  let V := fun (n : ℕ) (x : Fin (2^n+1)→E) => x (Fin.last (2^n))
  let A := fun n => V n ⁻¹' S
  have mp n : Measurable (V n) := measurable_pi_apply _
  have ma n : MeasurableSet (A n) := (mp n) mS
  let Pb := (outputLaw π₀ b).prod (vectorPathLaw hab.le ι)
  let Fn := forwardNodes π₀ η hab.le
  let Bn := reversedNodes π₀ η hab.le
  have mf := forwardNodes_measurable π₀ h₂ η hab.le
  have mb (n : ℕ) : Measurable (Bn n) := measurable_pi_iff.mpr fun i =>
    (gaussianEuler_adapted _ (measurable_backwardMean π₀ h₂ η hab.le n) (sqrt (2*η)) hab.le n i.rev).mono
      ((brownianHistoryFiltration hab.le).le _) le_rfl
  have last (n : ℕ) : V n ∘ Bn n = Prod.fst := by funext w;simp [V,Bn,reversedNodes,gaussianEuler]
  have back n : (Pb.map (Bn n)).real (A n)=(outputLaw π₀ b).real S := by
    rw [show A n=V n ⁻¹' S by rfl,←map_preimage_real _ _ (mp n) S mS,Measure.map_map (mp n) (mb n),last]
    change (((outputLaw π₀ b).prod (vectorPathLaw hab.le ι)).map Prod.fst).real S=_
    rw [Measure.map_fst_prod,measure_univ,one_smul]
  have front n : (P.map (Fn n)).real (A n)=(P.map (eulerState π₀ η hab.le n (2^n))).real S := by
    rw [show A n=V n ⁻¹' S by rfl,←map_preimage_real _ _ (mp n) S mS,Measure.map_map (mp n) (mf n)]
    rfl
  have gap := nodal_event_gap_tendsto π₀ hD hm ep hab A ma
  change Tendsto (fun n => |(P.map (Fn n)).real (A n)-(Pb.map (Bn n)).real (A n)|) _ _ at gap
  simp_rw [back,front] at gap
  exact tendsto_iff_dist_tendsto_zero.mpr gap

theorem physical_terminal_law {D η : ℝ} (hD : 0≤D)
    (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D) (ep : 0<η) (hab : a≤b) :
    let P := (outputLaw π₀ a).prod (vectorPathLaw hab ι)
    P.map (fun w => reverseSolutionPath π₀ hD hm ep.le hab w ⟨b,hab,le_rfl⟩)=outputLaw π₀ b := by
  intro P
  rcases eq_or_lt_of_le hab with eq|h
  · subst b
    have eval : (fun w : E × VectorPath a a ι => reverseSolutionPath π₀ hD hm ep.le hab w ⟨a,hab,le_rfl⟩)=Prod.fst :=
      funext (reverseSolutionPath_initial π₀ hD hm ep.le hab)
    rw [eval];change (Measure.map Prod.fst ((outputLaw π₀ a).prod (vectorPathLaw hab ι)))=_
    rw [Measure.map_fst_prod,measure_univ,one_smul]
  let X := fun n => eulerState π₀ η hab n (2^n)
  let e : Icc a b := ⟨b,hab,le_rfl⟩
  let Y := fun w : Ω => reverseSolutionPath π₀ hD hm ep.le hab w e
  have mX n : Measurable (X n) := (euler_adapted π₀ (memLp_prior_of_nn_moment π₀ hm) η hab n (2^n)).mono
    ((brownianHistoryFiltration hab).le _) le_rfl
  have mY : Measurable Y := (ContinuousMap.measurable_eval e).comp (measurable_reverseSolutionPath π₀ hD hm ep.le hab)
  have cv w : Tendsto (fun n => X n w) atTop (𝓝 (Y w)) := by
    apply Metric.tendsto_nhds.mpr;intro ε hε
    filter_upwards [physical_nodes_uniform π₀ hD hm ep.le hab w hε] with n hn
    have ee : node hab n (2^n)=e := by ext;simp [node,e]
    simpa only [X,Y,dist_eq_norm,ee] using hn (2^n) le_rfl
  have phy := tendstoInDistribution_of_ae_tendsto (μ':=P) (fun n => (mX n).aemeasurable) mY.aemeasurable (ae_of_all _ cv)
  let μn : ℕ → ProbabilityMeasure E := fun n => (⟨P.map (X n),inferInstance⟩ : ProbabilityMeasure E)
  let tgt : ProbabilityMeasure E := ⟨outputLaw π₀ b,inferInstance⟩
  have qlim : Tendsto μn atTop (𝓝 tgt) := by
    apply tendsto_of_forall_isClosed_limsup_real_le'
    intro S mS
    exact (last_node_setwise π₀ hD hm ep h S mS.measurableSet).limsup_eq.le
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique phy.tendsto qlim)

theorem physical_channel_marginal {D η : ℝ} (hD : 0≤D)
    (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D) (ep : 0<η) (hab : a≤b) :
    SamePathPrefix.ChannelMarginal π₀ hD hm ep.le hab := by
  intro t
  let p := prefixObservation (H:=E) (ι:=ι) t
  let f := fun w => reverseSolutionPath π₀ hD hm ep.le t.2.1 w ⟨t.val,t.2.1,le_rfl⟩
  have mp : Measurable p := measurable_prefixObservation t
  have mf : Measurable f := (ContinuousMap.measurable_eval _).comp (measurable_reverseSolutionPath π₀ hD hm ep.le t.2.1)
  have eq : (fun w => reverseSolutionPath π₀ hD hm ep.le hab w t)=f ∘ p :=
    funext (reverseHistoryValue_prefix π₀ hD hm ep.le hab id t)
  rw [eq,←Measure.map_map mf mp,brownianHistory_prefix_law hab (outputLaw π₀ a) t]
  exact physical_terminal_law π₀ hD hm ep t.2.1

end SqrtDiffusion.November.CorrectedDriver
