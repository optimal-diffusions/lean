import SqrtDiffusion.Algorithm.Execution.CorrectorFiniteObservationRenyi
import SqrtDiffusion.Probability.ConditionalRenyiCoarsening
import SqrtDiffusion.Simulation.NestedOneCoinSubdivisionKernel

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
namespace SqrtDiffusion.Simulation.OneCoin
/-- Attach a measurable function of the conditioning variable without inventing
an independent copy of the retained metadata. -/
theorem compProd_retained {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) [IsProbabilityMeasure μ]
    (κ : Kernel α β) [IsMarkovKernel κ] (g : α → γ) (hg : Measurable g) :
    μ ⊗ₘ (Kernel.prod (Kernel.deterministic g hg) κ) =
      (μ ⊗ₘ κ).map (fun q => (q.1,(g q.1,q.2))) := by
  ext s hs
  have hmap : Measurable (fun q : α × β => (q.1,(g q.1,q.2))) :=
    measurable_fst.prodMk ((hg.comp measurable_fst).prodMk measurable_snd)
  rw [Measure.compProd_apply hs,Measure.map_apply hmap hs,Measure.compProd_apply (hmap hs)]
  congr 1
  funext a
  rw [Kernel.prod_apply,Kernel.deterministic_apply,Measure.dirac_prod,
    Measure.map_apply measurable_prodMk_left (measurable_prodMk_left hs)]
  rfl
/-- Genuine conditional metadata retention, with one AE kernel identity. -/
theorem condDistrib_retained {Ω α β γ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (X : Ω → α) (Y : Ω → β) (g : α → γ)
    (hX : Measurable X) (hY : Measurable Y) (hg : Measurable g) :
    condDistrib (fun ω => (g (X ω),Y ω)) X ν =ᵐ[ν.map X]
      Kernel.prod (Kernel.deterministic g hg) (condDistrib Y X ν) := by
  apply condDistrib_ae_eq_of_measure_eq_compProd hX.aemeasurable
    (((hg.comp hX).prodMk hY).aemeasurable)
  rw [compProd_retained,compProd_map_condDistrib hX.aemeasurable hY.aemeasurable]
  rw [Measure.map_map (show Measurable (fun q : α × β => (q.1,(g q.1,q.2))) from
    measurable_fst.prodMk ((hg.comp measurable_fst).prodMk measurable_snd)) (hX.prodMk hY)]
  rfl
/-- Retaining the known label/clock preserves the local order-two bound. -/
theorem condDistrib_retained_renyi_le {Ω α β γ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (X : Ω → α) (Y : Ω → β) (g : α → γ)
    (hX : Measurable X) (hY : Measurable Y) (hg : Measurable g)
    (η : Kernel α β) [IsMarkovKernel η] (ε : ℝ)
    (hlocal : ∀ᵐ a ∂ν.map X,
      (condDistrib Y X ν) a ≪ η a ∧
      Integrable (fun b => ((((condDistrib Y X ν) a).rnDeriv (η a) b).toReal)^2) (η a) ∧
      Real.log (∫ b, ((((condDistrib Y X ν) a).rnDeriv (η a) b).toReal)^2 ∂η a) ≤ ε) :
    ∀ᵐ a ∂ν.map X,
      let P := (condDistrib (fun ω => (g (X ω),Y ω)) X ν) a
      let Q := (Kernel.prod (Kernel.deterministic g hg) η) a
      P ≪ Q ∧ Integrable (fun b => ((P.rnDeriv Q b).toReal)^2) Q ∧
        Real.log (∫ b, ((P.rnDeriv Q b).toReal)^2 ∂Q) ≤ ε := by
  filter_upwards [hlocal,condDistrib_retained ν X Y g hX hY hg] with a ha he
  have H := renyi_map_le ((condDistrib Y X ν) a) (η a) ha.1
    (Prod.mk (g a)) measurable_prodMk_left ha.2.1
  dsimp only
  rw [he,Kernel.prod_apply,Kernel.prod_apply,Kernel.deterministic_apply,Measure.dirac_prod,Measure.dirac_prod]
  exact ⟨H.1,H.2.1,H.2.2.trans ha.2.2⟩
end SqrtDiffusion.Simulation.OneCoin

noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.Simulation.OneCoin
/-- The actual subdivision row attaches precisely the retained label and advanced clock. -/
theorem subdivisionStepKernel_apply_output (d M : ℕ) {L : Type*} [MeasurableSpace L]
    (f : L → ℝ → E d → E d) (eta : ℝ) (δ : L → ℝ)
    (hf : Measurable (fun p : (L × ℝ) × E d => f p.1.1 p.1.2 p.2))
    (hδ : Measurable δ) (p : SubdivisionState d L) :
    subdivisionStepKernel d M f eta δ p =
      (outputLaw d M (fun u y => f p.1.1 (p.1.2+u) y) eta (δ p.1.1) p.2).map
        (fun y => ((p.1.1,p.1.2+δ p.1.1),y)) := by
  rw [subdivisionStepKernel,
    Kernel.map_apply _ (measurable_subdivisionStateUpdate d hδ),
    retainedParameterizedKernel_apply d M f eta
      (fun p : SubdivisionState d L => p.1.1) (fun p => p.1.2)
      (fun p => δ p.1.1) Prod.snd hf measurable_fst.fst measurable_fst.snd
      (hδ.comp measurable_fst.fst) measurable_snd,
    Measure.map_map (measurable_subdivisionStateUpdate d hδ) measurable_prodMk_left]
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
variable (cut : Icc 0 (correctorClock eta h))
local notation "κ" => condDistrib (Prod.snd : Ω → VectorPath 0 (correctorClock eta h) (Fin d)) (prefixObservation cut) Q
local notation "Y" => correctorBrownianBaseline (H := H) (ι := (Fin d)) h eta
local notation "D" => stateDrift hJ s h eta R z m stored score
local notation "ρ" => brownianPrefixGlobalStateDensityReal horizon μ Θ hprog hK hbound 1 (Real.sqrt (2*eta)) cut

local notation "r" => prefixClockStateDensity horizon μ Θ hprog hK hbound 1 (Real.sqrt (2*eta)) cut eta

theorem finiteObservedState_stepKernel_renyi_bound
    {n : ℕ} (times : Fin n → Icc 0 cut.val) (j : Fin n)
    (hj : (times j).val = cut.val)
    (t : Icc cut.val (correctorClock eta h)) (ht : cut.val < t.val)
    (p : ℝ) (hporder : 2 ≤ p)
    (hrp : R^2*(t.val-cut.val)/eta*p ≤ 1/50)
    (hsmall : (R/eta)^2*(eta*(t.val-cut.val))*2 ≤ 1/128) (M : ℕ) :
    let summary := scaledPrefixSummary (H := H) (d := d) cut (Real.sqrt (2*eta)) times
    let obs := summary ∘ prefixObservation cut
    let endpoint := fun v : Ω => ((v.1,t.val),Real.sqrt (2*eta) • v.2 (prefixFutureTime cut t))
    let K := fun a : H × (Fin n → E) =>
      subdivisionStepKernel d M D eta (fun _ => t.val-cut.val) ((a.1,cut.val),a.2 j)
    ∀ᵐ a ∂(Q).map obs,
      (condDistrib endpoint obs Q) a ≪ K a ∧
      Integrable (fun y => ((((condDistrib endpoint obs Q) a).rnDeriv (K a) y).toReal)^2) (K a) ∧
      Real.log (∫ y, ((((condDistrib endpoint obs Q) a).rnDeriv (K a) y).toReal)^2 ∂K a) ≤
        8*((1/2:ℝ)^M)^2+8*(2:ℝ)^(-p-2) := by
  let summary := scaledPrefixSummary (H := H) (d := d) cut (Real.sqrt (2*eta)) times
  let obs := summary ∘ prefixObservation cut
  let endpoint := fun v : Ω => Real.sqrt (2*eta) • v.2 (prefixFutureTime cut t)
  let g := fun a : H × (Fin n → E) => (a.1,t.val)
  let K := correctorKernel d M hJ s h eta R z m stored score
    (Prod.fst : H × (Fin n → E) → H) (fun _ => cut.val)
    (fun _ => t.val-cut.val) (fun v : H × (Fin n → E) => v.2 j)
  have hx : Measurable (fun v : H × (Fin n → E) => v.2 j) :=
    (measurable_pi_apply j).comp measurable_snd
  let : IsMarkovKernel K := correctorKernel_isMarkov d M hJ s h eta R z m stored score
    Prod.fst (fun _ => cut.val) (fun _ => t.val-cut.val) (fun v : H × (Fin n → E) => v.2 j)
    hz hm hp hscore measurable_fst measurable_const measurable_const hx
  have hobs : Measurable obs := (measurable_scaledPrefixSummary cut (Real.sqrt (2*eta)) times).comp
    (measurable_prefixObservation cut)
  have hend : Measurable endpoint :=
    ((ContinuousMap.measurable_eval (prefixFutureTime cut t)).comp measurable_snd).const_smul (Real.sqrt (2*eta))
  have hg : Measurable g := measurable_fst.prodMk measurable_const
  have hret := condDistrib_retained_renyi_le Q obs endpoint g hobs hend hg K _
    (finiteObservedEndpoint_oneCoin_renyi_bound hJ s h eta R z m stored score
      heta hh hR hz hm hp hscore μ cut times j hj t ht p hporder hrp hsmall M)
  filter_upwards [hret] with a ha
  have he : subdivisionStepKernel d M D eta (fun _ => t.val-cut.val) ((a.1,cut.val),a.2 j) =
      (Kernel.prod (Kernel.deterministic g hg) K) a := by
    rw [subdivisionStepKernel_apply_output d M D eta (fun _ => t.val-cut.val)
      (measurable_stateDrift hJ s h eta R z m stored score hz hm hp hscore) measurable_const,
      Kernel.prod_apply,Kernel.deterministic_apply,Measure.dirac_prod]
    change _ = (K a).map (Prod.mk (g a))
    rw [show K a = _ from correctorKernel_apply d M hJ s h eta R z m stored score
      Prod.fst (fun _ => cut.val) (fun _ => t.val-cut.val) (fun v : H × (Fin n → E) => v.2 j)
      hz hm hp hscore measurable_fst measurable_const measurable_const hx a]
    have hclock : cut.val + (t.val-cut.val) = t.val := by ring
    simp only [g,hclock]
  dsimp only at ha ⊢
  rw [← he] at ha
  simpa only [obs,summary,endpoint,g,scaledPrefixSummary,prefixObservation,Function.comp_def] using ha
end SqrtDiffusion.Algorithm.Execution.CorrectorV3
