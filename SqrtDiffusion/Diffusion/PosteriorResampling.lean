import SqrtDiffusion.Oracle.LocalizationCoupling

/-! # An exact finite-step channel coupling by actual posterior resampling

The original data variable is retained in the full joint law. No prior moments,
Brownian chronology or limiting-process marginal identification is assumed.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SqrtDiffusion.Diffusion
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian E

def posteriorResamplingValue (eta u delta : ℝ) (z X g : E) : E :=
  Real.exp (-eta*delta) • z +
    (Real.exp delta-Real.exp (-eta*delta)) • (Real.exp u • X) +
    Real.sqrt (1-(Real.exp (-eta*delta))^2) • g

omit [Fintype ι] in
theorem posteriorResamplingValue_zero_delta (eta u : ℝ) (z X g : E) :
    posteriorResamplingValue eta u 0 z X g=z := by simp [posteriorResamplingValue]

omit [Fintype ι] in
theorem posteriorResamplingValue_zero_eta (u delta : ℝ) (z X g : E) :
    posteriorResamplingValue 0 u delta z X g=z+(Real.exp delta-1) • (Real.exp u • X) := by
  simp [posteriorResamplingValue]

def posteriorResamplingPair (eta u delta : ℝ) (p : (E × E) × E) : E × E :=
  (posteriorResamplingValue eta u delta p.1.1 p.1.2 p.2,p.1.2)

theorem measurable_posteriorResamplingPair (eta u delta : ℝ) :
    Measurable (posteriorResamplingPair (ι := ι) eta u delta) := by
  unfold posteriorResamplingPair posteriorResamplingValue
  fun_prop


private theorem posteriorJoint_prod_gaussian (prior : Measure E) [IsProbabilityMeasure prior] (u : ℝ) :
    (Channel.jointLaw prior u).prod γ = ((prior.prod γ).prod γ).map
      (fun p : (E × E) × E => ((Real.exp u • p.1.1+p.1.2,p.1.1),p.2)) := by
  have he := Measure.map_prod_map (prior.prod γ) γ
    (f := fun p : E × E => (Real.exp u • p.1+p.2,p.1)) (g := id) (by fun_prop) measurable_id
  rw [Measure.map_id,←Channel.jointLaw_eq_map] at he
  convert he using 1
  apply congrArg (fun f : (E × E) × E → (E × E) × E => ((prior.prod γ).prod γ).map f)
  funext p
  rfl

/-- The actual full observation/data joint law is transported, including degenerate noise. -/
theorem posteriorResampling_jointLaw (prior : Measure E) [IsProbabilityMeasure prior] (eta u delta : ℝ) (heta : 0≤eta) (hdelta : 0≤delta) :
    (((Channel.outputLaw prior u ⊗ₘ Channel.posterior prior u).prod γ).map
      (posteriorResamplingPair eta u delta)) = Channel.jointLaw prior (u+delta) := by
  let ρ := Real.exp (-eta*delta)
  let σ := Real.sqrt (1-ρ^2)
  let mix : E × E → E := fun p => ρ • p.1+σ • p.2
  have hρ0 : 0≤ρ := (Real.exp_pos _).le
  have hρ1 : ρ≤1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hvar : 0≤1-ρ^2 := by nlinarith
  have hrot : ρ^2+σ^2=1 := by rw [Real.sq_sqrt hvar]; ring
  have hmix : MeasurePreserving mix ((γ).prod γ) γ :=
    Posterior.measurePreserving_gaussianMix ρ σ hrot
  have hprod : (prior.prod ((γ).prod γ)).map (Prod.map id mix)=prior.prod γ :=
    ((MeasurePreserving.id prior).prod hmix).map_eq
  have htime : Real.exp (u+delta)=Real.exp delta*Real.exp u := by rw [Real.exp_add]; ring
  rw [Channel.posterior_disintegration,posteriorJoint_prod_gaussian prior u,
    Measure.map_map (measurable_posteriorResamplingPair eta u delta) (by fun_prop)]
  calc
    _ = (prior.prod ((γ).prod γ)).map (fun p : E × (E × E) =>
        (posteriorResamplingValue eta u delta (Real.exp u • p.1+p.2.1) p.1 p.2.2,p.1)) := by
      rw [←Measure.prodAssoc_prod,Measure.map_map (by unfold posteriorResamplingValue; fun_prop) (by fun_prop)]
      rfl
    _ = ((prior.prod ((γ).prod γ)).map (Prod.map id mix)).map
        (fun p : E × E => (Real.exp (u+delta) • p.1+p.2,p.1)) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      congr 1
      funext p
      apply Prod.ext
      · change posteriorResamplingValue eta u delta (Real.exp u • p.1+p.2.1) p.1 p.2.2 =
          Real.exp (u+delta) • p.1+mix p.2
        rw [htime]
        unfold posteriorResamplingValue
        dsimp [mix,ρ,σ]
        module
      · rfl
    _ = _ := by rw [hprod,Channel.jointLaw_eq_map]

def posteriorResamplingTriple (eta u delta : ℝ) (p : E × (E × E)) : E :=
  posteriorResamplingValue eta u delta p.1 p.2.1 p.2.2

theorem measurable_posteriorResamplingTriple (eta u delta : ℝ) :
    Measurable (posteriorResamplingTriple (ι := ι) eta u delta) := by
  unfold posteriorResamplingTriple posteriorResamplingValue
  fun_prop

def posteriorResamplingKernel (prior : Measure E) [IsProbabilityMeasure prior] (eta u delta : ℝ) : Kernel E E :=
  (Kernel.id.prod ((Channel.posterior prior u).prod (Kernel.const E γ))).map
    (posteriorResamplingTriple eta u delta)

instance posteriorResamplingKernel_isMarkov (prior : Measure E) [IsProbabilityMeasure prior] (eta u delta : ℝ) :
    IsMarkovKernel (posteriorResamplingKernel prior eta u delta) :=
  Kernel.IsMarkovKernel.map _ (measurable_posteriorResamplingTriple eta u delta)

theorem posteriorResamplingKernel_apply (prior : Measure E) [IsProbabilityMeasure prior] (eta u delta : ℝ) (z : E) :
    posteriorResamplingKernel prior eta u delta z =
      ((Channel.posterior prior u z).prod γ).map
        (fun p => posteriorResamplingValue eta u delta z p.1 p.2) := by
  rw [posteriorResamplingKernel,Kernel.map_apply _ (measurable_posteriorResamplingTriple eta u delta)]
  simp only [Kernel.prod_apply,Kernel.id_apply,Kernel.const_apply]
  rw [Measure.dirac_prod,Measure.map_map (measurable_posteriorResamplingTriple eta u delta) measurable_prodMk_left]
  rfl

/-- Actual compProd identity, retaining the original starting observation. -/
theorem outputLaw_compProd_posteriorResamplingKernel_eq (prior : Measure E) [IsProbabilityMeasure prior] (eta u delta : ℝ) :
    Channel.outputLaw prior u ⊗ₘ posteriorResamplingKernel prior eta u delta =
      ((Channel.outputLaw prior u ⊗ₘ Channel.posterior prior u).prod γ).map
        (fun p : (E × E) × E =>
          (p.1.1,posteriorResamplingValue eta u delta p.1.1 p.1.2 p.2)) := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hmap : Measurable (fun p : (E × E) × E =>
      f (p.1.1,posteriorResamplingValue eta u delta p.1.1 p.1.2 p.2)) :=
    hf.comp (by unfold posteriorResamplingValue; fun_prop)
  rw [Measure.lintegral_compProd hf,lintegral_map hf (by unfold posteriorResamplingValue; fun_prop),
    lintegral_prod _ hmap.aemeasurable,Measure.lintegral_compProd hmap.lintegral_prod_right]
  apply lintegral_congr
  intro z
  have hfx : Measurable (fun x : E => f (z,x)) := hf.comp (measurable_const.prodMk measurable_id)
  rw [posteriorResamplingKernel_apply,lintegral_map hfx (by unfold posteriorResamplingValue; fun_prop)]
  rw [lintegral_prod]
  exact (hf.comp (show Measurable (fun p : E × E => (z,posteriorResamplingValue eta u delta z p.1 p.2)) from by
      unfold posteriorResamplingValue
      fun_prop)).aemeasurable

theorem outputLaw_compProd_posteriorResamplingKernel
 (prior : Measure E) [IsProbabilityMeasure prior]    (eta u delta : ℝ) (heta : 0≤eta) (hdelta : 0≤delta) :
    (Channel.outputLaw prior u ⊗ₘ posteriorResamplingKernel prior eta u delta).map Prod.snd =
      Channel.outputLaw prior (u+delta) := by
  have hj := congrArg (Measure.map Prod.fst) (posteriorResampling_jointLaw prior eta u delta heta hdelta)
  rw [Measure.map_map measurable_fst (measurable_posteriorResamplingPair eta u delta),
    Channel.jointLaw_eq_map,Measure.map_map measurable_fst (by fun_prop)] at hj
  rw [outputLaw_compProd_posteriorResamplingKernel_eq,
    Measure.map_map measurable_snd (by unfold posteriorResamplingValue; fun_prop)]
  exact hj

end SqrtDiffusion.Diffusion
