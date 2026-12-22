import DiffusionLower.CurrentManuscript.OUMeanEnergy

/-! Finite path entropy of the actual reverse diffusion against stationary OU. -/
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
namespace DiffusionLower.CurrentManuscript
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
set_option maxHeartbeats 750000

theorem occupation_canonical_ou_entropy (μ : Measure E) [IsProbabilityMeasure μ]
    {D η a T : ℝ} (hD : 0≤D)
    (hm : (∫⁻x,ENNReal.ofReal (‖x‖^2) ∂μ)≤ENNReal.ofReal D)
    (hη : 0<η) (hT : 0≤T) :
    let K := occupationLocalPathKernel (a:=a) μ hD hm hη.le hT
    let O := occupationLocalPathKernel (a:=a) (Measure.dirac (0:E)) (D:=0) (by norm_num) (by simp) hη.le hT
    klDiv (K ∘ₘ outputLaw μ a) (O ∘ₘ stdGaussian E)≤
      klDiv (outputLaw μ a) (stdGaussian E)+ENNReal.ofReal ((1+η)^2/(4*η)*
        ∫u in Icc (0:ℝ) T,∫z,‖posteriorMean μ (a+u) z‖^2 ∂outputLaw μ (a+u)) := by
  intro K O
  have he := occupation_ou_mean_energy (η:=η) μ (memLp_prior_of_nn_moment μ hm) hT
    (fun u hu => occupation_local_marginal (a:=a) (u:=u) μ hD hm hη.le hT hu)
  have hh := occupation_local_ou_entropy (a:=a) μ hD hm hη hT
  dsimp only at he hh
  rw [he,← ENNReal.ofReal_mul (by positivity : 0≤1/(4*η))] at hh
  have hAlg (x : ℝ) : 1/(4*η)*((1+η)^2*x)=(1+η)^2/(4*η)*x := by ring
  simp only [hAlg] at hh
  exact hh

theorem occupation_canonical_ou_entropy_finite (μ : Measure E) [IsProbabilityMeasure μ]
    {D η a T : ℝ} (hD : 0≤D)
    (hm : (∫⁻x,ENNReal.ofReal (‖x‖^2) ∂μ)≤ENNReal.ofReal D)
    (hη : 0<η) (hT : 0≤T) :
    let K := occupationLocalPathKernel (a:=a) μ hD hm hη.le hT
    let O := occupationLocalPathKernel (a:=a) (Measure.dirac (0:E)) (D:=0) (by norm_num) (by simp) hη.le hT
    klDiv (K ∘ₘ outputLaw μ a) (O ∘ₘ stdGaussian E)≠∞ := by
  intro K O
  apply ne_top_of_le_ne_top _ (occupation_canonical_ou_entropy (a:=a) μ hD hm hη hT)
  exact ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (occupation_initial_gaussian_entropy μ hD hm a),ENNReal.ofReal_ne_top⟩

theorem occupation_ou_stationary (η a T : ℝ) (hη : 0≤η) (hT : 0≤T)
    {u : ℝ} (hu : u∈Icc (0:ℝ) T) :
    let O := occupationLocalPathKernel (a:=a) (Measure.dirac (0:E)) (D:=0) (by norm_num) (by simp) hη hT
    (O ∘ₘ stdGaussian E).map (fun w => forcingExtension hT w u)=stdGaussian E := by
  intro O
  have hz (s : ℝ) : outputLaw (Measure.dirac (0:E)) s=stdGaussian E := by
    unfold outputLaw scaledOutput
    rw [Measure.dirac_prod,Measure.map_map (by fun_prop) measurable_prodMk_left]
    simp [Function.comp_def]
  have hh := occupation_local_marginal (a:=a) (Measure.dirac (0:E)) (D:=0) (by norm_num) (by simp) hη hT hu
  simpa only [hz] using hh

end DiffusionLower.CurrentManuscript
