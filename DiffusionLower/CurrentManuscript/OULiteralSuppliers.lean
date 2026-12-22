import DiffusionLower.CurrentManuscript.OUCanonicalLaw

/-! Initial entropy and literal stationary OU equation on the absolute source interval. -/
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
namespace DiffusionLower.CurrentManuscript
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem occupation_initial_gaussian_entropy_exp (μ : Measure E) [IsProbabilityMeasure μ]
    {D : ℝ} (hD : 0≤D)
    (hm : (∫⁻x,ENNReal.ofReal (‖x‖^2) ∂μ)≤ENNReal.ofReal D) (a : ℝ) :
    klDiv (outputLaw μ a) (stdGaussian E)≤ENNReal.ofReal (exp (2*a)*D/2) := by
  have he : (exp a)^2=exp (2*a) := by rw [pow_two,← exp_add]; congr 1; ring
  simpa only [he] using occupation_initial_gaussian_entropy μ hD hm a

theorem occupation_zero_prior_output (u : ℝ) :
    outputLaw (Measure.dirac (0:E)) u=stdGaussian E := by
  unfold outputLaw scaledOutput
  rw [Measure.dirac_prod,Measure.map_map (by fun_prop) measurable_prodMk_left]
  simp [Function.comp_def]

theorem occupation_ou_reference_equation {η a b : ℝ} (hη : 0≤η) (hab : a≤b)
    (p : E × VectorPath a b ι) (t : Icc a b) :
    let X := reverseSolutionPath (Measure.dirac (0:E)) (D:=0) (by norm_num) (by simp) hη hab p
    X t=p.1+sqrt (2*η) • (p.2 t-p.2 ⟨a,le_rfl,hab⟩)+
      ∫u in a..t.val,-(η • forcingExtension hab X u) := by
  intro X
  simpa only [occupation_zero_prior_drift] using
    reverseSolutionPath_equation (Measure.dirac (0:E)) (D:=0) (by norm_num) (by simp) hη hab p t

theorem occupation_ou_reference_stationary {η a b : ℝ} (hη : 0≤η) (hab : a≤b)
    (t : Icc a b) :
    ((stdGaussian E).prod (vectorPathLaw hab ι)).map
      (fun p => reverseSolutionPath (Measure.dirac (0:E)) (D:=0) (by norm_num) (by simp) hη hab p t)=
      stdGaussian E := by
  simpa only [occupation_zero_prior_output] using
    reverseSolutionPath_eval_law (Measure.dirac (0:E)) (D:=0) (by norm_num) (by simp) hη hab t

end DiffusionLower.CurrentManuscript
