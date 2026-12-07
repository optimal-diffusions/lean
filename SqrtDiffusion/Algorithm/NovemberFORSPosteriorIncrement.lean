import SqrtDiffusion.Channel.PosteriorCentering
import SqrtDiffusion.Posterior.GaussianHypercontractivity

/-! An intrinsic exponential moment for the posterior-mean increment on a
true heat bridge. On conditioning on the colder observation, the second
Gaussian noise is independent of the latent signal. Jensen against the
colder posterior reduces the increment to the checked hotter posterior
centering bound, without an ambient-dimension estimate. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

def reheat (u v : ℝ) (z w : E) : E :=
  Real.exp (v-u) • z + Real.sqrt (1-Real.exp (v-u)^2) • w

theorem reheat_joint (μ : Measure E) [IsProbabilityMeasure μ]
    {u v : ℝ} (hvu : v≤u) :
    ((jointLaw μ u).prod (stdGaussian E)).map (fun p : (E × E) × E =>
      (reheat u v p.1.1 p.2,p.1.2)) = jointLaw μ v := by
  let G := stdGaussian E
  let ρ := Real.exp (v-u)
  let σ := Real.sqrt (1-ρ^2)
  have hr1 : ρ ≤ 1 := by
    dsimp only [ρ]
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (sub_nonpos.mpr hvu)
  have hr0 : 0 ≤ ρ := (Real.exp_pos _).le
  have hrot : ρ^2+σ^2=1 := by
    dsimp only [σ]
    have hs : ρ^2 ≤ 1 := by
      simpa only [pow_two,one_mul] using mul_le_mul hr1 hr1 hr0 (zero_le_one : (0:ℝ) ≤ 1)
    rw [Real.sq_sqrt (sub_nonneg.mpr hs)]
    ring
  let s : E × E → E × E := fun p => (Real.exp u • p.1+p.2,p.1)
  let t : (E × E) × E → E × E := fun p => (reheat u v p.1.1 p.2,p.1.2)
  let y : E × E → E × E := fun p => (Real.exp v • p.1+p.2,p.1)
  let A : (E × E) × E ≃ᵐ E × (E × E) := MeasurableEquiv.prodAssoc
  let mix : E × E → E := fun w => ρ • w.1+σ • w.2
  let B : E × (E × E) → E × E := Prod.map id mix
  have hm : MeasurePreserving mix (G.prod G) G :=
    SqrtDiffusion.Posterior.measurePreserving_gaussianMix ρ σ hrot
  have hA : MeasurePreserving A ((μ.prod G).prod G) (μ.prod (G.prod G)) :=
    measurePreserving_prodAssoc μ G G
  have hB : MeasurePreserving B (μ.prod (G.prod G)) (μ.prod G) :=
    (MeasurePreserving.id μ).prod hm
  have hy : Measurable y := by dsimp only [y]; fun_prop
  have hs : Measurable s := by dsimp only [s]; fun_prop
  have ht : Measurable t := by dsimp only [t,reheat]; fun_prop
  have he : t ∘ Prod.map s id = y ∘ (B ∘ A) := by
    funext w
    change (ρ • (Real.exp u • w.1.1+w.1.2)+σ • w.2,w.1.1) =
      (Real.exp v • w.1.1+(ρ • w.1.2+σ • w.2),w.1.1)
    have hscalar : ρ*Real.exp u = Real.exp v := by
      dsimp only [ρ]
      rw [← Real.exp_add,sub_add_cancel]
    rw [smul_add,smul_smul,hscalar,add_assoc]
  rw [jointLaw_eq_map,jointLaw_eq_map]
  change (((μ.prod G).map s).prod G).map t = (μ.prod G).map y
  have hMap : ((μ.prod G).map s).prod G = ((μ.prod G).prod G).map (Prod.map s id) := by
    simpa only [Measure.map_id] using Measure.map_prod_map (μ.prod G) G hs (measurable_id : Measurable (id : E → E))
  rw [hMap,Measure.map_map ht (hs.prodMap measurable_id),he]
  have h := (hB.comp hA).map_eq
  rw [← Measure.map_map hy (hB.comp hA).measurable,h]

set_option maxHeartbeats 800000 in
theorem posteriorIncrement_pointwise (μ : Measure E) [IsProbabilityMeasure μ]
    (u v : ℝ) (zc zh : E) :
    ‖Real.exp (v-u) • posteriorMean μ u zc - posteriorMean μ v zh‖^2 ≤
      ∫ x, ‖Real.exp v • x-posteriorMean μ v zh‖^2 ∂posterior μ u zc := by
  let ν : Measure E := posterior μ u zc
  let _ : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (posterior μ u zc))
  let a := posteriorMean μ v zh
  let F := fun x : E => Real.exp v • x - a
  have hm : MemLp (fun x : E => Real.exp v • x) 2 ν := (memLp_posterior_nat μ u zc 2).const_smul (Real.exp v)
  have hF : MemLp F 2 ν := hm.sub (memLp_const a)
  have hiF : Integrable F ν := hF.integrable (by norm_num)
  have hiSq : Integrable (fun x => ‖F x‖^2) ν := hF.integrable_norm_pow'
  have hnorm := norm_integral_le_integral_norm (μ := (ν : Measure E)) (f := F)
  have hJ := (convexOn_pow (𝕜 := ℝ) 2).map_integral_le
    (continuous_pow 2).continuousOn isClosed_Ici
    (Filter.Eventually.of_forall (fun x => norm_nonneg (F x))) hiF.norm hiSq
  have hI : (∫ x, F x ∂ν) = Real.exp (v-u) • posteriorMean μ u zc - a := by
    have hiL : Integrable (fun x : E => Real.exp v • x) ν := hm.integrable (by norm_num)
    dsimp only [F]
    rw [integral_sub hiL (integrable_const _),integral_const,probReal_univ,one_smul,
      posteriorMean_eq_smul_integral,integral_smul,smul_smul,← Real.exp_add,sub_add_cancel]
  rw [hI] at hnorm
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans hJ

end SqrtDiffusion.Channel
