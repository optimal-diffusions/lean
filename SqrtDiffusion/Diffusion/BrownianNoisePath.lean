import SqrtDiffusion.Diffusion.BrownianVectorRestriction
import SqrtDiffusion.Diffusion.BrownianSpatialLaw

/-! # Arbitrary real noise amplitudes, with full-path factorization -/
noncomputable section
namespace SqrtDiffusion.Diffusion.Brownian
open MeasureTheory ProbabilityTheory Set

variable {ι : Type*} [Fintype ι] {a b c d : ℝ}

def noisePathLaw (hab : a ≤ b) (ι : Type*) [Fintype ι] (σ : ℝ) : Measure (VectorPath a b ι) :=
  (vectorPathLaw hab ι).map (fun w => σ • w)

instance (hab : a ≤ b) (σ : ℝ) : IsProbabilityMeasure (noisePathLaw hab ι σ) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

theorem noisePathLaw_zero (hab : a ≤ b) : noisePathLaw hab ι 0 = Measure.dirac 0 := by
  have he : (fun w : VectorPath a b ι => (0:ℝ) • w) = fun _ => 0 :=
    funext (fun w => zero_smul ℝ w)
  rw [noisePathLaw,he]
  simp

theorem noisePathLaw_one (hab : a ≤ b) : noisePathLaw hab ι 1 = vectorPathLaw hab ι := by
  simp [noisePathLaw]

theorem noisePathLaw_singleton (a σ : ℝ) :
    noisePathLaw (le_refl a) ι σ = Measure.dirac 0 := by
  rw [noisePathLaw,vectorPathLaw_singleton,Measure.map_dirac]
  congr 1
  ext t i
  exact mul_zero σ

theorem noisePathLaw_empty [IsEmpty ι] (hab : a ≤ b) (σ : ℝ) :
    noisePathLaw hab ι σ = Measure.dirac 0 := by
  have he : (id : VectorPath a b ι → VectorPath a b ι) = fun _ => 0 := by
    funext w
    exact Subsingleton.elim _ _
  calc
    _ = (noisePathLaw hab ι σ).map id := Measure.map_id.symm
    _ = _ := by rw [he]; simp

theorem noisePathLaw_initial (hab : a ≤ b) (σ : ℝ) :
    ∀ᵐ w ∂noisePathLaw hab ι σ, w ⟨a,le_rfl,hab⟩ = 0 := by
  apply (ae_map_iff (by fun_prop)
    ((isClosed_eq (continuous_eval_const _) continuous_const).measurableSet)).mpr
  filter_upwards [vectorPathLaw_initial (ι := ι) hab] with w hw
  simp only [ContinuousMap.smul_apply,hw,smul_zero]

theorem noisePathLaw_centeredRestriction (hac : a ≤ c) (hdb : d ≤ b) (hcd : c ≤ d)
    (hab : a ≤ b) (σ : ℝ) :
    (noisePathLaw hab ι σ).map (vectorCenteredRestriction hac hdb hcd) = noisePathLaw hcd ι σ := by
  rw [noisePathLaw,Measure.map_map (measurable_vectorCenteredRestriction hac hdb hcd) (by fun_prop)]
  calc
    _ = ((vectorPathLaw hab ι).map (vectorCenteredRestriction hac hdb hcd)).map (fun w => σ • w) := by
      rw [Measure.map_map (by fun_prop) (measurable_vectorCenteredRestriction hac hdb hcd)]
      congr 1
      funext w
      ext t i
      simp [vectorCenteredRestriction,forcingRestriction_apply,smul_sub]
    _ = _ := by rw [vectorPathLaw_centeredRestriction]; rfl

theorem noisePathLaw_cut (hac : a ≤ c) (hcb : c ≤ b) (σ : ℝ) :
    (noisePathLaw (hac.trans hcb) ι σ).map
      (fun w => (vectorPast (a := a) hcb w,vectorFuture hac hcb w)) =
      (noisePathLaw hac ι σ).prod (noisePathLaw hcb ι σ) := by
  have hm : Measurable (fun w : VectorPath a b ι =>
      (vectorPast (a := a) hcb w,vectorFuture hac hcb w)) :=
    (measurable_vectorPast hcb).prodMk (measurable_vectorFuture hac hcb)
  rw [noisePathLaw,Measure.map_map hm (by fun_prop)]
  calc
    _ = ((vectorPathLaw (hac.trans hcb) ι).map
        (fun w => (vectorPast (a := a) hcb w,vectorFuture hac hcb w))).map
        (Prod.map (fun w => σ • w) (fun w => σ • w)) := by
      rw [Measure.map_map (by fun_prop) hm]
      congr 1
      funext w
      apply Prod.ext
      · ext t i
        rfl
      · ext t i
        simp [vectorFuture,forcingRestriction_apply,smul_sub]
    _ = _ := by
      rw [vectorPathLaw_cut]
      exact (Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)).symm

end SqrtDiffusion.Diffusion.Brownian
