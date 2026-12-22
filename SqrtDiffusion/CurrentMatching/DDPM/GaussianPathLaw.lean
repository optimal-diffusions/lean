import SqrtDiffusion.Diffusion.BrownianSpatialLaw
import SqrtDiffusion.Diffusion.ContinuousPathLawExt

/-! A reusable finite-dimensional characterization of the actual continuous
Brownian path law, retaining repeated times and coordinates. -/
noncomputable section
open MeasureTheory ProbabilityTheory WithLp Set
namespace SqrtDiffusion.CurrentMatching.DDPM
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {a b : ℝ}
local instance : DecidableEq ι:=Classical.decEq ι

theorem map_eq_vectorPathLaw_of_gaussian (hab : a≤b) (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → VectorPath a b ι) (hX : Measurable X)
    (hG : ∀ N (times : Fin N → Icc a b) (coords : Fin N → ι),
      HasGaussianLaw (fun omega k => X omega (times k) (coords k)) P)
    (hMean : ∀ (t : Icc a b) i,(∫ omega,X omega t i ∂P)=0)
    (hCov : ∀ (s t : Icc a b) i j,
      cov[fun omega => X omega s i,fun omega => X omega t j;P]=
        if i=j then min ((s:ℝ)-a) ((t:ℝ)-a) else 0) :
    P.map X=vectorPathLaw hab ι := by
  classical
  apply continuousPathLaw_ext
  intro I
  let J:=I × ι
  let e : Fin (Fintype.card J) ≃ J:=(Fintype.equivFin J).symm
  let times (k : Fin (Fintype.card J)) : Icc a b:=(e k).1.val
  let coords (k : Fin (Fintype.card J)) : ι:=(e k).2
  let L (v : EuclideanSpace ℝ (Fin (Fintype.card J))) : I → EuclideanSpace ℝ ι:=
    fun i => toLp 2 (fun j => v (e.symm (i,j)))
  have hL : Measurable L := by
    apply Measurable.of_eval
    intro i
    apply (MeasurableEquiv.toLp 2 (ι → ℝ)).measurable.comp
    apply Measurable.of_eval
    intro j
    exact (measurable_pi_apply _).comp (MeasurableEquiv.toLp 2 _).symm.measurable
  have hTuple : P.map (fun omega => toLp 2 (fun k => X omega (times k) (coords k)))=
      multivariateGaussian 0 (spatialTimeMatrix times coords) := by
    apply gaussian_vector_law (hG _ times coords) (spatialTimeMatrix_posSemidef hab times coords)
    · intro k
      exact hMean _ _
    · intro k l
      exact hCov _ _ _ _
  rw [← vectorPathLaw_finite_values hab times coords] at hTuple
  have hTupleMeas : Measurable (fun omega => toLp 2 (fun k => X omega (times k) (coords k))):=
    (MeasurableEquiv.toLp 2 _).measurable.comp (Measurable.of_eval (fun k =>
      (PiLp.continuous_apply 2 (fun _ : ι => ℝ) (coords k)).measurable.comp
        ((ContinuousMap.measurable_eval (times k)).comp hX)))
  have hEvalMeas : Measurable (fun w : VectorPath a b ι => toLp 2 (fun k => w (times k) (coords k))):=
    (MeasurableEquiv.toLp 2 _).measurable.comp (Measurable.of_eval (fun k =>
      (PiLp.continuous_apply 2 (fun _ : ι => ℝ) (coords k)).measurable.comp (ContinuousMap.measurable_eval (times k))))
  have H:=congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin (Fintype.card J))) => μ.map L) hTuple
  rw [Measure.map_map hL hTupleMeas,Measure.map_map hL hEvalMeas] at H
  have hI : Measurable (fun w : VectorPath a b ι => I.restrict (w : Icc a b → EuclideanSpace ℝ ι)):=
    Measurable.of_eval (fun i : I => ContinuousMap.measurable_eval i.val)
  rw [Measure.map_map hI hX]
  convert H using 1 <;> congr 1 <;> funext w i <;> apply PiLp.ext <;> intro j <;>
    simp [L,times,coords]

end SqrtDiffusion.CurrentMatching.DDPM
