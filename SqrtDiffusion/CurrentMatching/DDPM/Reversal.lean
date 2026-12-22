import SqrtDiffusion.CurrentMatching.DDPM.GaussianPathLaw

/-! Exact reversal of a continuous Brownian path on any finite interval. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set WithLp
namespace SqrtDiffusion.CurrentMatching.DDPM
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
variable {ι : Type*} [Fintype ι] {a b : ℝ}
local instance ddpmReversalDecidableEq : DecidableEq ι:=Classical.decEq ι

def reversalNode (_hab : a≤b) (t : Icc a b) : Icc a b:=
  ⟨a+b-t,by constructor <;> linarith [t.property.1,t.property.2]⟩

theorem continuous_reversalNode (hab : a≤b) : Continuous (reversalNode hab) := by
  apply Continuous.subtype_mk
  exact continuous_const.sub continuous_subtype_val

def reversePath (hab : a≤b) (w : VectorPath a b ι) : VectorPath a b ι:=
  ⟨fun t => w ⟨b,hab,le_rfl⟩-w (reversalNode hab t),
    continuous_const.sub (w.continuous.comp (continuous_reversalNode hab))⟩

theorem measurable_reversePath (hab : a≤b) : Measurable (reversePath (ι:=ι) hab) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)

theorem reversePath_gaussian (hab : a≤b) (N : ℕ) (times : Fin N → Icc a b) (coords : Fin N → ι) :
    HasGaussianLaw (fun w : VectorPath a b ι => fun k => reversePath hab w (times k) (coords k))
      (vectorPathLaw hab ι) := by
  let idx:=Fin N × Bool
  let node : idx → Icc a b:=fun k => if k.2 then ⟨b,hab,le_rfl⟩ else reversalNode hab (times k.1)
  let coord : idx → ι:=fun k => coords k.1
  let L : (idx → ℝ) →L[ℝ] (Fin N → ℝ):=ContinuousLinearMap.pi (fun k =>
    (ContinuousLinearMap.proj (k,true) : (idx → ℝ) →L[ℝ] ℝ)-ContinuousLinearMap.proj (k,false))
  have H:=(spatialValues_hasGaussianLaw hab node coord).map_fun L
  convert H using 1
  funext w k
  rfl

theorem reversePath_mean (hab : a≤b) (t : Icc a b) (i : ι) :
    (∫ w : VectorPath a b ι,reversePath hab w t i ∂vectorPathLaw hab ι)=0 := by
  change (∫ w : VectorPath a b ι,w ⟨b,hab,le_rfl⟩ i-w (reversalNode hab t) i ∂vectorPathLaw hab ι)=0
  rw [integral_sub (spatial_eval_hasGaussianLaw hab _ i).integrable
    (spatial_eval_hasGaussianLaw hab _ i).integrable,spatial_eval_mean,spatial_eval_mean,sub_self]

theorem reversePath_covariance (hab : a≤b) (s t : Icc a b) (i j : ι) :
    cov[fun w : VectorPath a b ι => reversePath hab w s i,
      fun w : VectorPath a b ι => reversePath hab w t j;vectorPathLaw hab ι]=
      if i=j then min ((s:ℝ)-a) ((t:ℝ)-a) else 0 := by
  change cov[fun w : VectorPath a b ι => w ⟨b,hab,le_rfl⟩ i-w (reversalNode hab s) i,
    fun w : VectorPath a b ι => w ⟨b,hab,le_rfl⟩ j-w (reversalNode hab t) j;vectorPathLaw hab ι]=_
  rw [covariance_fun_sub_fun_sub (spatial_eval_hasGaussianLaw hab _ i).memLp_two
    (spatial_eval_hasGaussianLaw hab _ i).memLp_two (spatial_eval_hasGaussianLaw hab _ j).memLp_two
    (spatial_eval_hasGaussianLaw hab _ j).memLp_two]
  simp only [spatial_eval_covariance,reversalNode]
  by_cases hij : i=j
  · simp only [hij,ite_true]
    rw [min_self,min_eq_right (by linarith [t.property.1] : a+b-(t:ℝ)-a≤b-a),
      min_eq_left (by linarith [s.property.1] : a+b-(s:ℝ)-a≤b-a)]
    rcases le_total (s:ℝ) (t:ℝ) with hst | hts
    · rw [min_eq_right (by linarith : a+b-(t:ℝ)-a≤a+b-(s:ℝ)-a),min_eq_left (by linarith : (s:ℝ)-a≤(t:ℝ)-a)]
      ring
    · rw [min_eq_left (by linarith : a+b-(s:ℝ)-a≤a+b-(t:ℝ)-a),min_eq_right (by linarith : (t:ℝ)-a≤(s:ℝ)-a)]
      ring
  · simp only [hij,ite_false,sub_zero,add_zero]

theorem reversePath_law (hab : a≤b) :
    (vectorPathLaw hab ι).map (reversePath hab)=vectorPathLaw hab ι :=
  map_eq_vectorPathLaw_of_gaussian hab _ (reversePath hab) (measurable_reversePath hab)
    (reversePath_gaussian hab) (reversePath_mean hab) (reversePath_covariance hab)

end SqrtDiffusion.CurrentMatching.DDPM
