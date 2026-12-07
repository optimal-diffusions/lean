import SqrtDiffusion.November.CorrectedDriverLocalTest

set_option warningAsError true
set_option maxHeartbeats 1200000
open MeasureTheory ProbabilityTheory Real Set Filter Metric Function
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal Topology NNReal InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November.CorrectedDriver
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Physical channel integration by parts for bounded tests Lipschitz on each
ball. The only derivative integrability input is the *sum* of the coordinate
fluxes, which allows the directionally scaled stopped covariance estimate. -/
theorem physical_spatial_stein_on_balls (π₀ : Measure E) [IsProbabilityMeasure π₀] (hπ : MemLp id 2 π₀)
    (u : ℝ) (W : E→ℝ) (cW : Continuous W) {B : ℝ} (hb : ∀ x,‖W x‖≤B)
    (loc : ∀ R : ℝ,∃ L,LipschitzOnWith L W (closedBall 0 R)) :
    let Q := outputLaw π₀ u
    let e := EuclideanSpace.basisFun ι ℝ
    let V := fun x => W x*(posteriorFisherInformation π₀ u x-operatorTrace (posteriorCovariance π₀ u x))
    let Y := fun x => W x*covarianceEnergy π₀ u x
    let X := fun x => ∑ i,lineDeriv ℝ W x (e i)*posteriorSteinCoordinate π₀ u x (e i)
    Integrable X Q → (∫ x,Y x ∂Q)=(∫ x,V x ∂Q)-(∫ x,X x ∂Q) := by
  classical
  intro Q e V Y X ix
  let A := fun i x => posteriorSteinCoordinate π₀ u x (e i)
  let H := fun i x => W x*A i x
  let bulk := fun x => Y x-V x+X x
  have wmul {f : E→ℝ} (hi : Integrable f Q) : Integrable (fun x => W x*f x) Q :=
    hi.bdd_mul cW.aestronglyMeasurable (ae_of_all _ hb)
  have iY : Integrable Y Q := wmul (integrable_covarianceEnergy π₀ u)
  have iV : Integrable V Q := wmul ((integrable_posteriorFisherInformation π₀ u).sub (integrable_trace_posteriorCovariance π₀ u))
  have iH (i : ι) : Integrable (H i) Q := wmul (integrable_posteriorSteinCoordinate π₀ u (e i) (e.norm_eq_one i))
  have ib : Integrable bulk Q := (iY.sub iV).add ix
  have result := spatial_cutoff_limit Q e H bulk ib iH
  suffices zero : ∫ x,bulk x ∂Q=0 by
    change (∫ x,Y x-V x+X x ∂Q)=0 at zero
    have idiff : Integrable (fun x => Y x-V x) Q := iY.sub iV
    rw [integral_add idiff ix,integral_sub iY iV] at zero
    linarith
  apply result
  intro χ hc hs
  obtain ⟨K,lip⟩ := cutoff_lipschitz W χ hb loc hc hs
  obtain ⟨L,lipχ⟩ := hc.lipschitzWith_of_hasCompactSupport hs one_ne_zero
  obtain ⟨M,bd⟩ := hs.isCompact.bddAbove_image hc.continuous.norm.continuousOn
  have bχ (x : E) : ‖χ x‖≤max M 0 := by
    by_cases hx : x∈tsupport χ
    · exact (bd ⟨x,hx,rfl⟩).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx,norm_zero];exact le_max_right _ _
  have bW (x : E) : ‖χ x*W x‖≤max M 0*B := (norm_mul ..).trans_le (mul_le_mul (bχ x) (hb x) (norm_nonneg _) (le_max_right _ _))
  have row := physical_spatial_stein π₀ hπ u (fun x => χ x*W x) lip bW
  let dχ := fun i x => fderiv ℝ χ x (e i)
  let right := fun i x => dχ i x*H i x
  have ir (i : ι) : Integrable (right i) Q := by
    have c : Continuous (dχ i) := (hc.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y:=e i))
    apply (iH i).bdd_mul c.aestronglyMeasurable (c:=(L:ℝ))
    filter_upwards with x
    have h := (fderiv ℝ χ x).le_opNorm (e i)
    rw [e.norm_eq_one,mul_one] at h
    exact h.trans (norm_fderiv_le_of_lipschitz ℝ lipχ)
  have mulχ {f : E→ℝ} (hi : Integrable f Q) : Integrable (fun x => χ x*f x) Q :=
    hi.bdd_mul hc.continuous.aestronglyMeasurable (ae_of_all _ bχ)
  have cross :
      (∫ x, ∑ i,lineDeriv ℝ (fun x => χ x*W x) x (e i)*A i x ∂Q)=
        (∫ x,χ x*X x ∂Q)+∑ i,∫ x,right i x ∂Q := by
    rw [←integral_finsetSum Finset.univ (fun i _ => ir i),←integral_add (mulχ ix) (integrable_finsetSum Finset.univ (fun i _ => ir i))]
    apply integral_congr_ae
    filter_upwards [differentiable_ae_local_channel π₀ u W loc] with x dx
    change _=χ x*∑ i,lineDeriv ℝ W x (e i)*A i x + ∑ i,right i x
    rw [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have d1 := ((hc.differentiable one_ne_zero x).hasFDerivAt.hasLineDerivAt (e i))
    have d2 := dx.hasFDerivAt.hasLineDerivAt (e i)
    have prod : HasLineDerivAt ℝ (fun x => χ x*W x) ((fderiv ℝ χ x (e i))*W x+χ x*(fderiv ℝ W x (e i))) x (e i) := by
      simpa only [zero_smul,add_zero,Pi.mul_def,HasLineDerivAt] using d1.mul d2
    rw [prod.lineDeriv,d2.lineDeriv]
    dsimp only [right,H,dχ];ring
  change (∫ x,χ x*W x*covarianceEnergy π₀ u x ∂Q)=
    (∫ x,χ x*W x*(posteriorFisherInformation π₀ u x-operatorTrace (posteriorCovariance π₀ u x)) ∂Q)-
    (∫ x,∑ i,lineDeriv ℝ (fun x => χ x*W x) x (e i)*A i x ∂Q) at row
  simp_rw [mul_assoc] at row
  rw [cross] at row
  change (∫ x,χ x*Y x ∂Q)=(∫ x,χ x*V x ∂Q)-((∫ x,χ x*X x ∂Q)+∑ i,∫ x,right i x ∂Q) at row
  have eq (x : E) : χ x*bulk x=χ x*Y x-χ x*V x+χ x*X x := by dsimp [bulk];ring
  simp_rw [eq]
  have idiff : Integrable (fun x => χ x*Y x-χ x*V x) Q := (mulχ iY).sub (mulχ iV)
  rw [integral_add idiff (mulχ ix),integral_sub (mulχ iY) (mulχ iV)]
  change _= -∑ i,∫ x,right i x ∂Q
  linarith

end SqrtDiffusion.November.CorrectedDriver
