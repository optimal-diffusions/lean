import SqrtDiffusion.November.PersistenceJointTransport

open MeasureTheory ProbabilityTheory Real Set SqrtDiffusion.Channel
open scoped ENNReal InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Physical expectation of the Gaussian change-of-variables remainder,
from P1 on the original retained starts. -/
theorem transport_remainder_charge (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {s K w B : ℝ} (S : Set E) (hS : MeasurableSet S) (good : S⊆startP1 π₀ s K)
    (hw : w∈Icc 0 (1/32:ℝ)) :
    let Z := transportObservation (ι:=ι) s
    (∫⁻ p in Z ⁻¹' S,ENNReal.ofReal (exp (B+w*‖posteriorFluctuation π₀ s (Z p) p.1‖^2))
      ∂π₀.prod (stdGaussian E))≤ENNReal.ofReal (exp (B+32*w*K)) := by
  intro Z
  let U := fun p : E×E => posteriorFluctuation π₀ s p.1 p.2
  have mU : Measurable U := (measurable_posteriorFluctuation π₀).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  rw [←transport_joint_restrict π₀ s S hS (fun p => ENNReal.ofReal (exp (B+w*‖U p‖^2))) (by fun_prop)]
  calc
    _ ≤ ∫⁻ _ in S,ENNReal.ofReal (exp (B+32*w*K)) ∂outputLaw π₀ s := by
      apply setLIntegral_mono' hS
      intro z hz
      have integ := (startP1_nominal_moment π₀ (good hz) hw.2).1
      simp_rw [exp_add B,ENNReal.ofReal_mul (exp_pos B).le]
      rw [lintegral_const_mul _ (by fun_prop : Measurable (fun t => ENNReal.ofReal (exp (w*‖U (z,t)‖^2))))]
      apply mul_le_mul_right
      rw [←ofReal_integral_eq_lintegral_ofReal integ (ae_of_all _ fun _ => (exp_pos _).le)]
      exact ENNReal.ofReal_le_ofReal (transport_start_exp π₀ (good hz) hw)
    _ ≤ _ := by simpa using (setLIntegral_le_lintegral S (fun _ : E => ENNReal.ofReal (exp (B+32*w*K))) (μ:=outputLaw π₀ s))

/-- One signed Gaussian estimate, under the original start law and
posterior. Inputs are local derivative, injectivity and quadratic energy
bounds. The integrated transport estimate is a conclusion. -/
theorem transport_signed_moment (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {s K k w B : ℝ} (S : Set E) (hS : MeasurableSet S) (good : S⊆startP1 π₀ s K)
    (hw : w∈Icc 0 (1/32:ℝ)) (v : E×E→E) (D : E×E→E→L[ℝ]E)
    (q : E×E→ℝ) (mv : Measurable v) (mD : Measurable D) (mq : Measurable q)
    (small : ∀ z∈S,∀ x,‖(-k) • D (z,x)‖≤1/2)
    (der : ∀ x g,exp s • x+g∈S → HasFDerivWithinAt (fun y => v (exp s • x+y,x))
      (D (exp s • x+g,x)) {y | exp s • x+y∈S} g)
    (inj : ∀ x,InjOn (fun g => g-k • v (exp s • x+g,x)) {g | exp s • x+g∈S})
    (quad : ∀ z∈S,∀ x,k*q (z,x)+k^2*‖v (z,x)‖^2/2+2*transportHS ((-k) • D (z,x))≤
      B+w*‖posteriorFluctuation π₀ s z x‖^2) :
    (∫⁻ z in S,(∫⁻ x,ENNReal.ofReal (exp (k*(⟪z-exp s • x,v (z,x)⟫_ℝ-operatorTrace (D (z,x))+q (z,x))/2))
      ∂posterior π₀ s z) ∂outputLaw π₀ s)≤1+ENNReal.ofReal (exp (B+32*w*K)) := by
  let Z := transportObservation (ι:=ι) s
  let P := π₀.prod (stdGaussian E)
  let Evt := Z ⁻¹' S
  let J := fun p => ContinuousLinearMap.id ℝ E+(-k) • D p
  have mJ : Measurable J := by dsimp only [J];fun_prop
  have dz x g (hg : exp s • x+g∈S) : HasFDerivWithinAt (fun y => y-k • v (exp s • x+y,x))
      (J (exp s • x+g,x)) {y | exp s • x+y∈S} g := by
    have eJ : J (exp s • x+g,x)=ContinuousLinearMap.id ℝ E-k • D (exp s • x+g,x) := by
      ext1 y
      change y+(-k) • D (exp s • x+g,x) y=y-k • D (exp s • x+g,x) y
      module
    rw [eJ]
    exact (hasFDerivWithinAt_id _ _).sub ((der x g hg).const_smul k)
  have area := transport_joint_area π₀ s k S hS v J mv mJ dz inj
  have rem := transport_remainder_charge (B:=B) π₀ S hS good hw
  let F := fun p : E×E => ENNReal.ofReal (exp (k*(⟪p.1-exp s • p.2,v p⟫_ℝ-operatorTrace (D p)+q p)/2))
  have mF : Measurable F := by dsimp [F];fun_prop
  rw [transport_joint_restrict π₀ s S hS F mF]
  let A := fun p : E×E => ENNReal.ofReal (exp (k*⟪p.2,v (Z p,p.1)⟫_ℝ-k^2*‖v (Z p,p.1)‖^2/2)*|(J (Z p,p.1)).toLinearMap.det|)
  let R := fun p : E×E => ENNReal.ofReal (exp (B+w*‖posteriorFluctuation π₀ s (Z p) p.1‖^2))
  have charge : (∫⁻ p in Evt,F (Z p,p.1) ∂P)≤∫⁻ p in Evt,A p+R p ∂P := by
    apply setLIntegral_mono' (hS.preimage (by change Measurable (fun p : E×E => exp s • p.1+p.2);fun_prop))
    intro p hp
    let u := (Z p,p.1)
    let y := exp (k*(⟪p.2,v u⟫_ℝ-operatorTrace (D u)+q u)/2)
    let a := exp (k*⟪p.2,v u⟫_ℝ-k^2*‖v u‖^2/2)*|(J u).toLinearMap.det|
    let r := exp (B+w*‖posteriorFluctuation π₀ s (Z p) p.1‖^2)
    have a0 : 0≤a := mul_nonneg (exp_pos _).le (abs_nonneg _)
    have yy : y^2≤a*r := by
      dsimp only [y];rw [←exp_nat_mul];push_cast
      rw [show 2*(k*(⟪p.2,v u⟫_ℝ-operatorTrace (D u)+q u)/2)=k*(⟪p.2,v u⟫_ℝ-operatorTrace (D u)+q u) by ring]
      exact (persistence_signed_point p.2 (v u) (D u) k (q u) (small _ hp _)).trans
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (quad _ hp _)) a0)
    have yr : y≤a+r := by
      apply (sq_le_sq₀ (exp_pos _).le (add_nonneg a0 (exp_pos _).le)).mp
      nlinarith only [yy,sq_nonneg a,sq_nonneg r,mul_nonneg a0 (exp_pos _ : 0<r).le]
    have eq : Z p-exp s • p.1=p.2 := by dsimp [Z,transportObservation];abel
    change ENNReal.ofReal (exp (k*(⟪Z p-exp s • p.1,v u⟫_ℝ-operatorTrace (D u)+q u)/2))≤ENNReal.ofReal a+ENNReal.ofReal r
    rw [eq,←ENNReal.ofReal_add a0 (exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal yr
  have mZ : Measurable Z := by change Measurable (fun p : E×E => exp s • p.1+p.2);fun_prop
  have mU : Measurable (fun p : E×E => posteriorFluctuation π₀ s (Z p) p.1) :=
    (measurable_posteriorFluctuation π₀).comp ((measurable_const.prodMk mZ).prodMk measurable_fst)
  have mR : Measurable R := by dsimp [R];fun_prop (disch := assumption)
  apply charge.trans
  rw [lintegral_add_right _ mR]
  exact add_le_add area rem
end SqrtDiffusion.November
