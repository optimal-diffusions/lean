import SqrtDiffusion.November.PrefixPhysicalSpeed
open MeasureTheory ProbabilityTheory Real Set Filter
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Diffusion.ProgressiveAverage
open scoped ENNReal Topology
noncomputable section
namespace SqrtDiffusion.November.SamePathPrefix
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Endpoint values and integrated drift agree on every physical sample. The
historical prefix uses subtype times and intervalZero, the cap uses elapsed time. -/
theorem prefix_path_terms (π₀ : Measure E) [IsProbabilityMeasure π₀] {D η a b : ℝ}
    (hD : 0≤D) (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D)
    (hη : 0≤η) (hab : a≤b) (rate q t : ℝ) (ht : t∈Icc 0 (b-a)) :
    let s := sqrt (1-1/64:ℝ)
    let f := rebuiltPhysicalFields π₀ hD hm hη hab s
    let j : Icc a b := ⟨a+t,by constructor <;> linarith only [ht.1,ht.2]⟩
    let x := reverseHistoryExtendedValue π₀ hD hm hη hab (id : E→E)
    let F := fun (i : Icc a b) p ↦ sqrt (covarianceEnergy π₀ i (reverseHistoryValue π₀ hD hm hη hab id i p))
    let W := fun i p ↦ exp (min (rate*progressiveOccupation F i p) (2*q))
    let w := prefixOccupationSpeed F rate q
    let v := fun r p ↦ occupationPotential π₀ (1/64) s r (x r p)
    let B := fun r p ↦ intervalZero W r p*occupationGenerator π₀ η (1/64) s (r,x r p)+intervalZero w r p*v r p
    ∀ p, W j p*v j p=f.weight rate q t p*f.potential t p ∧
      exp (min 0 (2*q))*v a p=f.weight rate q 0 p*f.potential 0 p ∧
      (∫ r in a..j.val,B r p)=∫ r in 0..t,f.drift rate q r p := by
  intro s f j x F W w v B
  have clock (r : ℝ) (i : Icc a b) (eqi : (i:ℝ)=a+r) (p : E × VectorPath a b ι) :
      progressiveOccupation F i p=∫ k in 0..r,f.speed k p := by
    have eq : i.val-a=r := by linarith
    simpa only [eq] using (same_path_clock π₀ hD hm hη hab i p).2
  have weight (r : ℝ) (i : Icc a b) (eqi : (i:ℝ)=a+r) (p : E × VectorPath a b ι) :
      W i p=f.weight rate q r p := by
    change exp (min (rate*progressiveOccupation F i p) _)=_
    rw [clock r i eqi p];rfl
  have at0 (p : E × VectorPath a b ι) : f.weight rate q 0 p=exp (min 0 (2*q)) := by
    simp only [RebuiltOccupationFields.weight,occupationWeight,intervalIntegral.integral_same,mul_zero]
  have on (r : ℝ) (mem : r∈Icc 0 t) : a+r∈Icc a b := by constructor <;> linarith only [mem.1,mem.2,ht.2]
  have row (r : ℝ) (mem : r∈Icc 0 t) (p : E × VectorPath a b ι) : B (a+r) p=f.drift rate q r p := by
    let i : Icc a b := ⟨a+r,on r mem⟩
    have ef : F i p=f.speed r p := by
      change sqrt (covarianceEnergy π₀ (a+r) _)=sqrt (covarianceEnergy π₀ (a+r) _)
      simp only [forcingExtension_of_mem hab _ (on r mem)]
      rfl
    change intervalZero W (a+r) p*_+intervalZero w (a+r) p*v (a+r) p=_
    simp only [intervalZero,on r mem,dite_true]
    change W i p*f.generator r p+prefixOccupationSpeed F rate q i p*f.potential r p=_
    rw [weight r i rfl p]
    simp only [prefixOccupationSpeed,clock r i rfl p,ef,RebuiltOccupationFields.drift,RebuiltOccupationFields.slope]
    split
    next lt =>
      have we : f.weight rate q r p=exp (rate*∫ u in 0..r,f.speed u p) := by
        exact congrArg exp (min_eq_left lt.le)
      rw [we]; ring
    next => ring
  have integr (p : E × VectorPath a b ι) :
      (∫ r in a..j.val,B r p)=∫ r in 0..t,f.drift rate q r p := by
    have shifted := intervalIntegral.integral_comp_add_left (a:=0) (b:=t) (fun r ↦ B r p) a
    rw [add_zero] at shifted
    apply shifted.symm.trans
    exact intervalIntegral.integral_congr (fun r mem ↦ row r ((uIcc_of_le ht.1) ▸ mem) p)
  have initVal (p : E × VectorPath a b ι) : v a p=f.potential 0 p := by
    change occupationPotential π₀ _ s a (x a p)=occupationPotential π₀ _ s (a+0) (x (a+0) p)
    rw [add_zero]
  have terminalVal (p : E × VectorPath a b ι) : v j p=f.potential t p := rfl
  have left (p : E × VectorPath a b ι) : W j p*v j p = f.weight rate q t p*f.potential t p := by rw [weight t j rfl,terminalVal]
  have initial (p : E × VectorPath a b ι) : exp (min 0 (2*q))*v a p = f.weight rate q 0 p*f.potential 0 p := by rw [at0,initVal]
  exact fun p ↦ ⟨left p,initial p,integr p⟩
end SqrtDiffusion.November.SamePathPrefix
