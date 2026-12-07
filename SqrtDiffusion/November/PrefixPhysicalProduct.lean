import SqrtDiffusion.November.PrefixValueMoments

open MeasureTheory ProbabilityTheory Set Real
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open SqrtDiffusion.Diffusion.ProgressiveAverage
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November.SamePathPrefix

/-- Restart the finite-variation product at a physical time a, using a centered
compensator. The two clocks on [a,t] are ordinary functions of the same path. -/
theorem centered_occupation_product (f v d : ℝ → ℝ) (hf : Continuous f) (hv : Continuous v) (hd : Continuous d)
    (hp : ∀ x, 0≤f x) (a t rate q : ℝ) (hr : 0≤rate) :
    let g := fun x ↦ f (a+x)
    let W := fun x ↦ occupationWeight g rate q (x-a)
    let w := fun x ↦ occupationSpeed g rate q (x-a)
    let M := fun x ↦ v x-v a-∫ u in a..x, d u
    W t*v t-W a*v a=(∫ u in a..t, W u*d u+w u*v u)+(W t*M t-∫ u in a..t, w u*M u) := by
  intro g W w M
  let shift := fun x : ℝ ↦ a+x
  have cs : Continuous shift := continuous_const.add continuous_id
  let L := fun x ↦ v a+(∫ u in 0..x, d (shift u))
  have cd := hd.comp cs
  have cL : Continuous L := continuous_const.add (intervalIntegral.differentiable_integral_of_continuous (a := 0) cd).continuous
  have dl x : HasDerivAt L (d (shift x)) x := (intervalIntegral.integral_hasDerivAt_right (cd.intervalIntegrable _ _)
    cd.aestronglyMeasurable.stronglyMeasurableAtFilter cd.continuousAt).const_add _
  let m := fun x ↦ v (shift x)-L x
  have eq x : m x=M (shift x) := by
    simp only [m,L,shift,M,intervalIntegral.integral_comp_add_left,add_zero];ring
  have ck := forward_clipped_product g (hf.comp cs) (fun _ ↦ hp _) rate q hr 0 (t-a) (v ∘ shift) L (d ∘ shift) m
    cL.continuousOn (fun x _ ↦ (dl x).hasDerivWithinAt) (cd.intervalIntegrable _ _) ((hv.comp cs).sub cL).continuousOn
    (fun x _ ↦ by dsimp only [m,Function.comp_apply];ring)
  let B := fun u ↦ W u*d u+w u*v u
  let A := fun u ↦ w u*M u
  have bw x : occupationWeight g rate q x=W (shift x) := by simp [W,shift]
  have sw x : occupationSpeed g rate q x=w (shift x) := by simp [w,shift]
  simp only [Function.comp_apply,eq,bw,sw] at ck
  change W (a+(t-a))*v (a+(t-a))-W (a+0)*v (a+0)=
    (∫ x in 0..t-a, B (a+x))+(W (a+(t-a))*M (a+(t-a))-W (a+0)*M (a+0)-(∫ x in 0..t-a, A (a+x))) at ck
  simp only [intervalIntegral.integral_comp_add_left,add_sub_cancel,add_zero] at ck
  simpa only [show M a=0 by simp [M],mul_zero,sub_zero] using ck

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem reverse_occupation_prefix_product (π₀ : Measure E) [IsProbabilityMeasure π₀] {D η a b : ℝ}
    (hD : 0≤D) (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D) (hη : 0≤η) (hab : a≤b)
    (ε s rate q : ℝ) (hr : 0≤rate) (t : Icc a b) (ω : E × VectorPath a b ι) :
    let Z := reverseHistoryValue π₀ hD hm hη hab (id : E → E)
    let F := fun (u : Icc a b) p ↦ sqrt (covarianceEnergy π₀ u (Z u p))
    let W := fun u p ↦ exp (min (rate*progressiveOccupation F u p) (2*q))
    let w := prefixOccupationSpeed F rate q
    let V := fun y : ℝ × E ↦ occupationPotential π₀ ε s y.1 y.2
    let M := reverseDynkinProcess π₀ hD hm hη hab (id : E → E) V (occupationGenerator π₀ η ε s)
    let z := fun u ↦ reverseHistoryExtendedValue π₀ hD hm hη hab (id : E → E) u ω
    let v := fun u ↦ V (u,z u)
    let drift := fun u ↦ intervalZero W u ω*occupationGenerator π₀ η ε s (u,z u)+intervalZero w u ω*v u
    W t ω*v t-exp (min 0 (2*q))*v a =
      (∫ u in a..t.val, drift u)+(W t ω*M t ω-(∫ u in a..t.val, intervalZero w u ω*intervalZero M u ω)) := by
  intro Z F W w V M z v drift
  let f := fun u ↦ sqrt (covarianceEnergy π₀ u (z u))
  let d := fun u ↦ occupationGenerator π₀ η ε s (u,z u)
  let m := fun x ↦ v x-v a-∫ u in a..x, d u
  let i : Icc a b := ⟨a,le_rfl,hab⟩
  have h₂ := memLp_prior_of_nn_moment π₀ hm
  have cz := continuous_reverseHistoryExtendedValue π₀ hD hm hη hab (id : E → E) ω
  have cm : Continuous (fun u : ℝ ↦ (u,z u)) := continuous_id.prodMk cz
  have cf : Continuous f := Continuous.comp (g := fun y : ℝ × E ↦ sqrt (covarianceEnergy π₀ y.1 y.2))
    (f := fun u ↦ (u,z u)) (occupation_continuous_F π₀ h₂) cm
  have cv : Continuous v := Continuous.comp (g := V) (f := fun u ↦ (u,z u)) (occupation_contDiff_potential π₀ h₂ ε s).continuous cm
  have cd : Continuous d := Continuous.comp (g := occupationGenerator π₀ η ε s) (f := fun u ↦ (u,z u)) (continuous_occupationGenerator π₀ h₂ η ε s) cm
  have zv (u : Icc a b) : z u=Z u ω := reverseHistoryExtendedValue_of_mem π₀ hD hm hη hab id u.2 ω
  have em (u : Icc a b) : m u=M u ω := by
    dsimp only [m,M,reverseDynkinProcess,dynkinIncrement,v]
    rw [zv u,show z a=Z i ω from zv i];rfl
  let g := fun x ↦ f (a+x)
  have ew (u : Icc a b) : occupationWeight g rate q (u.val-a)=W u ω :=
    by
      change exp (min (rate * ∫ r in 0..(u.val-a),g r) _) = exp (min (rate*progressiveOccupation F u ω) _)
      rw [show progressiveOccupation F u ω = ∫ r in 0..(u.val-a),g r from (same_path_clock π₀ hD hm hη hab u ω).2]
  have es (u : Icc a b) : occupationSpeed g rate q (u.val-a)=w u ω :=
    prefixOccupationSpeed_elapsed F ω f (fun u ↦ by dsimp only [f,F];rw [zv u]) rate q u
  have base : occupationWeight g rate q (a-a)=exp (min 0 (2*q)) := by simp [occupationWeight]
  have ck := centered_occupation_product f v d cf cv cd (fun _ ↦ sqrt_nonneg _) a t.val rate q hr
  have ht {x : ℝ} (hx : x∈uIcc a t.val) : x∈Icc a b := by rw [uIcc_of_le t.2.1] at hx;exact ⟨hx.1,hx.2.trans t.2.2⟩
  have de : (∫ x in a..t.val, occupationWeight g rate q (x-a)*d x+occupationSpeed g rate q (x-a)*v x)=
      ∫ x in a..t.val, drift x := by
    apply intervalIntegral.integral_congr
    intro x hx
    have on := ht hx
    simp only [drift,intervalZero,on,dite_true,←ew ⟨x,on⟩,←es ⟨x,on⟩,d]
  have me : (∫ x in a..t.val, occupationSpeed g rate q (x-a)*m x) =
      ∫ x in a..t.val, intervalZero w x ω*intervalZero M x ω := by
    apply intervalIntegral.integral_congr
    intro x hx
    have on := ht hx
    simp only [intervalZero,on,dite_true,←es ⟨x,on⟩,←em ⟨x,on⟩]
  change occupationWeight g rate q (t.val-a)*v t-occupationWeight g rate q (a-a)*v a=
    _+(occupationWeight g rate q (t.val-a)*m t-_) at ck
  rwa [ew t,base,em t,de,me] at ck

end SqrtDiffusion.November.SamePathPrefix
