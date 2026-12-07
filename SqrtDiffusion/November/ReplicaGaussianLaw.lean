import SqrtDiffusion.November.ReplicaGaussianProduct
import Mathlib.Probability.Independence.Integration

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {I J ι : Type*} [Fintype I] [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem replica_char (w : J→I→ℝ) (l : List J) (L : StrongDual ℝ (I→E)) :
    charFunDual (replicaSumLaw w l) L =
      Complex.exp (-(↑((l.map fun j => ‖L.comp (replicaColumn (w j))‖^2).sum) : ℂ)/2) := by
  induction l with
  | nil => simp [replicaSumLaw]
  | cons j l ih =>
    let T := replicaColumn (ι:=ι) (w j)
    have eq : replicaSumLaw w (j::l) = (replicaSumLaw w l) ∗ ((stdGaussian E).map T) := by
      have m := Measure.map_prod_map (replicaSumLaw (ι:=ι) w l) (stdGaussian E) measurable_id T.continuous.measurable
      rw [Measure.map_id] at m
      rw [replicaSumLaw,Measure.conv,m,
        Measure.map_map (by fun_prop) (measurable_id.prodMap T.continuous.measurable)]
      rfl
    rw [eq,charFunDual_conv,ih,charFunDual_map,charFunDual_stdGaussian,←Complex.exp_add]
    congr 1
    simp only [List.map_cons,List.sum_cons,Complex.ofReal_add,Complex.ofReal_pow,T]
    ring

def replicaEdge [DecidableEq I] (p : I×I) (i : I) : ℝ :=
  (if i=p.1 then 1 else 0)+(if i=p.2 then 1 else 0)

def replicaSingle [DecidableEq I] (i : I) : E →L[ℝ] (I→E) :=
  ContinuousLinearMap.single ℝ (fun _ : I => E) i

theorem replica_sq_integral (L : StrongDual ℝ E) :
    (∫ g,(L g)^2 ∂stdGaussian E)=‖L‖^2 := by
  have h := variance_eq_integral (μ:=stdGaussian E) L.continuous.measurable.aemeasurable
  rw [variance_dual_stdGaussian,integral_strongDual_stdGaussian] at h
  simpa only [sub_zero] using h.symm

theorem replica_edge_scalar (a : I→ℝ) :
    (∑ p : I×I,(a p.1+a p.2)^2)=2*(∑ i,a i)^2+2*(Fintype.card I:ℝ)*∑ i,a i^2 := by
  simp_rw [Fintype.sum_prod_type,add_sq,Finset.sum_add_distrib]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Finset.mul_sum,←Finset.sum_mul]
  ring

theorem replica_edge_energy [DecidableEq I] (L : StrongDual ℝ (I→E)) :
    (∑ p : I×I, ‖L.comp (replicaColumn (replicaEdge p))‖^2) =
      ‖L.comp (replicaColumn (fun _ => sqrt 2))‖^2 +
        ∑ i, ‖(sqrt (2*(Fintype.card I:ℝ))) • (L.comp (replicaSingle i))‖^2 := by
  classical
  have intg (u : StrongDual ℝ E) : Integrable (fun g => (u g)^2) (stdGaussian E) :=
    (memLp_two_iff_integrable_sq u.continuous.measurable.aestronglyMeasurable).mp
      (IsGaussian.memLp_dual _ _ 2 (by simp))
  simp_rw [←replica_sq_integral]
  rw [←integral_finsetSum _ (fun i _ => intg _),←integral_finsetSum _ (fun i _ => intg _),
    ←integral_add (intg _) (integrable_finsetSum _ (fun _ _ => intg _))]
  apply integral_congr_ae
  filter_upwards with g
  let a := fun i => L (replicaSingle i g)
  have edge (p : I×I) : replicaColumn (replicaEdge p) g=replicaSingle p.1 g+replicaSingle p.2 g := by
    ext1 i
    simp only [replicaColumn,ContinuousLinearMap.pi_apply,smul_apply,
      ContinuousLinearMap.id_apply,replicaEdge,add_smul,Pi.add_apply,replicaSingle]
    by_cases hi : i=p.1 <;> by_cases hj : i=p.2 <;> simp [hi,hj,Pi.single_apply,eq_comm]
  have one : replicaColumn (ι:=ι) (fun _ : I => sqrt 2) g=sqrt 2 • ∑ i,replicaSingle i g := by
    ext1 i
    simp [replicaColumn,replicaSingle,Finset.sum_apply,Pi.single_apply]
  simp_rw [ContinuousLinearMap.comp_apply,edge,map_add,one,map_smul,map_sum,
    smul_apply,ContinuousLinearMap.comp_apply,smul_eq_mul,mul_pow]
  change (∑ p : I×I,(a p.1+a p.2)^2)= _
  rw [replica_edge_scalar,sq_sqrt (by norm_num),sq_sqrt (by positivity),Finset.mul_sum]
end SqrtDiffusion.November
