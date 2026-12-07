import SqrtDiffusion.November.ReplicaGaussianLaw
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {I ι : Type*} [Fintype I] [Fintype ι] [DecidableEq I]
local notation "E" => EuclideanSpace ℝ ι

def replicaOffEdge (p : I×I) (i : I) : ℝ :=
  if p.1=p.2 then 0 else replicaEdge p i

theorem replica_off_energy (card : 2≤Fintype.card I) (L : StrongDual ℝ (I→E)) :
    (∑ p : I×I, ‖L.comp (replicaColumn (replicaOffEdge p))‖^2) =
      ‖L.comp (replicaColumn (fun _ => sqrt 2))‖^2 +
        ∑ i, ‖sqrt (2*(Fintype.card I:ℝ)-4) • L.comp (replicaSingle i)‖^2 := by
  classical
  let A := fun i => ‖L.comp (replicaSingle i)‖^2
  let B := fun p : I×I => ‖L.comp (replicaColumn (replicaEdge p))‖^2
  have diag i : L.comp (replicaColumn (replicaEdge (i,i)))=(2:ℝ) • L.comp (replicaSingle i) := by
    ext g
    change L (replicaColumn (replicaEdge (i,i)) g) = (2:ℝ) • L (replicaSingle i g)
    rw [←map_smul]
    congr 1
    ext1 j
    by_cases h : j=i
    · subst j
      simp [replicaColumn,replicaEdge,replicaSingle]
      norm_num
    · simp [replicaColumn,replicaEdge,replicaSingle,h]
  have off p : ‖L.comp (replicaColumn (replicaOffEdge p))‖^2=
      B p-(if p.1=p.2 then 4*A p.1 else 0) := by
    rcases p with ⟨i,j⟩
    by_cases h : i=j
    · subst j
      have zero : replicaColumn (ι:=ι) (replicaOffEdge (i,i))=0 := by
        ext g k;simp [replicaColumn,replicaOffEdge]
      simp [zero,B,diag,A,norm_smul,mul_pow]
      ring
    · have eq : replicaOffEdge (i,j)=replicaEdge (i,j) := funext fun k => by simp [replicaOffEdge,h]
      simp [eq,B,h]
  have c0 : 0≤2*(Fintype.card I:ℝ)-4 := by
    have : (2:ℝ)≤Fintype.card I := by exact_mod_cast card
    linarith
  simp_rw [off]
  rw [Finset.sum_sub_distrib]
  have di : (∑ p : I×I,if p.1=p.2 then 4*A p.1 else 0)=4*∑ i,A i := by
    rw [Fintype.sum_prod_type,Finset.mul_sum]
    simp
  rw [di,show (∑ p,B p)=_ from replica_edge_energy L]
  simp only [norm_smul,Real.norm_of_nonneg (sqrt_nonneg _),mul_pow,sq_sqrt c0,sq_sqrt (by positivity : 0≤2*(Fintype.card I:ℝ)),←Finset.mul_sum,A]
  ring
end SqrtDiffusion.November
