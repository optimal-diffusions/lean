import SqrtDiffusion.November.ReplicaOffDiagonal
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {I ι : Type*} [Fintype I] [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

def replicaSharedLaw (I ι : Type*) [Fintype I] [Fintype ι] : Measure (I→EuclideanSpace ℝ ι) :=
  let G := stdGaussian (EuclideanSpace ℝ ι)
  (G.prod (Measure.pi (fun _ : I => G))).map
    (fun z i => sqrt 2 • z.1+sqrt ((2*(Fintype.card I:ℝ)-4)) • z.2 i)

theorem replica_same_law [DecidableEq I] (card : 2≤Fintype.card I) :
    replicaSumLaw (ι:=ι) (replicaOffEdge (I:=I)) Finset.univ.toList=replicaSharedLaw I ι := by
  classical
  let G := stdGaussian E
  let P := Measure.pi fun _ : I => G
  let C := replicaColumn (ι:=ι) (fun _ : I => sqrt 2)
  let s := sqrt ((2*(Fintype.card I:ℝ)-4))
  let D : (I→E)→L[ℝ](I→E) := s • ContinuousLinearMap.id ℝ _
  have eq : replicaSharedLaw I ι=(G.map C) ∗ (P.map D) := by
    rw [Measure.conv,Measure.map_prod_map G P C.continuous.measurable D.continuous.measurable,
      Measure.map_map (by fun_prop) (C.continuous.measurable.prodMap D.continuous.measurable)]
    rfl
  rw [eq]
  apply Measure.ext_of_charFunDual
  ext L
  rw [replica_char,Finset.sum_map_toList,replica_off_energy card,charFunDual_conv,
    charFunDual_map,charFunDual_map,charFunDual_stdGaussian]
  change _ = _ * charFunDual (Measure.pi (fun _ : I => G)) (L.comp D)
  rw [charFunDual_pi]
  have single i : (L.comp D).comp (ContinuousLinearMap.single ℝ (fun _ : I => E) i) =
      s • L.comp (replicaSingle i) := by
    ext g
    change L (s • replicaSingle i g) = s • L (replicaSingle i g)
    exact map_smul L _ _
  simp_rw [single,show G=stdGaussian E from rfl,charFunDual_stdGaussian]
  rw [←Complex.exp_sum,←Complex.exp_add]
  congr 1
  simp only [Complex.ofReal_add,Complex.ofReal_sum,Complex.ofReal_pow,neg_add_rev,
    ←Finset.sum_neg_distrib,←Finset.sum_div,C,s]
  ring

theorem replica_shared_product (f : I→E→ℝ≥0∞) (mf : ∀ i,Measurable (f i)) :
    (∫⁻ x,∏ i,f i (x i) ∂replicaSharedLaw I ι)=
      ∫⁻ g,∏ i,(∫⁻ w,f i (sqrt 2 • g+sqrt ((2*(Fintype.card I:ℝ)-4)) • w) ∂stdGaussian E)
        ∂stdGaussian E := by
  classical
  let G := stdGaussian E
  let P := Measure.pi (fun _ : I => G)
  let s := sqrt ((2*(Fintype.card I:ℝ)-4))
  rw [replicaSharedLaw,lintegral_map (by fun_prop) (by fun_prop),lintegral_prod _ (by fun_prop)]
  apply lintegral_congr
  intro g
  let F := fun i w => f i (sqrt 2 • g+s • w)
  have mF i : Measurable (F i) := by dsimp [F];fun_prop
  have ind := iIndepFun_pi (μ:=fun _ : I => G) (X:=F) (fun i => (mF i).aemeasurable)
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ ind (fun i => (mF i).comp (measurable_pi_apply i))]
  apply Finset.prod_congr rfl
  intro i _
  exact ((measurePreserving_eval (fun _ : I => G) i).lintegral_comp (mF i))

theorem replica_shared_row (card : 2≤Fintype.card I) (f : E→ℝ≥0∞) (mf : Measurable f) (i : I) :
    (∫⁻ x,f (x i) ∂replicaSharedLaw I ι)=
      ∫⁻ w,f (sqrt (2+(2*(Fintype.card I:ℝ)-4)) • w) ∂stdGaussian E := by
  let G := stdGaussian E
  let s := sqrt ((2*(Fintype.card I:ℝ)-4))
  rw [replicaSharedLaw,lintegral_map (by fun_prop) (by fun_prop),lintegral_prod _ (by fun_prop)]
  have row g : (∫⁻ x : I→E,f (sqrt 2 • g+s • x i) ∂Measure.pi (fun _ : I => G))=
      ∫⁻ w,f (sqrt 2 • g+s • w) ∂G :=
    (measurePreserving_eval (fun _ : I => G) i).lintegral_comp (f:=fun w => f (sqrt 2 • g+s • w)) (by fun_prop)
  trans ∫⁻ g,(∫⁻ w,f (sqrt 2 • g+s • w) ∂G) ∂G
  · exact lintegral_congr row
  have c0 : 0≤2*(Fintype.card I:ℝ)-4 := by
    have : (2:ℝ)≤Fintype.card I := by exact_mod_cast card
    linarith
  have law := window_gaussian_add G (fun g : E => sqrt 2 • g) (by fun_prop) (a:=2)
    (b:=(2*(Fintype.card I:ℝ)-4)) (by norm_num) c0 rfl
  have eq := congrArg (fun μ => ∫⁻ w,f w ∂μ) law
  change (∫⁻ w,f w ∂(G.prod G).map (fun z => sqrt 2 • z.1+s • z.2)) = _ at eq
  rw [lintegral_map mf (by fun_prop),lintegral_map mf (by fun_prop),lintegral_prod _ (by fun_prop)] at eq
  exact eq
end SqrtDiffusion.November
