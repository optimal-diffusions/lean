import SqrtDiffusion.November.ReplicaPairHolder

open MeasureTheory ProbabilityTheory Real Set Function
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {I J ι : Type*} [Fintype I] [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

def replicaColumn (v : I → ℝ) : E →L[ℝ] (I → E) :=
  ContinuousLinearMap.pi (fun i => v i • ContinuousLinearMap.id ℝ E)

def replicaSumLaw (w : J → I → ℝ) : List J → Measure (I → E)
  | [] => Measure.dirac 0
  | j::l => ((replicaSumLaw w l).prod (stdGaussian E)).map (fun z => z.1+replicaColumn (w j) z.2)

instance replicaSumLaw_prob (w : J → I → ℝ) (l : List J) : IsProbabilityMeasure (replicaSumLaw (ι:=ι) w l) := by
  induction l with
  | nil => exact Measure.dirac.isProbabilityMeasure
  | cons j l ih => exact (Measure.isProbabilityMeasure_map_iff (by fun_prop : Measurable
      (fun z : (I→E) × E => z.1+replicaColumn (w j) z.2)).aemeasurable).mpr inferInstance

theorem replica_cons_test (w : J → I → ℝ) (j : J) (l : List J)
    (f : (I→E) → ℝ≥0∞) (mf : Measurable f) :
    (∫⁻ x,f x ∂replicaSumLaw w (j::l))=∫⁻ x,(∫⁻ g,f (x+replicaColumn (w j) g) ∂stdGaussian E) ∂replicaSumLaw w l := by
  rw [replicaSumLaw,lintegral_map mf (by fun_prop),lintegral_prod _ (by fun_prop)]

/-- Repeated two-factor Cauchy--Schwarz for Gaussian innovations on the
edges of an arbitrary finite multigraph. Each vertex has its own test and
each edge may use different scalar weights at its endpoints. -/
theorem replica_graph_holder [DecidableEq I] (w : J → I → ℝ) (l : List J)
    (sparse : ∀ j∈l,∃ i k : I, ∀ h,h≠i → h≠k → w j h=0)
    (f : I → E → ℝ≥0∞) (mf : ∀ i,Measurable (f i)) :
    (∫⁻ x,∏ i,f i (x i) ∂replicaSumLaw w l)≤
      ∏ i,(∫⁻ x,(f i (x i))^2 ∂replicaSumLaw w l)^(1/2:ℝ) := by
  classical
  induction l generalizing f with
  | nil =>
    have m : Measurable (fun x : I→E => ∏ i,f i (x i)) := by fun_prop
    simp only [replicaSumLaw,lintegral_dirac' _ m]
    apply le_of_eq
    apply Finset.prod_congr rfl
    intro i _
    rw [lintegral_dirac' _ (by fun_prop),←ENNReal.rpow_natCast_mul]
    norm_num
  | cons j l ih =>
    let G := stdGaussian E
    let F := fun i (x : E) => (∫⁻ g,(f i (x+w j i • g))^2 ∂G)^(1/2:ℝ)
    have mF i : Measurable (F i) := by
      have m : Measurable (fun z : E×E => (f i (z.1+w j i • z.2))^2) := by fun_prop
      exact m.lintegral_prod_right.pow_const _
    obtain ⟨i,k,edge⟩ := sparse j List.mem_cons_self
    have inner (x : I→E) : (∫⁻ g,∏ h,f h (x h+w j h • g) ∂G)≤∏ h,F h (x h) := by
      apply replica_pair_holder G i k _ (fun h => by fun_prop)
      intro h hi hk u v
      rw [edge h hi hk,zero_smul,zero_smul]
    rw [replica_cons_test _ _ _ _ (by fun_prop)]
    apply (lintegral_mono inner).trans
    have main := ih (fun k hk => sparse k (List.mem_cons_of_mem _ hk)) F mF
    apply main.trans_eq
    apply Finset.prod_congr rfl
    intro h _
    rw [replica_cons_test _ _ _ _ (by fun_prop)]
    congr 1
    apply lintegral_congr
    intro x
    dsimp only [F]
    rw [←ENNReal.rpow_mul_natCast]
    norm_num
    rfl
end SqrtDiffusion.November
