import SqrtDiffusion.November.CorrectedDriverPhysicalLimit

set_option warningAsError true
set_option maxHeartbeats 900000
open MeasureTheory ProbabilityTheory Real Set Filter Metric
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal Topology
noncomputable section
namespace SqrtDiffusion.November.CorrectedDriver
variable {ι : Type*} [Fintype ι] {a b : ℝ}
local notation "E" => EuclideanSpace ℝ ι
local notation "Ω" => E × VectorPath a b ι
variable (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]

def backIndex (N k : ℕ) : Fin (N+1) := ⟨N-k,Nat.lt_succ_of_le (Nat.sub_le _ _)⟩

def recoverNode (η : ℝ) (hab : a≤b) (n k : ℕ) (x : Fin (2^n+1)→E) : E :=
  let i := backIndex (2^n)
  (sqrt (2*η))⁻¹ • ((x (i k)-x (i 0)) - ∑ j∈Finset.range k,
    dyadicMeshWidth a b n • backwardDrift π₀ η (node hab n (i j)) (x (i j)))

theorem recoverNode_measurable (h₂ : MemLp id 2 π₀) (η : ℝ) (hab : a≤b) (n k : ℕ) :
    Measurable (recoverNode π₀ η hab n k) := by
  let i := backIndex (2^n)
  have m (j : ℕ) : Measurable (fun x : Fin (2^n+1)→E => backwardDrift π₀ η (node hab n (i j)) (x (i j))) := by
    let u : ℝ := node hab n (i j)
    let M : ℝ×E→E := fun p => posteriorMean π₀ p.1 p.2
    have mM : Measurable M := (continuous_posteriorMean_joint π₀ h₂).measurable
    have Z : Measurable (fun x : Fin (2^n+1)→E => M (u,x (i j))) :=
      mM.comp (measurable_const.prodMk (measurable_pi_apply _))
    exact Z.neg.add ((Z.sub (measurable_pi_apply _)).const_smul η)
  exact (((measurable_pi_apply (i k)).sub (measurable_pi_apply (i 0))).sub
    (Finset.measurable_fun_sum _ fun j _ => (m j).const_smul (dyadicMeshWidth a b n))).const_smul ((sqrt (2*η))⁻¹)

/-- Reading the corrected driver from the reversed comparison array returns
the original independent Wiener increment, pointwise at every mesh node. -/
theorem recover_reversedNodes {η : ℝ} (ep : 0<η) (hab : a≤b) (n k : ℕ) (hk : k≤2^n) (w : Ω) :
    recoverNode π₀ η hab n k (reversedNodes π₀ η hab n w)=
       w.2 (node hab n k)-w.2 (node hab n 0) := by
  let N := 2^n
  let g := backwardMean π₀ η hab n
  let σ := sqrt (2*η)
  let X := fun j => gaussianEuler g σ hab n j w
  let t := node hab n
  let h := dyadicMeshWidth a b n
  let i := backIndex N
  let drift := fun j => backwardDrift π₀ η (t (N-j)) (X j)
  have nz : σ≠0 := (sqrt_pos.mpr (by positivity)).ne'
  have point j (hj : j≤N) : reversedNodes π₀ η hab n w (i j)=X j := by
    have eq : ((i j).rev : ℕ)=j := by change N+1-(N-j+1)=j;omega
    change gaussianEuler g σ hab n ((i j).rev : ℕ) w=X j
    rw [eq]
  have tot j : X j-X 0=(∑ p∈Finset.range j,h • drift p)+σ • (w.2 (t j)-w.2 (t 0)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have eq : X (j+1)=X j+h • drift j+σ • (w.2 (t (j+1))-w.2 (t j)) := rfl
      rw [eq,Finset.sum_range_succ]
      simp only [smul_sub] at ih ⊢
      linear_combination (norm:=abel) ih
  have sumEq : (∑ j∈Finset.range k,h • backwardDrift π₀ η (t (i j)) (reversedNodes π₀ η hab n w (i j)))=
        ∑ j∈Finset.range k,h • drift j := by
    apply Finset.sum_congr rfl;intro j hj;rw [point j ((Finset.mem_range.mp hj).le.trans hk)];rfl
  change σ⁻¹ • ((reversedNodes π₀ η hab n w (i k)-reversedNodes π₀ η hab n w (i 0))-
    (∑ j∈Finset.range k,h • backwardDrift π₀ η (t (i j)) (reversedNodes π₀ η hab n w (i j))))=_
  rw [point k hk,point 0 (Nat.zero_le _),sumEq,tot k,add_sub_cancel_left,smul_smul,inv_mul_cancel₀ nz,one_smul]

end SqrtDiffusion.November.CorrectedDriver
