import SqrtDiffusion.November.PersistenceNumeratorTranslation
import Mathlib.MeasureTheory.Integral.Pi

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {I J Ω : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace Ω]

/-- Cauchy--Schwarz for a single common innovation that affects at most
two factors. All factors may be unbounded. -/
theorem replica_pair_holder (μ : Measure Ω) [IsProbabilityMeasure μ] (i j : I)
    (f : I → Ω → ℝ≥0∞) (mf : ∀ k,Measurable (f k))
    (away : ∀ k,k≠i → k≠j → ∀ w v,f k w=f k v) :
    (∫⁻ w,∏ k,f k w ∂μ)≤∏ k,(∫⁻ w,(f k w)^2 ∂μ)^(1/2:ℝ) := by
  classical
  let A := fun k => (∫⁻ w,(f k w)^2 ∂μ)^(1/2:ℝ)
  have nΩ : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  let w₀ : Ω := Classical.choice nΩ
  have flat k (hi : k≠i) (hj : k≠j) : A k=f k w₀ := by
    have eq : (fun w => f k w^2)=(fun _ => f k w₀^2) := funext fun w => congrArg (·^2) (away k hi hj w w₀)
    dsimp only [A];rw [eq,lintegral_const,measure_univ,mul_one,←ENNReal.rpow_natCast_mul]
    norm_num
  have cs (u v : Ω → ℝ≥0∞) (mu : Measurable u) (mv : Measurable v) :=
    ENNReal.lintegral_mul_le_Lp_mul_Lq μ (p:=2) (q:=2) (by rw [Real.holderConjugate_iff];norm_num) mu.aemeasurable mv.aemeasurable
  by_cases dij : i=j
  · subst j
    let s := Finset.univ.erase i
    let d := ∏ k∈s,f k w₀
    have eq w : (∏ k,f k w)=f i w*d := by
      rw [←Finset.mul_prod_erase Finset.univ (fun k => f k w) (Finset.mem_univ i)]
      congr 1;exact Finset.prod_congr rfl (fun k hk => away k (Finset.ne_of_mem_erase hk) (Finset.ne_of_mem_erase hk) _ _)
    have rhs : (∏ k,A k)=A i*d := by
      rw [←Finset.mul_prod_erase Finset.univ A (Finset.mem_univ i)]
      congr 1;exact Finset.prod_congr rfl (fun k hk => flat k (Finset.ne_of_mem_erase hk) (Finset.ne_of_mem_erase hk))
    change _≤∏ k,A k
    simp_rw [eq];rw [lintegral_mul_const _ (mf i),rhs]
    apply mul_le_mul_left
    simpa [A,Pi.mul_apply] using cs (f i) (fun _ => 1) (mf i) measurable_const
  · let s := (Finset.univ.erase i).erase j
    let d := ∏ k∈s,f k w₀
    have hj : j∈Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm dij,Finset.mem_univ _⟩
    have split (F : I → ℝ≥0∞) : (∏ k,F k)=(F i*F j)*(∏ k∈s,F k) := by
      rw [←Finset.mul_prod_erase Finset.univ F (Finset.mem_univ i),←Finset.mul_prod_erase _ F hj,mul_assoc]
    have eq w : (∏ k,f k w)=(f i w*f j w)*d := by
      rw [split];congr 1
      exact Finset.prod_congr rfl (fun k hk => away k (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)) (Finset.ne_of_mem_erase hk) _ _)
    have rhs : (∏ k,A k)=(A i*A j)*d := by
      rw [split];congr 1
      exact Finset.prod_congr rfl (fun k hk => flat k (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)) (Finset.ne_of_mem_erase hk))
    change _≤∏ k,A k
    simp_rw [eq];rw [lintegral_mul_const _ (show Measurable (fun w => f i w*f j w) from (mf i).mul (mf j)),rhs]
    apply mul_le_mul_left
    simpa only [A,Pi.mul_apply,ENNReal.rpow_two] using cs (f i) (f j) (mf i) (mf j)

end SqrtDiffusion.November
