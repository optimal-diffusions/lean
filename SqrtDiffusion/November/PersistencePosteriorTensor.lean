import SqrtDiffusion.November.PersistencePhysicalRetention
open MeasureTheory Real Set SqrtDiffusion.Channel
open scoped InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "Mat" => EuclideanSpace ℝ (ι×ι)

/-- Vectorize a rank-one second moment in the canonical orthonormal coordinates. -/
def persistenceOuter (x : E) : Mat := WithLp.toLp 2 (fun i => x i.1*x i.2)

theorem persistence_outer_inner (x y : E) : ⟪persistenceOuter x,persistenceOuter y⟫_ℝ=⟪x,y⟫_ℝ^2 := by
  simp only [PiLp.inner_apply,Real.inner_apply,persistenceOuter,Fintype.sum_prod_type,
    pow_two,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem persistence_outer_norm (x : E) : ‖persistenceOuter x‖=‖x‖^2 := by
  have h := persistence_outer_inner x x
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (sq_nonneg _)).mp h

omit [Fintype ι] in
theorem persistence_outer_measurable : Measurable (persistenceOuter : E→Mat) := by
  unfold persistenceOuter
  fun_prop

/-- Bounded nonnegative weights are contractive in the norm of the
second-moment tensor because its pairwise inner products are squares. -/
theorem persistence_positive_kernel_dominated {Ω F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (ν : Measure Ω) (T : Ω→F) (iT : Integrable T ν) (positive : ∀ x y,0≤⟪T x,T y⟫_ℝ)
    (w : Ω→ℝ) (mw : Measurable w) {M : ℝ} (M0 : 0≤M) (bounds : ∀ x,w x∈Icc 0 M) :
    Integrable (fun x => w x • T x) ν ∧ ‖∫ x,w x • T x ∂ν‖≤M*‖∫ x,T x ∂ν‖ := by
  let A := ∫ x,w x • T x ∂ν
  let B := ∫ x,T x ∂ν
  have iw : Integrable (fun x => w x • T x) ν := (iT.norm.const_mul M).mono'
    (mw.aestronglyMeasurable.smul iT.aestronglyMeasurable) (ae_of_all _ fun x => by
      rw [norm_smul,Real.norm_of_nonneg (bounds x).1];exact mul_le_mul_of_nonneg_right (bounds x).2 (norm_nonneg _))
  have ax (x : Ω) : 0≤⟪T x,A⟫_ℝ := by
    dsimp only [A]
    rw [←integral_inner iw]
    exact integral_nonneg fun y => by rw [real_inner_smul_right];exact mul_nonneg (bounds y).1 (positive x y)
  have inner : ⟪A,A⟫_ℝ ≤ M*⟪A,B⟫_ℝ := by
    calc
      _ = ∫ x,⟪A,w x • T x⟫_ℝ ∂ν := (integral_inner (𝕜:=ℝ) iw A).symm
      _ ≤ ∫ x,M*⟪A,T x⟫_ℝ ∂ν := by
        apply integral_mono (iw.const_inner A) ((iT.const_inner A).const_mul _)
        intro x
        change ⟪A,w x • T x⟫_ℝ≤M*⟪A,T x⟫_ℝ
        rw [real_inner_smul_right]
        exact mul_le_mul_of_nonneg_right (bounds x).2 (by rw [real_inner_comm];exact ax x)
      _ = _ := by rw [integral_const_mul,integral_inner iT]
  rw [real_inner_self_eq_norm_sq] at inner
  have ord := inner.trans (mul_le_mul_of_nonneg_left (real_inner_le_norm A B) M0)
  refine ⟨iw,?_⟩
  change ‖A‖≤M*‖B‖
  by_contra! h
  have pos : 0<‖A‖ := (mul_nonneg M0 (norm_nonneg B)).trans_lt h
  nlinarith only [ord,mul_pos (sub_pos.mpr h) pos]

/-- The vector norm of the unweighted physical tensor is exactly the
Frobenius norm in the manuscript's low-covariance event. -/
theorem persistence_posterior_outer_norm (π₀ : Measure E) [IsProbabilityMeasure π₀] (hπ : MemLp id 2 π₀)
    (s : ℝ) (z : E) :
    let U := posteriorFluctuation π₀ s z
    let T := fun x => persistenceOuter (U x)
    let ν := posterior π₀ s z
    Integrable T ν ∧ ‖∫ x,T x ∂ν‖=sqrt (covarianceEnergy π₀ s z) := by
  intro U T ν
  let e := EuclideanSpace.basisFun ι ℝ
  have mU : Measurable U := by
    convert (measurable_posteriorFluctuation π₀).comp (show Measurable (fun x : E => ((s,z),x)) by fun_prop) using 1
    rfl
  have iT : Integrable T ν := ((memLp_posteriorFluctuation π₀ s z 2).norm.integrable_sq).mono'
    (persistence_outer_measurable.comp mU).aestronglyMeasurable (ae_of_all _ fun x => (persistence_outer_norm (U x)).le)
  refine ⟨iT,?_⟩
  have coord (i j : ι) : (∫ x,T x ∂ν) (i,j)=(posteriorCovariance π₀ s z (e i)) j := by
    let ev := EuclideanSpace.proj (𝕜:=ℝ) (ι:=ι×ι) (i,j)
    have h := ev.integral_comp_comm iT
    change (∫ x,T x ∂ν) (i,j)=(posteriorCovariance π₀ s z (e i)) j
    calc
      _ = ∫ x,(U x) i*(U x) j ∂ν := h.symm
      _ = ⟪posteriorCovariance π₀ s z (e i),e j⟫_ℝ := by
        rw [posteriorCovariance_inner_eq_integral π₀ s z hπ]
        simp [e,U,ν,posteriorFluctuation]
      _ = _ := by simp [e]
  have h : ‖∫ x,T x ∂ν‖^2=covarianceEnergy π₀ s z := by
    rw [EuclideanSpace.real_norm_sq_eq,covarianceEnergy_eq_sum_norm_sq,Fintype.sum_prod_type]
    simp_rw [coord,EuclideanSpace.real_norm_sq_eq]
    rfl
  rw [←h,sqrt_sq (norm_nonneg _)]
end SqrtDiffusion.November
