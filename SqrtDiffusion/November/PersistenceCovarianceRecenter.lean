import SqrtDiffusion.November.PersistenceRetainedSecondMoment
open MeasureTheory Real Set SqrtDiffusion.Channel
open scoped InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "Mat" => EuclideanSpace ℝ (ι×ι)

/-- Recentering a positive posterior decreases the Frobenius norm of its
raw second-moment tensor. The estimate is dimension free. -/
theorem persistence_covariance_recenter {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (W : Ω→E) (lp : MemLp W 2 ν) (center : (∫ x,W x ∂ν)=0) (a : E) :
    ‖∫ x,persistenceOuter (W x) ∂ν‖≤‖∫ x,persistenceOuter (W x+a) ∂ν‖ := by
  let A := ∫ x,persistenceOuter (W x) ∂ν
  let B := ∫ x,persistenceOuter (W x+a) ∂ν
  have tensor {f : Ω→E} (hf : MemLp f 2 ν) : Integrable (fun x => persistenceOuter (f x)) ν :=
    hf.norm.integrable_sq.mono' (persistence_outer_measurable.aemeasurable.comp_aemeasurable hf.aemeasurable |>.aestronglyMeasurable)
      (ae_of_all _ fun x => (persistence_outer_norm _).le)
  have i0 := tensor lp
  have i1 : Integrable (fun x => persistenceOuter (W x+a)) ν := tensor (f:=fun x => W x+a) (lp.add (memLp_const a))
  have iw := lp.integrable (by norm_num)
  have cmp (y : E) : ⟪persistenceOuter y,A⟫_ℝ≤⟪persistenceOuter y,B⟫_ℝ := by
    have h0 : ⟪persistenceOuter y,A⟫_ℝ=∫ x,⟪y,W x⟫_ℝ^2 ∂ν := by
      rw [←integral_inner (𝕜:=ℝ) i0];simp_rw [persistence_outer_inner]
    have h1 : ⟪persistenceOuter y,B⟫_ℝ=∫ x,(⟪y,W x⟫_ℝ+⟪y,a⟫_ℝ)^2 ∂ν := by
      rw [←integral_inner (𝕜:=ℝ) i1];simp only [persistence_outer_inner,inner_add_right]
    have sub x : (⟪y,W x⟫_ℝ+⟪y,a⟫_ℝ)^2=⟪y,W x⟫_ℝ^2+((2*⟪y,a⟫_ℝ)*⟪y,W x⟫_ℝ)+⟪y,a⟫_ℝ^2 := by ring
    have iq := (lp.const_inner (𝕜:=ℝ) y).integrable_sq
    have ic := (iw.const_inner (𝕜:=ℝ) y).const_mul (2*⟪y,a⟫_ℝ)
    rw [h0,h1]
    simp_rw [sub]
    have iz : Integrable (fun x => ⟪y,W x⟫_ℝ^2+(2*⟪y,a⟫_ℝ)*⟪y,W x⟫_ℝ) ν := iq.add ic
    rw [integral_add iz (integrable_const (⟪y,a⟫_ℝ^2)),integral_add iq ic,integral_const_mul,
      integral_inner (𝕜:=ℝ) iw,center,inner_zero_right,mul_zero,add_zero,integral_const,probReal_univ,one_smul]
    linarith only [sq_nonneg ⟪y,a⟫_ℝ]
  have ord : ⟪A,A⟫_ℝ≤⟪B,A⟫_ℝ := by
    calc
      _ = ∫ x,⟪A,persistenceOuter (W x)⟫_ℝ ∂ν := (integral_inner (𝕜:=ℝ) i0 A).symm
      _ ≤ ∫ x,⟪B,persistenceOuter (W x)⟫_ℝ ∂ν := integral_mono (i0.const_inner A) (i0.const_inner B)
        (fun x => by simpa only [real_inner_comm A,real_inner_comm B] using cmp (W x))
      _ = _ := integral_inner (𝕜:=ℝ) i0 B
  have h := ord.trans (real_inner_le_norm B A)
  rw [real_inner_self_eq_norm_sq] at h
  by_contra! bad
  change ‖B‖<‖A‖ at bad
  nlinarith only [h,mul_pos (sub_pos.mpr bad) ((norm_nonneg _).trans_lt bad)]

omit [Fintype ι] in
theorem persistence_outer_smul (c : ℝ) (x : E) : persistenceOuter (c • x)=c^2 • persistenceOuter x := by
  ext i
  change (c*x i.1)*(c*x i.2)=c^2*(x i.1*x i.2)
  ring
end SqrtDiffusion.November
