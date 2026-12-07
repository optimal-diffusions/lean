import SqrtDiffusion.November.PersistenceResidualMoment
import SqrtDiffusion.November.PersistenceResidualNumerator

open MeasureTheory ProbabilityTheory Real Set Function
open SqrtDiffusion.Diffusion SqrtDiffusion.Channel
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- This form needs the centered exponential moment propagated by the
regular-flow-neighborhood corollary, without a lagged score-regularity event. -/
theorem persistence_denominator_of_centered_exp (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {u a γ K : ℝ} (x c g : E) (ha : 0≤a) (hγ : 0<γ) (small : a*K≤2*γ) :
    let U := posteriorFluctuation π₀ u x
    let ν := posterior π₀ u x
    Integrable (fun t => exp (γ*‖U t‖^2)) ν →
    (∫ t,exp (γ*‖U t‖^2) ∂ν)≤exp K →
    ‖persistenceTiltMean π₀ u a x c g‖≤3*‖persistenceTiltNumerator π₀ u a x c g‖ := by
  intro U ν ie em
  let S := ∫ t,‖U t‖^2 ∂ν
  let W := fun t => windowTilt a (c-posteriorMean π₀ u x) g (U t)
  let Z := ∫ t,exp (W t) ∂ν
  have lp : MemLp U 2 ν := memLp_posteriorFluctuation π₀ u x 2
  have sj : exp (γ*S)≤exp K := by
    apply le_trans _ em
    dsimp only [S];rw [←integral_const_mul]
    exact convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
      (ae_of_all _ fun _ => mem_univ _) (lp.norm.integrable_sq.const_mul _) ie
  have bnd : a*S≤2 := by
    apply le_of_mul_le_mul_left (a:=γ) _ hγ
    nlinarith only [mul_le_mul_of_nonneg_left (exp_le_exp.mp sj) ha,small]
  have mU : Measurable U := by unfold U posteriorFluctuation;fun_prop
  have lo := (window_tilt_normalizer ν U mU lp (integral_posteriorFluctuation π₀ u x) a
    (c-posteriorMean π₀ u x) g ha).2
  have hZ : exp (-1)≤Z := (exp_le_exp.mpr (show -1≤ -a*S/2 by linarith)).trans lo
  have id : persistenceTiltMean π₀ u a x c g=Z⁻¹ • persistenceTiltNumerator π₀ u a x c g := by
    unfold persistenceTiltMean persistenceTiltNumerator
    rw [integral_tilted,←integral_smul]
    apply integral_congr_ae
    filter_upwards with t
    rw [smul_smul,div_eq_inv_mul]
  have iz := inv_anti₀ (exp_pos _) hZ
  rw [←exp_neg,neg_neg] at iz
  rw [id,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ((exp_pos _).le.trans hZ))]
  exact mul_le_mul_of_nonneg_right (iz.trans exp_one_lt_three.le) (norm_nonneg _)

theorem persistence_gaussian_moment_budget {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F N : Ω → E) (mf : AEStronglyMeasurable F μ) {q A B K : ℝ}
    (hq : 1≤q) (hA : 0≤A) (hB : 0≤B) (mN : MemLp N (ENNReal.ofReal q) μ)
    (nb : lpNorm N (ENNReal.ofReal q) μ≤K) (point : ∀ g,‖F g‖≤A*‖N g‖+B) :
    (∫ g,‖F g‖^q ∂μ)≤(A*K+B)^q := by
  let k := ENNReal.ofReal q
  have pq : 0<q := lt_of_lt_of_le zero_lt_one hq
  have hk : 1≤k := by simpa only [k,←ENNReal.ofReal_one] using (ENNReal.ofReal_le_ofReal hq)
  have pn : k≠0 := (ENNReal.ofReal_pos.mpr pq).ne'
  have mn : MemLp (fun g => A*‖N g‖) k μ := mN.norm.const_mul _
  have mc : MemLp (fun _ : Ω => B) k μ := memLp_const _
  have bn := lpNorm_mono_real (f:=F) (mn.add mc) point
  have tri := lpNorm_add_le (g:=fun _ : Ω => B) mn hk
  have eq : lpNorm (fun g => A*‖N g‖) k μ=A*lpNorm N k μ := by
    change lpNorm (A • (fun g => ‖N g‖)) k μ=_
    rw [lpNorm_const_smul,lpNorm_norm mN.aestronglyMeasurable];simp [Real.norm_of_nonneg hA]
  have bal : lpNorm F k μ≤A*K+B := by
    apply (bn.trans tri).trans
    rw [eq,lpNorm_const pn (by infer_instance : NeZero μ).out,probReal_univ,one_rpow,mul_one,Real.norm_of_nonneg hB]
    exact add_le_add (mul_le_mul_of_nonneg_left nb hA) le_rfl
  rw [lpNorm_eq_integral_norm_rpow_toReal pn ENNReal.ofReal_ne_top mf,ENNReal.toReal_ofReal pq.le] at bal
  have le := rpow_le_rpow (rpow_nonneg (integral_nonneg (fun g => rpow_nonneg (norm_nonneg (F g)) q)) _) bal pq.le
  rwa [rpow_inv_rpow (integral_nonneg (fun g => rpow_nonneg (norm_nonneg (F g)) q)) pq.ne'] at le

end SqrtDiffusion.November
