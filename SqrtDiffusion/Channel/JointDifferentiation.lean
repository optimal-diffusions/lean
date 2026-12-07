import SqrtDiffusion.Channel.TimeContinuity
import Mathlib.Analysis.Normed.Operator.Prod
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
noncomputable def channelResidualDerivative (x : E) : (ℝ × E) →L[ℝ] E :=
  ContinuousLinearMap.snd ℝ ℝ E - (ContinuousLinearMap.fst ℝ ℝ E).smulRight x
lemma channelResidualDerivative_apply (x : E) (p : ℝ × E) :
    channelResidualDerivative x p = p.2 - p.1 • x := rfl
lemma norm_channelResidualDerivative_le (x : E) :
    ‖channelResidualDerivative x‖ ≤ 1 + ‖x‖ := by
  apply (norm_sub_le _ _).trans
  rw [ContinuousLinearMap.norm_smulRight_apply]
  exact add_le_add (ContinuousLinearMap.norm_snd_le ..)
    (by simp)
lemma hasFDerivAt_quadraticWeight_joint (p : ℝ × E) (x : E) :
    HasFDerivAt (fun q : ℝ × E => quadraticWeight q.1 q.2 x)
      (((-quadraticWeight p.1 p.2 x) • innerSL ℝ (p.2-p.1•x)).comp (channelResidualDerivative x)) p := by
  have hs : HasFDerivAt (fun q : ℝ × E => q.2 - q.1 • x) (channelResidualDerivative x) p :=
    (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt.sub ((ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.smul_const x)
  have h := ((hs.norm_sq.neg).mul_const (1/2)).exp
  convert h using 1
  · ext q
    simp [quadraticWeight, div_eq_mul_inv]
  · apply ContinuousLinearMap.ext
    intro q
    simp [quadraticWeight, div_eq_mul_inv, smul_smul]
    ring
lemma norm_quadraticWeight_joint_deriv_le (p : ℝ × E) (x : E) :
    ‖((-quadraticWeight p.1 p.2 x) • innerSL ℝ (p.2-p.1•x)).comp (channelResidualDerivative x)‖ ≤
      (‖p.2‖ + |p.1| * ‖x‖) * (1 + ‖x‖) := by
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  exact mul_le_mul (norm_quadraticWeight_deriv_le p.1 p.2 x)
    (norm_channelResidualDerivative_le x) (norm_nonneg _) (by positivity)

lemma hasFDerivAt_quadraticNormalizer_joint (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (p : ℝ × E) :
    HasFDerivAt (fun q : ℝ × E => quadraticNormalizer μ q.1 q.2)
      (∫ x, ((-quadraticWeight p.1 p.2 x) • innerSL ℝ (p.2-p.1•x)).comp
        (channelResidualDerivative x) ∂μ) p := by
  let A := ‖p.2‖+1
  let B := |p.1|+1
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s := Metric.ball p 1)
    (bound := fun x : E => A + (A+B)*‖x‖ + B*‖x‖^2)
    (Metric.ball_mem_nhds p (by norm_num))
  · exact Filter.Eventually.of_forall fun q => by unfold quadraticWeight; fun_prop
  · exact integrable_quadraticWeight μ p.1 p.2
  · apply Continuous.aestronglyMeasurable
    apply Continuous.clm_comp
    · unfold quadraticWeight
      fun_prop
    · exact continuous_const.sub
        (ContinuousLinearMap.smulRightL ℝ (ℝ × E) E (ContinuousLinearMap.fst ℝ ℝ E)).continuous
  · filter_upwards [] with x q hq
    apply (norm_quadraticWeight_joint_deriv_le q x).trans
    have hq' : ‖q-p‖ < 1 := by simpa [dist_eq_norm] using hq
    have ha : |q.1| ≤ B := by
      have hh := abs_add_le (q.1-p.1) p.1
      have hl := norm_fst_le (q-p)
      simp only [sub_add_cancel] at hh
      change |q.1-p.1| ≤ ‖q-p‖ at hl
      dsimp [B]
      linarith
    have hz : ‖q.2‖ ≤ A := by
      have hh := norm_add_le (q.2-p.2) p.2
      have hl := norm_snd_le (q-p)
      simp only [sub_add_cancel] at hh
      change ‖q.2-p.2‖ ≤ ‖q-p‖ at hl
      dsimp [A]
      linarith
    calc
      (‖q.2‖ + |q.1| *‖x‖)*(1+‖x‖) ≤ (A+B*‖x‖)*(1+‖x‖) := by gcongr
      _ = _ := by ring
  · exact ((integrable_const A).add ((hμ.integrable (by norm_num)).norm.const_mul (A+B))).add
      (hμ.norm.integrable_sq.const_mul B)
  · filter_upwards [] with x q _
    exact hasFDerivAt_quadraticWeight_joint q x

lemma differentiableAt_log_normalizer_joint (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (u : ℝ) (z : E) :
    DifferentiableAt ℝ (fun p : ℝ × E => Real.log (normalizer μ p.1 p.2)) (u,z) := by
  have he := (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt (x := (u,z))
  have hm := he.exp.prodMk ((ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt (x := (u,z)))
  have h := (hasFDerivAt_quadraticNormalizer_joint μ hμ (Real.exp u,z)).comp (u,z) hm
  exact (h.log (normalizer_pos μ u z).ne').differentiableAt

section CurveChain
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
lemma hasDerivAt_along_curve_of_partials {F : ℝ × V → ℝ} {Z : ℝ → V} {u : ℝ}
    {v : V} {a : ℝ} {L : V →L[ℝ] ℝ}
    (hF : DifferentiableAt ℝ F (u,Z u))
    (ht : HasDerivAt (fun t => F (t,Z u)) a u)
    (hz : HasFDerivAt (fun z => F (u,z)) L (Z u))
    (hZ : HasDerivAt Z v u) :
    HasDerivAt (fun t => F (t,Z t)) (a + L v) u := by
  let D := fderiv ℝ F (u,Z u)
  have h := hF.hasFDerivAt.comp_hasDerivAt u ((hasDerivAt_id u).prodMk hZ)
  have h1 := hF.hasFDerivAt.comp_hasDerivAt u ((hasDerivAt_id u).prodMk (hasDerivAt_const u (Z u)))
  have h2 := hF.hasFDerivAt.comp (Z u)
    ((hasFDerivAt_const u (Z u)).prodMk (hasFDerivAt_id (Z u)))
  have e1 : D (1,0) = a := h1.unique ht
  have e2 : D (0,v) = L v := by
    have he := h2.unique hz
    exact congrArg (fun M : V →L[ℝ] ℝ => M v) he
  convert h using 1
  · rfl
  change a + L v = D (1,v)
  rw [show ((1:ℝ),v) = (1,0)+(0,v) by simp, map_add, e1, e2]

end CurveChain
end SqrtDiffusion.Channel
