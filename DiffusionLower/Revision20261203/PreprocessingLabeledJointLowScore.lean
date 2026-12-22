import DiffusionLower.Revision20261203.PreprocessingLabeledLowScore
import DiffusionLower.Revision20261203.PreprocessingLabeledBorelField

/-! Full low-variance physical score bound via conditional Jensen,
then an exact average over original source laws and their gate tails. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Set
open scoped ENNReal BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1600000

variable {I : Type*} [Fintype I] [Nonempty I] {r m M : ℕ}

def labeledLowVarianceError (m L : ℕ) (a R t E : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (R^2/t)*
    (ENNReal.ofReal (((L:ℝ)*Real.exp (-a/(4*t)))^2)+
      ENNReal.ofReal ((L:ℝ)*Real.exp (-a/(32*t))))+
    ENNReal.ofReal (2*E)+ENNReal.ofReal (4*m/t)*
      ENNReal.ofReal ((L:ℝ)*Real.exp (-a/(32*t)))

theorem actual_labeled_low_joint_score_bound (hm : 0<m) (hM : 1≤M)
    (books : I → Dense.Revised.Book m M) (c : I → Euc r) {T β K E t a R : ℝ}
    (hb : 0≤β) (hb' : β≤1/2) (hK : 0<K) (hE : 0<E)
    (ht : 1≤t) (hT : 0<T) (ha : 0<a) (hR : 0≤R)
    (ψ ζ : ℝ → ℝ) (hψ0 : ∀ w≤1/2, ψ w=0) (hψ1 : ∀ w≥3/4, ψ w=1)
    (hψ : ∀ w, ψ w∈Icc (0:ℝ) 1) (hζ : ζ t=1)
    (hψm : Measurable ψ) (hζm : Measurable ζ)
    (hsmall : (Fintype.card I:ℝ)*Real.exp (-a/(4*T))≤1/4)
    (hC : ∀ i j, ‖c i-c j‖≤R) (hSep : ∀ j i, i≠j → a≤‖c i-c j‖^2) :
    ENNReal.ofReal t *
      (∫⁻ y, ENNReal.ofReal (‖actualLabeledDenseField books c T β K E ψ ζ t y-
          exactScore (ambientLabeledDensePrior c books β) t y‖^2)
        ∂smoothed (ambientLabeledDensePrior c books β) t) ≤
      labeledLowVarianceError m (Fintype.card I) a R t E := by
  let ν := fun i => Dense.Revised.prior (books i) β
  let A := ambientLabeledPrior c ν
  let s := actualLabeledDenseField books c T β K E ψ ζ t
  let W := (Fintype.card I:ℝ≥0∞)⁻¹
  let t₀ := ENNReal.ofReal t
  let G := labeledLowVarianceError m (Fintype.card I) a R t E
  have hν (i : I) : IsProbabilityMeasure (ν i) :=
    Dense.Revised.isProbabilityMeasure_prior hm hM (books i) hb (by linarith)
  let _ : ∀ i, IsProbabilityMeasure (ν i) := hν
  have hN (i : I) : MemLp id 2 (ν i) :=
    MemLp.of_bound (by fun_prop) _ (Dense.Revised.ae_norm_prior_le (books i) β)
  have ht0 : 0<t := by linarith
  have hs : Measurable s := by
    have H : s=fun y => actualLabeledDenseBorel books c T β K E ψ ζ (t,y) :=
      funext (fun y => (actualLabeledDenseBorel_eq_at hm books c T β K E ψ ζ ht0 y).symm)
    rw [H]
    exact (actualLabeledDenseBorel_measurable hm hM books c T hb hb' K E ψ ζ hψm hζm).comp
      (measurable_const.prodMk measurable_id)
  let F := fun i => ∫⁻ y, ENNReal.ofReal (‖s y-
      physical_score_join (exactScore (Measure.dirac (c i)) t (physicalBlockSplit r m y).1)
        (exactScore (ν i) t (physicalBlockSplit r m y).2)‖^2)
    ∂smoothed (ambientLabeledSource c ν i) t
  have hF (i : I) : t₀*F i ≤ G :=
    actual_labeled_low_source_score_bound hm hM books c hb hb' hK hE ht hT ha hR ψ ζ
      hψ0 hψ1 hψ hζ hsmall i (fun j => hC j i) (hSep i)
  have hL : (Fintype.card I:ℝ≥0∞)≠0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ‹Nonempty I›).ne'
  calc
    _ ≤ t₀*(W*∑ i, F i) := mul_le_mul' le_rfl
      (actual_labeled_integrated_conditional_score_loss c ν hν hN ht0 s hs)
    _ = W*∑ i, t₀*F i := by rw [mul_left_comm,Finset.mul_sum]
    _ ≤ W*∑ _ : I, G := mul_le_mul' le_rfl (Finset.sum_le_sum (fun i _ => hF i))
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      unfold W
      rw [← mul_assoc,ENNReal.inv_mul_cancel hL (ENNReal.natCast_ne_top _),one_mul]

end
end DiffusionLower.Revision20261203
