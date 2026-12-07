import SqrtDiffusion.Diffusion.BrownianPredictableFiniteSum
import SqrtDiffusion.Diffusion.BrownianStepConditional
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! # Finite adapted stochastic exponentials on the actual labelled Brownian law

Random coefficients remain measurable in the full original past. Genuine
product L1 establishes normalization before conditional expectations are used.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b : ℝ} {N : ℕ}
variable (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ]
variable (times : Fin (N+1) → Icc a b) (htimes : Monotone times)
variable (theta : Fin N → H × VectorPath a b ι → EuclideanSpace ℝ ι)
variable (htheta : ∀ j,Measurable[brownianHistoryFiltration hab (times j.castSucc)] (theta j))

def brownianPredictableExponential (lambda : ℝ) (k : Fin (N+1)) (ω : H × VectorPath a b ι) : ℝ :=
  Real.exp (lambda*brownianPredictableSum times theta k ω-lambda^2*brownianPredictableEnergy times theta k ω/2)

omit [MeasurableSpace H] in
theorem brownianPredictableExponential_pos (lambda : ℝ) (k : Fin (N+1)) (ω : H × VectorPath a b ι) :
    0<brownianPredictableExponential times theta lambda k ω := Real.exp_pos _

omit [MeasurableSpace H] in
@[simp] theorem brownianPredictableExponential_zero (lambda : ℝ) (ω : H × VectorPath a b ι) :
    brownianPredictableExponential times theta lambda 0 ω=1 := by simp [brownianPredictableExponential]

omit [MeasurableSpace H] in
@[simp] theorem brownianPredictableExponential_lambda_zero (k : Fin (N+1)) (ω : H × VectorPath a b ι) :
    brownianPredictableExponential times theta 0 k ω=1 := by simp [brownianPredictableExponential]

omit [MeasurableSpace H] in
theorem brownianPredictableExponential_succ (lambda : ℝ) (j : Fin N) (ω : H × VectorPath a b ι) :
    brownianPredictableExponential times theta lambda j.succ ω=
      brownianPredictableExponential times theta lambda j.castSucc ω*
        brownianStepExponential (times j.castSucc) (times j.succ) lambda (theta j) ω := by
  unfold brownianPredictableExponential brownianStepExponential
  rw [brownianPredictableSum_succ,brownianPredictableEnergy_succ,←Real.exp_add]
  congr 1
  unfold brownianPredictableIncrement
  ring

include htimes htheta in
theorem measurable_brownianPredictableExponential_at (lambda : ℝ) (k : Fin (N+1)) :
    Measurable[brownianHistoryFiltration hab (times k)] (brownianPredictableExponential times theta lambda k) := by
  let : MeasurableSpace (H × VectorPath a b ι) := brownianHistoryFiltration hab (times k)
  have hI := measurable_brownianPredictableSum_at hab times htimes theta htheta k
  have hV := measurable_brownianPredictableEnergy_at hab times htimes theta htheta k
  unfold brownianPredictableExponential
  fun_prop

include htimes htheta in
/-- Finite normalization does not need a bound on the measurable coefficients. -/
theorem brownianPredictableExponential_mass (lambda : ℝ) (k : Fin (N+1)) :
    Integrable (brownianPredictableExponential times theta lambda k) (μ.prod (vectorPathLaw hab ι)) ∧
    (∫ ω,brownianPredictableExponential times theta lambda k ω ∂μ.prod (vectorPathLaw hab ι))=1 := by
  refine Fin.induction ?_ (fun j ih => ?_) k
  · have he : brownianPredictableExponential times theta lambda 0=(fun _=>1) :=
      funext (brownianPredictableExponential_zero times theta lambda)
    rw [he]
    exact ⟨integrable_const 1,by simp⟩
  · have hw := brownianHistory_weighted_step hab μ
      (htimes (show j.castSucc≤j.succ by exact Nat.le_succ _)) lambda (theta j)
      (brownianPredictableExponential times theta lambda j.castSucc) (htheta j)
      (measurable_brownianPredictableExponential_at hab times htimes theta htheta lambda j.castSucc) ih.1
    have he : brownianPredictableExponential times theta lambda j.succ=
        fun ω => brownianPredictableExponential times theta lambda j.castSucc ω*
          brownianStepExponential (times j.castSucc) (times j.succ) lambda (theta j) ω :=
      funext (brownianPredictableExponential_succ times theta lambda j)
    rw [←he] at hw
    exact ⟨hw.1,hw.2.trans ih.2⟩

include htimes htheta in
/-- Actual conditional martingale step relative to the full original raw prefix. -/
theorem condExp_brownianPredictableExponential_succ (lambda : ℝ) (j : Fin N) :
    (μ.prod (vectorPathLaw hab ι))[brownianPredictableExponential times theta lambda j.succ |
      brownianHistoryFiltration hab (times j.castSucc)] =ᵐ[μ.prod (vectorPathLaw hab ι)]
      brownianPredictableExponential times theta lambda j.castSucc := by
  let P := μ.prod (vectorPathLaw hab ι)
  let m : MeasurableSpace (H × VectorPath a b ι) := brownianHistoryFiltration hab (times j.castSucc)
  let f := brownianPredictableExponential times theta lambda j.castSucc
  let g := brownianStepExponential (times j.castSucc) (times j.succ) lambda (theta j)
  have hm : StronglyMeasurable[m] f :=
    (measurable_brownianPredictableExponential_at hab times htimes theta htheta lambda j.castSucc).stronglyMeasurable
  have hg : Integrable g P := (brownianHistory_step_mass hab μ
    (htimes (show j.castSucc≤j.succ by exact Nat.le_succ _)) lambda (theta j) (htheta j)).1
  have hfg : Integrable (f*g) P :=
    (brownianHistory_weighted_step hab μ (htimes (show j.castSucc≤j.succ by exact Nat.le_succ _)) lambda
      (theta j) f (htheta j) hm.measurable
      (brownianPredictableExponential_mass hab μ times htimes theta htheta lambda j.castSucc).1).1
  have he : brownianPredictableExponential times theta lambda j.succ=f*g :=
    funext (brownianPredictableExponential_succ times theta lambda j)
  rw [he]
  have hp := condExp_mul_of_stronglyMeasurable_left hm hfg hg
  have hc := condExp_brownianStepExponential hab μ
    (htimes (show j.castSucc≤j.succ by exact Nat.le_succ _)) lambda (theta j) (htheta j)
  filter_upwards [hp,hc] with ω hω hstep
  change P[f*g|m] ω=f ω
  rw [hω]
  change f ω*P[g|m] ω=f ω
  rw [hstep,mul_one]

include htimes htheta in
/-- The tower property yields every deterministic pair of original prefix nodes. -/
theorem condExp_brownianPredictableExponential (lambda : ℝ) (j k : Fin (N+1)) (hjk : j≤k) :
    (μ.prod (vectorPathLaw hab ι))[brownianPredictableExponential times theta lambda k |
      brownianHistoryFiltration hab (times j)] =ᵐ[μ.prod (vectorPathLaw hab ι)]
      brownianPredictableExponential times theta lambda j := by
  let P := μ.prod (vectorPathLaw hab ι)
  have hself (r : Fin (N+1)) : P[brownianPredictableExponential times theta lambda r |
      brownianHistoryFiltration hab (times r)] =ᵐ[P] brownianPredictableExponential times theta lambda r := by
    rw [condExp_of_stronglyMeasurable ((brownianHistoryFiltration hab).le (times r))
      (measurable_brownianPredictableExponential_at hab times htimes theta htheta lambda r).stronglyMeasurable
      (brownianPredictableExponential_mass hab μ times htimes theta htheta lambda r).1]
  have hall : ∀ k : Fin (N+1),∀ j : Fin (N+1),j≤k →
      P[brownianPredictableExponential times theta lambda k | brownianHistoryFiltration hab (times j)]
        =ᵐ[P] brownianPredictableExponential times theta lambda j := by
    intro k
    refine Fin.induction ?_ (fun l ih => ?_) k
    · intro j hj
      have he : j=0 := le_antisymm hj (Fin.zero_le _)
      subst j
      exact hself 0
    · intro j hj
      by_cases he : j=l.succ
      · subst j
        exact hself l.succ
      · have hjl : j≤l.castSucc := by change j.val≤l.val; have := hj; change j.val≤l.val+1 at this; have hn : j.val≠l.val+1 := fun h => he (Fin.ext h); omega
        have hle : brownianHistoryFiltration (H := H) (ι := ι) hab (times j)≤
            brownianHistoryFiltration hab (times l.castSucc) := (brownianHistoryFiltration hab).mono (htimes hjl)
        have ht := condExp_condExp_of_le (μ := P)
          (f := brownianPredictableExponential times theta lambda l.succ) hle
          ((brownianHistoryFiltration hab).le (times l.castSucc))
        have hs := condExp_brownianPredictableExponential_succ hab μ times htimes theta htheta lambda l
        have hc := condExp_congr_ae (m := brownianHistoryFiltration hab (times j)) hs
        exact ht.symm.trans (hc.trans (ih j hjl))
  exact hall k j hjk

include htimes htheta in
/-- Initial conditioning retains the entire arbitrary initial label sigma algebra. -/
theorem condExp_brownianPredictableExponential_initial (lambda : ℝ) (k : Fin (N+1)) :
    (μ.prod (vectorPathLaw hab ι))[brownianPredictableExponential times theta lambda k |
      brownianHistoryFiltration hab (times 0)] =ᵐ[μ.prod (vectorPathLaw hab ι)] fun _=>(1:ℝ) := by
  have he : brownianPredictableExponential times theta lambda 0=(fun _=>1) :=
    funext (brownianPredictableExponential_zero times theta lambda)
  simpa only [he] using condExp_brownianPredictableExponential hab μ times htimes theta htheta lambda 0 k (Fin.zero_le _)

omit [MeasurableSpace H] in
theorem brownianPredictableExponential_sq (lambda : ℝ) (k : Fin (N+1)) (ω : H × VectorPath a b ι) :
    (brownianPredictableExponential times theta lambda k ω)^2=
      brownianPredictableExponential times theta (2*lambda) k ω*
        Real.exp (lambda^2*brownianPredictableEnergy times theta k ω) := by
  unfold brownianPredictableExponential
  rw [←Real.exp_nat_mul,←Real.exp_add]
  congr 1
  ring

include htimes htheta in
/-- Genuine L2 and its dimension-free energy budget for every real lambda. -/
theorem brownianPredictableExponential_secondMoment (lambda : ℝ) (K : ℝ) (hK : 0≤K)
    (hbound : ∀ j ω,‖theta j ω‖≤K) (hfirst : (times 0).val=a) (k : Fin (N+1)) :
    Integrable (fun ω => (brownianPredictableExponential times theta lambda k ω)^2) (μ.prod (vectorPathLaw hab ι)) ∧
    (∫ ω,(brownianPredictableExponential times theta lambda k ω)^2 ∂μ.prod (vectorPathLaw hab ι))≤
      Real.exp (lambda^2*K^2*((times k).val-a)) := by
  let B := Real.exp (lambda^2*K^2*((times k).val-a))
  have hdouble := brownianPredictableExponential_mass hab μ times htimes theta htheta (2*lambda) k
  have hpoint (ω : H × VectorPath a b ι) : (brownianPredictableExponential times theta lambda k ω)^2≤
      B*brownianPredictableExponential times theta (2*lambda) k ω := by
    rw [brownianPredictableExponential_sq]
    have hV := (brownianPredictableEnergy_bounds times htimes theta K hK hbound hfirst k ω).2
    have hE : Real.exp (lambda^2*brownianPredictableEnergy times theta k ω)≤B := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left hV (sq_nonneg lambda)]
    exact (mul_le_mul_of_nonneg_left hE (brownianPredictableExponential_pos times theta (2*lambda) k ω).le).trans_eq (mul_comm _ _)
  have hm := (measurable_brownianPredictableExponential_at hab times htimes theta htheta lambda k).mono
    ((brownianHistoryFiltration hab).le (times k)) le_rfl
  have hi : Integrable (fun ω => (brownianPredictableExponential times theta lambda k ω)^2) (μ.prod (vectorPathLaw hab ι)) := by
    apply (hdouble.1.const_mul B).mono' (hm.pow_const 2).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun ω => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpoint ω)
  refine ⟨hi,?_⟩
  calc
    _ ≤ ∫ ω,B*brownianPredictableExponential times theta (2*lambda) k ω ∂μ.prod (vectorPathLaw hab ι) :=
      integral_mono hi (hdouble.1.const_mul B) hpoint
    _ = _ := by rw [integral_const_mul,hdouble.2,mul_one]

include htimes htheta in
theorem memLp_brownianPredictableExponential_two (lambda : ℝ) (K : ℝ) (hK : 0≤K)
    (hbound : ∀ j ω,‖theta j ω‖≤K) (hfirst : (times 0).val=a) (k : Fin (N+1)) :
    MemLp (brownianPredictableExponential times theta lambda k) 2 (μ.prod (vectorPathLaw hab ι)) := by
  have hm := (measurable_brownianPredictableExponential_at hab times htimes theta htheta lambda k).mono
    ((brownianHistoryFiltration hab).le (times k)) le_rfl
  exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
    (brownianPredictableExponential_secondMoment hab μ times htimes theta htheta lambda K hK hbound hfirst k).1

end SqrtDiffusion.Diffusion
