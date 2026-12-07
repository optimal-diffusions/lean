import SqrtDiffusion.Algorithm.NovemberGridSelectorIdeal
import SqrtDiffusion.Algorithm.NovemberGridRawVisit

/-! Pass the fixed-start Gaussian tail to the actual pre-selector measure,
without conditioning on visit probability or on the level selected from the bank. -/

open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Diffusion
open scoped ENNReal
noncomputable section

namespace SqrtDiffusion.NovemberGridPadding.GaussianSelector

open SqrtDiffusion.Tests SinglePath
universe u
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι

def idealBad {q : ℕ} (A : E → Matrix ι ι ℝ) : Set (E × (Fin q → E)) :=
  {p | let F := Real.sqrt (Posterior.frobeniusSq (A p.1))
       F / 8 < |Real.sqrt (gaussianProbeMomentSq (A p.1) q p.2) - F|}

theorem idealBad_le_of_product_domination {q : ℕ} (hq : 0 < q)
    (L : Measure E) [IsProbabilityMeasure L] (M : Measure (E × (Fin q → E)))
    (hM : M ≤ L.prod (probeLaw q))
    (A : E → Matrix ι ι ℝ) (hA : ∀ z, (A z).PosSemidef)
    (hB : MeasurableSet (idealBad (q := q) A)) :
    M (idealBad A) ≤ ENNReal.ofReal (2 * Real.exp (-(q : ℝ) / 256)) := by
  refine (hM _).trans ?_
  rw [Measure.prod_apply hB]
  calc
    _ ≤ ∫⁻ _ : E, ENNReal.ofReal (2 * Real.exp (-(q : ℝ) / 256)) ∂L :=
      lintegral_mono fun z => idealBank_tight_tail (A z) (hA z) q hq
    _ = _ := by simp

omit [DecidableEq ι] in
theorem measurable_channelCovariance_entries
    (prior : Measure E) [IsProbabilityMeasure prior] (s : ℝ) (i j : ι) :
    Measurable (fun z => Posterior.channelCovarianceMatrix prior s z i j) := by
  let e := EuclideanSpace.basisFun ι ℝ
  let f : (ℝ × E) × E → ℝ := fun p =>
    let v := Real.exp p.1.1 • p.2 - Channel.posteriorMean prior p.1.1 p.1.2
    inner ℝ (e i) v * inner ℝ (e j) v
  have hmean : Measurable (fun p : (ℝ × E) × E =>
      Channel.posteriorMean prior p.1.1 p.1.2) :=
    (Channel.measurable_posteriorMean prior).comp measurable_fst
  have hv : Measurable (fun p : (ℝ × E) × E =>
      Real.exp p.1.1 • p.2 - Channel.posteriorMean prior p.1.1 p.1.2) :=
    (Real.continuous_exp.measurable.comp (measurable_fst.comp measurable_fst)).smul measurable_snd |>.sub hmean
  have hf : Measurable f := (measurable_const.inner hv).mul (measurable_const.inner hv)
  have h := (Channel.measurable_posterior_integral prior hf).comp
    ((measurable_const (a := s)).prodMk (measurable_id : Measurable (id : E → E)))
  simpa only [f, id_eq, Function.comp_def, e, Posterior.channelCovarianceMatrix,
    Posterior.posteriorCovariance_inner_eq_fluctuation, Channel.posteriorFluctuation] using h
omit [DecidableEq ι] in
theorem measurableSet_idealBad {q : ℕ} (A : E → Matrix ι ι ℝ)
    (hA : ∀ i j, Measurable (fun z => A z i j)) :
    MeasurableSet (idealBad (q := q) A) := by
  let X := E × (Fin q → E)
  have hmat : Measurable (fun p : X => Real.sqrt (Posterior.frobeniusSq (A p.1))) := by
    refine Real.continuous_sqrt.measurable.comp ?_
    unfold Posterior.frobeniusSq
    exact Finset.measurable_sum _ (fun i _ =>
      Finset.measurable_sum _ (fun j _ => ((hA i j).comp measurable_fst).pow_const 2))
  have hopp (k : Fin q) : Measurable (fun p : X => Posterior.gaussianMatrixLinearMap (A p.1) (p.2 k)) := by
    apply (WithLp.measurable_toLp 2 (ι → ℝ)).comp
    refine Measurable.of_eval fun i => ?_
    change Measurable (fun p : X => Posterior.gaussianMatrixLinearMap (A p.1) (p.2 k) i)
    have hrow : Measurable (fun p : X => (WithLp.toLp 2 (A p.1 i) : E)) :=
      (WithLp.measurable_toLp 2 (ι → ℝ)).comp
        (Measurable.of_eval fun j => (hA i j).comp measurable_fst)
    have hvec : Measurable (fun p : X => p.2 k) := (measurable_pi_apply k).comp measurable_snd
    convert hrow.inner (𝕜 := ℝ) hvec using 1
    funext p
    exact Posterior.gaussianMatrixLinearMap_apply (A p.1) (p.2 k) i
  have hM : Measurable (fun p : X => Real.sqrt (gaussianProbeMomentSq (A p.1) q p.2)) := by
    apply Real.continuous_sqrt.measurable.comp
    unfold gaussianProbeMomentSq
    exact measurable_const.mul (Finset.measurable_sum _ (fun k _ => (hopp k).norm.pow_const 2))
  exact measurableSet_lt (hmat.div_const _) (by simpa only [Real.norm_eq_abs, Pi.sub_apply] using (hM.sub hmat).norm)

omit [DecidableEq ι] in
theorem channelCovariance_posSemidef (prior : Measure E) [IsProbabilityMeasure prior] (s : ℝ) (z : E) :
    Matrix.PosSemidef (Posterior.channelCovarianceMatrix prior s z) := by
  rw [Posterior.channelCovarianceMatrix_eq_secondMomentMatrix]
  let μ := Channel.posterior prior s z
  let U := Channel.posteriorFluctuation prior s z
  have hLp : MemLp U 2 μ := by simpa only [Nat.cast_ofNat] using
    Channel.memLp_posteriorFluctuation prior s z 2
  have hp (i : ι) : MemLp (fun v => U v i) 2 μ := by
    simpa only [EuclideanSpace.basisFun_inner] using hLp.const_inner (𝕜 := ℝ) (EuclideanSpace.basisFun ι ℝ i)
  have hmul (i j : ι) : Integrable (fun v => U v i * U v j) μ :=
    (hp i).integrable_mul (hp j)
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    change star (Posterior.secondMomentMatrix (μ := μ) U j i) =
      Posterior.secondMomentMatrix (μ := μ) U i j
    rw [star_trivial]
    unfold Posterior.secondMomentMatrix
    exact integral_congr_ae (ae_of_all _ fun v => mul_comm (U v j) (U v i))
  · intro x
    change 0 ≤ dotProduct (star x) (Matrix.mulVec (Posterior.secondMomentMatrix (μ := μ) U) x)
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Posterior.secondMomentMatrix]
    have he (v : E) :
        (∑ i, x i * ∑ j, (U v i * U v j) * x j) = (∑ i, x i * U v i) ^ 2 := by
      rw [pow_two, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hInt (i : ι) :
        Integrable (fun v => x i * ∑ j, (U v i * U v j) * x j) μ :=
      (integrable_finsetSum _ (fun j _ => (hmul i j).mul_const (x j))).const_mul (x i)
    have hEval (i : ι) :
        x i * (∑ j, (∫ v, U v i * U v j ∂μ) * x j) =
          ∫ v, x i * ∑ j, (U v i * U v j) * x j ∂μ := by
      rw [integral_const_mul, integral_finsetSum _ (fun j _ => (hmul i j).mul_const (x j))]
      simp_rw [integral_mul_const]
    simp_rw [hEval]
    rw [← integral_finsetSum _ (fun i _ => hInt i)]
    simp_rw [he]
    exact integral_nonneg fun _ => sq_nonneg _

/-- The ideal RMS tail on the actual unnormalized visited Gaussian bank,
with no compensation by the number of possible earlier rounds. -/
theorem analyticPanel_idealBank_tail {N J q : ℕ} {V A : Type u}
    [MeasurableSpace V] [MeasurableSpace A] (hq : 0 < q)
    (prior : Measure E) [IsProbabilityMeasure prior]
    {C eta a b : ℝ} (hC : 0 ≤ C)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal C)
    (heta : 0 ≤ eta) (hab : a ≤ b) (hN : 0 < N)
    (ν : Measure V) [IsProbabilityMeasure ν]
    (D : State N E × ((Fin q → E) × V) → Draw J A)
    (pad : Draw J A) (hD : Measurable D) (n : ℕ) (s : Site N) (hs : s.val < N) :
    let μ := probeLaw (ι := ι) q
    let T := Measure.infinitePi (fun _ : ℕ => μ.prod ν)
    let M := (rawVisitLaw D pad (analyticPanelGridLaw prior hC hm heta hab N) T n s).map
      (Prod.map id Prod.fst)
    M (idealBad (Posterior.channelCovarianceMatrix prior (uniformClock a b s))) ≤
      ENNReal.ofReal (2 * Real.exp (-(q : ℝ) / 256)) := by
  dsimp only
  apply idealBad_le_of_product_domination hq (Channel.outputLaw prior (uniformClock a b s))
  · exact analyticPanel_preSelectorBank_le_channel_prod prior hC hm heta hab hN ν D pad hD n s hs
  · exact channelCovariance_posSemidef prior (uniformClock a b s)
  · exact measurableSet_idealBad _ (measurable_channelCovariance_entries prior (uniformClock a b s))

end SqrtDiffusion.NovemberGridPadding.GaussianSelector
