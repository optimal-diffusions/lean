import SqrtDiffusion.Diffusion.FilteredBrownianFiniteExponential
import SqrtDiffusion.Diffusion.FilteredBrownianPredictableMoments

/-! Prefix isometry on the actual arbitrary filtered Brownian experiment. The
old purely algebraic successor identities are reused pointwise; the stochastic
orthogonality and integrability are proved on the original probability space. -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian
open scoped RealInnerProductSpace ENNReal
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {a b : ℝ} {N : ℕ}
variable {hab : a ≤ b} {F : Filtration (Icc a b) (inferInstance : MeasurableSpace Ω)}
variable {Q : Measure Ω} {B : Ω → VectorPath a b ι}
variable (times : Fin (N+1) → Icc a b) (htimes : Monotone times)
variable (theta : Fin N → Ω → EuclideanSpace ℝ ι)
variable (htheta : ∀ j, Measurable[F (times j.castSucc)] (theta j))

omit [MeasurableSpace Ω] in
theorem filteredPredictableSum_succ (j : Fin N) (omega : Ω) :
    filteredPredictableSum (B := B) times theta j.succ omega =
      filteredPredictableSum (B := B) times theta j.castSucc omega +
        filteredPredictableIncrement (B := B) (times j.castSucc) (times j.succ) (theta j) omega := by
  exact brownianPredictableSum_succ times
    (fun j (p : Ω × VectorPath a b ι) => theta j p.1) j (omega,B omega)

omit [MeasurableSpace Ω] in
theorem filteredPredictableEnergy_succ (j : Fin N) (omega : Ω) :
    filteredPredictableEnergy times theta j.succ omega =
      filteredPredictableEnergy times theta j.castSucc omega +
        ‖theta j omega‖^2*((times j.succ).val-(times j.castSucc).val) := by
  exact brownianPredictableEnergy_succ times
    (fun j (p : Ω × VectorPath a b ι) => theta j p.1) j (omega,0)

include htheta in
theorem IsFilteredBrownianPath.memLp_finiteSum_two (hB : IsFilteredBrownianPath hab F Q B)
    (K : ℝ) (hK : 0 ≤ K) (hbound : ∀ j omega, ‖theta j omega‖ ≤ K)
    (k : Fin (N+1)) : MemLp (filteredPredictableSum (B := B) times theta k) 2 Q := by
  unfold filteredPredictableSum brownianScalarPrefix
  exact memLp_finsetSum _ (fun j _ => hB.memLp_predictableIncrement_two
    (times j.castSucc) (times j.succ) (theta j) (htheta j) K hK (hbound j))

include htheta in
theorem IsFilteredBrownianPath.integrable_finiteEnergy (hB : IsFilteredBrownianPath hab F Q B)
    (K : ℝ) (hbound : ∀ j omega, ‖theta j omega‖ ≤ K)
    (k : Fin (N+1)) : Integrable (filteredPredictableEnergy times theta k) Q := by
  let : IsProbabilityMeasure Q := hB.probability
  unfold filteredPredictableEnergy brownianScalarPrefix
  apply integrable_finsetSum
  intro j _
  have hm := (htheta j).mono (F.le (times j.castSucc)) le_rfl
  have hi : MemLp (theta j) 2 Q := MemLp.of_bound hm.aestronglyMeasurable K
    (Filter.Eventually.of_forall (hbound j))
  exact (hi.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).mul_const _

include htimes htheta in
/-- Exact constant-one prefix isometry from genuine earlier orthogonality and
conditional covariance under the original probability measure. -/
theorem IsFilteredBrownianPath.integral_finiteSum_sq (hB : IsFilteredBrownianPath hab F Q B)
    (K : ℝ) (hK : 0 ≤ K) (hbound : ∀ j omega, ‖theta j omega‖ ≤ K)
    (k : Fin (N+1)) :
    (∫ omega,(filteredPredictableSum (B := B) times theta k omega)^2 ∂Q) =
      ∫ omega,filteredPredictableEnergy times theta k omega ∂Q := by
  let : IsProbabilityMeasure Q := hB.probability
  refine Fin.induction ?_ (fun j ih => ?_) k
  · simp [filteredPredictableSum,filteredPredictableEnergy,brownianScalarPrefix]
  · let I := filteredPredictableSum (B := B) times theta j.castSucc
    let X := filteredPredictableIncrement (B := B) (times j.castSucc) (times j.succ) (theta j)
    have hI := hB.memLp_finiteSum_two times theta htheta K hK hbound j.castSucc
    have hX := hB.memLp_predictableIncrement_two (times j.castSucc) (times j.succ)
      (theta j) (htheta j) K hK (hbound j)
    have hIsq : Integrable (fun omega => I omega^2) Q :=
      (memLp_two_iff_integrable_sq hI.aestronglyMeasurable).mp hI
    have hXsq : Integrable (fun omega => X omega^2) Q :=
      (memLp_two_iff_integrable_sq hX.aestronglyMeasurable).mp hX
    have hprod : Integrable (fun omega => I omega*X omega) Q := hI.integrable_mul hX
    have hc := (hB.predictable_crossTerm
      (htimes (show j.castSucc ≤ j.succ from Nat.le_succ _)) (theta j) (htheta j) K hK (hbound j)
      I (measurable_filteredPredictableSum_at times htimes theta htheta hB j.castSucc)
      (hI.integrable (by norm_num))).2
    have hv := hB.integral_predictableIncrement_sq
      (htimes (show j.castSucc ≤ j.succ from Nat.le_succ _)) (theta j) (htheta j) K hK (hbound j)
    have hthetaL : MemLp (theta j) 2 Q := MemLp.of_bound
      ((htheta j).mono (F.le (times j.castSucc)) le_rfl).aestronglyMeasurable K
      (Filter.Eventually.of_forall (hbound j))
    have he : (fun omega => (filteredPredictableSum (B := B) times theta j.succ omega)^2) =
        fun omega => I omega^2+2*(I omega*X omega)+X omega^2 := by
      funext omega
      rw [filteredPredictableSum_succ]
      change (I omega+X omega)^2 = _
      ring
    rw [he,integral_add (f := fun omega => I omega^2+2*(I omega*X omega))
      (g := fun omega => X omega^2) (hIsq.add (hprod.const_mul 2)) hXsq,
      integral_add hIsq (hprod.const_mul 2),integral_const_mul,hc,mul_zero,add_zero,ih,hv]
    have hE : (fun omega => filteredPredictableEnergy times theta j.succ omega) =
        fun omega => filteredPredictableEnergy times theta j.castSucc omega+
          ‖theta j omega‖^2*((times j.succ).val-(times j.castSucc).val) :=
      funext (filteredPredictableEnergy_succ times theta j)
    rw [hE,integral_add (hB.integrable_finiteEnergy times theta htheta K hbound j.castSucc)
      ((hthetaL.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).mul_const _),integral_mul_const]
    ring

end SqrtDiffusion.Diffusion
