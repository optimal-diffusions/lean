import SqrtDiffusion.Tests.ApproxMoment.KLScore

/-! Borel measurability of the genuine same-query individual replica error.
No integration, moment or retention assumptions enter this supplier. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace
namespace SqrtDiffusion.Tests
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
local notation "E" => EuclideanSpace ℝ ι

theorem measurable_klReplicaError_of_field
    (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ→E→E) (hfield : Measurable (Function.uncurry field))
    (s vp ah : ℝ) (J : ℕ) (hvp : 1≤vp) (hah : 0<ah)
    (z cache : Ω→E) (Gr : Ω→Fin (J+2)→E)
    (hz : Measurable z) (hc : Measurable cache) (hG : Measurable Gr) :
    Measurable (fun ω => klReplicaError prior field s vp ah J z cache Gr ω) := by
  have he (j : Fin (J+2)) : Measurable
      (klScoreError prior field s (approxKLScale vp J j) (approxKLPrecision vp ah J j)) :=
    (hfield.comp (measurable_const.prodMk measurable_id)).sub
      ((Oracle.measurable_posteriorMean prior).comp (measurable_const.prodMk measurable_id))
  let P : Fin (J+2)→Bool→Ω→ℝ := fun j σ =>
    klProjection prior field s (approxKLScale vp J j) (approxKLPrecision vp ah J j)
      z cache (klDir Gr j σ)
  have hPm (j : Fin (J+2)) (σ : Bool) : Measurable (P j σ) :=
    measurable_klProjection prior field s _ _ z cache (klDir Gr j σ) hz hc
      (measurable_klDir Gr hG j σ) (he j)
  have hpoint : (fun ω => klReplicaError prior field s vp ah J z cache Gr ω)=fun ω =>
      (vp-1)*((∑j : Fin (J+2),approxKLWeight J j*
        ((P j true ω+P j false ω)/(2*Real.sqrt (approxKLPrecision vp ah J j))))-
        (P 0 true ω+P 0 false ω)/(2*Real.sqrt (approxKLPrecision vp ah J 0))) := by
    funext ω
    unfold klReplicaError
    rw [approxKLFieldReplica_sub_exact prior field s vp ah hvp hah J (z ω) (cache ω) (Gr ω)]
    rfl
  rw [hpoint]
  refine Measurable.const_mul (Measurable.sub (Finset.measurable_sum _ (fun j _ => ?_)) ?_) _
  · exact Measurable.const_mul (((hPm j true).add (hPm j false)).div_const _) _
  · exact ((hPm 0 true).add (hPm 0 false)).div_const _

end SqrtDiffusion.Tests
