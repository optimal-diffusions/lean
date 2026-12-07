import SqrtDiffusion.Diffusion.BrownianAdaptedBilinear
import SqrtDiffusion.Diffusion.BrownianQuadraticSum
import SqrtDiffusion.Diffusion.ReverseAdapted
import SqrtDiffusion.Channel.MomentDomination

set_option warningAsError true
set_option maxHeartbeats 800000
open MeasureTheory ProbabilityTheory Real Set
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped InnerProductSpace ENNReal
noncomputable section
namespace SqrtDiffusion.November.CorrectedDriver
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b : ℝ}
local notation "E" => EuclideanSpace ℝ ι
local notation "Ω" => H × VectorPath a b ι

/-- Centered quadratic part after substituting the Euler cell's Brownian increment. -/
def quadratic (A : Ω → E →L[ℝ] E) (s t : Icc a b) (ω : Ω) : ℝ :=
  (t.val-s.val)*operatorTrace (A ω) -
    ⟪A ω (brownianVectorIncrement s t ω),brownianVectorIncrement s t ω⟫_ℝ

theorem quadratic_mean (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ]
    {s t : Icc a b} (hst : s≤t) (A : Ω → E →L[ℝ] E)
    (mA : Measurable[brownianHistoryFiltration hab s] A) {M : ℝ} (hA : ∀ ω, ‖A ω‖≤M) :
    Integrable (quadratic A s t) (μ.prod (vectorPathLaw hab ι)) ∧
    (∫ ω,quadratic A s t ω ∂μ.prod (vectorPathLaw hab ι))=0 := by
  let B : Ω → E →L[ℝ] E →L[ℝ] ℝ := fun ω => (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).comp (A ω)
  have c : Continuous (fun L : E →L[ℝ] E => ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).comp L : E →L[ℝ] E →L[ℝ] ℝ)) :=
    continuous_const.clm_comp continuous_id
  have bm ω : ‖B ω‖≤M := ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (norm_innerSL_le ℝ))).trans (hA ω)
  obtain ⟨iQ,eq⟩ := brownianHistory_bilinearMap hab μ hst B (c.measurable.comp mA) bm
  let e := EuclideanSpace.basisFun ι ℝ
  have tr ω : (∑ i,B ω (e i) (e i))=operatorTrace (A ω) := by
    change (∑ i, ⟪A ω (e i), e i⟫_ℝ)=_
    exact (Finset.sum_congr rfl (fun i _ => (real_inner_comm (A ω (e i)) (e i)).symm)).trans (LinearMap.trace_eq_sum_inner (A ω).toLinearMap e).symm
  change (∫ ω, ⟪A ω (brownianVectorIncrement s t ω),brownianVectorIncrement s t ω⟫_ℝ ∂_) =
    (t.val-s.val) * (∫ ω, ∑ i,B ω (e i) (e i) ∂_) at eq
  simp_rw [tr] at eq
  change Integrable (fun ω => ⟪A ω (brownianVectorIncrement s t ω),brownianVectorIncrement s t ω⟫_ℝ) _ at iQ
  have m := (operatorTrace (ι:=ι)).continuous.measurable.comp (mA.mono ((brownianHistoryFiltration hab).le s) le_rfl)
  have iT : Integrable (fun ω => operatorTrace (A ω)) (μ.prod (vectorPathLaw hab ι)) :=
    (MemLp.of_bound (p:=2) m.aestronglyMeasurable (‖(operatorTrace (ι:=ι))‖*M)
      (ae_of_all _ fun ω => (operatorTrace.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hA ω) (norm_nonneg _)))).integrable (by norm_num)
  refine ⟨(iT.const_mul _).sub iQ,?_⟩
  unfold quadratic
  rw [integral_sub (iT.const_mul (t.val-s.val)) iQ,integral_const_mul,eq,sub_self]

theorem quadratic_setIntegral (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ]
    {s t : Icc a b} (hst : s≤t) (A : Ω → E →L[ℝ] E)
    (mA : Measurable[brownianHistoryFiltration hab s] A) {M : ℝ} (hM : 0≤M)
    (hA : ∀ ω, ‖A ω‖≤M) {S : Set Ω} (hS : MeasurableSet[brownianHistoryFiltration hab s] S) :
    (∫ ω in S,quadratic A s t ω ∂μ.prod (vectorPathLaw hab ι))=0 := by
  classical
  let B := S.indicator A
  have bd ω : ‖B ω‖≤M := by
    by_cases h : ω∈S
    · simpa [B,h] using hA ω
    · simpa [B,h] using hM
  have idem : quadratic B s t=S.indicator (quadratic A s t) := by
    funext ω;by_cases h : ω∈S <;> simp [quadratic,B,h]
  have mean := (quadratic_mean hab μ hst B (mA.indicator hS) bd).2
  rwa [idem,integral_indicator ((brownianHistoryFiltration hab).le s _ hS)] at mean

/-- Operator truncation used before the next Brownian increment. -/
def clipOp (M : ℝ) (L : E →L[ℝ] E) : E →L[ℝ] E :=
  if ‖L‖≤M then L else 0

theorem measurable_clipOp (M : ℝ) : Measurable (clipOp (ι:=ι) M) :=
  measurable_id.piecewise (measurableSet_le measurable_id.norm measurable_const) measurable_const

theorem clipOp_bound {M : ℝ} (hM : 0≤M) (L : E →L[ℝ] E) : ‖clipOp M L‖≤M := by
  unfold clipOp
  split <;> simp_all

end SqrtDiffusion.November.CorrectedDriver
