import SqrtDiffusion.November.CorrectedDriverVariance
import SqrtDiffusion.November.CorrectedDriverPhysicalQuadratic

set_option warningAsError true
open MeasureTheory ProbabilityTheory Real Set Filter
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped InnerProductSpace ENNReal
noncomputable section
namespace SqrtDiffusion.November.CorrectedDriver
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b : ℝ}
local notation "E" => EuclideanSpace ℝ ι
local notation "Ω" => H × VectorPath a b ι

private theorem quadratic_end_measurable (hab : a≤b) {s t : Icc a b} (hst : s≤t)
    (A : Ω → E →L[ℝ] E) (mA : Measurable[brownianHistoryFiltration hab s] A) :
    Measurable[brownianHistoryFiltration hab t] (quadratic A s t) := by
  let F := brownianHistoryFiltration (ι:=ι) (H:=H) hab
  have ma : Measurable[F t] A := mA.mono (F.mono hst) le_rfl
  have mw : Measurable[F t] (brownianVectorIncrement (ι:=ι) (H:=H) s t) :=
    (measurable_brownianValue_at hab (le_refl t)).sub (measurable_brownianValue_at hab hst)
  have c : Continuous (fun z : (E →L[ℝ] E) × E => ⟪z.1 z.2,z.2⟫_ℝ) :=
    (continuous_fst.clm_apply continuous_snd).inner continuous_snd
  exact (measurable_const.mul ((operatorTrace (ι:=ι)).continuous.measurable.comp ma)).sub
    (c.measurable.comp (ma.prodMk mw))

/-- The cumulative centered error on one physical Brownian path is L²
small on any refining deterministic partition, even for prefix-adapted
operator coefficients. No independence between coefficients is required. -/
theorem partition_secondMoment (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ]
    (r : ℕ → Icc a b) (ordered : Monotone r) (A : ℕ → Ω → E →L[ℝ] E)
    (mA : ∀ j,Measurable[brownianHistoryFiltration hab (r j)] (A j))
    {M : ℝ} (hM : 0≤M) (bound : ∀ j w, ‖A j w‖≤M) (n : ℕ) :
    let P := μ.prod (vectorPathLaw hab ι)
    let Y := fun j => quadratic (A j) (r j) (r (j+1))
    (∫ w,(∑ j∈Finset.range n,Y j w)^2 ∂P) ≤
      (2*‖(operatorTrace (ι:=ι))‖^2+6*(Fintype.card ι:ℝ)^2)*M^2*
      ∑ j∈Finset.range n,((r (j+1)).val-(r j).val)^2 := by
  intro P Y
  let F := brownianHistoryFiltration (ι:=ι) (H:=H) hab
  let Z := fun k (w : Ω) => ∑ j∈Finset.range k,Y j w
  have hst j := ordered (Nat.le_succ j)
  have mom j := quadratic_secondMoment hab μ (hst j) (A j) (mA j) (bound j)
  have z2 k : MemLp (Z k) 2 P := memLp_finsetSum _ (fun j _ => (mom j).1)
  have zm k : Measurable[F (r k)] (Z k) := by
    exact Finset.measurable_sum _ (fun j hj => (quadratic_end_measurable hab (hst j) _ (mA j)).mono
      (F.mono (ordered (Finset.mem_range.mp hj))) le_rfl)
  have orth k : (∫ w,Z k w*Y k w ∂P)=0 := by
    have iZY : Integrable (Z k * Y k) P := (z2 k).integrable_mul (mom k).1
    have row := condExp_mul_of_stronglyMeasurable_left (μ:=P) (zm k).stronglyMeasurable iZY
      ((mom k).1.integrable (by norm_num))
    have zero := quadratic_condExp hab μ (hst k) (A k) (mA k) hM (bound k)
    change P[Y k | F (r k)]=ᵐ[P] 0 at zero
    have eq : P[Z k*Y k | F (r k)]=ᵐ[P] 0 := by
      filter_upwards [row,zero] with w hw hz
      change _=Z k w*P[Y k | F (r k)] w at hw
      change P[Y k | F (r k)] w=0 at hz
      simp only [hw,hz,mul_zero,Pi.zero_apply]
    simpa using (integral_condExp (μ:=P) (f:=Z k*Y k) (F.le _)).symm.trans (integral_congr_ae eq)
  induction n with
  | zero => simp
  | succ k ih =>
    have add w : (∑ j∈Finset.range (k+1),Y j w)^2 =
        (Z k w)^2+2*(Z k w*Y k w)+(Y k w)^2 := by rw [Finset.sum_range_succ];dsimp only [Z];ring
    have mulI : Integrable (fun w => 2*(Z k w*Y k w)) P := ((z2 k).integrable_mul (mom k).1).const_mul 2
    simp_rw [add]
    rw [integral_add (f:=fun w => (Z k w)^2+2*(Z k w*Y k w)) (g:=fun w => (Y k w)^2) ((z2 k).integrable_sq.add mulI) (mom k).1.integrable_sq,
      integral_add (z2 k).integrable_sq mulI,integral_const_mul,orth,mul_zero,add_zero,
      Finset.sum_range_succ,mul_add]
    exact add_le_add ih (mom k).2

end SqrtDiffusion.November.CorrectedDriver
