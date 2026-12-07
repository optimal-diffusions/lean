import SqrtDiffusion.November.DynkinSquareMean
import SqrtDiffusion.November.DynkinGeneratorSquare

open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H]
local notation "E" => EuclideanSpace ℝ ι

/-- Unweighted compact Dynkin energy isometry on the original labelled law. -/
theorem reverse_compact_dynkin_isometry (π₀ : Measure E) [IsProbabilityMeasure π₀] {D η a b : ℝ}
    (hD : 0≤D) (hm : (∫⁻ z, ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D) (hη : 0≤η) (hab : a≤b)
    (x : H → E) (μ : Measure H) [IsProbabilityMeasure μ] (hx : Measurable x) (hx2 : MemLp x 2 μ)
    (φ : ℝ × E → ℝ) (hf : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (t : Icc a b) :
    let P := μ.prod (vectorPathLaw hab ι)
    let M := reverseDynkinProcess π₀ hD hm hη hab x φ (spacetimeGenerator π₀ η φ)
    let T := volume.restrict (Ioc a t.val)
    let Z := reverseHistoryExtendedValue π₀ hD hm hη hab x
    (∫ ω, (M t ω)^2 ∂P) = ∫ p : ℝ × (H × VectorPath a b ι), dynkinEnergy η φ (p.1,Z p.1 p.2) ∂T.prod P := by
  intro P M T Z
  let G := spacetimeGenerator π₀ η φ
  let y := fun u ω ↦ φ (u,Z u ω)
  let g := fun u ω ↦ G (u,Z u ω)
  let ℱ := brownianHistoryFiltration (H := H) (ι := ι) hab
  let i : Icc a b := ⟨a,le_rfl,hab⟩
  have cg := spacetimeGenerator_continuous_compact π₀ (memLp_prior_of_nn_moment π₀ hm) η φ hf hc
  have mZ := measurable_reverseHistoryExtendedValue π₀ hD hm hη hab x hx
  have cz := continuous_reverseHistoryExtendedValue π₀ hD hm hη hab x
  have zval (u : Icc a b) (ω : H × VectorPath a b ι) : Z u ω=reverseHistoryValue π₀ hD hm hη hab x u ω :=
    reverseHistoryExtendedValue_of_mem π₀ hD hm hη hab x u.2 ω
  have mzA (u : Icc a b) : Measurable[ℱ u] (Z u.val) := by
    rw [funext (zval u)]
    exact adapted_reverseHistoryValue π₀ hD hm hη hab x hx u
  have meas (F : ℝ × E → ℝ) (cF : Continuous F) (u : Icc a b) : Measurable[ℱ u] (fun ω ↦ F (u.val,Z u ω)) := by
    let _ : MeasurableSpace (H × VectorPath a b ι) := ℱ u
    exact cF.measurable.comp (measurable_const.prodMk (mzA u))
  obtain ⟨K,hK⟩ := hf.continuous.bounded_above_of_compact_support hc
  obtain ⟨R,hR⟩ := cg.1.bounded_above_of_compact_support cg.2
  have ma := reverse_smooth_compact_martingale π₀ hD hm hη hab x μ hx hx2 φ hf hc
  have d (u : Icc a b) ω : M u ω=y u ω-y a ω-∫ v in a..u.val, g v ω := by
    dsimp only [M,reverseDynkinProcess,dynkinIncrement,y]
    rw [zval u,show Z a ω = _ from zval i ω]
    rfl
  have sq := dynkin_square_mean P hab ℱ M ma y g (hf.continuous.measurable.comp (measurable_fst.prodMk mZ))
    (cg.1.measurable.comp (measurable_fst.prodMk mZ)) (fun ω ↦ hf.continuous.comp (continuous_id.prodMk (cz ω)))
    (fun ω ↦ cg.1.comp (continuous_id.prodMk (cz ω))) (meas φ hf.continuous i) (meas G cg.1) K R
    (fun _ _ ↦ hK _) (fun _ _ ↦ hR _) d t
  let F2 := fun p ↦ (φ p)^2
  have h2 : ContDiff ℝ 2 F2 := hf.pow 2
  have c2 : HasCompactSupport F2 := by simpa only [F2,pow_two,Pi.mul_def] using (hc.mul_right (f' := φ))
  have m2 := reverse_smooth_compact_martingale π₀ hD hm hη hab x μ hx hx2 F2 h2 c2
  let G2 := spacetimeGenerator π₀ η F2
  have cg2 := spacetimeGenerator_continuous_compact π₀ (memLp_prior_of_nn_moment π₀ hm) η F2 h2 c2
  obtain ⟨B,hB⟩ := cg2.1.bounded_above_of_compact_support cg2.2
  let g2 := fun p : ℝ × (H × VectorPath a b ι) ↦ G2 (p.1,Z p.1 p.2)
  have ig2 : Integrable g2 (T.prod P) := (integrable_const B).mono'
    (cg2.1.measurable.comp (measurable_fst.prodMk mZ)).aestronglyMeasurable (ae_of_all _ fun _ ↦ hB _)
  let yg := fun p : ℝ × (H × VectorPath a b ι) ↦ y p.1 p.2*g p.1 p.2
  have iyg : Integrable yg (T.prod P) := (integrable_const (K*R)).mono'
    (((hf.continuous.mul cg.1).measurable.comp (measurable_fst.prodMk mZ))).aestronglyMeasurable
    (ae_of_all _ fun p ↦ by change ‖φ _*G _‖≤_;rw [norm_mul]; exact mul_le_mul (hK _) (hR _) (norm_nonneg _) ((norm_nonneg _).trans (hK (p.1,Z p.1 p.2))))
  have iy u : Integrable (fun ω ↦ (y u ω)^2) P := (integrable_const (K^2)).mono'
    (((hf.continuous.pow 2).measurable.comp (measurable_const.prodMk (measurable_reverseHistoryExtendedValue_fixed π₀ hD hm hη hab x hx u)))).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hK _) 2)
  have mean := (m2.setIntegral_eq (show i≤t from t.2.1) MeasurableSet.univ).symm
  simp only [Measure.restrict_univ] at mean
  have row : (∫ ω, (y t ω)^2 ∂P)-(∫ ω, (y a ω)^2 ∂P) = ∫ p, g2 p ∂T.prod P := by
    have rep u ω : reverseDynkinProcess π₀ hD hm hη hab x F2 G2 u ω =
        (y u ω)^2-(y a ω)^2-(∫ v in a..u.val, g2 (v,ω)) := by
      dsimp only [reverseDynkinProcess,dynkinIncrement,y,F2]
      rw [zval u,show Z a ω = _ from zval i ω]; rfl
    change (∫ ω, reverseDynkinProcess π₀ hD hm hη hab x F2 G2 t ω ∂P)=∫ ω, reverseDynkinProcess π₀ hD hm hη hab x F2 G2 i ω ∂P at mean
    simp only [rep,i,sub_self,intervalIntegral.integral_same,integral_zero,intervalIntegral.integral_of_le t.2.1] at mean
    change (∫ ω, (y t ω)^2-(y a ω)^2-(∫ u, g2 (u,ω) ∂T) ∂P)=0 at mean
    rw [integral_sub (f := fun ω ↦ (y t ω)^2-(y a ω)^2) (g := fun ω ↦ ∫ u, g2 (u,ω) ∂T)
      ((iy t).sub (iy a)) ig2.integral_prod_right,integral_sub (iy t) (iy a),←integral_prod_symm g2 ig2] at mean
    exact sub_eq_zero.mp mean
  rw [sq,row,intervalIntegral.integral_of_le t.2.1]
  change (∫ p, g2 p ∂T.prod P)-2*(∫ u, ∫ ω, yg (u,ω) ∂P ∂T)=_
  rw [←integral_prod yg iyg,←integral_const_mul,←integral_sub (f := g2) (g := fun p ↦ 2*yg p) ig2 (iyg.const_mul 2)]
  apply integral_congr_ae
  filter_upwards with p
  change spacetimeGenerator π₀ η (fun x ↦ (φ x)^2) _-2*(φ _*spacetimeGenerator π₀ η φ _)=_
  rw [spacetimeGenerator_square π₀ η φ hf]
  ring

end SqrtDiffusion.November
