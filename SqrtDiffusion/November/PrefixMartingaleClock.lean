import SqrtDiffusion.November.PrefixOccupationMartingale
import SqrtDiffusion.November.PrefixPhysicalSpeed

open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Diffusion.ProgressiveAverage
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November.SamePathPrefix
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem dynkin_memLp_spacetime {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {a b : ℝ} (hab : a≤b) (ℱ : Filtration (Icc a b) mΩ)
    (M : Icc a b → Ω → ℝ) (ma : Martingale M ℱ P) (sq : ∀ t, MemLp (M t) 2 P)
    (cont : ∀ ω, Continuous (fun t ↦ M t ω)) :
    MemLp (fun p : ℝ × Ω ↦ intervalZero M p.1 p.2) 2 ((volume.restrict (Icc a b)).prod P) := by
  let T := volume.restrict (Icc a b)
  let j : Icc a b := ⟨b,hab,le_rfl⟩
  let Y := fun p : ℝ × Ω ↦ intervalZero M p.1 p.2
  have mY : Measurable Y := measurable_intervalZero M
    (measurable_process ℱ hab M (ma.stronglyAdapted.isStronglyProgressive_of_continuous cont).isProgressive)
  have time : ∀ᵐ u ∂T, u ∈ Icc a b := ae_restrict_mem measurableSet_Icc
  apply (memLp_two_iff_integrable_sq mY.aestronglyMeasurable).mpr
  apply (integrable_prod_iff (mY.pow_const 2).aestronglyMeasurable).mpr
  constructor
  · filter_upwards [time] with u hu
    simpa only [Y,intervalZero,hu,dite_true,Real.norm_eq_abs,sq_abs] using (sq ⟨u,hu⟩).integrable_norm_pow'
  · have mq : Measurable (fun p ↦ ‖(Y p)^2‖) := (mY.pow_const 2).norm
    refine (integrable_const (‖(sq j).toLp (M j)‖^2)).mono' mq.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards [time] with u hu
    let i : Icc a b := ⟨u,hu⟩
    have bd : eLpNorm (M i) 2 P≤eLpNorm (M j) 2 P :=
      (eLpNorm_congr_ae (ma.condExp_ae_eq (show i≤j from hu.2)).symm).le.trans
        (eLpNorm_condExp_le_eLpNorm _ (by norm_num))
    have b : ‖(sq i).toLp (M i)‖≤‖(sq j).toLp (M j)‖ := by
      rw [Lp.norm_toLp,Lp.norm_toLp]
      exact ENNReal.toReal_mono (sq j).eLpNorm_ne_top bd
    have ni : 0≤∫ ω, ‖(Y (u,ω))^2‖ ∂P := integral_nonneg fun _ ↦ norm_nonneg _
    rw [Real.norm_of_nonneg ni]
    have d : ‖(sq i).toLp (M i)‖^2 = ∫ ω, ‖M i ω‖^2 ∂P := by
      rw [←real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(sq i).coeFn_toLp] with ω hω
      rw [hω,real_inner_self_eq_norm_sq]
    have eq : (∫ ω, ‖(Y (u,ω))^2‖ ∂P)=‖(sq i).toLp (M i)‖^2 := by
      simpa only [Y,intervalZero,hu,dite_true,norm_pow,i] using d.symm
    exact eq.le.trans (pow_le_pow_left₀ (norm_nonneg _) b 2)

/-- Physical square integrability gives both products in the conditional cancellation.
The integrals agree on every deterministic prefix of the original time interval. -/
theorem reverse_occupation_clock_compensation (π₀ : Measure E) [IsProbabilityMeasure π₀] {D η a b : ℝ}
    (hD : 0≤D) (hm : (∫⁻ z, ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D) (hη : 0≤η) (hab : a≤b) (marg : ChannelMarginal π₀ hD hm hη hab)
    (ε s : ℝ) (hs : 0<s) (hε : ε≠0) (hprec : s^2=1-ε) (rate q : ℝ) (t : Icc a b) :
    let V := fun y : ℝ × E ↦ occupationPotential π₀ ε s y.1 y.2
    let P := (outputLaw π₀ a).prod (vectorPathLaw hab ι)
    let M := reverseDynkinProcess π₀ hD hm hη hab (id : E → E) V (occupationGenerator π₀ η ε s)
    let Z := reverseHistoryValue π₀ hD hm hη hab (id : E → E)
    let w := prefixOccupationSpeed (fun u ω ↦ Real.sqrt (covarianceEnergy π₀ u (Z u ω))) rate q
    let time := volume.restrict (Ioc a t.val)
    let X := fun p : ℝ × (E × VectorPath a b ι) ↦ intervalZero w p.1 p.2 * intervalZero M p.1 p.2
    let Y := fun p : ℝ × (E × VectorPath a b ι) ↦ intervalZero w p.1 p.2 * M t p.2
    Integrable X (time.prod P) ∧ Integrable Y (time.prod P) ∧ (∫ p, X p ∂time.prod P)=∫ p, Y p ∂time.prod P := by
  intro V P M Z w time X Y
  let ℱ := brownianHistoryFiltration (H := E) (ι := ι) hab
  obtain ⟨ma,sq,cont⟩ := reverse_occupation_dynkin_martingale π₀ hD hm hη hab marg ε s hs hε hprec
  have mw := reverse_occupation_speed_L2 π₀ hD hm hη hab marg rate q
  have sm := dynkin_memLp_spacetime P hab ℱ M ma sq cont
  have products := integrable_clock_martingale_products (volume.restrict (Icc a b)) P _ _ (M t) mw.2 sm (sq t)
  have sub : time.prod P≤(volume.restrict (Icc a b)).prod P := Measure.prod_mono
    (Measure.restrict_mono_set volume (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl t.2.2))) le_rfl
  have iX : Integrable X (time.prod P) := products.1.mono_measure sub
  have iY : Integrable Y (time.prod P) := products.2.mono_measure sub
  refine ⟨iX,iY,?_⟩
  rw [integral_prod X iX, integral_prod Y iY]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := t.val)),iY.prod_right_ae] with u hu ii
  have on : u ∈ Icc a b := ⟨hu.1.le, hu.2.trans t.2.2⟩
  let k : Icc a b := ⟨u,on⟩
  have i : Integrable (w k * M t) P := by simpa only [Y,intervalZero,on,dite_true,k,Pi.mul_def] using ii
  have mwk : AEStronglyMeasurable[ℱ k] (w k) P := (mw.1.adapted k).aestronglyMeasurable
  have c := (condExp_mul_of_aestronglyMeasurable_left mwk i (ma.integrable t)).trans
    (Filter.EventuallyEq.rfl.mul (ma.condExp_ae_eq (show k≤t from hu.2)))
  simpa only [X,Y,intervalZero,on,dite_true,k,Pi.mul_apply,M] using
    (integral_congr_ae c).symm.trans (integral_condExp (f := w k * M t) (ℱ.le k))

end SqrtDiffusion.November.SamePathPrefix
