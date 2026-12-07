import SqrtDiffusion.November.PersistenceReferenceMoment

open MeasureTheory ProbabilityTheory Real Set Function
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "Path" T => VectorPath 0 T ι

def persistenceResidualNorm (π₀ : Measure E) [IsProbabilityMeasure π₀] {D H T : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D) (s η : ℝ) (hH : 0≤H) (hT : 0≤T)
    (z : E) (r : ℝ) (w : Path T) := ‖(1+η) • posteriorMean π₀ (s+r) (forcingExtension hT w r)-
      persistenceForce π₀ hD hm s H η hH z r‖

theorem persistence_gaussian_cap (π₀ : Measure E) [IsProbabilityMeasure π₀] {D H T η R p : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D) (s : ℝ) (he : 0<η) (hR : 0<R)
    (hp : 1≤p) (hH : 0≤H) (hT : 0<T) (z : E) (budget : (1+2*p)*(T*R^2/(2*η))≤1) :
    let G := persistencePR π₀ hD hm s H η 0 T hH le_rfl hT.le z
    let Y := persistenceResidualNorm π₀ hD hm s η hH hT.le z
    (∀ r∈Ioc 0 T,Integrable (fun w => Y r w^(4*p)) G ∧ (∫ w,Y r w^(4*p) ∂G)≤(R/16)^(4*p)) →
    (∫ w,min 1 (persistenceOverflow π₀ hD hm s η R hH hT.le z w/2) ∂G)≤
      (T*R^2/(2*η))*(1/16:ℝ)^(4*p) ∧ (T*R^2/(2*η))*(1/16:ℝ)^(4*p)≤exp (-p) := by
  intro G Y moment
  have normed r (hr : r∈Ioc 0 T) := persistence_reference_normalize G hR (Y r) (fun _ => norm_nonneg _)
    (moment r hr).1 (moment r hr).2
  have mY : Measurable (uncurry Y) := by
    let x := fun q : ℝ × (Path T) => q.2 (projIcc 0 T hT.le q.1)
    have cx : Continuous x := continuous_snd.eval (continuous_projIcc.comp continuous_fst)
    have m : Continuous (fun q : ℝ × (Path T) => posteriorMean π₀ (s+q.1) (x q)) :=
      (contDiff_posteriorMean_joint π₀).continuous.comp ((continuous_const.add continuous_fst).prodMk cx)
    exact ((m.const_smul (1+η)).sub ((continuous_persistenceForce π₀ hD hm s H η hH z).comp continuous_fst)).norm.measurable
  obtain ⟨intA,bd⟩ := persistence_reference_overflow G hT.le hR (by linarith : (2:ℝ)≤4*p) Y mY (fun _ _ => norm_nonneg _) normed
  let A := fun w => ∫ r in (0:ℝ)..T,max (Y r w-R) 0^2
  let c := (1/(2*η))
  have cp : 0≤c := by dsimp [c];positivity
  have A0 w : 0≤A w := intervalIntegral.integral_nonneg hT.le (fun _ _ => sq_nonneg _)
  have eq (w : Path T) : persistenceOverflow π₀ hD hm s η R hH hT.le z w/2=c*A w := by
    change (1/η)*A w/2=1/(2*η)*A w;ring
  have sc : Integrable (fun w => c*A w) G := intA.const_mul _
  have im : Integrable (fun w => min 1 (c*A w)) G := sc.mono' ((aestronglyMeasurable_const.inf sc.aestronglyMeasurable)) (ae_of_all _ (fun w => by
    change ‖min 1 (c*A w)‖≤c*A w
    rw [Real.norm_of_nonneg (le_min zero_le_one (mul_nonneg cp (A0 w)))];exact min_le_right _ _))
  constructor
  · simp_rw [eq]
    apply (integral_mono im sc (fun w => min_le_right _ _)).trans
    rw [integral_const_mul]
    convert mul_le_mul_of_nonneg_left bd cp using 1
    dsimp [c];ring
  · have coeff : T*R^2/(2*η)≤1 := by
      have nn : 0≤T*R^2/(2*η) := by positivity
      nlinarith only [budget,mul_nonneg nn (zero_le_one.trans hp)]
    have base : 0≤(1/16:ℝ)^(4*p) := rpow_nonneg (by norm_num) _
    apply (mul_le_of_le_one_left base coeff).trans
    rw [rpow_def_of_pos (by norm_num : (0:ℝ)<1/16),exp_le_exp,one_div,log_inv]
    have lo : (1:ℝ)≤log 16 := (le_log_iff_exp_le (by norm_num)).mpr (by linarith [exp_one_lt_three])
    nlinarith only [mul_le_mul_of_nonneg_right lo (zero_le_one.trans hp),hp]

/-- The scheduled conditional persistence theorem on the sealed absolute-time
reverse path kernel. The two exposed suppliers are fixed-time Gaussian
remaining-drift moments and the lagged nominal posterior data. -/
theorem persistence_scheduled_reverse_high (π₀ : Measure E) [IsProbabilityMeasure π₀] {D s T η p ch Cclip L C c A : ℝ}
    (hD : 0≤D) (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D)
    (hp : 1≤p) (hc : 0<ch) (hL : 1≤L) (he : 0<η) (he1 : η≤1) (hC : 0<Cclip)
    (small : 3*ch*Cclip^2≤2) (hT : 0<T) (z : E) (hc' : 0<c) (hA : 0≤A)
    (cal : 8*exp 3*(exp 1*C^2+16/c^2)≤(A/16)^2) :
    let sh := ch/(4*p)
    let h := 4*sh/L
    let R := Cclip*(2*sqrt (η*sh/h))
    ∀ lag : T≤h,
    let hh := hT.le.trans lag
    let st : s≤s+h := by linarith
    let G := persistencePR π₀ hD hm s h η 0 h hh le_rfl hh z
    let Y := persistenceResidualNorm π₀ hD hm s η hh hh z
    WindowNominalData π₀ (regularStartAffineEndpoint π₀ hD hm s h hh η T z) (s+T) p c C L →
    (∀ r∈Ioc 0 h,Integrable (fun w => Y r w^(4*p)) G ∧ (∫ w,Y r w^(4*p) ∂G)≤(R/16)^(4*p)) →
    (reversePathKernel π₀ hD hm he.le st z).real
      {w | A*L/16<sqrt (covarianceEnergy π₀ (s+T) (w ⟨s+T,by linarith,by linarith⟩))}≤6*(exp 1+1)*exp (-p) := by
  intro sh h R lag hh st G Y data moment
  have pp : 0<p := lt_of_lt_of_le zero_lt_one hp
  have hl : 0<L := lt_of_lt_of_le zero_lt_one hL
  have ph : 0<h := hT.trans_le lag
  have ps : 0<sh := by dsimp [sh];positivity
  have pr : 0<R := by dsimp only [R];positivity
  have budget := (persistence_schedule_energy hp hc hl he hC.le (le_rfl (a:=h)) small).2
  let B := {w : Path h | A*L/16<sqrt (covarianceEnergy π₀ (s+T) (w ⟨T,hT.le,lag⟩))}
  have mb : MeasurableSet B := (isOpen_persistence_high π₀ (memLp_prior_of_nn_moment π₀ hm) (s+T) (A*L/16)).measurableSet.preimage (ContinuousMap.measurable_eval _)
  have clipped := persistencePR_nominal_tail (s:=s) π₀ hD hm hp hc hL he he1 hC.le small hT z hp hc' hA cal lag data
  have gauss := persistence_gaussian_cap π₀ hD hm s he pr hp hh ph z budget moment
  have event := persistence_named_event π₀ hD hm s he pr.le (zero_le_one.trans hp) hh ph z budget B mb
  have eq := persistence_exact_reverseKernel π₀ hD hm s he.le hh z
  have prob := congrArg (fun μ : Measure (Path h) => (μ B).toReal) eq
  change (((reversePathKernel π₀ hD hm he.le st z).map (fun w => w.comp (persistenceAbsoluteTime s h))) B).toReal=_ at prob
  rw [Measure.map_apply (ContinuousMap.continuous_precomp (persistenceAbsoluteTime s h)).measurable mb] at prob
  rw [sub_eq_add_neg,exp_add] at clipped
  have g := gauss.1.trans gauss.2
  change _≤2*(persistencePR π₀ hD hm s h η R h hh pr.le hh z).real B+
    4*(exp 1*(∫ w,min 1 (persistenceOverflow π₀ hD hm s η R hh hh z w/2) ∂G)+exp (-p)) at event
  change (persistencePR π₀ hD hm s h η R h hh pr.le hh z).real B≤exp 1*exp (-p)+exp (-p) at clipped
  change (∫ w,min 1 (persistenceOverflow π₀ hD hm s η R hh hh z w/2) ∂G)≤exp (-p) at g
  apply prob.le.trans (event.trans _)
  nlinarith only [clipped,mul_le_mul_of_nonneg_left g (exp_pos 1).le]

/-- Symmetric capped-energy form on the same coordinate path. -/
theorem persistence_path_hellinger_min {T : ℝ} (ht : 0<T) {a b : ℝ → E → E} (ha : PersistenceField a T)
    (hb : PersistenceField b T) (z : E) {σ : ℝ} (sp : 0<σ) :
    let P := persistenceWeakLaw ht.le ha z σ
    let Q := persistenceWeakLaw ht.le hb z σ
    let V := fun w => min 1 (persistencePathEnergy ht.le a b σ w)
    squaredHellinger P Q≤4*min (∫ w,V w ∂P) (∫ w,V w ∂Q) := by
  intro P Q V
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ)≤4)]
  refine le_min ?_ (persistence_path_hellinger ht ha hb z sp)
  have rev := persistence_path_hellinger ht hb ha z sp
  have same w : persistencePathEnergy ht.le b a σ w=persistencePathEnergy ht.le a b σ w := by
    unfold persistencePathEnergy;apply intervalIntegral.integral_congr;intro r _;dsimp only;rw [norm_sub_rev]
  simp_rw [same] at rev
  rw [squaredHellinger_comm];exact rev

/-- Under the actual Gaussian moment, the manuscript's bounded energy
schedule yields an explicit full-path squared-Hellinger rate. -/
theorem persistence_reverse_hellinger_rate (π₀ : Measure E) [IsProbabilityMeasure π₀] {D H T η R p : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D) (s : ℝ) (he : 0<η) (hR : 0<R)
    (hp : 1≤p) (hH : 0≤H) (hT : 0<T) (z : E) (budget : (1+2*p)*(T*R^2/(2*η))≤1) :
    let P := persistenceWeakLaw hT.le (persistenceExactField π₀ hD hm s η T he.le) z (sqrt (2*η))
    let Q := persistencePR π₀ hD hm s H η R T hH hR.le hT.le z
    let G := persistencePR π₀ hD hm s H η 0 T hH le_rfl hT.le z
    let Y := persistenceResidualNorm π₀ hD hm s η hH hT.le z
    (∀ r∈Ioc 0 T,Integrable (fun w => Y r w^(4*p)) G ∧ (∫ w,Y r w^(4*p) ∂G)≤(R/16)^(4*p)) →
      squaredHellinger P Q≤4*(exp 1+1)*exp (-p) := by
  intro P Q G Y moment
  obtain ⟨h,transfer⟩ := persistence_named_hellinger π₀ hD hm s he hR.le (zero_le_one.trans hp) hH hT z budget
  obtain ⟨cost,rate⟩ := persistence_gaussian_cap π₀ hD hm s he hR hp hH hT z budget moment
  apply h.trans
  nlinarith only [transfer,mul_le_mul_of_nonneg_left (cost.trans rate) (exp_pos 1).le]

end SqrtDiffusion.November
