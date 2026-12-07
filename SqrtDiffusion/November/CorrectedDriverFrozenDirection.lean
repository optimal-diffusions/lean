import SqrtDiffusion.November.CorrectedDriverFrozenJacobian
import SqrtDiffusion.November.FrozenOccupationClockDirection

set_option warningAsError true
set_option maxHeartbeats 1400000
open MeasureTheory ProbabilityTheory Real Set Filter Metric
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal Topology unitInterval InnerProductSpace ContDiff
noncomputable section
namespace SqrtDiffusion.November.CorrectedDriver
variable {ι : Type*} [Fintype ι] {a b D η : ℝ}
local notation "E" => EuclideanSpace ℝ ι
variable (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]

private theorem speed_differential_bound (s : ℝ) (x v : E) :
    ‖occupationSpeedDirection π₀ s x v‖≤ Fintype.card ι * ‖fderiv ℝ (posteriorCovariance π₀ s) x‖ * ‖v‖ := by
  classical
  let e := EuclideanSpace.basisFun ι ℝ
  let C := posteriorCovariance π₀ s x
  let D := fderiv ℝ (posteriorCovariance π₀ s) x
  let g := sqrt (covarianceEnergy π₀ s x)
  change ‖(∑ i, ⟪C (e i),D v (e i)⟫_ℝ)/g‖≤_
  by_cases h : g=0
  · simp only [h,div_zero,norm_zero];positivity
  rw [norm_div,Real.norm_of_nonneg (sqrt_nonneg _)]
  apply (div_le_iff₀ (lt_of_le_of_ne (sqrt_nonneg _) (Ne.symm h))).mpr
  have he (i : ι) : ‖C (e i)‖≤g := by
    rw [←sqrt_sq (norm_nonneg (C (e i)))]
    apply sqrt_le_sqrt
    rw [covarianceEnergy_eq_sum_norm_sq]
    exact Finset.single_le_sum (f:=fun j => ‖C (e j)‖^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have hd (i : ι) : ‖D v (e i)‖≤‖D‖*‖v‖ := by
    have b := (D v).le_opNorm (e i)
    rw [e.orthonormal.norm_eq_one i,mul_one] at b
    exact b.trans (D.le_opNorm v)
  apply (norm_sum_le ..).trans
  calc
    _≤∑ _i : ι,g*(‖D‖*‖v‖) := Finset.sum_le_sum fun i _ =>
      (norm_inner_le_norm _ _).trans (mul_le_mul (he i) (hd i) (norm_nonneg _) (sqrt_nonneg _))
    _=_ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul];dsimp only [D];ring

private theorem partial_covariance_norm (hπ : MemLp id 2 π₀) :
    Continuous (fun p : ℝ×E => ‖fderiv ℝ (posteriorCovariance π₀ p.1) p.2‖) := by
  let C := fun p : ℝ×E => posteriorCovariance π₀ p.1 p.2
  have hc := occupation_contDiff_covariance π₀ hπ
  have eq (p : ℝ×E) : fderiv ℝ (posteriorCovariance π₀ p.1) p.2=(fderiv ℝ C p).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
    have der : HasFDerivAt C (fderiv ℝ C p) (p.1,p.2) := ((hc.differentiable (by simp)) p).hasFDerivAt
    exact (der.comp p.2 (hasFDerivAt_prodMk_right (𝕜:=ℝ) p.1 p.2)).fderiv
  simp_rw [eq]
  exact ((hc.continuous_fderiv (by simp)).clm_comp continuous_const).norm

private theorem differentiate_mass_aux (hπ : MemLp id 2 π₀) (μ : Measure I) [IsFiniteMeasure μ]
    (s : I → ℝ) (Y : I → E → E) (J : I → E → E →L[ℝ] E) (cs : Continuous s)
    (cy : Continuous Y.uncurry) (hj : ∀ r x, HasFDerivAt (Y r) (J r x) x) (jn : ∀ r x, ‖J r x‖≤1)
    (z v : E) :
    let d := fun r : I => occupationSpeedDirection π₀ (s r) (Y r z) (J r z v)
    Integrable d μ ∧ HasLineDerivAt ℝ (fun x => ∫ r, sqrt (covarianceEnergy π₀ (s r) (Y r x)) ∂μ)
      (∫ r,d r ∂μ) z v := by
  intro d
  let x := fun k : ℝ => z+k • v
  let f := fun (r : I) (k : ℝ) => sqrt (covarianceEnergy π₀ (s r) (Y r (x k)))
  let df := fun k (r : I) => occupationSpeedDirection π₀ (s r) (Y r (x k)) (J r (x k) v)
  have tx : Continuous x := continuous_const.add (continuous_id.smul continuous_const)
  have idx : Continuous (fun p : I × ℝ => (p.1,x p.2)) := continuous_fst.prodMk (tx.comp continuous_snd)
  have geom : Continuous (fun p : I × ℝ => (s p.1,Y p.1 (x p.2))) := (cs.comp continuous_fst).prodMk
    (cy.comp idx)
  have cf : Continuous f.uncurry := by
    change Continuous ((fun p : ℝ × E => sqrt (covarianceEnergy π₀ p.1 p.2)) ∘ (fun p : I × ℝ => (s p.1,Y p.1 (x p.2))))
    exact (occupation_continuous_F π₀ hπ).comp geom
  have cx (k : ℝ) : HasDerivAt x v k := by
    simpa [x] using ((hasDerivAt_id k).smul_const v).const_add z
  have der (r : I) (k : ℝ) : HasDerivAt (f r) (df k r) k := by
    exact occupation_speed_curve_derivative π₀ hπ (s r) (fun k => Y r (x k)) _ k
      ((hj r (x k)).comp_hasDerivAt k (cx k))
  let size := fun p : I × ℝ => (Fintype.card ι : ℝ)*‖fderiv ℝ (posteriorCovariance π₀ (s p.1)) (Y p.1 (x p.2))‖*‖v‖
  have csize : Continuous size := (continuous_const.mul ((partial_covariance_norm π₀ hπ).comp geom)).mul continuous_const
  let K := Icc (-1:ℝ) 1
  obtain ⟨B,bd⟩ := (isCompact_univ.prod (isCompact_Icc (a:=(-1:ℝ)) (b:=1))).exists_bound_of_continuousOn csize.continuousOn
  have bound (r : I) (k : ℝ) (hk : k∈K) : ‖df k r‖≤B := by
    have hop : ‖J r (x k)‖≤1 := jn r (x k)
    have jv : ‖J r (x k) v‖≤‖v‖ := ((J r (x k)).le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) hop)
    have diff := speed_differential_bound π₀ (s r) (Y r (x k)) (J r (x k) v)
    have pos : 0≤(Fintype.card ι : ℝ)*‖fderiv ℝ (posteriorCovariance π₀ (s r)) (Y r (x k))‖ := by positivity
    exact (diff.trans (mul_le_mul_of_nonneg_left jv pos)).trans
      ((le_abs_self (size (r,k))).trans (bd (r,k) ⟨mem_univ _,hk⟩))
  have cfk (k : ℝ) : Continuous (fun r => f r k) := by
    change Continuous (f.uncurry ∘ fun r : I => (r,k))
    exact cf.comp (continuous_id.prodMk (continuous_const (y:=k)))
  have md : Measurable (df 0) := by
    rw [show df 0=fun r => deriv (f r) 0 from funext fun r => (der r 0).deriv.symm]
    change Measurable ((fun p : I × ℝ => deriv (f p.1) p.2) ∘ fun r : I => (r,(0:ℝ)))
    exact (measurable_deriv_with_param (f:=f) cf).comp (measurable_id.prodMk (measurable_const (a:=(0:ℝ))))
  obtain ⟨integ,deriv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ)
    (F:=fun k r => f r k) (F':=df) (s:=K) (bound:=fun _ => B) (Icc_mem_nhds (by norm_num) (by norm_num))
    (Eventually.of_forall fun k => (cfk k).aestronglyMeasurable)
    ((cfk 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    md.aestronglyMeasurable (ae_of_all _ bound) (integrable_const B) (ae_of_all _ fun r k _ => der r k)
  exact ⟨by simpa only [df,x,zero_smul,add_zero,d] using integ,
    by simpa only [HasLineDerivAt,df,f,x,zero_smul,add_zero,d] using deriv⟩

variable (hD : 0≤D) (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D)
  (ep : 0≤η) (e1 : η≤1) (hab : a≤b) (ξ : C(unitInterval, EuclideanSpace ℝ ι))

/-- Differentiate actual frozen occupancy under any finite measure on the unit
clock. Nonexpansiveness bounds every Jacobian in the dominated differentiation. -/
theorem frozen_mass_direction (μ : Measure I) [IsFiniteMeasure μ] (z v : E) :
    let Y := frozenCurve π₀ hD hm ep e1 hab ξ
    let s := fun r : I => b-(b-a)*r.val
    let J := fun (r : I) (x : E) => fderiv ℝ (fun y => Y y r) x
    let d := fun r : I => occupationSpeedDirection π₀ (s r) (Y z r) (J r z v)
    Integrable d μ ∧ HasLineDerivAt ℝ (fun x => ∫ r, sqrt (covarianceEnergy π₀ (s r) (Y x r)) ∂μ)
      (∫ r,d r ∂μ) z v := by
  intro Y s J d
  let hπ := memLp_prior_of_nn_moment π₀ hm
  exact differentiate_mass_aux π₀ (memLp_prior_of_nn_moment π₀ hm) μ s
    (fun r x => Y x r) J (continuous_const.sub (continuous_const.mul continuous_subtype_val))
    (frozen_continuous_pair π₀ hD hm ep e1 hab ξ)
    (fun r x => by
      obtain ⟨_,_,_,hj⟩ := frozen_endpoint_jacobian π₀ hD hm ep e1 hab ξ x
      exact (hj r r.2).differentiableAt.hasFDerivAt)
    (frozen_jacobian_norm π₀ hD hm ep e1 hab ξ) z v

/-- Lebesgue measure on the unit prefix parameter, expressed on its compact subtype. -/
def unitClockMeasure : Measure I := (volume.restrict (Ioc (0:ℝ) 1)).map (projIcc 0 1 zero_le_one)

instance : IsFiniteMeasure unitClockMeasure := by
  unfold unitClockMeasure
  infer_instance

/-- Endpoint derivative of the precise physical prefix mass in prefix_frozen_mass_law.
The duration multiplies the unit-clock integral once. -/
theorem frozen_unitMass_direction (z v : E) :
    let Y := frozenCurve π₀ hD hm ep e1 hab ξ
    let s := fun r : I => b-(b-a)*r.val
    let d := fun r : I => occupationSpeedDirection π₀ (s r) (Y z r)
      (fderiv ℝ (fun y => Y y r) z v)
    Integrable d unitClockMeasure ∧
      HasLineDerivAt ℝ (fun y => unitMass π₀ a b (frozenSolve π₀ hD hm ep e1 hab y ξ))
        ((b-a)*∫ r,d r ∂unitClockMeasure) z v := by
  intro Y s d
  let F := fun (r : I) (x : E) => sqrt (covarianceEnergy π₀ (s r) (Y x r))
  let hπ := memLp_prior_of_nn_moment π₀ hm
  let R := projIcc (0:ℝ) 1 zero_le_one
  have cs : Continuous s := continuous_const.sub (continuous_const.mul continuous_subtype_val)
  have cf (x : E) : Continuous (fun r => F r x) := by
    change Continuous ((fun p : ℝ×E => sqrt (covarianceEnergy π₀ p.1 p.2)) ∘ fun r : I => (s r,Y x r))
    exact (occupation_continuous_F π₀ hπ).comp (cs.prodMk ((Y x).continuous.comp continuous_subtype_val))
  have eq (x : E) : unitMass π₀ a b (frozenSolve π₀ hD hm ep e1 hab x ξ) =
      (b-a)*∫ r,F r x ∂unitClockMeasure := by
    unfold unitClockMeasure unitMass
    rw [integral_map (show Measurable R from continuous_projIcc.measurable).aemeasurable (cf x).aestronglyMeasurable,
      intervalIntegral.integral_of_le zero_le_one]
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with r hr
    have hI : r∈Icc (0:ℝ) 1 := ⟨hr.1.le,hr.2⟩
    change sqrt (covarianceEnergy π₀ (b-(b-a)*r) (Y x r))=F (projIcc 0 1 zero_le_one r) x
    rw [projIcc_of_mem _ hI]
  obtain ⟨integr,der⟩ := frozen_mass_direction π₀ hD hm ep e1 hab ξ unitClockMeasure z v
  refine ⟨integr,?_⟩
  simp_rw [eq]
  exact (show HasDerivAt (fun k : ℝ => ∫ r,F r (z+k • v) ∂unitClockMeasure) (∫ r,d r ∂unitClockMeasure) 0 from der).const_mul (b-a)

end SqrtDiffusion.November.CorrectedDriver
