import SqrtDiffusion.November.PersistenceNetRetention
import SqrtDiffusion.November.PersistenceMovingTwoStart
open MeasureTheory Real Set SqrtDiffusion.Channel
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Scalar budgets at twice the amplification exponent; ρ is the time-net spacing. -/
structure PersistenceExitBudget (K p L V A B₁ ε H γ τ₀ ρ : ℝ) : Prop where
  baseline : 1≤K
  amplification : 1≤p
  covariance : 0≤L
  velocity : 0≤V
  projected : 0≤A
  derivative : 0≤B₁
  distortion : ε∈Ico 0 1
  horizon : H≤1/16
  cone : γ∈Icc 0 (1/16384:ℝ)
  shift : τ₀∈Icc 0 H
  dimension : ((2*p)*H)^2*K≤1/65536
  step : (2*p)*H*L≤1/256
  origin : 96*γ*(2*p)*τ₀≤1/32
  short : 96*γ*(2*p)*τ₀*(64*K+V^2)≤1
  size : 4*(2*p)*(2*H*A)≤1/8
  jacobian : 4*(2*p)*B₁≤1/8
  separation : 16*A≤ε*sqrt L
  precision : p*H≤1/1024
  spacing : 24*p*ρ*(64*K+V^2)≤1

/-- Geometry at the mesh points, stated as size, spatial derivative, and
a Euclidean two-start bound for nearby posterior means only. -/
structure PersistenceIterateGeometry (π₀ : Measure E) [IsProbabilityMeasure π₀]
    (s p L V A B₁ ε H γ τ₀ : ℝ) (S : Set E) (J : Finset ℂ) (d : E→ℂ→E×E) : Prop where
  measurable_node : ∀ u∈J,Measurable (fun z => d z u)
  size : ∀ z∈S,∀ u∈J,‖(d z u).1‖+‖(d z u).2‖≤V*‖u‖
  time_lipschitz : ∀ z∈S,∀ t∈startPicardDomain H γ τ₀,∀ u∈J,
    ‖(d z t).1-(d z u).1‖+‖(d z t).2-(d z u).2‖≤V*‖t-u‖
  spatial : ∀ u∈J,12*γ*τ₀<‖u‖ → ∃ D : ℝ→E→E→L[ℝ]E, ∀ σ∈({-1,1}:Finset ℝ),
    let b := fun z => transportSignedField u σ (d z u)
    Measurable (D σ) ∧ (∀ z∈S,HasFDerivWithinAt b (D σ z) S z) ∧
    (∀ z∈S,‖b z‖≤‖u‖*A) ∧ (∀ z∈S,transportHS (D σ z)≤B₁^2) ∧
    ∃ j : ℝ,4*(2*p)*j≤ε ∧ ∀ x∈S,∀ y∈S,‖posteriorMean π₀ s y-posteriorMean π₀ s x‖≤sqrt L →
      ‖b y-b x‖≤j*‖y-x‖

/-- Full complex-domain physical exit estimate for any one moving iterate
with the stated geometry. The mesh tests use amplitude 2p, but the
continuum exit event uses the manuscript's original amplitude p. -/
theorem persistence_moving_retention (π₀ : Measure E) [IsProbabilityMeasure π₀] (hπ : MemLp id 2 π₀)
    {s K p L V A B₁ ε H γ τ₀ ρ b : ℝ} (cal : PersistenceExitBudget K p L V A B₁ ε H γ τ₀ ρ) (hb : 1≤b)
    (S : Set E) (hS : MeasurableSet S) (good : S⊆startP1 π₀ s K) (low : ∀ z∈S,sqrt (covarianceEnergy π₀ s z)≤L)
    (J : Finset ℂ) (inside : ∀ u∈J,u∈startPicardDomain H γ τ₀)
    (net : ∀ t∈startPicardDomain H γ τ₀,∃ u∈J,‖t-u‖≤ρ)
    (d : E→ℂ→E×E) (geom : PersistenceIterateGeometry π₀ s p L V A B₁ ε H γ τ₀ S J d) :
    ∃ R : Set E, MeasurableSet R ∧ R⊆S ∧
      (∀ z∈R,∀ t∈startPicardDomain H γ τ₀,startPicardPotential π₀ s p z t (d z t)≤b) ∧
      (outputLaw π₀ s) (S \ R) ≤ (J.card:ℝ≥0∞)*((1+4*(1+ENNReal.ofReal (exp 1)))/ENNReal.ofReal (exp b)) := by
  classical
  let μ := outputLaw π₀ s
  let F := fun u z => ENNReal.ofReal (exp (startPicardPotential π₀ s (2*p) z u (d z u)))
  let T := ENNReal.ofReal (exp b)
  let B := fun u => {z | T≤F u z}
  have p0 := zero_le_one.trans cal.amplification
  have H0 := cal.shift.1.trans cal.shift.2
  have K0 := zero_le_one.trans cal.baseline
  have gamma : γ∈Icc 0 (1/100:ℝ) := ⟨cal.cone.1,by linarith only [cal.cone.2]⟩
  have ht {t} (ht : t∈startPicardDomain H γ τ₀) := (persistence_cone_bounds cal.horizon gamma cal.shift ht).1
  have mf u (hu : u∈J) : Measurable (F u) := (continuous_exp.measurable.comp
    (measurable_startPicardPotential π₀ s (2*p) u (geom.measurable_node u hu))).ennreal_ofReal
  have node u (hu : u∈J) : (∫⁻ z in S,F u z ∂μ)≤1+4*(1+ENNReal.ofReal (exp 1)) := by
    apply persistence_picard_charge π₀ hπ cal.baseline (by linarith only [cal.amplification]) cal.covariance
      cal.horizon cal.cone cal.shift cal.dimension cal.step cal.origin cal.short
      (show 0≤2*H*A by have := cal.projected;positivity) cal.derivative cal.size cal.jacobian
      cal.distortion.2 S hS good low (inside u hu) _ (geom.measurable_node u hu) (fun _ z hz => geom.size z hz u hu)
    intro long
    obtain ⟨D,gh⟩ := geom.spatial u hu long
    refine ⟨D,?_⟩
    intro σ hσ
    obtain ⟨m,df,am,en,j,hj,cl⟩ := gh σ hσ
    refine ⟨m,df,fun z hz => (am z hz).trans (mul_le_mul_of_nonneg_right (ht (inside u hu)) cal.projected),en,?_⟩
    exact persistence_projected_two_start π₀ hπ (by positivity) (norm_nonneg _) cal.distortion.1
      (persistence_signed_lower cal.horizon gamma cal.shift (inside u hu) long hσ) cal.separation hj S _ am cl
  have inc : {z∈S | ∃ t∈startPicardDomain H γ τ₀,b<startPicardPotential π₀ s p z t (d z t)}
      ⊆ ⋃ u∈J,(B u ∩ S) := by
    rintro z ⟨hz,t,het,bad⟩
    obtain ⟨u,hu,dist⟩ := net t het
    have hn := ht (inside u hu)
    have Hs : ‖u‖≤1/8 := by linarith only [hn,cal.horizon]
    have ts : ‖t‖≤1/8 := by linarith only [ht het,cal.horizon]
    have pr : 16*p*‖u‖≤1/32 := by nlinarith only [mul_le_mul_of_nonneg_left hn p0,cal.precision]
    have w0 : 0≤24*p*‖t-u‖ := by positivity
    have v0 : 0≤64*K+V^2 := by positivity
    have mesh : 24*p*‖t-u‖*(64*K+V^2)≤1 := (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left dist (show 0≤24*p by positivity)) v0).trans cal.spacing
    have prec : 24*p*‖t-u‖≤1/32 := by
      nlinarith only [mesh,mul_le_mul_of_nonneg_left (show 64≤64*K+V^2 by nlinarith only [cal.baseline,sq_nonneg V]) w0]
    have fail : b<startPicardPotential π₀ s (2*p) z u (d z u) := by
      by_contra! h
      exact bad.not_ge (persistence_picard_net_retention π₀ (good hz) p0 cal.velocity hb ts Hs _ _
        (geom.size z hz u hu) (geom.time_lipschitz z hz t het u hu) pr prec mesh h)
    exact mem_iUnion.mpr ⟨u,mem_iUnion.mpr ⟨hu,ENNReal.ofReal_le_ofReal (exp_le_exp.mpr fail.le),hz⟩⟩
  let bad := ⋃ u∈J,(B u ∩ S)
  have mb : MeasurableSet bad := J.measurableSet_biUnion (fun u hu => (measurableSet_le measurable_const (mf u hu)).inter hS)
  refine ⟨S \ bad,hS.diff mb,sdiff_subset,?_,?_⟩
  · intro z hz t ht'
    by_contra! h
    exact hz.2 (inc ⟨hz.1,t,ht',h⟩)
  have exc : S \ (S \ bad) ⊆ bad := by intro z hz; by_contra hh;exact hz.2 ⟨hz.1,hh⟩
  apply (measure_mono exc).trans ((measure_biUnion_finset_le J _).trans _)
  calc
    _ ≤ ∑ _u ∈ J,(1+4*(1+ENNReal.ofReal (exp 1)))/T := by
      apply Finset.sum_le_sum
      intro u hu
      rw [←Measure.restrict_apply (μ:=μ) (measurableSet_le measurable_const (mf u hu))]
      exact (meas_ge_le_lintegral_div (μ:=μ.restrict S) (mf u hu).aemeasurable
        (ENNReal.ofReal_pos.mpr (exp_pos b)).ne' ENNReal.ofReal_ne_top).trans (ENNReal.div_le_div_right (node u hu) T)
    _ = _ := by simp [nsmul_eq_mul,T]
theorem persistence_moving_exit_mass (π₀ : Measure E) [IsProbabilityMeasure π₀] (hπ : MemLp id 2 π₀)
    {s K p L V A B₁ ε H γ τ₀ ρ b : ℝ} (cal : PersistenceExitBudget K p L V A B₁ ε H γ τ₀ ρ) (hb : 1≤b)
    (S : Set E) (hS : MeasurableSet S) (good : S⊆startP1 π₀ s K) (low : ∀ z∈S,sqrt (covarianceEnergy π₀ s z)≤L)
    (J : Finset ℂ) (inside : ∀ u∈J,u∈startPicardDomain H γ τ₀)
    (net : ∀ t∈startPicardDomain H γ τ₀,∃ u∈J,‖t-u‖≤ρ)
    (d : E→ℂ→E×E) (geom : PersistenceIterateGeometry π₀ s p L V A B₁ ε H γ τ₀ S J d) :
    (outputLaw π₀ s) {z∈S | ∃ t∈startPicardDomain H γ τ₀,b<startPicardPotential π₀ s p z t (d z t)}
      ≤ (J.card:ℝ≥0∞)*((1+4*(1+ENNReal.ofReal (exp 1)))/ENNReal.ofReal (exp b)) := by
  obtain ⟨R,_,_,safe,mass⟩ := persistence_moving_retention π₀ hπ cal hb S hS good low J inside net d geom
  apply (measure_mono _).trans mass
  rintro z ⟨hz,t,ht,fail⟩
  exact ⟨hz,fun hr => fail.not_ge (safe z hr t ht)⟩
end SqrtDiffusion.November
