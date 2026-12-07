import SqrtDiffusion.Predictor.NovemberRealCauchyTransfer
import SqrtDiffusion.Predictor.NovemberCausalExactFlow

/-! Uniqueness identifies the real Picard solution with the named, oracle-free
probability flow. The time shift and Euler correction are explicit. -/
noncomputable section
open MeasureTheory Set SqrtDiffusion.Posterior SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal Topology
namespace SqrtDiffusion.Predictor.NovemberCausal
variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- Undo the Euler centering in elapsed time; its derivative cancels the
subtracted Euler drift exactly. -/
theorem hasDerivAt_uncenteredPicard (s : ℝ) (z : E) {Q : ℝ → E} {r : ℝ}
    (hQ : HasDerivAt Q (realCenteredPicardVelocity prior s z r (Q r)) r) :
    HasDerivAt (fun v : ℝ => channelEulerPoint prior s v z (Q v))
      (Channel.posteriorMean prior (s+r) (channelEulerPoint prior s r z (Q r))) r := by
  have he := ((Real.hasDerivAt_exp r).sub_const 1).smul_const (Channel.posteriorMean prior s z)
  have hd := (he.const_add z).add hQ
  unfold realCenteredPicardVelocity at hd
  rw [add_sub_cancel] at hd
  exact hd

/-- Any real centered solution with the correct initial value uncenters to
the *named* probability-flow path on its entire interval. This uses the
existing uniqueness theorem for the physical reverse drift at eta zero,
not a redefinition of that path in terms of the candidate. -/
theorem exactFlow_eq_eulerPoint_of_centeredODE {D s H : ℝ} (hD : 0 ≤ D)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal D)
    (hH : 0 ≤ H) (z : E) {Q : ℝ → E} (hQ0 : Q 0 = 0)
    (hQ : ∀ r ∈ Icc (0:ℝ) H, HasDerivAt Q (realCenteredPicardVelocity prior s z r (Q r)) r) :
    ∀ r, (hr : r ∈ Icc (0:ℝ) H) →
      exactFlow prior hD hm (le_add_of_nonneg_right hH) z
        ⟨s+r, ⟨le_add_of_nonneg_right hr.1, add_le_add_right hr.2 s⟩⟩ =
          channelEulerPoint prior s r z (Q r) := by
  let hab : s ≤ s+H := le_add_of_nonneg_right hH
  let Y : ℝ → E := fun t => channelEulerPoint prior s (t-s) z (Q (t-s))
  have hY (t : ℝ) (ht : t ∈ Icc s (s+H)) :
      HasDerivAt Y (Channel.posteriorMean prior t (Y t)) t := by
    have hr : t-s ∈ Icc (0:ℝ) H := ⟨sub_nonneg.mpr ht.1,by linarith [ht.2]⟩
    have hd := hasDerivAt_uncenteredPicard prior s z (hQ (t-s) hr)
    rw [show s+(t-s)=t by ring] at hd
    have htime : HasDerivAt (fun v : ℝ => v-s) 1 t := (hasDerivAt_id t).sub_const s
    simpa only [Function.comp_def, one_smul] using hd.scomp t htime
  have hcont : ContinuousOn Y (Icc s (s+H)) :=
    fun t ht => (hY t ht).continuousAt.continuousWithinAt
  let X : VectorPath s (s+H) ι :=
    ⟨fun t => Y t, continuousOn_iff_continuous_domRestrict.mp hcont⟩
  have hstart : X ⟨s,le_rfl,hab⟩ = z := by
    change Y s = z
    simp [Y,channelEulerPoint,hQ0]
  have hsol : IsForcedReversePath prior 0 hab z 0 X := by
    apply isForcedReversePath_of_centered_derivative prior (memLp_prior_of_nn_moment prior hm)
      hab z 0 X hstart
    intro t ht
    have hfield : forcedDriftIntegrand prior 0 hab X t = Channel.posteriorMean prior t (Y t) := by
      simp only [forcedDriftIntegrand,reverseDrift,forcingExtension_of_mem hab X ht,
        add_zero,one_smul,zero_smul,sub_zero]
      rfl
    rw [hfield]
    apply (hY t ht).hasDerivWithinAt.congr_of_mem _ ht
    intro u hu
    rw [forcingExtension_of_mem hab X hu, forcingIncrement_apply, forcingExtension_of_mem hab _ hu,
      forcingExtension_of_mem hab _ (show s ∈ Icc s (s+H) from ⟨le_rfl,hab⟩)]
    simp [X]
    rfl
  have hpath : exactFlow prior hD hm hab z = X := by
    apply reverseSolutionPath_eq_of_isSolution prior hD hm (eta := 0) (by norm_num) hab (z,0)
    change IsForcedReversePath prior 0 hab z (Real.sqrt (2*(0:ℝ)) • (0 : VectorPath s (s+H) ι)) X
    have hz0 : Real.sqrt (2*(0:ℝ)) • (0 : VectorPath s (s+H) ι) = 0 := by
      apply ContinuousMap.ext
      intro t
      change Real.sqrt (2*(0:ℝ)) • (0 : E) = 0
      exact smul_zero _
    rw [hz0]
    exact hsol
  intro r hr
  let t : Icc s (s+H) := ⟨s+r,⟨le_add_of_nonneg_right hr.1,add_le_add_right hr.2 s⟩⟩
  have ht := congrArg (fun v : VectorPath s (s+H) ι => v t) hpath
  change exactFlow prior hD hm hab z t = channelEulerPoint prior s (s+r-s) z (Q (s+r-s)) at ht
  simpa only [add_sub_cancel_left] using ht

/-- The named flow displacement in elapsed time, using the existing
continuous extension only to make a total real function. The extension
need not have the physical two-sided derivatives at the endpoints. -/
def exactCenteredDisplacement {D s H : ℝ} (hD : 0 ≤ D)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal D)
    (hH : 0 ≤ H) (z : E) (r : ℝ) : E :=
  forcingExtension (le_add_of_nonneg_right hH)
      (exactFlow prior hD hm (s := s) (le_add_of_nonneg_right hH) z) (s+r) -
    z - (Real.exp r-1) • Channel.posteriorMean prior s z

theorem exactCenteredDisplacement_eqOn_of_centeredODE {D s H : ℝ} (hD : 0 ≤ D)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal D)
    (hH : 0 ≤ H) (z : E) {Q : ℝ → E} (hQ0 : Q 0 = 0)
    (hQ : ∀ r ∈ Icc (0:ℝ) H, HasDerivAt Q (realCenteredPicardVelocity prior s z r (Q r)) r) :
    EqOn (exactCenteredDisplacement prior (s := s) hD hm hH z) Q (Icc 0 H) := by
  intro r hr
  have hmem : s+r ∈ Icc s (s+H) := ⟨le_add_of_nonneg_right hr.1,add_le_add_right hr.2 s⟩
  rw [exactCenteredDisplacement,forcingExtension_of_mem _ _ hmem,
    exactFlow_eq_eulerPoint_of_centeredODE prior hD hm hH z hQ0 hQ r hr]
  unfold channelEulerPoint
  abel

/-- The derivative half of (P2), for the **named exact channel flow** at an
actually retained source start. The first bound is valid on the closed
interval, with the genuine within-interval derivatives at the endpoints.
The second is the ordinary derivative in its interior. The separate
covariance half of P2 and the scalar schedule are not asserted here. -/
theorem exactCenteredDisplacement_cauchy_of_retainedSourceStart {D s H : ℝ} (hD : 0 ≤ D)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal D)
    (z : E) {γ τ p ℓ K₀ F A B : ℝ} (hH : 0 < H) (hγ : 0 < γ) (hτ : 0 < τ)
    (hp : 4 ≤ p) (hℓ : 0 ≤ ℓ) (hK₀ : 1 ≤ K₀)
    (hSmall : (2+2*Real.exp 2)*(2*Real.exp (4*ℓ/p)-2) ≤ 1/16) (N : ℕ)
    (hz : z ∈ picardRetainedStart prior (picardSourceStartingSet prior s K₀ F)
      s H γ τ p ℓ (N+1)) :
    let K := 32*K₀
    let H' := H+2*γ*(H+τ)
    let e := Real.exp 1
    let M := (8/(1/32)+4)*p*e*Real.sqrt K
    let J := 4*((2+2*Real.exp 2)*(2*Real.exp (4*ℓ/p)-2))
    let Tail := Real.sqrt (Real.exp (2-p)*((4/3:ℝ)^p*Real.exp ℓ))
    let Δ := exactCenteredDisplacement prior (s := s) hD hm hH.le z
    H' ≤ 1/4 → 2*p*(e+e^2)*H' ≤ (1/32)/4 →
    Real.sqrt (e^2*(F*J)) ≤ A → e^2*((e+J)*F+(160*K₀)*Tail) ≤ B →
    B*H' < 1 → A ≤ Real.sqrt K → M*((A*H')*((B*H')^N/(1-B*H'))) ≤ 1 →
    (∀ r ∈ Icc (0:ℝ) H, ∀ n : ℕ, ‖iteratedDerivWithin (n+1) Δ (Icc 0 H) r‖ ≤
      n.factorial*A/(γ*(r+τ))^n) ∧
    (∀ r ∈ Ioo (0:ℝ) H, ∀ n : ℕ, ‖iteratedDeriv (n+1) Δ r‖ ≤
      n.factorial*A/(γ*(r+τ))^n) := by
  dsimp only
  intro hShort hMoment hVel hJac hContraction hAr hSlack
  have hK : 0 < 32*K₀ := by linarith
  obtain ⟨P,_,hZero,hDer,hReal,hCauchy⟩ := centeredPicard_solution_of_retainedStart prior
    (picardSourceStartingSet prior s K₀ F) s z hH.le hγ hτ hp hℓ
    (by norm_num : (0:ℝ) < 1/32) hK (picardStartingCaps_on_sourceStartingSet prior s hK₀)
    hSmall N hz hShort hMoment hVel hJac hContraction hAr hSlack
  let Q : ℝ → E := fun v => picardRealPart (P (v:ℂ))
  have hQ0 : Q 0 = 0 := by simp [Q,hZero]
  have hEq := exactCenteredDisplacement_eqOn_of_centeredODE prior hD hm hH.le z hQ0 hReal
  have hQC := realPicardDisplacement_cauchy prior s z hγ hτ hDer hCauchy
  constructor
  · intro r hr n
    have hrInt : (r:ℂ) ∈ interior (centeredPicardTimeDomain H γ τ) :=
      closedBall_subset_interior_centeredPicardTimeDomain hγ hτ hr
        (Metric.mem_closedBall_self (mul_nonneg hγ.le (add_nonneg hr.1 hτ.le)))
    have hP : DifferentiableOn ℂ P (interior (centeredPicardTimeDomain H γ τ)) :=
      fun t ht => (hDer t ht).differentiableAt.differentiableWithinAt
    have hc : ContDiffAt ℂ (n+1 : ℕ) P (r:ℂ) :=
      (hP.analyticAt (isOpen_interior.mem_nhds hrInt)).contDiffAt
    have hQ : ContDiffAt ℝ (n+1 : ℕ) Q r :=
      (picardRealPart (ι := ι)).contDiff.contDiffAt.comp r
        ((hc.restrict_scalars ℝ).comp r Complex.ofRealCLM.contDiff.contDiffAt)
    rw [iteratedDerivWithin_congr hEq hr, iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hH) hQ hr]
    exact hQC r hr n
  · intro r hr n
    rw [(hEq.mono Ioo_subset_Icc_self).iteratedDeriv_of_isOpen isOpen_Ioo (n+1) hr]
    exact hQC r (Ioo_subset_Icc_self hr) n

end SqrtDiffusion.Predictor.NovemberCausal
