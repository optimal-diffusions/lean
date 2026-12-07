import SqrtDiffusion.Predictor.NovemberCausalPhysicalPrefix
import SqrtDiffusion.Predictor.NovemberPaperExactFlowP2

/-! Interpret the actual exact-flow P2 derivative bound as a bound for
the exact centered velocity and for the displacement from the Euler
trajectory. Use within derivatives at the endpoints. -/

open MeasureTheory Set Filter SqrtDiffusion.Diffusion SqrtDiffusion.Posterior
open scoped ENNReal Topology
noncomputable section
namespace SqrtDiffusion.Predictor.NovemberCausal

variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "CF" => EuclideanSpace ℂ ι
theorem exactCenteredDisplacement_hasDerivWithinAt
    (prior : Measure E) [IsProbabilityMeasure prior]
    {D s H : ℝ} (hD : 0 ≤ D)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal D)
    (hH : 0 < H) (z : E)
    {t : ℝ} (ht : t ∈ Icc 0 H) :
    HasDerivWithinAt (exactCenteredDisplacement prior (s := s) hD hm hH.le z) ((exactCenteredVelocity prior hD hm (le_add_of_nonneg_right (a := s) hH.le) z) t) (Icc 0 H) t := by
  let v := exactElapsedVelocity prior hD hm (le_add_of_nonneg_right (a := s) hH.le) z
  have hmean := continuous_posteriorMean_joint prior (memLp_prior_of_nn_moment prior hm)
  have hpt : Continuous (exactElapsed prior hD hm (le_add_of_nonneg_right (a := s) hH.le) z) :=
    (forcingExtension (le_add_of_nonneg_right (a := s) hH.le) (exactFlow prior hD hm (le_add_of_nonneg_right (a := s) hH.le) z)).continuous.comp
      (continuous_const.add continuous_id)
  have hvel : Continuous v := hmean.comp ((continuous_const.add continuous_id).prodMk hpt)
  have hd := intervalIntegral.integral_hasDerivAt_right (hvel.intervalIntegrable 0 t)
    hvel.stronglyMeasurable.stronglyMeasurableAtFilter hvel.continuousAt
  have he := ((Real.hasDerivAt_exp t).sub_const 1).smul_const (Channel.posteriorMean prior s z)
  refine (hd.sub he).hasDerivWithinAt.congr ?_ ?_
  · intro u hu
    have hEq : (∫ v' in 0..u, v v') = exactElapsed prior hD hm (le_add_of_nonneg_right (a := s) hH.le) z u - z :=
      (exactElapsed_integral prior hD hm (le_add_of_nonneg_right (a := s) hH.le) z ⟨hu.1, by linarith [hu.2]⟩).2
    change exactElapsed prior hD hm (le_add_of_nonneg_right (a := s) hH.le) z u-z-(Real.exp u-1) • Channel.posteriorMean prior s z = _
    simp only [Pi.sub_apply,hEq]
  · have hEq : (∫ v' in 0..t, v v') = exactElapsed prior hD hm (le_add_of_nonneg_right (a := s) hH.le) z t - z :=
      (exactElapsed_integral prior hD hm (le_add_of_nonneg_right (a := s) hH.le) z ⟨ht.1, by linarith [ht.2]⟩).2
    change exactElapsed prior hD hm (le_add_of_nonneg_right (a := s) hH.le) z t-z-(Real.exp t-1) • Channel.posteriorMean prior s z = _
    simp only [Pi.sub_apply,hEq]

theorem exactCenteredVelocity_eq_derivWithin
    (prior : Measure E) [IsProbabilityMeasure prior]
    {D s H : ℝ} (hD : 0 ≤ D)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal D)
    (hH : 0 < H) (z : E)
    {t : ℝ} (ht : t ∈ Icc 0 H) :
    (exactCenteredVelocity prior hD hm (le_add_of_nonneg_right (a := s) hH.le) z) t = derivWithin (exactCenteredDisplacement prior (s := s) hD hm hH.le z) (Icc 0 H) t :=
  ((exactCenteredDisplacement_hasDerivWithinAt prior hD hm hH z ht).derivWithin
    (uniqueDiffOn_Icc hH t ht)).symm

/-- The case n=0 of the exact P2 Cauchy bound is an actual velocity estimate. -/
theorem norm_exactCenteredVelocity_le_of_p2
    (prior : Measure E) [IsProbabilityMeasure prior]
    {D s H : ℝ} (hD : 0 ≤ D)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal D)
    (hH : 0 < H) (z : E)
    {γ τ A F : ℝ}
    (p2 : ExactFlowP2 prior (s := s) hD hm hH z γ τ A F) {t : ℝ} (ht : t ∈ Icc 0 H) :
    ‖(exactCenteredVelocity prior hD hm (le_add_of_nonneg_right (a := s) hH.le) z) t‖ ≤ A := by
  rw [exactCenteredVelocity_eq_derivWithin prior hD hm hH z ht]
  simpa only [Nat.zero_add, iteratedDerivWithin_one, Nat.factorial_zero, Nat.cast_one, one_mul,
    pow_zero, div_one] using p2.derivWithin t ht 0

/-- The named exact trajectory is displaced by at most t A from its Euler
curve; this uses the exact within derivative and no smoother extension of
the algorithm's computed guide. -/
theorem norm_exactCenteredDisplacement_le_of_p2
    (prior : Measure E) [IsProbabilityMeasure prior]
    {D s H : ℝ} (hD : 0 ≤ D)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal D)
    (hH : 0 < H) (z : E)
    {γ τ A F : ℝ}
    (p2 : ExactFlowP2 prior (s := s) hD hm hH z γ τ A F) {t : ℝ} (ht : t ∈ Icc 0 H) :
    ‖(exactCenteredDisplacement prior (s := s) hD hm hH.le z) t‖ ≤ t*A := by
  have hd := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun v hv => exactCenteredDisplacement_hasDerivWithinAt prior hD hm hH z hv)
    (fun v hv => norm_exactCenteredVelocity_le_of_p2 prior hD hm hH z p2 hv)
    (convex_Icc 0 H) (show (0:ℝ) ∈ Icc 0 H from ⟨le_rfl,hH.le⟩) ht
  have hZero : (exactCenteredDisplacement prior (s := s) hD hm hH.le z) 0 = 0 := by
    change exactElapsed prior hD hm (le_add_of_nonneg_right (a := s) hH.le) z 0-z-(Real.exp 0-1) • Channel.posteriorMean prior s z = 0
    simp [exactElapsed_initial]
  rw [hZero, sub_zero, sub_zero, Real.norm_of_nonneg ht.1, mul_comm] at hd
  exact hd

/-- Finite-order smoothness on the physical interval follows directly
from the named flow's equality to its local holomorphic solution. -/
theorem contDiffOn_exactCenteredDisplacement_of_complex
    (prior : Measure E) [IsProbabilityMeasure prior]
    {D s H : ℝ} (hD : 0 ≤ D)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal D)
    (hH : 0 < H) (z : E)
    {γ τ : ℝ} (hγ : 0 < γ) (hτ : 0 < τ)
    {P : ℂ → CF} (hZero : P 0 = 0)
    (hDer : ∀ t ∈ interior (centeredPicardTimeDomain H γ τ),
      HasDerivAt P (centeredVelocity prior s z (t,P t)) t)
    (hReal : ∀ r ∈ Icc (0:ℝ) H, HasDerivAt (fun v : ℝ => picardRealPart (P (v:ℂ)))
      (realCenteredPicardVelocity prior s z r (picardRealPart (P (r:ℂ)))) r) (n : ℕ) :
    ContDiffOn ℝ n (exactCenteredDisplacement prior (s := s) hD hm hH.le z) (Icc 0 H) := by
  let Q : ℝ → E := fun v => picardRealPart (P (v:ℂ))
  have hQ0 : Q 0 = 0 := by simp [Q,hZero]
  have hEq := exactCenteredDisplacement_eqOn_of_centeredODE prior hD hm hH.le z hQ0 hReal
  refine (show ContDiffOn ℝ n Q (Icc 0 H) from ?_).congr hEq
  intro r hr
  have hrInt : (r:ℂ) ∈ interior (centeredPicardTimeDomain H γ τ) :=
    closedBall_subset_interior_centeredPicardTimeDomain hγ hτ hr
      (Metric.mem_closedBall_self (mul_nonneg hγ.le (add_nonneg hr.1 hτ.le)))
  have hP : DifferentiableOn ℂ P (interior (centeredPicardTimeDomain H γ τ)) :=
    fun t ht => (hDer t ht).differentiableAt.differentiableWithinAt
  have hc : ContDiffAt ℂ n P (r:ℂ) :=
    (hP.analyticAt (isOpen_interior.mem_nhds hrInt)).contDiffAt
  exact ((picardRealPart (ι := ι)).contDiff.contDiffAt.comp r
    ((hc.restrict_scalars ℝ).comp r Complex.ofRealCLM.contDiff.contDiffAt)).contDiffWithinAt


set_option maxHeartbeats 1000000 in
/-- Smoothness is supplied from the same literal finite Picard retention and
paper schedule that supply the P2 quantitative derivative bounds. -/
theorem contDiffOn_exactCenteredDisplacement_of_retainedSourceStart
    (prior : Measure E) [IsProbabilityMeasure prior] {Dprior s : ℝ}
    (hDprior : 0 ≤ Dprior)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal Dprior)
    (z : E) {h γ L₁ lev D f κ a b Csp cPic : ℝ}
    (P : SelectedMargins.PaperSchedule f (160*κ) (1/32) (32*κ) a b Csp)
    (hh : 0 < h) (hγ : 0 < γ) (hγs : γ ≤ 1/16)
    (hlev : 1 ≤ lev) (hlevD : lev ≤ 2*D) (hD : 1 ≤ D)
    (hf : 1 ≤ f) (hκ : 1 ≤ κ) (ha : 0 ≤ a) (haf : a ≤ 1/360)
    (hL₁ : 1 ≤ L₁) (hsp : 0 < Csp) (hℓ : 1 ≤ Csp*L₁)
    (hl : L₁*h*lev = P.step) (hd : L₁*h*Real.sqrt D ≤ P.step)
    (hlog : Real.log (2+D) ≤ b*(Csp*L₁))
    (hCP : b*Csp+2*SelectedMargins.picardSlackCoeff (1/32) a ≤ cPic) :
    let ℓ := Csp*L₁
    let p := P.amp*ℓ
    let τ := min h (1/(p*D))
    let KPic := Nat.ceil (cPic*L₁)
    let initial := picardSourceStartingSet prior s (κ*D) (f*lev)
    z ∈ picardRetainedStart prior initial s h γ τ p ℓ (KPic+1) →
    ∀ n : ℕ, ContDiffOn ℝ n (exactCenteredDisplacement prior (s := s) hDprior hm hh.le z) (Icc 0 h) := by
  dsimp only
  intro hz
  let ℓ := Csp*L₁
  let p := P.amp*ℓ
  let τ := min h (1/(p*D))
  let KPic := Nat.ceil (cPic*L₁)
  let initial := picardSourceStartingSet prior s (κ*D) (f*lev)
  have hκD : 1 ≤ κ*D := one_le_mul_of_one_le_of_one_le hκ hD
  have hκ₀ : 0 < 32*κ := by linarith
  have hw : 0 ≤ 160*κ := by linarith
  have hinit : ∀ y ∈ initial, PicardStartingCaps prior s y (1/32) ((32*κ)*D) (f*lev) ((160*κ)*D) := by
    intro y hy
    simpa only [mul_assoc] using picardStartingCaps_on_sourceStartingSet prior s hκD y hy
  have haK : 2*a^2 ≤ 32*κ := by
    have h1 := pow_le_pow_left₀ ha (haf.trans (by norm_num : (1:ℝ)/360 ≤ 1)) 2
    nlinarith only [h1,hκ]
  obtain ⟨hp,hMoment,hx,hxa⟩ := P.high_moment hℓ hlog
  obtain ⟨hbud,_,hτ,hτh,_⟩ := SelectedMargins.paper_schedules hh
    (by linarith only [hD] : 0 < D) (by linarith only [hL₁] : 0 < L₁)
    hsp P.amp_pos P.step_bound hl hd
  obtain ⟨hSmall,hAr,hG⟩ := SelectedMargins.gates_of_selected_schedule hp hh.le hγ.le hγs hτ.le hτh
    hlev hlevD hD hf hw hκ₀ ha haf haK (by norm_num : (0:ℝ) < 1/32) P.small hbud
    (by linarith only [hℓ] : 0 ≤ ℓ) hMoment hx hxa
  obtain ⟨_,hContract,hSlack⟩ := SelectedMargins.picard_finite_tail_of_paper_schedule P hh hγ hγs
    hlev hlevD hD hf hw (by norm_num) hκ₀.le ha hL₁ hsp hℓ hl hd hlog hCP
  obtain ⟨U,_,hZero,hDer,hReal,_⟩ := centeredPicard_solution_of_retainedStart prior
    initial s z hh.le hγ hτ hp (by linarith only [hℓ] : 0 ≤ ℓ) (by norm_num : (0:ℝ) < 1/32)
    (mul_pos hκ₀ (by linarith only [hD])) hinit hSmall KPic hz
    hG.short hG.moment hG.amp hG.vel hContract hAr hSlack
  exact contDiffOn_exactCenteredDisplacement_of_complex prior hDprior hm hh z hγ hτ hZero hDer hReal

end SqrtDiffusion.Predictor.NovemberCausal
