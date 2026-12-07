import SqrtDiffusion.Predictor.NovemberPaperRetainedLimit
import SqrtDiffusion.Predictor.NovemberExactFlowCovariance

/-! Join the two deterministic (P2) conclusions for the actual named exact
channel flow on the paper schedule. A single finite retention hypothesis
supplies both derivative and covariance bounds. -/
noncomputable section
open MeasureTheory Set SqrtDiffusion.Posterior
open scoped ENNReal
namespace SqrtDiffusion.Predictor.NovemberCausal

variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "CF" => EuclideanSpace ℂ ι
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The two deterministic conditions (P2) on the named physical flow;
the closed-interval time derivative is the true within derivative. -/
structure ExactFlowP2 {Dprior s H : ℝ}
    (hDprior : 0 ≤ Dprior)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal Dprior)
    (hH : 0 < H) (z : E) (γ τ A B : ℝ) : Prop where
  derivWithin : ∀ r ∈ Icc (0:ℝ) H, ∀ n : ℕ,
    ‖iteratedDerivWithin (n+1)
      (exactCenteredDisplacement prior (s := s) hDprior hm hH.le z) (Icc 0 H) r‖ ≤
      n.factorial*A/(γ*(r+τ))^n
  deriv : ∀ r ∈ Ioo (0:ℝ) H, ∀ n : ℕ,
    ‖iteratedDeriv (n+1) (exactCenteredDisplacement prior (s := s) hDprior hm hH.le z) r‖ ≤
      n.factorial*A/(γ*(r+τ))^n
  covariance : ∀ r, (hr : r ∈ Icc (0:ℝ) H) →
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s+r)
      (exactFlow prior hDprior hm (le_add_of_nonneg_right hH.le) z
        ⟨s+r, ⟨le_add_of_nonneg_right hr.1, add_le_add_right hr.2 s⟩⟩))) ≤ B

set_option maxHeartbeats 900000 in
/-- The named-flow Cauchy transfer takes the already checked retained-limit
analytic conclusions, independently of the numerical schedule. -/
theorem exactCenteredDisplacement_cauchy_of_centeredPicardLimit {Dprior s H : ℝ}
    (hDprior : 0 ≤ Dprior)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal Dprior)
    (hH : 0 < H) (z : E) {γ τ A : ℝ} (hγ : 0 < γ) (hτ : 0 < τ)
    {P : ℂ → CF} (hZero : P 0 = 0)
    (hDer : ∀ t ∈ interior (centeredPicardTimeDomain H γ τ),
      HasDerivAt P (centeredVelocity prior s z (t,P t)) t)
    (hReal : ∀ r ∈ Icc (0:ℝ) H, HasDerivAt (fun v : ℝ => picardRealPart (P (v:ℂ)))
      (realCenteredPicardVelocity prior s z r (picardRealPart (P (r:ℂ)))) r)
    (hCauchy : ∀ r ∈ Icc (0:ℝ) H, ∀ n : ℕ,
      ‖iteratedDeriv n (fun t => centeredVelocity prior s z (t,P t)) (r:ℂ)‖ ≤
        n.factorial*A/(γ*(r+τ))^n) :
    let Δ := exactCenteredDisplacement prior (s := s) hDprior hm hH.le z
    (∀ r ∈ Icc (0:ℝ) H, ∀ n : ℕ, ‖iteratedDerivWithin (n+1) Δ (Icc 0 H) r‖ ≤
      n.factorial*A/(γ*(r+τ))^n) ∧
    (∀ r ∈ Ioo (0:ℝ) H, ∀ n : ℕ, ‖iteratedDeriv (n+1) Δ r‖ ≤
      n.factorial*A/(γ*(r+τ))^n) := by
  dsimp only
  let Q : ℝ → E := fun v => picardRealPart (P (v:ℂ))
  have hQ0 : Q 0 = 0 := by simp [Q,hZero]
  have hEq := exactCenteredDisplacement_eqOn_of_centeredODE prior hDprior hm hH.le z hQ0 hReal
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

set_option maxHeartbeats 1500000 in
/-- The literal paper schedule `p = C_amp ℓ`, `τ = min h (1/(pD))` and
`KPic = ceil(cPic L₁)` supplies both parts of (P2) for the actual exact
flow. The user of this theorem supplies no scalar tail/slack or separate
derivative/covariance callback. Starting caps can be supplied abstractly. -/
theorem exactFlowP2_of_retainedStart_paper_schedule {Dprior : ℝ}
    (hDprior : 0 ≤ Dprior)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal Dprior)
    (initial : Set E) (s : ℝ) (z : E)
    {h γ L₁ lev D f w c k₀ a b Csp cPic : ℝ} (P : SelectedMargins.PaperSchedule f w c k₀ a b Csp)
    (hh : 0 < h) (hγ : 0 < γ) (hγs : γ ≤ 1/16)
    (hlev : 1 ≤ lev) (hlevD : lev ≤ 2*D) (hD : 1 ≤ D)
    (hf : 1 ≤ f) (hw : 0 ≤ w) (hc : 0 < c) (hk₀ : 0 < k₀)
    (ha : 0 ≤ a) (haf : a ≤ 1/360) (haK : 2*a^2 ≤ k₀)
    (hL₁ : 1 ≤ L₁) (hsp : 0 < Csp) (hℓ : 1 ≤ Csp*L₁)
    (hl : L₁*h*lev = P.step) (hd : L₁*h*Real.sqrt D ≤ P.step)
    (hlog : Real.log (2+D) ≤ b*(Csp*L₁))
    (hCP : b*Csp+2*SelectedMargins.picardSlackCoeff c a ≤ cPic)
    (hInit : ∀ z₀ ∈ initial, PicardStartingCaps prior s z₀ c (k₀*D) (f*lev) (w*D)) :
    let ℓ := Csp*L₁
    let p := P.amp*ℓ
    let τ := min h (1/(p*D))
    let KPic := Nat.ceil (cPic*L₁)
    let A := a*Real.sqrt lev
    let B := SelectedMargins.velCoeff f w*lev
    z ∈ picardRetainedStart prior initial s h γ τ p ℓ (KPic+1) →
    ExactFlowP2 prior (s := s) hDprior hm hh z γ τ A B := by
  dsimp only
  intro hz
  have hd0 : 0 < D := by linarith only [hD]
  have hL₁0 : 0 < L₁ := by linarith only [hL₁]
  have hℓ0 : 0 ≤ Csp*L₁ := by linarith only [hℓ]
  obtain ⟨hp,hMoment,hx,hxa⟩ := P.high_moment hℓ hlog
  obtain ⟨hbud,_,hτ,hτh,_⟩ := SelectedMargins.paper_schedules hh hd0 hL₁0 hsp P.amp_pos P.step_bound hl hd
  obtain ⟨hSmall,hAr,hG⟩ := SelectedMargins.gates_of_selected_schedule hp hh.le hγ.le hγs hτ.le hτh
    hlev hlevD hD hf hw hk₀ ha haf haK hc P.small hbud hℓ0 hMoment hx hxa
  obtain ⟨_,hContract,hSlack⟩ := SelectedMargins.picard_finite_tail_of_paper_schedule P hh hγ hγs
    hlev hlevD hD hf hw hc hk₀.le ha hL₁ hsp hℓ hl hd hlog hCP
  obtain ⟨U,_,hZero,hDer,hReal,hCauchy⟩ := centeredPicard_solution_of_retainedStart prior
    initial s z hh.le hγ hτ hp hℓ0 hc (mul_pos hk₀ hd0) hInit hSmall _ hz
    hG.short hG.moment hG.amp hG.vel hContract hAr hSlack
  obtain ⟨hWithin,hInterior⟩ := exactCenteredDisplacement_cauchy_of_centeredPicardLimit
    prior hDprior hm hh z hγ hτ hZero hDer hReal hCauchy
  refine ⟨hWithin,hInterior,?_⟩
  exact posteriorCovarianceFrobenius_exactFlow_le_of_retainedStart prior hDprior hm
    initial s z hh.le hγ hτ hp hℓ0 hc (mul_pos hk₀ hd0) hInit hSmall _ hz
    hG.short hG.moment hG.amp hG.vel hContract hAr hSlack

set_option maxHeartbeats 1000000 in
/-- Source-facing (P2) receiver with the literal exponential-moment and
Frobenius gate. For `K₀ = ksrc*D` the starting-moment lemma fixes
`c = 1/32`, `K = 32*K₀` and `W = 160*K₀` on that exact measurable set. -/
theorem exactFlowP2_of_retainedSourceStart_paper_schedule {Dprior : ℝ}
    (hDprior : 0 ≤ Dprior)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal Dprior)
    (s : ℝ) (z : E) {h γ L₁ lev D f ksrc a b Csp cPic : ℝ}
    (P : SelectedMargins.PaperSchedule f (160*ksrc) (1/32) (32*ksrc) a b Csp)
    (hh : 0 < h) (hγ : 0 < γ) (hγs : γ ≤ 1/16)
    (hlev : 1 ≤ lev) (hlevD : lev ≤ 2*D) (hD : 1 ≤ D)
    (hf : 1 ≤ f) (hksrc : 1 ≤ ksrc) (ha : 0 ≤ a) (haf : a ≤ 1/360)
    (hL₁ : 1 ≤ L₁) (hsp : 0 < Csp) (hℓ : 1 ≤ Csp*L₁)
    (hl : L₁*h*lev = P.step) (hd : L₁*h*Real.sqrt D ≤ P.step)
    (hlog : Real.log (2+D) ≤ b*(Csp*L₁))
    (hCP : b*Csp+2*SelectedMargins.picardSlackCoeff (1/32) a ≤ cPic) :
    let ℓ := Csp*L₁
    let p := P.amp*ℓ
    let τ := min h (1/(p*D))
    let KPic := Nat.ceil (cPic*L₁)
    let initial := picardSourceStartingSet prior s (ksrc*D) (f*lev)
    z ∈ picardRetainedStart prior initial s h γ τ p ℓ (KPic+1) →
    ExactFlowP2 prior (s := s) hDprior hm hh z γ τ
      (a*Real.sqrt lev) (SelectedMargins.velCoeff f (160*ksrc)*lev) := by
  dsimp only
  intro hz
  have hksrc0 : 0 ≤ ksrc := by linarith only [hksrc]
  have hK₀ : 1 ≤ ksrc*D := hksrc.trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hD hksrc0)
  have hk₀ : 0 < 32*ksrc := by linarith only [hksrc]
  have hw : 0 ≤ 160*ksrc := by positivity
  have hc : (0:ℝ) < 1/32 := by norm_num
  have haK : 2*a^2 ≤ 32*ksrc := by
    have hsq := pow_le_pow_left₀ ha (haf.trans (by norm_num : (1:ℝ)/360 ≤ 1)) 2
    nlinarith only [hksrc,hsq]
  let initial := picardSourceStartingSet prior s (ksrc*D) (f*lev)
  have hInit : ∀ x ∈ initial, PicardStartingCaps prior s x
      (1/32) ((32*ksrc)*D) (f*lev) ((160*ksrc)*D) := by
    intro x hx
    simpa only [mul_assoc] using (picardStartingCaps_on_sourceStartingSet prior s hK₀ x hx)
  exact exactFlowP2_of_retainedStart_paper_schedule prior hDprior hm initial s z P
    hh hγ hγs hlev hlevD hD hf hw hc hk₀ ha haf haK hL₁ hsp hℓ hl hd hlog hCP hInit hz

end SqrtDiffusion.Predictor.NovemberCausal
