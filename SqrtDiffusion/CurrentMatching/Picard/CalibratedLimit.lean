import SqrtDiffusion.CurrentMatching.Picard.CalibratedRetention
import SqrtDiffusion.CurrentMatching.Picard.LimitBounds

/-! The actual installed source tests admit the literal holomorphic limit,
with the same exponent, taper, amplitude and finite cutoff. -/
noncomputable section
open Real MeasureTheory Set Filter
namespace SqrtDiffusion.CurrentMatching.Picard
open SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.CurrentUpper

set_option maxHeartbeats 1600000 in
theorem calibrated_retained_limit (cal : SelectorCalibration) {d : ℕ}
    (hd : 1≤d) {ds ε δ η : ℝ} (hds : 1≤ds) (hdsd : ds≤d)
    (hε : 0<ε) (hε1 : ε≤1) (hδ : 0<δ) (hδ1 : δ≤1) (hη : 0<η) (hη1 : η≤1)
    (hReserve : cal.pre.tuning.sigmaScale≤sourceSigmaReserve cal.pre.tuning.analytic.amp)
    (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior]
    (s : ℝ) {h : ℝ} (hh : 0<h) :
    let p:=cal.pre.tuning.nativeTable.install cal.Cstar ds ε δ η
    let c:=p.config d
    let pp:=cal.pre.tuning.analytic.amp*(paperFixedSpacing*p.ell d)
    let κ:=paperFixedSpacing*p.ell d
    let τ:=min h (1/(pp*c.D))
    let L:=4*c.sigma/h
    let T:=centeredPicardTimeDomain h (1/48) τ
    c.sigma/(2*c.D)≤h → h≤c.sigma/max (sqrt c.D) (η*c.D) →
    ∀ z∈picardRetainedStart prior (initialSet prior s c.D 128 L) s h (1/48) τ pp κ
        (Nat.ceil (paperFixedPicard*p.ell d)+1),
    ∃ U : ℂ → EuclideanSpace ℂ (Fin d),
      TendstoUniformlyOn (centeredPicardIterate prior s z) U atTop T ∧ U 0=0 ∧
      (∀ t∈interior T, HasDerivAt U (centeredVelocity prior s z (t,U t)) t) ∧
      (∀ r∈Icc (0:ℝ) h, HasDerivAt (fun v : ℝ => picardRealPart (U (v:ℂ)))
        (realCenteredPicardVelocity prior s z r (picardRealPart (U (r:ℂ)))) r) ∧
      (∀ r∈Icc (0:ℝ) h, ∀ n : ℕ,
        ‖iteratedDeriv n (fun t => centeredVelocity prior s z (t,U t)) (r:ℂ)‖≤
          n.factorial*((1/512)*sqrt L)/((1/48)*(r+τ))^n) ∧
      (∀ n : ℕ, ∀ t∈T, centeredPotential prior s z (t,centeredPicardIterate prior s z n t) pp≤κ-1) ∧
      (∀ t∈T, ‖U t‖≤‖t‖*((1/512)*sqrt L) ∧
        ‖centeredVelocity prior s z (t,U t)‖≤(1/512)*sqrt L ∧
        Integrable (fun x => exp (centeredPotentialIntegrand prior s z (t,U t) pp x))
          (SqrtDiffusion.Channel.posterior prior s z) ∧ centeredPotential prior s z (t,U t) pp≤κ-1) := by
  intro p c pp κ τ L T hLower hUpper z hz
  have hLogs:=calibrated_logarithms cal hd hds hdsd hε hε1 hδ hδ1 hη hη1
  obtain ⟨P,hPD,hPL,hPh,hPγ,hPp,hPκ,hPτ,hPA,hPLreserve,hPDreserve⟩:=
    calibrated_parameters cal hd hds hdsd hε hε1 hδ hδ1 hη hη1 hReserve hh
      (by norm_num : (0:ℝ)<1/48) (by norm_num : (1/48:ℝ)≤1/16) hLower hUpper
  have hTau : P.τ=τ := by rw [hPτ,hPp,hPD]
  have hDomain : P.domain=T := by simp only [Parameters.domain,hPh,hPγ,hTau,T]
  have hzP : z∈retainedSet prior P s (Nat.ceil (16*p.ell d)+1) := by
    simpa only [retainedSet,hPD,hPL,hPh,hPγ,hTau,hPp,hPκ,paperFixedPicard] using hz
  obtain ⟨H⟩:=retained_limit prior P s hPLreserve hPDreserve (by linarith [hLogs.1])
    (by rw [hPD]; exact hLogs.2.2) hzP
  have hInit:=(retainedSet_previous prior P s _ hzP).1
  have hA : P.A/4=(1/512)*sqrt L := by unfold Parameters.A; rw [hPA,hPL]; ring
  refine ⟨H.curve,?_,H.zero,?_,?_,?_,?_,?_⟩
  · simpa only [hDomain] using H.convergence
  · simpa only [hDomain] using H.complex_ode
  · simpa only [hPh] using H.real_ode
  · simpa only [hPh,hA,hPγ,hTau] using H.cauchy
  · intro n t ht
    simpa only [hPp,hPκ] using H.potential prior P s z n (by rwa [hDomain])
  · intro t ht
    have htP : t∈P.domain:=by rwa [hDomain]
    have hSize:=H.size prior P s hInit htP
    have hVel:=(H.velocity prior P s hInit htP).2
    have hPotential:=H.curve_potential prior P s z htP
    rw [mul_div_assoc,hA] at hSize
    rw [hA] at hVel
    rw [hPp,hPκ] at hPotential
    exact ⟨hSize,hVel,hPotential⟩

end SqrtDiffusion.CurrentMatching.Picard
