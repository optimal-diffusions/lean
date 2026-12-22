import SqrtDiffusion.CurrentMatching.Picard.Schedule
import SqrtDiffusion.CurrentMatching.Picard.Transport
import SqrtDiffusion.CurrentUpper.PredictorPhysicalCalibration

/-! Exact installed-scale bridge. The table and its confidence logarithm
are unchanged; only the later absolute physical-step reserve is imposed. -/
noncomputable section
open Real MeasureTheory Set
namespace SqrtDiffusion.CurrentMatching.Picard
open SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.CurrentUpper

def sourceSigmaReserve (amp : ℝ) : ℝ :=
  min (basicSigmaReserve amp paperFixedSpacing) (transportReserve/(4*amp*paperFixedSpacing))

theorem sourceSigmaReserve_pos {amp : ℝ} (hamp : 0<amp) : 0<sourceSigmaReserve amp := by
  unfold sourceSigmaReserve
  exact lt_min (basicSigmaReserve_pos hamp (by norm_num [paperFixedSpacing]))
    (by unfold transportReserve paperFixedSpacing; positivity)

/-- The installed dimension has the same logarithmic gate as the source
schedule, obtained from its bank logarithm and installed confidence. -/
theorem installed_log_gate {D ell : ℝ} (hD : 1≤D) (hell : 2≤ell)
    (hBank : log D≤ell) : log (2+D)≤(2/paperFixedSpacing)*(paperFixedSpacing*ell) := by
  have hd : 0<D:=by linarith
  have h3 : log (3:ℝ)≤2 := by
    have H:=log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)
    norm_num at H
    exact H
  have H : log (2+D)≤log 3+log D := by
    rw [← log_mul (by norm_num : (3:ℝ)≠0) hd.ne']
    exact log_le_log (by positivity) (by linarith)
  have hId : (2/paperFixedSpacing)*(paperFixedSpacing*ell)=2*ell := by norm_num [paperFixedSpacing]; ring
  rw [hId]
  linarith

set_option maxHeartbeats 1000000 in
def installedParameters (T : LocalTuning) (p : SqrtDiffusion.Algorithm.Digestion.Parameters)
    {d : ℕ} (g : p.GridSetup d) (hSigma : p.cSigma=T.sigmaScale)
    (hell : 2≤p.ell d) (hBank : log (p.config d).D≤p.ell d)
    (hReserve : T.sigmaScale≤sourceSigmaReserve T.analytic.amp)
    {h γ : ℝ} (hh : 0<h) (hγ : 0<γ) (hγ1 : γ≤1/16)
    (hLower : (p.config d).sigma/(2*(p.config d).D)≤h)
    (hUpper : h≤(p.config d).sigma/max (sqrt (p.config d).D) (p.eta*(p.config d).D)) : Parameters := by
  let D := (p.config d).D
  let L := 4*(p.config d).sigma/h
  have hD : 1≤D:=g.dimension
  have hd : 0<D:=by linarith
  have hσ : 0<(p.config d).sigma:=g.step
  have he : 0<p.ell d:=by linarith
  have hM : 1≤max (sqrt D) (p.eta*D) := (one_le_sqrt.2 hD).trans (le_max_left _ _)
  have hL : 1≤L := by
    have H:=hUpper.trans (div_le_self hσ.le hM)
    dsimp [L]
    apply (le_div_iff₀ hh).2
    linarith
  have hLD : L≤8*D := by
    have H:=(div_le_iff₀ (show 0<2*D by positivity)).1 hLower
    dsimp [L]
    apply (div_le_iff₀ hh).2
    nlinarith
  have hU : h≤(T.sigmaScale/p.ell d)/sqrt D := by
    have hRoot : 0<sqrt D:=sqrt_pos.2 hd
    have H:=div_le_div_of_nonneg_left hσ.le hRoot (le_max_left (sqrt D) (p.eta*D))
    apply hUpper.trans
    change (p.cSigma/p.ell d)/max (sqrt D) (p.eta*D)≤(p.cSigma/p.ell d)/sqrt D at H
    rw [hSigma] at H
    change (p.cSigma/p.ell d)/max (sqrt D) (p.eta*D)≤(T.sigmaScale/p.ell d)/sqrt D
    rw [hSigma]
    exact H
  have hLev : h*L=4*(T.sigmaScale/p.ell d) := by
    dsimp [L]
    change h*(4*(p.cSigma/p.ell d)/h)=_
    rw [hSigma]
    field_simp
  exact parametersOfPaper T.analytic (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [paperFixedSpacing]) hD hL hLD (by linarith) hh hγ hγ1 T.sigmaScale_pos
    (hReserve.trans (min_le_left _ _)) hU hLev (installed_log_gate hD hell hBank)

/-- Every field in the scalar packet is the literal installed source
quantity. In particular tau uses p=amp*Csp*ell, and cA=4/512. -/
theorem installedParameters_fields (T : LocalTuning) (p : SqrtDiffusion.Algorithm.Digestion.Parameters)
    {d : ℕ} (g : p.GridSetup d) (hSigma : p.cSigma=T.sigmaScale)
    (hell : 2≤p.ell d) (hBank : log (p.config d).D≤p.ell d)
    (hReserve : T.sigmaScale≤sourceSigmaReserve T.analytic.amp)
    {h γ : ℝ} (hh : 0<h) (hγ : 0<γ) (hγ1 : γ≤1/16)
    (hLower : (p.config d).sigma/(2*(p.config d).D)≤h)
    (hUpper : h≤(p.config d).sigma/max (sqrt (p.config d).D) (p.eta*(p.config d).D)) :
    let P:=installedParameters T p g hSigma hell hBank hReserve hh hγ hγ1 hLower hUpper
    P.D=(p.config d).D ∧ P.L=4*(p.config d).sigma/h ∧ P.h=h ∧ P.γ=γ ∧
    P.p=T.analytic.amp*(paperFixedSpacing*p.ell d) ∧ P.κ=paperFixedSpacing*p.ell d ∧
    P.τ=min h (1/(P.p*P.D)) ∧ P.cA=1/128 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,by norm_num [installedParameters,parametersOfPaper]⟩

theorem installed_transport_reserves (T : LocalTuning) (p : SqrtDiffusion.Algorithm.Digestion.Parameters)
    {d : ℕ} (g : p.GridSetup d) (hSigma : p.cSigma=T.sigmaScale)
    (hell : 2≤p.ell d) (hBank : log (p.config d).D≤p.ell d)
    (hReserve : T.sigmaScale≤sourceSigmaReserve T.analytic.amp)
    {h γ : ℝ} (hh : 0<h) (hγ : 0<γ) (hγ1 : γ≤1/16)
    (hLower : (p.config d).sigma/(2*(p.config d).D)≤h)
    (hUpper : h≤(p.config d).sigma/max (sqrt (p.config d).D) (p.eta*(p.config d).D)) :
    let P:=installedParameters T p g hSigma hell hBank hReserve hh hγ hγ1 hLower hUpper
    P.p*P.h*P.L≤transportReserve ∧ P.p*P.h*sqrt P.D≤transportReserve ∧ P.τ≤1/(P.p*P.D) := by
  intro P
  have he : 0<p.ell d:=by linarith
  have ha:=T.analytic.amp_pos
  have hs : 0<paperFixedSpacing:=by norm_num [paperFixedSpacing]
  have hσ : (p.config d).sigma=T.sigmaScale/p.ell d := by
    change p.cSigma/p.ell d=_
    rw [hSigma]
  have hLev : h*(4*(p.config d).sigma/h)=4*(T.sigmaScale/p.ell d) := by rw [hσ]; field_simp
  have hId:=source_scaled_product (amp:=T.analytic.amp) (Csp:=paperFixedSpacing) he hLev
  have hBound:=(le_div_iff₀ (show 0<4*T.analytic.amp*paperFixedSpacing by positivity)).1
    (hReserve.trans (min_le_right _ _))
  have hRoot : 0<sqrt (p.config d).D:=sqrt_pos.2 (zero_lt_one.trans_le g.dimension)
  have hU : h*sqrt (p.config d).D≤T.sigmaScale/p.ell d := by
    have H:=(le_div_iff₀ ((hRoot).trans_le (le_max_left _ _))).1 hUpper
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) hh.le).trans (by simpa only [hσ] using H)
  have hU':=mul_le_mul_of_nonneg_left hU (show 0≤T.analytic.amp*(paperFixedSpacing*p.ell d) by positivity)
  have hCancel : T.analytic.amp*(paperFixedSpacing*p.ell d)*(T.sigmaScale/p.ell d)=T.analytic.amp*paperFixedSpacing*T.sigmaScale := by field_simp
  rw [hCancel] at hU'
  exact ⟨by change T.analytic.amp*(paperFixedSpacing*p.ell d)*h*(4*(p.config d).sigma/h)≤_; rw [hId]; nlinarith,
    by change T.analytic.amp*(paperFixedSpacing*p.ell d)*h*sqrt (p.config d).D≤_; nlinarith [T.sigmaScale_pos],min_le_right _ _⟩

end SqrtDiffusion.CurrentMatching.Picard
