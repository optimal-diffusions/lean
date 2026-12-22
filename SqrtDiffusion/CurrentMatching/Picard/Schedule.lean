import SqrtDiffusion.CurrentMatching.Picard.Parameters
import SqrtDiffusion.Predictor.NovemberPaperSourceRetention

/-! The standalone source scale is kappa=Csp*ell and p=amp*kappa.
The installed table retains ell, D, sigma and its mesh; tau uses this same p. -/
noncomputable section
open Real
namespace SqrtDiffusion.CurrentMatching.Picard
open SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Predictor.NovemberCausal.SelectedMargins

def basicSigmaReserve (amp Csp : ℝ) : ℝ :=
  min (1/8) (1/(2048*(exp 1+(exp 1)^2)*amp*Csp))

theorem basicSigmaReserve_pos {amp Csp : ℝ} (ha : 0<amp) (hsp : 0<Csp) :
    0<basicSigmaReserve amp Csp := by unfold basicSigmaReserve; positivity

theorem source_scaled_product {amp Csp ell h L sigmaScale : ℝ} (hell : 0<ell)
    (hLevel : h*L=4*(sigmaScale/ell)) :
    (amp*(Csp*ell))*h*L=4*amp*Csp*sigmaScale := by
  calc
    _=amp*Csp*(ell*(h*L)) := by ring
    _=_ := by rw [hLevel]; field_simp

set_option maxHeartbeats 800000 in
def parametersOfPaper {f w c k₀ a b Csp : ℝ} (Q : PaperSchedule f w c k₀ a b Csp)
    (hf : 128≤f) (ha : 0<a) (ha1 : 4*a≤1) (hsp : 1≤Csp)
    {D L ell h γ sigmaScale : ℝ} (hD : 1≤D) (hL : 1≤L) (hLD : L≤8*D)
    (hell : 1≤ell) (hh : 0<h) (hγ : 0<γ) (hγ1 : γ≤1/16)
    (hSigma : 0<sigmaScale) (hReserve : sigmaScale≤basicSigmaReserve Q.amp Csp)
    (hUpper : h≤(sigmaScale/ell)/sqrt D) (hLevel : h*L=4*(sigmaScale/ell))
    (hLog : log (2+D)≤b*(Csp*ell)) : Parameters := by
  have hamp : 0<Q.amp := Q.amp_pos
  have hell0 : 0<ell := by linarith
  have hsp0 : 0<Csp := by linarith
  have hκ : 1≤Csp*ell := one_le_mul_of_one_le_of_one_le hsp hell
  have H := Q.high_moment hκ hLog
  let p := Q.amp*(Csp*ell)
  have hp : 4≤p := H.1
  have hp0 : 0<p := by linarith
  have hD0 : 0<D := by linarith
  have hSigma8 : sigmaScale≤1/8 := hReserve.trans (min_le_left _ _)
  have hSigmaMom : sigmaScale≤1/(2048*(exp 1+(exp 1)^2)*Q.amp*Csp) := hReserve.trans (min_le_right _ _)
  have hhSmall : h≤1/8 := by
    have hS : sigmaScale/ell≤sigmaScale := div_le_self hSigma.le hell
    have hRoot : 1≤sqrt D := one_le_sqrt.mpr hD
    exact hUpper.trans ((div_le_self (div_nonneg hSigma.le hell0.le) hRoot).trans (hS.trans hSigma8))
  have hId : p*h*L=4*Q.amp*Csp*sigmaScale := source_scaled_product hell0 hLevel
  have hph : p*h≤1/(512*(exp 1+(exp 1)^2)) := by
    have hMono : p*h≤p*h*L := by nlinarith [mul_pos hp0 hh]
    have hScale := (le_div_iff₀ (by positivity : 0<2048*(exp 1+(exp 1)^2)*Q.amp*Csp)).1 hSigmaMom
    apply hMono.trans
    rw [hId]
    apply (le_div_iff₀ (by positivity : 0<512*(exp 1+(exp 1)^2))).2
    nlinarith
  have hRatio : (Csp*ell)/p≤((4*a)/4)^2/(11520*128) := by
    have hBound : a^2/(11520*f)≤a^2/(11520*128) :=
      div_le_div_of_nonneg_left (sq_nonneg a) (by norm_num) (by nlinarith)
    rw [show (4*a)/4=a by ring]
    exact H.2.2.2.trans hBound
  exact {
    D:=D,L:=L,h:=h,γ:=γ,τ:=min h (1/(p*D)),p:=p,κ:=Csp*ell,cA:=4*a
    dimension:=hD,level:=hL,level_dimension:=hLD,step_pos:=hh,step_small:=hhSmall
    taper_pos:=hγ,taper_small:=hγ1
    origin_pos:=lt_min hh (by positivity),origin_small:=min_le_left _ _
    exponent:=hp,confidence:=hκ,amplitude_pos:=by positivity,amplitude_small:=ha1
    time:=hph,ratio:=H.2.2.1,ratio_amplitude:=hRatio,high_moment:=H.2.1 }

end SqrtDiffusion.CurrentMatching.Picard
