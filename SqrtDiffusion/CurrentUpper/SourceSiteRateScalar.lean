import SqrtDiffusion.CurrentUpper.SourceSiteExponential

/-! Preserve the single length-count factor on the exponential term and
convert the genuine geometric score term to the literal ell^4 H/eta rate. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper

theorem source_site_rate_scalar {ell NP A Jplus eta sigma sigmaScale H esc nodeC bankC bankB : ℝ}
    (hell : 1≤ell) (hNP : NP≤A*ell^3) (hA : 0≤A) (hJ : 1≤Jplus)
    (heta : 0<eta) (hsigma : 0<sigma) (hsig : sigma*ell=sigmaScale)
    (hH : 0≤H) (hnode : 0≤nodeC) (hbank : 0≤bankC) :
    Real.exp (-ell)+Jplus*(2*Real.exp (-ell/4))+
      (bankC*Real.exp (-ell/1024)+bankB*H*esc^2*ell^4/eta)+
      nodeC*NP*(Jplus*Real.exp (-ell/8)+esc^2*H/(2*eta*sigma))≤
      (3+bankC+nodeC*A*(48:ℝ)^3)*Jplus*Real.exp (-ell/1024)+
        (bankB+nodeC*A/(2*sigmaScale))*ell^4*H*esc^2/eta := by
  have he0 : 0≤ell:=zero_le_one.trans hell
  have hJ0 : 0≤Jplus:=zero_le_one.trans hJ
  have hEP : 0≤Real.exp (-ell/1024):=(Real.exp_pos _).le
  have hbase : Real.exp (-ell)≤Jplus*Real.exp (-ell/1024):=
    (Real.exp_le_exp.mpr (by linarith only [he0])).trans (le_mul_of_one_le_left hEP hJ)
  have hreg : Jplus*(2*Real.exp (-ell/4))≤2*Jplus*Real.exp (-ell/1024):=by
    have H:=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [he0] : -ell/4≤-ell/1024))
      (mul_nonneg (by norm_num : (0:ℝ)≤2) hJ0)
    convert H using 1
    ring
  have hbankNum : bankC*Real.exp (-ell/1024)≤bankC*Jplus*Real.exp (-ell/1024):=by
    have H:=mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hEP hJ) hbank
    convert H using 1
    ring
  have hnum0 : NP*Real.exp (-ell/8)≤A*(48:ℝ)^3*Real.exp (-ell/1024):=by
    refine (mul_le_mul_of_nonneg_right hNP (Real.exp_pos _).le).trans ?_
    have H:=mul_le_mul_of_nonneg_left (source_cubic_exponential he0) hA
    convert H using 1 <;> ring
  have hnum : nodeC*NP*Jplus*Real.exp (-ell/8)≤nodeC*A*(48:ℝ)^3*Jplus*Real.exp (-ell/1024):=by
    have H:=mul_le_mul_of_nonneg_left hnum0 (mul_nonneg hnode hJ0)
    convert H using 1 <;> ring
  have he : 0<ell:=zero_lt_one.trans_le hell
  have hss : 0<sigmaScale:=by rw [←hsig]; positivity
  have hs : sigma=sigmaScale/ell:=(eq_div_iff he.ne').mpr hsig
  have hscore : nodeC*NP*(esc^2*H/(2*eta*sigma))≤
      (nodeC*A/(2*sigmaScale))*ell^4*H*esc^2/eta:=by
    calc
      _=NP*(nodeC*(esc^2*H/(2*eta*sigma))):=by ring
      _≤(A*ell^3)*(nodeC*(esc^2*H/(2*eta*sigma))):=
        mul_le_mul_of_nonneg_right hNP (by positivity)
      _=(nodeC*A/(2*sigmaScale))*ell^4*H*esc^2/eta:=by
        rw [hs]
        field_simp
  have hsum:=add_le_add (add_le_add hbase hreg) (add_le_add hbankNum (add_le_add hnum hscore))
  have H:=add_le_add_right hsum (bankB*H*esc^2*ell^4/eta)
  convert H using 1 <;> ring

end SqrtDiffusion.CurrentUpper
