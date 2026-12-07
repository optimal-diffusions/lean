import SqrtDiffusion.November.PersistenceRealGuideExclusion
import SqrtDiffusion.November.PersistenceFlowVolume
open MeasureTheory ProbabilityTheory Real Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
/-- Explicit real first-exit scalar calibration. One can take
t=sqrt(L/ε) and ε≤V²/(16L), with θ=ε/(2 exp(cut T)). -/
theorem persistence_real_explicit_margins {T cut ε t V C L : ℝ}
    (hT : T≤1/8) (hcut : 0≤cut) (tilt : cut*T≤ε/2) (he : ε∈Ioc 0 (1/8:ℝ))
    (hL : 1≤L) (ht : 0<t) (test : ε*t^2=L) (velocity : 4*L≤t*V) (cov : 2*L≤C) :
    ∀ v∈Icc 0 T,exp v*((exp (cut*v)*L+2*ε+(exp (cut*v)-1+2*ε)*t^2)/(2*t))<V ∧ exp v^2*(exp (cut*v)*L+ε)<C := by
  intro v hv
  have e0 := he.1.le
  have l0 := zero_le_one.trans hL
  have vx : exp v≤5/4 := by
    have q := abs_exp_sub_one_le (x:=v) (by rw [abs_of_nonneg hv.1];linarith only [hv.2,hT])
    rw [abs_of_nonneg hv.1] at q;linarith only [(le_abs_self _).trans q,hv.2,hT]
  have c0 := mul_nonneg hcut hv.1
  have cv := (mul_le_mul_of_nonneg_left hv.2 hcut).trans tilt
  have xc : exp (cut*v)≤1+ε := by
    have q := abs_exp_sub_one_le (x:=cut*v) (by rw [abs_of_nonneg c0];linarith only [cv,he.2])
    rw [abs_of_nonneg c0] at q;linarith only [(le_abs_self _).trans q,cv]
  have cm : exp (cut*v)*L≤9/8*L := mul_le_mul_of_nonneg_right (by linarith only [xc,he.2]) l0
  have eb : ε≤L/8 := by linarith only [hL,he.2]
  have qd : (exp (cut*v)-1+2*ε)*t^2≤3*L := by
    nlinarith only [mul_le_mul_of_nonneg_right xc (sq_nonneg t),test]
  have num : exp (cut*v)*L+2*ε+(exp (cut*v)-1+2*ε)*t^2≤9/2*L := by linarith only [cm,eb,qd,hL]
  constructor
  · rw [←mul_div_assoc];apply (div_lt_iff₀ (by positivity : 0<2*t)).mpr
    have h := (mul_le_mul_of_nonneg_left num (exp_pos _).le).trans (mul_le_mul_of_nonneg_right vx (by positivity))
    nlinarith only [h,velocity,hL]
  · have bound : exp (cut*v)*L+ε≤5/4*L := by linarith only [cm,eb]
    have h := mul_le_mul (pow_le_pow_left₀ (exp_pos _).le vx 2) bound (add_nonneg (mul_nonneg (exp_pos _).le l0) e0) (by norm_num)
    nlinarith only [h,cov,hL]

theorem persistence_physical_window_of_transport (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {a b D s η p ch L Cclip Cn Cd cA Cf K₀ D2 B d1 T A : ℝ} (hD : 0≤D)
    (hm : (∫⁻ t,ENNReal.ofReal (‖t‖^2) ∂π₀)≤ENNReal.ofReal D)
    (hp : 1≤p) (hc : ch∈Ioc 0 (1/128:ℝ)) (hL : 1≤L) (he : η∈Ioc 0 1)
    (hK₀ : 1≤K₀) (hB : 0≤B) (coarse : η*d1≤L) (upper : D2≤B*d1)
    (tune : 72*ch*B≤1) (offset : (Cd*(cA*sqrt L))^2≤D2)
    (hN : 0≤Cn) (hV : 0≤Cd*cA) (hC : 0<Cclip) (hA : 0≤A)
    (clip : 16*(162*Cn*sqrt ch+6*(Cd*cA))≤Cclip) (energy : 3*ch*Cclip^2≤2)
    {δ Ks k cut τ ε θ p₀ : ℝ} (hδ : 0<δ) (hKs : 1≤Ks) (hk : 0<k) (hcut : 0≤cut)
    (hτ : 0<τ) (hε : 0≤ε) (hθ : 0<θ) (strictV : 0<Cd*(cA*sqrt L)) (strictC : L<Cf*L)
    (pstart : 16*intrinsicDimension (Fintype.card ι) δ π₀.support+p₀≤K₀)
    (small : k*(Cf*L)≤1/2) (prec : k^2/2≤1/32)
    (har : a≤s) (hT : 0<T) :
    let γ : ℝ := 1/4096
    let h := 4*(ch/(4*p))/L
    let K := 4*K₀+128*(h*(Cd*(cA*sqrt L)))^2
    16*K≤γ*D2 → 3*sqrt (2*(exp 1*Cf^2+16/γ^2))≤Cn → 8*exp 3*(exp 1*Cf^2+16/γ^2)≤(A/16)^2 →
    ∀ (lag : T≤h) (endTime : s+h≤b),
    let hh := (hT.trans_le lag).le
    let st : s≤s+h := le_add_of_nonneg_right hh
    let hab := (har.trans st).trans endTime

    let G := (1-η)*h
    let V := Cd*(cA*sqrt L)
    let C := Cf*L
    let q := visitStateLaw π₀ hD hm he.1.le har
    let P := (outputLaw π₀ a).prod (vectorPathLaw hab ι)
    let S := ENNReal.ofReal G*(ENNReal.ofReal ((2/k)*exp (-(k*cut/4)))*
        (ENNReal.ofReal (2*(1+V^2)^2+2*(128*Ks)^2)+(1+ENNReal.ofReal (exp (2*k^2*C^2+16*k^2*Ks))))+
        ENNReal.ofReal (((1+V^2)^2+40960)*exp (-(Ks/2)))*ENNReal.ofReal (exp (16*intrinsicDimension (Fintype.card ι) δ π₀.support)))/ENNReal.ofReal θ
    q=outputLaw π₀ s → s+G≤ -log δ/2 →
    (∀ u∈Ioc 0 G,(outputLaw π₀ s).map (fun z => startFlow π₀ hD hm s h hh z u)≤outputLaw π₀ (s+u)) →
    (∀ v∈Icc 0 G,exp v*((exp (cut*v)*L+2*ε+(exp (cut*v)-1+2*ε)*τ^2)/(2*τ))<V ∧ exp v^2*(exp (cut*v)*L+ε)<C) →
    exp (cut*G)*(2*θ)≤ε →
    P.real {ω | let Z := reverseSolutionPath π₀ hD hm he.1.le hab ω
      sqrt (covarianceEnergy π₀ s (Z ⟨s,har,st.trans endTime⟩))≤L ∧ A*L/16<sqrt (covarianceEnergy π₀ (s+T) (Z ⟨s+T,by linarith,by linarith⟩))}≤
      exp (-p₀)+S.toReal+6*(exp 1+1)*exp (-p) := by
  intro γ h K lower cn cal lag endTime hh st hab G V C q P S marg tim tr margins size
  let low := {z | sqrt (covarianceEnergy π₀ s z)≤L}
  let guide := {z | PersistenceRealGuide π₀ hD hm s h η V C hh z}
  let p1 := startP1 π₀ s K₀
  have hC0 : 0≤C := (zero_le_one.trans hL).trans strictC.le
  have start : q.real p1ᶜ≤exp (-p₀) := by
    rw [marg]
    have gg : 0≤G := mul_nonneg (sub_nonneg.mpr he.2) hh
    apply (measureReal_mono (μ:=outputLaw π₀ s) _).trans (posteriorThetaExponentialMoment_markov π₀ hδ (by linarith only [tim,gg]) p₀)
    intro z hz
    change ¬posteriorThetaExponentialMoment π₀ s z≤exp K₀ at hz
    exact (exp_le_exp.mpr pstart).trans (lt_of_not_ge hz).le
  have ex : q (low \ guide)≤S := persistence_real_guide_excluded_mass π₀ hD hm hh ⟨he.1.le,he.2⟩ hδ hKs hk hcut hC0 hε hτ strictV strictC hθ small prec q tim
    (fun u hu => by rw [marg];exact tr u hu) margins size
  have fin : S≠⊤ := by
    dsimp only [S];rw [div_eq_mul_inv];apply ENNReal.mul_ne_top
    · finiteness
    · exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr hθ)
  have bound : q.real (low \ guide)≤S.toReal := ENNReal.toReal_mono fin ex
  have incl : low \ (p1∩guide) ⊆ p1ᶜ∪(low \ guide) := by
    intro z hz
    by_cases a : z∈p1
    · exact Or.inr ⟨hz.1,fun g => hz.2 ⟨a,g⟩⟩
    · exact Or.inl a
  have e := ((measureReal_mono (μ:=q) incl).trans (measureReal_union_le _ _)).trans (add_le_add start bound)
  have win := persistence_real_guide_window_exclusion π₀ hD hm hp hc hL he hK₀ hB coarse upper tune offset hN hV hC hA clip energy har hT lower cn cal lag endTime
  exact win.trans (add_le_add e le_rfl)
end SqrtDiffusion.November
