import SqrtDiffusion.November.PersistencePhysicalRealWindow
import SqrtDiffusion.November.PersistenceSnapshotCalibration
open MeasureTheory ProbabilityTheory Real Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
theorem persistence_physical_window_exponential (π₀ : Measure E) [IsProbabilityMeasure π₀]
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
    q=outputLaw π₀ s → s+G≤ -log δ/2 →
    (∀ u∈Ioc 0 G,(outputLaw π₀ s).map (fun z => startFlow π₀ hD hm s h hh z u)≤outputLaw π₀ (s+u)) →
    (∀ v∈Icc 0 G,exp v*((exp (cut*v)*L+2*ε+(exp (cut*v)-1+2*ε)*τ^2)/(2*τ))<V ∧ exp v^2*(exp (cut*v)*L+ε)<C) →
    exp (cut*G)*(2*θ)≤ε →
    G*(2/k)≤θ → 4*p≤k*cut/4 → 2*k^2*C^2+16*k^2*Ks≤p →
    2*(1+V^2)^2+2*(128*Ks)^2+1≤exp p → G*((1+V^2)^2+40960)≤θ*exp (2*p) →
    16*intrinsicDimension (Fintype.card ι) δ π₀.support+4*p≤Ks/2 →
    P.real {ω | let Z := reverseSolutionPath π₀ hD hm he.1.le hab ω
      sqrt (covarianceEnergy π₀ s (Z ⟨s,har,st.trans endTime⟩))≤L ∧ A*L/16<sqrt (covarianceEnergy π₀ (s+T) (Z ⟨s+T,by linarith,by linarith⟩))}≤
      exp (-p₀)+(1+6*(exp 1+1))*exp (-p) := by
  intro γ h K lower cn cal lag endTime hh st hab G V C q P marg tim tr margins size time kill norm poly off conf
  have W := persistence_physical_window_of_transport π₀ hD hm hp hc hL he hK₀ hB coarse upper tune offset hN hV hC hA
    clip energy hδ hKs hk hcut hτ hε hθ strictV strictC pstart small prec har hT lower cn cal lag endTime marg tim tr margins size
  have charge := persistence_window_charge_rate (mul_nonneg (sub_nonneg.mpr he.2) hh) hp hθ hk time kill norm poly off conf
  apply W.trans
  calc
    _ ≤ exp (-p₀)+exp (-p)+6*(exp 1+1)*exp (-p) := add_le_add (add_le_add le_rfl charge) le_rfl
    _ = _ := by ring
end SqrtDiffusion.November
