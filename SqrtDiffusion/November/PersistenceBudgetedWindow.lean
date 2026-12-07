import SqrtDiffusion.November.PersistenceTransportedWindow
import SqrtDiffusion.November.PersistenceMomentBudgets

set_option warningAsError true
open MeasureTheory ProbabilityTheory Real Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

set_option maxHeartbeats 1400000
/-- A physical two-time estimate with explicit first-exit and snapshot
parameters. The sole distributional input is the marginal at the low time. -/
theorem persistence_budgeted_window (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D a b s η p ch d d1 L Q β Cclip Cn A δ T : ℝ} (hD : 0≤D)
    (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D)
    (hp : 1≤p) (he : η∈Ioc 0 1) (hc : 0<ch) (hd : 0≤d)
    (dim : d+p≤d1) (hL : 1≤L) (noise : η*d1≤L) (coarse : d1≤L^2) (fine : L≤2*d1)
    (hq : 4≤Q) (βp : 0<β) (βb : β≤1) (amp : 4≤Q*β)
    (mesh : ch≤1/(1024*Q^2)) (tune : 72*ch*16777216≤1)
    (confidence : 60000000*d1^2≤exp p)
    (hC : 0<Cclip) (hN : 0≤Cn) (hA : 0≤A)
    (clip : 16*(162*Cn*sqrt ch+6*β)≤Cclip) (energy : 3*ch*Cclip^2≤2)
    (nom : 3*sqrt (2*(exp 1*2^2+16/(1/4096:ℝ)^2))≤Cn)
    (high : 8*exp 3*(exp 1*2^2+16/(1/4096:ℝ)^2)≤(A/16)^2)
    (hδ : 0<δ) (intr : intrinsicDimension (Fintype.card ι) δ π₀.support≤d)
    (hab : a≤b) (har : a≤s) (hT : 0<T) (lag : T≤4*(ch/(4*p))/L)
    (ends : s+4*(ch/(4*p))/L≤b) (cutTime : b≤ -log δ/2)
    (marg : visitStateLaw π₀ hD hm he.1.le har=outputLaw π₀ s) :
    let F := visitCovariance π₀ hD hm he.1.le hab
    let P := (outputLaw π₀ a).prod (vectorPathLaw hab ι)
    P.real {ω | F s ω≤L ∧ A*L/16<F (s+T) ω}≤(2+6*(exp 1+1))*exp (-p) := by
  intro F P
  let h := 4*(ch/(4*p))/L
  let G := (1-η)*h
  let k := 1/((32:ℝ)*L)
  let cut := 16*p*32*L
  let τ := Q*sqrt L
  let ε := 1/Q^2
  let θ := ε/4
  let V := β*sqrt L
  have hL0 : 0<L := by linarith
  have hQ0 : 0<Q := by linarith
  have hg : 0≤h := (hT.trans_le lag).le
  have gh : G≤h := mul_le_of_le_one_left hg (by linarith only [he.1])
  have sl : s≤b := (le_add_of_nonneg_right hg).trans ends
  have st : s+T≤b := (add_le_add_right lag s).trans ends
  have kp : 0<k := by dsimp [k];positivity
  have ep : 0<ε := by dsimp [ε];positivity
  have θp : 0<θ := by dsimp only [θ];positivity
  have τp : 0<τ := mul_pos hQ0 (sqrt_pos.mpr hL0)
  have cp : 0≤cut := by dsimp [cut];positivity
  have hv : 0<V := mul_pos βp (sqrt_pos.mpr hL0)
  obtain ⟨mar,size,time,kill,gθ⟩ := persistence_first_exit_budgets hp hL ⟨he.1.le,he.2⟩ hc hq
    (by norm_num : (4:ℝ)≤32) amp (by norm_num : (2:ℝ)≤2) (by norm_num at mesh ⊢;exact mesh)
  obtain ⟨K0,Ks,prior,snap,offset,lower,small,prec,norm,poly,off⟩ :=
    persistence_moment_budgets hp hd dim hL coarse fine βp βb (by norm_num : (2:ℝ)≤2) (by norm_num : (4:ℝ)≤32)
      (by norm_num) (by norm_num) hc (by linarith only [tune]) confidence
  have H := persistence_physical_window_transported π₀ (a:=a) (b:=b) (s:=s) (T:=T) (Cd:=β) (cA:=1) (Cf:=2)
    (d1:=d1) hD hm hp ⟨hc,by linarith only [tune]⟩ hL he K0 (by norm_num : (0:ℝ)≤16777216)
    noise le_rfl tune (by simpa only [one_mul] using offset) hN (by simpa only [mul_one] using βp.le) hC hA
    (by simpa only [mul_one] using clip) energy hδ Ks kp cp τp ep.le θp
    (by simpa only [one_mul] using hv) (by linarith only [hL] : L<2*L)
    (by linarith only [prior,intr] : 16*intrinsicDimension (Fintype.card ι) δ π₀.support+p≤16*d1)
    small prec har hT (by simpa only [one_mul] using lower) nom high lag ends marg
    (by linarith only [gh,ends,cutTime] : s+G≤ -log δ/2)
    (by simpa only [one_mul] using mar) size time kill.le norm (by simpa only [one_mul] using poly)
    (by simpa only [one_mul] using off G θ θp.le gθ) (by linarith only [snap,intr])
  have lift : P.real {ω | F s ω≤L ∧ A*L/16<F (s+T) ω}≤
      exp (-p)+(1+6*(exp 1+1))*exp (-p) := by
    simpa only [F,visitCovariance,forcingExtension_of_mem hab _ (show s∈Icc a b from ⟨har,sl⟩),
      forcingExtension_of_mem hab _ (show s+T∈Icc a b from ⟨by linarith,st⟩)] using H
  exact lift.trans_eq (by ring)

end SqrtDiffusion.November
