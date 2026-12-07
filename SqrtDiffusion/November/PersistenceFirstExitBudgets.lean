import SqrtDiffusion.November.PersistenceCalibratedRealWindow

set_option warningAsError true
open MeasureTheory ProbabilityTheory Real Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Dimensionless first-exit parameters for the unchanged physical mesh.
All auxiliary time, cutoff, velocity and covariance-margin inequalities follow
from this single small-step requirement. -/
theorem persistence_first_exit_budgets {p L η ch Q κ β Cf : ℝ}
    (hp : 1≤p) (hL : 1≤L) (he : η∈Icc 0 1) (hc : 0<ch)
    (hq : 4≤Q) (hκ : 4≤κ) (hβ : 4≤Q*β) (hCf : 2≤Cf)
    (cal : ch≤1/(32*κ*Q^2)) :
    let h := 4*(ch/(4*p))/L
    let G := (1-η)*h
    let k := 1/(κ*L)
    let cut := 16*p*κ*L
    let τ := Q*sqrt L
    let ε := 1/Q^2
    let θ := ε/4
    let V := β*sqrt L
    let C := Cf*L
    (∀ v∈Icc 0 G,exp v*((exp (cut*v)*L+2*ε+(exp (cut*v)-1+2*ε)*τ^2)/(2*τ))<V ∧
      exp v^2*(exp (cut*v)*L+ε)<C) ∧
    exp (cut*G)*(2*θ)≤ε ∧ G*(2/k)≤θ ∧ 4*p=k*cut/4 ∧ G≤θ := by
  intro h G k cut τ ε θ V C
  have p0 : 0<p := by linarith
  have l0 : 0<L := by linarith
  have q0 : 0<Q := by linarith
  have κ0 : 0<κ := by linarith
  have εp : 0<ε := by dsimp [ε];positivity
  have εb : ε≤1/8 := (div_le_iff₀ (sq_pos_of_pos q0)).mpr (by nlinarith only [hq,sq_nonneg (Q-4)])
  have hh : h=ch/(p*L) := by dsimp [h];ring
  have gh : G≤h := mul_le_of_le_one_left (by rw [hh];positivity) (by linarith only [he.1])
  have time : G*(2/k)≤θ := calc
    _ ≤ h*(2/k) := mul_le_mul_of_nonneg_right gh (by dsimp [k];positivity)
    _ = 2*κ*ch/p := by rw [hh];dsimp [k];field_simp
    _ ≤ 2*κ*ch := div_le_self (by positivity) hp
    _ ≤ θ := by
      have aux := mul_le_mul_of_nonneg_left cal (by positivity : 0≤2*κ)
      apply aux.trans
      dsimp [θ,ε];field_simp; nlinarith
  have cutp : 0≤cut := by dsimp [cut];positivity
  have tilt : cut*G≤ε/2 := calc
    _ ≤ cut*h := mul_le_mul_of_nonneg_left gh cutp
    _ = 16*κ*ch := by rw [hh];dsimp [cut];field_simp
    _ ≤ ε/2 := by
      have aux := mul_le_mul_of_nonneg_left cal (by positivity : 0≤16*κ)
      exact aux.trans_eq (by dsimp [ε];field_simp;norm_num)
  have g0 : 0≤G := mul_nonneg (sub_nonneg.mpr he.2) (by rw [hh];positivity)
  have gθ : G≤θ := le_trans (le_mul_of_one_le_right g0 (b:=2/k) (by
    dsimp [k];field_simp; nlinarith only [hκ,hL,mul_nonneg (sub_nonneg.mpr hκ) l0.le])) time
  have τp : 0<τ := mul_pos q0 (sqrt_pos.mpr l0)
  have test : ε*τ^2=L := by dsimp [ε,τ];rw [mul_pow,Real.sq_sqrt l0.le];field_simp
  have vel : 4*L≤τ*V := by
    have h1 := mul_le_mul_of_nonneg_right hβ l0.le
    dsimp [τ,V];nlinarith only [h1,mul_assoc Q β L,Real.sq_sqrt l0.le,
      show Q*sqrt L*(β*sqrt L)=Q*β*L by rw [show Q*sqrt L*(β*sqrt L)=Q*β*(sqrt L)^2 by ring,Real.sq_sqrt l0.le]]
  have xc : exp (cut*G)≤2 := by
    have low := mul_nonneg cutp g0
    have aux := abs_exp_sub_one_le (x:=cut*G) (by rw [abs_of_nonneg low];linarith only [tilt,εb])
    rw [abs_of_nonneg low] at aux
    linarith only [(le_abs_self _).trans aux,tilt,εb]
  refine ⟨persistence_real_explicit_margins (by dsimp [θ] at gθ;linarith) cutp tilt ⟨εp,εb⟩ hL τp test vel
    (mul_le_mul_of_nonneg_right hCf l0.le),?_,time,?_,gθ⟩
  · dsimp only [θ];nlinarith only [mul_le_mul_of_nonneg_right xc εp.le]
  · dsimp [k,cut];field_simp;norm_num

end SqrtDiffusion.November
