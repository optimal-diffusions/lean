import SqrtDiffusion.Algorithm.NovemberFORSSourceHeatGrid
import SqrtDiffusion.Algorithm.NovemberPaperVisitClockTail

/-! Calibrate the whole VE fallback mesh, including the dependence on its
local numerical confidence. A single choice depending only on the universal
constant in CCDR v2 (41) gives that reserve at all meshes and keeps the sum
of all numerical row errors below ξ². No implicit fixed point in K. -/
noncomputable section
open SqrtDiffusion.Diffusion
namespace SqrtDiffusion.NovemberGridPadding.SinglePath.PaperPhysicalInput
variable {d : ℕ} (X : PaperPhysicalInput d)

/-- The free parameter A is the universal constant required by CCDR v2 (41). -/
def forsLogCoeff (A : ℝ) : ℝ := 10000*(1+A)
def forsMeshCoeff (A : ℝ) : ℝ := (1+A)*(forsLogCoeff A)^2
def forsReserve (A : ℝ) : ℝ := forsMeshCoeff A*(X.ds+X.L)*X.L
def forsLocalFailure (A : ℝ) : ℝ := Real.exp (-(forsLogCoeff A*X.L))

theorem fors_coeffs {A : ℝ} (hA : 0 ≤ A) :
    10000 ≤ forsLogCoeff A ∧ 1 ≤ forsMeshCoeff A ∧
      4*(4*forsMeshCoeff A+1) ≤ Real.exp (forsLogCoeff A-5) := by
  let v := forsLogCoeff A
  have hV : 10000 ≤ v := by dsimp [v,forsLogCoeff]; linarith only [hA]
  have hV1 : 1 ≤ v := by linarith only [hV]
  have hV0 : 0 ≤ v := zero_le_one.trans hV1
  have hC : 1 ≤ forsMeshCoeff A := one_le_mul_of_one_le_of_one_le
    (by linarith only [hA]) (one_le_pow₀ hV1)
  have hvCE : 10000*forsMeshCoeff A=v^3 := by dsimp [forsMeshCoeff,v,forsLogCoeff]; ring
  have hTon : 0 ≤ v-5 := by linarith only [hV]
  have hHE : v/2 ≤ v-5 := by linarith only [hV]
  have hcr := pow_le_pow_left₀ (by positivity : 0 ≤ v/2) hHE 3
  have hexp := Real.pow_div_factorial_le_exp (v-5) hTon 3
  norm_num at hexp
  exact ⟨hV,hC,by change _ ≤ Real.exp (v-5); nlinarith only [hcr,hexp,hvCE,hC]⟩

theorem fors_schedule_valid {A : ℝ} (hA : 0 ≤ A) :
    let G := X.forsReserve A
    let K := X.forsCount G
    let τ := X.forsLocalFailure A
    1 ≤ G ∧ 0 < K ∧ 0 < τ ∧ τ ≤ 1/2 ∧
      (K+1:ℕ)*τ ≤ X.ξ^2 ∧
      (∀ i : ℕ, A*(X.ds*Real.log (1/τ)+(Real.log (1/τ))^2)*
        X.forsIncrement K i ≤ X.forsVariance K i) ∧
      (K:ℝ) ≤ (4*forsMeshCoeff A+1)*(X.ds*X.L^2+X.L^3) := by
  intro G K τ
  let v := forsLogCoeff A
  let C := forsMeshCoeff A
  obtain ⟨hv0,hC,hExpo⟩ := fors_coeffs hA
  have hv : 1 ≤ v := by dsimp [v]; linarith only [hv0]
  have hc : 1 ≤ C := hC
  have hc0 := zero_le_one.trans hc
  have hv' := zero_le_one.trans hv
  have hL : 1 ≤ X.L := (paper_query_log_bounds X.hAmbient X.etaPos X.etaLe X.deltaPos
    X.deltaLe X.xiPos X.xiLt).1
  have hL0 := zero_le_one.trans hL
  have hd := X.intrinsicOne
  have hd0 := zero_le_one.trans hd
  have hDS : 1 ≤ X.ds+X.L := by linarith only [hd,hL]
  have hG : 1 ≤ G := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC hDS) hL
  have hK : 0 < K := X.forsCount_pos (zero_lt_one.trans_le hG)
  have hτ : 0 < τ := Real.exp_pos _
  have hτlog : Real.log (1/τ) = v*X.L := by
    dsimp [τ,forsLocalFailure,v]
    rw [one_div,Real.log_inv,Real.log_exp,neg_neg]
  have hτhalf : τ ≤ (1/2:ℝ) := by
    have hz := one_le_mul_of_one_le_of_one_le hv hL
    have he := Real.add_one_le_exp (v*X.L)
    change Real.exp (-(v*X.L)) ≤ 1/2
    rw [Real.exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hz,he])
  have hKbound := X.fors_count_query_shape hC
  have hTime := paper_visit_clock_tail_from_inputs X.hAmbient X.deltaPos X.deltaLe X.etaPos X.etaLe X.xiPos X.xiLt
  have hdE : X.ds ≤ Real.exp X.L := X.intrinsicAmbient.trans hTime.2.2.2.1
  have hLE : X.L ≤ Real.exp X.L := by linarith only [Real.add_one_le_exp X.L]
  let e := Real.exp X.L
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have hshape : X.ds*X.L^2+X.L^3 ≤ 2*e^3 := by
    have hdLE := mul_le_mul hdE (pow_le_pow_left₀ hL0 hLE 2) (sq_nonneg X.L) he0
    have hLLE := pow_le_pow_left₀ hL0 hLE 3
    nlinarith only [hdLE,hLLE]
  have hshape1 : 1 ≤ X.ds*X.L^2+X.L^3 := by
    linarith only [one_le_pow₀ hL (n:=3), mul_nonneg hd0 (sq_nonneg X.L)]
  have hU : (K:ℝ)+1 ≤ (4*(4*C+1))*e^3 := by
    have h₀ : 0≤4*C+1 := by positivity
    have h₁ : 1≤(4*C+1)*(X.ds*X.L^2+X.L^3) :=
      one_le_mul_of_one_le_of_one_le (by linarith only [hc]) hshape1
    have hu₀ : (K:ℝ) ≤ (4*C+1)*(X.ds*X.L^2+X.L^3) := hKbound
    nlinarith only [hu₀,h₁,mul_le_mul_of_nonneg_left hshape h₀]
  have hεx : Real.exp (-2*X.L) ≤ X.ξ^2 := hTime.2.2.2.2.1
  have he3 : e^3 = Real.exp (3*X.L) := by
    simpa only [e,Nat.cast_ofNat] using (Real.exp_nat_mul X.L 3).symm
  have hR : v-5 ≤ (v-5)*X.L := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hL
      (show 0 ≤ v-5 by change 0 ≤ forsLogCoeff A-5; linarith only [hv0])
  have hExp : 4*(4*C+1) ≤ Real.exp ((v-5)*X.L) := hExpo.trans (Real.exp_le_exp.mpr hR)
  have hSum : (K+1:ℕ)*τ ≤ X.ξ^2 := by
    rw [Nat.cast_add,Nat.cast_one]
    apply le_trans (mul_le_mul_of_nonneg_right hU hτ.le)
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hExp (pow_nonneg he0 _)) hτ.le)
    change Real.exp ((v-5)*X.L)*e^3*Real.exp (-(v*X.L)) ≤ X.ξ^2
    rw [he3,←Real.exp_add,←Real.exp_add,show (v-5)*X.L+3*X.L+ -(v*X.L) = -2*X.L by ring]
    exact hεx
  refine ⟨hG,hK,hτ,hτhalf,hSum,?_,hKbound⟩
  intro i
  have hAv : A*v ≤ C := by
    have h0 := mul_le_mul_of_nonneg_left hv (mul_nonneg hA hv')
    change A*v ≤ (1+A)*v^2
    nlinarith only [h0,sq_nonneg v]
  have hAv2 : A*v^2 ≤ C := by
    change A*v^2 ≤ (1+A)*v^2
    nlinarith only [sq_nonneg v]
  have hA' : A*(X.ds*Real.log (1/τ)+(Real.log (1/τ))^2) ≤ G := by
    change _ ≤ C*(X.ds+X.L)*X.L
    rw [hτlog]
    nlinarith only [mul_le_mul_of_nonneg_right hAv (mul_nonneg hd0 hL0),
      mul_le_mul_of_nonneg_right hAv2 (sq_nonneg X.L)]
  have hinc : 0 ≤ X.forsIncrement K i := by
    rw [X.forsIncrement_formula]
    exact mul_nonneg (X.forsVariance_pos K i).le (X.forsStepRatio_pos hK).le
  exact (mul_le_mul_of_nonneg_right hA' hinc).trans (X.forsVariance_mesh_reserve hG i)

end SqrtDiffusion.NovemberGridPadding.SinglePath.PaperPhysicalInput
