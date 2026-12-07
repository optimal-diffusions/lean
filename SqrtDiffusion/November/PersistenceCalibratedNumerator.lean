import SqrtDiffusion.November.PersistenceResidualMesh
import SqrtDiffusion.November.PersistenceNumeratorIntegrability

open MeasureTheory ProbabilityTheory Real Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Channel
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Uniform precision and denominator budgets from the actual coarse-mesh
inequality eta*d1 <= L. D2 is the squared regularity radius, at most B*d1. -/
theorem persistence_mesh_radius {η p ch L r d1 D2 B γ K : ℝ} (he : η∈Ioc 0 1)
    (hp : 1≤p) (hc : ch∈Ioc 0 1) (hL : 1≤L) (hB : 0≤B)
    (coarse : η*d1≤L) (upper : D2≤B*d1) (lower : 8*K≤γ*D2)
    (hK : 1≤K) (hγ : 0<γ) (tune : 72*ch*B≤1) :
    let h := 4*(ch/(4*p))/L
    let a := (exp (η*r))^2-1
    r∈Ioc 0 h → (4*p)*a*D2≤1 ∧ a*K≤2*γ ∧ 2*(4*p)*a<γ := by
  intro h a hr
  obtain ⟨_,ha,prec,_,_⟩ := persistence_residual_mesh he hp hc hL hr
  have pp := zero_lt_one.trans_le hp
  have pl := zero_lt_one.trans_le hL
  have dr : 0≤D2 := by by_contra! hn;linarith only [lower,hK,mul_neg_of_pos_of_neg hγ hn]
  have mesh : h*p*L=ch := by dsimp [h];field_simp
  have first : (4*p)*a*D2≤1 := by
    have b1 := mul_le_mul_of_nonneg_right prec (mul_nonneg pp.le dr)
    have b2 := mul_le_mul_of_nonneg_left upper (mul_nonneg (mul_nonneg pp.le he.1.le) hr.1.le)
    have b3 := mul_le_mul_of_nonneg_left coarse (mul_nonneg (mul_nonneg pp.le hr.1.le) hB)
    have b4 := mul_le_mul_of_nonneg_right hr.2 (mul_nonneg (mul_nonneg pp.le pl.le) hB)
    have b5 := congrArg (· * B) mesh
    nlinarith only [b1,b2,b3,b4,b5,tune]
  have aux := mul_le_mul_of_nonneg_left lower (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤4) pp.le) ha)
  have aux' := mul_le_mul_of_nonneg_left first hγ.le
  have k : 0≤a*K := mul_nonneg ha (zero_le_one.trans hK)
  have lo := mul_le_mul_of_nonneg_left hK (mul_nonneg pp.le ha)
  refine ⟨first,?_,?_⟩
  · nlinarith only [aux,aux',mul_le_mul_of_nonneg_right hp k,hγ]
  · nlinarith only [aux,aux',lo,hγ]

/-- Domain of the single-time analytic supplier. No path integrability or
clipped-law estimate is part of this statement. -/
def PersistenceNumeratorBound (π₀ : Measure E) [IsProbabilityMeasure π₀]
    (q γ K D2 Cf Cn L : ℝ) : Prop :=
  ∀ (u a : ℝ) (x c : E), 0≤a → q*a*D2≤1 → ‖c-posteriorMean π₀ u x‖^2≤D2 →
    sqrt (covarianceEnergy π₀ u x)≤Cf*L →
    (∫ t,exp (γ*‖posteriorFluctuation π₀ u x t‖^2) ∂posterior π₀ u x)≤exp K →
    Integrable (fun t => exp (γ*‖posteriorFluctuation π₀ u x t‖^2)) (posterior π₀ u x) →
    lpNorm (persistenceTiltNumerator π₀ u a x c) (ENNReal.ofReal q) (stdGaussian E)≤Cn*sqrt (a*q)*L

theorem persistence_calibrated_residual (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D s η p ch L Cclip Cn Cd cA Cf Cr τ₀ γ K D2 B d1 : ℝ} (hD : 0≤D)
    (hm : (∫⁻ t,ENNReal.ofReal (‖t‖^2) ∂π₀)≤ENNReal.ofReal D)
    (hp : 1≤p) (hc : ch∈Ioc 0 1) (hL : 1≤L) (he : η∈Ioc 0 1) (hγ : 0<γ)
    (hK : 1≤K) (hB : 0≤B) (coarse : η*d1≤L)
    (upper : D2≤B*d1) (lower : 8*K≤γ*D2) (tune : 72*ch*B≤1)
    (offset : (Cd*(cA*sqrt L))^2≤D2) (hN : 0≤Cn) (hV : 0≤Cd*cA)
    (cal : 16*(162*Cn*sqrt ch+6*(Cd*cA))≤Cclip)
    (sharp : PersistenceNumeratorBound π₀ (4*p) γ K D2 Cf Cn L) (rP : ℕ) (z : E) :
    let sh := ch/(4*p)
    let h := 4*sh/L
    let R := Cclip*(2*sqrt (η*sh/h))
    ∀ hh : 0<h,
    let G := persistencePR π₀ hD hm s h η 0 h hh.le le_rfl hh.le z
    let Y := persistenceResidualNorm π₀ hD hm s η hh.le hh.le z
    z∈startP2 π₀ hD hm s h hh rP τ₀ L cA Cd Cr Cf →
    (∀ v∈Icc 0 h, let x := startFlow π₀ hD hm s h hh.le z v
      let U := posteriorFluctuation π₀ (s+v) x
      let ν := posterior π₀ (s+v) x
      Integrable (fun t => exp (γ*‖U t‖^2)) ν ∧ (∫ t,exp (γ*‖U t‖^2) ∂ν)≤exp K) →
    ∀ r∈Ioc 0 h, Integrable (fun w => Y r w^(4*p)) G ∧ (∫ w,Y r w^(4*p) ∂G)≤(R/16)^(4*p) := by
  intro sh h R hh G Y p2 flow r hr
  let v := (1-η)*r
  let a := (exp (η*r))^2-1
  let x := startFlow π₀ hD hm s h hh.le z v
  let c := exp v • posteriorMean π₀ s z
  have hv : v∈Icc 0 h := ⟨mul_nonneg (sub_nonneg.mpr he.2) hr.1.le,
    (mul_le_of_le_one_left hr.1.le (sub_le_self _ he.1.le)).trans hr.2⟩
  obtain ⟨ie,em⟩ := flow v hv
  have ha := (persistence_residual_mesh he hp hc hL hr).2.1
  obtain ⟨cut,den,fin⟩ := persistence_mesh_radius he hp hc hL hB coarse upper lower hK hγ tune hr
  have hlo := (p2 v hv).1 0 (by omega)
  simp only [startVelocityJet,Nat.factorial_zero,Nat.cast_one,mul_one,pow_zero] at hlo
  have off : ‖c-posteriorMean π₀ (s+v) x‖^2≤D2 := by
    rw [norm_sub_rev]
    exact (pow_le_pow_left₀ (norm_nonneg _) hlo 2).trans offset
  have bd := sharp (s+v) a x c ha cut off (p2 v hv).2 em ie
  apply persistence_residual_from_numerator π₀ hD hm hp hc hL he hγ hN hV cal rP z hr p2 den ie em _ bd
  exact persistence_numerator_memLp π₀ x c ha hγ (by linarith) fin ie

end SqrtDiffusion.November
