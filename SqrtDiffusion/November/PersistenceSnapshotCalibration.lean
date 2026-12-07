import SqrtDiffusion.November.PersistenceRealGuideExclusion
open MeasureTheory ProbabilityTheory Real Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Sufficient scalar budgets for exponential exclusion. K is a proof
threshold at intermediate snapshots and may exceed the sampler's P1 threshold. -/
theorem persistence_snapshot_rate {T p θ k cut V K C d : ℝ} (hp : 1≤p)
    (hθ : 0<θ) (time : T*(2/k)≤θ)
    (kill : 4*p≤k*cut/4) (norm : 2*k^2*C^2+16*k^2*K≤p)
    (poly : 2*(1+V^2)^2+2*(128*K)^2+1≤exp p)
    (off : T*((1+V^2)^2+40960)≤θ*exp (2*p)) (conf : 16*d+4*p≤K/2) :
    T*((2/k)*exp (-(k*cut/4))*(2*(1+V^2)^2+2*(128*K)^2+1+exp (2*k^2*C^2+16*k^2*K))+
      ((1+V^2)^2+40960)*exp (-(K/2))*exp (16*d))/θ≤exp (-p) := by
  let A := 2*(1+V^2)^2+2*(128*K)^2+1+exp (2*k^2*C^2+16*k^2*K)
  have two : 2≤exp p := by linarith only [add_one_le_exp p,hp]
  have a0 : 0≤A := by dsimp only [A];positivity
  have cap : A≤exp (2*p) := by
    calc
      _ ≤ 2*exp p := by dsimp only [A];linarith only [poly,exp_le_exp.mpr norm]
      _ ≤ exp p*exp p := mul_le_mul_of_nonneg_right two (exp_pos _).le
      _ = _ := by rw [←exp_add];congr 1;ring
  have one : T*((2/k)*exp (-(k*cut/4))*A)≤θ*exp (-(2*p)) := by
    calc
      _ = (T*(2/k))*(exp (-(k*cut/4))*A) := by ring
      _ ≤ θ*(exp (-(4*p))*exp (2*p)) := mul_le_mul time
        (mul_le_mul (exp_le_exp.mpr (neg_le_neg kill)) cap a0 (exp_pos _).le) (mul_nonneg (exp_pos _).le a0) hθ.le
      _ = _ := by rw [←exp_add];congr 2;ring
  have other : T*(((1+V^2)^2+40960)*exp (-(K/2))*exp (16*d))≤θ*exp (-(2*p)) := by
    calc
      _ = (T*((1+V^2)^2+40960))*(exp (-(K/2))*exp (16*d)) := by ring
      _ ≤ (θ*exp (2*p))*exp (-(4*p)) := by
        rw [←exp_add];apply mul_le_mul off (exp_le_exp.mpr (by linarith only [conf])) (exp_pos _).le (by positivity)
      _ = _ := by rw [mul_assoc,←exp_add];congr 2;ring
  apply (div_le_iff₀ hθ).mpr
  rw [mul_add]
  apply (add_le_add one other).trans
  have sum : 2*exp (-(2*p))≤exp (-p) := calc
    _ ≤ exp p*exp (-(2*p)) := mul_le_mul_of_nonneg_right two (exp_pos _).le
    _ = _ := by rw [←exp_add];congr 1;ring
  nlinarith only [mul_le_mul_of_nonneg_left sum hθ.le]

/-- Identical scalar rate in the extended-real units of the window theorem. -/
theorem persistence_window_charge_rate {T p θ k cut V K C d : ℝ} (hT : 0≤T) (hp : 1≤p)
    (hθ : 0<θ) (hk : 0<k) (time : T*(2/k)≤θ)
    (kill : 4*p≤k*cut/4) (norm : 2*k^2*C^2+16*k^2*K≤p)
    (poly : 2*(1+V^2)^2+2*(128*K)^2+1≤exp p)
    (off : T*((1+V^2)^2+40960)≤θ*exp (2*p)) (conf : 16*d+4*p≤K/2) :
    (ENNReal.ofReal T*(ENNReal.ofReal ((2/k)*exp (-(k*cut/4)))*
      (ENNReal.ofReal (2*(1+V^2)^2+2*(128*K)^2)+(1+ENNReal.ofReal (exp (2*k^2*C^2+16*k^2*K))))+
      ENNReal.ofReal (((1+V^2)^2+40960)*exp (-(K/2)))*ENNReal.ofReal (exp (16*d)))/ENNReal.ofReal θ).toReal≤exp (-p) := by
  have v := persistence_snapshot_rate hp hθ time kill norm poly off conf
  rw [ENNReal.toReal_div,ENNReal.toReal_mul,ENNReal.toReal_ofReal hT,ENNReal.toReal_ofReal hθ.le]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_one]
  simp only [ENNReal.toReal_ofReal (by positivity : 0≤(2/k)*exp (-(k*cut/4))),
    ENNReal.toReal_ofReal (by positivity : 0≤2*(1+V^2)^2+2*(128*K)^2),
    ENNReal.toReal_ofReal (exp_pos _).le,ENNReal.toReal_ofReal (by positivity : 0≤((1+V^2)^2+40960)*exp (-(K/2)))]
  simpa only [add_assoc] using v
end SqrtDiffusion.November
