import SqrtDiffusion.November.PersistenceFirstExitBudgets

set_option warningAsError true
open MeasureTheory ProbabilityTheory Real Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Explicit intrinsic snapshot and confidence thresholds on the mesh
sqrt(d1) ≤ L ≤ 2 d1. The last hypothesis is a single logarithmic budget. -/
theorem persistence_moment_budgets {d d1 L p β Cf κ ch : ℝ}
    (hp : 1≤p) (hd : 0≤d) (dim : d+p≤d1) (hL : 1≤L)
    (coarse : d1≤L^2) (fine : L≤2*d1) (βp : 0<β) (βb : β≤1)
    (hf : 2≤Cf) (hκ : 4≤κ) (scale : 2*Cf≤κ) (scale2 : 2*Cf^2+640≤κ^2)
    (hc : 0<ch) (hc1 : ch≤1)
    (confidence : 60000000*d1^2≤exp p) :
    let h := 4*(ch/(4*p))/L
    let V := β*sqrt L
    let C := Cf*L
    let k := 1/(κ*L)
    let Ks := 40*d1
    let K₀ := 16*d1
    let D2 := 16777216*d1
    1≤K₀ ∧ 1≤Ks ∧ 16*d+p≤K₀ ∧ 16*d+4*p≤Ks/2 ∧ V^2≤D2 ∧
    16*(4*K₀+128*(h*V)^2)≤(1/4096:ℝ)*D2 ∧ k*C≤1/2 ∧ k^2/2≤1/32 ∧
    2*k^2*C^2+16*k^2*Ks≤p ∧
    2*(1+V^2)^2+2*(128*Ks)^2+1≤exp p ∧
    ∀ G θ : ℝ, 0≤θ → G≤θ → G*((1+V^2)^2+40960)≤θ*exp (2*p) := by
  intro h V C k Ks K₀ D2
  have d1p : 1≤d1 := by linarith
  have l0 : 0<L := by linarith
  have κ0 : 0<κ := by linarith
  have p0 : 0<p := by linarith
  have vsq : V^2≤L := by
    dsimp [V];rw [mul_pow,sq_sqrt l0.le]
    exact mul_le_of_le_one_left l0.le (by nlinarith only [βp,βb,mul_nonneg βp.le (sub_nonneg.mpr βb)])
  have v0 : 0≤V := mul_nonneg βp.le (sqrt_nonneg _)
  have vL : V≤L := by nlinarith only [vsq,sq_nonneg (V-1),hL]
  have hv : h*V≤1 := calc
    _ ≤ h*L := mul_le_mul_of_nonneg_left vL (by dsimp [h];positivity)
    _ = ch/p := by dsimp [h];field_simp
    _ ≤ 1 := (div_le_iff₀ p0).mpr (by linarith)
  have hv0 : 0≤h*V := mul_nonneg (by dsimp [h];positivity) v0
  have hv1 : (h*V)^2≤1 := by simpa only [one_pow] using pow_le_pow_left₀ hv0 hv 2
  have kC : k*C=Cf/κ := by dsimp [k,C];field_simp
  have prod : 4≤κ*L := by nlinarith only [mul_le_mul_of_nonneg_left hL κ0.le,hκ]
  have kpos : 0<k := by dsimp [k];positivity
  have kb : k≤1/4 := by dsimp [k];exact one_div_le_one_div_of_le (by norm_num) prod
  have ke : 2*k^2*C^2+16*k^2*Ks≤1 := by
    have kk := mul_le_mul_of_nonneg_left coarse (by norm_num : (0:ℝ)≤640)
    dsimp only [k,C,Ks]
    field_simp
    nlinarith only [kk,mul_le_mul_of_nonneg_right scale2 (sq_nonneg L)]
  have pbound : (1+V^2)^2≤(3*d1)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [vsq,fine,d1p]) 2
  have d1sq : 1≤d1^2 := by nlinarith only [sq_nonneg (d1-1),d1p]
  have poly : 2*(1+V^2)^2+2*(128*Ks)^2+1≤exp p := by
    dsimp only [Ks]
    nlinarith only [pbound,d1sq,confidence,sq_nonneg d1]
  refine ⟨by dsimp [K₀];linarith,by dsimp [Ks];linarith,by dsimp [K₀];linarith,
    by dsimp [Ks];linarith,by dsimp [D2];linarith,
    by dsimp [K₀,D2];linarith only [hv1,d1p],?_,?_,ke.trans hp,poly,?_⟩
  · rw [kC];exact (div_le_iff₀ κ0).mpr (by linarith)
  · nlinarith only [pow_le_pow_left₀ kpos.le kb 2]
  · intro G θ hθ hg
    have pe : (1+V^2)^2+40960≤exp p := by nlinarith only [pbound,d1sq,confidence,sq_nonneg d1]
    exact mul_le_mul hg (pe.trans (exp_le_exp.mpr (by linarith))) (by positivity) hθ

end SqrtDiffusion.November
