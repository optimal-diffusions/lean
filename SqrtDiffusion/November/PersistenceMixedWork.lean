import SqrtDiffusion.November.PersistenceRoundedWork
import SqrtDiffusion.November.PersistenceStoppedSampler

set_option warningAsError true
open MeasureTheory ProbabilityTheory Real Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

open SqrtDiffusion.Algorithm.UniformDyadicSelector
/-- Itemized strict stopped work on every execution, with the dimension
d★+L₀ in the real mesh, and the predictor's paid node count kept exact. -/
theorem persistence_manuscript_work {U L₀ C ch d η CM B : ℝ}
    (h₀ : 1≤L₀) (hC : 1≤C) (hc : 0<ch) (hd : 0≤d) (he : η∈Icc 0 1)
    (up : 0<U) (hB : 1≤B) (ub : U≤B*L₀) (hCM : 0≤CM)
    (base : 4*(ch/(4*(C*L₀)))≤U*(d+L₀)) (confidence : log (60000000*(d+L₀)^2)≤C*L₀)
    (JF NP NC : ℕ) (est : ℕ→ℝ) (corrector : ℕ→ℕ) (active : ℕ→Bool) :
    let p := C*L₀
    let σ := ch/(4*p)
    let N := ⌈U*(d+L₀)/(4*σ)⌉₊
    let hf := U/N
    let J := ⌊logb 2 (4*σ/(hf*max (η*(d+L₀)) (sqrt (d+L₀))))⌋₊
    let M := prescribedCap CM U (step hf J) J p d
    let K := fullVisits N J hf σ est
    let loc := 1+JF+(NP-1)+NC
    (∀ i<min M K,corrector i≤NC) →
    ((∑ i ∈ Finset.range (min M K),(1+(if active i then JF else 0)+(NP-1)+corrector i)):ℕ)≤loc*min M N ∧
    (loc:ℝ)*M≤(loc:ℝ)*(CM*(2*C+2*B*C/ch+C*B^2)+1)*L₀^2*(η*d+sqrt d+L₀) := by
  intro p σ N hf J M K loc corr
  refine ⟨persistence_stopped_queries N J M JF NP NC hf σ est corrector active corr,?_⟩
  let m := max (η*(d+L₀)) (sqrt (d+L₀))
  let W := η*d+sqrt d+L₀
  have bp : 0≤B := by linarith
  have cp : 0≤C := by linarith
  have lp : 0≤L₀ := by linarith
  have hp : 1≤p := one_le_mul_of_one_le_of_one_le hC h₀
  have w1 : 1≤W := by dsimp only [W];linarith only [mul_nonneg he.1 hd,sqrt_nonneg d,h₀]
  have w0 := zero_le_one.trans w1
  obtain ⟨sp,recip,levels⟩ := persistence_grid_work_geometry up (by linarith : 1≤d+L₀) hc hp he.2 base confidence
  have mW : m≤W := by
    apply max_le
    · dsimp only [W];nlinarith only [mul_le_mul_of_nonneg_right he.2 lp,sqrt_nonneg d]
    · have root := sqrt_le_iff.mpr (And.intro (by positivity : 0≤sqrt d+L₀) (by
        nlinarith only [sq_sqrt hd,mul_nonneg (sqrt_nonneg d) lp,mul_nonneg lp (sub_nonneg.mpr h₀)] : d+L₀≤(sqrt d+L₀)^2))
      dsimp only [W];linarith only [root,mul_nonneg he.1 hd]
  have coarse : U/step hf J≤(2*B*C/ch)*(L₀^2*W) := calc
    _ = U*(1/step hf J) := by ring
    _ ≤ (B*L₀)*((2/ch)*p*W) := mul_le_mul ub
      (recip.trans (mul_le_mul_of_nonneg_left mW (by positivity))) (by positivity) (by positivity)
    _ = _ := by dsimp only [p];ring
  have L2 : L₀≤L₀^2*W := calc
    _ ≤ L₀^2 := by nlinarith only [mul_nonneg lp (sub_nonneg.mpr h₀)]
    _ ≤ _ := le_mul_of_one_le_right (sq_nonneg _) w1
  have js : 1+(J:ℝ)≤2*C*(L₀^2*W) := levels.trans (by dsimp only [p];nlinarith only [mul_le_mul_of_nonneg_left L2 cp])
  have sw : sqrt d+U≤B*W := by
    dsimp only [W]
    nlinarith only [ub,le_mul_of_one_le_left (sqrt_nonneg d) hB,mul_nonneg bp (mul_nonneg he.1 hd)]
  have occ : p*U*(sqrt d+U)≤C*B^2*(L₀^2*W) := calc
    _ ≤ (p*(B*L₀))*(B*W) := mul_le_mul (mul_le_mul_of_nonneg_left ub (by positivity)) sw (by positivity) (by positivity)
    _ = _ := by dsimp only [p];ring
  have raw : 0≤1+U/step hf J+(J:ℝ)+p*U*(sqrt d+U) := by positivity
  have ceil := (Nat.ceil_lt_add_one (mul_nonneg hCM raw)).le
  have cs : 1+U/step hf J+(J:ℝ)+p*U*(sqrt d+U)≤(2*C+2*B*C/ch+C*B^2)*(L₀^2*W) := by
    rw [add_mul,add_mul];linarith only [js,coarse,occ]
  have mb : (M:ℝ)≤(CM*(2*C+2*B*C/ch+C*B^2)+1)*(L₀^2*W) := by
    apply ceil.trans
    calc
      _ ≤ CM*((2*C+2*B*C/ch+C*B^2)*(L₀^2*W))+(L₀^2*W) :=
        add_le_add (mul_le_mul_of_nonneg_left cs hCM) (h₀.trans L2)
      _ = _ := by ring
  exact (mul_le_mul_of_nonneg_left mb (Nat.cast_nonneg loc)).trans_eq (by dsimp only [W];ring)

end SqrtDiffusion.November
