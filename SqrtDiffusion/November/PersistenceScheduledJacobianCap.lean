import SqrtDiffusion.November.PersistenceJacobianCap
import SqrtDiffusion.November.PersistenceScheduleBudgets

set_option warningAsError true
open MeasureTheory ProbabilityTheory Real Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

open SqrtDiffusion.Algorithm.UniformDyadicSelector
set_option maxHeartbeats 700000

/-- The literal November rounded schedule. The auxiliary first-exit proof
uses beta=1, Q=4, Cn=100000 and clip=128. Only the actual marginal,
occupation-prefix and selector-estimation suppliers remain stochastic. -/
theorem persistence_scheduled_visit_cap (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D a U η p ch d δ CM : ℝ} (hD : 0≤D)
    (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D)
    (hp : 1≤p) (he : η∈Ioc 0 1) (hc : 0<ch) (hd : 0≤d)
    (hδ : 0<δ) (intr : intrinsicDimension (Fintype.card ι) δ π₀.support≤d)
    (hconf : 2≤4*U) (cutTime : a+U≤ -log δ/2)
    (tiny : ch≤(1/16200000:ℝ)^2) (confidence : log (60000000*(d+p)^2)≤p)
    (A : ℕ) (large : 4000000≤(A:ℝ))
    (reserve : 194560000000000*(2*(A:ℝ)+3)≤CM*ch) :
    let d1 := d+p
    let σ := ch/(4*p)
    let N := ⌈U*d1/(4*σ)⌉₊
    let hf := U/N
    let J := ⌊logb 2 (4*σ/(hf*max (η*d1) (sqrt d1)))⌋₊
    let b := site a hf N
    let hab : a≤b := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by linarith) (Nat.cast_nonneg N)))
    let P := (outputLaw π₀ a).prod (vectorPathLaw hab ι)
    let Z := fun r ω => forcingExtension hab (reverseSolutionPath π₀ hD hm he.1.le hab ω) r
    let f := rebuiltPhysicalFields π₀ hD hm he.1.le hab (sqrt (1-1/64))
    let F := visitCovariance π₀ hD hm he.1.le hab
    let M := prescribedCap CM U (step hf J) J p d
    let ε := (2+6*(exp 1+1))*exp (-p)
    ∀ (est : (E × VectorPath a b ι)→ℕ→ℝ) (bad : Set (E × VectorPath a b ι)),
    (∀ r∈Icc a b,P.map (Z r)=outputLaw π₀ r) →
    (∀ t∈Icc 0 U,f.PrefixIdentities P η (rebuiltRate U d (4*U)) (4*U) (4096*(d+4*U)) t) →
    (∀ ω∉bad,∀ t (ht : t<fullVisits N J hf σ (est ω)),
      runLevel N J hf σ (est ω) t<capacity J _ (run_lt_before_full ht) →
      est ω t≤(5/4)*F (site a hf (run N J hf σ (est ω) t)) ω+
        3*σ/(16*step hf (runLevel N J hf σ (est ω) t))) →
    P.real {ω | M<fullVisits N J hf σ (est ω)}≤
      P.real bad+((N-N/cells J:ℕ):ℝ)*(2*ε)+exp (-(4*U)) := by
  intro d1 σ N hf J b hab P Z f F M ε est bad laws ids upper
  have u0 : 0<U := by linarith
  have pp : 0<p := by linarith
  have d1p : 1≤d1 := by dsimp only [d1];linarith
  have σp : 0<σ := div_pos hc (by positivity)
  have base : 4*σ≤U*d1 := calc
    _ = ch/p := by dsimp [σ];ring
    _ ≤ ch := div_le_self hc.le hp
    _ ≤ U := by linarith only [tiny,hconf]
    _ ≤ _ := le_mul_of_one_le_right u0.le d1p
  obtain ⟨fp,len,noise,coarse,fine⟩ := persistence_rounded_budgets u0 d1p σp he.2 base
  change (N:ℝ)*hf=U at len
  have endeq : b=a+U := by change a+(N:ℝ)*hf=a+U;rw [len]
  obtain ⟨mesh,tune,clip,energy,nom,high⟩ := persistence_absolute_budgets hc tiny large
  have budget : 60000000*d1^2≤exp p := (log_le_iff_le_exp (by positivity : 0<60000000*d1^2)).mp confidence
  have cm : 0≤CM := by
    by_contra! hn
    have := mul_neg_of_neg_of_pos hn hc
    linarith only [this,reserve,large]
  have cm0 : 2*(A:ℝ)+3≤CM := by
    have hh := mul_le_of_le_one_right cm (by linarith only [tiny] : ch≤1)
    linarith only [reserve,hh,large]
  have cap := physical_visit_cap_of_jacobian π₀ hD hm hp he hc hd N J A fp (by linarith only [large])
    (d1:=d1) le_rfl (by norm_num : (4:ℝ)≤4) (by norm_num : (0:ℝ)<1) le_rfl (by norm_num)
    mesh tune budget (by norm_num : (0:ℝ)<128) (by norm_num : (0:ℝ)≤100000)
    clip energy nom high hδ intr (endeq.le.trans cutTime) (len.symm ▸ hconf)
    cm0 reserve est bad noise coarse fine laws
  have cid : ∀ t∈Icc 0 ((N:ℝ)*hf),f.PrefixIdentities P η (rebuiltRate ((N:ℝ)*hf) d (4*((N:ℝ)*hf)))
      (4*((N:ℝ)*hf)) (4096*(d+4*((N:ℝ)*hf))) t := by simpa only [len] using ids
  have out : P.real {ω | prescribedCap CM ((N:ℝ)*hf) (step hf J) J p d<fullVisits N J hf σ (est ω)}≤
      P.real bad+((N-N/cells J:ℕ):ℝ)*(2*ε)+exp (-(4*((N:ℝ)*hf))) := cap cid upper
  rw [len] at out
  exact out

end SqrtDiffusion.November
