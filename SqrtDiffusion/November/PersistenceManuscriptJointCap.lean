import SqrtDiffusion.November.PersistenceCapCoupling
import SqrtDiffusion.November.PersistenceWindowScale

set_option warningAsError true
open MeasureTheory ProbabilityTheory Real Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
open SqrtDiffusion.Algorithm.UniformDyadicSelector
set_option maxHeartbeats 800000

theorem persistence_manuscript_joint_cap (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D a U η L₀ C ch d δ CM : ℝ} (hD : 0≤D)
    (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D)
    (h₀ : 1≤L₀) (hC : 1≤C) (he : η∈Ioc 0 1) (hc : 0<ch) (hd : 0≤d)
    (hδ : 0<δ) (intr : intrinsicDimension (Fintype.card ι) δ π₀.support≤d)
    (hconf : 2≤4*U) (cutTime : a+U≤ -log δ/2)
    (tiny : C*ch≤(1/16200000:ℝ)^2) (confidence : log (60000000*(C*(d+L₀))^2)≤C*L₀)
    (A : ℕ) (large : 4000000*C≤(A:ℝ))
    (reserve : 194560000000000*(2*(A:ℝ)+3)≤CM*ch) :
    let p := C*L₀
    let d1 := d+L₀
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
    ∀ {Ω : Type*} [MeasurableSpace Ω] (R : Measure Ω) [IsProbabilityMeasure R]
      (noise : Ω → E × VectorPath a b ι), MeasurePreserving noise R P →
    ∀ (est : Ω→ℕ→ℝ) (bad : Set Ω),
    (∀ r∈Icc a b,P.map (Z r)=outputLaw π₀ r) →
    (∀ t∈Icc 0 U,f.PrefixIdentities P η (rebuiltRate U d (4*U)) (4*U) (4096*(d+4*U)) t) →
    (∀ ω∉bad,∀ t (ht : t<fullVisits N J hf σ (est ω)),
      runLevel N J hf σ (est ω) t<capacity J _ (run_lt_before_full ht) →
      est ω t≤(5/4)*F (site a hf (run N J hf σ (est ω) t)) (noise ω)+
        3*σ/(16*step hf (runLevel N J hf σ (est ω) t))) →
    R.real {ω | M<fullVisits N J hf σ (est ω)}≤
      R.real bad+((N-N/cells J:ℕ):ℝ)*(2*ε)+exp (-(4*U)) := by
  intro p d1 σ N hf J b hab P Z f F M ε Ω _ R _ noise proj est bad laws ids upper
  let good (x : E × VectorPath a b ι) (s : ℕ→ℝ) : Prop :=
    ∀ t (ht : t<fullVisits N J hf σ s),
      runLevel N J hf σ s t<capacity J _ (run_lt_before_full ht) →
      s t≤(5/4)*F (site a hf (run N J hf σ s t)) x+
        3*σ/(16*step hf (runLevel N J hf σ s t))
  let err := ((N-N/cells J:ℕ):ℝ)*(2*ε)+exp (-(4*U))
  have hp : 1≤p := one_le_mul_of_one_le_of_one_le hC h₀
  have σp : 0<σ := div_pos hc (by positivity)
  have uf : 0≤hf := div_nonneg (by linarith) (Nat.cast_nonneg N)
  have safe (x : E × VectorPath a b ι) : good x (fun _ => 0) := by
    intro t ht _
    have F0 (u : ℝ) : 0≤F u x := sqrt_nonneg _
    have step0 (j : ℕ) : 0≤step hf j := mul_nonneg (Nat.cast_nonneg _) uf
    exact add_nonneg (mul_nonneg (by norm_num) (F0 _)) (div_nonneg (by positivity) (mul_nonneg (by norm_num) (step0 _)))
  have cap (g : (E × VectorPath a b ι)→ℕ→ℝ) (hg : ∀ x,good x (g x)) :
      P.real {x | M<fullVisits N J hf σ (g x)}≤err := by
    have up : 0<U := by linarith
    have d1p : 1≤d1 := by dsimp [d1];linarith
    have ch1 : ch≤1 := by linarith only [le_mul_of_one_le_left hc.le hC,tiny]
    have chU : ch≤U := by linarith only [le_mul_of_one_le_left hc.le hC,tiny,hconf]
    have base : 4*σ≤U*d1 := calc
      _ = ch/p := by dsimp only [σ];ring
      _ ≤ ch := div_le_self hc.le hp
      _ ≤ U := chU
      _ ≤ _ := le_mul_of_one_le_right up.le d1p
    obtain ⟨fp,len,noise,coarse,fine⟩ := persistence_rounded_budgets up d1p σp he.2 base
    change (N:ℝ)*hf=U at len
    have beq : b=a+U := by change a+(N:ℝ)*hf=a+U;rw [len]
    have cm : 0≤CM := by
      by_contra! hn
      linarith only [mul_neg_of_neg_of_pos hn hc,reserve,Nat.cast_nonneg (α:=ℝ) A]
    have baseM : 2*(A:ℝ)+3≤CM := by
      linarith only [mul_le_of_le_one_right cm ch1,reserve,Nat.cast_nonneg (α:=ℝ) A]
    have hA : 16<(A:ℝ) := by linarith only [hC,large]
    have pc := persistence_manuscript_rows π₀ hD hm h₀ hC he hc hd tiny confidence hδ intr hab
      (beq.le.trans cutTime) (step_pos fp J) noise coarse fine laws
    have rows : TwoTimePersistence P F a b hf (step hf J) σ ((A:ℝ)/16) ε := by
      apply persistence_window_scale (C:=1) le_rfl σp.le (step_pos fp J) (A:=4000000*C/16)
        (by linarith only [large])
      simpa only [one_mul] using pc
    have cid : ∀ t∈Icc 0 ((N:ℝ)*hf), f.PrefixIdentities P η
        (rebuiltRate ((N:ℝ)*hf) d (4*((N:ℝ)*hf))) (4*((N:ℝ)*hf)) (4096*(d+4*((N:ℝ)*hf))) t := by
      simpa only [len] using ids
    have ee : exp (-p)≤ε := le_mul_of_one_le_left (exp_pos _).le (by linarith only [exp_pos 1])
    have ep := (exp_pos (-p)).le.trans ee
    have h := physical_visit_cap_of_window_means π₀ hD hm he.1.le he.2 N J A fp hc (by linarith : 0<p)
      hA hδ (beq.le.trans cutTime) intr (len.symm ▸ hconf) (by linarith only [ee,ep] : exp (-p)≤2*ε)
      baseM reserve g ∅ laws cid (fun j _ s inside _ => persistence_aligned_mean P F N J A j fp σp hA inside ep rows)
      (fun x _ => hg x)
    change P.real {x | prescribedCap CM ((N:ℝ)*hf) (step hf J) J p d<fullVisits N J hf σ (g x)}≤P.real ∅+((N-N/cells J:ℕ):ℝ)*(2*ε)+exp (-(4*((N:ℝ)*hf))) at h
    simpa only [len,measureReal_empty,zero_add] using h
  have h := persistence_cap_coupling proj good (fun s => M<fullVisits N J hf σ s)
    (fun _ => 0) safe cap est bad upper
  simpa only [err,add_assoc] using h

end SqrtDiffusion.November
