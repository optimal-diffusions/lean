import SqrtDiffusion.November.CorrectedDriverVisitOverflow

set_option warningAsError true
set_option maxHeartbeats 1600000
open MeasureTheory ProbabilityTheory Real Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
universe u
namespace SqrtDiffusion.November.CorrectedDriver
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
open SqrtDiffusion.Algorithm.UniformDyadicSelector
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open Preorder


/-- Exact reverse history sampled at the uniform physical clock, with the
initial coordinate of the same path as its starting point. -/
def uniformReverseGridLaw (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D η a b : ℝ} (hD : 0≤D)
    (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D)
    (he : 0≤η) (hab : a≤b) (N : ℕ) : Measure (Path N E) :=
  ((outputLaw π₀ a).prod (vectorPathLaw hab ι)).map fun ω i =>
    reverseHistoryValue π₀ hD hm he hab (id : E→E)
      (projIcc a b hab (physicalTime a ((b-a)/N) i)) ω

/-- Each uniform clock time used by the grid is inside the physical panel. -/
theorem uniform_clock_mem {a b : ℝ} (hab : a≤b) {N : ℕ} (i : Site N) :
    physicalTime a ((b-a)/N) i∈Icc a b := by
  change a≤a+(i.val:ℝ)*((b-a)/N) ∧ a+(i.val:ℝ)*((b-a)/N)≤b
  have hs : 0≤(b-a)/(N:ℝ) := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg _)
  refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hs),?_⟩
  by_cases hn : N=0
  · simp only [hn,Nat.cast_zero,div_zero,mul_zero,add_zero];exact hab
  have width : (N:ℝ)*((b-a)/N)=b-a := by field_simp
  have hi : (i.val:ℝ)≤N := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  linarith only [mul_le_mul_of_nonneg_right hi hs,width]

/-- Equal evaluations at the finitely many actual sites identify the joint
grid law. The same tape is carried by the identity map. -/
theorem uniform_grid_tape_of_site_evaluations (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D η a b : ℝ} (hD : 0≤D)
    (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D)
    (he : 0≤η) (hab : a≤b) (N : ℕ) {Ξ : Type*} [MeasurableSpace Ξ] (T : Measure (ℕ→Ξ))
    (grid : E × VectorPath a b ι → Path N E) :
    let P := (outputLaw π₀ a).prod (vectorPathLaw hab ι)
    (∀ i : Site N, ∀ᵐ ω ∂P,grid ω i=reverseHistoryValue π₀ hD hm he hab (id : E→E)
      ⟨physicalTime a ((b-a)/N) i,uniform_clock_mem hab i⟩ ω) →
    (P.map grid).prod T=(uniformReverseGridLaw π₀ hD hm he hab N).prod T := by
  intro P hs
  apply congrArg (fun G : Measure (Path N E) => G.prod T)
  apply Measure.map_congr
  filter_upwards [ae_all_iff.mpr hs] with ω hω
  funext i
  simpa only [projIcc_of_mem _ (uniform_clock_mem hab i)] using hω i

/-- The path law and original independent tape agree jointly. This includes
the change of the path's dependent upper endpoint from the last fine site
to the manuscript endpoint. -/
theorem physical_grid_tape_eq (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D η a b U : ℝ} (hD : 0≤D)
    (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D)
    (he : 0≤η) (hab : a≤b) (hend : b=a+U) (N : ℕ) {Ξ : Type*} [MeasurableSpace Ξ]
    (T : Measure (ℕ→Ξ)) :
    let Z := fun r ω => forcingExtension hab (reverseSolutionPath π₀ hD hm he hab ω) r
    let grid := fun ω (i : Site N) => Z (site a (U/N) i.val) ω
    (((outputLaw π₀ a).prod (vectorPathLaw hab ι)).map grid).prod T =
      (uniformReverseGridLaw π₀ hD hm he (hend ▸ hab) N).prod T := by
  subst b
  dsimp only [uniformReverseGridLaw]
  rw [add_sub_cancel_left]
  rfl

/-- At or beyond the full grid length the site run has already terminated.
At the terminal visit exactly on the cap, both overflow events are false. -/
theorem siteRun_cap_event_eq {Z Ξ A : Type u} {N J : ℕ} (Dr : State N Z × Ξ → Draw J A)
    (pad : Draw J A) (M : ℕ) :
    {v : Sample N Z Ξ | siteRun Dr pad v M≠terminal N}=
      {v | siteRun Dr pad v (min M N)≠terminal N} := by
  by_cases h : M≤N
  · rw [min_eq_left h]
  · have le : N≤M := Nat.le_of_not_ge h
    ext v
    simp only [Set.mem_ofPred_eq,min_eq_right le,siteRun_terminal Dr pad v le,
      siteRun_terminal Dr pad v (le_rfl : N≤N)]

/-- Four times the exact overflow probability on the uniform physical grid.
The draw, padding, selector level, cap and tape are those of the existing
physical overflow theorem. -/
theorem physical_siteRun_overflow_charge (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D a U η L₀ C ch d δ CM : ℝ} (hD : 0≤D)
    (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D)
    (h₀ : 1≤L₀) (hC : 1≤C) (he : η∈Ioc 0 1) (hc : 0<ch) (hd : 0≤d)
    (hδ : 0<δ) (intr : intrinsicDimension (Fintype.card ι) δ π₀.support≤d)
    (hconf : 2≤4*U) (endTime : a+U= -log δ/2)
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
    let F := visitCovariance π₀ hD hm he.1.le hab
    let M := prescribedCap CM U (step hf J) J p d
    let grid := fun x (i : Site N) => Z (site a hf i.val) x
    ∀ {A₀ Ξ : Type _} [MeasurableSpace A₀] [MeasurableSpace Ξ]
      (Dr : State N E × Ξ → Draw J A₀) (pad : Draw J A₀), Measurable Dr →
    ∀ (T : Measure (ℕ→Ξ)) [IsProbabilityMeasure T] (scalar : State N E × Ξ → ℝ),
    (∀ (x : State N E) (w : Ξ) (hi : x.1.val<N),
        (Dr (x,w)).1.val=chooseLevel J x.1.val hi hf σ (scalar (x,w))) →
    let sample := fun w : (E × VectorPath a b ι) × (ℕ→Ξ) => (grid w.1,w.2)
    let est := fun w t => scalar (current Dr pad (sample w) t,w.2 t)
    let R := P.prod T
    ∀ (bad : Set ((E × VectorPath a b ι) × (ℕ→Ξ))),
    (∀ w∉bad,∀ t (ht : t<fullVisits N J hf σ (est w)),
      runLevel N J hf σ (est w) t<capacity J _ (run_lt_before_full ht) →
      est w t≤(5/4)*F (site a hf (run N J hf σ (est w) t)) w.1+
        3*σ/(16*step hf (runLevel N J hf σ (est w) t))) →
    ∀ {B ξ exc : ℝ}, 5≤C → 0≤B → U≤B*L₀ → d≤exp L₀ →
      exp (-2*L₀)≤ξ^2 → exp (-(4*U))≤ξ^2 → log (52*(2*B*C/ch+1))≤C-5 →
      R.real bad≤exc →
      4*((uniformReverseGridLaw π₀ hD hm he.1.le (show a≤a+U by linarith only [hconf]) N).prod T).real
        {v | siteRun Dr pad v M≠terminal N}≤4*exc+8*ξ^2 := by
  intro p d1 σ N hf J b hab P Z F M grid A₀ Ξ _ _ Dr pad hDr T _ scalar level sample est R bad upper B ξ exc c5 bp ub db tx tail cal badMass
  have bound := physical_siteRun_overflow π₀ hD hm h₀ hC he hc hd hδ intr hconf endTime tiny confidence
    A large reserve Dr pad hDr T scalar level bad upper c5 bp ub db tx tail cal badMass
  have up : 0<U := by linarith only [hconf]
  have pp : 0<p := mul_pos (by linarith only [hC]) (by linarith only [h₀])
  have sp : 0<σ := div_pos hc (by positivity)
  have np : (0:ℝ)<N := by
    exact_mod_cast (Nat.ceil_pos.mpr (div_pos (mul_pos up (by dsimp only [d1];linarith)) (mul_pos (by norm_num) sp)) : 0<N)
  have hend : b=a+U := by change a+(N:ℝ)*(U/(N:ℝ))=a+U;field_simp
  have joint : (P.map grid).prod T=(uniformReverseGridLaw π₀ hD hm he.1.le (hend ▸ hab) N).prod T :=
    physical_grid_tape_eq π₀ hD hm he.1.le hab hend N T
  rw [←joint,siteRun_cap_event_eq Dr pad M]
  change ((P.map grid).prod T).real {v | siteRun Dr pad v (min M N)≠terminal N}≤exc+2*ξ^2 at bound
  linarith only [bound]

end SqrtDiffusion.November.CorrectedDriver
