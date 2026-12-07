import SqrtDiffusion.November.CorrectedDriverFisherPrefix
import SqrtDiffusion.November.PersistenceActualSamplerCap

set_option warningAsError true
set_option maxHeartbeats 1600000
open MeasureTheory ProbabilityTheory Real Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November.CorrectedDriver
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
open SqrtDiffusion.Algorithm.UniformDyadicSelector
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open Preorder

/-- The event used by the capped physical-target comparison, on the exact
grid path and its original independent tape. The only stochastic input left
to the selector is its rejected-level upper estimate outside its exception. -/
theorem physical_siteRun_overflow (π₀ : Measure E) [IsProbabilityMeasure π₀]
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
      ((P.map grid).prod T).real {v | siteRun Dr pad v (min M N)≠terminal N}≤exc+2*ξ^2 := by
  intro p d1 σ N hf J b hab P Z F M grid A₀ Ξ _ _ Dr pad hDr T _ scalar level sample est R bad upper B ξ exc c5 bp ub db tx tail cal badMass
  let f := rebuiltPhysicalFields π₀ hD hm he.1.le hab (sqrt (1-1/64))
  have up : 0<U := by linarith only [hconf]
  have pp : 0<p := mul_pos (by linarith only [hC]) (by linarith only [h₀])
  have sp : 0<σ := div_pos hc (by positivity)
  have np : (0:ℝ)<N := by
    exact_mod_cast (Nat.ceil_pos.mpr (div_pos (mul_pos up (by dsimp only [d1];linarith)) (mul_pos (by norm_num) sp)) : 0<N)
  have beq : b=a+U := by change a+(N:ℝ)*(U/(N:ℝ))=a+U;field_simp
  have len : b-a=U := by rw [beq];ring
  have ab : a<b := by linarith only [len,up]
  have endbd : b≤-log δ/2 := (beq.trans endTime).le
  have nonneg : 0≤hf := div_nonneg (by linarith) (Nat.cast_nonneg _)
  have hg : Measurable grid := by
    apply Measurable.of_eval
    intro i
    have imem : site a hf i.val∈Icc a b := by
      change a≤a+(i.val:ℝ)*hf ∧ a+(i.val:ℝ)*hf≤a+(N:ℝ)*hf
      have ib : (i.val:ℝ)≤(N:ℝ) := by exact_mod_cast Nat.le_of_lt_succ i.isLt
      exact ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) nonneg),by linarith only [mul_le_mul_of_nonneg_right ib nonneg]⟩
    simp only [grid,Z,forcingExtension_of_mem hab _ imem]
    exact measurable_reverseSolutionPath_eval π₀ hD hm he.1.le hab _
  have ids (t : ℝ) (ht : t∈Icc 0 U) : f.PrefixIdentities P η (rebuiltRate U d (4*U)) (4*U) (4096*(d+4*U)) t := by
    have ix := physical_prefix_identities π₀ hD hm he.1 he.2 ab hδ endbd intr hconf t (len.symm ▸ ht)
    simpa only [len] using ix
  have count := persistence_manuscript_joint_cap π₀ hD hm h₀ hC he hc hd hδ intr hconf endTime.le tiny confidence A large reserve
    R Prod.fst measurePreserving_fst est bad (extended_channel_marginal π₀ hD hm he.1 hab) ids upper
  have conf := persistence_grid_confidence h₀ c5 hc hd up.le bp ub db tx tail cal J
  let G := P.map grid
  let m := min M N
  let missed := {v : Sample N E Ξ | siteRun Dr pad v m≠terminal N}
  have meas : MeasurableSet missed := (measurableSet_eq_fun (measurable_siteRun Dr pad hDr m) measurable_const).compl
  have gp : MeasurePreserving grid P G := ⟨hg,rfl⟩
  have joint : MeasurePreserving sample R (G.prod T) := gp.prod (MeasurePreserving.id T)
  have eq : (G.prod T).real missed = R.real (sample ⁻¹' missed) := by
    rw [←joint.map_eq,map_measureReal_apply joint.measurable meas]
  rw [show ((P.map grid).prod T).real {v | siteRun Dr pad v (min M N)≠terminal N}=(G.prod T).real missed from rfl,eq]
  apply le_trans (measureReal_mono ?_) (le_trans count ?_)
  · intro w hw
    have live : (siteRun Dr pad (sample w) m).val≠N := fun eqn => hw (Fin.ext eqn)
    have fail := persistence_incomplete_prefix Dr pad M (sample w) live
    exact lt_of_lt_of_eq fail (persistence_recorded_count Dr pad hf σ scalar level (sample w))
  · change R.real bad+((N-N/cells J:ℕ):ℝ)*(2*((2+6*(exp 1+1))*exp (-p)))+exp (-(4*U))≤exc+2*ξ^2
    linarith only [badMass,conf]

end SqrtDiffusion.November.CorrectedDriver
