import SqrtDiffusion.November.PersistenceImplementedCap
import SqrtDiffusion.November.PersistenceInitialLoss
import SqrtDiffusion.November.PersistenceRecordedTrace
import SqrtDiffusion.November.PersistenceNamedPrefix
import SqrtDiffusion.November.PersistenceRejectedBank
import SqrtDiffusion.November.PersistenceRecordedLoss
import SqrtDiffusion.November.PersistenceLiteralCalibration
import SqrtDiffusion.November.PersistenceMixedWork
import SqrtDiffusion.November.PersistenceAbsolutePrefix

set_option warningAsError true
open MeasureTheory ProbabilityTheory Real Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
open SqrtDiffusion.Algorithm.UniformDyadicSelector
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open Preorder
set_option maxHeartbeats 1600000
/-- Peer physicalTime and the literal site clock on the identical panel. -/
theorem persistence_recorded_clock {N : ℕ} (a U : ℝ) (i : Site N) :
    site a (U/N) i.val=physicalTime a (((a+U)-a)/N) i :=
  persistence_panel_clock a U N i.val

/-- The literal integer local allowance pays for the cached call, a ceiling-sized
probe bank, every paid interior node, and the corrector's executed calls. -/
theorem persistence_local_allowance {p C₀ Ccorr Cloc : ℝ} (hp : 1≤p)
    (h₀ : 0≤C₀) (hc : 0≤Ccorr) (large : C₀+Ccorr+2≤Cloc)
    (NP NC : ℕ) (corrector : (NC:ℝ)≤Ccorr*p) :
    1+⌈C₀*p⌉₊+(NP-1)+NC≤⌈Cloc*(p+(NP:ℝ))⌉₊ := by
  have ceil := Nat.ceil_lt_add_one (mul_nonneg h₀ (by linarith : 0≤p))
  have pred : (((NP-1:ℕ):ℝ))≤NP := by exact_mod_cast Nat.sub_le NP 1
  have big : 1≤Cloc := by linarith
  apply (Nat.cast_le (α:=ℝ)).mp
  push_cast
  apply le_trans _ (Nat.le_ceil _)
  rw [mul_add]
  nlinarith only [ceil,corrector,pred,mul_le_mul_of_nonneg_right large (by linarith : 0≤p),
    le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) NP) big,hp]

/-- At a=−log(T)/2, T=C_T n/ξ², the initial channel replacement
costs at most ξ²/(4 C_T) provided its raw second moment is at most n. -/
theorem persistence_manuscript_initial_budget {n ξ CT D : ℝ} (hn : 0<n) (hξ : 0<ξ)
    (hC : 0<CT) (hd : D≤n) :
    let T := CT*n/ξ^2
    exp (-log T/2)^2*D/4≤ξ^2/(4*CT) := by
  intro T
  have tp : 0<T := div_pos (mul_pos hC hn) (sq_pos_of_pos hξ)
  have e : exp (-log T/2)^2=1/T := by
    rw [sq,←exp_add,show -log T/2+-log T/2= -log T by ring,exp_neg,exp_log tp,one_div]
  rw [e]
  calc
    _ ≤ 1/T*n/4 := by gcongr
    _ = _ := by dsimp only [T];field_simp

theorem persistence_actual_sampler_cap (π₀ : Measure E) [IsProbabilityMeasure π₀]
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
    let f := rebuiltPhysicalFields π₀ hD hm he.1.le hab (sqrt (1-1/64))
    let F := visitCovariance π₀ hD hm he.1.le hab
    let M := prescribedCap CM U (step hf J) J p d
    let initial := exp a^2*D/4
    let grid := fun x (i : Site N) => Z (site a hf i.val) x
    (∀ u : Icc a b,P.map (fun ω => reverseSolutionPath π₀ hD hm he.1.le hab ω u)=outputLaw π₀ u) →
    (∀ t∈Icc 0 U,f.PrefixIdentities P η (rebuiltRate U d (4*U)) (4*U) (4096*(d+4*U)) t) →
    ∀ {A₀ Ξ : Type _} [MeasurableSpace A₀] [MeasurableSpace.CountablyGenerated A₀] [MeasurableSpace Ξ]
      (D : State N E × Ξ → Draw J A₀) (pad : Draw J A₀), Measurable D →
    ∀ (T : Measure (ℕ→Ξ)) [IsProbabilityMeasure T] (τ : Measure Ξ) [IsProbabilityMeasure τ],
    FreshCuts T τ →
    ∀ (kern : Site N × Site N → Kernel E E) [∀ i,IsMarkovKernel (kern i)],
      DeterministicMarkov (P.map grid) kern → (∀ s,kern (s,s)=Kernel.id) →
    ∀ (S : Kernel (State N E) (Level J)) (pred : Kernel (State N E × Level J) A₀)
      [IsMarkovKernel S] [IsMarkovKernel pred],
      (∀ x : State N E,x.1.val<N → τ.map (fun w => D (x,w))=(S ⊗ₖ pred) x) →
    ∀ (scalar : State N E × Ξ → ℝ),
      (∀ (x : State N E) (w : Ξ) (hi : x.1.val<N),
        (D (x,w)).1.val=chooseLevel J x.1.val hi hf σ (scalar (x,w))) →
    let sample := fun w : (E × VectorPath a b ι) × (ℕ→Ξ) => (grid w.1,w.2)
    let est := fun w t => scalar (current D pad (sample w) t,w.2 t)
    let R := P.prod T
    ∀ (bad : Set ((E × VectorPath a b ι) × (ℕ→Ξ))),
    (∀ w∉bad,∀ t (ht : t<fullVisits N J hf σ (est w)),
      runLevel N J hf σ (est w) t<capacity J _ (run_lt_before_full ht) →
      est w t≤(5/4)*F (site a hf (run N J hf σ (est w) t)) w.1+
        3*σ/(16*step hf (runLevel N J hf σ (est w) t))) →
    ∀ (approx : Addr N J → Kernel (E×A₀) E) [∀ i,IsMarkovKernel (approx i)],
    let μ := initialMarginal (P.map grid)
    let ν := stdGaussian E
    let Pₕ := exactLaw S pred pad (pairRows kern) μ N
    let Q := implLaw S pred pad approx ν N
    let K := fun h : History N J E A₀ N => persistencePaidRows N (fun t => persistenceRecordedIndex N t h)
    let out := fun h : History N J E A₀ N => sqrt δ • (stateAt N h).2
    let m := min M N
    let Qm := implLaw S pred pad approx ν m
    let hit := fun h : History N J E A₀ m => (stateAt m h).1.val=N
    let value := fun h : History N J E A₀ m => sqrt δ • (stateAt m h).2
    ∀ {B ξ exc localLoss : ℝ}, 5≤C → 0≤B → U≤B*L₀ → d≤exp L₀ →
      exp (-2*L₀)≤ξ^2 → exp (-(4*U))≤ξ^2 → log (52*(2*B*C/ch+1))≤C-5 →
      R.real bad≤exc →
      (∫ h,∑ i : Fin N,liveLoss (pairRows kern) approx i (recordedAugmentation i N i.isLt h) ∂Pₕ)≤localLoss →
    Pₕ.real {h | M<K h}≤exc+2*ξ^2 ∧
    Q.real {h | M<K h}≤2*(exc+2*ξ^2)+8*(initial+localLoss) ∧
    squaredHellinger ((π₀.prod (stdGaussian E)).map (fun z => z.1+sqrt δ • z.2))
      (Q.map (cappedOutput K M out))≤8*(initial+localLoss)+4*(exc+2*ξ^2) ∧
    Qm.real {h | ¬hit h}≤2*(exc+2*ξ^2)+8*(initial+localLoss) ∧
    squaredHellinger ((π₀.prod (stdGaussian E)).map (fun z => z.1+sqrt δ • z.2))
      (Qm.map ({h | hit h}.indicator value))≤8*(initial+localLoss)+4*(exc+2*ξ^2) := by
  intro p d1 σ N hf J b hab P Z f F M initial grid sublaw ids A₀ Ξ _ _ _ D pad hD₁ T _ τ _ fresh kern _
    markov diag S pred _ _ row scalar level sample est R bad upper approx _ μ ν Pₕ Q K out m Qm hit value
    B ξ exc localLoss c5 bp ub db tx tail cal badMass localBound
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
  let hist := fun w => recorded D pad (sample w) N
  have hhist : MeasurePreserving hist R Pₕ :=
    persistence_recorded_physical_law P grid hg D pad hD₁ T τ fresh kern markov diag S pred row N
  have count : ∀ᵐ ω ∂R,K (hist ω)=fullVisits N J hf σ (est ω) :=
    ae_of_all _ fun w => persistence_recorded_count D pad hf σ scalar level (sample w)
  have scale : Measurable (fun z : E => sqrt δ • z) := by fun_prop
  have hout : Measurable out := scale.comp (measurable_snd.comp (measurable_stateAt N))
  have hK : Measurable K := persistence_measurable_paid_rows N _ (fun t => persistence_measurable_recorded_index N t)
  have endpt : ∀ᵐ ω ∂R,out (hist ω)=sqrt δ • Z b ω.1 := by
    apply ae_of_all
    intro w
    simp only [out,hist,stateAt_recorded,current,readState,siteRun_terminal D pad _ (le_rfl : N≤N)]
    rfl
  have marg := persistence_marginal_clock π₀ hD hm he.1.le hab sublaw
  have initialLaw : μ=outputLaw π₀ a := by
    change (P.map grid).map (fun x : Path N E => x 0)=outputLaw π₀ a
    rw [Measure.map_map (measurable_pi_apply _) hg]
    simpa only [Function.comp_def,grid,site,Fin.val_zero,Nat.cast_zero,zero_mul,add_zero] using marg a ⟨le_rfl,hab⟩
  have init : squaredHellinger μ ν ≤ initial := by
    simpa only [initialLaw,ν] using persistence_initial_channel_loss π₀ hD hm (a:=a)
  have chain : squaredHellinger Pₕ Q≤4*(initial+localLoss) :=
    (persistence_recorded_history_loss S pred pad (pairRows kern) approx μ ν N).trans (by linarith only [init,localBound])
  obtain ⟨pe,qa,qt⟩ := persistence_manuscript_stopped_sampler π₀ hD hm h₀ hC he hc hd hδ intr
    hconf endTime tiny confidence A large reserve R Prod.fst measurePreserving_fst est bad marg ids upper
    Pₕ Q hist hhist K hK out hout count endpt c5 bp ub db tx tail cal badMass chain
  have fullLaw := recorded_law_eq_exactLaw D pad hD₁ (P.map grid) T τ fresh kern markov diag S pred row N
  have fin := persistence_named_prefix_return (P.map grid) T D pad hD₁ Pₕ fullLaw S pred approx ν
    (fun z:E => sqrt δ • z) (by fun_prop) M pe chain
  have es : Measurable (Z b) := by
    simp only [Z,forcingExtension_of_mem hab _ (show b∈Icc a b from ⟨hab,le_rfl⟩)]
    exact measurable_reverseSolutionPath_eval π₀ hD hm he.1.le hab _
  have up : 0<U := by linarith
  have pp : 0<p := mul_pos (by linarith) (by linarith)
  have sp : 0<σ := div_pos hc (by positivity)
  have np : (0:ℝ)<N := by
    exact_mod_cast (Nat.ceil_pos.mpr (div_pos (mul_pos up (by dsimp only [d1];linarith)) (mul_pos (by norm_num) sp)) : 0<N)
  have beq : b=a+U := by change a+(N:ℝ)*(U/(N:ℝ))=a+U;field_simp
  have endTarget := persistence_history_terminal π₀ hδ (beq.trans endTime) (measurePreserving_fst (μ:=P) (ν:=T)) hhist es
    (marg b ⟨hab,le_rfl⟩) hout endpt
  obtain ⟨pfx,stopped⟩ := fin
  change squaredHellinger (Pₕ.map out) (Qm.map ({h | hit h}.indicator value))≤_ at stopped
  simp only [endTarget] at stopped
  exact ⟨pe,by linarith only [qa],by linarith only [qt],by linarith only [pfx],by linarith only [stopped]⟩

end SqrtDiffusion.November
