import SqrtDiffusion.November.PersistenceManuscriptJointCap
import SqrtDiffusion.November.PersistencePhysicalTerminal
import SqrtDiffusion.November.PersistenceStoppedSampler
import SqrtDiffusion.November.PersistenceSamplerBudget
import SqrtDiffusion.November.PersistencePrefixClock
import SqrtDiffusion.November.PersistenceRoundedWork

set_option warningAsError true
open MeasureTheory ProbabilityTheory Real Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
open SqrtDiffusion.Algorithm.UniformDyadicSelector
set_option maxHeartbeats 1000000

/-- End-to-end cap composition on the exact original rounded grid and one
shared history. The remaining analytic and peer implementation inputs are
visible, including coordinate compatibility and the uncapped chain error. -/
theorem persistence_manuscript_stopped_sampler (π₀ : Measure E) [IsProbabilityMeasure π₀]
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
    ∀ {Ω : Type*} [MeasurableSpace Ω] (R : Measure Ω) [IsProbabilityMeasure R]
      (noise : Ω → E × VectorPath a b ι), MeasurePreserving noise R P →
    ∀ (est : Ω→ℕ→ℝ) (bad : Set Ω),
    (∀ r∈Icc a b,P.map (Z r)=outputLaw π₀ r) →
    (∀ t∈Icc 0 U,f.PrefixIdentities P η (rebuiltRate U d (4*U)) (4*U) (4096*(d+4*U)) t) →
    (∀ ω∉bad,∀ t (ht : t<fullVisits N J hf σ (est ω)),
      runLevel N J hf σ (est ω) t<capacity J _ (run_lt_before_full ht) →
      est ω t≤(5/4)*F (site a hf (run N J hf σ (est ω) t)) (noise ω)+
        3*σ/(16*step hf (runLevel N J hf σ (est ω) t))) →
    ∀ {H : Type*} [MeasurableSpace H] (Pₕ Q : Measure H) [IsProbabilityMeasure Pₕ]
      [IsProbabilityMeasure Q] (hist : Ω→H), MeasurePreserving hist R Pₕ →
    ∀ (K : H→ℕ), Measurable K → ∀ (out : H→E), Measurable out →
    (∀ᵐ ω ∂R,K (hist ω)=fullVisits N J hf σ (est ω)) →
    (∀ᵐ ω ∂R,out (hist ω)=sqrt δ • Z b (noise ω)) →
    ∀ {B ξ exc historyRisk : ℝ}, 5≤C → 0≤B → U≤B*L₀ → d≤exp L₀ →
      exp (-2*L₀)≤ξ^2 → exp (-(4*U))≤ξ^2 → log (52*(2*B*C/ch+1))≤C-5 →
      R.real bad≤exc → squaredHellinger Pₕ Q≤historyRisk →
    Pₕ.real {h | M<K h}≤exc+2*ξ^2 ∧
    Q.real {h | M<K h}≤2*(exc+2*ξ^2)+2*historyRisk ∧
    squaredHellinger ((π₀.prod (stdGaussian E)).map (fun z => z.1+sqrt δ • z.2))
      (Q.map (cappedOutput K M out))≤2*historyRisk+4*(exc+2*ξ^2) := by
  intro p d1 σ N hf J b hab P Z f F M Ω _ R _ noise proj est bad marg ids upper
    H _ Pₕ Q _ _ hist histLaw K hK out hout count coordinate B ξ exc historyRisk c5 bp ub db tx tail cal badMass chain
  have row := persistence_manuscript_joint_cap π₀ hD hm h₀ hC he hc hd hδ intr hconf
    endTime.le tiny confidence A large reserve R noise proj est bad marg ids upper
  have budget := persistence_grid_confidence h₀ c5 hc hd (by linarith : 0≤U) bp ub db tx tail cal J
  have risk : R.real {ω | M<fullVisits N J hf σ (est ω)}≤exc+2*ξ^2 := by
    change _≤R.real bad+((N-N/cells J:ℕ):ℝ)*(2*((2+6*(exp 1+1))*exp (-p)))+exp (-(4*U)) at row
    exact row.trans (by rw [add_assoc];exact add_le_add badMass budget)
  have up : 0<U := by linarith
  have pp : 0<p := mul_pos (by linarith) (by linarith)
  have sp : 0<σ := div_pos hc (by positivity)
  have np : (0:ℝ)<N := by
    exact_mod_cast (Nat.ceil_pos.mpr (div_pos (mul_pos up (by dsimp only [d1];linarith)) (mul_pos (by norm_num) sp)) : 0<N)
  have beq : b=a+U := by change a+(N:ℝ)*(U/(N:ℝ))=a+U;field_simp
  have hzb : Measurable (Z b) := by
    simp only [Z,forcingExtension_of_mem hab _ (show b∈Icc a b from ⟨hab,le_rfl⟩)]
    exact measurable_reverseSolutionPath_eval π₀ hD hm he.1.le hab _
  have endpoint := persistence_history_terminal π₀ hδ (beq.trans endTime) proj histLaw hzb
    (marg b ⟨hab,le_rfl⟩) hout coordinate
  exact ⟨(persistence_history_count_mass histLaw hK N J M hf σ est count).le.trans risk,
    persistence_stopped_transfer R Pₕ Q histLaw hK hout _ endpoint N J M hf σ est count risk chain⟩

end SqrtDiffusion.November
