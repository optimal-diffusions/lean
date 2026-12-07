import SqrtDiffusion.November.PersistenceScheduledJacobianCap
import SqrtDiffusion.November.CapTransfer
import SqrtDiffusion.Probability.EventTransfer

set_option warningAsError true
open MeasureTheory ProbabilityTheory Real Set Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

open SqrtDiffusion.Algorithm.UniformDyadicSelector

/-- On a physical-history realization, a measurable visit count agreeing
almost surely with the dyadic run has exactly the same strict overflow mass. -/
theorem persistence_history_count_mass {Ω H : Type*} [MeasurableSpace Ω] [MeasurableSpace H]
    {R : Measure Ω} {P : Measure H} {hist : Ω→H} (realize : MeasurePreserving hist R P)
    {K : H→ℕ} (hK : Measurable K) (N J M : ℕ) (hf σ : ℝ) (est : Ω→ℕ→ℝ)
    (count : ∀ᵐ ω ∂R, K (hist ω)=fullVisits N J hf σ (est ω)) :
    P.real {h | M<K h}=R.real {ω | M<fullVisits N J hf σ (est ω)} := by
  rw [←realize.map_eq,map_measureReal_apply realize.measurable (measurableSet_lt measurable_const hK)]
  apply measureReal_congr
  filter_upwards [count] with ω hω
  change (M<K (hist ω)) = (M<fullVisits N J hf σ (est ω))
  rw [hω]

/-- Program output reads the terminal coordinate whenever the run first
reaches N, including when it first reaches N on the last allowed visit. -/
theorem persistence_run_output {H X : Type*} [Zero X]
    (N J M : ℕ) (hf σ : ℝ) (est : H→ℕ→ℝ) (out : H→X) (h : H) :
    (if run N J hf σ (est h) (min M (fullVisits N J hf σ (est h)))=N then out h else 0)=
      cappedOutput (fun z => fullVisits N J hf σ (est z)) M out h := by
  simp only [cappedOutput,capped_run_terminal_iff]

/-- Simultaneous overflow under the approximate history, and terminal
squared Hellinger loss, after the exact-history path coupling. -/
theorem persistence_stopped_transfer {Ω H X : Type*} [MeasurableSpace Ω] [MeasurableSpace H]
    [MeasurableSpace X] [Zero X] (R : Measure Ω) (P Q : Measure H)
    [IsProbabilityMeasure R] [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {hist : Ω→H} (realize : MeasurePreserving hist R P)
    {K : H→ℕ} (hK : Measurable K) {out : H→X} (hout : Measurable out)
    (target : Measure X) [IsProbabilityMeasure target] (terminal : P.map out=target)
    (N J M : ℕ) (hf σ : ℝ) (est : Ω→ℕ→ℝ)
    (count : ∀ᵐ ω ∂R,K (hist ω)=fullVisits N J hf σ (est ω))
    {capRisk historyRisk : ℝ} (cap : R.real {ω | M<fullVisits N J hf σ (est ω)}≤capRisk)
    (chain : squaredHellinger P Q≤historyRisk) :
    Q.real {h | M<K h}≤2*capRisk+2*historyRisk ∧
    squaredHellinger target (Q.map (cappedOutput K M out))≤2*historyRisk+4*capRisk := by
  have bound := (persistence_history_count_mass realize hK N J M hf σ est count).le.trans cap
  constructor
  · exact (measureReal_le_two_mul_add_two_mul_squaredHellinger P Q _).trans (by linarith)
  · subst target
    exact (cap_transfer P Q hK M hout).trans (by linarith)

/-- Exact itemized query ledger on the stopped execution: the cache and
interior predictor calls are mandatory, the probe bank at capacity zero is
skipped, and the corrector charge is given per executed visit. -/
theorem persistence_stopped_queries (N J M JF NP NC : ℕ) (hf σ : ℝ) (est : ℕ→ℝ)
    (corrector : ℕ→ℕ) (active : ℕ→Bool)
    (cost : ∀ t<min M (fullVisits N J hf σ est),corrector t≤NC) :
    let K := fullVisits N J hf σ est
    (∑ t ∈ Finset.range (min M K),
      (1+(if active t then JF else 0)+(NP-1)+corrector t))≤(1+JF+(NP-1)+NC)*min M N := by
  intro K
  have kn : K≤N := Nat.find_min' (p:=fun t => run N J hf σ est t=N) _ (run_terminal ..)
  calc
    _ ≤ ∑ _t ∈ Finset.range (min M K),(1+JF+(NP-1)+NC) := by
      apply Finset.sum_le_sum
      intro i hi
      have hc := cost i (Finset.mem_range.mp hi)
      split <;> omega
    _ = (1+JF+(NP-1)+NC)*min M K := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (min_le_min_left M kn)

end SqrtDiffusion.November
