import SqrtDiffusion.Algorithm.NovemberGridSharedSelectorEvent
import SqrtDiffusion.November.DyadicRunCount
import SqrtDiffusion.November.PersistenceObservable

/-! The literal shared-tape Gaussian selector supplies the full-run rejected-level
premise in the physical visit charge. No equality of separate marginals and no
fresh copy of a previously used tape are involved. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Algorithm.UniformDyadicSelector
open SqrtDiffusion.November SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.Posterior SqrtDiffusion.Channel
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal

namespace SqrtDiffusion.NovemberGridPadding.GaussianSelector

/-- Indices, not merely their final count, agree on the literal padded path,
for every round including those after the first terminal site. -/
theorem siteRun_val_eq_selectorRun
    {N J : ℕ} {Z A Ξ : Type} (D : State N Z × Ξ → Draw J A) (pad : Draw J A)
    (hf σ : ℝ) (scalar : State N Z × Ξ → ℝ)
    (level : ∀ (x : State N Z) (w : Ξ) (hi : x.1.val < N),
      (D (x,w)).1.val = chooseLevel J x.1.val hi hf σ (scalar (x,w)))
    (v : Sample N Z Ξ) (t : ℕ) :
    (siteRun D pad v t).val = Algorithm.UniformDyadicSelector.run N J hf σ
      (fun n => scalar (current D pad v n,v.2 n)) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    let s := siteRun D pad v t
    let x := readState v.1 s
    let f := scalar (x,v.2 t)
    change (nextSite s (drawAt D pad v t s).1).val = nextIndex N J hf σ f _
    rw [←ih]
    change (nextSite s (drawAt D pad v t s).1).val = nextIndex N J hf σ f s.val
    by_cases hi : s.val < N
    · have lev := level x (v.2 t) hi
      change (D (x,v.2 t)).1.val = chooseLevel J s.val hi hf σ f at lev
      have pick := (chooseLevel_progress (J:=J) hi hf σ f).2.2.2
      simp only [drawAt,ite_eq_left hi,nextSite,lengthSlots,nextIndex,dite_eq_left hi]
      change min N (s.val+2^(D (x,v.2 t)).1.val)=_
      rw [lev]
      exact min_eq_right pick
    · have term : s.val=N := by have := s.isLt; omega
      rw [nextSite_terminal _ _ term,term,nextIndex_terminal]

variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The scalar actually used in the live selector, with an arbitrary zero
at the terminal state. The estimator itself already implements zero at a
forced finest site. The predictor seed is not used by the bank. -/
def actualSelectorScalar {N J q : ℕ} {U : Type} (clock : Site N → ℝ)
    (hf σa : ℝ) (oracle : ℝ × E → E) (p : State N E × ((Fin q → E) × U)) : ℝ :=
  if hi : p.1.1.val < N then
    selectorEstimateAt (J:=J) hi hf σa (clock p.1.1) oracle p.1.2 p.2.1 else 0

/-- Global agreement required by the visit-charge consumer, not only
agreement outside its probabilistic exception. -/
theorem actualSeeded_selector_level
    {N J q : ℕ} {U A : Type} (clock : Site N → ℝ) (hf σa σ : ℝ)
    (oracle : ℝ × E → E) (predict : (State N E × Level J) × U → A)
    (x : State N E) (w : (Fin q → E) × U) (hi : x.1.val<N) :
    (seededRound (select (J:=J) clock hf σa σ oracle) predict (x,w)).1.val =
      chooseLevel J x.1.val hi hf σ (actualSelectorScalar (J:=J) clock hf σa oracle (x,w)) := by
  simp only [seededRound,select,actualSelectorScalar,dite_eq_left hi]
  exact literalSelector_agrees_chooseLevel hi hf σa σ (clock x.1) oracle x.2 w.1

/-- Converting the selector's squared coordinate Frobenius norm to the
physical clock uses Parseval, with no rank or dimension factor. -/
theorem selector_frobeniusSq_eq_covarianceEnergy
    (prior : Measure E) [IsProbabilityMeasure prior] (u : ℝ) (z : E) :
    frobeniusSq (channelCovarianceMatrix prior u z) = covarianceEnergy prior u z := by
  rw [covarianceEnergy_eq_sum_norm_sq]
  unfold frobeniusSq channelCovarianceMatrix
  apply Finset.sum_congr rfl
  intro i _
  exact (EuclideanSpace.basisFun ι ℝ).sum_sq_inner_left _

set_option maxHeartbeats 1500000 in
/-- Exact selected-level estimate in the consumer's convention, starting
with all N untampered rounds of the executed selector bank. -/
theorem actualSelector_fullVisits_rejected
    {N J q : ℕ} {U A : Type} {a b σa σ : ℝ}
    (hab : a < b) (hN : 0 < N) (hσ : 0 ≤ σ)
    (prior : Measure E) [IsProbabilityMeasure prior] (oracle : ℝ × E → E)
    (predict : (State N E × Level J) × U → A) (pad : Draw J A)
    (v : Sample N E ((Fin q → E) × U)) :
    let hf := (b-a)/(N:ℝ)
    let clock := uniformClock (N:=N) a b
    let pick := select (J:=J) (q:=q) clock hf σa σ oracle
    let D := seededRound pick predict
    let scalar := actualSelectorScalar (J:=J) (q:=q) (U:=U) clock hf σa oracle
    let est := fun t => scalar (current D pad v t,v.2 t)
    let bad := fun s => (Prod.map id Prod.fst) ⁻¹' selectorBankBad (J:=J) (q:=q) prior a b σa σ oracle s
    v ∉ anyRawSelectorFail D pad N bad →
    ∀ t (ht : t<fullVisits N J hf σ est),
      let idx := Algorithm.UniformDyadicSelector.run N J hf σ est t
      let j := runLevel N J hf σ est t
      j < capacity J idx (run_lt_before_full ht) →
        est t ≤ (5/4:ℝ)*Real.sqrt (covarianceEnergy prior (site a hf idx)
          (v.1 (siteRun D pad v t))) + 3*σ/(16*step hf j) := by
  intro hf clock pick D scalar est bad hv t ht idx j rej
  let s := siteRun D pad v t
  have hsidx : s.val = idx := siteRun_val_eq_selectorRun D pad hf σ scalar
    (actualSeeded_selector_level clock hf σa σ oracle predict) v t
  have hidx : idx<N := run_lt_before_full ht
  have hs : s.val<N := hsidx.trans_lt hidx
  have htN : t<N := ht.trans_le (Nat.find_min' (p:=fun t =>
    Algorithm.UniformDyadicSelector.run N J hf σ est t=N) _ (Algorithm.UniformDyadicSelector.run_terminal ..))
  let f := selectorEstimateAt (J:=J) hs hf σa (clock s) oracle (v.1 s) (v.2 t).1
  let k := (pick ((s,v.1 s),(v.2 t).1)).val
  have he : est t=f := by
    change (if hi : s.val<N then selectorEstimateAt (J:=J) hi hf σa (clock s) oracle
      (v.1 s) (v.2 t).1 else 0)=f
    rw [dite_eq_left hs]
  have hG := samePath_literalSelector_all_rejected hab hN hσ prior oracle predict pad v htN hv hs
  have hk : k = chooseLevel J s.val hs hf σ f := hG.1
  have hj : j=k := by
    change (if hi : idx<N then chooseLevel J idx hi hf σ (est t) else 0) = k
    rw [dite_eq_left hidx,he,hk]
    congr 1
    exact hsidx.symm
  have capEq : capacity J s.val hs = capacity J idx hidx := by congr 1
  have hkj : k<capacity J s.val hs := hj.symm.trans_lt (rej.trans_eq capEq.symm)
  have hg := hG.2 (capacity J s.val hs) (capacity_mem hs) hkj
  have hh : 0<hf := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN)
  have hstep : step hf j ≤ step hf (capacity J s.val hs) :=
    step_le_of_le hh.le (hj.trans_le hkj.le)
  have hrem : 3*σ/(16*step hf (capacity J s.val hs)) ≤ 3*σ/(16*step hf j) :=
    div_le_div_of_nonneg_left (by positivity) (mul_pos (by norm_num) (step_pos hh _))
      (mul_le_mul_of_nonneg_left hstep (by norm_num))
  have hclock : clock s=site a hf idx := by change a+(s.val:ℝ)*hf=a+(idx:ℝ)*hf; rw [hsidx]
  change f ≤ (5/4:ℝ)*Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (clock s) (v.1 s)))+
    3*σ/(16*step hf (capacity J s.val hs)) at hg
  rw [selector_frobeniusSq_eq_covarianceEnergy,hclock] at hg
  rw [he]
  exact hg.trans (add_le_add_right hrem _)


set_option maxHeartbeats 1500000 in
/-- Fan’s visit-cap premise, exactly with `visitCovariance`, on the
original physical path and its unchanged full seed tape.  The only bad set
is the preimage of the literal all-round bank exception. -/
theorem physical_fullVisits_selectorUpper
    {N J q : ℕ} {U A : Type} {a b σa σ D₀ η : ℝ}
    (hab : a < b) (hN : 0 < N) (hσ : 0 ≤ σ)
    (prior : Measure E) [IsProbabilityMeasure prior]
    (hD : 0≤D₀) (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂prior)≤ENNReal.ofReal D₀)
    (hη : 0≤η) (oracle : ℝ × E → E)
    (predict : (State N E × Level J) × U → A) (pad : Draw J A) :
    let hf := (b-a)/(N:ℝ)
    let clock := uniformClock (N:=N) a b
    let Dr := seededRound (select (J:=J) (q:=q) clock hf σa σ oracle) predict
    let Z := fun u w => forcingExtension hab.le (reverseSolutionPath prior hD hm hη hab.le w) u
    let F := visitCovariance prior hD hm hη hab.le
    let grid := fun w (i : Site N) => Z (site a hf i.val) w
    let scal := actualSelectorScalar (J:=J) (q:=q) (U:=U) clock hf σa oracle
    let sample := fun w : (E × VectorPath a b ι) × (ℕ → ((Fin q → E) × U)) => (grid w.1,w.2)
    let est := fun w t => scal (current Dr pad (sample w) t,w.2 t)
    let bad := sample ⁻¹' anyRawSelectorFail Dr pad N (fun s =>
      (Prod.map id Prod.fst) ⁻¹' selectorBankBad (J:=J) (q:=q) prior a b σa σ oracle s)
    ∀ w∉bad, ∀ t (ht : t < fullVisits N J hf σ (est w)),
      runLevel N J hf σ (est w) t < capacity J _ (run_lt_before_full ht) →
      est w t ≤ (5/4:ℝ)*F (site a hf (Algorithm.UniformDyadicSelector.run N J hf σ (est w) t)) w.1+
        3*σ/(16*step hf (runLevel N J hf σ (est w) t)) := by
  intro hf clock Dr Z F grid scal sample est bad w good t ht rej
  let idx := Algorithm.UniformDyadicSelector.run N J hf σ (est w) t
  let s := siteRun Dr pad (sample w) t
  have hsidx : s.val = idx := siteRun_val_eq_selectorRun Dr pad hf σ scal
    (actualSeeded_selector_level clock hf σa σ oracle predict) (sample w) t
  have h := actualSelector_fullVisits_rejected hab hN hσ prior oracle predict pad (sample w) good t ht rej
  change est w t ≤ (5/4:ℝ)*Real.sqrt (covarianceEnergy prior (site a hf idx)
    (Z (site a hf s.val) w.1)) + _ at h
  rw [hsidx] at h
  exact h

end SqrtDiffusion.NovemberGridPadding.GaussianSelector
