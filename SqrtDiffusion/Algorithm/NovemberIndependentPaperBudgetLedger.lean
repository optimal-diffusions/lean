import SqrtDiffusion.Algorithm.NovemberIndependentPaperBudget
import SqrtDiffusion.Algorithm.NovemberGridExpectedBad
import SqrtDiffusion.Algorithm.NovemberGridProbeLogSourceGate
import SqrtDiffusion.Algorithm.NovemberGridLengthLedger
import SqrtDiffusion.Algorithm.NovemberGridSelectorClock

/-! Collapse the actual source-bank and candidate ENNReal ledger, leaving
the learned-score term on a length-weighted rather than site-count scale. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Diffusion
open SqrtDiffusion.Algorithm.UniformDyadicSelector
open SqrtDiffusion.NovemberGridPadding.GaussianSelector
open scoped ENNReal
namespace SqrtDiffusion.NovemberGridPadding.SinglePath

local instance independentBudgetLedgerAllowed (N J i j : ℕ) : Decidable (Allowed N J i j) := by
  unfold Allowed
  infer_instance

def actualSelectorNum (q : ℕ) (x c : ℝ) : ℝ≥0∞ :=
  2*ENNReal.ofReal (Real.exp (-x))+ENNReal.ofReal (2*Real.exp (-(q:ℝ)/256))+
    (q:ℝ≥0∞)*ENNReal.ofReal ((1/2:ℝ)^x)+ENNReal.ofReal (Real.exp (-(q:ℝ)))+
    (q:ℝ≥0∞)*ENNReal.ofReal (Real.exp (-(2*c*x)/(2*c)))

def actualRetNum (K : ℕ) (D Csp x : ℝ) : ℝ≥0∞ :=
  ((K+1:ℕ):ℝ≥0∞)*ENNReal.ofReal D*ENNReal.ofReal (Real.exp (-(Csp*x)/2))

def actualPredNum (p : ℕ) (x : ℝ) : ℝ≥0∞ :=
  (p:ℝ≥0∞)*(ENNReal.ofReal 2 ^ (-x)+ENNReal.ofReal (Real.exp (-x/2)))

def actualSelectorCoeff (cs ch x η : ℝ) : ℝ :=
  (1+Real.exp 274)*9216*x^2/(cs*ch^2*η)

def actualTapeCoeff (p : ℕ) (x η ch : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (x/((1/1024:ℝ)^2*η*ch))+
    (p:ℝ≥0∞)*ENNReal.ofReal (Real.exp 2)*ENNReal.ofReal (x/((1/256:ℝ)^2*η*ch))

private theorem source_bank_density_bound {cs ch C L D η H c : ℝ}
    (hcs : 0 ≤ cs) (hunit : cs*ch ≤ 1)
    (hC : 1 ≤ C) (hL : 1 ≤ L) (hc : 0 < c)
    (hcap : (C*L)*η*H*D ≤ ch) :
    Real.exp (1+c/(2*(2*c*(C*L)))+(((cs*η)*H)*(32*((16+C)*D)))/2) ≤ Real.exp 274 := by
  let x := C*L
  have hx : 1 ≤ x := one_le_mul_of_one_le_of_one_le hC hL
  have hx0 := zero_lt_one.trans_le hx
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hCx : C ≤ x := le_mul_of_one_le_right hC0 hL
  have hk : 16+C ≤ 17*x := by linarith only [hx,hCx]
  have hc0 : 0 ≤ 16+C := by linarith only [hC]
  have hh : (((cs*η)*H)*(32*((16+C)*D)))/2 ≤ 272 := by
    apply le_of_mul_le_mul_right _ hx0
    change x*η*H*D ≤ ch at hcap
    have h1' := mul_le_mul_of_nonneg_left hcap (mul_nonneg hcs hc0)
    have h2 := mul_le_mul_of_nonneg_left hunit hc0
    nlinarith only [h1',h2,hk]
  have hdiv : c/(2*(2*c*(C*L))) ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * (2*c*(C*L)))).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hx hc.le,hc.le]
  exact Real.exp_le_exp.mpr (by linarith only [hh,hdiv])

variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Only use deterministic time-score MSE, not a per-selected-start bound.
Both bank query clocks are proved to belong to the physical time window. -/
theorem gaussianSiteSourceBudget_at_paper_scale {N J q : ℕ}
    (prior : Measure E) [IsProbabilityMeasure prior] (oracle : ℝ × E → E)
    {a b D C L η cs ch c : ℝ} (hab : a < b) (hη : 0 < η) (hcs : 0 < cs)
    (hσa : cs*η ≤ 2) (hC : 1 ≤ C) (hL : 1 ≤ L) (hch : 0 < ch)
    (hunit : cs*ch ≤ 1) (hc : 0 < c) (err : ℝ≥0∞)
    (hMSE : ∀ u ∈ Icc a b, (∫⁻ z, learnedErrorSq prior oracle u z ∂Channel.outputLaw prior u) ≤ err)
    (s : Site N) (hs : s.val < N)
    (hcap : (C*L)*η*(step ((b-a)/(N:ℝ)) (capacity J s.val hs))*D ≤ ch) :
    let x := C*L
    let σ := ch/(4*x)
    let H := step ((b-a)/(N:ℝ)) (capacity J s.val hs)
    gaussianSiteSourceBudget J q prior oracle a b (cs*η) σ D (16+C) x x (2*c*x) c s ≤
      actualSelectorNum q x c + ENNReal.ofReal H*(ENNReal.ofReal (actualSelectorCoeff cs ch x η)*err) := by
  intro x σ H
  have hx1 : 1 ≤ x := one_le_mul_of_one_le_of_one_le hC hL
  have hx0 := zero_lt_one.trans_le hx1
  have hN := Nat.zero_lt_of_lt hs
  have hH : 0 < H := step_pos (div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN)) _
  let clock := uniformClock a b s
  let u := (cs*η)*H
  let t := clock + Real.log (Oracle.queryScale u)
  let r := Real.sqrt u*(σ/(8*H)/3)
  let K := ENNReal.ofReal (Real.exp (1+c/(2*(2*c*x))+(u*(32*((16+C)*D)))/2))
  let B := fun t => ∫⁻ z,learnedErrorSq prior oracle t z ∂Channel.outputLaw prior t
  let hI := uniformClock_mem hN hab.le s
  have hcI : B clock ≤ err := hMSE _ hI
  have htIb := probeClock_mem (J := J) hs hab.le (mul_nonneg hcs.le hη.le) hσa
  have htI : B t ≤ err := hMSE t ⟨hI.1.trans htIb.1,htIb.2⟩
  have hK : K ≤ ENNReal.ofReal (Real.exp 274) :=
    ENNReal.ofReal_le_ofReal (source_bank_density_bound hcs.le hunit hC hL hc hcap)
  have hr : 0 < r := by dsimp only [r,u,σ]; positivity
  have hinv : (r^2)⁻¹ = 9216*x^2*H/(cs*ch^2*η) :=
    selector_thresholdSq_at_appendix_scale hη hH hx0 hcs hch
  have hrc : (ENNReal.ofReal (r^2))⁻¹ = ENNReal.ofReal (9216*x^2*H/(cs*ch^2*η)) := by
    rw [← hinv,ENNReal.ofReal_inv_of_pos (sq_pos_of_pos hr)]
  have heq : gaussianSiteSourceBudget J q prior oracle a b (cs*η) σ D (16+C) x x (2*c*x) c s =
      actualSelectorNum q x c + (B clock/ENNReal.ofReal (r^2) + K*B t/ENNReal.ofReal (r^2)) := by
    simp only [gaussianSiteSourceBudget, dite_eq_left hs, actualSelectorNum]
    dsimp only [B,clock,K,t,r,u,H]
    ring
  rw [heq]
  apply add_le_add le_rfl
  simp only [div_eq_mul_inv,hrc]
  calc
    _ ≤ err*ENNReal.ofReal (9216*x^2*H/(cs*ch^2*η))+
        (ENNReal.ofReal (Real.exp 274)*err)*ENNReal.ofReal (9216*x^2*H/(cs*ch^2*η)) :=
      add_le_add (mul_le_mul' hcI le_rfl) (mul_le_mul' (mul_le_mul' hK htI) le_rfl)
    _ = ((1+ENNReal.ofReal (Real.exp 274))*ENNReal.ofReal (9216*x^2*H/(cs*ch^2*η)))*err := by ring
    _ = ENNReal.ofReal H*(ENNReal.ofReal (actualSelectorCoeff cs ch x η)*err) := by
      rw [← ENNReal.ofReal_one,← ENNReal.ofReal_add (by norm_num) (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul (by positivity),← mul_assoc,← ENNReal.ofReal_mul hH.le]
      congr 2
      unfold actualSelectorCoeff
      ring

/-- Finite ledger with the exact number N of live sites, not N+1, and only
the dyadic total length multiplying the score error. No independent-site
or independent-candidate estimate is used. -/
theorem paper_sum_live_candidate_ledger {N J : ℕ} {r : Site N → ℝ≥0∞} {hf : ℝ}
    (hhf : 0 ≤ hf) (S B CS CP err : ℝ≥0∞)
    (hr : ∀ s : Site N, s.val < N → r s ≤
      S + ENNReal.ofReal (availableWeight J hf s)*(CS*err)) :
    (∑ s : Site N, if s.val < N then r s + ∑ j : Level J,
      if Allowed N J s.val j.val then B+ENNReal.ofReal (step hf j.val)*(CP*err) else 0 else 0) ≤
      (N:ℝ≥0∞)*(S+((J+1:ℕ):ℝ≥0∞)*B) +
      ENNReal.ofReal (((J:ℝ)+1)*((N:ℝ)*hf))*((CS+CP)*err) := by
  classical
  let A := fun s : Site N => ENNReal.ofReal (availableWeight J hf s)
  let U := fun (s : Site N) (j : Level J) => ENNReal.ofReal (candidateWeight hf s j)
  have hmass := sum_capacity_and_candidates_le (N := N) (J := J) hhf
  have hA : (∑ s,A s) ≤ ENNReal.ofReal (((J:ℝ)+1)*((N:ℝ)*hf)) := by
    unfold A
    rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => availableWeight_nonneg J hhf s)]
    exact ENNReal.ofReal_le_ofReal (hmass.1.trans hmass.2)
  have hU : (∑ s,∑ j,U s j) ≤ ENNReal.ofReal (((J:ℝ)+1)*((N:ℝ)*hf)) := by
    unfold U
    simp_rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => candidateWeight_nonneg hhf _ j)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => Finset.sum_nonneg fun j _ => candidateWeight_nonneg hhf s j)]
    exact ENNReal.ofReal_le_ofReal hmass.2
  let NUM := S+((J+1:ℕ):ℝ≥0∞)*B
  have hconst : (∑ s : Site N, if s.val<N then NUM else 0) = (N:ℝ≥0∞)*NUM := by
    rw [Fin.sum_univ_castSucc]
    simp [Fin.last, nsmul_eq_mul]
  calc
    _ ≤ ∑ s : Site N, (((if s.val < N then NUM else 0)+ A s*(CS*err))+(∑ j,U s j)*(CP*err)) := by
      apply Finset.sum_le_sum
      intro s _
      by_cases hs : s.val < N
      · simp only [ite_eq_left hs]
        have ht : (∑ j : Level J, if Allowed N J s.val j.val then B+ENNReal.ofReal (step hf j.val)*(CP*err) else 0) ≤
            ((J+1:ℕ):ℝ≥0∞)*B+(∑ j,U s j)*(CP*err) := by
          calc
            _ ≤ ∑ j : Level J,(B+U s j*(CP*err)) := by
              apply Finset.sum_le_sum
              intro j _
              by_cases ha : Allowed N J s.val j.val
              · simp only [ha,ite_true,U,candidateWeight]; rfl
              · simp only [ha,ite_false]; exact bot_le
            _ = _ := by rw [Finset.sum_add_distrib,← Finset.sum_mul]; simp [nsmul_eq_mul]
        refine (add_le_add (hr s hs) ht).trans_eq ?_
        unfold NUM A
        ring
      · simp only [ite_eq_right hs]
        exact bot_le
    _ = (N:ℝ≥0∞)*NUM+(∑ s,A s)*(CS*err)+(∑ s,∑ j,U s j)*(CP*err) := by
      simp only [Finset.sum_add_distrib,← Finset.sum_mul,hconst]
    _ ≤ _ := by
      unfold NUM
      calc
        _ ≤ (N:ℝ≥0∞)*(S+((J+1:ℕ):ℝ≥0∞)*B)+
            ENNReal.ofReal (((J:ℝ)+1)*((N:ℝ)*hf))*(CS*err)+
            ENNReal.ofReal (((J:ℝ)+1)*((N:ℝ)*hf))*(CP*err) :=
          add_le_add (add_le_add le_rfl (mul_le_mul' hA le_rfl)) (mul_le_mul' hU le_rfl)
        _ = _ := by ring

end SqrtDiffusion.NovemberGridPadding.SinglePath
