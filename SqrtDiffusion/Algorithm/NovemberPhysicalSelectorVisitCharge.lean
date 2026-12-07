import SqrtDiffusion.Algorithm.NovemberPhysicalSelectorVisitPremise
import SqrtDiffusion.November.PhysicalVisitOverflowCharge

/-! Specialize the source-calibrated overflow charge to the executed seeded
Gaussian selector. The only selector probability on the right is that of
the *one* whole-horizon bank event, on the original grid path and tape. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open SqrtDiffusion.Algorithm.UniformDyadicSelector
open SqrtDiffusion.November SqrtDiffusion.November.CorrectedDriver
open SqrtDiffusion.NovemberGridPadding.SinglePath SqrtDiffusion.NovemberGridPadding.GaussianSelector
open SqrtDiffusion.Posterior SqrtDiffusion.Channel
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal
namespace SqrtDiffusion.NovemberGridPadding.GaussianSelector
variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

set_option maxHeartbeats 2000000 in
/-- Named actual application, with joint path law, shared all-round bank,
and the user's real cap. No free selector, estimator, rejection premise or
independence assumption on an adaptively selected visit remains. -/
theorem physical_literalSelector_overflow_charge
    (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D a U η L₀ C ch d δ CM σa : ℝ} (hD : 0≤D)
    (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D)
    (h₀ : 1≤L₀) (hC : 1≤C) (he : η∈Ioc 0 1) (hc : 0<ch) (hd : 0≤d)
    (hδ : 0<δ) (intr : intrinsicDimension (Fintype.card ι) δ π₀.support≤d)
    (hconf : 2≤4*U) (endTime : a+U= -log δ/2)
    (tiny : C*ch≤(1/16200000:ℝ)^2) (confidence : log (60000000*(C*(d+L₀))^2)≤C*L₀)
    (A : ℕ) (large : 4000000*C≤(A:ℝ))
    (reserve : 194560000000000*(2*(A:ℝ)+3)≤CM*ch)
    (oracle : ℝ × E → E) (ho : Measurable oracle) (q : ℕ)
    {Seed Act : Type} [MeasurableSpace Seed] [MeasurableSpace Act]
    (T : Measure (ℕ→((Fin q → E) × Seed))) [IsProbabilityMeasure T] :
    let p := C*L₀
    let d1 := d+L₀
    let σ := ch/(4*p)
    let N := ⌈U*d1/(4*σ)⌉₊
    let hf := U/N
    let J := ⌊logb 2 (4*σ/(hf*max (η*d1) (sqrt d1)))⌋₊
    let clock := uniformClock (N:=N) a (a+U)
    let G := uniformReverseGridLaw π₀ hD hm he.1.le (show a≤a+U by linarith only [hconf]) N
    let M := prescribedCap CM U (step hf J) J p d
    ∀ (predict : (State N E × Level J) × Seed → Act), Measurable predict →
    ∀ (pad : Draw J Act),
    let Dr := seededRound (select (J:=J) (q:=q) clock hf σa σ oracle) predict
    let bad := anyRawSelectorFail Dr pad N (fun s =>
      (Prod.map id Prod.fst) ⁻¹' selectorBankBad (J:=J) (q:=q) π₀ a (a+U) σa σ oracle s)
    ∀ {B ξ : ℝ}, 5≤C → 0≤B → U≤B*L₀ → d≤exp L₀ →
      exp (-2*L₀)≤ξ^2 → exp (-(4*U))≤ξ^2 → log (52*(2*B*C/ch+1))≤C-5 →
      4*(G.prod T).real {v | siteRun Dr pad v M≠terminal N}≤
        4*(G.prod T).real bad+8*ξ^2 := by
  intro p d1 σ N hf J clock G M predict hPr pad Dr bad B ξ c5 bp ub db tx tail cal
  have up : 0<U := by linarith only [hconf]
  have pp : 0<p := mul_pos (by linarith only [hC]) (by linarith only [h₀])
  have sp : 0<σ := div_pos hc (by positivity)
  have hN : 0<N := Nat.ceil_pos.mpr (div_pos (mul_pos up (by dsimp only [d1]; linarith only [h₀,hd]))
    (mul_pos (by norm_num) sp))
  have np : (0:ℝ)<N := Nat.cast_pos.mpr hN
  let b := site a hf N
  have beq : b=a+U := by change a+(N:ℝ)*(U/(N:ℝ))=a+U; field_simp
  have ab : a < b := by rw [beq]; linarith only [up]
  let hab : a ≤ b := ab.le
  let P := (outputLaw π₀ a).prod (vectorPathLaw hab ι)
  let Z := fun r w => forcingExtension hab (reverseSolutionPath π₀ hD hm he.1.le hab w) r
  let grid := fun w (i : Site N) => Z (site a hf i.val) w
  let sample := fun w : (E × VectorPath a b ι) × (ℕ → ((Fin q → E) × Seed)) => (grid w.1,w.2)
  let scal := actualSelectorScalar (J:=J) (q:=q) (U:=Seed) clock hf σa oracle
  have hDr : Measurable Dr := measurable_seededRound _ predict (measurable_select _ _ _ _ _ ho) hPr
  have hbad : MeasurableSet bad := measurableSet_anyRawSelectorFail Dr pad hDr N _ fun s =>
    (measurableSet_selectorBankBad π₀ a (a+U) σa σ oracle ho s).preimage (measurable_id.prodMap measurable_fst)
  have len : (b-a)/(N:ℝ) = hf := by rw [beq, add_sub_cancel_left]
  have upper := physical_fullVisits_selectorUpper (J:=J) (q:=q) (σa:=σa)
    ab hN sp.le π₀ hD hm he.1.le oracle predict pad
  simp only [len] at upper
  have clockEq : uniformClock (N:=N) a b=clock := by simp only [clock,beq]
  have sitesEq : (fun s : Site N => selectorBankBad (J:=J) (q:=q) π₀ a b σa σ oracle s) =
      (fun s : Site N => selectorBankBad (J:=J) (q:=q) π₀ a (a+U) σa σ oracle s) := by rw [beq]
  simp only [clockEq,congrFun sitesEq] at upper
  have hg : Measurable grid := by
    apply Measurable.of_eval
    intro i
    have imem' := uniform_clock_mem hab i
    have hclock : physicalTime a ((b-a)/(N:ℝ)) i = site a hf i.val := by rw [len]; rfl
    have imem := hclock ▸ imem'
    change Measurable (fun w => forcingExtension hab (reverseSolutionPath π₀ hD hm he.1.le hab w) (site a hf i.val))
    simp only [forcingExtension_of_mem hab _ imem]
    exact measurable_reverseSolutionPath_eval π₀ hD hm he.1.le hab _
  have joint : ((P.map grid).prod T) = G.prod T := physical_grid_tape_eq π₀ hD hm he.1.le hab beq N T
  have hmp : MeasurePreserving sample (P.prod T) (G.prod T) := by
    rw [←joint]
    exact (show MeasurePreserving grid P (P.map grid) from ⟨hg,rfl⟩).prod (MeasurePreserving.id T)
  have badMass : (P.prod T).real (sample ⁻¹' bad) ≤ (G.prod T).real bad := by
    rw [←hmp.map_eq, map_measureReal_apply hmp.measurable hbad]
  exact physical_siteRun_overflow_charge π₀ hD hm h₀ hC he hc hd hδ intr hconf endTime
    tiny confidence A large reserve Dr pad hDr T scal
    (actualSeeded_selector_level clock hf σa σ oracle predict) (sample ⁻¹' bad) upper c5 bp ub db tx tail cal badMass

end SqrtDiffusion.NovemberGridPadding.GaussianSelector
