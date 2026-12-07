import SqrtDiffusion.Algorithm.NovemberCappedRejectionForwardKLTape

/-! The actual paid attempt loop, on its finite iid product, equals the
geometric finite-rejection kernel. Equality of a single accepted submeasure
therefore propagates to every finite attempt cap, including zero. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Algorithm.Execution
open scoped ENNReal NNReal
set_option synthInstance.maxSize 1024
set_option maxRecDepth 4000
namespace SqrtDiffusion.Simulation
variable {Ω Y E : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace E]

def packFiniteAttemptArray : (R : ℕ) → (Fin R → Ω) → AttemptArray Ω R
  | 0,_ => PUnit.unit
  | R+1,w => (w 0,packFiniteAttemptArray R (fun i => w i.succ))

theorem measurable_packFiniteAttemptArray (R : ℕ) :
    Measurable (packFiniteAttemptArray (Ω:=Ω) R) := by
  induction R with
  | zero => exact measurable_const
  | succ R ih =>
    exact (measurable_pi_apply 0).prodMk (ih.comp (Measurable.of_eval fun i => measurable_pi_apply i.succ))

theorem pi_map_packFiniteAttemptArray (μ : Measure Ω) [IsProbabilityMeasure μ] (R : ℕ) :
    (Measure.pi (fun _ : Fin R => μ)).map (packFiniteAttemptArray R) = attemptArrayLaw μ R := by
  induction R with
  | zero =>
    change (Measure.pi (fun _ : Fin 0 => μ)).map (fun _ => PUnit.unit) = _
    rw [Measure.map_const,measure_univ,one_smul]; rfl
  | succ R ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (R+1) => Ω) 0
    let f : Ω × (Fin R → Ω) → Ω × AttemptArray Ω R := Prod.map id (packFiniteAttemptArray R)
    have hf : Measurable f := measurable_id.prodMap (measurable_packFiniteAttemptArray R)
    have he : (Measure.pi (fun _ : Fin (R+1) => μ)).map e =
      μ.prod (Measure.pi (fun _ : Fin R => μ)) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (R+1) => μ) 0).map_eq
    calc
      _ = ((Measure.pi (fun _ : Fin (R+1) => μ)).map e).map f := by rw [Measure.map_map hf e.measurable]; rfl
      _ = (μ.prod (Measure.pi (fun _ : Fin R => μ))).map (Prod.map id (packFiniteAttemptArray R)) := by rw [he]
      _ = (μ.map id).prod ((Measure.pi (fun _ : Fin R => μ)).map (packFiniteAttemptArray R)) :=
        (Measure.map_prod_map μ _ measurable_id (measurable_packFiniteAttemptArray R)).symm
      _ = _ := by rw [Measure.map_id, ih]; rfl

theorem outputLaw_congr_singleAccepted (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure Y) [IsProbabilityMeasure ν] (a : Ω → Bool) (b : Y → Bool)
    (f : Ω → E) (g : Y → E) (x : E) (R : ℕ)
    (ha : Measurable a) (hb : Measurable b) (hf : Measurable f) (hg : Measurable g)
    (h : singleAccepted μ a f = singleAccepted ν b g) :
    outputLaw μ a f x R = outputLaw ν b g x R := by
  have hmass := congrArg (fun m : Measure E => m univ) h
  rw [singleAccepted_univ μ a f hf,singleAccepted_univ ν b g hg] at hmass
  have hq : μ (rejectionEvent a) = ν (rejectionEvent b) := by
    rw [rejection_eq_one_sub μ a ha, rejection_eq_one_sub ν b hb,hmass]
  rw [outputLaw_eq μ a f x ha hf R,outputLaw_eq ν b g x hb hg R,hq,h]

end SqrtDiffusion.Simulation
namespace SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
open SqrtDiffusion.Simulation ScoreProgram
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

def paidFiniteCandidate {n : ℕ} (τ : ℝ) (g : V) (w : AttemptTape d n) : V :=
  g + Real.sqrt τ • w.1

def paidFiniteAccept {n : ℕ} (B u τ : ℝ) (score : ℝ → V → V)
    (g D : V) (w : AttemptTape d n) : Bool :=
  if w.2.1 ≤ n then (if w.2.2.2 ≤ (ScoreProgram.run score (factorProduct B u τ g
    (paidFiniteCandidate τ g w) D ((packAttempt w).factors.take w.2.1))).1 then true else false) else false

theorem measurable_paidFiniteCandidate {n : ℕ} (τ : ℝ) (g : V) :
    Measurable (paidFiniteCandidate (n:=n) τ g) :=
  measurable_const.add ((measurable_const_smul _).comp measurable_fst)

theorem measurable_paidFiniteAccept {n : ℕ} (B u τ : ℝ) (score : ℝ → V → V)
    (hs : Measurable (Function.uncurry score)) (g D : V) :
    Measurable (paidFiniteAccept (n:=n) B u τ score g D) := by
  let raw := List.ofFn (fun i : Fin n => fun v : AttemptTape d n => v.2.2.1 i)
  have hraw j (f : AttemptTape d n → FactorTape d) (hf : f ∈ raw.take j) : Measurable f := by
    have hh := List.mem_of_mem_take hf
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hh
    exact (measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  let prob := fun j (v : AttemptTape d n) => (ScoreProgram.run score (factorProduct B u τ g
    (paidFiniteCandidate τ g v) D ((raw.take j).map (fun w => packFactor (w v))))).1
  have hprob (j : ℕ) : Measurable (prob j) :=
    measurable_factor_product_run B u τ score hs (fun _ => g) (paidFiniteCandidate τ g) (fun _ => D)
      measurable_const (measurable_paidFiniteCandidate τ g) measurable_const (raw.take j) (hraw j)
  have hJ : Measurable (fun v : AttemptTape d n => v.2.1) := measurable_fst.comp measurable_snd
  have hcoin : Measurable (fun v : AttemptTape d n => v.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hall := measurable_family_nat (fun v : AttemptTape d n => v.2.1) prob hJ hprob
  have hc : MeasurableSet {v : AttemptTape d n | v.2.1 ≤ n} :=
    (Set.to_countable {j : ℕ | j ≤ n}).measurableSet.preimage hJ
  have hgate : Measurable (fun v : AttemptTape d n =>
      if v.2.2.2 ≤ prob v.2.1 v then true else false) :=
    Measurable.ite (measurableSet_le hcoin hall) measurable_const measurable_const
  have hm : Measurable (fun v : AttemptTape d n =>
      if v.2.1 ≤ n then (if v.2.2.2 ≤ prob v.2.1 v then true else false) else false) :=
    Measurable.ite hc hgate measurable_const
  convert hm using 1
  funext w
  simp only [paidFiniteAccept,packAttempt,prob,raw,List.map_take,List.map_ofFn,Function.comp_def]
  split_ifs <;> first | rfl | apply ite_eq_left; assumption | apply ite_eq_right; assumption

theorem attempts_run_pack_eq (B u τ : ℝ) (score : ℝ → V → V) (g D x : V) {n : ℕ}
    (R : ℕ) (w : Fin R → AttemptTape d n) :
    (ScoreProgram.run score (attempts B u τ n g D x (List.ofFn (fun i => packAttempt (w i))))).1 =
    runOutput (paidFiniteAccept B u τ score g D) (paidFiniteCandidate τ g) x R (packFiniteAttemptArray R w) := by
  induction R with
  | zero => rfl
  | succ R ih =>
    rw [List.ofFn_succ,attempts,runOutput,packFiniteAttemptArray]
    simp only [and_self,paidFiniteAccept,packAttempt,List.length_ofFn,paidFiniteCandidate]
    by_cases hj : (w 0).2.1 ≤ n
    · simp only [hj,ite_true,ScoreProgram.run_bind]
      by_cases hc : (w 0).2.2.2 ≤ (ScoreProgram.run score (factorProduct B u τ g
        (g+Real.sqrt τ • (w 0).1) D (List.take (w 0).2.1 (List.ofFn fun i => packFactor ((w 0).2.2.1 i))))).1
      · simp only [hc,ite_true,ScoreProgram.run]
      · simp only [hc,ite_false,Bool.false_eq_true]
        simpa only [packAttempt,paidFiniteCandidate] using ih (fun i => w i.succ)
    · simp only [hj,ite_false,Bool.false_eq_true]
      simpa only [packAttempt,paidFiniteCandidate] using ih (fun i => w i.succ)

theorem rowProgram_pi_law {R n : ℕ} (B : ℝ≥0) (t : ℝ × ℝ) (score : ℝ → V → V)
    (hs : Measurable (Function.uncurry score)) (y : V) :
    let raw := score (Oracle.noiseVariance t.1) y
    let g := y+(Oracle.noiseVariance t.1-Oracle.noiseVariance t.2) • raw
    let D := y+Oracle.noiseVariance t.1 • raw
    let τ := pairVariance t.1 t.2
    (Measure.pi (fun _ : Fin R => attemptLaw d n B)).map (paidFiniteRowValue B score t y) =
      outputLaw (attemptLaw d n B) (paidFiniteAccept B t.2 τ score g D)
        (paidFiniteCandidate τ g) y R := by
  intro raw g D τ
  let acc := paidFiniteAccept (n:=n) (B:ℝ) t.2 τ score g D
  let prop := paidFiniteCandidate (n:=n) τ g
  have he (w : Fin R → AttemptTape d n) :
      paidFiniteRowValue B score t y w = runOutput acc prop y R (packFiniteAttemptArray R w) := by
    simpa only [paidFiniteRowValue,rowProgram,ScoreProgram.run,physicalQuery_point,
      show (physicalQuery t.1 y).variance = Oracle.noiseVariance t.1 by rfl,acc,prop,raw,g,D,τ] using
      attempts_run_pack_eq B t.2 τ score g D y R w
  rw [show paidFiniteRowValue B score t y = (runOutput acc prop y R) ∘ packFiniteAttemptArray R
    from funext he, ←Measure.map_map (measurable_runOutput acc prop y
      (measurable_paidFiniteAccept B t.2 τ score hs g D) (measurable_paidFiniteCandidate τ g) R)
      (measurable_packFiniteAttemptArray R), pi_map_packFiniteAttemptArray]
  rfl

end SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
