import DiffusionLower.Companion.ProgramMeasurability
import SqrtDiffusion.Published20261204.UncutCCDRChain

/-! Arbitrary raw-prefix measurability of the literal uncapped CCDR backup.
Both the Poisson count and the score-blind first marked attempt are retained. -/
noncomputable section
open MeasureTheory ProbabilityTheory Function Set
open SqrtDiffusion.Algorithm.Execution ScoreProgram
open SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
open SqrtDiffusion.Simulation SqrtDiffusion.Simulation.CCDR SqrtDiffusion.Simulation.UnboundedAttempts
namespace SqrtDiffusion.CurrentMatching
open DiffusionLower.Companion
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
local notation "V" => EuclideanSpace ℝ (Fin d)
set_option synthInstance.maxSize 2048
set_option maxRecDepth 4000

theorem factorProgram_family (B u τ : ℝ) (g x D : Ω → V) (w : Ω → FactorTape d)
    (hg : Measurable g) (hx : Measurable x) (hD : Measurable D) (hw : Measurable w) :
    ProgramMeasurability.FamilyMeasurable
      (fun v => factorProgram B u τ (g v) (x v) (D v) (packFactor (w v))) 0 := by
  have ha : Continuous a := by unfold a; fun_prop
  have hb : Continuous b := by unfold b; fun_prop
  have hda : Continuous adot := by unfold adot; fun_prop
  have hdb : Continuous bdot := by unfold bdot; fun_prop
  let zz := fun v => Real.sqrt (τ/2) • (w v).2.1
  let anc := fun v => g v+Real.sqrt (τ/2) • (w v).2.2
  let p := fun v => a (w v).1 • x v+(1-a (w v).1) • anc v+b (w v).1 • zz v
  let vel := fun v => adot (w v).1 • (x v-anc v)+bdot (w v).1 • zz v
  have hz : Measurable zz := (measurable_const_smul _).comp hw.snd.fst
  have han : Measurable anc := hg.add ((measurable_const_smul _).comp hw.snd.snd)
  have hp : Measurable p :=
    (((ha.measurable.comp hw.fst).smul hx).add
      ((measurable_const.sub (ha.measurable.comp hw.fst)).smul han)).add
      ((hb.measurable.comp hw.fst).smul hz)
  have hv : Measurable vel :=
    ((hda.measurable.comp hw.fst).smul (hx.sub han)).add ((hdb.measurable.comp hw.fst).smul hz)
  let R := fun v : Ω × V =>
    (B+max (-B) (min B ((Oracle.noiseVariance u)⁻¹ *
      inner ℝ (vel v.1) (p v.1+Oracle.noiseVariance u • v.2-D v.1))))/(2*B)
  have hR : Measurable R := by dsimp only [R]; fun_prop
  have hq : Measurable (fun v : Ω => ((physicalQuery u (p v)).variance,(physicalQuery u (p v)).physicalPoint)) := by
    simp only [physicalQuery_point]
    change Measurable (fun v : Ω => (Oracle.noiseVariance u,p v))
    exact measurable_const.prodMk hp
  exact ProgramMeasurability.call 0 (fun v => physicalQuery u (p v))
    (fun v : Ω × V => .done (R v)) hq (ProgramMeasurability.done 0 hR)

theorem factorProduct_family (B u τ : ℝ) (g x D : Ω → V)
    (hg : Measurable g) (hx : Measurable x) (hD : Measurable D)
    (ws : List (Ω → FactorTape d)) (hw : ∀ w ∈ ws, Measurable w) :
    ProgramMeasurability.FamilyMeasurable
      (fun v => factorProduct B u τ (g v) (x v) (D v) (ws.map (fun w => packFactor (w v)))) 0 := by
  induction ws with
  | nil => exact ProgramMeasurability.done 0 measurable_const
  | cons w ws ih =>
    have hhead := factorProgram_family B u τ g x D w hg hx hD (hw w (by simp))
    have htail := ih (fun y hy => hw y (by simp only [List.mem_cons]; exact Or.inr hy))
    simp only [List.map_cons,factorProduct]
    refine ProgramMeasurability.bind
      (fun v => factorProgram B u τ (g v) (x v) (D v) (packFactor (w v)))
      (fun v : Ω × ℝ => (factorProduct B u τ (g v.1) (x v.1) (D v.1)
        (ws.map (fun w => packFactor (w v.1)))).bind (fun y => .done (v.2*y))) 0 0 hhead ?_
    refine ProgramMeasurability.bind
      (fun v : Ω × ℝ => factorProduct B u τ (g v.1) (x v.1) (D v.1)
        (ws.map (fun w => packFactor (w v.1))))
      (fun v : (Ω × ℝ) × ℝ => .done (v.1.2*v.2)) 0 0 (htail.precomp measurable_fst) ?_
    exact ProgramMeasurability.done 0 (measurable_fst.snd.mul measurable_snd)

theorem factorProduct_ofFn_family (B u τ : ℝ) (g x D : Ω → V)
    (hg : Measurable g) (hx : Measurable x) (hD : Measurable D)
    (n : ℕ) (w : Ω → Fin n → FactorTape d) (hw : Measurable w) :
    ProgramMeasurability.FamilyMeasurable
      (fun v => factorProduct B u τ (g v) (x v) (D v)
        (List.ofFn (fun i => packFactor (w v i)))) 0 := by
  have h := factorProduct_family B u τ g x D hg hx hD
    (List.ofFn (fun i : Fin n => fun v => w v i)) (fun q hq => by
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
      exact (measurable_pi_apply i).comp hw)
  simpa only [List.map_ofFn,Function.comp_def] using h

theorem uncutAttempts_family (u τ : ℝ) (g D safe : Ω → V) (w : Ω → UncutRowTape d)
    (hg : Measurable g) (hD : Measurable D) (hsafe : Measurable safe) (hw : Measurable w) (m : ℕ) :
    ProgramMeasurability.FamilyMeasurable
      (fun v => uncutAttempts u τ (g v) (D v) (safe v) m (w v)) 0 := by
  induction m generalizing Ω with
  | zero => exact ProgramMeasurability.done 0 hsafe
  | succ m ih =>
    have hw₀ : Measurable (fun v => w v 0) := (measurable_pi_apply 0).comp hw
    let X := fun v => uncutCandidate τ (g v) (w v 0)
    have hX : Measurable X := hg.add ((measurable_const_smul _).comp hw₀.fst)
    have hfactor (n : ℕ) : ProgramMeasurability.FamilyMeasurable
        (fun v => factorProduct 1 u τ (g v) (X v) (D v)
          (List.ofFn (fun i : Fin n => packFactor ((w v 0).2.2.1 i)))) 0 := by
      apply factorProduct_ofFn_family 1 u τ g X D hg hX hD n
      exact Measurable.of_eval fun i => (measurable_pi_apply i.val).comp hw₀.snd.snd.fst
    have hselected := ProgramMeasurability.select
      (fun n v => factorProduct 1 u τ (g v) (X v) (D v)
        (List.ofFn (fun i : Fin n => packFactor ((w v 0).2.2.1 i)))) 0 hfactor
      (fun v => (w v 0).2.1) hw₀.snd.fst
    change ProgramMeasurability.FamilyMeasurable
      (fun v => (factorProduct 1 u τ (g v) (X v) (D v)
        (List.ofFn (fun i : Fin (w v 0).2.1 => packFactor ((w v 0).2.2.1 i)))).bind
          (fun p => if (w v 0).2.2.2 ≤ p then .done (X v)
            else uncutAttempts u τ (g v) (D v) (safe v) m (fun j => w v (j+1)))) 0
    refine ProgramMeasurability.bind
      (fun v => factorProduct 1 u τ (g v) (X v) (D v)
        (List.ofFn (fun i : Fin (w v 0).2.1 => packFactor ((w v 0).2.2.1 i))))
      (fun v : Ω × ℝ => if (w v.1 0).2.2.2 ≤ v.2 then .done (X v.1)
        else uncutAttempts u τ (g v.1) (D v.1) (safe v.1) m (fun j => w v.1 (j+1))) 0 0 hselected ?_
    refine ProgramMeasurability.ite 0
      (measurableSet_le (hw₀.snd.snd.snd.comp measurable_fst) measurable_snd) ?_ ?_
    · exact ProgramMeasurability.done 0 (hX.comp measurable_fst)
    · apply ih (g:=fun v : Ω × ℝ => g v.1) (D:=fun v => D v.1) (safe:=fun v => safe v.1)
        (w:=fun v j => w v.1 (j+1)) (hg.comp measurable_fst) (hD.comp measurable_fst)
        (hsafe.comp measurable_fst)
      exact Measurable.of_eval fun j => (measurable_pi_apply (j+1)).comp (hw.comp measurable_fst)

theorem uncutRowProgram_family (uHot uCool : ℝ) (y : Ω → V) (w : Ω → UncutRowTape d)
    (hy : Measurable y) (hw : Measurable w) :
    ProgramMeasurability.FamilyMeasurable (fun v => uncutRowProgram uHot uCool (y v) (w v)) 0 := by
  let g := fun v : Ω × V => y v.1+(Oracle.noiseVariance uHot-Oracle.noiseVariance uCool) • v.2
  let D := fun v : Ω × V => y v.1+Oracle.noiseVariance uHot • v.2
  have hg : Measurable g := (hy.comp measurable_fst).add ((measurable_const_smul _).comp measurable_snd)
  have hD : Measurable D := (hy.comp measurable_fst).add ((measurable_const_smul _).comp measurable_snd)
  have hs : Measurable (fun v : Ω × V => y v.1) := hy.comp measurable_fst
  have ht : Measurable (fun v : Ω × V => w v.1) := hw.comp measurable_fst
  have hnext := ProgramMeasurability.select
    (fun m v => uncutAttempts uCool (pairVariance uHot uCool) (g v) (D v) (y v.1) m (w v.1)) 0
    (fun m => uncutAttempts_family _ _ _ _ _ _ hg hD hs ht m)
    (fun v => prefixLength (forceMark d) (w v.1))
    ((prefixLength_measurable (forceMark_measurable d)).comp ht)
  have hq : Measurable (fun v : Ω => ((physicalQuery uHot (y v)).variance,(physicalQuery uHot (y v)).physicalPoint)) := by
    simp only [physicalQuery_point]
    change Measurable (fun v : Ω => (Oracle.noiseVariance uHot,y v))
    exact measurable_const.prodMk hy
  exact ProgramMeasurability.call 0 (fun v => physicalQuery uHot (y v))
    (fun v : Ω × V => uncutAttempts uCool (pairVariance uHot uCool) (g v) (D v) (y v.1)
      (prefixLength (forceMark d) (w v.1)) (w v.1)) hq hnext

theorem trueUncutRows_family (clock : ℕ → ℝ × ℝ) (n j : ℕ) (y : Ω → V)
    (w : Ω → Fin n → UncutRowTape d) (hy : Measurable y) (hw : Measurable w) :
    ProgramMeasurability.FamilyMeasurable (fun v => trueUncutRows clock n j (y v) (w v)) 0 := by
  induction n generalizing Ω j with
  | zero => exact ProgramMeasurability.done 0 hy
  | succ n ih =>
    simp only [trueUncutRows]
    refine ProgramMeasurability.bind
      (fun v => uncutRowProgram (clock j).1 (clock j).2 (y v) (w v 0))
      (fun v : Ω × V => trueUncutRows clock n (j+1) v.2 (fun i => w v.1 i.succ)) 0 0
      (uncutRowProgram_family (clock j).1 (clock j).2 y
        (fun v => w v 0) hy ((measurable_pi_apply 0).comp hw)) ?_
    apply ih (j:=j+1) (y:=fun v : Ω × V => v.2) (w:=fun v i => w v.1 i.succ) measurable_snd
    exact Measurable.of_eval fun i => (measurable_pi_apply i.succ).comp (hw.comp measurable_fst)

theorem trueUncutCountedSampler_family (d k : ℕ) (uInit : ℝ) (clock : ℕ → ℝ × ℝ) :
    let S := trueUncutCountedSampler d k uInit clock
    letI := S.tapeMeasurable
    ProgramMeasurability.FamilyMeasurable S.program 0 := by
  change ProgramMeasurability.FamilyMeasurable
    (fun w : TrueUncutTape d k => trueUncutRows clock k 0 (Oracle.noiseScale uInit • w.1) w.2) 0
  exact trueUncutRows_family clock k 0 _ _
    ((measurable_const_smul _).comp measurable_fst) measurable_snd

end SqrtDiffusion.CurrentMatching
