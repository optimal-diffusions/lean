import SqrtDiffusion.November.PersistenceHistoryOccupation
import SqrtDiffusion.November.PersistenceEulerLimit

open MeasureTheory ProbabilityTheory Real Set Function
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "Hist" => WindowHistory E
local notation "G" n => windowHistoryReference ι n

def persistenceRecenter (v : (j : ℕ) → Hist j → E) : (n : ℕ) → Hist n → Hist n
  | 0,w => w
  | j+1,w =>
    let x := persistenceRecenter v j w.1
    (x,w.2+v j x)

theorem measurable_persistenceRecenter (v : (j : ℕ) → Hist j → E) (mv : ∀ j,Measurable (v j)) (n : ℕ) :
    Measurable (persistenceRecenter v n) := by
  induction n with
  | zero => exact measurable_id
  | succ j ih =>
    exact (ih.comp measurable_fst).prodMk (measurable_snd.add ((mv j).comp (ih.comp measurable_fst)))

theorem persistenceRecenter_law (v : (j : ℕ) → Hist j → E) (mv : ∀ j,Measurable (v j)) (n : ℕ) :
    (G n).map (persistenceRecenter v n)=windowHistoryShifted v n := by
  induction n with
  | zero => exact Measure.map_id
  | succ j ih =>
    let F := persistenceRecenter v j
    let S := fun x : Hist j × E => (x.1,x.2+v j x.1)
    have mF := measurable_persistenceRecenter v mv j
    have mS : Measurable S := measurable_fst.prodMk (measurable_snd.add ((mv j).comp measurable_fst))
    change ((G j).prod (stdGaussian E)).map (S ∘ Prod.map F id) = ((windowHistoryShifted v j).prod (stdGaussian E)).map S
    rw [←Measure.map_map mS (mF.prodMap measurable_id),←Measure.map_prod_map _ _ mF measurable_id,Measure.map_id,ih]

def persistenceEulerState (b : ℝ → E → E) (t : ℕ → ℝ) (d c : ℝ) (z : E) : (j : ℕ) → Hist j → E
  | 0,_ => z
  | j+1,w =>
    let x := persistenceEulerState b t d c z j w.1
    x+c • w.2+d • b (t j) x

theorem measurable_persistenceEulerState (b : ℝ → E → E) (mb : ∀ t,Measurable (b t)) (t : ℕ → ℝ)
    (d c : ℝ) (z : E) (j : ℕ) : Measurable (persistenceEulerState b t d c z j) := by
  induction j with
  | zero => exact measurable_const
  | succ j ih =>
    exact ((ih.comp measurable_fst).add (measurable_snd.const_smul c)).add (((mb _).comp (ih.comp measurable_fst)).const_smul d)

def persistenceEulerShift (a b : ℝ → E → E) (t : ℕ → ℝ) (d c : ℝ) (z : E) (j : ℕ) (w : Hist j) :=
  let x := persistenceEulerState b t d c z j w
  (d/c) • (a (t j) x-b (t j) x)

omit [Fintype ι] in
theorem persistenceEulerState_recenter (a b : ℝ → E → E) (t : ℕ → ℝ) (d c : ℝ) (hc : c≠0)
    (z : E) (j : ℕ) (w : Hist j) :
    persistenceEulerState b t d c z j (persistenceRecenter (persistenceEulerShift a b t d c z) j w)=
    persistenceEulerState a t d c z j w := by
  induction j with
  | zero => rfl
  | succ j ih =>
    dsimp only [persistenceEulerState,persistenceRecenter,persistenceEulerShift]
    rw [ih,smul_add,smul_smul,show c*(d/c)=d by field_simp,smul_sub]
    abel

theorem persistenceEuler_history_event (a b : ℝ → E → E) (ma : ∀ t,Measurable (a t)) (mb : ∀ t,Measurable (b t))
    (t : ℕ → ℝ) (d c : ℝ) (hc : c≠0) (z : E) (n : ℕ) (A : Set E) (mA : MeasurableSet A) :
    let X := persistenceEulerState a t d c z
    let Y := persistenceEulerState b t d c z
    let v := persistenceEulerShift a b t d c z
    (G n).real ((X n) ⁻¹' A)≤2*(G n).real ((Y n) ⁻¹' A)+8*∑ j∈Finset.range n,∫ x,persistenceCellCost (v j x) ∂G j := by
  intro X Y v
  have mv j : Measurable (v j) :=
    (((ma (t j)).comp (measurable_persistenceEulerState b mb t d c z j)).sub
     ((mb (t j)).comp (measurable_persistenceEulerState b mb t d c z j))).const_smul (d/c)
  let := windowHistoryShifted_prob v mv n
  have e := measureReal_le_two_mul_add_two_mul_squaredHellinger (G n) (windowHistoryShifted v n) ((Y n) ⁻¹' A)
  rw [squaredHellinger_comm] at e
  have ch := persistenceHistory_hellinger_chain v mv n
  have law := persistenceRecenter_law v mv n
  have m := measurable_persistenceRecenter v mv n
  have my := measurable_persistenceEulerState b mb t d c z n
  have eq : (windowHistoryShifted v n).real (Y n ⁻¹' A)=(G n).real (X n ⁻¹' A) := by
    rw [←law,Measure.real,Measure.map_apply m (my mA)]
    congr 2
    ext w
    change Y n (persistenceRecenter v n w)∈A ↔ X n w∈A
    rw [show Y n (persistenceRecenter v n w)=X n w from persistenceEulerState_recenter a b t d c hc z n w]
  rw [eq] at e
  linarith

end SqrtDiffusion.November
