import SqrtDiffusion.Algorithm.Execution.CoarseJointObservations
import Mathlib.Data.List.Flatten

/-! # Ordered original-slot containment, retaining multiplicities

The right side is counterfactual proof data. Only the left side is observed.
Sublist, rather than set inclusion, prevents coincident numerical values from
collapsing two different original array slots.
-/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram List
variable {ι : Type*} [Fintype ι] {J : ℕ}
local notation "E" => EuclideanSpace ℝ ι
variable (hJ : 2 ≤ J) (s h Cstar : ℝ) (z m : EuclideanSpace ℝ ι) (δ L : ℝ)
variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

def coarsePotentialJointRound (values : CoarseArray J ι)
    (gs : Posterior.HullIndex J → Fin J → E) : List (MomentObservation J ι) :=
  List.ofFn fun l : Fin (2*J^2) => coarseAuxJointObservation s h δ
    (coarseAuxPotentialRecord hJ s h Cstar z m δ values gs score ((coarseAuxOrdinal J).symm l))

def coarsePotentialJointLoop (n : ℕ)
    (gs : Fin n → Posterior.HullIndex J → Fin J → E) (previous : CoarseStored J ι) :
    List (MomentObservation J ι) :=
  (List.ofFn fun i : Fin n => coarsePotentialJointRound hJ s h Cstar z m δ score
    (coarseRoundValues hJ s h z m score (coarseStoredAdvance hJ s h z m score i.val previous))
    (gs i)).flatten

theorem coarseJointRound_sublist (values : CoarseArray J ι)
    (gs : Posterior.HullIndex J → Fin J → E) :
    ((run score (coarseAuxBlockProgram hJ s h Cstar z m δ L values gs)).1.2.map
      (coarseAuxJointObservation s h δ)) <+
        coarsePotentialJointRound hJ s h Cstar z m δ score values gs := by
  rw [run_coarseAuxBlock_prefix]
  simpa only [coarsePotentialJointRound, List.map_ofFn, Function.comp_def] using
    (List.take_sublist (l := List.ofFn fun l : Fin (2*J^2) =>
      coarseAuxPotentialRecord hJ s h Cstar z m δ values gs score ((coarseAuxOrdinal J).symm l))
      (i := (run score (coarseAuxBlockProgram hJ s h Cstar z m δ L values gs)).1.2.length)).map
        (coarseAuxJointObservation s h δ)

theorem coarseJointLoop_sublist (n : ℕ)
    (gs : Fin n → Posterior.HullIndex J → Fin J → E) (previous : CoarseStored J ι) :
    ((run score (coarseLoopProgram hJ s h Cstar z m δ L n gs previous)).1.2.2.flatMap
      (coarseRoundJointObservations s h δ)) <+
        coarsePotentialJointLoop hJ s h Cstar z m δ score n gs previous := by
  induction n generalizing previous with
  | zero => exact List.Sublist.refl []
  | succ n ih =>
    rw [run_coarseLoop_succ]
    dsimp only
    have hb := coarseJointRound_sublist hJ s h Cstar z m δ L score
      (coarseRoundValues hJ s h z m score previous) (gs 0)
    have he : coarsePotentialJointLoop hJ s h Cstar z m δ score (n+1) gs previous =
        coarsePotentialJointRound hJ s h Cstar z m δ score
          (coarseRoundValues hJ s h z m score previous) (gs 0) ++
        coarsePotentialJointLoop hJ s h Cstar z m δ score n (fun i => gs i.succ)
          (some (coarseRoundValues hJ s h z m score previous)) := by
      simp only [coarsePotentialJointLoop, List.ofFn_succ, List.flatten_cons]
      rfl
    rw [he]
    split
    · exact hb.append (ih _ _)
    · simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
        coarseRoundJointObservations] using hb.append (List.nil_sublist _)

omit hJ Cstar m in
theorem coarseJointPrefix_sublist (ell : ℝ) (g0 g1 : Fin J → E) :
    coarsePrefixJointObservations s h δ z
      (run score (coarsePrefixProgram s h z δ L ell J g0 g1)).1 <+
    prefixJointPair s h δ z (Oracle.normalizedField score s z)
      (prefixBaseline score s z δ J g0) (prefixLookahead score s h z δ J g1) := by
  rw [run_coarsePrefixProgram]
  split
  · unfold finishCoarsePrefix
    split
    · dsimp only
      split <;> exact List.Sublist.refl _
    · exact List.Sublist.refl _
  · exact List.Sublist.cons_cons _ (List.nil_sublist _)

omit m in
def coarseOriginalJointSlots (g0 g1 : Fin J → E)
    (gs : Fin J → Posterior.HullIndex J → Fin J → E) : List (MomentObservation J ι) :=
  prefixJointPair s h δ z (Oracle.normalizedField score s z)
    (prefixBaseline score s z δ J g0) (prefixLookahead score s h z δ J g1) ++
  coarsePotentialJointLoop hJ s h Cstar z (Oracle.normalizedField score s z) δ score J gs none

omit m in
theorem coarseJointObservations_sublist (ell : ℝ) (g0 g1 : Fin J → E)
    (gs : Fin J → Posterior.HullIndex J → Fin J → E) :
    coarseJointObservations s h δ z
      (run score (coarsePrecorrectorProgram hJ s h Cstar z δ L ell g0 g1 gs)).1 <+
      coarseOriginalJointSlots hJ s h Cstar z δ score g0 g1 gs := by
  rw [run_coarsePrecorrectorProgram]
  dsimp only
  have hp := coarseJointPrefix_sublist s h z δ L score ell g0 g1
  split
  · unfold coarseJointObservations coarseOriginalJointSlots
    apply hp.append
    rw [run_coarsePrefix_cache]
    exact coarseJointLoop_sublist hJ s h Cstar z _ δ L score J gs none
  · exact hp.append (List.nil_sublist _)

omit L in
theorem coarsePotentialJointLoop_length (n : ℕ)
    (gs : Fin n → Posterior.HullIndex J → Fin J → E) (previous : CoarseStored J ι) :
    (coarsePotentialJointLoop hJ s h Cstar z m δ score n gs previous).length = n*(2*J^2) := by
  simp [coarsePotentialJointLoop, coarsePotentialJointRound, Function.comp_def]

omit m L in
theorem coarseOriginalJointSlots_length (g0 g1 : Fin J → E)
    (gs : Fin J → Posterior.HullIndex J → Fin J → E) :
    (coarseOriginalJointSlots hJ s h Cstar z δ score g0 g1 gs).length = 2+2*J^3 := by
  rw [coarseOriginalJointSlots, List.length_append, coarsePotentialJointLoop_length]
  simp only [prefixJointPair, List.length_cons, List.length_nil]
  ring

end SqrtDiffusion.Algorithm.Execution
