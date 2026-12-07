import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLProgPrefix
import SqrtDiffusion.Tests.ApproxMoment.KLScore

/-! # Individual replicas of the actual reached forward-KL test

The exact counterpart replaces means at the same realized queries and cache.
Earlier returns have no KL replicas. No median premise substitutes for the
individual-replica error event.
-/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram Predictor
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

def storedKLReplica (P : DirApproxParams) (h : ℝ) (z cache : E)
    (c0 : DirApproxV3CovRecord P.Jcov ι) (cs : List (DirApproxV3KLEulerRecord P ι))
    (i : Fin P.Jcov) : ℝ :=
  Tests.approxKLReplica (Real.exp (3*h)) P.a P.J z cache
    (dirApproxV3KLDirection c0 cs i) (dirApproxV3KLPlus c0 cs i) (dirApproxV3KLMinus c0 cs i)

def prefixKLTestReached {P : DirApproxParams} : DirApproxV3KLPrefixResult P ι→Prop
  | .klRejected .. => True
  | .ready .. => True
  | _ => False

def prefixKLReplicaFailure (prior : Measure E) [IsProbabilityMeasure prior]
    (P : DirApproxParams) (s h : ℝ) (z : E) (η : ℝ) : DirApproxV3KLPrefixResult P ι→Prop
  | .klRejected cache c0 cs | .ready cache c0 cs =>
    ∃ i : Fin P.Jcov, η < |storedKLReplica P h z cache c0 cs i-
      Tests.approxKLExactReplica prior s (Real.exp (3*h)) P.a P.J z cache
        (dirApproxV3KLDirection c0 cs i)|
  | _ => False

theorem storedKLReplica_eq_field
    (P : DirApproxParams) (s h : ℝ) (z cache : E) (sd : DirApproxV3KLSeeds P ι)
    (score : ℝ→E→E) (i : Fin P.Jcov) :
    storedKLReplica P h z cache
      (dirApproxV3KLCovRecordOf score s P.a z cache P.Jcov (dirApproxV3KLDirs sd 0))
      (List.ofFn (dirApproxV3KLEulerPotentialRecord P s h z cache sd score)) i=
    Tests.approxKLFieldReplica (Oracle.normalizedField score) s (Real.exp (3*h)) P.a P.J z cache (sd.gauss i) := by
  have hrec : ∀ (j : Fin (P.J + 2)),
      dirApproxV3KLRecordAt (dirApproxV3KLCovRecordOf score s P.a z cache P.Jcov (dirApproxV3KLDirs sd 0))
        (List.ofFn (dirApproxV3KLEulerPotentialRecord P s h z cache sd score)) j =
      some (if j.val = 0 then dirApproxV3KLCovRecordOf score s P.a z cache P.Jcov (dirApproxV3KLDirs sd 0)
            else dirApproxV3KLEulerRecordOf P s h z cache sd score j) := by
    intro j
    unfold dirApproxV3KLRecordAt
    by_cases hj : j.val = 0
    · simp [hj]
    · have hl : j.val - 1 < P.J + 1 := by omega
      have hj' : (⟨j.val - 1, hl⟩ : Fin (P.J + 1)).succ = j := by
        ext; simp; omega
      simp only [hj, ↓reduceIte, List.getElem?_ofFn, hl, dite_true,
        dirApproxV3KLEulerPotentialRecord, hj']
      rfl
  have hP : ∀ i j, dirApproxV3KLPlus
      (dirApproxV3KLCovRecordOf score s P.a z cache P.Jcov (dirApproxV3KLDirs sd 0))
      (List.ofFn (dirApproxV3KLEulerPotentialRecord P s h z cache sd score)) i j =
      Tests.approxKLProbe (Oracle.normalizedField score) s (Real.exp (3 * h)) P.a P.J z cache j (sd.gauss i j) := by
    intro i j
    unfold dirApproxV3KLPlus
    rw [hrec j]
    by_cases hj : j.val = 0
    · have : j = 0 := Fin.ext hj
      subst this
      simp only [Fin.val_zero, ↓reduceIte]
      rw [dirApproxV3KLProbe_zero P s h z cache]
      rfl
    · simp only [hj, ↓reduceIte]
      rfl
  have hM : ∀ i j, dirApproxV3KLMinus
      (dirApproxV3KLCovRecordOf score s P.a z cache P.Jcov (dirApproxV3KLDirs sd 0))
      (List.ofFn (dirApproxV3KLEulerPotentialRecord P s h z cache sd score)) i j =
      Tests.approxKLProbe (Oracle.normalizedField score) s (Real.exp (3 * h)) P.a P.J z cache j (-sd.gauss i j) := by
    intro i j
    unfold dirApproxV3KLMinus
    rw [hrec j]
    by_cases hj : j.val = 0
    · have : j = 0 := Fin.ext hj
      subst this
      simp only [Fin.val_zero, ↓reduceIte]
      rw [dirApproxV3KLProbe_zero P s h z cache]
      rfl
    · simp only [hj, ↓reduceIte]
      rfl
  have hG : ∀ i j, dirApproxV3KLDirection
      (dirApproxV3KLCovRecordOf score s P.a z cache P.Jcov (dirApproxV3KLDirs sd 0))
      (List.ofFn (dirApproxV3KLEulerPotentialRecord P s h z cache sd score)) i j = sd.gauss i j := by
    intro i j
    unfold dirApproxV3KLDirection
    rw [hrec j]
    by_cases hj : j.val = 0
    · have : j = 0 := Fin.ext hj
      subst this
      rfl
    · simp only [hj, ↓reduceIte]
      rfl
  unfold storedKLReplica Tests.approxKLFieldReplica
  have e1 : (dirApproxV3KLDirection
      (dirApproxV3KLCovRecordOf score s P.a z cache P.Jcov (dirApproxV3KLDirs sd 0))
      (List.ofFn (dirApproxV3KLEulerPotentialRecord P s h z cache sd score)) i) = sd.gauss i :=
    funext (hG i)
  have e2 : (dirApproxV3KLPlus
      (dirApproxV3KLCovRecordOf score s P.a z cache P.Jcov (dirApproxV3KLDirs sd 0))
      (List.ofFn (dirApproxV3KLEulerPotentialRecord P s h z cache sd score)) i) =
      fun j => Tests.approxKLProbe (Oracle.normalizedField score) s (Real.exp (3 * h)) P.a P.J z cache j
        (sd.gauss i j) := funext (hP i)
  have e3 : (dirApproxV3KLMinus
      (dirApproxV3KLCovRecordOf score s P.a z cache P.Jcov (dirApproxV3KLDirs sd 0))
      (List.ofFn (dirApproxV3KLEulerPotentialRecord P s h z cache sd score)) i) =
      fun j => Tests.approxKLProbe (Oracle.normalizedField score) s (Real.exp (3 * h)) P.a P.J z cache j
        (-sd.gauss i j) := funext (hM i)
  rw [e1, e2, e3]

theorem prefixKLReplicaFailure_run_iff
    (prior : Measure E) [IsProbabilityMeasure prior]
    (P : DirApproxParams) (s h : ℝ) (z : E) (sd : DirApproxV3KLSeeds P ι)
    (score : ℝ→E→E) (ha : 0<P.a) (η : ℝ) :
    prefixKLReplicaFailure prior P s h z η (run score (dirApproxV3KLPrefixProgram P s h z sd)).1↔
      prefixKLTestReached (run score (dirApproxV3KLPrefixProgram P s h z sd)).1 ∧
      ∃ i : Fin P.Jcov, η < |Tests.approxKLFieldReplica (Oracle.normalizedField score)
        s (Real.exp (3*h)) P.a P.J z (Oracle.normalizedField score s z) (sd.gauss i)-
        Tests.approxKLExactReplica prior s (Real.exp (3*h)) P.a P.J z
          (Oracle.normalizedField score s z) (sd.gauss i)| := by
  have hGcomplete (cache : E) (i : Fin P.Jcov) :
      dirApproxV3KLDirection
        (dirApproxV3KLCovRecordOf score s P.a z cache P.Jcov (dirApproxV3KLDirs sd 0))
        (List.ofFn (dirApproxV3KLEulerPotentialRecord P s h z cache sd score)) i=sd.gauss i := by
    have hrec : ∀ (j : Fin (P.J + 2)),
        dirApproxV3KLRecordAt (dirApproxV3KLCovRecordOf score s P.a z cache P.Jcov (dirApproxV3KLDirs sd 0))
          (List.ofFn (dirApproxV3KLEulerPotentialRecord P s h z cache sd score)) j =
        some (if j.val = 0 then dirApproxV3KLCovRecordOf score s P.a z cache P.Jcov (dirApproxV3KLDirs sd 0)
              else dirApproxV3KLEulerRecordOf P s h z cache sd score j) := by
      intro j
      unfold dirApproxV3KLRecordAt
      by_cases hj : j.val = 0
      · simp [hj]
      · have hl : j.val - 1 < P.J + 1 := by omega
        have hj' : (⟨j.val - 1, hl⟩ : Fin (P.J + 1)).succ = j := by
          ext; simp; omega
        simp only [hj, ↓reduceIte, List.getElem?_ofFn, hl, dite_true,
          dirApproxV3KLEulerPotentialRecord, hj']
        rfl
    have hG : ∀ i j, dirApproxV3KLDirection
        (dirApproxV3KLCovRecordOf score s P.a z cache P.Jcov (dirApproxV3KLDirs sd 0))
        (List.ofFn (dirApproxV3KLEulerPotentialRecord P s h z cache sd score)) i j = sd.gauss i j := by
      intro i j
      unfold dirApproxV3KLDirection
      rw [hrec j]
      by_cases hj : j.val = 0
      · have : j = 0 := Fin.ext hj
        subst this
        rfl
      · simp only [hj, ↓reduceIte]
        rfl
    exact funext (hG i)
  rw [run_dirApproxV3KLPrefixProgram P s h z sd score ha]
  generalize hp : dirApproxV3KLPrefixPotential P s h z sd score=pr
  cases pr with
  | startRejected cache c0 => simp [prefixKLReplicaFailure,prefixKLTestReached]
  | eulerRejected cache c0 cs => simp [prefixKLReplicaFailure,prefixKLTestReached]
  | klRejected cache c0 cs =>
    have hdata := dirApproxV3KLPrefixPotential_klRejected P s h z sd score ha cache c0 cs hp
    rcases hdata with ⟨hc,hc0,hcs,_⟩
    simp only [prefixKLReplicaFailure,prefixKLTestReached,true_and]
    rw [hc0,hcs]
    simp only [storedKLReplica_eq_field,hGcomplete,hc]
  | ready cache c0 cs =>
    have hdata := dirApproxV3KLPrefixPotential_ready P s h z sd score ha cache c0 cs hp
    rcases hdata with ⟨hc,hc0,hcs,_⟩
    simp only [prefixKLReplicaFailure,prefixKLTestReached,true_and]
    rw [hc0,hcs]
    simp only [storedKLReplica_eq_field,hGcomplete,hc]

theorem prefixKLReplicaFailure_run_errorAt_iff
    (prior : Measure E) [IsProbabilityMeasure prior]
    (P : DirApproxParams) (s h : ℝ) (z : E) (sd : DirApproxV3KLSeeds P ι)
    (score : ℝ→E→E) (ha : 0<P.a) (η : ℝ) :
    prefixKLReplicaFailure prior P s h z η (run score (dirApproxV3KLPrefixProgram P s h z sd)).1↔
      prefixKLTestReached (run score (dirApproxV3KLPrefixProgram P s h z sd)).1 ∧
      ∃ i : Fin P.Jcov, η < |Tests.klReplicaErrorAt prior (Oracle.normalizedField score)
        s (Real.exp (3*h)) P.a P.J P.Jcov (fun x : E => x)
        (fun x => Oracle.normalizedField score s x) i (z,sd.gauss)| := by
  simpa only [Tests.klReplicaErrorAt] using prefixKLReplicaFailure_run_iff prior P s h z sd score ha η

end SqrtDiffusion.Algorithm.Execution
