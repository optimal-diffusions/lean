import SqrtDiffusion.November.PhysicalStepOccupation

/-! Every permitted partition is realized by an artificial estimate stream.
This is a deterministic proof device; no estimator-generated-partition premise
is imposed on the source counting theorem. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open SqrtDiffusion.Algorithm.UniformDyadicSelector SqrtDiffusion.November

/-- A contiguous permitted partition of the actual integer grid. The terminal
site is N; every nonterminal step is aligned, permitted and advances exactly. -/
structure PermittedPartition (N J K : ℕ) where
  start : ℕ → ℕ
  level : ℕ → ℕ
  first : start 0=0
  last : start K=N
  allowed : ∀ k<K,Allowed N J (start k) (level k)
  next : ∀ k<K,start (k+1)=start k+cells (level k)

/-- A reciprocal estimate forces precisely the prescribed level, including
level zero, regardless of the number of larger permitted levels. -/
theorem chooseLevel_reciprocal {N J i j : ℕ} (hi : i<N) {hf σ : ℝ}
    (hh : 0<hf) (hσ : 0<σ) (hj : Allowed N J i j) :
    chooseLevel J i hi hf σ (σ/step hf j)=j := by
  let chosen:=chooseLevel J i hi hf σ (σ/step hf j)
  have hjp := step_pos hh j
  have he : step hf j*(σ/step hf j)=σ := by field_simp
  have hlo : j≤chosen := le_chooseLevel hi hj (Or.inr he.le)
  have hmono : StrictMono (step hf) := strictMono_nat_of_lt_succ fun k => by
    rw [step_succ]; linarith only [step_pos hh k]
  have hhi : chosen≤j := by
    by_cases hz : chosen=0
    · omega
    · have hp := (chooseLevel_valid (J := J) hi hf σ (σ/step hf j)).2.resolve_left hz
      have hr : 0<σ/step hf j := div_pos hσ hjp
      have hs : step hf chosen≤step hf j := le_of_mul_le_mul_right (hp.trans_eq he.symm) hr
      exact hmono.le_iff_le.mp hs
  exact le_antisymm hhi hlo

namespace PermittedPartition
variable {N J K : ℕ} (P : PermittedPartition N J K)

theorem before {k : ℕ} (hk : k<K) : P.start k<N := by
  have ha := (P.allowed k hk).2.2
  have hp := cells_pos (P.level k)
  omega

def estimates (hf σ : ℝ) (k : ℕ) : ℝ := if k<K then σ/step hf (P.level k) else 0

theorem estimates_of_lt (hf σ : ℝ) {k : ℕ} (hk : k<K) :
    P.estimates hf σ k=σ/step hf (P.level k) := by simp only [estimates,ite_eq_left hk]

theorem run_eq {hf σ : ℝ} (hh : 0<hf) (hσ : 0<σ) (k : ℕ) (hk : k≤K) :
    run N J hf σ (P.estimates hf σ) k=P.start k := by
  induction k with
  | zero => exact P.first.symm
  | succ k ih =>
    have hlt : k<K := by omega
    rw [run,ih (by omega),nextIndex,dite_eq_left (P.before hlt),P.estimates_of_lt hf σ hlt,
      chooseLevel_reciprocal (P.before hlt) hh hσ (P.allowed k hlt)]
    exact (P.next k hlt).symm

theorem fullVisits_eq {hf σ : ℝ} (hh : 0<hf) (hσ : 0<σ) :
    fullVisits N J hf σ (P.estimates hf σ)=K := by
  have hrun : run N J hf σ (P.estimates hf σ) K=N := (P.run_eq hh hσ K le_rfl).trans P.last
  have hle : fullVisits N J hf σ (P.estimates hf σ)≤K := Nat.find_min' _ hrun
  have hn : ¬fullVisits N J hf σ (P.estimates hf σ)<K := by
    intro hlt
    have hb := P.before hlt
    rw [← P.run_eq hh hσ _ hle,run_fullVisits] at hb
    exact (lt_irrefl N) hb
  omega

theorem runLevel_eq {hf σ : ℝ} (hh : 0<hf) (hσ : 0<σ) {k : ℕ} (hk : k<K) :
    runLevel N J hf σ (P.estimates hf σ) k=P.level k := by
  unfold runLevel
  have hr := P.run_eq hh hσ k hk.le
  simp only [hr,dite_eq_left (P.before hk),P.estimates_of_lt hf σ hk]
  exact chooseLevel_reciprocal (P.before hk) hh hσ (P.allowed k hk)

/-- The source nonmaximal-step condition is exactly the lower-step predicate
of the artificial run. The witness formulation avoids proof-dependent capacity
indices and is equivalent to having a strictly larger permitted step. -/
theorem lowerStepsize {a hf σ : ℝ} (hh : 0<hf) (hσ : 0<σ) (F : ℝ → ℝ)
    (hshort : ∀ k<K,(∃ j,Allowed N J (P.start k) j ∧ P.level k<j) →
      σ/(4*step hf (P.level k))<F (site a hf (P.start k))) :
    LowerStepsize N J a hf σ (P.estimates hf σ) F := by
  intro k hk hcap
  have hk' : k<K := by simpa only [P.fullVisits_eq hh hσ] using hk
  have hr := P.run_eq hh hσ k hk'.le
  have hl := P.runLevel_eq hh hσ hk'
  have ha := capacity_mem (J := J) (run_lt_before_full hk)
  have ha' : Allowed N J (P.start k) (capacity J _ (run_lt_before_full hk)) := by
    simpa only [hr] using ha
  have hlt : P.level k<capacity J _ (run_lt_before_full hk) := by simpa only [hl] using hcap
  have H := hshort k hk' ⟨_,ha',hlt⟩
  simpa only [hr,hl] using H

end PermittedPartition
end SqrtDiffusion.CurrentUpper
