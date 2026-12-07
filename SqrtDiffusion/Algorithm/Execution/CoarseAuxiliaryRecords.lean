import SqrtDiffusion.Algorithm.Execution.CoarseLoopSemantics
import SqrtDiffusion.Algorithm.Execution.ShortCircuitRecords

/-! # The actual auxiliary records retain only reached seed blocks, in exact order -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable {J : ℕ} (hJ : 2 ≤ J) (s h Cstar : ℝ) (z m : EuclideanSpace ℝ ι) (δ L : ℝ)
variable (values : CoarseArray J ι) (gs : Posterior.HullIndex J → Fin J → EuclideanSpace ℝ ι)

theorem coarseAuxBlock_replies_records {r : Bool × List (CoarseAuxRecord J ι)} {trace : List (ScoreEvent ι)}
    (hr : Replies (coarseAuxBlockProgram hJ s h Cstar z m δ L values gs) r trace) :
    ∀ j : Fin r.2.length,
      (coarseAuxOrdinal J (r.2.get j).1).val = j.val ∧
      (r.2.get j).2.1 = coarseAuxPoint hJ s h Cstar z m values (r.2.get j).1 ∧
      (r.2.get j).2.2.1 = gs (r.2.get j).1 := by
  refine untilReject_replies_indexed _ _ _
    (fun n x => (coarseAuxOrdinal J x.1).val = n ∧
      x.2.1 = coarseAuxPoint hJ s h Cstar z m values x.1 ∧ x.2.2.1 = gs x.1) ?_ hr
  intro i x t hx
  obtain ⟨test, _, rfl⟩ := (replies_map_iff _ _ _ _).mp hx
  exact ⟨congrArg Fin.val ((coarseAuxOrdinal J).apply_symm_apply i), rfl, rfl⟩

/-- The selected array is the one stored with the reached test, never an unqueried suffix. -/
theorem coarseAuxBlock_replies_seed_prefix {r : Bool × List (CoarseAuxRecord J ι)} {trace : List (ScoreEvent ι)}
    (hr : Replies (coarseAuxBlockProgram hJ s h Cstar z m δ L values gs) r trace) :
    r.2.map (fun x => x.2.2.1) =
      (List.ofFn fun l : Fin (2 * J ^ 2) => gs ((coarseAuxOrdinal J).symm l)).take r.2.length := by
  have hi := coarseAuxBlock_replies_records hJ s h Cstar z m δ L values gs hr
  have hn := (coarseAuxBlockProgram_replies_count hJ s h Cstar z m δ L values gs hr).2.1
  apply List.ext_get
  · simp [Nat.min_eq_left hn]
  · intro i hi₁ hi₂
    have hil : i < r.2.length := by simpa using hi₁
    have hj := hi ⟨i, hil⟩
    have hk : (r.2.get ⟨i, hil⟩).1 = (coarseAuxOrdinal J).symm ⟨i, by omega⟩ := by
      apply (coarseAuxOrdinal J).injective
      apply Fin.ext
      simpa using hj.1
    simp only [List.get_eq_getElem] at hk hj
    simpa [hk] using hj.2.2

variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

def coarseAuxPotentialRecord (k : Posterior.HullIndex J) : CoarseAuxRecord J ι :=
  let x := coarseAuxPoint hJ s h Cstar z m values k
  (k, x, gs k, Tests.runExactMoment (Oracle.normalizedField score)
    (s + 3 * h) (Real.exp (3 * h)) x m δ J (gs k))

theorem run_coarseAuxTest_value (k : Posterior.HullIndex J) :
    (run score (coarseAuxTestProgram hJ s h Cstar z m δ values k (gs k))).1 =
      coarseAuxPotentialRecord hJ s h Cstar z m δ values gs score k := by
  simp only [coarseAuxTestProgram, run_map, run_momentProgram]
  rfl

theorem run_coarseAuxBlock_prefix :
    (run score (coarseAuxBlockProgram hJ s h Cstar z m δ L values gs)).1.2 =
      (List.ofFn fun l : Fin (2 * J ^ 2) =>
        coarseAuxPotentialRecord hJ s h Cstar z m δ values gs score ((coarseAuxOrdinal J).symm l)).take
          (run score (coarseAuxBlockProgram hJ s h Cstar z m δ L values gs)).1.2.length := by
  simpa only [coarseAuxBlockProgram, run_coarseAuxTest_value] using
    run_untilReject_used_prefix score (coarseAuxAccept L) (2 * J ^ 2)
      (fun l => coarseAuxTestProgram hJ s h Cstar z m δ values ((coarseAuxOrdinal J).symm l)
        (gs ((coarseAuxOrdinal J).symm l)))

theorem run_coarseAuxBlock_mem {r : CoarseAuxRecord J ι}
    (hr : r ∈ (run score (coarseAuxBlockProgram hJ s h Cstar z m δ L values gs)).1.2) :
    ∃ k, r = coarseAuxPotentialRecord hJ s h Cstar z m δ values gs score k := by
  rw [run_coarseAuxBlock_prefix] at hr
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp (List.mem_of_mem_take hr)
  exact ⟨(coarseAuxOrdinal J).symm i, hi.symm⟩

end SqrtDiffusion.Algorithm.Execution
