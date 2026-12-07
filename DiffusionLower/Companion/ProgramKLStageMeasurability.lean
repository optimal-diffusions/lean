import DiffusionLower.Companion.ProgramCovarianceMeasurability
import DiffusionLower.Companion.KLResultRecordMeasurability
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLProgMeasurable

/-! # Literal antithetic Euler/auxiliary stages and stored-array KL arithmetic

The programs use arbitrary raw replies and preserve actual short-circuit
records. The KL arithmetic accepts arbitrary stored lists, including missing
entries and the original zero defaults. No score or law premise is used.
Exact contract: sec6_upper independent PASS, root release.
-/
noncomputable section
set_option maxHeartbeats 1000000
open MeasureTheory
open scoped RealInnerProductSpace
open SqrtDiffusion SqrtDiffusion.Algorithm.Execution
namespace DiffusionLower.Companion.ProgramMeasurability
open CovarianceRecords PredictorRecords KLResultRecords
universe u
variable {d : ℕ} {P : DirApproxParams} {Ω : Type u} [MeasurableSpace Ω]

theorem klDirs {sd : Ω → DirApproxV3KLSeeds P (Fin d)} (hsd : Measurable sd)
    (j : Fin (P.J + 2)) : Measurable (fun w => dirApproxV3KLDirs (sd w) j) :=
  Measurable.of_eval fun i => (measurable_pi_apply j).comp
    ((measurable_pi_apply i).comp (klSeeds_gauss hsd))

theorem klEulerTest (P : DirApproxParams) (s h : ℝ)
    {z cache : Ω → Euc d} {sd : Ω → DirApproxV3KLSeeds P (Fin d)}
    (hz : Measurable z) (hc : Measurable cache) (hsd : Measurable sd) (j : Fin (P.J + 2)) :
    FamilyMeasurable (fun w => dirApproxV3KLEulerTestProgram P s h (z w) (cache w) (sd w) j)
      (0, zeroCovRecord d P.Jcov) := by
  have hp := covarianceAntithetic (time := fun _ : Ω => dirApproxV3KLTime P s h j)
    (a := fun _ => P.a) measurable_const measurable_const
    (hz.add (hc.const_smul (dirApproxV3KLScale P h j - 1)))
    (hc.const_smul (dirApproxV3KLScale P h j)) (klDirs hsd j)
  exact map _ _ (zeroCovRecord d P.Jcov) (0, zeroCovRecord d P.Jcov) hp
    (measurable_const.prodMk measurable_snd)

theorem klEulerAccept (P : DirApproxParams) (h : ℝ)
    {cache : Ω → Euc d} {r : Ω → DirApproxV3KLEulerRecord P (Fin d)}
    (hc : Measurable cache) (hr : Measurable r) :
    Measurable (fun w => dirApproxV3KLEulerAccept P h (cache w) (r w)) :=
  accepts (momentStatistic ((measurable_of_countable
    (f := dirApproxV3KLScale P h)).comp hr.fst) hc (covRecord_run hr.snd))
    measurable_const measurable_const

theorem klEulerBlock (P : DirApproxParams) (s h : ℝ)
    {z cache : Ω → Euc d} {sd : Ω → DirApproxV3KLSeeds P (Fin d)}
    (hz : Measurable z) (hc : Measurable cache) (hsd : Measurable sd) :
    FamilyMeasurable (fun w => dirApproxV3KLEulerBlockProgram P s h (z w) (cache w) (sd w))
      (false, []) :=
  untilReject (P.J + 1) _ _ (0, zeroCovRecord d P.Jcov)
    (fun l => klEulerTest P s h hz hc hsd l.succ)
    (klEulerAccept P h (hc.comp measurable_fst) measurable_snd)

theorem auxPoint (P : DirApproxParams) (hJ : 2 ≤ P.J) (h : ℝ)
    {z cache : Ω → Euc d} {values : Ω → CoarseArray P.J (Fin d)}
    (hz : Measurable z) (hc : Measurable cache) (hv : Measurable values)
    (k : Posterior.HullIndex P.J) :
    Measurable (fun w => dirApproxAuxQueryPoint P hJ h (z w) (cache w) (values w) k) :=
  (hz.add (hc.const_smul (Real.exp (3 * h) - 1))).add
    ((measurable_coarseCoefficient hJ hv k.1.1 k.1.2).const_smul
      (Posterior.hullAuxSign k.2 * (P.Cstar * h * (P.J : ℝ) ^ 2 * P.ρ ^ k.1.2.val)))

theorem klAuxTest (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ)
    {z cache : Ω → Euc d} {values : Ω → CoarseArray P.J (Fin d)}
    {g : Ω → Fin P.Jcov → Euc d}
    (hz : Measurable z) (hc : Measurable cache) (hv : Measurable values) (hg : Measurable g)
    (k : Posterior.HullIndex P.J) :
    FamilyMeasurable (fun w => dirApproxV3KLAuxTestProgram P hJ s h (z w) (cache w) (values w) (g w) k)
      (k, zeroCovRecord d P.Jcov) :=
  map _ _ (zeroCovRecord d P.Jcov) (k, zeroCovRecord d P.Jcov)
    (covarianceAntithetic (time := fun _ : Ω => s + 3 * h) (a := fun _ => P.a)
      measurable_const measurable_const (auxPoint P hJ h hz hc hv k)
      (hc.const_smul (Real.exp (3 * h))) hg) (measurable_const.prodMk measurable_snd)

theorem auxAccept (P : DirApproxParams) (h : ℝ)
    {cache : Ω → Euc d} {r : Ω → DirApproxV3AuxRecord P.Jcov P.J (Fin d)}
    (hc : Measurable cache) (hr : Measurable r) :
    Measurable (fun w => dirApproxV3AuxAccept P h (cache w) (r w)) :=
  accepts (momentStatistic measurable_const hc (covRecord_run hr.snd)) measurable_const measurable_const

theorem klAuxBlock (P : DirApproxParams) (hJ : 2 ≤ P.J) (s h : ℝ)
    {z cache : Ω → Euc d} {values : Ω → CoarseArray P.J (Fin d)}
    {g : Ω → Posterior.HullIndex P.J → Fin P.Jcov → Euc d}
    (hz : Measurable z) (hc : Measurable cache) (hv : Measurable values) (hg : Measurable g) :
    FamilyMeasurable (fun w => dirApproxV3KLAuxBlockProgram P hJ s h (z w) (cache w) (values w) (g w))
      (false, []) := by
  let k0 : Posterior.HullIndex P.J := ((⟨0, by omega⟩, ⟨0, by omega⟩), true)
  -- The fallback may be changed to one common value without touching completed records.
  have hcommon (l : Fin (2 * P.J ^ 2)) : FamilyMeasurable
      (fun w => dirApproxV3KLAuxTestProgram P hJ s h (z w) (cache w) (values w)
        (g w ((coarseAuxOrdinal P.J).symm l)) ((coarseAuxOrdinal P.J).symm l))
      (k0, zeroCovRecord d P.Jcov) := by
    exact map _ _ (zeroCovRecord d P.Jcov) (k0, zeroCovRecord d P.Jcov)
      (covarianceAntithetic (time := fun _ : Ω => s + 3 * h) (a := fun _ => P.a)
        measurable_const measurable_const (auxPoint P hJ h hz hc hv _)
        (hc.const_smul (Real.exp (3 * h))) ((measurable_pi_apply _).comp hg))
      (measurable_const.prodMk measurable_snd)
  exact untilReject (2 * P.J ^ 2) _ _ (k0, zeroCovRecord d P.Jcov) hcommon
    (auxAccept P h (hc.comp measurable_fst) measurable_snd)

section StoredArrays
variable {J Jc : ℕ} {c0 : Ω → DirApproxV3CovRecord Jc (Fin d)}
    {cs : Ω → List (Fin (J + 2) × DirApproxV3CovRecord Jc (Fin d))}

private theorem stored_at {f : DirApproxV3CovRecord Jc (Fin d) → Euc d}
    (hf : Measurable f) (hz : f (zeroCovRecord d Jc) = 0)
    (h0 : Measurable c0) (hs : Measurable cs) (j : Fin (J + 2)) :
    Measurable (fun w => match dirApproxV3KLRecordAt (c0 w) (cs w) j with
      | some r => f r | none => 0) := by
  classical
  by_cases hj : j.val = 0
  · simpa only [dirApproxV3KLRecordAt, ite_eq_left hj, Function.comp_def] using hf.comp h0
  · have hm := hf.comp (((measurable_finiteList_getD (j.val - 1)
        (0, zeroCovRecord d Jc)).comp hs).snd)
    convert hm using 1
    funext w
    simp only [dirApproxV3KLRecordAt, ite_eq_right hj, Function.comp_def]
    cases he : (cs w)[j.val - 1]? with
    | none => simp [hz]
    | some r => simp

theorem klPlus (h0 : Measurable c0) (hs : Measurable cs) (i : Fin Jc) (j : Fin (J + 2)) :
    Measurable (fun w => dirApproxV3KLPlus (c0 w) (cs w) i j) := by
  have hm := stored_at (f := fun r => r.run.plusEstimates i) ((measurable_pi_apply i).comp (covariance_plusEstimates (covRecord_run measurable_id)))
    rfl h0 hs j
  convert hm using 1
  funext w
  unfold dirApproxV3KLPlus
  cases dirApproxV3KLRecordAt (c0 w) (cs w) j <;> rfl
theorem klMinus (h0 : Measurable c0) (hs : Measurable cs) (i : Fin Jc) (j : Fin (J + 2)) :
    Measurable (fun w => dirApproxV3KLMinus (c0 w) (cs w) i j) := by
  have hm := stored_at (f := fun r => r.run.minusEstimates i) ((measurable_pi_apply i).comp (covariance_minusEstimates (covRecord_run measurable_id)))
    rfl h0 hs j
  convert hm using 1
  funext w
  unfold dirApproxV3KLMinus
  cases dirApproxV3KLRecordAt (c0 w) (cs w) j <;> rfl
theorem klDirection (h0 : Measurable c0) (hs : Measurable cs) (i : Fin Jc) (j : Fin (J + 2)) :
    Measurable (fun w => dirApproxV3KLDirection (c0 w) (cs w) i j) := by
  have hm := stored_at (f := fun r => (r.seeds i).1) (((measurable_pi_apply i).comp (covRecord_seeds measurable_id)).fst) rfl h0 hs j
  convert hm using 1
  funext w
  unfold dirApproxV3KLDirection
  cases dirApproxV3KLRecordAt (c0 w) (cs w) j <;> rfl
end StoredArrays

theorem klStatistic (P : DirApproxParams) (h : ℝ)
    {z cache : Ω → Euc d} {c0 : Ω → DirApproxV3CovRecord P.Jcov (Fin d)}
    {cs : Ω → List (DirApproxV3KLEulerRecord P (Fin d))}
    (hz : Measurable z) (hc : Measurable cache) (h0 : Measurable c0) (hs : Measurable cs) :
    Measurable (fun w => dirApproxV3KLStatistic P h (z w) (cache w) (c0 w) (cs w)) := by
  apply (dirApproxV3KLMeasurable_median P.Jcov).comp
  apply Measurable.of_eval
  intro i
  have hnode (j : Fin (P.J + 2)) : Measurable (fun w =>
      Tests.approxKLNodeComponent (Real.exp (3 * h)) P.a P.J (z w) (cache w)
        (dirApproxV3KLDirection (c0 w) (cs w) i)
        (dirApproxV3KLPlus (c0 w) (cs w) i) (dirApproxV3KLMinus (c0 w) (cs w) i) j) := by
    unfold Tests.approxKLNodeComponent Tests.approxKLComponent Tests.approxKLZeta
    have hp := ((klPlus h0 hs i j).const_smul (Tests.approxKLScale (Real.exp (3 * h)) P.J j)⁻¹).sub hc
    have hm := ((klMinus h0 hs i j).const_smul (Tests.approxKLScale (Real.exp (3 * h)) P.J j)⁻¹).sub hc
    exact ((hz.sub hc).inner ((hp.add hm).const_smul (1 / 2 : ℝ))).sub
      (((klDirection h0 hs i j).inner (hp.sub hm)).const_mul _)
  exact ((Finset.measurable_sum _ fun j _ => (hnode j).const_mul
    (Tests.approxKLWeight P.J j)).sub (hnode 0)).const_mul (Real.exp (3 * h) - 1)

theorem klAccept (P : DirApproxParams) (h : ℝ)
    {z cache : Ω → Euc d} {c0 : Ω → DirApproxV3CovRecord P.Jcov (Fin d)}
    {cs : Ω → List (DirApproxV3KLEulerRecord P (Fin d))}
    (hz : Measurable z) (hc : Measurable cache) (h0 : Measurable c0) (hs : Measurable cs) :
    Measurable (fun w => dirApproxV3KLAccept P h (z w) (cache w) (c0 w) (cs w)) :=
  accepts (klStatistic P h hz hc h0 hs) measurable_const measurable_const

end DiffusionLower.Companion.ProgramMeasurability
