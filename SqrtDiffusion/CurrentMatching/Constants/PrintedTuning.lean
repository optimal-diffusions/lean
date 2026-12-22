import SqrtDiffusion.CurrentMatching.Constants.LiteralMeshScalar

/-! Preserve the explicit printed precision constant, in addition to the
stronger operational all-eta tilt margin. Precision is fixed before rebuilding
the local packet and before shrinking the final physical step. -/
noncomputable section
namespace SqrtDiffusion.CurrentMatching.Constants
open SqrtDiffusion.CurrentUpper SqrtDiffusion.Algorithm.Digestion
open SqrtDiffusion.NovemberGridPadding.SinglePath

theorem exists_sourceTuning_printed :
    ∃ Q : SourcePredictorTuning,
      2*Q.tuning.Cm*(Q.tuning.Cr+1)^2≤Q.tuning.ca⁻¹ := by
  obtain ⟨T,_⟩ := exists_sourcePredictorTuning_below (by norm_num : (0:ℝ)<1)
  let K := 2*T.tuning.Cm*(T.tuning.Cr+1)^2
  have hK : 0<K := by dsimp [K]; have hr:=T.tuning.hCr; have hm:=T.tuning.hCm; positivity
  let ca := min T.tuning.ca (1/K)
  have hca : 0<ca := lt_min T.tuning.hca (by positivity)
  have hmsh : PaperFixedMeshRight T.tuning.CJ T.tuning.Cr T.tuning.Cm ca := by
    intro η hη hη1
    obtain ⟨hr,hJ,hm,hst,hfit,hstart,horder,htilt⟩ := T.tuning.mesh hη hη1
    refine ⟨hr,hJ,hm,hst,hfit,hstart,horder,?_⟩
    have H := mul_le_mul_of_nonneg_right (min_le_left T.tuning.ca (1/K))
      (show 0≤η*(paperPaidRows T.tuning.Cr T.tuning.Cm η:ℝ) by positivity)
    nlinarith only [H,htilt]
  have hsp : 0<paperFixedSpacing := by norm_num [paperFixedSpacing]
  obtain ⟨P,kt,r₀,rL,clip,hamp,LM,hstep,hhalf,hclip⟩ :=
    fixedSchedule_local_packet T.tuning.analytic hca (by positivity : 0<2/paperFixedSpacing)
  have hconf : paperFixedSpacing*P.step≤2 := by
    have H := (le_div_iff₀ hsp).mp hstep
    nlinarith only [H]
  let t : LocalTuning :=
    ⟨T.tuning.CJ,T.tuning.Cr,T.tuning.Cm,ca,T.tuning.hCJ,T.tuning.hCr,T.tuning.hCm,hca,
      hmsh,P,kt,r₀,rL,clip,LM,hhalf,hclip,hconf⟩
  let Q : SourcePredictorTuning :=
    { tuning := t
      cmreg := by simpa only [t,hamp] using T.cmreg
      startup := by
        intro η hη hη1
        simpa only [t,hamp] using T.startup hη hη1
      order := T.order }
  refine ⟨Q,?_⟩
  change K≤ca⁻¹
  rw [inv_eq_one_div]
  apply (le_div_iff₀ hca).mpr
  have H := (le_div_iff₀ hK).mp (min_le_right T.tuning.ca (1/K))
  nlinarith only [H]

/-- Reinstall all physical reserves after the printed precision choice. All
mesh and moment constants then remain fixed during the final step shrink. -/
theorem exists_printed_commonTuning :
    ∃ T : CommonTuning,
      2*T.source.tuning.Cm*(T.source.tuning.Cr+1)^2≤T.source.tuning.ca⁻¹ := by
  obtain ⟨T,hPrinted⟩ := exists_sourceTuning_printed
  let room := min (sourceDriftReserve T.tuning.ca T.tuning.analytic.amp)
    (min (nativeBankSmallA/4) (min (nativeBankSmallB/4)
      (min ((1/16200000:ℝ)^2/16)
        (min (Picard.sourceSigmaReserve T.tuning.analytic.amp) (1/(2048*256^2))))))
  have hroom : 0<room := lt_min (sourceDriftReserve_pos T.tuning.hca T.tuning.analytic.amp_pos)
    (lt_min (div_pos nativeBankSmallA_pos (by norm_num))
      (lt_min (div_pos nativeBankSmallB_pos (by norm_num))
        (lt_min (by norm_num) (lt_min (Picard.sourceSigmaReserve_pos T.tuning.analytic.amp_pos) (by norm_num)))))
  let step := min T.tuning.analytic.step (4*room/paperFixedSpacing)
  have hsp : 0<paperFixedSpacing := by norm_num [paperFixedSpacing]
  have hs : 0<step := lt_min T.tuning.analytic.step_pos (by positivity)
  let Q := shrinkSourcePredictorTuning T hs (min_le_left _ _)
  have hQ : Q.tuning.sigmaScale≤room := by
    have H := (le_div_iff₀ hsp).mp
      (min_le_right T.tuning.analytic.step (4*room/paperFixedSpacing))
    change paperFixedSpacing*step/4≤room
    nlinarith only [H]
  have hDrift := hQ.trans (min_le_left _ _)
  have hRest := hQ.trans (min_le_right _ _)
  have hA := hRest.trans (min_le_left _ _)
  have hRest' := hRest.trans (min_le_right _ _)
  have hB := hRest'.trans (min_le_left _ _)
  have hRest'' := hRest'.trans (min_le_right _ _)
  have hPers := hRest''.trans (min_le_left _ _)
  have hLast := hRest''.trans (min_le_right _ _)
  refine ⟨⟨Q,?_,?_,?_,hDrift,hLast.trans (min_le_left _ _),hLast.trans (min_le_right _ _)⟩,hPrinted⟩
  · linarith only [hA]
  · linarith only [hB]
  · linarith only [hPers]

end SqrtDiffusion.CurrentMatching.Constants
