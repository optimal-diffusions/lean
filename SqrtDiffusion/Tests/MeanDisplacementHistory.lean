import SqrtDiffusion.Tests.MeanEstimateHistory

/-! # Actual mean displacement decisions on two-stage finite histories

The original coarse Gaussian exception includes its anchor component once.
The second likelihood and score events are restricted to first-stage good
histories, and all bounds retain the original unnormalized history mass.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.Tests
set_option maxHeartbeats 1000000
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H]
local notation "E" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian E

lemma measurable_meanHistoryLikelihoodScale (prior : Measure E) [IsProbabilityMeasure prior]
    (u a p c R : ℝ) (x : H → E) (hx : Measurable x) :
    Measurable (fun h => Oracle.likelihoodErrorScale prior u a p c R (x h)) := by
  have hC := (Channel.measurable_posteriorCovariance prior).comp ((measurable_const (a := u)).prodMk hx)
  have hentry (i j : ι) : Measurable (fun h => Posterior.channelCovarianceMatrix prior u (x h) i j) := by
    unfold Posterior.channelCovarianceMatrix
    exact (show Continuous (fun C : E →L[ℝ] E =>
      ⟪C (EuclideanSpace.basisFun ι ℝ i), EuclideanSpace.basisFun ι ℝ j⟫) from by fun_prop).measurable.comp hC
  have hf : Measurable (fun h => Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior u (x h))) := by
    unfold Posterior.frobeniusSq
    exact Finset.measurable_sum _ (fun i _ => Finset.measurable_sum _ (fun j _ => (hentry i j).pow_const 2))
  unfold Oracle.likelihoodErrorScale
  exact (hf.sqrt.add measurable_const).const_mul _

def meanHistoryGaussianBad (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (u a p c D R κ : ℝ) (x : H → E) : Set (H×(E×E)) :=
  {q | q.2 ∈ Oracle.coarseOracleException prior field u a p c D R κ (x q.1)}

lemma measurableSet_meanHistoryGaussianBad (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (hf : Measurable (Function.uncurry field))
    (u a p c D R κ : ℝ) (x : H → E) (hx : Measurable x) :
    MeasurableSet (meanHistoryGaussianBad prior field u a p c D R κ x) := by
  let π0 : H×(E×E) → H×E := fun q => (q.1,q.2.1)
  have hp0 : Measurable π0 := measurable_fst.prodMk measurable_snd.fst
  have hanchor := (measurable_meanHistoryAnchor field hf u a x hx).comp hp0
  have hm : Measurable (fun q : H×(E×E) => Channel.posteriorMean prior u (x q.1)) :=
    (Oracle.measurable_posteriorMean prior).comp (measurable_const.prodMk (hx.comp measurable_fst))
  have hq : Measurable (fun q : H×(E×E) => Oracle.estimateQuery a (x q.1)
      (Oracle.anchorEstimate field u a (x q.1) q.2.1) q.2.2) := by
    unfold Oracle.estimateQuery
    exact ((hx.comp measurable_fst).add (hanchor.const_smul a) |>.add
      (measurable_snd.snd.const_smul (Real.sqrt a))).const_smul ((Oracle.queryScale a)⁻¹)
  have hexact : Measurable (fun q : H×(E×E) =>
      Oracle.exactEstimateAtAnchor prior u a (x q.1) (Oracle.anchorEstimate field u a (x q.1) q.2.1) q.2.2) :=
    (((Oracle.measurable_posteriorMean prior).comp (measurable_const.prodMk hq)).const_smul ((Oracle.queryScale a)⁻¹))
  have hscale : Measurable (fun q : H×(E×E) => Oracle.likelihoodErrorScale prior u a p c R (x q.1)) :=
    (measurable_meanHistoryLikelihoodScale prior u a p c R x hx).comp measurable_fst
  have hFine := (measurableSet_meanHistoryAnchorGaussianBad prior u a p D κ x hx).preimage hp0
  have hgood := measurableSet_le (hanchor.sub hm).norm (measurable_const (a := R))
  have hlater := measurableSet_lt (hscale.const_mul κ) (hexact.sub hm).norm
  convert hFine.union (hgood.inter hlater) using 1
  ext q
  simp only [meanHistoryGaussianBad, Oracle.coarseOracleException, meanHistoryAnchorGaussianBad,
    Oracle.anchorGoodSet, meanHistoryAnchor, π0, mem_ofPred_eq, mem_union, mem_prod,
    mem_univ, and_true, mem_preimage, Function.comp_apply, Pi.sub_apply]
  rfl

omit [MeasurableSpace H] in
/-- The discarded Gaussian anchor event is contained in the original coarse
exception; its probability must not be added a second time. -/
theorem meanHistoryAnchorGaussianBad_subset_coarse (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (u a p c D R κ : ℝ) (x : H → E) :
    (fun q : H×(E×E) => (q.1,q.2.1)) ⁻¹' meanHistoryAnchorGaussianBad prior u a p D κ x ⊆
      meanHistoryGaussianBad prior field u a p c D R κ x := by
  intro q hq
  exact Or.inl ⟨hq, mem_univ _⟩

/-- The original full coarse exception has its two-Gaussian bound integrated
against the complete finite history measure. -/
theorem meanHistoryGaussianBad_probability_le (μ : Measure H) [IsFiniteMeasure μ]
    (prior : Measure E) [IsProbabilityMeasure prior] (field : ℝ → E → E)
    (hf : Measurable (Function.uncurry field)) (u a p c K D R κ δ0 δ1 : ℝ)
    (ha : 0 < a) (hp : 2 ≤ p) (hc : 0 < c) (hK : 1 ≤ K) (hD : 2*K/c ≤ D)
    (hκ : 1 < κ) (hsmall : a*p*D ≤ 1/32) (hR : 0 ≤ R)
    (hlikelihood : a*p*R^2 ≤ 1/4) (hcut : 8*K/c ≤ R^2)
    (hradius : κ*Oracle.anchorErrorScale a p D ≤ R/4) (hraw : Oracle.queryScale a*δ0 ≤ R/4)
    (x : H → E) (hx : Measurable x)
    (hexp : ∀ᵐ h ∂μ, Integrable (fun y => Real.exp (c*Posterior.matchedMeanStatistic
      (x h-Channel.posteriorMean prior u (x h)) (Channel.posteriorFluctuation prior u (x h) y))) (Channel.posterior prior u (x h)))
    (hbound : ∀ᵐ h ∂μ, (∫ y, Real.exp (c*Posterior.matchedMeanStatistic
      (x h-Channel.posteriorMean prior u (x h)) (Channel.posteriorFluctuation prior u (x h) y))
      ∂Channel.posterior prior u (x h)) ≤ Real.exp K) :
    (μ.prod ((γ).prod γ)) (meanHistoryGaussianBad prior field u a p c D R κ x) ≤
      2*μ univ*(ENNReal.ofReal κ)^(-p) := by
  rw [Measure.prod_apply (measurableSet_meanHistoryGaussianBad prior field hf u a p c D R κ x hx)]
  calc
    _ ≤ ∫⁻ _ : H, 2*(ENNReal.ofReal κ)^(-p) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hexp, hbound] with h he hm
      exact (Oracle.coarse_prescribed_estimate_accuracy prior u a p c K D R κ δ0 δ1
        ha hp hc hK hD hκ hsmall hR hlikelihood hcut hradius hraw (x h) field hf he hm).2.1
    _ = _ := by rw [lintegral_const]; ring

lemma measurable_meanHistoryCoarseEstimate (field : ℝ → E → E)
    (hf : Measurable (Function.uncurry field)) (u a : ℝ) (x : H → E) (hx : Measurable x) :
    Measurable (fun q : H×(E×E) => Oracle.coarseEstimate field u a (x q.1) q.2.1 q.2.2) := by
  have hmap : Measurable (fun q : H×(E×E) => ((u,a),(x q.1,q.2.1,q.2.2))) := by fun_prop
  exact (Oracle.measurable_runEstimate_value .coarse hf).comp hmap

def meanHistoryCoarseEstimateBad (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (u a p c R κ δ1 : ℝ) (x : H → E) : Set (H×(E×E)) :=
  {q | κ*Oracle.likelihoodErrorScale prior u a p c R (x q.1)+(Oracle.queryScale a)⁻¹*δ1 <
    ‖Oracle.coarseEstimate field u a (x q.1) q.2.1 q.2.2 - Channel.posteriorMean prior u (x q.1)‖}

lemma measurableSet_meanHistoryCoarseEstimateBad (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (hf : Measurable (Function.uncurry field))
    (u a p c R κ δ1 : ℝ) (x : H → E) (hx : Measurable x) :
    MeasurableSet (meanHistoryCoarseEstimateBad prior field u a p c R κ δ1 x) := by
  have hs : Measurable (fun q : H×(E×E) => κ*Oracle.likelihoodErrorScale prior u a p c R (x q.1)+
      (Oracle.queryScale a)⁻¹*δ1) :=
    (((measurable_meanHistoryLikelihoodScale prior u a p c R x hx).comp measurable_fst).const_mul κ).add measurable_const
  have hm : Measurable (fun q : H×(E×E) => Channel.posteriorMean prior u (x q.1)) :=
    (Oracle.measurable_posteriorMean prior).comp (measurable_const.prodMk (hx.comp measurable_fst))
  exact measurableSet_lt hs ((measurable_meanHistoryCoarseEstimate field hf u a x hx).sub hm).norm

private theorem meanHistory_secondStage_measure (μ : Measure H) [IsFiniteMeasure μ]
    (prior : Measure E) [IsProbabilityMeasure prior] (field : ℝ → E → E)
    (u a p D κ δ0 : ℝ) (barX Δ : H → E) (B : Set ((H×E)×E)) (hB : MeasurableSet B) :
    ((meanHistoryFirstLaw μ prior field u a p D κ δ0 barX Δ).prod γ) B =
      ((μ.prod γ).prod γ) (B ∩ (meanHistoryFirstGood prior field u a p D κ δ0 barX Δ ×ˢ univ)) := by
  rw [meanHistoryFirstLaw, Measure.restrict_prod_eq_prod_univ, Measure.restrict_apply hB]

/-- The actual vector estimate bound on the original two-Gaussian history law.
All query dominations and anchor bounds are derived from the source premises. -/
theorem meanHistoryCoarseEstimate_error_probability_le (μ : Measure H) [IsFiniteMeasure μ]
    (prior : Measure E) [IsProbabilityMeasure prior] (field : ℝ → E → E)
    (hf : Measurable (Function.uncurry field))
    (u a p c K D R κ δ0 δ1 Lret cRet Cnom T Bshift eps0 eps1 : ℝ)
    (ha : 0 < a) (hp : 2 ≤ p) (hc : 0 < c) (hK : 1 ≤ K) (hD : 2*K/c ≤ D)
    (hκ : 1 < κ) (hsmall : a*p*D ≤ 1/32) (hR : 0 ≤ R)
    (hlikelihood : a*p*R^2 ≤ 1/4) (hcut : 8*K/c ≤ R^2)
    (hradius : κ*Oracle.anchorErrorScale a p D ≤ R/4) (hraw : Oracle.queryScale a*δ0 ≤ R/4)
    (hδ0 : 0 < δ0) (hδ1 : 0 < δ1) (hLret : 0 < Lret) (hcRet : 0 < cRet)
    (hCnom : 0 ≤ Cnom) (hT : 0 ≤ T) (hBshift : 0 ≤ Bshift)
    (barX Δ : H → E) (hb : Measurable barX) (hΔ : Measurable Δ)
    (hexp : ∀ᵐ h ∂μ, Integrable (fun y => Real.exp (c*Posterior.matchedMeanStatistic
      (barX h+Δ h-Channel.posteriorMean prior u (barX h+Δ h))
      (Channel.posteriorFluctuation prior u (barX h+Δ h) y))) (Channel.posterior prior u (barX h+Δ h)))
    (hbound : ∀ᵐ h ∂μ, (∫ y, Real.exp (c*Posterior.matchedMeanStatistic
      (barX h+Δ h-Channel.posteriorMean prior u (barX h+Δ h))
      (Channel.posteriorFluctuation prior u (barX h+Δ h) y)) ∂Channel.posterior prior u (barX h+Δ h)) ≤ Real.exp K)
    (hanchorShift : ∀ᵐ h ∂μ, ‖Δ h‖^2/a ≤ cRet/Lret)
    (htrace : ∀ᵐ h ∂μ, a*Matrix.trace (Posterior.channelCovarianceMatrix prior u (barX h)) ≤ T)
    (hshift : ∀ᵐ h ∂μ, ‖Channel.posteriorMean prior u (barX h+Δ h)-Channel.posteriorMean prior u (barX h)‖ ≤ Bshift)
    (hnum : ∀ᵐ h ∂μ, 2*‖Δ h‖^2/a+2*a*(R/2+Bshift)^2 ≤ cRet/Lret)
    (hnom : μ.map barX ≤ ENNReal.ofReal Cnom • Channel.outputLaw prior u)
    (hint0 : Integrable (fun y => ‖meanHistoryScoreError prior field (u-Real.log (Oracle.queryScale a)) y‖^2)
      (Channel.outputLaw prior (u-Real.log (Oracle.queryScale a))))
    (herr0 : (∫ y, ‖meanHistoryScoreError prior field (u-Real.log (Oracle.queryScale a)) y‖^2
      ∂Channel.outputLaw prior (u-Real.log (Oracle.queryScale a))) ≤ eps0)
    (hint1 : Integrable (fun y => ‖meanHistoryScoreError prior field (u+Real.log (Oracle.queryScale a)) y‖^2)
      (Channel.outputLaw prior (u+Real.log (Oracle.queryScale a))))
    (herr1 : (∫ y, ‖meanHistoryScoreError prior field (u+Real.log (Oracle.queryScale a)) y‖^2
      ∂Channel.outputLaw prior (u+Real.log (Oracle.queryScale a))) ≤ eps1) :
    (μ.prod ((γ).prod γ)) (meanHistoryCoarseEstimateBad prior field u a p c R κ δ1 (fun h => barX h+Δ h)) ≤
      2*μ univ*(ENNReal.ofReal κ)^(-p)+2*μ univ*ENNReal.ofReal (Real.exp (-Lret/(2*cRet)))+
      ENNReal.ofReal (Cnom*Real.exp (1+cRet/(2*Lret))) * ENNReal.ofReal eps0 / ENNReal.ofReal (δ0^2)+
      ENNReal.ofReal (Cnom*Real.exp (1+cRet/(2*Lret)+T/2)) * ENNReal.ofReal eps1 / ENNReal.ofReal (δ1^2) := by
  let ν := (μ.prod γ).prod γ
  let x := fun h => barX h+Δ h
  let A0 := Oracle.anchorQueryRetention a Δ
  let E0 := meanHistoryAnchorScoreBad prior field u a δ0 x
  let R0 := meanHistoryFirstGood prior field u a p D κ δ0 barX Δ
  let A1 := meanHistorySecondRetention prior field u a barX Δ
  let E1 := meanHistoryEstimateScoreBad prior field u a δ1 barX Δ
  let G := MeasurableEquiv.prodAssoc ⁻¹' meanHistoryGaussianBad prior field u a p c D R κ x
  let B0 := A0ᶜ ×ˢ (univ : Set E)
  let S0 := (E0 ∩ A0) ×ˢ (univ : Set E)
  let B1 := A1ᶜ ∩ (R0 ×ˢ (univ : Set E))
  let S1 := (E1 ∩ A1) ∩ (R0 ×ˢ (univ : Set E))
  have hA0 := Oracle.measurableSet_anchorQueryRetention a Δ hΔ
  have hA1 := measurableSet_meanHistorySecondRetention prior field hf u a barX Δ hb hΔ
  have hE1 := measurableSet_meanHistoryEstimateScoreBad prior field hf u a δ1 barX Δ hb hΔ
  have hG := measurableSet_meanHistoryGaussianBad prior field hf u a p c D R κ x (hb.add hΔ)
  have hbad := measurableSet_meanHistoryCoarseEstimateBad prior field hf u a p c R κ δ1 x (hb.add hΔ)
  rw [← Measure.prodAssoc_prod, Measure.map_apply MeasurableEquiv.prodAssoc.measurable hbad]
  have hgauss := meanHistoryGaussianBad_probability_le μ prior field hf u a p c K D R κ δ0 δ1
    ha hp hc hK hD hκ hsmall hR hlikelihood hcut hradius hraw x (hb.add hΔ) hexp hbound
  rw [← Measure.prodAssoc_prod, Measure.map_apply MeasurableEquiv.prodAssoc.measurable hG] at hgauss
  have hret0 := Oracle.anchor_query_exception_mass μ a Lret cRet ha hLret hcRet Δ hΔ hanchorShift
  have hscore0 := meanHistoryAnchorScoreBad_probability_le μ prior field hf u a Lret cRet Cnom eps0 δ0
    ha hLret hcRet hCnom hδ0 barX Δ hb hΔ hanchorShift hnom hint0 herr0
  rw [Measure.restrict_apply' hA0] at hscore0
  have hanchor := meanHistoryFirstLaw_anchor_bound μ prior field hf u a p c K D R κ δ0
    ha hp hc hK hD hκ hsmall hradius hraw barX Δ hb hΔ hexp hbound
  have hcap := meanHistoryFirstLaw_shift_bound μ prior field hf u a p D κ δ0 R Bshift Lret cRet
    ha hR hBshift barX Δ hb hΔ hanchor hshift hnum
  have hret1 := meanHistorySecondRetentionFailure_probability_le μ prior field hf u a p D κ δ0 Lret cRet
    hLret hcRet barX Δ hb hΔ hcap
  rw [meanHistory_secondStage_measure μ prior field u a p D κ δ0 barX Δ _ hA1.compl] at hret1
  have hscore1 := meanHistoryEstimateScoreBad_probability_le μ prior field hf u a p D κ δ0 Lret cRet Cnom T eps1 δ1
    ha hLret hcRet hCnom hT hδ1 barX Δ hb hΔ hcap htrace hnom hint1 herr1
  rw [Measure.restrict_apply' hA1,
    meanHistory_secondStage_measure μ prior field u a p D κ δ0 barX Δ _ (hE1.inter hA1)] at hscore1
  have hret0' : ν B0 ≤ μ univ*ENNReal.ofReal (Real.exp (-Lret/(2*cRet))) := by
    simpa only [ν, B0, Measure.prod_prod, (measure_univ : (γ) univ = 1), mul_one] using hret0
  have hscore0' : ν S0 ≤ ENNReal.ofReal (Cnom*Real.exp (1+cRet/(2*Lret)))*ENNReal.ofReal eps0/ENNReal.ofReal (δ0^2) := by
    simpa only [ν, S0, Measure.prod_prod, (measure_univ : (γ) univ = 1), mul_one] using hscore0
  have hproj0 := Measure.quasiMeasurePreserving_fst (μ := μ) (ν := γ)
  have hproj1 := Measure.quasiMeasurePreserving_fst (μ := μ.prod γ) (ν := γ)
  have hsub : MeasurableEquiv.prodAssoc ⁻¹' meanHistoryCoarseEstimateBad prior field u a p c R κ δ1 x ≤ᵐ[ν]
      G ∪ (B0 ∪ (S0 ∪ (B1 ∪ S1))) := by
    filter_upwards [hproj1.ae (hproj0.ae hexp), hproj1.ae (hproj0.ae hbound)] with q he hm
    intro hfalse
    by_cases hg : q ∈ G
    · exact Or.inl hg
    right
    by_cases hbad0 : q.1 ∉ A0
    · exact Or.inl ⟨hbad0, mem_univ _⟩
    have ha0 : q.1 ∈ A0 := Classical.not_not.mp hbad0
    right
    by_cases he0 : q.1 ∈ E0
    · exact Or.inl ⟨⟨he0,ha0⟩, mem_univ _⟩
    right
    have hfine : q.1 ∉ meanHistoryAnchorGaussianBad prior u a p D κ x := by
      intro h
      exact hg (meanHistoryAnchorGaussianBad_subset_coarse prior field u a p c D R κ x h)
    have hr0 : q.1 ∈ R0 := ⟨⟨ha0,hfine⟩,he0⟩
    by_cases hbad1 : q ∉ A1
    · exact Or.inl ⟨hbad1,hr0,mem_univ _⟩
    have ha1 : q ∈ A1 := Classical.not_not.mp hbad1
    right
    by_cases he1 : q ∈ E1
    · exact ⟨⟨he1,ha1⟩,hr0,mem_univ _⟩
    have hacc := (Oracle.coarse_prescribed_estimate_accuracy prior u a p c K D R κ δ0 δ1
      ha hp hc hK hD hκ hsmall hR hlikelihood hcut hradius hraw (x q.1.1) field hf he hm).2.2
      (q.1.2,q.2) hg (le_of_not_gt he0) (le_of_not_gt he1)
    exact False.elim ((not_lt_of_ge hacc.2) hfalse)
  have hu := (measure_union_le G (B0 ∪ (S0 ∪ (B1 ∪ S1)))).trans
    (add_le_add hgauss ((measure_union_le B0 (S0 ∪ (B1 ∪ S1))).trans
      (add_le_add hret0' ((measure_union_le S0 (B1 ∪ S1)).trans
        (add_le_add hscore0' ((measure_union_le B1 S1).trans (add_le_add hret1 hscore1)))))))
  apply ((measure_mono_ae hsub).trans hu).trans_eq
  ring

lemma measurable_meanDisplacementHistoryStatistic (field : ℝ → E → E)
    (hf : Measurable (Function.uncurry field)) (s v a : ℝ) (z cache : H → E)
    (hz : Measurable z) (hc : Measurable cache) :
    Measurable (fun q : H×(E×E) => meanDisplacementStatistic field s (z q.1) (cache q.1) v a q.2) := by
  have hx : Measurable (fun h => cachedEulerPoint (z h) (cache h) v) := by unfold cachedEulerPoint; fun_prop
  have hm := measurable_meanHistoryCoarseEstimate field hf (s+Real.log v) a _ hx
  exact ((hm.const_smul v⁻¹).sub (hc.comp measurable_fst)).norm

lemma measurableSet_meanDisplacementHistory_falseDecision (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (hf : Measurable (Function.uncurry field)) (s v a κ L : ℝ)
    (z cache : H → E) (hz : Measurable z) (hc : Measurable cache) :
    MeasurableSet (falseDecision
      (fun q : H×(E×E) => meanDisplacementStatistic field s (z q.1) (cache q.1) v a q.2)
      (fun q => meanDisplacementTarget prior s (z q.1) (cache q.1) v)
      κ (Real.sqrt L) (κ/2) (3*κ/2)) := by
  have hmap : Measurable (fun q : H×(E×E) => (z q.1,cache q.1)) :=
    (hz.comp measurable_fst).prodMk (hc.comp measurable_fst)
  have ht := (measurable_meanDisplacementTarget prior s v).comp hmap
  exact measurableSet_falseDecision (measurable_meanDisplacementHistoryStatistic field hf s v a z cache hz hc) ht _ _ _ _

/-- Both false decisions are controlled by the actual vector estimate failure,
with the same stored cache and the prescribed half-tolerance margin. -/
theorem meanDisplacementHistory_falseDecision_le_vectorException (μ : Measure H) [IsFiniteMeasure μ]
    (prior : Measure E) [IsProbabilityMeasure prior] (field : ℝ → E → E)
    (s v a p c R κTail δ1 κTest L : ℝ) (hv : 0 < v) (z cache : H → E)
    (hmargin : ∀ᵐ h ∂μ, v⁻¹*meanDisplacementErrorBudget prior s (z h) (cache h) v a p c R κTail δ1 ≤ κTest*Real.sqrt L/2) :
    (μ.prod ((γ).prod γ)) (falseDecision
      (fun q : H×(E×E) => meanDisplacementStatistic field s (z q.1) (cache q.1) v a q.2)
      (fun q => meanDisplacementTarget prior s (z q.1) (cache q.1) v)
      κTest (Real.sqrt L) (κTest/2) (3*κTest/2)) ≤
    (μ.prod ((γ).prod γ)) (meanHistoryCoarseEstimateBad prior field (s+Real.log v) a p c R κTail δ1
      (fun h => cachedEulerPoint (z h) (cache h) v)) := by
  apply measure_mono_ae
  have hproj := Measure.quasiMeasurePreserving_fst (μ := μ) (ν := (γ).prod γ)
  filter_upwards [hproj.ae hmargin] with q hm
  intro hfalse
  by_contra hgood
  have he : ‖Oracle.coarseEstimate field (s+Real.log v) a (cachedEulerPoint (z q.1) (cache q.1) v) q.2.1 q.2.2 -
      Channel.posteriorMean prior (s+Real.log v) (cachedEulerPoint (z q.1) (cache q.1) v)‖ ≤
        meanDisplacementErrorBudget prior s (z q.1) (cache q.1) v a p c R κTail δ1 := le_of_not_gt hgood
  have herror := (meanDisplacementStatistic_error_le prior field s (z q.1) (cache q.1) v a hv q.2).trans
    (mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hv.le))
  have hdec := soundness_completeness_of_error _ _ κTest (Real.sqrt L) (κTest/2) (3*κTest/2)
    (κTest*Real.sqrt L/2) (herror.trans hm) (by ring_nf; exact le_rfl) (by ring_nf; exact le_rfl)
  rcases hfalse with hs | hc'
  · exact not_lt_of_ge (hdec.1 hs.1) hs.2
  · exact not_lt_of_ge (hdec.2 hc'.2) hc'.1

def meanDisplacementHistoryShift (v : ℝ) (z cache barX : H → E) (h : H) : E :=
  cachedEulerPoint (z h) (cache h) v - barX h

omit [MeasurableSpace H] [Fintype ι] in
theorem meanDisplacementHistory_point_eq (v : ℝ) (z cache barX : H → E) (h : H) :
    barX h + meanDisplacementHistoryShift v z cache barX h = cachedEulerPoint (z h) (cache h) v := by
  unfold meanDisplacementHistoryShift
  abel

/-- Both actual mean-test false decisions on the original fresh product law,
with all source posterior, geometry, and normalized score inputs explicit. -/
theorem meanDisplacementHistory_falseDecision_probability_le (μ : Measure H) [IsFiniteMeasure μ]
    (prior : Measure E) [IsProbabilityMeasure prior] (field : ℝ → E → E)
    (hf : Measurable (Function.uncurry field))
    (s v a p c K D R κTail δ0 δ1 κTest L Lret cRet Cnom T Bshift eps0 eps1 : ℝ)
    (hv : 0 < v) (ha : 0 < a) (hp : 2 ≤ p) (hc : 0 < c) (hK : 1 ≤ K) (hD : 2*K/c ≤ D)
    (hκ : 1 < κTail) (hsmall : a*p*D ≤ 1/32) (hR : 0 ≤ R)
    (hlikelihood : a*p*R^2 ≤ 1/4) (hcut : 8*K/c ≤ R^2)
    (hradius : κTail*Oracle.anchorErrorScale a p D ≤ R/4) (hraw : Oracle.queryScale a*δ0 ≤ R/4)
    (hδ0 : 0 < δ0) (hδ1 : 0 < δ1) (_hTest : 0 < κTest) (_hL : 0 < L)
    (hLret : 0 < Lret) (hcRet : 0 < cRet) (hCnom : 0 ≤ Cnom) (hT : 0 ≤ T) (hBshift : 0 ≤ Bshift)
    (z cache barX : H → E) (hz : Measurable z) (hcache : Measurable cache) (hb : Measurable barX)
    (hexp : ∀ᵐ h ∂μ, Integrable (fun y => Real.exp (c*Posterior.matchedMeanStatistic
      (cachedEulerPoint (z h) (cache h) v-Channel.posteriorMean prior (s+Real.log v) (cachedEulerPoint (z h) (cache h) v))
      (Channel.posteriorFluctuation prior (s+Real.log v) (cachedEulerPoint (z h) (cache h) v) y)))
      (Channel.posterior prior (s+Real.log v) (cachedEulerPoint (z h) (cache h) v)))
    (hbound : ∀ᵐ h ∂μ, (∫ y, Real.exp (c*Posterior.matchedMeanStatistic
      (cachedEulerPoint (z h) (cache h) v-Channel.posteriorMean prior (s+Real.log v) (cachedEulerPoint (z h) (cache h) v))
      (Channel.posteriorFluctuation prior (s+Real.log v) (cachedEulerPoint (z h) (cache h) v) y))
      ∂Channel.posterior prior (s+Real.log v) (cachedEulerPoint (z h) (cache h) v)) ≤ Real.exp K)
    (hmargin : ∀ᵐ h ∂μ, v⁻¹*meanDisplacementErrorBudget prior s (z h) (cache h) v a p c R κTail δ1 ≤ κTest*Real.sqrt L/2)
    (hanchorShift : ∀ᵐ h ∂μ, ‖meanDisplacementHistoryShift v z cache barX h‖^2/a ≤ cRet/Lret)
    (htrace : ∀ᵐ h ∂μ, a*Matrix.trace (Posterior.channelCovarianceMatrix prior (s+Real.log v) (barX h)) ≤ T)
    (hshift : ∀ᵐ h ∂μ, ‖Channel.posteriorMean prior (s+Real.log v) (cachedEulerPoint (z h) (cache h) v)-
      Channel.posteriorMean prior (s+Real.log v) (barX h)‖ ≤ Bshift)
    (hnum : ∀ᵐ h ∂μ, 2*‖meanDisplacementHistoryShift v z cache barX h‖^2/a+2*a*(R/2+Bshift)^2 ≤ cRet/Lret)
    (hnom : μ.map barX ≤ ENNReal.ofReal Cnom • Channel.outputLaw prior (s+Real.log v))
    (hint0 : Integrable (fun y => ‖meanHistoryScoreError prior field (s+Real.log v-Real.log (Oracle.queryScale a)) y‖^2)
      (Channel.outputLaw prior (s+Real.log v-Real.log (Oracle.queryScale a))))
    (_heps0 : 0 ≤ eps0)
    (herr0 : (∫ y, ‖meanHistoryScoreError prior field (s+Real.log v-Real.log (Oracle.queryScale a)) y‖^2
      ∂Channel.outputLaw prior (s+Real.log v-Real.log (Oracle.queryScale a))) ≤ eps0)
    (hint1 : Integrable (fun y => ‖meanHistoryScoreError prior field (s+Real.log v+Real.log (Oracle.queryScale a)) y‖^2)
      (Channel.outputLaw prior (s+Real.log v+Real.log (Oracle.queryScale a))))
    (_heps1 : 0 ≤ eps1)
    (herr1 : (∫ y, ‖meanHistoryScoreError prior field (s+Real.log v+Real.log (Oracle.queryScale a)) y‖^2
      ∂Channel.outputLaw prior (s+Real.log v+Real.log (Oracle.queryScale a))) ≤ eps1) :
    (μ.prod ((γ).prod γ)) (falseDecision
      (fun q : H×(E×E) => meanDisplacementStatistic field s (z q.1) (cache q.1) v a q.2)
      (fun q => meanDisplacementTarget prior s (z q.1) (cache q.1) v)
      κTest (Real.sqrt L) (κTest/2) (3*κTest/2)) ≤
      2*μ univ*(ENNReal.ofReal κTail)^(-p)+2*μ univ*ENNReal.ofReal (Real.exp (-Lret/(2*cRet)))+
      ENNReal.ofReal (Cnom*Real.exp (1+cRet/(2*Lret))) * ENNReal.ofReal eps0 / ENNReal.ofReal (δ0^2)+
      ENNReal.ofReal (Cnom*Real.exp (1+cRet/(2*Lret)+T/2)) * ENNReal.ofReal eps1 / ENNReal.ofReal (δ1^2) := by
  let Δ := meanDisplacementHistoryShift v z cache barX
  have hΔ : Measurable Δ := by unfold Δ meanDisplacementHistoryShift cachedEulerPoint; fun_prop
  have he : (fun h => barX h+Δ h) = (fun h => cachedEulerPoint (z h) (cache h) v) :=
    funext (meanDisplacementHistory_point_eq v z cache barX)
  have hexp' := hexp
  have hbound' := hbound
  have hshift' := hshift
  have hpnt : ∀ h, barX h+Δ h = cachedEulerPoint (z h) (cache h) v :=
    meanDisplacementHistory_point_eq v z cache barX
  simp_rw [← hpnt] at hexp' hbound' hshift'
  have hvec := meanHistoryCoarseEstimate_error_probability_le μ prior field hf
    (s+Real.log v) a p c K D R κTail δ0 δ1 Lret cRet Cnom T Bshift eps0 eps1
    ha hp hc hK hD hκ hsmall hR hlikelihood hcut hradius hraw hδ0 hδ1 hLret hcRet hCnom hT hBshift
    barX Δ hb hΔ hexp' hbound' hanchorShift htrace hshift' hnum hnom hint0 herr0 hint1 herr1
  rw [he] at hvec
  exact (meanDisplacementHistory_falseDecision_le_vectorException μ prior field s v a p c R κTail δ1 κTest L hv z cache hmargin).trans hvec

end SqrtDiffusion.Tests
