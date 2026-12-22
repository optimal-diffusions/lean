import SqrtDiffusion.CurrentMatching.Picard.Prefix
import Mathlib.Analysis.Normed.Module.Convex

/-! Compactness yields an actual rectangular neighborhood of the whole
closed time domain. Earlier partitions remain nonzero throughout it. -/
noncomputable section
open MeasureTheory Set Metric SqrtDiffusion.Posterior
open scoped Topology
namespace SqrtDiffusion.CurrentMatching.Picard
set_option maxHeartbeats 1600000
open SqrtDiffusion.Predictor.NovemberCausal
variable {ι : Type} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

theorem picard_prefix_neighborhood (s : ℝ) (z : EuclideanSpace ℝ ι) (T : Set ℂ)
    (hCompact : IsCompact T) (hConvex : Convex ℝ T) (h0 : (0:ℂ)∈T) (k : ℕ)
    (hDamp : ∀ t∈T, 0<((Complex.exp t)^2).re)
    (hPart : ∀ j<k, ∀ t∈T, channelComplexTiltPartition prior s z (t,centeredPicardIterate prior s z j t)≠0) :
    ∃ U : Set (EuclideanSpace ℝ ι), ∃ V : Set ℂ,
      IsOpen U ∧ IsOpen V ∧ z∈U ∧ T⊆V ∧ Convex ℝ V ∧ (0:ℂ)∈V ∧
      (∀ x∈U, ∀ t∈V, 0<((Complex.exp t)^2).re ∧
        ∀ j<k, channelComplexTiltPartition prior s x (t,centeredPicardIterate prior s x j t)≠0) ∧
      (∀ x∈U, ∀ j≤k, DifferentiableOn ℂ (centeredPicardIterate prior s x j) V) ∧
      (∀ j≤k, ContDiffOn ℝ 1 (fun q : EuclideanSpace ℝ ι × ℂ =>
        centeredPicardIterate prior s q.1 j q.2) (U×ˢV)) := by
  have hRad (t : ℂ) (ht : t∈T) (r : ℝ) (hr : r∈Icc (0:ℝ) 1) : (r:ℂ)*t∈T := by
    simpa only [smul_zero,zero_add,Complex.real_smul] using
      hConvex h0 ht (sub_nonneg.mpr hr.2) hr.1 (show 1-r+r=1 by ring)
  let W : Set (EuclideanSpace ℝ ι × ℂ) := {q | 0<((Complex.exp q.2)^2).re ∧
    ∀ j : Fin k, channelComplexTiltPartition prior s q.1 (q.2,centeredPicardIterate prior s q.1 j q.2)≠0}
  have hLocal (t : ℂ) (ht : t∈T) : (z,t)∈interior W := by
    have hTime : ∀ᶠ q : EuclideanSpace ℝ ι × ℂ in 𝓝 (z,t), 0<((Complex.exp q.2)^2).re :=
      (isOpen_lt continuous_const ((Complex.continuous_re.comp ((Complex.continuous_exp.comp continuous_snd).pow 2)))).mem_nhds (hDamp t ht)
    have hPrior (j : Fin k) : ∀ᶠ q : EuclideanSpace ℝ ι × ℂ in 𝓝 (z,t),
        channelComplexTiltPartition prior s q.1 (q.2,centeredPicardIterate prior s q.1 j q.2)≠0 := by
      let v := (t,centeredPicardIterate prior s z j t)
      have hIter := contDiffAt_centeredPicardIterate_joint prior s z T k hRad hDamp hPart j j.isLt.le t ht
      have hPar : ContDiffAt ℝ 1 (fun q : EuclideanSpace ℝ ι × ℂ =>
          (q.1,(q.2,centeredPicardIterate prior s q.1 j q.2))) (z,t) :=
        contDiffAt_fst.prodMk (contDiffAt_snd.prodMk hIter)
      have hCoeff := (contDiffAt_channelAbsolutePriorCoefficients prior s z v).comp (z,t) hPar
      have hDomain : channelAbsolutePriorCoefficients prior s z v∈priorPointDomain prior s := by
        refine ⟨?_,(channelComplexTiltPartition_ne_zero_iff_absolute prior s z v).1 (hPart j j.isLt t ht)⟩
        change 0<(((Complex.exp t)^2)/2).re
        rw [show (2:ℂ)=((2:ℝ):ℂ) by norm_num,Complex.div_ofReal_re]
        exact div_pos (hDamp t ht) (by norm_num)
      have hNear := hCoeff.continuousAt ((isOpen_priorPointDomain prior s).mem_nhds hDomain)
      filter_upwards [hNear] with q hq
      exact (channelComplexTiltPartition_ne_zero_iff_absolute prior s q.1 _).2 hq.2
    exact mem_interior_iff_mem_nhds.mpr (hTime.and (Filter.eventually_all.mpr hPrior))
  have hSet : ({z} : Set (EuclideanSpace ℝ ι))×ˢT⊆interior W := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    have hx' : x=z := mem_singleton_iff.mp hx
    subst x
    exact hLocal t ht
  obtain ⟨U,V,hU,hV,hzU,hTV,hTube⟩ := generalized_tube_lemma isCompact_singleton hCompact isOpen_interior hSet
  obtain ⟨ε,hε,hThick⟩ := hCompact.exists_thickening_subset_open hV hTV
  let V' := thickening ε T
  have hVV : T⊆V' := self_subset_thickening hε T
  have hV' : IsOpen V' := isOpen_thickening
  have hConv : Convex ℝ V' := hConvex.thickening ε
  have hZero : (0:ℂ)∈V' := hVV h0
  have hValid (x : EuclideanSpace ℝ ι) (hx : x∈U) (t : ℂ) (ht : t∈V') :
      0<((Complex.exp t)^2).re ∧∀ j<k, channelComplexTiltPartition prior s x (t,centeredPicardIterate prior s x j t)≠0 := by
    have H : (x,t)∈W := interior_subset (hTube ⟨hx,hThick ht⟩)
    exact ⟨H.1,fun j hj => H.2 ⟨j,hj⟩⟩
  have hRad' (t : ℂ) (ht : t∈V') (r : ℝ) (hr : r∈Icc (0:ℝ) 1) : (r:ℂ)*t∈V' := by
    simpa only [smul_zero,zero_add,Complex.real_smul] using
      hConv hZero ht (sub_nonneg.mpr hr.2) hr.1 (show 1-r+r=1 by ring)
  refine ⟨U,V',hU,hV',hzU (mem_singleton z),hVV,hConv,hZero,hValid,?_,?_⟩
  · intro x hx j
    induction j with
    | zero => intro _; exact fun _ _ => differentiableWithinAt_const _
    | succ j ih =>
        intro hj
        apply differentiableOn_centeredPicardStep prior s x _ V' hV' hRad' (ih (by omega))
        intro t ht
        exact ⟨(hValid x hx t ht).1,(hValid x hx t ht).2 j (by omega)⟩
  · intro j hj q hq
    exact (contDiffAt_centeredPicardIterate_joint prior s q.1 V' k hRad'
      (fun t ht => (hValid q.1 hq.1 t ht).1)
      (fun n hn t ht => (hValid q.1 hq.1 t ht).2 n hn) j hj q.2 hq.2).contDiffWithinAt

end SqrtDiffusion.CurrentMatching.Picard
