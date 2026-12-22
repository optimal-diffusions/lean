import SqrtDiffusion.CurrentUpper.GuideFundamental
import SqrtDiffusion.CurrentUpper.PredictorPath

/-! Genuine absolute continuity and the canonical AE derivative of the
literal right-cell predictor, with no accuracy assumption. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory Set Filter
open SqrtDiffusion.Algorithm SqrtDiffusion.Simulation.OneCoin
open SqrtDiffusion.Predictor SqrtDiffusion.Predictor.NovemberCausal
open scoped BigOperators Topology

theorem vector_primitive_absolutelyContinuous {d : ℕ} {h : ℝ}
    (v : ℝ → E d) (hi : IntervalIntegrable v volume 0 h) :
    AbsolutelyContinuousOnInterval (fun t => ∫ u in (0:ℝ)..t,v u) 0 h := by
  let component:=fun (i : Fin d) (t : ℝ) =>
    (∫ u in (0:ℝ)..t,v u i) • (PiLp.single 2 i (1:ℝ) : E d)
  have hc (i : Fin d) : AbsolutelyContinuousOnInterval (component i) 0 h := by
    have hi' : IntervalIntegrable (fun u => v u i) volume 0 h:=
      intervalIntegrable_iff.mpr ((EuclideanSpace.proj (𝕜:=ℝ) i).integrable_comp hi.def')
    have hs:=hi'.absolutelyContinuousOnInterval_intervalIntegral (c:=0) (by simp)
    have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => (PiLp.single 2 i (1:ℝ) : E d)) 0 h:=
      (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => (PiLp.single 2 i (1:ℝ) : E d))).contDiffOn.absolutelyContinuousOnInterval
    exact hs.smul hconst
  have hall (s : Finset (Fin d)) : AbsolutelyContinuousOnInterval (fun t => ∑ i∈s,component i t) 0 h := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using
        (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => (0:E d))).contDiffOn.absolutelyContinuousOnInterval
    | @insert i s his ih =>
      apply ((hc i).add ih).congr
      intro t _
      simp only [Finset.sum_insert his,Pi.add_apply]
  apply (hall Finset.univ).congr
  intro t ht
  apply PiLp.ext
  intro i
  have hp:=(EuclideanSpace.proj (𝕜:=ℝ) i).intervalIntegral_comp_comm
    (hi.mono_set (uIcc_subset_uIcc_left ht))
  change (∫ u in (0:ℝ)..t,v u i)=(∫ u in (0:ℝ)..t,v u) i at hp
  change (EuclideanSpace.proj (𝕜:=ℝ) i) (∑ j,component j t)=_
  rw [map_sum]
  change (∑ j,(component j t) i)=_
  simpa [component,PiLp.single_apply,Pi.single_apply] using hp

theorem ac_of_panel_primitive {d : ℕ} {h : ℝ} (hh : 0<h)
    (f v : ℝ → E d) (z : E d) (hi : IntervalIntegrable v volume 0 h)
    (hrep : ∀ t∈Icc (0:ℝ) h,f t=z+∫ u in (0:ℝ)..t,v u) :
    AbsolutelyContinuousOnInterval f 0 h ∧
      (∀ᵐ t : ℝ,t∈Icc (0:ℝ) h → intervalACDerivative h f t=v t) := by
  have hpAC:=vector_primitive_absolutelyContinuous v hi
  have hzAC : AbsolutelyContinuousOnInterval (fun _ : ℝ => z) 0 h:=
    (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => z)).contDiffOn.absolutelyContinuousOnInterval
  constructor
  · apply (hzAC.add hpAC).congr
    intro t ht
    rw [uIcc_of_le hh.le] at ht
    exact (hrep t ht).symm
  · have hne0 : ∀ᵐ t : ℝ ∂volume,t≠0:=by simp [ae_iff]
    have hneh : ∀ᵐ t : ℝ ∂volume,t≠h:=by simp [ae_iff]
    filter_upwards [hi.ae_hasDerivAt_integral,hne0,hneh] with t ht ht0 hth htI
    have hIoo : t∈Ioo (0:ℝ) h:=⟨lt_of_le_of_ne htI.1 (Ne.symm ht0),lt_of_le_of_ne htI.2 hth⟩
    have he : f=ᶠ[𝓝 t] (fun r => z+∫ u in (0:ℝ)..r,v u) := by
      filter_upwards [Ioo_mem_nhds hIoo.1 hIoo.2] with r hr
      exact hrep r ⟨hr.1.le,hr.2.le⟩
    have hd := (he.hasDerivAt_iff).mpr
      ((ht (by simpa only [uIcc_of_le hh.le] using htI) 0 (by simp)).const_add z)
    rw [intervalACDerivative,indicator_of_mem htI]
    apply PiLp.ext
    intro i
    exact ((EuclideanSpace.proj (𝕜:=ℝ) i).hasFDerivAt.comp_hasDerivAt t hd).deriv

theorem source_predictor_absolutelyContinuous {d : ℕ} {h : ℝ} (hh : 0<h)
    {m J r : ℕ} (hm : 0<m) (hr : 2*r^2≤m) (z cache : E d)
    (oracle : ℕ → E d → E d) :
    let mesh:=squareMesh h m J r hm hr
    let W:=squareWeights h m J r hm hr
    let raw:=sourceOracle mesh cache oracle
    let N:=(J+1)*m
    let point:=sourceRightGlue mesh.time (causalPoint mesh W z cache raw) z N
    let speed:=sourceRightGlue mesh.time (causalVelocity mesh W z cache raw) 0 N
    point 0=z ∧ AbsolutelyContinuousOnInterval point 0 h ∧
      (∀ᵐ t : ℝ,t∈Icc (0:ℝ) h → intervalACDerivative h point t=speed t) := by
  intro mesh W raw N point speed
  have hterminal : mesh.time N=h:=elapsedTime_terminal h J hm
  have hi:=source_physical_prefix_fundamental hh hm hr z cache oracle N h hh.le hterminal.symm.le
  have hrep (t : ℝ) (ht : t∈Icc (0:ℝ) h) : point t=z+∫ u in (0:ℝ)..t,speed u := by
    have H:=source_physical_prefix_fundamental hh hm hr z cache oracle N t ht.1 (ht.2.trans_eq hterminal.symm)
    rw [H.2]
    abel
  refine ⟨?_,ac_of_panel_primitive hh point speed z hi.1 hrep⟩
  simpa only [intervalIntegral.integral_same,add_zero] using hrep 0 ⟨le_rfl,hh.le⟩

end SqrtDiffusion.CurrentUpper
