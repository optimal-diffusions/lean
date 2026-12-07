import SqrtDiffusion.November.SpacetimeDynkinMean

open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal ContDiff
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

def dynkinTimeDerivative (φ : ℝ × E → ℝ) (p : ℝ × E) : ℝ := fderiv ℝ φ p (1,0)

theorem dynkin_slice_derivatives (φ : ℝ × E → ℝ) (hf : ContDiff ℝ 2 φ) (r : ℝ) (z v w : E) :
    fderiv ℝ (fun y ↦ φ (r,y)) z v = fderiv ℝ φ (r,z) (0,v) ∧
    fderiv ℝ (fderiv ℝ (fun y ↦ φ (r,y))) z v w = fderiv ℝ (fderiv ℝ φ) (r,z) (0,v) (0,w) := by
  let L := ContinuousLinearMap.inr ℝ ℝ E
  have eq (y : E) : fderiv ℝ (fun t ↦ φ (r,t)) y = (fderiv ℝ φ (r,y)).comp L :=
    (((hf.differentiable (by norm_num)) (r,y)).hasFDerivAt.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) r y)).fderiv
  refine ⟨congrArg (fun l : E →L[ℝ] ℝ ↦ l v) (eq z),?_⟩
  have hc : ContDiff ℝ 1 (fderiv ℝ φ) := hf.fderiv_right (by norm_num)
  have hd := ((hc.differentiable one_ne_zero (r,z)).hasFDerivAt.comp z (hasFDerivAt_prodMk_right (𝕜 := ℝ) r z)).clm_comp
    (hasFDerivAt_const L z)
  rw [show fderiv ℝ (fun y ↦ φ (r,y)) = fun y ↦ (fderiv ℝ φ (r,y)).comp L from funext eq]
  dsimp only [Function.comp_apply] at hd
  rw [hd.fderiv]
  simp [L,ContinuousLinearMap.comp_apply]

theorem frozenDynkinGenerator_spacetime (π₀ : Measure E) [IsProbabilityMeasure π₀] (η : ℝ)
    (φ : ℝ × E → ℝ) (hf : ContDiff ℝ 2 φ) (r u : ℝ) (z : E) :
    frozenDynkinGenerator π₀ η φ r (u,z) =
      fderiv ℝ φ (r,z) (0,reverseDrift π₀ η u z)+η*∑ i,
        fderiv ℝ (fderiv ℝ φ) (r,z) (0,EuclideanSpace.basisFun ι ℝ i) (0,EuclideanSpace.basisFun ι ℝ i) := by
  unfold frozenDynkinGenerator channelGenerator compactTestLaplacian
  rw [(dynkin_slice_derivatives φ hf r z _ 0).1]
  congr 2
  apply Finset.sum_congr rfl
  exact fun i _ ↦ (dynkin_slice_derivatives φ hf r z _ _).2

theorem regularDynkinTest_of_compact (π₀ : Measure E) [IsProbabilityMeasure π₀] (h₂ : MemLp id 2 π₀)
    (η : ℝ) (φ : ℝ × E → ℝ) (hf : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    RegularDynkinTest π₀ η φ (dynkinTimeDerivative φ) := by
  have cs : Continuous (fderiv ℝ φ) := hf.continuous_fderiv (by norm_num)
  have ss : ContDiff ℝ 1 (fderiv ℝ φ) := hf.fderiv_right (by norm_num)
  have ct : Continuous (dynkinTimeDerivative φ) := cs.clm_apply continuous_const
  let G := frozenDynkinGenerator π₀ η φ
  have cG : Continuous G.uncurry := by
    let q := fun p : ℝ × ℝ × E ↦ (p.1,p.2.2)
    have cq : Continuous q := continuous_fst.prodMk continuous_snd.snd
    have cd : Continuous (fun p : ℝ × ℝ × E ↦ reverseDrift π₀ η p.2.1 p.2.2) := (continuous_reverseDrift_joint π₀ h₂ η).comp continuous_snd
    have cc := (cs.comp cq).clm_apply ((continuous_const (y := (0:ℝ))).prodMk cd)
    have ch := (ss.continuous_fderiv one_ne_zero).comp cq
    have h := cc.add ((continuous_const (y := η)).mul (continuous_finsetSum (s := Finset.univ)
      (fun (i : ι) _ ↦ (ch.clm_apply (continuous_const (y := ((0:ℝ),EuclideanSpace.basisFun ι ℝ i)))).clm_apply
        (continuous_const (y := ((0:ℝ),EuclideanSpace.basisFun ι ℝ i))))))
    convert h using 1
    funext p
    exact frozenDynkinGenerator_spacetime π₀ η φ hf _ _ _
  refine ⟨hf.continuous,ct,?_,?_,?_,cG,hf.continuous.bounded_above_of_compact_support hc,
    ct.bounded_above_of_compact_support (hc.fderiv_apply ℝ (1,0)),?_⟩
  · intro r z
    exact (((hf.differentiable (by norm_num) (r,z)).hasFDerivAt.comp r (hasFDerivAt_prodMk_left (𝕜 := ℝ) r z)).hasDerivAt)
  · intro r
    exact hf.comp (contDiff_const.prodMk contDiff_id)
  · intro r
    apply HasCompactSupport.of_support_subset_isCompact (hc.image continuous_snd)
    intro z hz
    exact ⟨(r,z),(show (r,z) ∈ closure (Function.support φ) from subset_closure (show (r,z) ∈ Function.support φ from hz)),rfl⟩
  · intro a b _
    have cd : Continuous (fun p : ℝ × (ℝ × E) ↦ G p.2.1 (p.1,p.2.2)) :=
      cG.comp (continuous_snd.fst.prodMk (continuous_fst.prodMk continuous_snd.snd))
    obtain ⟨C,hC⟩ := (isCompact_Icc (a := a) (b := b) |>.prod hc).bddAbove_image cd.norm.continuousOn
    refine ⟨max C 0, fun r u z hu ↦ ?_⟩
    by_cases hz : (r,z) ∈ tsupport φ
    · exact (hC (mem_image_of_mem _ (show (u,(r,z)) ∈ Icc a b ×ˢ tsupport φ from ⟨hu,hz⟩))).trans (le_max_left _ _)
    · have h1 := fderiv_of_notMem_tsupport ℝ hz
      have h2 := fderiv_of_notMem_tsupport ℝ (fun h2 ↦ hz (tsupport_fderiv_subset (f := φ) ℝ h2))
      rw [frozenDynkinGenerator_spacetime π₀ η φ hf r u z,h1,h2]
      simp

end SqrtDiffusion.November
