import SqrtDiffusion.November.RebuiltGeneratorAbsolute
import SqrtDiffusion.Channel.FisherDomination

open MeasureTheory ProbabilityTheory Set Real
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

private theorem drift_envelope {D rate W β F H V A J B gen : ℝ}
    (dp : 0<D) (rp : 0≤rate) (wp : 0≤W) (sp : 0≤β) (sb : β≤rate*W)
    (fp : 0≤F) (fh : F≤H) (ap : 0≤A) (bundle : H+|V|+A≤B)
    (genbd : |gen|≤J+F^2+62*H+126*A) :
    |W*gen+V*β*F|≤W*J+(188+(1+rate)*D)*(W*(B+B^2/D)) := by
  have hp := fp.trans fh
  have hb : H≤B := by linarith only [ap,bundle,abs_nonneg V]
  have fb := fh.trans hb
  have bp := hp.trans hb
  have ab : A≤B := by linarith only [hp,bundle,abs_nonneg V]
  have vb : |V|≤B := by linarith only [hp,bundle,ap]
  have sq := pow_le_pow_left₀ fp fb 2
  have cross := mul_le_mul vb fb fp bp
  have c : |V*β*F|≤(rate*W)*B^2 := by
    rw [abs_mul,abs_mul,abs_of_nonneg fp,abs_of_nonneg sp]
    calc
      |V| *β*F = β*(|V| *F) := by ring
      _ ≤ (rate*W)*(B*B) := mul_le_mul sb cross (mul_nonneg (abs_nonneg _) fp) (mul_nonneg rp wp)
      _ = _ := by ring
  have dg := mul_le_mul_of_nonneg_left genbd wp
  have idiv : (B^2/D)*D=B^2 := by field_simp
  have bound := abs_add_le (W*gen) (V*β*F)
  rw [abs_mul,abs_of_nonneg wp] at bound
  have bx : 0≤B^2/D := div_nonneg (sq_nonneg B) dp.le
  nlinarith only [dg,c,bound,mul_le_mul_of_nonneg_left sq wp,mul_le_mul_of_nonneg_left hb wp,
    mul_le_mul_of_nonneg_left ab wp,congrArg (fun k : ℝ ↦ W*k) idiv,
    congrArg (fun k : ℝ ↦ rate*W*k) idiv,mul_nonneg wp bx,mul_nonneg (mul_nonneg dp.le wp) bp,
    mul_nonneg (mul_nonneg (mul_nonneg rp dp.le) wp) bp]

/-- Both absolute-integrability assertions of PrefixDynamics follow from the
physical deterministic-time marginals. No forward balance or Stein estimate
is used. The Fisher term uses the Gaussian fourth ambient moment only for
finiteness. -/
theorem rebuilt_prefix_integrability (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D₀ η a b s δ d q rate t : ℝ} (hD₀ : 0≤D₀) (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D₀)
    (hη : 0≤η) (hu : η≤1) (hab : a≤b) (hs : 0<s) (prec : s^2=1-(1/64:ℝ))
    (hδ : 0<δ) (endTime : b≤-log δ/2) (hd : intrinsicDimension (Fintype.card ι) δ π₀.support≤d)
    (hq : 0≤q) (hr : 0≤rate) (ht : t∈Icc 0 (b-a)) :
    let f := rebuiltPhysicalFields π₀ hD₀ hm hη hab s
    let P := (outputLaw π₀ a).prod (vectorPathLaw hab ι)
    let Z := fun u p ↦ forcingExtension hab (reverseSolutionPath π₀ hD₀ hm hη hab p) u
    let μ := (volume.restrict (Ioc 0 t)).prod P
    (∀ u ∈ Icc a b,P.map (Z u)=outputLaw π₀ u) →
    Integrable (fun y : ℝ × (E × VectorPath a b ι) ↦ f.weight rate q y.1 y.2*f.fisher y.1 y.2) μ ∧
    Integrable (Function.uncurry (f.drift rate q)) μ := by
  intro f P Z μ law
  let Ω := E × VectorPath a b ι
  let B := f.envelope
  let D := 4096*(d+q)
  let W := f.weight rate q
  let J := f.fisher
  let X := fun r p ↦ W r p*(B r p+(B r p)^2/D)
  have d1 := (one_le_intrinsicDimension (Fintype.card ι) δ π₀.support).trans hd
  have dp : 0<D := by dsimp only [D];linarith only [d1,hq]
  have dat := rebuilt_path_data π₀ hD₀ hm hη hu hab hs prec
  have time : Continuous (fun y : ℝ × Ω ↦ a+y.1) := continuous_const.add continuous_fst
  let T := projIcc a b hab
  have ct : Continuous T := continuous_projIcc
  let ev : VectorPath a b ι × Icc a b → E := fun y ↦ y.1 y.2
  have ce : Continuous ev := continuous_eval
  have cp : Continuous (fun y : ℝ × Ω ↦ (reverseSolutionPath π₀ hD₀ hm hη hab y.2,T (a+y.1))) :=
    ((continuous_reverseSolutionPath π₀ hD₀ hm hη hab).comp continuous_snd).prodMk (ct.comp time)
  have space := ce.comp cp
  have data := time.prodMk space
  have mj := (measurable_posteriorFisherInformation π₀).comp data.measurable
  have h₂ := memLp_prior_of_nn_moment π₀ hm
  have mV := (occupation_contDiff_potential π₀ h₂ (1/64) s).continuous.measurable.comp data.measurable
  have mg := (continuous_occupationGenerator π₀ h₂ η (1/64) s).measurable.comp data.measurable
  let S := fun r p ↦ ∫ v in 0..r,f.speed v p
  have cs p : Continuous (fun r ↦ S r p) := (intervalIntegral.differentiable_integral_of_continuous (a := (0:ℝ)) (dat.2.1 p)).continuous
  have ms := measurable_uncurry_of_continuous_of_measurable cs (fun r ↦ measurable_covariance_occupation f.speed dat.1 r)
  have mw : Measurable (Function.uncurry W) := ((ms.const_mul rate).min measurable_const).exp
  have mβ : Measurable (Function.uncurry (f.slope rate q)) := (mw.const_mul rate).ite
    (measurableSet_lt (ms.const_mul rate) measurable_const) measurable_const
  have mdrift : Measurable (Function.uncurry (f.drift rate q)) :=
    (mw.mul mg).add ((mV.mul mβ).mul dat.1)
  have wp r p : 0≤W r p := (exp_pos _).le
  have wmax r p : W r p≤exp (2*q) := exp_le_exp.mpr (min_le_right _ _)
  have jp r p : 0≤J r p := posteriorFisherInformation_nonneg π₀ _ _
  have imW (r : ℝ) : Measurable (W r) := by
    have fix : Measurable (fun p : Ω ↦ (r,p)) := measurable_const.prodMk measurable_id
    have res := mw.comp fix
    exact res
  have iw r : Integrable (W r) P := (integrable_const (exp (2*q))).mono' (imW r).aestronglyMeasurable
    (ae_of_all _ fun p ↦ (Real.norm_of_nonneg (wp r p)).le.trans (wmax r p))
  have inT r (mem : r∈Icc 0 t) : r∈Icc 0 (b-a) := ⟨mem.1,mem.2.trans ht.2⟩
  have inI r (mem : r∈Icc 0 t) : a+r∈Icc a b := by
    have m := inT r mem
    constructor <;> linarith only [m.1,m.2]
  let K := 10*∫ g : E,‖g‖^4 ∂stdGaussian E
  have rowJ r (mem : r∈Icc 0 t) : Integrable (J r) P ∧ (∫ p,J r p ∂P)≤K := by
    let u := a+r
    have fixed : Continuous (fun p : Ω ↦ (r,p)) := continuous_const.prodMk continuous_id
    have state := (space.comp fixed).measurable
    have mz : Measurable (Z u) := state
    have mt : Measurable (fun x : E ↦ (u,x)) := measurable_const.prodMk measurable_id
    have m := (measurable_posteriorFisherInformation π₀).comp mt
    have eq := law u (inI r mem)
    have i : Integrable (posteriorFisherInformation π₀ u) (P.map (Z u)) := eq ▸ integrable_posteriorFisherInformation π₀ u
    refine ⟨i.comp_measurable mz,?_⟩
    change (∫ p,posteriorFisherInformation π₀ u (Z u p) ∂P)≤_
    rw [←integral_map (f := posteriorFisherInformation π₀ u) mz.aemeasurable m.aestronglyMeasurable,eq]
    exact integral_posteriorFisherInformation_le_gaussian_fourth π₀ u
  have ij := (rebuilt_spacetime_budget P t ht.1 J mj (fun _ ↦ K) intervalIntegrable_const
    (fun r _ p ↦ jp r p) rowJ).1
  have iWJ := ij.bdd_mul mw.aestronglyMeasurable (c := exp (2*q))
    (ae_of_all _ (fun y ↦ (Real.norm_of_nonneg (wp y.1 y.2)).le.trans (wmax y.1 y.2)))
  change Integrable (fun y : ℝ × Ω ↦ W y.1 y.2*J y.1 y.2) μ at iWJ
  have xp r p : 0≤X r p := by
    obtain ⟨hf,fh,ha,b,-,-⟩ := dat.2.2.2 r p
    exact mul_nonneg (wp r p) (add_nonneg ((add_nonneg (add_nonneg (hf.trans fh) (abs_nonneg _)) ha).trans b)
      (div_nonneg (sq_nonneg _) dp.le))
  have xrow r (mem : r∈Icc 0 t) := rebuilt_path_budget π₀ hD₀ hm hη hu hab hs prec hδ endTime hd hq hr r (inT r mem) (law _ (inI r mem))
  have xmean r (mem : r∈Icc 0 t) : Integrable (X r) P ∧ (∫ p,X r p ∂P)≤7*D*exp (2*q) := by
    have w := integral_mono (iw r) (integrable_const (exp (2*q))) (wmax r)
    simpa using And.intro (xrow r mem).1 ((xrow r mem).2.trans (mul_le_mul_of_nonneg_left w (show 0≤7*D by positivity)))
  have mX : Measurable (Function.uncurry X) := mw.mul (dat.2.2.1.add ((dat.2.2.1.pow_const 2).div_const D))
  have iX := (rebuilt_spacetime_budget P t ht.1 X mX (fun _ ↦ 7*D*exp (2*q)) intervalIntegrable_const
    (fun r _ ↦ xp r) xmean).1
  refine ⟨iWJ,(iWJ.add (iX.const_mul (188+(1+rate)*D))).mono' mdrift.aestronglyMeasurable ?_⟩
  filter_upwards with y
  obtain ⟨hf,fh,ha,b,-,-⟩ := dat.2.2.2 y.1 y.2
  have β : 0≤f.slope rate q y.1 y.2 ∧ f.slope rate q y.1 y.2≤rate*W y.1 y.2 := by
    unfold RebuiltOccupationFields.slope
    split
    · exact ⟨mul_nonneg hr (wp _ _),le_rfl⟩
    · exact ⟨le_rfl,mul_nonneg hr (wp _ _)⟩
  have gen := rebuilt_generator_absolute π₀ h₂ hη hu hs prec (a+y.1) (Z (a+y.1) y.2)
  have eg : (f.speed y.1 y.2)^2=covarianceEnergy π₀ (a+y.1) (Z (a+y.1) y.2) := sq_sqrt (covarianceEnergy_nonneg π₀ _ _)
  change |f.generator y.1 y.2| ≤ J y.1 y.2 + _ + 62*f.trace y.1 y.2+126*f.tilted y.1 y.2 at gen
  rw [←eg] at gen
  exact drift_envelope dp hr (wp _ _) β.1 β.2 hf fh ha b gen

end SqrtDiffusion.November
