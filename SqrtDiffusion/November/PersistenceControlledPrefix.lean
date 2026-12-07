import SqrtDiffusion.November.PersistenceGridComparison

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Inverting the innovation density under the perturbed driving law
cancels a predictable translation without looking at future controls. -/
theorem window_shift_cancellation (v : E) (φ : E → ℝ≥0∞) (mφ : Measurable φ) :
    (∫⁻ g,windowExp (-(inner ℝ v g+‖v‖^2/2))*φ (g+v) ∂stdGaussian E)=∫⁻ g,φ g ∂stdGaussian E := by
  let ψ := fun y => windowExp (-(inner ℝ v y-‖v‖^2/2))*φ y
  have mψ : Measurable ψ := by dsimp [ψ,windowExp];fun_prop
  have pull := window_shiftedGaussian_test v ψ mψ
  have sub (g : E) : inner ℝ v (g+v)-‖v‖^2/2=inner ℝ v g+‖v‖^2/2 := by
    rw [inner_add_right,real_inner_self_eq_norm_sq];ring
  have inv (x : ℝ) : windowExp x*windowExp (-x)=1 := by rw [←windowExp_add,add_neg_cancel];simp [windowExp]
  simpa only [ψ,sub,←mul_assoc,inv,one_mul] using pull

/-- Prefix Y is the centered, clock-rescaled endpoint; L is its driving
likelihood ledger under the controlled probability. The test identity
identifies the compensated endpoint law even with hidden Brownian history. -/
def WindowControlledPrefix {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Y : Ω → E)
    (L : Ω → ℝ) (a V : ℝ) : Prop :=
  (∀ φ : E → ℝ≥0∞, Measurable φ → (∫⁻ w,windowExp (-(L w))*φ (Y w) ∂μ) =
    ∫⁻ g,φ (sqrt a • g) ∂stdGaussian E) ∧
  ∀ q : ℝ,0≤q → (∫⁻ w,windowExp (q*L w) ∂μ)≤windowExp ((q^2+q)*V/2)

theorem window_controlled_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    WindowControlledPrefix (ι:=ι) μ (fun _ => 0) (fun _ => 0) 0 0 := by
  constructor <;> simp [windowExp]

theorem window_controlled_extend {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y v g : Ω → E) (L : Ω → ℝ) (mY : Measurable Y) (mL : Measurable L) (mv : Measurable v)
    (mg : Measurable g) (glaw : μ.map g=stdGaussian E)
    (fresh : IndepFun (fun w => (Y w,L w,v w)) g μ)
    {a V b c : ℝ} (ha : 0≤a) (hb : 0≤b) (cap : ∀ w,‖v w‖^2≤c)
    (prev : WindowControlledPrefix μ Y L a V) :
    WindowControlledPrefix μ (fun w => Y w+sqrt b • (g w+v w))
      (fun w => L w+(inner ℝ (v w) (g w)+‖v w‖^2/2)) (a+b) (V+c) := by
  let X := fun w => (Y w,L w,v w)
  have mX : Measurable X := mY.prodMk (mL.prodMk mv)
  have joint := (indepFun_iff_map_prod_eq_prod_map_map mX.aemeasurable mg.aemeasurable).mp fresh
  rw [glaw] at joint
  have sep (f : (E × ℝ × E) × E → ℝ≥0∞) (mf : Measurable f) :
      (∫⁻ w,f (X w,g w) ∂μ) = ∫⁻ w,∫⁻ y,f (X w,y) ∂stdGaussian E ∂μ := by
    rw [←lintegral_map mf (mX.prodMk mg),joint,lintegral_prod _ mf.aemeasurable,
      lintegral_map mf.lintegral_prod_right' mX]
  constructor
  · intro φ mφ
    let f := fun x : (E × ℝ × E) × E => windowExp (-(x.1.2.1+(inner ℝ x.1.2.2 x.2+‖x.1.2.2‖^2/2)))*
      φ (x.1.1+sqrt b • (x.2+x.1.2.2))
    have m : Measurable f := by dsimp [f,windowExp];fun_prop
    let H := fun x : E => ∫⁻ y : E,φ (x+sqrt b • y) ∂stdGaussian E
    have mp : Measurable (fun z : E × E => φ (z.1+sqrt b • z.2)) := by fun_prop
    have mH : Measurable H := mp.lintegral_prod_right'
    have eq w : (∫⁻ y,f (X w,y) ∂stdGaussian E)=windowExp (-(L w))*H (Y w) := by
      dsimp only [f,X,H];simp_rw [neg_add,windowExp_add,mul_assoc]
      rw [lintegral_const_mul _ (by unfold windowExp;fun_prop)]
      simpa only [neg_add,windowExp_add,mul_assoc] using congrArg (windowExp (-(L w))*·) (window_shift_cancellation (v w) (fun y => φ (Y w+sqrt b • y)) (by fun_prop))
    change (∫⁻ w,f (X w,g w) ∂μ)=_
    rw [sep f m];simp_rw [eq];rw [prev.1 H mH]
    let ga := (stdGaussian E).map (fun x => sqrt a • x)
    have : IsProbabilityMeasure ga := (Measure.isProbabilityMeasure_map_iff
      (show Measurable (fun x : E => sqrt a • x) by fun_prop).aemeasurable).mpr inferInstance
    have plus := window_gaussian_add ga id measurable_id ha hb (by simp [ga])
    have res := congrArg (fun m : Measure E => ∫⁻ x,φ x ∂m) plus
    rw [lintegral_map mφ (by fun_prop),lintegral_map mφ (by fun_prop)] at res
    simp only [id_eq] at res
    rw [lintegral_prod _ mp.aemeasurable] at res
    simpa only [H,ga,lintegral_map mH (by fun_prop : Measurable (fun x : E => sqrt a • x))] using res
  · intro q hq
    let f := fun x : (E × ℝ × E) × E => windowExp (q*(x.1.2.1+(inner ℝ x.1.2.2 x.2+‖x.1.2.2‖^2/2)))
    have m : Measurable f := by dsimp [f,windowExp];fun_prop
    have eq w : (∫⁻ y,f (X w,y) ∂stdGaussian E)=windowExp (q*L w)*windowExp ((q^2+q)*‖v w‖^2/2) := by
      dsimp only [f,X];simp_rw [mul_add q (L w),windowExp_add]
      rw [lintegral_const_mul _ (by unfold windowExp;fun_prop)]
      have J := window_shiftedGaussian_mgf (v w) q
      simp only [inner_add_right,real_inner_self_eq_norm_sq] at J
      simpa only [show ∀ x k : ℝ,x+k-k/2=x+k/2 by intros;ring] using congrArg (windowExp (q*L w)*·) J
    change (∫⁻ w,f (X w,g w) ∂μ)≤_
    rw [sep f m];simp_rw [eq]
    calc
      _ ≤ ∫⁻ w,windowExp (q*L w)*windowExp ((q^2+q)*c/2) ∂μ := by
        apply lintegral_mono;intro w;apply mul_le_mul_right
        apply ENNReal.ofReal_le_ofReal;apply exp_le_exp.mpr;gcongr;exact cap w
      _ = (∫⁻ w,windowExp (q*L w) ∂μ)*windowExp ((q^2+q)*c/2) := lintegral_mul_const _ (by unfold windowExp;fun_prop)
      _ ≤ windowExp ((q^2+q)*V/2)*windowExp ((q^2+q)*c/2) := mul_le_mul_left (prev.2 q hq) _
      _ = _ := by rw [←windowExp_add];congr 1;ring

end SqrtDiffusion.November
