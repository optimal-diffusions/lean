import SqrtDiffusion.Diffusion.BrownianTiltedTaylorRemainder

/-! # Vanishing actual-Q Hessian correction from the literal bounded drift -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian ProgressiveAverage Filter
open scoped ENNReal Topology BigOperators
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b K : ℝ}

private theorem bilinear_bound {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ}
    {C : ℝ} (hA : ‖A‖ ≤ C) (v w : EuclideanSpace ℝ ι) : |A v w| ≤ C*‖v‖*‖w‖ := by
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ‖A v‖*‖w‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖A‖*‖v‖)*‖w‖ := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ _ := by gcongr

private theorem bilinear_shift_bound {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ}
    {C δ : ℝ} (hC : 0 ≤ C) (hA : ‖A‖ ≤ C) (hδ : 0 < δ) (v d : EuclideanSpace ℝ ι) :
    |A (v+d) (v+d)-A v v| ≤ C*(δ*‖v‖^2+(1+1/δ)*‖d‖^2) := by
  have hcross : 2*‖d‖*‖v‖ ≤ δ*‖v‖^2+‖d‖^2/δ := by
    have he : (2*‖d‖*‖v‖)*δ ≤ δ^2*‖v‖^2+‖d‖^2 := by
      nlinarith [sq_nonneg (‖d‖-δ*‖v‖)]
    have hd := (le_div_iff₀ hδ).2 he
    convert hd using 1; field_simp
  have he : A (v+d) (v+d)-A v v = A v d+A d v+A d d := by
    simp only [map_add,add_apply]; ring
  rw [he]
  have h1 := bilinear_bound hA v d
  have h2 := bilinear_bound hA d v
  have h3 := bilinear_bound hA d d
  calc
    _ ≤ |A v d|+|A d v|+|A d d| := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ C*(2*‖d‖*‖v‖+‖d‖^2) := by nlinarith
    _ ≤ _ := by
      have he := mul_le_mul_of_nonneg_left hcross hC
      simp only [div_eq_mul_inv] at he ⊢
      nlinarith

private theorem integrable_hessian_diagonal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    {z d : Ω → EuclideanSpace ℝ ι} (hz : Measurable z) (hd : MemLp d 2 P) :
    Integrable (fun ω => fderiv ℝ (fderiv ℝ f) (z ω) (d ω) (d ω)) P := by
  obtain ⟨_,_,C,_,_,_,_,_,hC⟩ := Channel.compactTest_bounds hf hc
  have hA := ((Channel.continuous_compactTest_hessian hf).measurable.comp hz).aestronglyMeasurable (μ := P)
  have he : Continuous (fun p : (((EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ) × EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι) => p.1.1 p.1.2 p.2) := by fun_prop
  apply ((hd.integrable_norm_pow (by norm_num : (2:ℕ)≠0)).const_mul C).mono'
    (he.comp_aestronglyMeasurable ((hA.prodMk hd.aestronglyMeasurable).prodMk hd.aestronglyMeasurable))
  filter_upwards [] with ω
  simpa only [Function.comp_def,Real.norm_eq_abs,pow_two,mul_assoc] using bilinear_bound (hC (z ω)) (d ω) (d ω)

variable (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
variable (Theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
variable (hTheta : IsProgressive (brownianHistoryFiltration hab) Theta)
variable (hK : 0 ≤ K) (hbound : ∀ t ω, ‖Theta t ω‖ ≤ K) (lambda : ℝ)
local notation "Q" => brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
local notation "X" => brownianCompensatedPath hab Theta hTheta hK hbound lambda
variable {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
variable (z : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
variable (hz : ∀ u, Measurable (z u))

def tiltedHessianCellCorrection (f : EuclideanSpace ℝ ι → ℝ)
    (z : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (s t : Icc a b) (ω : H × VectorPath a b ι) : ℝ :=
  fderiv ℝ (fderiv ℝ f) (z s ω) (brownianVectorIncrement s t ω) (brownianVectorIncrement s t ω) -
    fderiv ℝ (fderiv ℝ f) (z s ω) (X ω t-X ω s) (X ω t-X ω s)

include hf hc hz

theorem integrable_tiltedHessianCellCorrection {s t : Icc a b} (hst : s ≤ t) :
    Integrable (tiltedHessianCellCorrection hab Theta hTheta hK hbound lambda f z s t) Q := by
  let := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
  exact (integrable_hessian_diagonal hf hc (hz s)
    ((memLp_tilted_brownianVectorIncrement_four hab μ Theta hTheta hK hbound lambda hst).mono_exponent (by norm_num : (2:ℝ≥0∞)≤4))).sub
    (integrable_hessian_diagonal hf hc (hz s)
      ((memLp_compensatedVectorIncrement_four hab μ Theta hTheta hK hbound lambda s t).mono_exponent (by norm_num : (2:ℝ≥0∞)≤4)))

omit hf hc hz in
theorem tiltedHessianCellCorrection_abs_le {C δ : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ C) (hδ : 0 < δ)
    {s t : Icc a b} (hst : s ≤ t) (ω : H × VectorPath a b ι) :
    |tiltedHessianCellCorrection hab Theta hTheta hK hbound lambda f z s t ω| ≤
      C*(δ*‖X ω t-X ω s‖^2+(1+1/δ)*(|lambda| *K)^2*(t.val-s.val)^2) := by
  have hd : ‖lambda • (∫ u in s.val..t.val, intervalZero Theta u ω)‖ ≤ |lambda| *K*(t.val-s.val) := by
    have he := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := s.val) (b := t.val) (C := K) (fun u _ => intervalZero_norm_le Theta hK hbound u ω)
    rw [norm_smul,Real.norm_eq_abs]
    apply (mul_le_mul_of_nonneg_left he (abs_nonneg lambda)).trans
    simp [abs_of_nonneg (sub_nonneg.mpr (show s.val ≤ t.val from hst)),mul_comm,mul_left_comm,mul_assoc]
  have he := bilinear_shift_bound hC (hb (z s ω)) hδ (X ω t-X ω s)
    (lambda • (∫ u in s.val..t.val, intervalZero Theta u ω))
  unfold tiltedHessianCellCorrection
  rw [brownianVectorIncrement_eq_compensated_add_integral hab Theta hTheta hK hbound lambda]
  apply he.trans
  have hlen : 0 ≤ t.val-s.val := sub_nonneg.mpr hst
  have hsq := sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ |lambda| *K*(t.val-s.val)) |>.2 hd
  have hp : 0 ≤ C*(1+1/δ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hsq hp]


def tiltedDyadicHessianCorrectionNorm (f : EuclideanSpace ℝ ι → ℝ)
    (z : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (s t : Icc a b) (hst : s ≤ t) (n : ℕ) (ω : H × VectorPath a b ι) : ℝ :=
  ∑ k : Fin (2^n), |tiltedHessianCellCorrection hab Theta hTheta hK hbound lambda f z
    (dyadicMeshTime s t hst n k.castSucc) (dyadicMeshTime s t hst n k.succ) ω|

theorem integrable_tiltedDyadicHessianCorrectionNorm (s t : Icc a b) (hst : s ≤ t) (n : ℕ) :
    Integrable (tiltedDyadicHessianCorrectionNorm hab Theta hTheta hK hbound lambda f z s t hst n) Q := by
  apply integrable_finsetSum
  intro k _
  exact (integrable_tiltedHessianCellCorrection hab μ Theta hTheta hK hbound lambda hf hc z hz
    (s := dyadicMeshTime s t hst n k.castSucc) (t := dyadicMeshTime s t hst n k.succ)
    (monotone_dyadicMeshPoint hst n (Nat.le_succ k.val))).abs

/-- Young's inequality and the actual compensated second moment make the
literal bounded-drift Hessian correction vanish. No base-point moments or
adaptedness are needed, and no drift point sampling replaces its integral. -/
theorem tendsto_integral_tiltedDyadicHessianCorrectionNorm
    (s t : Icc a b) (hst : s ≤ t) :
    Tendsto (fun n => ∫ ω, tiltedDyadicHessianCorrectionNorm hab Theta hTheta hK hbound lambda f z s t hst n ω ∂Q)
      atTop (𝓝 0) := by
  let := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
  obtain ⟨_,_,C,_,_,hC,_,_,hb⟩ := Channel.compactTest_bounds hf hc
  let L := t.val-s.val
  have hL : 0 ≤ L := sub_nonneg.mpr hst
  let A := C*(Fintype.card ι:ℝ)*L
  have hA : 0 ≤ A := by dsimp [A]; positivity
  apply tendsto_order.2
  constructor
  · intro c hc'
    exact Eventually.of_forall (fun n => hc'.trans_le
      (integral_nonneg (fun ω => Finset.sum_nonneg (fun _ _ => abs_nonneg _))))
  · intro ε hε
    let δ := ε/(2*(A+1))
    have hδ : 0 < δ := div_pos hε (by positivity)
    let D := C*(1+1/δ)*(|lambda| * K)^2
    have hD : 0 ≤ D := by dsimp [D]; positivity
    have hcell {u v : Icc a b} (huv : u ≤ v) :
        (∫ ω, |tiltedHessianCellCorrection hab Theta hTheta hK hbound lambda f z u v ω| ∂Q) ≤
          C*δ*(Fintype.card ι:ℝ)*(v.val-u.val)+D*(v.val-u.val)^2 := by
      have hi := ((memLp_compensatedVectorIncrement_four hab μ Theta hTheta hK hbound lambda u v).mono_exponent
        (by norm_num : (2:ℝ≥0∞)≤4)).integrable_norm_pow (by norm_num : (2:ℕ)≠0)
      have he := integral_mono
        (integrable_tiltedHessianCellCorrection hab μ Theta hTheta hK hbound lambda hf hc z hz huv).abs
        ((hi.const_mul δ).add (integrable_const ((1+1/δ)*(|lambda| * K)^2*(v.val-u.val)^2)) |>.const_mul C)
        (tiltedHessianCellCorrection_abs_le hab Theta hTheta hK hbound lambda z hC hb hδ huv)
      simp only [Pi.add_apply] at he
      rw [integral_const_mul,integral_add (hi.const_mul δ) (integrable_const _),integral_const_mul,
        integral_const,probReal_univ,one_smul,
        integral_compensatedVectorIncrement_norm_sq hab μ Theta hTheta hK hbound lambda huv] at he
      convert he using 1; dsimp [D]; ring
    have hsum (n : ℕ) :
        (∫ ω, tiltedDyadicHessianCorrectionNorm hab Theta hTheta hK hbound lambda f z s t hst n ω ∂Q) ≤
          δ*A+D*L*dyadicMeshWidth s.val t.val n := by
      simp only [tiltedDyadicHessianCorrectionNorm]
      rw [integral_finsetSum Finset.univ (fun k _ =>
        (integrable_tiltedHessianCellCorrection hab μ Theta hTheta hK hbound lambda hf hc z hz
          (s := dyadicMeshTime s t hst n k.castSucc) (t := dyadicMeshTime s t hst n k.succ)
          (monotone_dyadicMeshPoint hst n (Nat.le_succ k.val))).abs)]
      calc
        _ ≤ ∑ _k : Fin (2^n), (C*δ*(Fintype.card ι:ℝ)*dyadicMeshWidth s.val t.val n+D*(dyadicMeshWidth s.val t.val n)^2) := by
          apply Finset.sum_le_sum
          intro k _
          simpa only [dyadicMeshTime_coe,Fin.val_succ,Fin.val_castSucc,dyadicMeshPoint_succ_sub] using
            hcell (u := dyadicMeshTime s t hst n k.castSucc) (v := dyadicMeshTime s t hst n k.succ)
              (monotone_dyadicMeshPoint hst n (Nat.le_succ k.val))
        _ = _ := by
          have he := sum_dyadicMeshWidth s.val t.val n
          simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he ⊢
          dsimp only [A,L]
          nlinarith [congrArg (fun x : ℝ => D*dyadicMeshWidth s.val t.val n*x) he,
            congrArg (fun x : ℝ => C*δ*(Fintype.card ι:ℝ)*x) he]
    have hevent : ∀ᶠ n in atTop, D*L*dyadicMeshWidth s.val t.val n < ε/2 :=
      ((tendsto_dyadicMeshWidth s.val t.val).const_mul (D*L)).eventually
        (by simpa using (gt_mem_nhds (half_pos hε)))
    filter_upwards [hevent] with n hn
    apply (hsum n).trans_lt
    have hsmall : δ*A < ε/2 := by
      have hp : 0 < 2*(A+1) := by positivity
      calc
        δ*A = (ε*A)/(2*(A+1)) := by dsimp [δ]; ring
        _ < ε/2 := (div_lt_iff₀ hp).2 (by nlinarith)
    linarith

end SqrtDiffusion.Diffusion
