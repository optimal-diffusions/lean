import DiffusionLower.Revision20261203.PreprocessingRemark38UniformProtocol
import DiffusionLower.Main.RevisedPadding
import DiffusionLower.Revision20261203.PreprocessingPhysicalBlocks

/-! The low-dimensional active block may use the ambient second-moment
allowance. Literal zero padding adds no second moment and no score
error at any positive time. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ContDiff
namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1400000

structure OriginalPaddableUnitInput (m d : ℕ) (esc : ℝ) where
  prior : Measure (Euc m)
  field : Field m
  probability : IsProbabilityMeasure prior
  moment : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior)≤(d:ℝ≥0∞)
  field_ok : IsAdmissibleField m 1 esc prior field

variable {m p d : ℕ} {esc C : ℝ}

instance originalPaddableUnit_probability (I : OriginalPaddableUnitInput m d esc) :
    IsProbabilityMeasure I.prior := I.probability

theorem OriginalPaddableUnitInput.memLp (I : OriginalPaddableUnitInput m d esc) :
    MemLp id 2 I.prior := by
  have hm : Measurable (fun x : Euc m => ‖x‖^2) := by fun_prop
  have hf : AEStronglyMeasurable (id : Euc m → Euc m) I.prior := measurable_id.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hf).2
  refine ⟨hm.aestronglyMeasurable,?_⟩
  unfold HasFiniteIntegral
  have hSq (x : Euc m) : ‖(‖x‖^2 : ℝ)‖ₑ=ENNReal.ofReal (‖x‖^2) :=
    Real.enorm_of_nonneg (sq_nonneg _)
  simp_rw [id_eq,hSq]
  exact I.moment.trans_lt (ENNReal.natCast_lt_top _)

def OriginalPaddableUnitInput.positiveOracle (I : OriginalPaddableUnitInput m d esc)
    (q : PositiveQuery m) : Euc m := I.field q.val.1 q.val.2

def originalPaddableUnitClass (m d : ℕ) (esc C : ℝ) : Set (OriginalPaddableUnitInput m d esc) :=
  {I | IsSmoothField m I.field ∧ SpatialLipschitzOn 1 (C*(d:ℝ)) I.field ∧
    SpatialLipschitzOn 1 (C*(d:ℝ)) (exactScore I.prior)}

abbrev originalPadDim (m p : ℕ) : m≤m+p := Nat.le_add_right _ _

def originalPadUnitInput (hm : 0<m) (I : OriginalPaddableUnitInput m (m+p) esc) :
    Input (m+p) ((m+p:ℕ):ℝ) 1 esc := by
  let h := originalPadDim m p
  let ν := Dense.embeddedPrior h 1 I.prior
  let s := Dense.embeddedField h 1 I.field
  let _ : IsProbabilityMeasure ν := Dense.isProbabilityMeasure_embeddedPrior h 1 I.prior
  have hd : 1≤m+p := by omega
  refine ⟨ν,s,⟨inferInstance,?_,SqrtDiffusion.Channel.intrinsicDimension_le_dimension hd 1 ν.support⟩,?_⟩
  · unfold ν Dense.embeddedPrior
    have hf : Measurable (fun x : Euc (m+p) => ENNReal.ofReal (‖x‖^2)) := by fun_prop
    have hg : Measurable (fun y : Euc m => (1:ℝ) • Dense.padding h y) := by fun_prop
    rw [lintegral_map hf hg]
    simpa only [one_smul,Dense.norm_padding] using I.moment
  · refine ⟨Dense.measurable_embeddedField h 1 I.field I.field_ok.measurable,fun t ht => ?_⟩
    have H := Dense.embeddedField_energy_identity h zero_lt_one (zero_lt_one.trans_le ht)
      I.prior I.memLp I.field I.field_ok.measurable
    exact H.trans_le (by simpa only [Dense.localVariance,one_pow,div_one] using I.field_ok.score_error t ht)

theorem originalPadUnitInput_regular (hm : 0<m) (I : OriginalPaddableUnitInput m (m+p) esc)
    (hC : 1≤C) (hI : I∈originalPaddableUnitClass m (m+p) esc C) :
    originalPadUnitInput hm I∈revisedBothScoresClass (m+p) ((m+p:ℕ):ℝ) 1 esc C := by
  obtain ⟨hS,hA,hE⟩ := hI
  let h := originalPadDim m p
  let ν := Dense.embeddedPrior h 1 I.prior
  have hd : (1:ℝ)≤(m+p:ℕ) := by exact_mod_cast (show 1≤m+p by omega)
  have hb : (1:ℝ)⁻¹≤C*((m+p:ℕ):ℝ) := by simpa only [inv_one] using
    (one_le_mul_of_one_le_of_one_le hC hd)
  have HA := RevisedPadding.spatial_pad h zero_lt_one hb I.field hA
  have HE := RevisedPadding.spatial_pad h zero_lt_one hb (exactScore I.prior) hE
  refine ⟨⟨RevisedPadding.isSmoothField_embeddedField h zero_lt_one hS,?_⟩,?_⟩
  · change SpatialLipschitzOn 1 (C*((m+p:ℕ):ℝ)/1) (Dense.embeddedField h 1 I.field)
    simpa only [div_one] using HA
  · intro t ht x y
    have ht0 : (0:ℝ)<t := zero_lt_one.trans_le ht
    have hEq (z : Euc (m+p)) : exactScore ν t z=Dense.embeddedField h 1 (exactScore I.prior) t z := by
      rw [Dense.exactScore_embeddedPrior h zero_lt_one ht0 I.prior I.memLp]
      simp only [Dense.embeddedField,ite_eq_left ht0]
    change ‖exactScore ν t x-exactScore ν t y‖≤_
    rw [hEq x,hEq y]
    simpa only [Nat.cast_add,div_one] using HE t ht x y

def originalPadQuery (m p : ℕ) (q : PositiveQuery (m+p)) : PositiveQuery m :=
  ⟨(q.val.1,Dense.projection (originalPadDim m p) q.val.2),q.property⟩

theorem originalPadQuery_measurable (m p : ℕ) : Measurable (originalPadQuery m p) := by
  apply Measurable.subtype_mk
  exact (measurable_fst.comp measurable_subtype_coe).prodMk
    ((Dense.projection (originalPadDim m p)).measurable.comp (measurable_snd.comp measurable_subtype_coe))

def originalPadReply (m p : ℕ) (q : PositiveQuery (m+p)) (a : Euc m) : Euc (m+p) :=
  let h := originalPadDim m p
  Dense.padding h a-q.val.1⁻¹ • (q.val.2-Dense.padding h (Dense.projection h q.val.2))

theorem originalPadReply_measurable (m p : ℕ) :
    Measurable (fun q : PositiveQuery (m+p) × Euc m => originalPadReply m p q.1 q.2) := by
  let h := originalPadDim m p
  let x : PositiveQuery (m+p) × Euc m → Euc (m+p) := fun u => u.1.val.2
  let t : PositiveQuery (m+p) × Euc m → ℝ := fun u => u.1.val.1
  have hx : Measurable x := measurable_snd.comp (measurable_subtype_coe.comp measurable_fst)
  have ht : Measurable t := measurable_fst.comp (measurable_subtype_coe.comp measurable_fst)
  exact ((Dense.padding h).continuous.measurable.comp measurable_snd).sub
    (ht.inv.smul (hx.sub ((Dense.padding h).continuous.measurable.comp ((Dense.projection h).measurable.comp hx))))

theorem originalPadUnitInput_oracle (hm : 0<m) (I : OriginalPaddableUnitInput m (m+p) esc) :
    (originalPadUnitInput hm I).positiveOracle=fun q => originalPadReply m p q (I.positiveOracle (originalPadQuery m p q)) := by
  funext q
  change Dense.embeddedField (originalPadDim m p) 1 I.field q.val.1 q.val.2=_
  simp only [Dense.embeddedField,ite_eq_left q.property,Dense.localVariance,Dense.localPoint,
    one_pow,div_one,inv_one,one_smul,originalPadReply,OriginalPaddableUnitInput.positiveOracle,originalPadQuery]

end
end DiffusionLower.Revision20261203
