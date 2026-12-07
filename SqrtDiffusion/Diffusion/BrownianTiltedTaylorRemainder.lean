import SqrtDiffusion.Diffusion.BrownianTiltedIncrementMoments
import SqrtDiffusion.Channel.CompactTestTaylorMoments
import SqrtDiffusion.Diffusion.DyadicMesh

/-! # Expected absolute compact-C² Taylor remainders vanish under the actual tilt -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian Filter
open scoped ENNReal Topology BigOperators
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b K : ℝ}

def scaledBrownianDyadicTaylorNorm (f : EuclideanSpace ℝ ι → ℝ) (sigma : ℝ)
    (z : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (s t : Icc a b) (hst : s ≤ t) (n : ℕ) (ω : H × VectorPath a b ι) : ℝ :=
  ∑ k : Fin (2^n), |Channel.compactTestTaylorRemainder f
    (z (dyadicMeshTime s t hst n k.castSucc) ω)
    (sigma • brownianVectorIncrement (dyadicMeshTime s t hst n k.castSucc)
      (dyadicMeshTime s t hst n k.succ) ω)|

private theorem integrable_compactTaylorAbs {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    {z d : Ω → EuclideanSpace ℝ ι} (hz : Measurable z) (hd : Measurable d)
    (hv : MemLp d 2 P) :
    Integrable (fun ω => |Channel.compactTestTaylorRemainder f (z ω) (d ω)|) P := by
  have hm := continuous_abs.measurable.comp
    ((Channel.continuous_compactTestTaylorRemainder hf).measurable.comp (hz.prodMk hd))
  obtain ⟨C,_,hC⟩ := Channel.compactTestTaylorRemainder_global_bound hf hc
  have hi : Integrable (fun ω => C * ‖d ω‖^2) P :=
    (hv.integrable_norm_pow (by norm_num : (2:ℕ)≠0)).const_mul C
  apply hi.mono' hm.aestronglyMeasurable
  filter_upwards [] with ω
  simpa only [Function.comp_def,Real.norm_eq_abs,abs_abs] using hC (z ω) (d ω)

variable (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
variable (Theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
variable (hTheta : IsProgressive (brownianHistoryFiltration hab) Theta)
variable (hK : 0 ≤ K) (hbound : ∀ t ω, ‖Theta t ω‖ ≤ K) (lambda sigma : ℝ)
local notation "Q" => (brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda)
variable {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)

variable (z : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
variable (hz : ∀ u, Measurable (z u))

include hf hc hz

private theorem integrable_scaledTaylorAbs {s t : Icc a b} (hst : s ≤ t) :
    Integrable (fun ω => |Channel.compactTestTaylorRemainder f
      (z s ω) (sigma • brownianVectorIncrement s t ω)|) Q := by
  let := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
  have hv : MemLp (fun ω => sigma • brownianVectorIncrement s t ω) 2 Q :=
    ((memLp_tilted_brownianVectorIncrement_four hab μ Theta hTheta hK hbound lambda hst).const_smul sigma).mono_exponent
    (by norm_num : (2:ℝ≥0∞)≤4)
  have hd : Measurable (fun ω : H × VectorPath a b ι => sigma • brownianVectorIncrement s t ω) :=
    (measurable_brownianVectorIncrement s t).const_smul sigma
  exact integrable_compactTaylorAbs hf hc (hz s) hd hv

theorem integrable_scaledBrownianDyadicTaylorNorm (s t : Icc a b) (hst : s ≤ t) (n : ℕ) :
    Integrable (scaledBrownianDyadicTaylorNorm f sigma z s t hst n (H := H)) Q := by
  apply integrable_finsetSum
  intro k _
  apply integrable_scaledTaylorAbs hab μ Theta hTheta hK hbound lambda sigma hf hc z hz
  exact monotone_dyadicMeshPoint hst n (Nat.le_succ k.val)

/-- The actual bounded tilt supplies every increment moment used in this limit.
The base point is any measurable family, with no moment or adaptedness assumption.
In particular, arbitrary measurable initial-label shifts are allowed. -/
theorem tendsto_integral_scaledBrownianDyadicTaylorNorm
    (s t : Icc a b) (hst : s ≤ t) :
    Tendsto (fun n => ∫ ω, scaledBrownianDyadicTaylorNorm f sigma z s t hst n ω ∂Q)
      atTop (𝓝 0) := by
  let := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
  let A := |sigma|^2 * (2*(Fintype.card ι:ℝ)+2*(|lambda| * K)^2*(b-a))
  let B := |sigma|^4 * (24*(Fintype.card ι:ℝ)^2+8*(|lambda| * K)^4*(b-a)^2)
  let L := t.val-s.val
  have hL : 0 ≤ L := sub_nonneg.mpr hst
  have hab' : 0 ≤ b-a := sub_nonneg.mpr hab
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hnonneg (n : ℕ) : 0 ≤ ∫ ω, scaledBrownianDyadicTaylorNorm f sigma z s t hst n ω ∂Q :=
    integral_nonneg (fun ω => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  apply tendsto_order.2
  constructor
  · intro c hc'
    exact Eventually.of_forall (fun n => hc'.trans_le (hnonneg n))
  · intro ε hε
    let δ := ε/(2*(A*L+1))
    have hδ : 0 < δ := div_pos hε (by positivity)
    obtain ⟨C,hC,hrem⟩ := Channel.compactTestTaylorRemainder_mixed_bound hf hc hδ
    have hcell {u v : Icc a b} (huv : u ≤ v) :
        (∫ ω, |Channel.compactTestTaylorRemainder f (z u ω)
          (sigma • brownianVectorIncrement u v ω)| ∂Q) ≤
        δ*A*(v.val-u.val) + C*B*(v.val-u.val)^2 := by
      have hv4 : MemLp (fun ω => sigma • brownianVectorIncrement u v ω) 4 Q :=
        (memLp_tilted_brownianVectorIncrement_four hab μ Theta hTheta hK hbound lambda huv).const_smul sigma
      have hi4 := hv4.integrable_norm_pow (by norm_num : (4:ℕ)≠0)
      have hi2 := (hv4.mono_exponent (by norm_num : (2:ℝ≥0∞)≤4)).integrable_norm_pow (by norm_num : (2:ℕ)≠0)
      have he := integral_mono
        (integrable_scaledTaylorAbs hab μ Theta hTheta hK hbound lambda sigma hf hc z hz huv)
        ((hi2.const_mul δ).add (hi4.const_mul C))
        (fun ω => hrem (z u ω) (sigma • brownianVectorIncrement u v ω))
      simp only [Pi.add_apply] at he
      rw [integral_add (hi2.const_mul δ) (hi4.const_mul C), integral_const_mul, integral_const_mul] at he
      have h2 := integral_tilted_scaledIncrement_norm_sq_le hab μ Theta hTheta hK hbound lambda sigma huv
      have h4 := integral_tilted_scaledIncrement_norm_four_le hab μ Theta hTheta hK hbound lambda sigma huv
      change _ ≤ A*(v.val-u.val)^1 at h2
      change _ ≤ B*(v.val-u.val)^2 at h4
      simp only [pow_one] at h2
      calc
        _ ≤ δ*(∫ ω, ‖sigma • brownianVectorIncrement u v ω‖^2 ∂Q) +
          C*(∫ ω, ‖sigma • brownianVectorIncrement u v ω‖^4 ∂Q) := he
        _ ≤ δ*(A*(v.val-u.val)) + C*(B*(v.val-u.val)^2) :=
          add_le_add (mul_le_mul_of_nonneg_left h2 hδ.le) (mul_le_mul_of_nonneg_left h4 hC)
        _ = _ := by ring
    have hsum (n : ℕ) :
        (∫ ω, scaledBrownianDyadicTaylorNorm f sigma z s t hst n ω ∂Q) ≤
        δ*A*L + C*B*L*dyadicMeshWidth s.val t.val n := by
      simp only [scaledBrownianDyadicTaylorNorm]
      rw [integral_finsetSum Finset.univ (fun k _ =>
        integrable_scaledTaylorAbs hab μ Theta hTheta hK hbound lambda sigma hf hc z hz
          (show dyadicMeshTime s t hst n k.castSucc ≤ dyadicMeshTime s t hst n k.succ from
            monotone_dyadicMeshPoint hst n (Nat.le_succ k.val)))]
      calc
        _ ≤ ∑ _k : Fin (2^n), (δ*A*dyadicMeshWidth s.val t.val n + C*B*(dyadicMeshWidth s.val t.val n)^2) := by
          apply Finset.sum_le_sum
          intro k _
          simpa only [dyadicMeshTime_coe,Fin.val_succ,Fin.val_castSucc,dyadicMeshPoint_succ_sub] using
            hcell (u := dyadicMeshTime s t hst n k.castSucc) (v := dyadicMeshTime s t hst n k.succ)
              (monotone_dyadicMeshPoint hst n (Nat.le_succ k.val))
        _ = _ := by
          have he := sum_dyadicMeshWidth s.val t.val n
          simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he ⊢
          dsimp only [L]
          nlinarith [congrArg (fun x : ℝ => C*B*dyadicMeshWidth s.val t.val n*x) he,
            congrArg (fun x : ℝ => δ*A*x) he]
    have hevent : ∀ᶠ n in atTop, C*B*L*dyadicMeshWidth s.val t.val n < ε/2 :=
      ((tendsto_dyadicMeshWidth s.val t.val).const_mul (C*B*L)).eventually
        (by simpa using (gt_mem_nhds (half_pos hε)))
    filter_upwards [hevent] with n hn
    apply (hsum n).trans_lt
    have hsmall : δ*A*L < ε/2 := by
      have hp : 0 < 2*(A*L+1) := by positivity
      calc
        δ*A*L = (ε*(A*L))/(2*(A*L+1)) := by dsimp [δ]; ring
        _ < ε/2 := (div_lt_iff₀ hp).2 (by nlinarith)
    linarith

end SqrtDiffusion.Diffusion
