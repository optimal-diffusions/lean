import SqrtDiffusion.Algorithm.NovemberCappedRejectionForwardKLPaid
import SqrtDiffusion.Algorithm.NovemberFORSPosteriorIncrement
import SqrtDiffusion.Algorithm.NovemberPaperKLInitialization
import SqrtDiffusion.Algorithm.NovemberFORSSourceHeatGrid
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-! True pair joints, their physical hotter and colder heat marginals,
and the forward KL telescope comparing the unbounded chain to the true
heat marginals. The local defect is a joint KL with the same *true hot*
first marginal, so no pointwise or algorithm-generated starting state
is substituted for the heat marginal in the local accuracy estimate. -/
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Set
open SqrtDiffusion.Simulation CCDR
open scoped ENNReal NNReal
set_option synthInstance.maxSize 1024
set_option maxRecDepth 4000
namespace SqrtDiffusion.Simulation
variable {E : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]

/-- Data processing plus chain rule and disintegration of the true row
joint. All expressions remain in ENNReal. -/
theorem endpointKL_from_true_joint (start : Measure E) [IsProbabilityMeasure start]
    (Q : ℕ → Kernel E E) [∀ j, IsMarkovKernel (Q j)]
    (μ : ℕ → Measure E) [∀ j, IsProbabilityMeasure (μ j)]
    (J : ℕ → Measure (E × E)) [∀ j, IsProbabilityMeasure (J j)]
    (hf : ∀ j, (J j).fst = μ j) (hs : ∀ j, (J j).snd = μ (j+1)) (k : ℕ) :
    klDiv (μ k) (rejectionEndpointLaw start (fun j => Q j) k) ≤
      klDiv (μ 0) start + ∑ j ∈ Finset.range k, klDiv (J j) ((μ j) ⊗ₘ Q j) := by
  induction k with
  | zero => simp [rejectionEndpointLaw]
  | succ k ih =>
    let prev := rejectionEndpointLaw start (fun j => Q j) k
    let _ : IsProbabilityMeasure prev := rejectionEndpointLaw_isProbabilityMeasure start
      (fun j => Q j) (fun j => (Q j).measurable) (fun _ _ => inferInstance) k
    let K := (J k).condKernel
    have hj : (μ k) ⊗ₘ K = J k := by rw [←hf k]; exact Measure.disintegrate _ _
    have hc := klDiv_compProd_eq_add (μ k) prev K (Q k)
    rw [hj] at hc
    have hd := klDiv_map_le (J k) (prev ⊗ₘ Q k) measurable_snd
    change klDiv (J k).snd (prev ⊗ₘ Q k).snd ≤ _ at hd
    rw [hs k,Measure.snd_compProd,hc] at hd
    rw [Finset.sum_range_succ,←add_assoc]
    exact hd.trans (add_le_add_left ih _)

end SqrtDiffusion.Simulation
namespace SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

def uncutPhysicalFORSKernel (score : ℝ → V → V) (h : Measurable (Function.uncurry score)) (t : ℝ × ℝ) :
    Kernel V V := ⟨uncutPhysicalFORSRow score t,measurable_uncutPhysicalFORSRow score h t⟩

instance (score : ℝ → V → V) (h : Measurable (Function.uncurry score)) (t : ℝ × ℝ) :
    IsMarkovKernel (uncutPhysicalFORSKernel score h t) where
  isProbabilityMeasure y := unboundedCCDRRow_prob (implementedProposal score t y) (factorLaw d)
    (implementedWeight score t y) (physicalFORSWeight_measurable 1 _ _ score h _ _)
    (fun x z => physicalFORSWeight_mem 1 _ _ (by norm_num) score _ _ x z)

local instance heatBridgePhysicalMarginalProbability (π : Measure V) [IsProbabilityMeasure π] (u : ℝ) :
    IsProbabilityMeasure (Oracle.physicalOutputLaw π u) := by
  unfold Oracle.physicalOutputLaw
  exact Measure.isProbabilityMeasure_map_iff (measurable_const_smul _).aemeasurable |>.mpr inferInstance

def heatBridgeJoint (π : Measure V) (v u : ℝ) : Measure (V × V) :=
  ((Oracle.physicalOutputLaw π u).prod (stdGaussian V)).map (fun p =>
    (p.1 + Real.sqrt (Oracle.noiseVariance v-Oracle.noiseVariance u) • p.2,p.1))

instance (π : Measure V) [IsProbabilityMeasure π] (v u : ℝ) :
    IsProbabilityMeasure (heatBridgeJoint π v u) := by
  unfold heatBridgeJoint
  exact Measure.isProbabilityMeasure_map_iff (by fun_prop) |>.mpr inferInstance

theorem jointLaw_map_physical (π : Measure V) [IsProbabilityMeasure π] (v : ℝ) :
    (Channel.jointLaw π v).map (fun p => Oracle.noiseScale v • p.1) = Oracle.physicalOutputLaw π v := by
  have hf : (Channel.jointLaw π v).fst = Channel.outputLaw π v := by
    rw [←Channel.posterior_disintegration, Measure.fst_compProd]
  rw [Oracle.physicalOutputLaw,←hf,Measure.fst,Measure.map_map (measurable_const_smul _) measurable_fst]
  rfl

theorem physical_scaled_reheat (u v : ℝ) (hvu : v≤u) (z w : V) :
    Oracle.noiseScale v • Channel.reheat u v z w =
      Oracle.noiseScale u • z + Real.sqrt (Oracle.noiseVariance v-Oracle.noiseVariance u) • w := by
  have hr : Oracle.noiseScale v * Real.exp (v-u) = Oracle.noiseScale u := by
    unfold Oracle.noiseScale
    rw [←Real.exp_add]
    congr 1; ring
  have ht : Real.exp (v-u) ≤ 1 := Real.exp_le_one_iff.mpr (sub_nonpos.mpr hvu)
  have ht2 : Real.exp (v-u)^2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (Real.exp_pos _).le ht 2
  have hsr := Real.sq_sqrt (sub_nonneg.mpr ht2)
  have hvs := Oracle.noiseScale_sq v
  have hus := Oracle.noiseScale_sq u
  have hprod : (Oracle.noiseScale v*Real.sqrt (1-Real.exp (v-u)^2))^2 =
      Oracle.noiseVariance v-Oracle.noiseVariance u := by
    rw [mul_pow,hsr,mul_sub,mul_one,←mul_pow,hr,hvs,hus]
  have hsp : Oracle.noiseScale v*Real.sqrt (1-Real.exp (v-u)^2) =
      Real.sqrt (Oracle.noiseVariance v-Oracle.noiseVariance u) := by
    rw [←hprod,Real.sqrt_sq (mul_nonneg (Oracle.noiseScale_pos _).le (Real.sqrt_nonneg _))]
  rw [Channel.reheat,smul_add,smul_smul,smul_smul,hr,hsp]

theorem heatBridgeJoint_fst (π : Measure V) [IsProbabilityMeasure π] {v u : ℝ} (hvu : v≤u) :
    (heatBridgeJoint π v u).fst = Oracle.physicalOutputLaw π v := by
  let G := stdGaussian V
  let J := Channel.jointLaw π u
  let F := fun p : (V × V) × V => (Channel.reheat u v p.1.1 p.2,p.1.2)
  let H := fun p : V × V => Oracle.noiseScale u • p.1
  let L := fun p : V × V => Oracle.noiseScale v • p.1
  let K := fun p : V × V => p.1+Real.sqrt (Oracle.noiseVariance v-Oracle.noiseVariance u) • p.2
  have hmF : Measurable F := by dsimp only [F,Channel.reheat]; fun_prop
  have hmH : Measurable H := (measurable_const_smul _).comp measurable_fst
  have hmL : Measurable L := (measurable_const_smul _).comp measurable_fst
  have hmK : Measurable K := measurable_fst.add ((measurable_const_smul _).comp measurable_snd)
  have hm : (((Oracle.physicalOutputLaw π u).prod G).map K) =
      ((J.prod G).map F).map L := by
    rw [show Oracle.physicalOutputLaw π u = J.map H from (jointLaw_map_physical π u).symm]
    have hmap : ((J.map H).prod G) = (J.prod G).map (Prod.map H id) := by
      simpa only [Measure.map_id] using Measure.map_prod_map J G hmH (measurable_id : Measurable (id : V → V))
    rw [hmap,Measure.map_map hmK (hmH.prodMap measurable_id),Measure.map_map hmL hmF]
    congr 1
    funext w
    exact (physical_scaled_reheat u v hvu w.1.1 w.2).symm
  have he : (J.prod G).map F = Channel.jointLaw π v := Channel.reheat_joint π hvu
  rw [he,show (Channel.jointLaw π v).map L = Oracle.physicalOutputLaw π v from jointLaw_map_physical π v] at hm
  rw [heatBridgeJoint,Measure.fst_map_prodMk hmK measurable_fst]
  exact hm

theorem heatBridgeJoint_snd (π : Measure V) [IsProbabilityMeasure π] (v u : ℝ) :
    (heatBridgeJoint π v u).snd = Oracle.physicalOutputLaw π u := by
  rw [heatBridgeJoint,Measure.snd_map_prodMk (by fun_prop) measurable_fst,Measure.map_fst_prod,
    measure_univ,one_smul]

/-- The averaged one-row KL, expressed as joint divergence to avoid any
unverified identification or measurability of a fiberwise RN derivative. -/
def heatRowKL (π : Measure V) (score : ℝ → V → V) (hs : Measurable (Function.uncurry score))
    (t : ℝ × ℝ) : ℝ≥0∞ :=
  klDiv (heatBridgeJoint π t.1 t.2) ((Oracle.physicalOutputLaw π t.1) ⊗ₘ uncutPhysicalFORSKernel score hs t)

theorem uncutPhysicalFORSEndpoint_KL_from_local (π : Measure V) [IsProbabilityMeasure π]
    (score : ℝ → V → V) (hs : Measurable (Function.uncurry score)) (c : ℕ → ℝ)
    (hc : ∀ j, c j ≤ c (j+1)) (k : ℕ) :
    klDiv (Oracle.physicalOutputLaw π (c k))
        (uncutPhysicalFORSEndpoint score (c 0) (fun j => (c j,c (j+1))) k) ≤
      klDiv (Oracle.physicalOutputLaw π (c 0)) (physicalGaussianStart d (c 0))+
        ∑ j ∈ Finset.range k, heatRowKL π score hs (c j,c (j+1)) :=
  endpointKL_from_true_joint (physicalGaussianStart d (c 0))
    (fun j => uncutPhysicalFORSKernel score hs (c j,c (j+1))) (fun j => Oracle.physicalOutputLaw π (c j))
    (fun j => heatBridgeJoint π (c j) (c (j+1))) (fun j => heatBridgeJoint_fst π (hc j))
    (fun j => heatBridgeJoint_snd π (c j) (c (j+1))) k

end SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS

namespace SqrtDiffusion.NovemberGridPadding.SinglePath.PaperPhysicalInput
open CappedFORS
variable {d : ℕ} (X : PaperPhysicalInput d)
local notation "V" => EuclideanSpace ℝ (Fin d)

def forsReverseTime (k j : ℕ) := X.forsClock k (k-j)
def forsPaidClock (k j : ℕ) : ℝ × ℝ := (X.forsReverseTime k j,X.forsReverseTime k (j+1))

theorem forsReverseTime_mono (k j : ℕ) :
    X.forsReverseTime k j ≤ X.forsReverseTime k (j+1) := by
  have h : ((k-(j+1):ℕ):ℝ) ≤ ((k-j:ℕ):ℝ) := by exact_mod_cast (show k-(j+1) ≤ k-j by omega)
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h (Nat.cast_nonneg k))
    X.fors_horizon_pos.le) _

theorem forsReverseTime_initial {k : ℕ} (hk : 0<k) : X.forsReverseTime k 0 = X.a := by
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  simp only [forsReverseTime,forsClock,Nat.sub_zero,div_self hk',one_mul]
  linarith only [X.time_width]

theorem forsReverseTime_target (π : Measure V) (k : ℕ) :
    Oracle.physicalOutputLaw π (X.forsReverseTime k k) = gaussianVarianceTarget π X.δ := by
  simp only [forsReverseTime,Nat.sub_self, X.fors_target_law, X.forsVariance_zero]

/-- The exact paper grid, in source's increasing variance order on the
right and implementation's decreasing variance chronological order on
the left. The hot initialization costs at most ξ²/2, unconditionally. -/
theorem forsUncutKL_le_sum_local (π : Measure V) [IsProbabilityMeasure π]
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂π) ≤ ENNReal.ofReal (d:ℝ))
    (score : ℝ → V → V) (hs : Measurable (Function.uncurry score))
    {k : ℕ} (hk : 0<k) :
    klDiv (gaussianVarianceTarget π X.δ) (uncutPhysicalFORSEndpoint score X.a (X.forsPaidClock k) k) ≤
      ENNReal.ofReal (X.ξ^2/2) +
        ∑ i ∈ Finset.range k, heatRowKL π score hs (X.forsClock k (i+1),X.forsClock k i) := by
  have h := uncutPhysicalFORSEndpoint_KL_from_local π score hs (X.forsReverseTime k)
    (X.forsReverseTime_mono k) k
  rw [X.forsReverseTime_target, X.forsReverseTime_initial hk] at h
  have hi := X.physical_initial_KL_le π hm
  rw [←X.initial_noiseVariance_eq,gaussianVarianceTarget_dirac_zero,
    ←Oracle.noiseScale_eq_sqrt] at hi
  have he :
      ∑ j ∈ Finset.range k, heatRowKL π score hs (X.forsReverseTime k j,X.forsReverseTime k (j+1)) =
      ∑ i ∈ Finset.range k, heatRowKL π score hs (X.forsClock k (i+1),X.forsClock k i) := by
    rw [←Finset.sum_range_reflect (fun i => heatRowKL π score hs (X.forsClock k (i+1),X.forsClock k i)) k]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have h1 : k-j=k-1-j+1 := by omega
    have h2 : k-(j+1)=k-1-j := by omega
    simp only [forsReverseTime,h1,h2]
  rw [he] at h
  exact h.trans (add_le_add_left hi _)

/-- Local analytic inequalities in the paper's physical increasing-variance
order give a quantitative bound for the actual paid fallback, including
both cutoffs and the true Gaussian initialization. -/
theorem forsPaidKL_from_local (π : Measure V) [IsProbabilityMeasure π]
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂π) ≤ ENNReal.ofReal (d:ℝ))
    (score : ℝ → V → V) (hs : Measurable (Function.uncurry score)) {k : ℕ} (hk : 0<k)
    (B ε : ℝ) (hB : 0≤B) (hε : 0<ε) (hε1 : ε≤1)
    (hlocal : (∑ i ∈ Finset.range k, heatRowKL π score hs (X.forsClock k (i+1),X.forsClock k i))
      ≤ ENNReal.ofReal B) :
    let n := innerQueryCutoff (rejectionRowTolerance k (ε/2))
    let R := finiteRejectionAttemptCap k (ε/2) (Real.exp (-2)/2)
    let output := (fullTapeLaw d k R n 1).map (fun w =>
      (SqrtDiffusion.Algorithm.Execution.ScoreProgram.run score
        (paidFiniteFORS 1 X.a (fun i => X.forsPaidClock k i.val) w)).1)
    klDiv (gaussianVarianceTarget π X.δ) output ≠ ∞ ∧
      (klDiv (gaussianVarianceTarget π X.δ) output).toReal ≤ X.ξ^2/2 + B + ε := by
  intro n R output
  have H := (X.forsUncutKL_le_sum_local π hm score hs hk).trans (add_le_add_right hlocal _)
  rw [←ENNReal.ofReal_add (by positivity) hB] at H
  have hf := H.trans_lt ENNReal.ofReal_lt_top
  have ha := paidFiniteFORS_forwardKL_vs_uncut (gaussianVarianceTarget π X.δ) score hs X.a
    (X.forsPaidClock k) k ε hε hε1 hf.ne
  have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top H
  rw [ENNReal.toReal_ofReal (by positivity)] at hb
  exact ⟨ha.1,ha.2.trans (add_le_add_left hb _)⟩

end SqrtDiffusion.NovemberGridPadding.SinglePath.PaperPhysicalInput
