import DiffusionLower.Revision20261203.PreprocessingSineExperimentRate
import DiffusionLower.Revision20261203.PreprocessingSinePhysicalField
import DiffusionLower.Revision20261203.PreprocessingDilationTraining

/-! Exact positive-query physical-to-split adapter for the sine
experiment. The actual program receives physical observations and its
ordinary ambient score vector. The proof only changes coordinates. -/
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1800000

variable {r k N : ℕ} {Ω Λ S O Z : Type*}
  [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace S] [MeasurableSpace O] [MeasurableSpace Z]

def physicalSineJoin (p : SineReply r) : Euc (r+1) :=
  physical_score_join p.1 (sineOneVector p.2)

theorem physicalSineJoin_measurable : Measurable (physicalSineJoin (r:=r)) := by
  let f : SineReply r → Euc r × Euc 1 := fun p => (p.1,sineOneVector p.2)
  have hS : Measurable sineOneVector := by
    have hm : Measurable (fun b : ℝ => b • sineOneVector 1) := measurable_id.smul measurable_const
    convert hm using 1
    funext b
    rw [← sineOneVector_eta (b • sineOneVector 1)]
    simp [sineOneVector_coord]
  have hF : Measurable f := measurable_fst.prodMk (hS.comp measurable_snd)
  change Measurable ((physicalBlockSplit r 1).symm ∘ f)
  exact (physicalBlockSplit r 1).symm.continuous.measurable.comp hF

theorem physicalSineJoin_coords (p : Euc (r+1)) : physicalSineJoin (physicalSineCoordinates p)=p := by
  unfold physicalSineJoin physicalSineCoordinates
  rw [sineOneVector_eta,physical_score_join_eq_symm,Prod.eta,ContinuousLinearEquiv.symm_apply_apply]

theorem physicalSineCoordinates_join (p : SineReply r) : physicalSineCoordinates (physicalSineJoin p)=p := by
  unfold physicalSineJoin physicalSineCoordinates
  rw [physical_split_score_join]
  change (p.1,sineOneVector p.2 0)=p
  rw [sineOneVector_coord,Prod.eta]

def sineEncodeQuery (q : PositiveQuery (r+1)) : SineQuery r :=
  ((q.val.1,(physicalSineCoordinates q.val.2).1),(physicalSineCoordinates q.val.2).2)
theorem sineEncodeQuery_measurable : Measurable (sineEncodeQuery (r:=r)) := by
  let y : PositiveQuery (r+1) → SineReply r := physicalSineCoordinates ∘ Prod.snd ∘ Subtype.val
  have hy : Measurable y := physicalSineCoordinates_measurable.comp
    (measurable_snd.comp measurable_subtype_coe)
  exact ((measurable_fst.comp measurable_subtype_coe).prodMk (measurable_fst.comp hy)).prodMk
    (measurable_snd.comp hy)

theorem physicalSineField_encode_exact (h T lo hi M B : ℝ) (books : SineBooks r k)
    (q : PositiveQuery (r+1)) :
    physicalSineJoin (sineMaskedSplitScore h T lo hi M B Finset.univ books (sineEncodeQuery q))=
      sinePhysicalField h T lo hi M B books q.val.1 q.val.2 := by
  apply (Function.LeftInverse.injective physicalSineJoin_coords)
  rw [physicalSineCoordinates_join]
  let t := q.val.1
  let y := q.val.2
  let c := sineNativePayloadApprox h T lo hi M B books t (physicalSineCoordinates y).1
      (physicalSineCoordinates y).2
  let e := physicalBlockSplit r 1
  have hh : e (sineScalarEmbed r c)=(0,sineOneVector c) := by
    rw [sineScalarEmbed_apply]
    exact physical_split_score_join _ _
  change sineMaskedSplitScore h T lo hi M B Finset.univ books (sineEncodeQuery q)=
    physicalSineCoordinates ((-1/(1+t)) • y+sineScalarEmbed r c)
  unfold sineMaskedSplitScore sineEncodeQuery physicalSineCoordinates
  change (((-1/(1+t)) • (e y).1),-(e y).2 0/(1+t)+
    (if _∈(Finset.univ : Finset (Orthant r)) then c else 0))=
    ((e ((-1/(1+t)) • y+sineScalarEmbed r c)).1,(e ((-1/(1+t)) • y+sineScalarEmbed r c)).2 0)
  rw [ite_eq_left (Finset.mem_univ _),map_add,map_smul,hh]
  congr 1
  · simp
  · change -(e y).2 0/(1+t)+c=(-1/(1+t))*(e y).2 0+sineOneVector c 0
    rw [sineOneVector_coord]
    ring

def sineDecodeDataset (D : Fin N → SineReply r) : Fin N → Euc (r+1) :=
  fun i => physicalSineJoin (D i)
theorem sineDecodeDataset_measurable : Measurable (sineDecodeDataset (r:=r) (N:=N)) :=
  Measurable.of_eval (fun i => physicalSineJoin_measurable.comp (measurable_pi_apply i))

def physicalSineSimulate
    (A : Algorithm Ω (PositiveQuery (r+1)) (Euc (r+1)) O) (g : O → Z) (hg : Measurable g) :
    Algorithm Ω (SineQuery r) (SineReply r) Z :=
  A.simulate (fun p => physicalSineJoin p.2) sineEncodeQuery sineEncodeQuery_measurable
    (physicalSineJoin_measurable.comp measurable_snd) g hg

theorem physicalSineSimulate_result
    (A : Algorithm Ω (PositiveQuery (r+1)) (Euc (r+1)) O) (g : O → Z) (hg : Measurable g)
    (f : SineQuery r → SineReply r) (ω : Ω) :
    (physicalSineSimulate A g hg).result f ω=g (A.result (fun q => physicalSineJoin (f (sineEncodeQuery q))) ω) :=
  A.result_simulate _ _ _ _ _ _ f ω

theorem physicalSineSimulate_count
    (A : Algorithm Ω (PositiveQuery (r+1)) (Euc (r+1)) O) (g : O → Z) (hg : Measurable g)
    (f : SineQuery r → SineReply r) (ω : Ω) :
    (physicalSineSimulate A g hg).queryCount f ω=A.queryCount (fun q => physicalSineJoin (f (sineEncodeQuery q))) ω := by
  classical
  unfold Algorithm.queryCount
  apply tsum_congr
  intro n
  have h : (physicalSineSimulate A g hg).Active f ω n ↔
      A.Active (fun q => physicalSineJoin (f (sineEncodeQuery q))) ω n := by
    simp only [Algorithm.Active,physicalSineSimulate,Algorithm.stopped_simulate]
  simp only [h]

def nativeSineOffline
    (A : Algorithm ((Fin N → Euc (r+1)) × Ω) (PositiveQuery (r+1)) (Euc (r+1)) S) :
    SineOffline r N Ω S :=
  pullbackAlgorithmSeed (physicalSineSimulate A id measurable_id)
    (fun p => (sineDecodeDataset p.1,p.2)) ((sineDecodeDataset_measurable.comp measurable_fst).prodMk measurable_snd)

def nativeSineFresh
    (F : Algorithm (((Fin N → Euc (r+1)) × S) × Λ) (PositiveQuery (r+1)) (Euc (r+1)) (Euc (r+1))) :
    SineFresh r N S Λ :=
  pullbackAlgorithmSeed (physicalSineSimulate F physicalSineCoordinates physicalSineCoordinates_measurable)
    (fun p => ((sineDecodeDataset p.1.1,p.1.2),p.2))
    (((sineDecodeDataset_measurable.comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.comp measurable_fst)).prodMk measurable_snd)

theorem nativeSine_exact_two_phase_counts
    (A : Algorithm ((Fin N → Euc (r+1)) × Ω) (PositiveQuery (r+1)) (Euc (r+1)) S)
    (F : Algorithm (((Fin N → Euc (r+1)) × S) × Λ) (PositiveQuery (r+1)) (Euc (r+1)) (Euc (r+1)))
    (d : Fin N → SineReply r) (ω : Ω) (l : Λ)
    (h T lo hi M B : ℝ) (books : SineBooks r k) :
    let f := sineMaskedSplitScore h T lo hi M B Finset.univ books
    let o := fun q : PositiveQuery (r+1) => sinePhysicalField h T lo hi M B books q.val.1 q.val.2
    let D := sineDecodeDataset d
    let s := A.result o (D,ω)
    let sN := (nativeSineOffline A).result f (d,ω)
    sN=s ∧
    (nativeSineOffline A).queryCount f (d,ω)=A.queryCount o (D,ω) ∧
    (nativeSineFresh F).queryCount f ((d,sN),l)=F.queryCount o ((D,s),l) ∧
    (nativeSineFresh F).result f ((d,sN),l)=physicalSineCoordinates (F.result o ((D,s),l)) := by
  intro f o D s sN
  have he : (fun q => physicalSineJoin (f (sineEncodeQuery q)))=o :=
    funext (physicalSineField_encode_exact h T lo hi M B books)
  have hs : sN=s := by
    unfold sN nativeSineOffline s
    simp only [pullbackAlgorithmSeed_result,physicalSineSimulate_result,id_eq,he]
    rfl
  refine ⟨hs,?_,?_⟩
  · simp only [nativeSineOffline,pullbackAlgorithmSeed_count,physicalSineSimulate_count,he]
    rfl
  rw [hs]
  constructor
  · simp only [nativeSineFresh,pullbackAlgorithmSeed_count,physicalSineSimulate_count,he]
    rfl
  · simp only [nativeSineFresh,pullbackAlgorithmSeed_result,physicalSineSimulate_result,he]
    rfl

end
end DiffusionLower.Revision20261203
