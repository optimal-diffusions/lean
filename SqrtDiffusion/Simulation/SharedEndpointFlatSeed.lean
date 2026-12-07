import SqrtDiffusion.Simulation.SharedEndpointGeometry
import SqrtDiffusion.Simulation.GaussianCoin
import SqrtDiffusion.Simulation.FiniteAttempts

/-! Exact sequential flat scalar-Gaussian allocation, with no repeated coordinates. -/

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace SqrtDiffusion.Simulation

/-- Currying a finite dependent Gaussian coordinate family preserves its product law. -/
lemma scalarNormal_curry_preserving {r : ℕ} (b : Fin r → ℕ) :
    MeasurePreserving (MeasurableEquiv.piCurry (fun (i : Fin r) (_ : Fin (b i)) => ℝ))
      (Measure.pi fun _ : (i : Fin r) × Fin (b i) => gaussianReal 0 1)
      (Measure.pi fun i => scalarNormalLaw (b i)) := by
  let e := MeasurableEquiv.piCurry (fun (i : Fin r) (_ : Fin (b i)) => ℝ)
  apply MeasurePreserving.symm e.symm
  refine ⟨e.symm.measurable, ?_⟩
  apply (Measure.pi_eq fun s hs => ?_).symm
  rw [MeasurableEquiv.map_apply]
  have hpre : e.symm ⁻¹' (univ.pi s) =
      univ.pi (fun i => univ.pi (fun j => s ⟨i,j⟩)) := by
    ext f
    simp only [e, MeasurableEquiv.coe_piCurry_symm, Set.mem_preimage, Set.mem_pi,
      Set.mem_univ, forall_true_left]
    exact ⟨fun h i j => h ⟨i,j⟩, fun h ⟨i,j⟩ => h i j⟩
  rw [hpre, Measure.pi_pi]
  simp only [scalarNormalLaw, Measure.pi_pi]
  rw [Fintype.prod_sigma]

/-- Split a flat block at the specified coordinate, preserving its literal order. -/
def scalarNormalSplitEquiv (a b : ℕ) :
    ScalarNormalBlock (a+b) ≃ᵐ ScalarNormalBlock a × ScalarNormalBlock b :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin a ⊕ Fin b => ℝ) finSumFinEquiv.symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b => ℝ))

lemma scalarNormalSplitEquiv_preserving (a b : ℕ) :
    MeasurePreserving (scalarNormalSplitEquiv a b) (scalarNormalLaw (a+b))
      ((scalarNormalLaw a).prod (scalarNormalLaw b)) :=
  (measurePreserving_sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b => gaussianReal 0 1)).comp
    (measurePreserving_piCongrLeft (fun _ : Fin a ⊕ Fin b => gaussianReal 0 1) finSumFinEquiv.symm)

lemma scalarNormalSplitEquiv_fst (a b : ℕ) (g : ScalarNormalBlock (a+b)) (j : Fin a) :
    (scalarNormalSplitEquiv a b g).1 j = g (finSumFinEquiv (Sum.inl j)) := by
  change (MeasurableEquiv.piCongrLeft (fun _ : Fin a ⊕ Fin b => ℝ)
    finSumFinEquiv.symm g) (Sum.inl j) = _
  simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, Equiv.piCongrLeft']

lemma scalarNormalSplitEquiv_snd (a b : ℕ) (g : ScalarNormalBlock (a+b)) (j : Fin b) :
    (scalarNormalSplitEquiv a b g).2 j = g (finSumFinEquiv (Sum.inr j)) := by
  change (MeasurableEquiv.piCongrLeft (fun _ : Fin a ⊕ Fin b => ℝ)
    finSumFinEquiv.symm g) (Sum.inr j) = _
  simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, Equiv.piCongrLeft']

/-- Increasing `Fin` order, with the local coordinate at its exact prefix-sum offset. -/
def scalarNormalFamilyEquiv {r : ℕ} (b : Fin r → ℕ) :
    ScalarNormalBlock (∑ i, b i) ≃ᵐ ((i : Fin r) → ScalarNormalBlock (b i)) :=
  (MeasurableEquiv.piCongrLeft (fun _ : (i : Fin r) × Fin (b i) => ℝ)
    finSigmaFinEquiv.symm).trans
      (MeasurableEquiv.piCurry (fun (i : Fin r) (_ : Fin (b i)) => ℝ))

lemma scalarNormalFamilyEquiv_preserving {r : ℕ} (b : Fin r → ℕ) :
    MeasurePreserving (scalarNormalFamilyEquiv b) (scalarNormalLaw (∑ i, b i))
      (Measure.pi fun i => scalarNormalLaw (b i)) :=
  (scalarNormal_curry_preserving b).comp
    (measurePreserving_piCongrLeft
      (fun _ : (i : Fin r) × Fin (b i) => gaussianReal 0 1) finSigmaFinEquiv.symm)

@[simp] lemma scalarNormalFamilyEquiv_apply {r : ℕ} (b : Fin r → ℕ)
    (g : ScalarNormalBlock (∑ i, b i)) (i : Fin r) (j : Fin (b i)) :
    scalarNormalFamilyEquiv b g i j = g (finSigmaFinEquiv ⟨i,j⟩) := by
  simp [scalarNormalFamilyEquiv, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft,
    MeasurableEquiv.piCurry, Sigma.curry, Equiv.piCongrLeft']

def sharedOrderBlockSize (d n : ℕ) : ℕ := (n+2)+n*d
def sharedNormalCount (d : ℕ) {r : ℕ} (ν : Fin r → ℕ) : ℕ :=
  d + ∑ i, sharedOrderBlockSize d (ν i)

/-- Endpoint first, then each time/bridge block in increasing family index. -/
def sharedFlatEquiv (d : ℕ) {r : ℕ} (ν : Fin r → ℕ) :
    ScalarNormalBlock (sharedNormalCount d ν) ≃ᵐ SharedSeed d ν :=
  (scalarNormalSplitEquiv d (∑ i, sharedOrderBlockSize d (ν i))).trans
    ((MeasurableEquiv.refl _).prodCongr
      ((scalarNormalFamilyEquiv (fun i => sharedOrderBlockSize d (ν i))).trans
        (MeasurableEquiv.piCongrRight fun i => randomTimeBridgeFlatSeedEquiv d (ν i))))

lemma sharedFlatEquiv_preserving (d : ℕ) {r : ℕ} (ν : Fin r → ℕ) :
    MeasurePreserving (sharedFlatEquiv d ν) (scalarNormalLaw (sharedNormalCount d ν))
      (sharedSeedLaw d ν) := by
  have hp := measurePreserving_pi
    (fun i => scalarNormalLaw (sharedOrderBlockSize d (ν i)))
    (fun i => randomTimeBridgeSeedLaw d (ν i))
    (fun i => randomTimeBridgeFlatToSeed_preserving d (ν i))
  exact ((MeasurePreserving.id (scalarNormalLaw d)).prod
    (hp.comp (scalarNormalFamilyEquiv_preserving (fun i => sharedOrderBlockSize d (ν i))))).comp
      (scalarNormalSplitEquiv_preserving d (∑ i, sharedOrderBlockSize d (ν i)))

@[simp] lemma sharedFlatEquiv_left_inv (d : ℕ) {r : ℕ} (ν : Fin r → ℕ)
    (g : ScalarNormalBlock (sharedNormalCount d ν)) : (sharedFlatEquiv d ν).symm (sharedFlatEquiv d ν g) = g :=
  (sharedFlatEquiv d ν).symm_apply_apply g

@[simp] lemma sharedFlatEquiv_right_inv (d : ℕ) {r : ℕ} (ν : Fin r → ℕ) (g : SharedSeed d ν) :
    sharedFlatEquiv d ν ((sharedFlatEquiv d ν).symm g) = g := (sharedFlatEquiv d ν).apply_symm_apply g

/-- The four coin coordinates occur as `((c₀,c₁),(c₂,c₃))`. -/
def gaussianCoinFlatEquiv : ScalarNormalBlock 4 ≃ᵐ GaussianCoinSeed :=
  (scalarNormalSplitEquiv 2 2).trans
    (MeasurableEquiv.finTwoArrow.prodCongr MeasurableEquiv.finTwoArrow)

lemma gaussianCoinFlatEquiv_preserving :
    MeasurePreserving gaussianCoinFlatEquiv (scalarNormalLaw 4) gaussianCoinLaw :=
  ((measurePreserving_finTwoArrow (gaussianReal 0 1)).prod
    (measurePreserving_finTwoArrow (gaussianReal 0 1))).comp (scalarNormalSplitEquiv_preserving 2 2)

def sharedAttemptFlatEquiv (d : ℕ) {r : ℕ} (ν : Fin r → ℕ) :
    ScalarNormalBlock (sharedNormalCount d ν+4) ≃ᵐ SharedSeed d ν × GaussianCoinSeed :=
  (scalarNormalSplitEquiv (sharedNormalCount d ν) 4).trans
    ((sharedFlatEquiv d ν).prodCongr gaussianCoinFlatEquiv)

lemma sharedAttemptFlatEquiv_preserving (d : ℕ) {r : ℕ} (ν : Fin r → ℕ) :
    MeasurePreserving (sharedAttemptFlatEquiv d ν) (scalarNormalLaw (sharedNormalCount d ν+4))
      ((sharedSeedLaw d ν).prod gaussianCoinLaw) :=
  ((sharedFlatEquiv_preserving d ν).prod gaussianCoinFlatEquiv_preserving).comp
    (scalarNormalSplitEquiv_preserving (sharedNormalCount d ν) 4)

@[simp] lemma sharedAttemptFlatEquiv_left_inv (d : ℕ) {r : ℕ} (ν : Fin r → ℕ)
    (g : ScalarNormalBlock (sharedNormalCount d ν+4)) :
    (sharedAttemptFlatEquiv d ν).symm (sharedAttemptFlatEquiv d ν g) = g :=
  (sharedAttemptFlatEquiv d ν).symm_apply_apply g

@[simp] lemma sharedAttemptFlatEquiv_right_inv (d : ℕ) {r : ℕ} (ν : Fin r → ℕ)
    (g : SharedSeed d ν × GaussianCoinSeed) :
    sharedAttemptFlatEquiv d ν ((sharedAttemptFlatEquiv d ν).symm g) = g :=
  (sharedAttemptFlatEquiv d ν).apply_symm_apply g

def manuscriptOrders (m : ℕ) : Fin m → ℕ := fun i => i.val+1

lemma manuscriptOrders_sum (m : ℕ) : ∑ i, manuscriptOrders m i = perAttemptEvaluations m := by
  exact Fin.sum_univ_eq_sum_range (fun i => i+1) m

lemma manuscriptOrderBlocks_count (d m : ℕ) :
    ∑ i, sharedOrderBlockSize d (manuscriptOrders m i) = (d+1)*perAttemptEvaluations m+2*m := by
  simp only [sharedOrderBlockSize, Finset.sum_add_distrib, ← Finset.sum_mul,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, manuscriptOrders_sum]
  ring

lemma manuscriptNormalCount (d m : ℕ) :
    sharedNormalCount d (manuscriptOrders m) = d+(d+1)*perAttemptEvaluations m+2*m := by
  rw [sharedNormalCount, manuscriptOrderBlocks_count]
  omega

lemma manuscriptAttemptNormalCount (d m : ℕ) :
    sharedNormalCount d (manuscriptOrders m)+4 = d+(d+1)*(m*(m+1)/2)+2*m+4 := by
  rw [manuscriptNormalCount, perAttemptEvaluations_eq]

/-- The endpoint uses exactly the first `d` coordinates. -/
lemma sharedFlatEquiv_endpoint (d : ℕ) {r : ℕ} (ν : Fin r → ℕ)
    (g : ScalarNormalBlock (sharedNormalCount d ν)) (j : Fin d) :
    (sharedFlatEquiv d ν g).1 j = g (finSumFinEquiv (Sum.inl j)) := by
  exact scalarNormalSplitEquiv_fst d (∑ i, sharedOrderBlockSize d (ν i)) g j

/-- Each audited time block occurs before its order's bridge block. -/
lemma sharedFlatEquiv_time (d : ℕ) {r : ℕ} (ν : Fin r → ℕ)
    (g : ScalarNormalBlock (sharedNormalCount d ν)) (i : Fin r) (j : Fin (ν i+2)) :
    ((sharedFlatEquiv d ν g).2 i).1 j =
      g (finSumFinEquiv (Sum.inr (finSigmaFinEquiv ⟨i, finSumFinEquiv (Sum.inl j)⟩))) := by
  change scalarNormalFamilyEquiv (fun i => sharedOrderBlockSize d (ν i))
    (scalarNormalSplitEquiv d (∑ i, sharedOrderBlockSize d (ν i)) g).2 i
      (finSumFinEquiv (Sum.inl j)) = _
  exact (scalarNormalFamilyEquiv_apply (fun i => sharedOrderBlockSize d (ν i))
    (scalarNormalSplitEquiv d (∑ i, sharedOrderBlockSize d (ν i)) g).2 i _).trans
      (scalarNormalSplitEquiv_snd d _ g _)

/-- Bridge coordinates retain the audited within-order flat convention. -/
lemma sharedFlatEquiv_bridge (d : ℕ) {r : ℕ} (ν : Fin r → ℕ)
    (g : ScalarNormalBlock (sharedNormalCount d ν)) (i : Fin r) (j : Fin (ν i*d)) :
    ((sharedFlatEquiv d ν g).2 i).2 j =
      g (finSumFinEquiv (Sum.inr (finSigmaFinEquiv ⟨i, finSumFinEquiv (Sum.inr j)⟩))) := by
  change scalarNormalFamilyEquiv (fun i => sharedOrderBlockSize d (ν i))
    (scalarNormalSplitEquiv d (∑ i, sharedOrderBlockSize d (ν i)) g).2 i
      (finSumFinEquiv (Sum.inr j)) = _
  exact (scalarNormalFamilyEquiv_apply (fun i => sharedOrderBlockSize d (ν i))
    (scalarNormalSplitEquiv d (∑ i, sharedOrderBlockSize d (ν i)) g).2 i _).trans
      (scalarNormalSplitEquiv_snd d _ g _)

lemma sharedFlat_coordinate_offset (d : ℕ) {r : ℕ} (ν : Fin r → ℕ)
    (i : Fin r) (j : Fin (sharedOrderBlockSize d (ν i))) :
    (finSumFinEquiv (Sum.inr (finSigmaFinEquiv ⟨i,j⟩)) : Fin (sharedNormalCount d ν)).val =
      d + (∑ k : Fin i.val, sharedOrderBlockSize d (ν (Fin.castLE i.isLt.le k))) + j.val := by
  rw [finSumFinEquiv_apply_right, Fin.val_natAdd, finSigmaFinEquiv_apply]
  change d + ((∑ k : Fin i.val, sharedOrderBlockSize d (ν (Fin.castLE i.isLt.le k))) + j.val) = _
  omega

lemma gaussianCoinFlatEquiv_layout (g : ScalarNormalBlock 4) :
    gaussianCoinFlatEquiv g = ((g 0,g 1),(g 2,g 3)) := by
  ext <;> simp [gaussianCoinFlatEquiv, scalarNormalSplitEquiv, MeasurableEquiv.piCongrLeft,
    Equiv.piCongrLeft, Equiv.piCongrLeft', MeasurableEquiv.sumPiEquivProdPi,
    Equiv.sumPiEquivProdPi, MeasurableEquiv.finTwoArrow] <;> rfl

lemma manuscriptCompleteIncrements_count (m : ℕ) :
    ∑ i, (manuscriptOrders m i+1) = perAttemptEvaluations m+m := by
  simp [Finset.sum_add_distrib, manuscriptOrders_sum]

end SqrtDiffusion.Simulation
