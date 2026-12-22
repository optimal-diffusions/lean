import SqrtDiffusion.CurrentUpper.PredictorImplementation
import SqrtDiffusion.Predictor.NovemberCausalPhysical

/-! The current right-cell velocity and continuous causal position have the
literal nodal values, while finite knot changes leave their integrals intact. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory Set SqrtDiffusion.Predictor SqrtDiffusion.Predictor.NovemberCausal
open scoped BigOperators
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Cardinal interpolation at the left node returns the stored datum. -/
theorem square_cellVelocity_left {H : ℝ} (hH : 0<H) {m J r : ℕ}
    (hm : 0<m) (hr : 2*r^2≤m) (z cache : E) (oracle : ℕ → E → E)
    {i : ℕ} (hi : m ≤ i) :
    let mesh := squareMesh H m J r hm hr
    cellVelocity mesh (squareWeights H m J r hm hr) cache oracle z i (mesh.time i) =
      oracle i (position mesh z cache oracle i) := by
  let mesh := squareMesh H m J r hm hr
  let data := fun j : Fin (r+1) => datum mesh cache oracle (history mesh z cache oracle i) (mesh.stencil i j)
  have hzero : SquareSpaced.node (0 : Fin (r+1))=0 := by simp [SquareSpaced.node]
  have hweights : (∑ j : Fin (r+1),lagrangeWeight SquareSpaced.node j 0 • data j)=data 0 := by
    change vectorInterpolate SquareSpaced.node data 0=data 0
    rw [← hzero]
    exact vectorInterpolate_at_node SquareSpaced.node (SquareSpaced.node_injective r) data 0
  have hs := (squareStencil_spec H (J:=J) hm hr hi (0 : Fin (r+1))).2
  have hindex : mesh.stencil i (0 : Fin (r+1))=i := by
    apply (strictMono_nat_of_lt_succ (elapsedTime_lt_succ hH hm J)).injective
    change elapsedTime H m J (squareStencilIndex m i (0 : Fin (r+1)))=elapsedTime H m J i
    simpa only [Fin.val_zero,Nat.cast_zero,zero_pow (by decide : 2≠0),mul_zero,sub_zero] using hs
  change Real.exp (mesh.time i) • cache+
    (∑ j : Fin (r+1),lagrangeWeight SquareSpaced.node j
      ((mesh.time i-mesh.time i)/(mesh.time (i+1)-mesh.time i)) • data j)=_
  rw [sub_self,zero_div,hweights]
  dsimp only [data]
  rw [hindex]
  have hi0 : i≠0 := by omega
  simp only [datum,hi0,ite_false,position]
  abel

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Position values agree at every knot, so changing from left-cell to
right-cell ownership does not change the position anywhere. -/
theorem sourceRightGlue_position_eq (clock : ℕ → ℝ) (hclock : StrictMono clock)
    (cell : ℕ → ℝ → E) (initial : E) (knots : ℕ → E)
    (hInit : initial=knots 0) (hleft : ∀ i,cell i (clock i)=knots i)
    (hright : ∀ i,cell i (clock (i+1))=knots (i+1)) (N : ℕ) (t : ℝ) :
    sourceRightGlue clock cell initial N t=glue clock cell initial N t := by
  induction N with
  | zero => rfl
  | succ N ih =>
    by_cases ht : t<clock N
    · simpa only [sourceRightGlue,glue,ht,ite_true,ht.le] using ih
    · by_cases he : t=clock N
      · subst t
        simp only [sourceRightGlue,lt_self_iff_false,ite_false,glue,le_refl,ite_true,hleft]
        exact (glue_right_endpoint clock cell initial knots hInit
          (fun i => hclock (Nat.lt_succ_self i)) hright N).symm
      · have ht' : ¬t≤clock N := by exact not_le.2 (lt_of_le_of_ne (not_lt.1 ht) (Ne.symm he))
        simp only [sourceRightGlue,glue,ht,ht',ite_false]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Velocities may differ at knots, but these are a finite set of zero
Lebesgue measure. The pointwise source convention is kept explicitly. -/
theorem sourceRightGlue_ae_eq (clock : ℕ → ℝ) (cell : ℕ → ℝ → E)
    (initial : E) (N : ℕ) :
    sourceRightGlue clock cell initial N =ᵐ[volume] glue clock cell initial N := by
  induction N with
  | zero => exact .rfl
  | succ N ih =>
    have hne : ∀ᵐ t : ℝ ∂volume,t≠clock N := by
      apply ae_iff.2
      simpa only [not_not,Set.ofPred_eq_eq_singleton] using (measure_singleton (clock N) : (volume : Measure ℝ) {clock N}=0)
    filter_upwards [ih,hne] with t ht hne
    by_cases hlt : t<clock N
    · simp only [sourceRightGlue,glue,hlt,hlt.le,ite_true,ht]
    · have hnle : ¬t≤clock N := by exact not_le.2 (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
      simp only [sourceRightGlue,glue,hlt,hnle,ite_false]

/-- Exact integral representation of the current startup-skipping predictor,
with right-cell pointwise velocity and the actual stored causal history. -/
theorem source_physical_prefix_fundamental [CompleteSpace E] {H : ℝ} (hH : 0<H)
    {m J r : ℕ} (hm : 0<m) (hr : 2*r^2≤m) (z cache : E) (oracle : ℕ → E → E)
    (N : ℕ) (t : ℝ) (ht0 : 0≤t) (htN : t≤elapsedTime H m J N) :
    let mesh := squareMesh H m J r hm hr
    let weights := squareWeights H m J r hm hr
    let raw := sourceOracle mesh cache oracle
    let pos := sourceRightGlue mesh.time (causalPoint mesh weights z cache raw) z N
    let vel := sourceRightGlue mesh.time (causalVelocity mesh weights z cache raw) 0 N
    IntervalIntegrable vel volume 0 t ∧ (∫ u in 0..t,vel u)=pos t-z := by
  intro mesh weights raw pos vel
  have hclock : StrictMono mesh.time := strictMono_nat_of_lt_succ (elapsedTime_lt_succ hH hm J)
  have hEq := sourceRightGlue_position_eq mesh.time hclock
    (causalPoint mesh weights z cache raw) z (position mesh z cache raw) rfl
    (fun i => causalPoint_left mesh weights z cache raw i (elapsedTime_zero H m J))
    (fun i => causalPoint_right mesh weights z cache raw i (hclock (Nat.lt_succ_self i)).ne') N t
  have hAE := sourceRightGlue_ae_eq mesh.time (causalVelocity mesh weights z cache raw) (0:E) N
  have hf := physical_prefix_fundamental hH hm hr z cache raw N t ht0 htN
  refine ⟨hf.1.congr_ae (ae_restrict_of_ae hAE.symm),?_⟩
  rw [intervalIntegral.integral_congr_ae (hAE.mono (fun _ hh _ => hh)),hf.2,← hEq]

end SqrtDiffusion.CurrentUpper
