import SqrtDiffusion.Predictor.NovemberRetainedMeasurable
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Logic.Equiv.Fin.Basic

/-! A quantitative net uses one representative from each occupied square.
There are only two time coordinates, independent of the data dimension. -/
noncomputable section
open Set
namespace SqrtDiffusion.Predictor.NovemberCausal

private theorem abs_sub_le_of_floor_bin (x y D δ : ℝ) (hδ : 0 < δ)
    (hx : 0 ≤ (x+D)/δ) (hy : 0 ≤ (y+D)/δ)
    (h : ⌊(x+D)/δ⌋₊ = ⌊(y+D)/δ⌋₊) : |x-y| ≤ δ := by
  have hxlo := Nat.floor_le hx
  have hylo := Nat.floor_le hy
  have hxhi := Nat.lt_floor_add_one ((x+D)/δ)
  have hyhi := Nat.lt_floor_add_one ((y+D)/δ)
  rw [h] at hxlo hxhi
  have hxy : (x+D)/δ-(y+D)/δ ≤ 1 := by linarith
  have hyx : (y+D)/δ-(x+D)/δ ≤ 1 := by linarith
  rw [← sub_div,add_sub_add_right_eq_sub,div_le_iff₀ hδ,one_mul] at hxy hyx
  exact abs_le.mpr ⟨by linarith, hxy⟩

/-- The bounded subset need not be closed. Every chosen net point lies in
the set, and empty cells may reuse any given point of the set. -/
theorem exists_complex_net_of_norm_le (T : Set ℂ) (hT : T.Nonempty)
    {H ε : ℝ} (_hH : 0 ≤ H) (hε : 0 < ε) (hr : ∀ t ∈ T, ‖t‖ ≤ H) :
    let N := Nat.ceil (4*H/ε)+1
    ∃ net : Fin (N*N) → ℂ, (∀ i, net i ∈ T) ∧
      ∀ t ∈ T, ∃ i, ‖t-net i‖ ≤ ε := by
  classical
  dsimp only
  let δ := ε/2
  let N := Nat.ceil (4*H/ε)+1
  have hδ : 0 < δ := by unfold δ; positivity
  have hAB (x : ℝ) (hx : |x| ≤ H) :
      0 ≤ (x+H)/δ ∧ (x+H)/δ ≤ 4*H/ε := by
    have ha := (abs_le.mp hx).1
    have hb := (abs_le.mp hx).2
    refine ⟨div_nonneg (by linarith) hδ.le,?_⟩
    apply (div_le_iff₀ hδ).mpr
    have he : 4*H/ε*δ = 2*H := by unfold δ; field_simp; ring
    rw [he]
    linarith
  let index (x : ℝ) (hx : |x| ≤ H) : Fin N :=
    ⟨⌊(x+H)/δ⌋₊,
      (Nat.floor_mono (hAB x hx).2).trans_lt
        ((Nat.floor_le_ceil _).trans_lt (Nat.lt_succ_self _))⟩
  have hre (z : T) : |(z:ℂ).re| ≤ H := (Complex.abs_re_le_norm _).trans (hr _ z.2)
  have him (z : T) : |(z:ℂ).im| ≤ H := (Complex.abs_im_le_norm _).trans (hr _ z.2)
  let bin (z : T) := (index (z:ℂ).re (hre z),index (z:ℂ).im (him z))
  obtain ⟨z₀,hz₀⟩ := hT
  let select (j : Fin N × Fin N) : T :=
    if h : ∃ z : T, bin z = j then h.choose else ⟨z₀,hz₀⟩
  let equiv := (finProdFinEquiv : Fin N × Fin N ≃ Fin (N*N))
  let net (i : Fin (N*N)) : ℂ := select (equiv.symm i)
  refine ⟨net,fun i => (select (equiv.symm i)).2,?_⟩
  intro t ht
  let z : T := ⟨t,ht⟩
  let j := bin z
  let d := select j
  have he : bin d = j := by
    have hb : ∃ z : T, bin z = j := ⟨z,rfl⟩
    unfold d select
    rw [dite_eq_left hb]
    exact hb.choose_spec
  have h₁ :
      ⌊(t.re+H)/δ⌋₊ = ⌊((d:ℂ).re+H)/δ⌋₊ :=
    (congrArg (fun q : Fin N × Fin N => q.1.val) he).symm
  have h₂ :
      ⌊(t.im+H)/δ⌋₊ = ⌊((d:ℂ).im+H)/δ⌋₊ :=
    (congrArg (fun q : Fin N × Fin N => q.2.val) he).symm
  have b₁ := abs_sub_le_of_floor_bin t.re (d:ℂ).re H δ hδ
    (hAB _ (hre z)).1 (hAB _ (hre d)).1 h₁
  have b₂ := abs_sub_le_of_floor_bin t.im (d:ℂ).im H δ hδ
    (hAB _ (him z)).1 (hAB _ (him d)).1 h₂
  refine ⟨equiv j,?_⟩
  have he' : net (equiv j) = (d:ℂ) := by unfold net d; rw [Equiv.symm_apply_apply]
  rw [he']
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re,Complex.sub_im]
  exact (add_le_add b₁ b₂).trans_eq (by unfold δ; ring)


open MeasureTheory
open scoped ENNReal
variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- Finite exclusion with explicit quadratic net size. Moment bounds are
integrated only on the starts retained before the corresponding Picard
test, and the score modulus is needed only on those same starts. -/
theorem measure_picardRetainedStart_exception_of_modulus
    (initial : Set E) (s H γ τ₀ p ℓ : ℝ) (N : ℕ)
    {Hmax ε M : ℝ} (hH : 0 ≤ Hmax) (hε : 0 < ε) (hM : 0 ≤ M)
    (hMargin : M*ε ≤ 1)
    (hNonempty : (centeredPicardTimeDomain H γ τ₀).Nonempty)
    (hr : ∀ t ∈ centeredPicardTimeDomain H γ τ₀, ‖t‖ ≤ Hmax)
    (hMod : ∀ k < N, ∀ z ∈ picardRetainedStart prior initial s H γ τ₀ p ℓ k,
      ∀ t ∈ centeredPicardTimeDomain H γ τ₀, ∀ u ∈ centeredPicardTimeDomain H γ τ₀,
        |picardStartScore prior s p k t z-picardStartScore prior s p k u z| ≤ M*‖t-u‖)
    (C : ℝ≥0∞)
    (hMom : ∀ k < N, ∀ t ∈ centeredPicardTimeDomain H γ τ₀,
      (∫⁻ z in picardRetainedStart prior initial s H γ τ₀ p ℓ k,
        ENNReal.ofReal (Real.exp (picardStartScore prior s p k t z))
        ∂Channel.outputLaw prior s) ≤ C) :
    let J := Nat.ceil (4*Hmax/ε)+1
    (Channel.outputLaw prior s) (initial \ picardRetainedStart prior initial s H γ τ₀ p ℓ N) ≤
      (N : ℝ≥0∞)*((J*J : ℕ):ℝ≥0∞)*(C/ENNReal.ofReal (Real.exp (ℓ-3))) := by
  dsimp only
  let T := centeredPicardTimeDomain H γ τ₀
  obtain ⟨net,hNet,hCover⟩ := exists_complex_net_of_norm_le T hNonempty hH hε hr
  apply measure_picardRetainedStart_exception_le_of_transport prior (Channel.outputLaw prior s)
    initial s H γ τ₀ p ℓ N net C
  · intro k hk z hz t ht
    refine picardStartScore_net_margin prior initial s H γ τ₀ p ℓ M ε k net hMargin hM hz ?_
      (hMod k hk) t ht
    intro u hu
    obtain ⟨j,hj⟩ := hCover u hu
    exact ⟨j,hNet j,hj⟩
  · intro k hk j
    exact hMom k hk (net j) (hNet j)

end SqrtDiffusion.Predictor.NovemberCausal
