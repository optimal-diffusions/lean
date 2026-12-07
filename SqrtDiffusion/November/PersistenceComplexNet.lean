import SqrtDiffusion.November.PersistenceMovingExitMass
open Real Set
noncomputable section
namespace SqrtDiffusion.November

/-- Select one point of the original domain per occupied coordinate cell.
The estimate holds even if the domain is neither closed nor measurable. -/
theorem persistence_complex_net (U : Set ℂ) {H ρ : ℝ} (hρ : 0<ρ) (bounded : ∀ z∈U,‖z‖≤2*H) :
    ∃ J : Finset ℂ,(∀ u∈J,u∈U) ∧ (∀ t∈U,∃ u∈J,‖t-u‖≤ρ) ∧ J.card≤(⌊8*H/ρ⌋₊+1)^2 := by
  classical
  let N := ⌊8*H/ρ⌋₊+1
  let v := fun x : ℝ => 2*(x+2*H)/ρ
  have ind (x : ℝ) (h : |x|≤2*H) : ⌊v x⌋₊<N := by
    apply Nat.lt_succ_of_le
    apply Nat.floor_mono
    exact (div_le_div_iff_of_pos_right hρ).mpr (by linarith only [(abs_le.mp h).2])
  let index : U→Fin N × Fin N := fun z =>
    (⟨⌊v z.val.re⌋₊,ind _ ((Complex.abs_re_le_norm _).trans (bounded z z.property))⟩,
     ⟨⌊v z.val.im⌋₊,ind _ ((Complex.abs_im_le_norm _).trans (bounded z z.property))⟩)
  let active := Set.range index
  let pick : active→U := fun i => Classical.choose i.property
  have hp (i : active) : index (pick i)=i.val := Classical.choose_spec i.property
  let J := Finset.univ.image (fun i : active => (pick i).val)
  have close {x y : ℝ} (hx : |x|≤2*H) (hy : |y|≤2*H) (eq : ⌊v x⌋₊=⌊v y⌋₊) : |x-y|≤ρ/2 := by
    have positive (z : ℝ) (hz : |z|≤2*H) : 0≤v z := div_nonneg (by linarith only [(abs_le.mp hz).1]) hρ.le
    have lx := Nat.floor_le (positive x hx)
    have ly := Nat.floor_le (positive y hy)
    have ux := Nat.lt_floor_add_one (v x)
    have uy := Nat.lt_floor_add_one (v y)
    rw [eq] at lx ux
    have left : v x<v y+1 := by linarith only [ly,ux]
    have right : v y<v x+1 := by linarith only [lx,uy]
    dsimp only [v] at left right
    field_simp [hρ.ne'] at left right
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  refine ⟨J,?_,?_,?_⟩
  · intro u hu
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    exact (pick i).property
  · intro t ht
    let z : U := ⟨t,ht⟩
    let i : active := ⟨index z,⟨z,rfl⟩⟩
    let y := pick i
    refine ⟨y,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,?_⟩
    have e : index z=index y := (hp i).symm
    have eqr := congrArg (fun a : Fin N × Fin N => a.1.val) e
    have eqi := congrArg (fun a : Fin N × Fin N => a.2.val) e
    have rx := close ((Complex.abs_re_le_norm _).trans (bounded t ht)) ((Complex.abs_re_le_norm _).trans (bounded y y.property)) eqr
    have ix := close ((Complex.abs_im_le_norm _).trans (bounded t ht)) ((Complex.abs_im_le_norm _).trans (bounded y y.property)) eqi
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    simp only [Complex.sub_re,Complex.sub_im]
    linarith only [rx,ix]
  · apply Finset.card_image_le.trans
    rw [Finset.card_univ]
    exact (Fintype.card_subtype_le _).trans_eq (by simp [N,pow_two])
end SqrtDiffusion.November
