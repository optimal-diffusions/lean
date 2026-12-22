import DiffusionLower.Revision20261203.PreprocessingSineSignGeometry
import DiffusionLower.Ambiguity.GaussianDecoder

/-! Actual latent-label activation and sign preservation for the
small-smoothing signed recognition test. The only lost clean mask
mass is in the coordinate strips; noisy crossing pays its own mass. -/

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1700000

variable {r : ℕ}

theorem orthantMask_matches_away_from_strips {h : ℝ} (hh : 0<h)
    (z : Euc r) (hz : ∀ i, 2*h≤|z i|) :
    orthantMask h (trueOrthant z) z=1 := by
  unfold orthantMask
  apply Finset.prod_eq_one
  intro i _
  have he : orthantSign (trueOrthant z i)*z i=|z i| := by
    unfold trueOrthant
    by_cases H : 0≤z i
    · simp [H,orthantSign,abs_of_nonneg H]
    · simp [H,orthantSign,abs_of_neg (lt_of_not_ge H)]
  rw [he]
  exact Dense.cutoff_of_two_le ((le_div_iff₀ hh).2 (by linarith only [hz i]))

theorem standardGaussian_label_strip_loss {h : ℝ} (hh : 0≤h) :
    (stdGaussian (Euc r)) {z | ∃ i : Fin r, |z i|≤2*h}≤
      ENNReal.ofReal (4*(r:ℝ)*h) := by
  let G := stdGaussian (Euc r)
  let F := fun i : Fin r => {z : Euc r | |z i|≤2*h}
  have hU : {z | ∃ i : Fin r, |z i|≤2*h}=⋃ i, F i := by ext z; simp [F]
  have hf (i : Fin r) : G (F i)≤ENNReal.ofReal (4*h) := by
    have hS : F i=(fun z : Euc r => z i) ⁻¹' Icc (-(2*h)) (2*h) := by
      ext z
      change |z i|≤2*h ↔ -(2*h)≤z i ∧ z i≤2*h
      exact abs_le
    rw [hS,← Measure.map_apply (by fun_prop) measurableSet_Icc,Ambiguity.stdGaussian_map_coordinate]
    exact (standardPhysicalGaussian_interval_about_zero (2*h) (by positivity)).trans_eq
      (by congr 1; ring)
  rw [hU]
  calc
    _ ≤ ∑' i, G (F i) := measure_iUnion_le F
    _ ≤ ∑' _ : Fin r, ENNReal.ofReal (4*h) := ENNReal.tsum_le_tsum hf
    _ = _ := by
      rw [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg r)]
      congr 1
      ring

theorem actualGaussian_orthant_noisy_crossing_probability {s : ℝ} (hs : 0≤s) :
    ((stdGaussian (Euc r)).prod (stdGaussian (Euc r)))
      {p | trueOrthant p.1 ≠ trueOrthant (p.1+s • p.2)}≤
        ENNReal.ofReal (2*(r:ℝ)*s) := by
  let G := stdGaussian (Euc r)
  let F := fun i : Fin r => {p : Euc r × Euc r |
    (decide (0≤p.1 i):Bool)≠decide (0≤p.1 i+s*p.2 i)}
  have hU : {p : Euc r × Euc r | trueOrthant p.1 ≠ trueOrthant (p.1+s • p.2)}=⋃ i, F i := by
    ext p
    simp only [F,mem_iUnion,mem_ofPred_eq]
    constructor
    · intro h
      by_contra! H
      apply h
      funext i
      exact H i
    · rintro ⟨i,hi⟩ h
      exact hi (congrFun h i)
  have hF (i : Fin r) : (G.prod G) (F i)≤ENNReal.ofReal (2*s) := by
    let p₀ := fun z : Euc r => z i
    let P : Euc r × Euc r → ℝ × ℝ := Prod.map p₀ p₀
    let E := {p : ℝ × ℝ | (decide (0≤p.1):Bool)≠decide (0≤p.1+s*p.2)}
    have hp : Measurable p₀ := by unfold p₀; fun_prop
    have hP : Measurable P := hp.prodMap hp
    have hE : MeasurableSet E := by
      let A := {p : ℝ × ℝ | 0≤p.1}
      let B := {p : ℝ × ℝ | 0≤p.1+s*p.2}
      have hhA : MeasurableSet A := measurableSet_le measurable_const measurable_fst
      have hhB : MeasurableSet B := measurableSet_le measurable_const (by fun_prop)
      have hP' : E=(A∩Bᶜ) ∪ (Aᶜ∩B) := by
        ext p
        by_cases hA' : 0≤p.1 <;> by_cases hB' : 0≤p.1+s*p.2 <;> simp [E,A,B,hA',hB']
      rw [hP']
      exact (hhA.inter hhB.compl).union (hhA.compl.inter hhB)
    change (G.prod G) (P ⁻¹' E)≤_
    rw [← Measure.map_apply hP hE]
    unfold P G p₀
    rw [← Measure.map_prod_map _ _ hp hp,Ambiguity.stdGaussian_map_coordinate]
    exact scalar_gaussian_noising_sign_loss hs
  rw [hU]
  calc
    _ ≤ ∑' i, (G.prod G) (F i) := measure_iUnion_le F
    _ ≤ ∑' _ : Fin r, ENNReal.ofReal (2*s) := ENNReal.tsum_le_tsum hF
    _ = _ := by
      rw [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg r)]
      congr 1
      ring

theorem measurableSet_trueOrthant_fiber (j : Orthant r) :
    MeasurableSet {z : Euc r | trueOrthant z=j} := by
  let A := fun i : Fin r => {z : Euc r | decide (0≤z i)=j i}
  have hA (i : Fin r) : MeasurableSet (A i) := by
    have hm : Measurable (fun z : Euc r => z i) := by fun_prop
    cases h : j i
    · convert hm (measurableSet_Iio (a:=(0:ℝ))) using 1
      ext z
      simp [A,h,not_le]
    · convert hm (measurableSet_Ici (a:=(0:ℝ))) using 1
      ext z
      simp [A,h]
  have hE : {z : Euc r | trueOrthant z=j}=⋂ i, A i := by
    ext z
    simp only [mem_iInter,A,mem_ofPred_eq]
    exact funext_iff
  rw [hE]
  exact MeasurableSet.iInter hA

theorem actual_clean_unexposed_orthant_mass (U : Finset (Orthant r)) :
    (stdGaussian (Euc r)) {z | trueOrthant z∈U}=
      (U.card:ℝ≥0∞)*(1/2:ℝ≥0∞)^r := by
  let A := fun j : Orthant r => {z : Euc r | trueOrthant z=j}
  have hD : PairwiseDisjoint (↑U : Set (Orthant r)) A := by
    intro i hi j hj H
    apply disjoint_left.2
    intro x hx hy
    exact H (hx.symm.trans hy)
  have hE : {z : Euc r | trueOrthant z∈U}=⋃ i ∈ U, A i := by
    ext z
    simp [A]
  rw [hE,measure_biUnion_finset hD (fun i _ => measurableSet_trueOrthant_fiber i)]
  simp only [A,exact_clean_orthant_probability,Finset.sum_const,nsmul_eq_mul]

theorem actual_clean_unexposed_active_mass (U : Finset (Orthant r)) {h : ℝ} (hh : 0<h) :
    ((U.card:ℝ≥0∞)*(1/2:ℝ≥0∞)^r-ENNReal.ofReal (4*(r:ℝ)*h)) ≤
      ∫⁻ z, ∑ j∈U, ENNReal.ofReal (orthantMask h j z) ∂stdGaussian (Euc r) := by
  classical
  let G := stdGaussian (Euc r)
  let E := {z : Euc r | trueOrthant z∈U}
  let Bad := {z : Euc r | ∃ i : Fin r, |z i|≤2*h}
  have hB : MeasurableSet Bad := by
    have H : Bad=⋃ i : Fin r, {z : Euc r | |z i|≤2*h} := by ext z; simp [Bad]
    rw [H]
    exact MeasurableSet.iUnion (fun _ => measurableSet_le (by fun_prop) measurable_const)
  have hM : MeasurableSet E := by
    have H : E=⋃ i ∈ U, {z : Euc r | trueOrthant z=i} := by ext z; simp [E]
    rw [H]
    exact MeasurableSet.iUnion (fun i => MeasurableSet.iUnion (fun _ => measurableSet_trueOrthant_fiber i))
  have hGood : G ((E \ Bad))≤∫⁻ z, ∑ j∈U, ENNReal.ofReal (orthantMask h j z) ∂G := by
    rw [← lintegral_indicator_one (hM.diff hB)]
    apply lintegral_mono
    intro z
    by_cases Hz : z∈(E \ Bad)
    · rw [indicator_of_mem Hz]
      have hS : orthantMask h (trueOrthant z) z=1 :=
        orthantMask_matches_away_from_strips hh z (fun i => le_of_lt
          (lt_of_not_ge (fun H => Hz.2 ⟨i,H⟩)))
      have hL := Finset.single_le_sum
        (f:=fun j => ENNReal.ofReal (orthantMask h j z)) (fun _ _ => zero_le) Hz.1
      rw [hS,ENNReal.ofReal_one] at hL
      exact hL
    · rw [indicator_of_notMem Hz]
      exact zero_le
  have hPart : G E≤G ((E \ Bad))+G Bad := by
    exact (measure_mono (show E⊆((E \ Bad)) ∪ Bad from fun x hx =>
      if H : x∈Bad then Or.inr H else Or.inl ⟨hx,H⟩)).trans (measure_union_le _ _)
  rw [← actual_clean_unexposed_orthant_mass U]
  apply (tsub_le_iff_right).2
  exact hPart.trans (add_le_add hGood (standardGaussian_label_strip_loss hh.le))

end
end DiffusionLower.Revision20261203
