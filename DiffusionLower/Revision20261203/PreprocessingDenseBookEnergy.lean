import DiffusionLower.Revision20261203.PreprocessingDenseInitialEnergy
import DiffusionLower.Dense.RevisedConstruction

/-! Actual full multiscale dense codebook at the large-variance cutoff.
The unequal dyadic cloud sizes retain the same beta-squared factor,
because the individual independent atom weights sum to beta. -/

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section

private theorem weighted_iid_raw_variance {I X : Type*} [Fintype I] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (w : I → ℝ) (f : X → ℝ)
    (hf : MemLp f 2 μ) :
    (∫ u : I → X, ((∑ i, w i*f (u i))-(∑ i, w i)*(∫ x, f x ∂μ))^2 ∂
        Measure.pi (fun _ => μ)) ≤ (∑ i, (w i)^2)*(∫ x, (f x)^2 ∂μ) := by
  let ν := Measure.pi (fun _ : I => μ)
  let Y : (I → X) → ℝ := fun u => ∑ i, w i*f (u i)
  let A := ∫ x, f x ∂μ
  have hi := hf.integrable (by norm_num : (1:ℝ≥0∞)≤2)
  have hI (i : I) : Integrable (fun u : I → X => w i*f (u i)) ν :=
    ((hf.comp_measurePreserving (measurePreserving_eval (fun _ : I => μ) i)).const_mul _).integrable
      (by norm_num : (1:ℝ≥0∞)≤2)
  have hY : Integrable Y ν := integrable_finsetSum _ (fun i _ => hI i)
  have hA : (∫ u, Y u ∂ν)=(∑ i, w i)*A := by
    unfold Y
    rw [integral_finsetSum _ (fun i _ => hI i),Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_const_mul]
    have H := (measurePreserving_eval (fun _ : I => μ) i).map_eq
    have hF : AEStronglyMeasurable f (ν.map (fun u : I → X => u i)) := by
      rw [H]
      exact hi.aestronglyMeasurable
    rw [← integral_map (φ:=fun u : I → X => u i) (f:=f) (measurable_pi_apply i).aemeasurable hF,H]
  change (∫ u, (Y u-(∑ i, w i)*A)^2 ∂ν)≤_
  rw [← hA,← variance_eq_integral hY.aemeasurable]
  have ho := variance_sum_pi (X:=fun i : I => fun x : X => w i*f x)
    (μ:=fun _ : I => μ) (fun i => hf.const_mul (w i))
  have he : (∑ i : I, fun u : I → X => w i*f (u i))=Y := by
    funext u
    exact Finset.sum_apply u _ _
  simp only [he] at ho
  rw [ho]
  simp_rw [variance_const_mul,← Finset.sum_mul,variance_eq_sub hf]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _))
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

variable {m M : ℕ}

private theorem dense_weight_squareMass (hM : 1 ≤ M) {β : ℝ} (hb : 0 ≤ β)
    {n : ℕ} (hn : 0 < n) (hN : ∀ i : Fin M, n ≤ Dense.cloudSize M i) :
    (∑ ij : Dense.WordIndex M, (Dense.atomWeight M β ij)^2) ≤ β^2/n := by
  have ha (i : Dense.WordIndex M) : 0 ≤ Dense.atomWeight M β i := Dense.atomWeight_nonneg hb _
  have hW (i : Dense.WordIndex M) : Dense.atomWeight M β i ≤ β/n := by
    unfold Dense.atomWeight Dense.omega
    have hM1 : (1:ℝ)≤ M := by exact_mod_cast hM
    have hB : β/(M:ℝ) ≤ β := div_le_self hb hM1
    exact (div_le_div_of_nonneg_right hB (by positivity)).trans
      (div_le_div_of_nonneg_left hb (Nat.cast_pos.2 hn) (Nat.cast_le.2 (hN i.1)))
  calc
    _ ≤ ∑ i : Dense.WordIndex M, (β/n)*Dense.atomWeight M β i :=
      Finset.sum_le_sum (fun i _ => by rw [pow_two]; exact mul_le_mul_of_nonneg_right (hW i) (ha i))
    _ = _ := by rw [← Finset.mul_sum,Dense.sum_atomWeight hM]; ring

def denseBookHighEnergy (t β : ℝ) (C : Dense.Revised.Book m M) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal
    ((smoothedDensity (Dense.Revised.prior C β) t x-
      smoothedDensity (Cloud.Revised.reference m) t x)^2/
      smoothedDensity (Cloud.Revised.reference m) t x)

theorem dense_book_density_centered (hm : 0 < m) {β t : ℝ} (hb : 0 ≤ β) (hb1 : β ≤ 1)
    (ht : 0 < t) (C : Dense.Revised.Book m M) (x : Euc m) :
    smoothedDensity (Dense.Revised.prior C β) t x-smoothedDensity (Cloud.Revised.reference m) t x =
      (∑ ij : Dense.WordIndex M, Dense.atomWeight M β ij*gaussianKernel m t (x-C ij))-
         β*smoothedDensity (Cloud.Revised.reference m) t x := by
  let _ := Cloud.Revised.isProbabilityMeasure_reference hm
  unfold smoothedDensity
  rw [Dense.Revised.integral_prior C hb hb1 _ (Dense.PhysicalChannel.integrable_gaussianKernel _ ht x)]
  simp only [smul_eq_mul]
  ring

theorem dense_book_centered_point_energy (hm : 0 < m) (hM : 1 ≤ M)
    {β t : ℝ} (hb : 0 ≤ β) (hb1 : β ≤ 1) (ht : 0 < t)
    {n : ℕ} (hn : 0 < n) (hN : ∀ i : Fin M, n ≤ Dense.cloudSize M i) (x : Euc m) :
    (∫ C, (smoothedDensity (Dense.Revised.prior C β) t x-
      smoothedDensity (Cloud.Revised.reference m) t x)^2 ∂Dense.Revised.bookLaw m M) ≤
      (β^2/n)*(∫ y, (gaussianKernel m t (x-y))^2 ∂Cloud.Revised.reference m) := by
  let V := Cloud.Revised.wordLaw m
  let μ := Cloud.Revised.reference m
  let W := Cloud.Revised.Word m
  let _ := Cloud.Revised.isProbabilityMeasure_wordLaw hm
  let _ := Cloud.Revised.isProbabilityMeasure_reference hm
  let f := fun y : Euc m => gaussianKernel m t (x-y)
  let g := fun z : W => f z
  have hfm : Measurable f := by unfold f gaussianKernel; fun_prop
  have hg : Measurable g := hfm.comp measurable_subtype_coe
  have hBound (z : W) : ‖g z‖≤(2*Real.pi*t)^(-(m:ℝ)/2) := by
    unfold g f gaussianKernel
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
  have hi : MemLp g 2 V := MemLp.of_bound hg.aestronglyMeasurable _
    (Filter.Eventually.of_forall hBound)
  have h1 : (∫ y, g y ∂V) = smoothedDensity μ t x := by
    rw [← integral_map (φ:=Subtype.val) (f:=f) measurable_subtype_coe.aemeasurable hfm.aestronglyMeasurable,
      Cloud.Revised.map_wordLaw]
    rfl
  have h2 : (∫ y, (g y)^2 ∂V) = ∫ y, (f y)^2 ∂μ := by
    rw [← integral_map (φ:=Subtype.val) (f:=fun y => (f y)^2)
      measurable_subtype_coe.aemeasurable (hfm.pow_const 2).aestronglyMeasurable,
      Cloud.Revised.map_wordLaw]
  have H := weighted_iid_raw_variance V (Dense.atomWeight M β) g hi
  simp_rw [dense_book_density_centered hm hb hb1 ht]
  rw [Dense.sum_atomWeight hM,h1,h2] at H
  exact H.trans (mul_le_mul_of_nonneg_right (dense_weight_squareMass hM hb hn hN)
    (integral_nonneg (fun _ => sq_nonneg _)))


/-- Tonelli for genuine empirical likelihoods. The pointwise weighted
variance has already accounted for all independent atoms. -/
private theorem integrate_relative_variance
    {X Y Ω : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Ω]
    (ν : Measure X) (μ : Measure Y) (ω : Measure Ω)
    [SigmaFinite ν] [SigmaFinite μ] [SigmaFinite ω]
    (g : X → ℝ) (U : X → Ω → ℝ) (K : X → Y → ℝ)
    (hg : Measurable g) (hg0 : ∀ x, 0 < g x)
    (hU : Measurable (fun p : X × Ω => U p.1 p.2))
    (hK : Measurable (fun p : X × Y => K p.1 p.2))
    {B : ℝ} (hB : 0 ≤ B)
    (hIU : ∀ x, Integrable (fun u => (U x u)^2) ω)
    (hIK : ∀ x, Integrable (fun y => (K x y)^2) μ)
    (hE : ∀ x, (∫ u, (U x u)^2 ∂ω) ≤ B*(∫ y, (K x y)^2 ∂μ)) :
    (∫⁻ u, ∫⁻ x, ENNReal.ofReal ((U x u)^2/g x) ∂ν ∂ω) ≤
      ENNReal.ofReal B*(∫⁻ y, ∫⁻ x, ENNReal.ofReal ((K x y)^2/g x) ∂ν ∂μ) := by
  have hUm : Measurable (fun p : X × Ω => ENNReal.ofReal ((U p.1 p.2)^2/g p.1)) :=
    ((hU.pow_const 2).div (hg.comp measurable_fst)).ennreal_ofReal
  have hKm : Measurable (fun p : X × Y => ENNReal.ofReal ((K p.1 p.2)^2/g p.1)) :=
    ((hK.pow_const 2).div (hg.comp measurable_fst)).ennreal_ofReal
  have h (x : X) : (∫⁻ u, ENNReal.ofReal ((U x u)^2/g x) ∂ω) ≤
      ENNReal.ofReal B*(∫⁻ y, ENNReal.ofReal ((K x y)^2/g x) ∂μ) := by
    have h' := div_le_div_of_nonneg_right (hE x) (hg0 x).le
    rw [mul_div_assoc,← integral_div,← integral_div] at h'
    have H := ENNReal.ofReal_le_ofReal h'
    rw [ENNReal.ofReal_mul hB,
      ofReal_integral_eq_lintegral_ofReal ((hIU x).div_const _)
        (Filter.Eventually.of_forall (fun _ => div_nonneg (sq_nonneg _) (hg0 x).le)),
      ofReal_integral_eq_lintegral_ofReal ((hIK x).div_const _)
        (Filter.Eventually.of_forall (fun _ => div_nonneg (sq_nonneg _) (hg0 x).le))] at H
    exact H
  rw [← lintegral_lintegral_swap hUm.aemeasurable]
  apply (lintegral_mono h).trans_eq
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_lintegral_swap hKm.aemeasurable]

private theorem dense_center_measurable (hm : 0 < m) {β t : ℝ} (hb : 0 ≤ β) (hb1 : β ≤ 1)
    (ht : 0 < t) :
    Measurable (fun p : Euc m × Dense.Revised.Book m M =>
      smoothedDensity (Dense.Revised.prior p.2 β) t p.1-smoothedDensity (Cloud.Revised.reference m) t p.1) := by
  let _ := Cloud.Revised.isProbabilityMeasure_reference hm
  have hR : Measurable (fun x => smoothedDensity (Cloud.Revised.reference m) t x) :=
    (Dense.PhysicalChannel.measurable_smoothedDensity _).comp
      (show Measurable (fun x : Euc m => (t,x)) by fun_prop)
  simp_rw [dense_book_density_centered hm hb hb1 ht]
  apply Measurable.sub
  · exact Finset.measurable_sum _ (fun i _ => by unfold gaussianKernel; fun_prop)
  · exact (hR.comp measurable_fst).const_mul _

theorem denseBookHighEnergy_measurable (hm : 0 < m) {β t : ℝ} (hb : 0 ≤ β) (hb1 : β ≤ 1)
    (ht : 0 < t) : Measurable (denseBookHighEnergy (m:=m) (M:=M) t β) := by
  let _ := Cloud.Revised.isProbabilityMeasure_reference hm
  have hR : Measurable (fun x => smoothedDensity (Cloud.Revised.reference m) t x) :=
    (Dense.PhysicalChannel.measurable_smoothedDensity _).comp
      (show Measurable (fun x : Euc m => (t,x)) by fun_prop)
  have h := (dense_center_measurable (M:=M) hm hb hb1 ht).comp
    (measurable_swap : Measurable (Prod.swap : Dense.Revised.Book m M × Euc m → Euc m × _))
  have hF : Measurable (fun p : Dense.Revised.Book m M × Euc m =>
      ENNReal.ofReal ((smoothedDensity (Dense.Revised.prior p.1 β) t p.2-
        smoothedDensity (Cloud.Revised.reference m) t p.2)^2/smoothedDensity (Cloud.Revised.reference m) t p.2)) :=
    ((h.pow_const 2).div (hR.comp measurable_snd)).ennreal_ofReal
  exact hF.lintegral_prod_right'

theorem actual_dense_book_highVariance_expected_energy (hm : 0 < m) (hM : 1 ≤ M)
    {β t : ℝ} (hb : 0 ≤ β) (hb1 : β ≤ 1) (ht : 0 < t)
    {n : ℕ} (hn : 0 < n) (hN : ∀ i : Fin M, n ≤ Dense.cloudSize M i) :
    (∫⁻ C, denseBookHighEnergy t β C ∂Dense.Revised.bookLaw m M) ≤
      ENNReal.ofReal (β^2/n * exp (3*(m:ℝ)/(2*t))) := by
  let μ := Cloud.Revised.reference m
  let ω := Dense.Revised.bookLaw m M
  let _ := Cloud.Revised.isProbabilityMeasure_reference hm
  let _ := Dense.Revised.isProbabilityMeasure_bookLaw hm M
  let g := smoothedDensity μ t
  let K := fun x y : Euc m => gaussianKernel m t (x-y)
  let U := fun (x : Euc m) (C : Dense.Revised.Book m M) => smoothedDensity (Dense.Revised.prior C β) t x-g x
  have hG : Measurable g :=
    (Dense.PhysicalChannel.measurable_smoothedDensity μ).comp
      (show Measurable (fun x : Euc m => (t,x)) by fun_prop)
  have hK : Measurable (fun p : Euc m × Euc m => K p.1 p.2) := by unfold K gaussianKernel; fun_prop
  have hTop (x y : Euc m) : ‖K x y‖≤(2*Real.pi*t)^(-(m:ℝ)/2) := by
    unfold K gaussianKernel
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity)
      (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
  have hp (x : Euc m) : Integrable (fun y => (K x y)^2) μ :=
    (MemLp.of_bound (p:=2) (hK.comp measurable_prodMk_left).aestronglyMeasurable _
      (Filter.Eventually.of_forall (hTop x))).integrable_sq
  have hIU (x : Euc m) : Integrable (fun C => (U x C)^2) ω := by
    have H (i : Dense.WordIndex M) :
        MemLp (fun C : Dense.Revised.Book m M => Dense.atomWeight M β i*K x (C i)) 2 ω := by
      let Q := (2*Real.pi*t)^(-(m:ℝ)/2)
      have hM' : Measurable (fun C : Dense.Revised.Book m M => Dense.atomWeight M β i*K x (C i)) := by
        unfold K gaussianKernel
        fun_prop
      refine MemLp.of_bound hM'.aestronglyMeasurable (‖Dense.atomWeight M β i‖*Q) ?_
      filter_upwards [] with C
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hTop x (C i)) (norm_nonneg _)
    have hFS : MemLp (fun C : Dense.Revised.Book m M => ∑ i : Dense.WordIndex M,
        Dense.atomWeight M β i*K x (C i)) 2 ω := memLp_finsetSum _ (fun i _ => H i)
    have hSi : Integrable (fun C : Dense.Revised.Book m M =>
        ((∑ i : Dense.WordIndex M, Dense.atomWeight M β i*K x (C i))-β*g x)^2) ω :=
      (hFS.sub (memLp_const _)).integrable_sq
    apply hSi.congr
    exact Filter.Eventually.of_forall (fun C =>
      congrArg (fun v : ℝ => v^2) (dense_book_density_centered hm hb hb1 ht C x).symm)
  have hEs := integrate_relative_variance volume μ ω g U K hG
    (Dense.PhysicalChannel.smoothedDensity_pos μ ht)
    (dense_center_measurable hm hb hb1 ht) hK (by positivity : (0:ℝ)≤β^2/n)
    hIU hp (dense_book_centered_point_energy hm hM hb hb1 ht hn hN)
  have hSingle : ∀ᵐ y ∂μ, (∫⁻ x, ENNReal.ofReal ((K x y)^2/g x)) ≤
      ENNReal.ofReal (exp (3*(m:ℝ)/(2*t))) := by
    filter_upwards [Cloud.Revised.ae_norm_reference_le m] with y hy
    exact labeled_single_word_relative_energy hm ht y hy
  have hE : (∫⁻ y, ∫⁻ x, ENNReal.ofReal ((K x y)^2/g x) ∂(volume : Measure (Euc m)) ∂μ) ≤
      ENNReal.ofReal (exp (3*(m:ℝ)/(2*t))) :=
    (lintegral_mono_ae hSingle).trans_eq (by rw [lintegral_const,measure_univ,mul_one])
  refine hEs.trans ((mul_le_mul' le_rfl hE).trans_eq ?_)
  exact (ENNReal.ofReal_mul (by positivity)).symm

theorem dense_book_highVariance_retains_mass (hm : 0 < m) (hM : 1 ≤ M)
    {β t b : ℝ} (hb : 0 < β) (hb1 : β ≤ 1) (ht : 0 < t)
    {n : ℕ} (hn : 0 < n) (hN : ∀ i : Fin M, n ≤ Dense.cloudSize M i)
    (hExp : exp (b*m) ≤ n) (hT : 3/(2*t) ≤ b/2) :
    let E := {C : Dense.Revised.Book m M | denseBookHighEnergy t β C ≤
      ENNReal.ofReal (β^2*exp (-b*m/4))}
    1-ENNReal.ofReal (exp (-b*m/4)) ≤ Dense.Revised.bookLaw m M E := by
  classical
  let μ := Dense.Revised.bookLaw m M
  let _ := Dense.Revised.isProbabilityMeasure_bookLaw hm M
  let F := denseBookHighEnergy (m:=m) (M:=M) t β
  let x := exp (-b*m/4)
  let E := {C : Dense.Revised.Book m M | F C ≤ ENNReal.ofReal (β^2*x)}
  have hM' := denseBookHighEnergy_measurable hm hb.le hb1 ht (M:=M)
  have hE : MeasurableSet E := measurableSet_le hM' measurable_const
  have hx : 0 < x := exp_pos _
  have hβx : 0 < β^2*x := by positivity
  have hμ := actual_dense_book_highVariance_expected_energy hm hM hb.le hb1 ht hn hN
  have hExp' : exp (3*(m:ℝ)/(2*t)) ≤ exp ((b*m)/2) := by
    apply exp_le_exp.2
    have h := mul_le_mul_of_nonneg_right hT (Nat.cast_nonneg (α:=ℝ) m)
    exact (show 3*(m:ℝ)/(2*t)=3/(2*t)*m by ring).le.trans (h.trans_eq (by ring))
  have hExpB : β^2/(n:ℝ) * exp (3*(m:ℝ)/(2*t)) ≤ β^2*x^2 := by
    calc
      _ ≤ β^2 / exp (b*m)*exp ((b*m)/2) := by
        exact mul_le_mul (div_le_div_of_nonneg_left (sq_nonneg _) (exp_pos _) hExp) hExp'
          (exp_nonneg _) (by positivity)
      _ = β^2*x^2 := by
        rw [div_mul_eq_mul_div,mul_div_assoc,← exp_sub]
        unfold x
        rw [← exp_nat_mul]
        congr 1
        congr 1
        norm_cast
        ring
  have hT' : (∫⁻ C, F C ∂μ) ≤ ENNReal.ofReal (β^2*x^2) :=
    hμ.trans (ENNReal.ofReal_le_ofReal hExpB)
  have hbnd : μ Eᶜ ≤ ENNReal.ofReal x := by
    apply (measure_mono (show Eᶜ ⊆ {C | ENNReal.ofReal (β^2*x) ≤ F C}
      from fun C h => (lt_of_not_ge (show ¬ F C ≤ ENNReal.ofReal (β^2*x) from h)).le)).trans
    refine (meas_ge_le_lintegral_div hM'.aemeasurable (ENNReal.ofReal_pos.2 hβx).ne'
      ENNReal.ofReal_ne_top).trans ?_
    refine (show (∫⁻ C, F C ∂μ)/ENNReal.ofReal (β^2*x) ≤
      ENNReal.ofReal (β^2*x^2)/ENNReal.ofReal (β^2*x) from by
      rw [div_eq_mul_inv,div_eq_mul_inv]
      exact mul_le_mul' hT' le_rfl).trans ?_
    rw [← ENNReal.ofReal_div_of_pos hβx]
    apply ENNReal.ofReal_le_ofReal
    field_simp [(by positivity : 0<β^2).ne',hx.ne']
    exact le_rfl
  change 1-ENNReal.ofReal x ≤ μ E
  rw [← compl_compl E,measure_compl hE.compl (measure_ne_top _ _),measure_univ]
  exact tsub_le_tsub_left hbnd _
end
end DiffusionLower.Revision20261203
