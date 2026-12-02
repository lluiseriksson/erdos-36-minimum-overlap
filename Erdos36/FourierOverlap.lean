import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# Continuous Overlap Function & Exact Fourier / Moment Identities

For any measurable `f : ℝ → ℝ` vanishing outside `[-1, 1]` with `0 ≤ f t ≤ 1` and
`∫ t in (-1)..1, f t = 1`, we define:
- `compFn f s := if s ∈ Set.Icc (-1) 1 then 1 - f s else 0`
- `overlap f x := ∫ t : ℝ, f t * compFn f (x + t)`

Using a single Fubini + translation-invariance master lemma (`integral_mul_overlap`), we prove:
1. `overlap_mass`: `∫ x in (-2)..2, overlap f x = 1`
2. `overlap_mean`: `∫ x in (-2)..2, x * overlap f x = -2 * ∫ t in (-1)..1, t * f t`
3. `overlap_second_moment`: `∫ x in (-2)..2, x^2 * overlap f x = 2/3 + (1/2) * (∫ x in (-2)..2, x * overlap f x)^2`
4. `overlap_cos`: `∫ x in (-2)..2, cos (ξ * x) * overlap f x = (2 * sin ξ / ξ) * u - u^2 - v^2`
5. `overlap_sin`: `∫ x in (-2)..2, sin (ξ * x) * overlap f x = -(2 * sin ξ / ξ) * v`
6. `overlap_rev`: reflection symmetry `f (-t)` negates the first moment while preserving `‖overlap‖_∞`.
-/

namespace Erdos36

open MeasureTheory Set

/-- Complementary profile `g(s) = 1 - f(s)` on `[-1, 1]`, zero outside. -/
noncomputable def compFn (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  Set.indicator (Icc (-1 : ℝ) 1) (fun t => 1 - f t) s

/-- Continuous overlap function `M_f(x) = ∫ f(t) g(x + t) dt`. -/
noncomputable def overlap (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t : ℝ, f t * compFn f (x + t)

/-- Valid continuous Erdős #36 profile supported on `[-1, 1]`. -/
structure ValidProfile (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  nonneg : ∀ t, 0 ≤ f t
  le_one : ∀ t, f t ≤ 1
  supp : ∀ t, t ∉ Icc (-1 : ℝ) 1 → f t = 0
  mass : ∫ t in (-1 : ℝ)..1, f t = 1

lemma compFn_nonneg {f : ℝ → ℝ} (hf : ValidProfile f) (s : ℝ) : 0 ≤ compFn f s := by
  unfold compFn
  by_cases hs : s ∈ Icc (-1 : ℝ) 1
  · simp only [Set.indicator_of_mem hs]; linarith [hf.le_one s]
  · simp [Set.indicator_of_notMem hs]

lemma compFn_le_one {f : ℝ → ℝ} (hf : ValidProfile f) (s : ℝ) : compFn f s ≤ 1 := by
  unfold compFn
  by_cases hs : s ∈ Icc (-1 : ℝ) 1
  · simp only [Set.indicator_of_mem hs]; linarith [hf.nonneg s]
  · simp [Set.indicator_of_notMem hs]

lemma compFn_supp {f : ℝ → ℝ} (s : ℝ) (hs : s ∉ Icc (-1 : ℝ) 1) : compFn f s = 0 := by
  simp [compFn, Set.indicator_of_notMem hs]

lemma compFn_meas {f : ℝ → ℝ} (hf : ValidProfile f) : Measurable (compFn f) :=
  (measurable_const.sub hf.meas).indicator measurableSet_Icc

lemma valid_integrable_f {f : ℝ → ℝ} (hf : ValidProfile f) : Integrable f volume := by
  have heq : f = Set.indicator (Icc (-1 : ℝ) 1) f := by
    ext t; by_cases ht : t ∈ Icc (-1 : ℝ) 1
    · simp [Set.indicator_of_mem ht]
    · simp [Set.indicator_of_notMem ht, hf.supp t ht]
  rw [heq]
  have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc (-1 : ℝ) 1) volume :=
    integrableOn_const (C := (1 : ℝ)) (hs := by simp)
  have h2 : IntegrableOn f (Icc (-1 : ℝ) 1) volume :=
    h1.mono' hf.meas.aestronglyMeasurable
      (ae_of_all _ fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf.nonneg t)]
        exact hf.le_one t)
  exact (MeasureTheory.integrable_indicator_iff measurableSet_Icc).mpr h2

lemma valid_integrable_comp {f : ℝ → ℝ} (hf : ValidProfile f) : Integrable (compFn f) volume := by
  unfold compFn
  have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc (-1 : ℝ) 1) volume :=
    integrableOn_const (C := (1 : ℝ)) (hs := by simp)
  have h2 : IntegrableOn (fun t : ℝ => (1 : ℝ) - f t) (Icc (-1 : ℝ) 1) volume :=
    h1.mono' (measurable_const.sub hf.meas).aestronglyMeasurable
      (ae_of_all _ fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hf.le_one t])]
        linarith [hf.nonneg t])
  exact (MeasureTheory.integrable_indicator_iff measurableSet_Icc).mpr h2

lemma integral_eq_interval_of_supp {h : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hsupp : ∀ x, x ∉ Icc a b → h x = 0) :
    ∫ x : ℝ, h x = ∫ x in a..b, h x := by
  rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← MeasureTheory.integral_indicator measurableSet_Icc]
  congr 1; ext x
  by_cases hx : x ∈ Icc a b
  · simp [Set.indicator_of_mem hx]
  · simp [Set.indicator_of_notMem hx, hsupp x hx]

lemma overlap_nonneg {f : ℝ → ℝ} (hf : ValidProfile f) (x : ℝ) : 0 ≤ overlap f x :=
  MeasureTheory.integral_nonneg fun t => mul_nonneg (hf.nonneg t) (compFn_nonneg hf (x + t))

lemma overlap_supp {f : ℝ → ℝ} (hf : ValidProfile f) (x : ℝ) (hx : x ∉ Icc (-2 : ℝ) 2) :
    overlap f x = 0 := by
  unfold overlap
  have hzero : ∀ t : ℝ, f t * compFn f (x + t) = 0 := by
    intro t
    by_cases ht : t ∈ Icc (-1 : ℝ) 1
    · have hxt : x + t ∉ Icc (-1 : ℝ) 1 := by
        intro hmem; apply hx; constructor <;> linarith [ht.1, ht.2, hmem.1, hmem.2]
      simp [compFn_supp (x + t) hxt]
    · simp [hf.supp t ht]
  simp [hzero]

lemma overlap_le_two {f : ℝ → ℝ} (hf : ValidProfile f) (x : ℝ) : overlap f x ≤ 2 := by
  unfold overlap
  have hle : ∀ t, f t * compFn f (x + t) ≤ Set.indicator (Icc (-1 : ℝ) 1) (fun _ => (1 : ℝ)) t := by
    intro t
    by_cases ht : t ∈ Icc (-1 : ℝ) 1
    · simp only [Set.indicator_of_mem ht]
      calc f t * compFn f (x + t) ≤ 1 * 1 := mul_le_mul (hf.le_one t) (compFn_le_one hf _) (compFn_nonneg hf _) zero_le_one
        _ = 1 := one_mul 1
    · simp [Set.indicator_of_notMem ht, hf.supp t ht]
  have hint : Integrable (fun t => f t * compFn f (x + t)) volume := by
    refine (valid_integrable_f hf).mono'
      ((hf.meas.mul ((compFn_meas hf).comp (measurable_const.add measurable_id))).aestronglyMeasurable) ?_
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf.nonneg t) (compFn_nonneg hf _))]
    exact mul_le_of_le_one_right (hf.nonneg t) (compFn_le_one hf _)
  have hint1 : Integrable (Set.indicator (Icc (-1 : ℝ) 1) (fun _ => (1 : ℝ))) volume :=
    (integrableOn_const (C := (1 : ℝ)) (hs := by simp)).integrable_indicator measurableSet_Icc
  calc ∫ t : ℝ, f t * compFn f (x + t)
      ≤ ∫ t : ℝ, Set.indicator (Icc (-1 : ℝ) 1) (fun _ => (1 : ℝ)) t :=
        MeasureTheory.integral_mono hint hint1 hle
    _ = 2 := by
        rw [MeasureTheory.integral_indicator measurableSet_Icc]
        simp; norm_num

/-- Master Fubini + shift identity: for every continuous `φ : ℝ → ℝ`,
    `∫_{-2}^2 φ(x) M_f(x) dx = ∫_{-1}^1 ∫_{-1}^1 φ(s - t) f(t) (1 - f(s)) ds dt`. -/
theorem integral_mul_overlap {f : ℝ → ℝ} (hf : ValidProfile f) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    ∫ x in (-2 : ℝ)..2, φ x * overlap f x =
    ∫ t in (-1 : ℝ)..1, f t * (∫ s in (-1 : ℝ)..1, φ (s - t) * (1 - f s)) := by
  have hsupp_l : ∀ x, x ∉ Icc (-2 : ℝ) 2 → φ x * overlap f x = 0 := fun x hx => by
    rw [overlap_supp hf x hx, mul_zero]
  rw [← integral_eq_interval_of_supp (by norm_num : (-2 : ℝ) ≤ 2) hsupp_l]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-2 : ℝ) 2) hφ.continuousOn
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC 0 (by norm_num))
  have hjoint : Integrable (fun p : ℝ × ℝ => φ p.1 * (f p.2 * compFn f (p.1 + p.2))) (volume.prod volume) := by
    have hmeas : Measurable (fun p : ℝ × ℝ => φ p.1 * (f p.2 * compFn f (p.1 + p.2))) :=
      (hφ.measurable.comp measurable_fst).mul
        ((hf.meas.comp measurable_snd).mul ((compFn_meas hf).comp (measurable_fst.add measurable_snd)))
    let dom : ℝ × ℝ → ℝ := fun p =>
      (Set.indicator (Icc (-2 : ℝ) 2) (fun _ => C) p.1) *
      (Set.indicator (Icc (-1 : ℝ) 1) (fun _ => (1 : ℝ)) p.2)
    have hdom_int : Integrable dom (volume.prod volume) :=
      ((integrableOn_const (C := C) (hs := by simp)).integrable_indicator measurableSet_Icc).mul_prod
      ((integrableOn_const (C := (1 : ℝ)) (hs := by simp)).integrable_indicator measurableSet_Icc)
    refine hdom_int.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    by_cases h1 : p.1 ∈ Icc (-2 : ℝ) 2
    · by_cases h2 : p.2 ∈ Icc (-1 : ℝ) 1
      · simp only [dom, Set.indicator_of_mem h1, Set.indicator_of_mem h2, mul_one]
        rw [norm_mul, norm_mul]
        have hf_n : ‖f p.2‖ = f p.2 := by rw [Real.norm_eq_abs, abs_of_nonneg (hf.nonneg p.2)]
        have hg_n : ‖compFn f (p.1 + p.2)‖ = compFn f (p.1 + p.2) := by
          rw [Real.norm_eq_abs, abs_of_nonneg (compFn_nonneg hf _)]
        rw [hf_n, hg_n]
        have hfg : f p.2 * compFn f (p.1 + p.2) ≤ 1 := by
          calc f p.2 * compFn f (p.1 + p.2) ≤ 1 * 1 := mul_le_mul (hf.le_one _) (compFn_le_one hf _) (compFn_nonneg hf _) zero_le_one
            _ = 1 := one_mul 1
        calc ‖φ p.1‖ * (f p.2 * compFn f (p.1 + p.2)) ≤ C * 1 :=
              mul_le_mul (hC p.1 h1) hfg (mul_nonneg (hf.nonneg _) (compFn_nonneg hf _)) hC0
          _ = C := mul_one C
      · simp [dom, Set.indicator_of_notMem h2, hf.supp p.2 h2]
    · have hzero : f p.2 * compFn f (p.1 + p.2) = 0 := by
        by_cases h2 : p.2 ∈ Icc (-1 : ℝ) 1
        · have h12 : p.1 + p.2 ∉ Icc (-1 : ℝ) 1 := by
            intro hm; apply h1; constructor <;> linarith [h2.1, h2.2, hm.1, hm.2]
          simp [compFn_supp _ h12]
        · simp [hf.supp p.2 h2]
      simp [dom, Set.indicator_of_notMem h1, hzero]
  have h1 : (∫ x : ℝ, φ x * overlap f x) = ∫ x : ℝ, ∫ t : ℝ, φ x * (f t * compFn f (x + t)) := by
    congr 1; ext x; unfold overlap; rw [← MeasureTheory.integral_const_mul]
  rw [h1, MeasureTheory.integral_integral_swap hjoint]
  have hshift : ∀ t : ℝ, (∫ x : ℝ, φ x * (f t * compFn f (x + t))) =
      f t * ∫ s : ℝ, φ (s - t) * compFn f s := by
    intro t
    calc ∫ x : ℝ, φ x * (f t * compFn f (x + t))
        = ∫ s : ℝ, φ (s - t) * (f t * compFn f ((s - t) + t)) := by
          symm
          exact MeasureTheory.integral_sub_right_eq_self (fun x => φ x * (f t * compFn f (x + t))) t
      _ = ∫ s : ℝ, f t * (φ (s - t) * compFn f s) := by
          congr 1; ext s; ring_nf
      _ = f t * ∫ s : ℝ, φ (s - t) * compFn f s := MeasureTheory.integral_const_mul _ _
  simp_rw [hshift]
  have hinner : ∀ t : ℝ, (∫ s : ℝ, φ (s - t) * compFn f s) = ∫ s in (-1 : ℝ)..1, φ (s - t) * (1 - f s) := by
    intro t
    rw [integral_eq_interval_of_supp (by norm_num : (-1 : ℝ) ≤ 1)
          (fun s hs => by rw [compFn_supp s hs, mul_zero])]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hs
    simp [compFn, Set.indicator_of_mem hs]
  simp_rw [hinner]
  exact integral_eq_interval_of_supp (by norm_num : (-1 : ℝ) ≤ 1)
    (fun t ht => by rw [hf.supp t ht, zero_mul])

/-- `overlap f` is interval-integrable on `[-2, 2]`. -/
lemma overlap_intervalIntegrable {f : ℝ → ℝ} (hf : ValidProfile f) :
    IntervalIntegrable (overlap f) volume (-2) 2 := by
  have hmeas : StronglyMeasurable (overlap f) := by
    unfold overlap
    have hsm : StronglyMeasurable (fun p : ℝ × ℝ => f p.2 * compFn f (p.1 + p.2)) :=
      ((hf.meas.comp measurable_snd).mul ((compFn_meas hf).comp (measurable_fst.add measurable_snd))).stronglyMeasurable
    exact hsm.integral_prod_right'
  have hbd : IntegrableOn (overlap f) (Icc (-2 : ℝ) 2) volume := by
    refine (integrableOn_const (C := (2 : ℝ)) (hs := by simp)).mono'
      hmeas.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (overlap_nonneg hf x)]
    exact overlap_le_two hf x
  exact ⟨hbd.mono_set Set.Ioc_subset_Icc_self, by simp⟩

lemma valid_intervalIntegrable_f {f : ℝ → ℝ} (hf : ValidProfile f) :
    IntervalIntegrable f volume (-1) 1 :=
  (valid_integrable_f hf).intervalIntegrable

lemma valid_intervalIntegrable_mul {f : ℝ → ℝ} (hf : ValidProfile f) {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    IntervalIntegrable (fun t => ψ t * f t) volume (-1) 1 :=
  (valid_intervalIntegrable_f hf).continuousOn_mul hψ.continuousOn

lemma valid_intervalIntegrable_one_sub {f : ℝ → ℝ} (hf : ValidProfile f) {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    IntervalIntegrable (fun s => ψ s * (1 - f s)) volume (-1) 1 := by
  have h1 : IntervalIntegrable (fun s => ψ s - ψ s * f s) volume (-1) 1 :=
    (hψ.intervalIntegrable (-1) 1).sub (valid_intervalIntegrable_mul hf hψ)
  convert h1 using 1; ext s; ring

/-! ### The Five Exact Moment & Fourier Identities -/

theorem overlap_mass {f : ℝ → ℝ} (hf : ValidProfile f) :
    ∫ x in (-2 : ℝ)..2, overlap f x = 1 := by
  have h := integral_mul_overlap hf (φ := fun _ => (1 : ℝ)) continuous_const
  simp only [one_mul] at h
  rw [h]
  have hinner : ∫ s in (-1 : ℝ)..1, (1 - f s) = 1 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (valid_intervalIntegrable_f hf)]
    simp [hf.mass]
  simp_rw [hinner, mul_one]
  exact hf.mass

private lemma integral_id_Icc : ∫ s in (-1 : ℝ)..1, s = 0 := by
  have hF : ∀ s ∈ uIcc (-1 : ℝ) 1, HasDerivAt (fun x : ℝ => x ^ 2 / 2) s s := fun s _ => by
    have h := (hasDerivAt_pow 2 s).div_const 2
    have heq : (((2 : ℕ) : ℝ) * s ^ (2 - 1)) / 2 = s := by norm_num
    rwa [heq] at h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (continuous_id.intervalIntegrable _ _)]; norm_num

private lemma integral_sq_Icc : ∫ s in (-1 : ℝ)..1, s ^ 2 = 2 / 3 := by
  have hF : ∀ s ∈ uIcc (-1 : ℝ) 1, HasDerivAt (fun x : ℝ => x ^ 3 / 3) (s ^ 2) s := fun s _ => by
    have h := (hasDerivAt_pow 3 s).div_const 3
    have heq : (((3 : ℕ) : ℝ) * s ^ (3 - 1)) / 3 = s ^ 2 := by norm_num
    rwa [heq] at h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF ((continuous_pow 2).intervalIntegrable _ _)]; norm_num

theorem overlap_mean {f : ℝ → ℝ} (hf : ValidProfile f) :
    ∫ x in (-2 : ℝ)..2, x * overlap f x = -2 * ∫ t in (-1 : ℝ)..1, t * f t := by
  have h := integral_mul_overlap hf (φ := fun x => x) continuous_id
  rw [h]
  have hint_1f : ∫ s in (-1 : ℝ)..1, (1 - f s) = 1 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (valid_intervalIntegrable_f hf)]
    simp [hf.mass]
  have htf : IntervalIntegrable (fun s => s * f s) volume (-1) 1 :=
    valid_intervalIntegrable_mul hf (ψ := fun s => s) continuous_id
  have h1 : ∀ t : ℝ, ∫ s in (-1 : ℝ)..1, (s - t) * (1 - f s) =
      -(∫ s in (-1 : ℝ)..1, s * f s) - t := by
    intro t
    have heq : (fun s => (s - t) * (1 - f s)) =
        fun s => s - s * f s - t * (1 - f s) := by ext s; ring
    have h1_f : IntervalIntegrable (fun s => 1 - f s) volume (-1) 1 :=
      IntervalIntegrable.sub intervalIntegrable_const (valid_intervalIntegrable_f hf)
    have hsid : IntervalIntegrable (fun s : ℝ => s) volume (-1) 1 :=
      (continuous_id : Continuous (fun s : ℝ => s)).intervalIntegrable _ _
    rw [heq, intervalIntegral.integral_sub (hsid.sub htf) (h1_f.const_mul t),
        intervalIntegral.integral_sub hsid htf,
        intervalIntegral.integral_const_mul, integral_id_Icc, hint_1f]
    ring
  simp_rw [h1]
  have heq2 : (fun t => f t * (-(∫ s in (-1 : ℝ)..1, s * f s) - t)) =
      fun t => (-(∫ s in (-1 : ℝ)..1, s * f s)) * f t - t * f t := by ext t; ring
  rw [heq2, intervalIntegral.integral_sub ((valid_intervalIntegrable_f hf).const_mul _) htf,
      intervalIntegral.integral_const_mul, hf.mass]
  ring

theorem overlap_second_moment {f : ℝ → ℝ} (hf : ValidProfile f) :
    ∫ x in (-2 : ℝ)..2, x ^ 2 * overlap f x =
    2 / 3 + (1 / 2) * (∫ x in (-2 : ℝ)..2, x * overlap f x) ^ 2 := by
  have h := integral_mul_overlap hf (φ := fun x => x ^ 2) (continuous_pow 2)
  rw [h, overlap_mean hf]
  set f1 := ∫ t in (-1 : ℝ)..1, t * f t
  set f2 := ∫ t in (-1 : ℝ)..1, t ^ 2 * f t
  have hint_1f : ∫ s in (-1 : ℝ)..1, (1 - f s) = 1 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (valid_intervalIntegrable_f hf)]
    simp [hf.mass]
  have htf : IntervalIntegrable (fun s => s * f s) volume (-1) 1 :=
    valid_intervalIntegrable_mul hf (ψ := fun s => s) continuous_id
  have ht2f : IntervalIntegrable (fun s => s ^ 2 * f s) volume (-1) 1 :=
    valid_intervalIntegrable_mul hf (ψ := fun s => s ^ 2) (continuous_pow 2)
  have h1f : IntervalIntegrable (fun s => 1 - f s) volume (-1) 1 :=
    IntervalIntegrable.sub intervalIntegrable_const (valid_intervalIntegrable_f hf)
  have hsid : IntervalIntegrable (fun s : ℝ => s) volume (-1) 1 :=
    (continuous_id : Continuous (fun s : ℝ => s)).intervalIntegrable _ _
  have hs2 : IntervalIntegrable (fun s : ℝ => s ^ 2) volume (-1) 1 :=
    (continuous_pow 2).intervalIntegrable _ _
  have h1 : ∀ t : ℝ, ∫ s in (-1 : ℝ)..1, (s - t) ^ 2 * (1 - f s) =
      (2 / 3 - f2) + 2 * t * f1 + t ^ 2 := by
    intro t
    have heq : (fun s => (s - t) ^ 2 * (1 - f s)) =
        fun s => (s ^ 2 - s ^ 2 * f s) - (2 * t) * (s - s * f s) + t ^ 2 * (1 - f s) := by
      ext s; ring
    rw [heq,
        intervalIntegral.integral_add
          ((hs2.sub ht2f).sub ((hsid.sub htf).const_mul (2 * t)))
          (h1f.const_mul (t ^ 2)),
        intervalIntegral.integral_sub (hs2.sub ht2f) ((hsid.sub htf).const_mul (2 * t)),
        intervalIntegral.integral_sub hs2 ht2f,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub hsid htf,
        intervalIntegral.integral_const_mul,
        integral_sq_Icc, integral_id_Icc, hint_1f]
    ring
  simp_rw [h1]
  have heq2 : (fun t => f t * ((2 / 3 - f2) + 2 * t * f1 + t ^ 2)) =
      fun t => (2 / 3 - f2) * f t + (2 * f1) * (t * f t) + t ^ 2 * f t := by ext t; ring
  rw [heq2,
      intervalIntegral.integral_add
        (((valid_intervalIntegrable_f hf).const_mul (2 / 3 - f2)).add (htf.const_mul (2 * f1)))
        ht2f,
      intervalIntegral.integral_add
        ((valid_intervalIntegrable_f hf).const_mul (2 / 3 - f2))
        (htf.const_mul (2 * f1)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hf.mass]
  ring

private lemma integral_cos_on_Icc (ξ : ℝ) (hξ : ξ ≠ 0) :
    ∫ s in (-1 : ℝ)..1, Real.cos (ξ * s) = 2 * Real.sin ξ / ξ := by
  have hF : ∀ s ∈ uIcc (-1 : ℝ) 1,
      HasDerivAt (fun x : ℝ => Real.sin (ξ * x) / ξ) (Real.cos (ξ * s)) s := by
    intro s _
    have h1 : HasDerivAt (fun x : ℝ => ξ * x) ξ s := by
      simpa using (hasDerivAt_id s).const_mul ξ
    have h2 := ((Real.hasDerivAt_sin (ξ * s)).comp s h1).div_const ξ
    have heq : Real.cos (ξ * s) * ξ / ξ = Real.cos (ξ * s) := mul_div_cancel_right₀ _ hξ
    rwa [heq] at h2
  have hcont : Continuous (fun s => Real.cos (ξ * s)) := Real.continuous_cos.comp (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable _ _)]
  simp only [mul_one, mul_neg, Real.sin_neg]
  ring

private lemma integral_sin_on_Icc (ξ : ℝ) (hξ : ξ ≠ 0) :
    ∫ s in (-1 : ℝ)..1, Real.sin (ξ * s) = 0 := by
  have hF : ∀ s ∈ uIcc (-1 : ℝ) 1,
      HasDerivAt (fun x : ℝ => -Real.cos (ξ * x) / ξ) (Real.sin (ξ * s)) s := by
    intro s _
    have h1 : HasDerivAt (fun x : ℝ => ξ * x) ξ s := by
      simpa using (hasDerivAt_id s).const_mul ξ
    have h2 := (((Real.hasDerivAt_cos (ξ * s)).comp s h1).neg).div_const ξ
    have heq : -(-Real.sin (ξ * s) * ξ) / ξ = Real.sin (ξ * s) := by
      rw [neg_mul, neg_neg]; exact mul_div_cancel_right₀ _ hξ
    rwa [heq] at h2
  have hcont : Continuous (fun s => Real.sin (ξ * s)) := Real.continuous_sin.comp (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable _ _)]
  simp only [mul_one, mul_neg, Real.cos_neg]
  ring

theorem overlap_cos {f : ℝ → ℝ} (hf : ValidProfile f) {ξ : ℝ} (hξ : ξ ≠ 0) :
    ∫ x in (-2 : ℝ)..2, Real.cos (ξ * x) * overlap f x =
    (2 * Real.sin ξ / ξ) * (∫ t in (-1 : ℝ)..1, Real.cos (ξ * t) * f t)
    - (∫ t in (-1 : ℝ)..1, Real.cos (ξ * t) * f t) ^ 2
    - (∫ t in (-1 : ℝ)..1, Real.sin (ξ * t) * f t) ^ 2 := by
  have hcont_c : Continuous (fun x => Real.cos (ξ * x)) := Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hcont_s : Continuous (fun x => Real.sin (ξ * x)) := Real.continuous_sin.comp (continuous_const.mul continuous_id)
  rw [integral_mul_overlap hf hcont_c]
  set u := ∫ t in (-1 : ℝ)..1, Real.cos (ξ * t) * f t
  set v := ∫ t in (-1 : ℝ)..1, Real.sin (ξ * t) * f t
  set sc := 2 * Real.sin ξ / ξ
  have h1 : ∀ t : ℝ, ∫ s in (-1 : ℝ)..1, Real.cos (ξ * (s - t)) * (1 - f s) =
      (sc - u) * Real.cos (ξ * t) - v * Real.sin (ξ * t) := by
    intro t
    have heq : (fun s => Real.cos (ξ * (s - t)) * (1 - f s)) =
        fun s => Real.cos (ξ * t) * (Real.cos (ξ * s) * (1 - f s)) +
                 Real.sin (ξ * t) * (Real.sin (ξ * s) * (1 - f s)) := by
      ext s
      have hsub : ξ * (s - t) = ξ * s - ξ * t := by ring
      rw [hsub, Real.cos_sub]; ring
    have hc1 := valid_intervalIntegrable_one_sub hf hcont_c
    have hs1 := valid_intervalIntegrable_one_sub hf hcont_s
    have hic : ∫ s in (-1 : ℝ)..1, Real.cos (ξ * s) * (1 - f s) = sc - u := by
      have heq_c : (fun s => Real.cos (ξ * s) * (1 - f s)) =
          fun s => Real.cos (ξ * s) - Real.cos (ξ * s) * f s := by ext s; ring
      rw [heq_c, intervalIntegral.integral_sub (hcont_c.intervalIntegrable _ _) (valid_intervalIntegrable_mul hf hcont_c),
          integral_cos_on_Icc ξ hξ]
    have his : ∫ s in (-1 : ℝ)..1, Real.sin (ξ * s) * (1 - f s) = -v := by
      have heq_s : (fun s => Real.sin (ξ * s) * (1 - f s)) =
          fun s => Real.sin (ξ * s) - Real.sin (ξ * s) * f s := by ext s; ring
      rw [heq_s, intervalIntegral.integral_sub (hcont_s.intervalIntegrable _ _) (valid_intervalIntegrable_mul hf hcont_s),
          integral_sin_on_Icc ξ hξ]
      ring
    rw [heq, intervalIntegral.integral_add (hc1.const_mul _) (hs1.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hic, his]
    ring
  simp_rw [h1]
  have heq2 : (fun t => f t * ((sc - u) * Real.cos (ξ * t) - v * Real.sin (ξ * t))) =
      fun t => (sc - u) * (Real.cos (ξ * t) * f t) - v * (Real.sin (ξ * t) * f t) := by ext t; ring
  rw [heq2, intervalIntegral.integral_sub
        ((valid_intervalIntegrable_mul hf hcont_c).const_mul _)
        ((valid_intervalIntegrable_mul hf hcont_s).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

theorem overlap_sin {f : ℝ → ℝ} (hf : ValidProfile f) {ξ : ℝ} (hξ : ξ ≠ 0) :
    ∫ x in (-2 : ℝ)..2, Real.sin (ξ * x) * overlap f x =
    -(2 * Real.sin ξ / ξ) * (∫ t in (-1 : ℝ)..1, Real.sin (ξ * t) * f t) := by
  have hcont_c : Continuous (fun x => Real.cos (ξ * x)) := Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hcont_s : Continuous (fun x => Real.sin (ξ * x)) := Real.continuous_sin.comp (continuous_const.mul continuous_id)
  rw [integral_mul_overlap hf hcont_s]
  set u := ∫ t in (-1 : ℝ)..1, Real.cos (ξ * t) * f t
  set v := ∫ t in (-1 : ℝ)..1, Real.sin (ξ * t) * f t
  set sc := 2 * Real.sin ξ / ξ
  have h1 : ∀ t : ℝ, ∫ s in (-1 : ℝ)..1, Real.sin (ξ * (s - t)) * (1 - f s) =
      (-v) * Real.cos (ξ * t) - (sc - u) * Real.sin (ξ * t) := by
    intro t
    have heq : (fun s => Real.sin (ξ * (s - t)) * (1 - f s)) =
        fun s => Real.cos (ξ * t) * (Real.sin (ξ * s) * (1 - f s)) -
                 Real.sin (ξ * t) * (Real.cos (ξ * s) * (1 - f s)) := by
      ext s
      have hsub : ξ * (s - t) = ξ * s - ξ * t := by ring
      rw [hsub, Real.sin_sub]; ring
    have hc1 := valid_intervalIntegrable_one_sub hf hcont_c
    have hs1 := valid_intervalIntegrable_one_sub hf hcont_s
    have hic : ∫ s in (-1 : ℝ)..1, Real.cos (ξ * s) * (1 - f s) = sc - u := by
      have heq_c : (fun s => Real.cos (ξ * s) * (1 - f s)) =
          fun s => Real.cos (ξ * s) - Real.cos (ξ * s) * f s := by ext s; ring
      rw [heq_c, intervalIntegral.integral_sub (hcont_c.intervalIntegrable _ _) (valid_intervalIntegrable_mul hf hcont_c),
          integral_cos_on_Icc ξ hξ]
    have his : ∫ s in (-1 : ℝ)..1, Real.sin (ξ * s) * (1 - f s) = -v := by
      have heq_s : (fun s => Real.sin (ξ * s) * (1 - f s)) =
          fun s => Real.sin (ξ * s) - Real.sin (ξ * s) * f s := by ext s; ring
      rw [heq_s, intervalIntegral.integral_sub (hcont_s.intervalIntegrable _ _) (valid_intervalIntegrable_mul hf hcont_s),
          integral_sin_on_Icc ξ hξ]
      ring
    rw [heq, intervalIntegral.integral_sub (hs1.const_mul _) (hc1.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hic, his]
    ring
  simp_rw [h1]
  have heq2 : (fun t => f t * ((-v) * Real.cos (ξ * t) - (sc - u) * Real.sin (ξ * t))) =
      fun t => (-v) * (Real.cos (ξ * t) * f t) - (sc - u) * (Real.sin (ξ * t) * f t) := by ext t; ring
  rw [heq2, intervalIntegral.integral_sub
        ((valid_intervalIntegrable_mul hf hcont_c).const_mul _)
        ((valid_intervalIntegrable_mul hf hcont_s).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

/-! ### Reflection Symmetry (`f(-t)` negates `E(M)` and preserves `‖M‖_∞`) -/

def revProfile (f : ℝ → ℝ) (t : ℝ) : ℝ := f (-t)

lemma validProfile_rev {f : ℝ → ℝ} (hf : ValidProfile f) : ValidProfile (revProfile f) where
  meas := hf.meas.comp measurable_neg
  nonneg t := hf.nonneg (-t)
  le_one t := hf.le_one (-t)
  supp t ht := hf.supp (-t) (fun hm => ht ⟨by linarith [hm.2], by linarith [hm.1]⟩)
  mass := by
    change ∫ t in (-1 : ℝ)..1, f (-t) = 1
    rw [intervalIntegral.integral_comp_neg]
    norm_num
    exact hf.mass

lemma overlap_rev {f : ℝ → ℝ} (x : ℝ) : overlap (revProfile f) x = overlap f (-x) := by
  unfold overlap revProfile compFn
  have h : (∫ t : ℝ, f (-t) * Set.indicator (Icc (-1 : ℝ) 1) (fun s => 1 - f (-s)) (x + t)) =
      ∫ u : ℝ, f u * Set.indicator (Icc (-1 : ℝ) 1) (fun s => 1 - f s) (-x + u) := by
    rw [← MeasureTheory.integral_neg_eq_self (fun u => f u * Set.indicator (Icc (-1 : ℝ) 1) (fun s => 1 - f s) (-x + u))]
    congr 1; ext t
    have hmem : (x + t ∈ Icc (-1 : ℝ) 1) ↔ (-x + -t ∈ Icc (-1 : ℝ) 1) := by
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    by_cases ht : x + t ∈ Icc (-1 : ℝ) 1
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (hmem.mp ht)]
      have heq : -(x + t) = -x + -t := by ring
      rw [heq]
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem (fun hm => ht (hmem.mpr hm))]
  exact h

lemma overlap_mean_rev {f : ℝ → ℝ} :
    ∫ x in (-2 : ℝ)..2, x * overlap (revProfile f) x = -(∫ x in (-2 : ℝ)..2, x * overlap f x) := by
  have h1 : (fun x => x * overlap (revProfile f) x) = fun x => -((-x) * overlap f (-x)) := by
    ext x; rw [overlap_rev]; ring
  rw [h1, intervalIntegral.integral_neg]
  have h2 := intervalIntegral.integral_comp_neg (a := (-2 : ℝ)) (b := 2) (fun u => u * overlap f u)
  simpa using congrArg Neg.neg h2

end Erdos36
