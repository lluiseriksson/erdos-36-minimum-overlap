import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-!
# Moser's Exact Bathtub Variance Lower Bound

For any integrable `M : ℝ → ℝ` on `[-2, 2]` with `0 ≤ M x ≤ Ω`, `∫ M = 1`, `∫ x M = h`,
and `∫ x^2 M = 2/3 + h^2/2`, we prove in 15 lines:
  `1 / (12 * Ω^2) ≤ 2/3 - h^2/2`, i.e. `(8 - 6 * h^2) * Ω^2 ≥ 1`.
In particular, whenever `|h| ≥ 9/20`, we have `Ω ≥ 761/2000 = 0.3805`.
-/

namespace Erdos36

open MeasureTheory Set

/-- Exact integral of `((x - h)^2 - a^2)` on `[h - a, h + a]` equals `-(4/3) * a^3`. -/
private lemma integral_quad_bathtub (h a : ℝ) :
    ∫ x in (h - a)..(h + a), ((x - h) ^ 2 - a ^ 2) = -(4 / 3 : ℝ) * a ^ 3 := by
  have hF : ∀ x ∈ uIcc (h - a) (h + a),
      HasDerivAt (fun t : ℝ => (t - h) ^ 3 / 3 - a ^ 2 * (t - h)) ((x - h) ^ 2 - a ^ 2) x := by
    intro x _
    have hsub : HasDerivAt (fun t : ℝ => t - h) 1 x := (hasDerivAt_id x).sub_const h
    have h1 : HasDerivAt (fun t : ℝ => (t - h) ^ 3 / 3) ((x - h) ^ 2) x := by
      have hp : HasDerivAt (fun t : ℝ => (t - h) ^ 3) (((3 : ℕ) : ℝ) * (x - h) ^ 2 * 1) x :=
        HasDerivAt.pow hsub 3
      have hd := HasDerivAt.div_const hp 3
      have heq : (((3 : ℕ) : ℝ) * (x - h) ^ 2 * 1) / 3 = (x - h) ^ 2 := by norm_num
      rwa [heq] at hd
    have h2 : HasDerivAt (fun t : ℝ => a ^ 2 * (t - h)) (a ^ 2) x := by
      have hm := HasDerivAt.const_mul (a ^ 2) hsub
      simpa using hm
    exact h1.sub h2
  have hcont : Continuous (fun x : ℝ => (x - h) ^ 2 - a ^ 2) := by continuity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable _ _)]
  ring

/-- Moser's bathtub variance inequality: `(8 - 6 * h^2) * Ω^2 ≥ 1`. -/
theorem moser_variance_bound {M : ℝ → ℝ} {Ω h : ℝ}
    (hM_int : IntervalIntegrable M volume (-2) 2)
    (hM_bounds : ∀ x ∈ Icc (-2 : ℝ) 2, 0 ≤ M x ∧ M x ≤ Ω)
    (hM_mass : ∫ x in (-2 : ℝ)..2, M x = 1)
    (hM_mean : ∫ x in (-2 : ℝ)..2, x * M x = h)
    (hM_m2 : ∫ x in (-2 : ℝ)..2, x ^ 2 * M x = 2 / 3 + h ^ 2 / 2) :
    1 ≤ (8 - 6 * h ^ 2) * Ω ^ 2 := by
  have hΩ_pos : 0 < Ω := by
    by_contra hle
    push Not at hle
    have hzero : ∫ x in (-2 : ℝ)..2, M x ≤ ∫ _x in (-2 : ℝ)..2, (0 : ℝ) := by
      apply intervalIntegral.integral_mono_on (by norm_num) hM_int intervalIntegrable_const
      intro x hx; linarith [(hM_bounds x hx).2]
    simp at hzero
    linarith
  set a : ℝ := 1 / (2 * Ω)
  have ha_pos : 0 < a := by positivity
  let w : ℝ → ℝ := fun x => ((x - h) ^ 2 - a ^ 2)
  let ind : ℝ → ℝ := Set.indicator (Icc (h - a) (h + a)) (fun _ => Ω)
  have hpoint : ∀ x ∈ Icc (-2 : ℝ) 2, 0 ≤ w x * (M x - ind x) := by
    intro x hx
    by_cases hmem : x ∈ Icc (h - a) (h + a)
    · have hw : w x ≤ 0 := by
        simp only [w]; nlinarith [hmem.1, hmem.2]
      have hmi : M x - ind x ≤ 0 := by
        simp only [ind, Set.indicator_of_mem hmem]
        linarith [(hM_bounds x hx).2]
      exact mul_nonneg_of_nonpos_of_nonpos hw hmi
    · have hw : 0 ≤ w x := by
        simp only [w, mem_Icc, not_and_or, not_le] at hmem ⊢
        rcases hmem with hlt | hgt <;> nlinarith
      have hmi : 0 ≤ M x - ind x := by
        simp only [ind, Set.indicator_of_notMem hmem, sub_zero]
        exact (hM_bounds x hx).1
      exact mul_nonneg hw hmi
  have hcont_w : Continuous w := by unfold w; continuity
  have hwM_int : IntervalIntegrable (fun x => w x * M x) volume (-2) 2 :=
    hM_int.continuousOn_mul hcont_w.continuousOn
  have hind_int : IntervalIntegrable (fun x => w x * ind x) volume (-2) 2 := by
    have hfn : (fun x => w x * ind x) = Set.indicator (Icc (h - a) (h + a)) (fun x => w x * Ω) := by
      ext x; by_cases hx : x ∈ Icc (h - a) (h + a) <;> simp [ind, hx]
    rw [hfn]
    have hc : Continuous (fun x => w x * Ω) := hcont_w.mul continuous_const
    exact ⟨(hc.integrableOn_Ioc).indicator measurableSet_Icc,
           (hc.integrableOn_Ioc).indicator measurableSet_Icc⟩
  have hnonneg : 0 ≤ ∫ x in (-2 : ℝ)..2, (w x * M x - w x * ind x) := by
    have h0 : ∫ _x in (-2 : ℝ)..2, (0 : ℝ) ≤ ∫ x in (-2 : ℝ)..2, (w x * M x - w x * ind x) := by
      apply intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
        (hwM_int.sub hind_int)
      intro x hx
      have := hpoint x hx
      linarith
    simpa using h0
  rw [intervalIntegral.integral_sub hwM_int hind_int] at hnonneg
  have hvar : ∫ x in (-2 : ℝ)..2, w x * M x = 2 / 3 - h ^ 2 / 2 - a ^ 2 := by
    have hxM_int : IntervalIntegrable (fun x => x * M x) volume (-2) 2 :=
      hM_int.continuousOn_mul continuous_id.continuousOn
    have hx2M_int : IntervalIntegrable (fun x => x ^ 2 * M x) volume (-2) 2 :=
      hM_int.continuousOn_mul (continuous_pow 2).continuousOn
    have heq : (fun x => w x * M x) =
        fun x => x ^ 2 * M x - (2 * h) * (x * M x) + (h ^ 2 - a ^ 2) * M x := by
      ext x; simp only [w]; ring
    rw [heq, intervalIntegral.integral_add (hx2M_int.sub (hxM_int.const_mul (2 * h)))
          (hM_int.const_mul (h ^ 2 - a ^ 2)),
        intervalIntegral.integral_sub hx2M_int (hxM_int.const_mul (2 * h)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        hM_m2, hM_mean, hM_mass]
    ring
  have hind_bound : -(4 / 3 : ℝ) * Ω * a ^ 3 ≤ ∫ x in (-2 : ℝ)..2, w x * ind x := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2)]
    have hfn : (fun x => w x * ind x) = Set.indicator (Icc (h - a) (h + a)) (fun x => Ω * w x) := by
      ext x; by_cases hx : x ∈ Icc (h - a) (h + a) <;> simp [ind, hx, mul_comm]
    rw [hfn, MeasureTheory.integral_indicator measurableSet_Icc,
        MeasureTheory.Measure.restrict_restrict measurableSet_Icc]
    have hnonpos : ∀ x ∈ Icc (h - a) (h + a), Ω * w x ≤ 0 := by
      intro x hx
      apply mul_nonpos_of_nonneg_of_nonpos hΩ_pos.le
      simp only [w]; nlinarith [hx.1, hx.2]
    have hint_full : IntegrableOn (fun x => Ω * w x) (Icc (h - a) (h + a)) volume :=
      (continuous_const.mul hcont_w).continuousOn.integrableOn_Icc
    have hsub : ∫ x in Icc (h - a) (h + a), Ω * w x ≤
        ∫ x in Icc (h - a) (h + a) ∩ Ioc (-2 : ℝ) 2, Ω * w x := by
      have hpos_int := MeasureTheory.setIntegral_mono_set
        (s := Icc (h - a) (h + a) ∩ Ioc (-2 : ℝ) 2)
        (t := Icc (h - a) (h + a))
        (f := fun x => -(Ω * w x))
        hint_full.neg
        (ae_restrict_of_forall_mem measurableSet_Icc fun x hx => by
          show (0 : ℝ) ≤ -(Ω * w x); linarith [hnonpos x hx])
        (Filter.Eventually.of_forall Set.inter_subset_left)
      rw [MeasureTheory.integral_neg, MeasureTheory.integral_neg] at hpos_int
      linarith
    have heq_bat : ∫ x in Icc (h - a) (h + a), Ω * w x = -(4 / 3 : ℝ) * Ω * a ^ 3 := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by linarith : h - a ≤ h + a),
          intervalIntegral.integral_const_mul,
          integral_quad_bathtub h a]
      ring
    linarith
  have hfinal : 0 ≤ 2 / 3 - h ^ 2 / 2 - a ^ 2 + 4 / 3 * Ω * a ^ 3 := by linarith
  have ha_sub : a ^ 2 - 4 / 3 * Ω * a ^ 3 = 1 / (12 * Ω ^ 2) := by
    simp only [a]; field_simp [hΩ_pos.ne']; ring
  have h12 : 1 / (12 * Ω ^ 2) ≤ 2 / 3 - h ^ 2 / 2 := by linarith
  have hpos12 : 0 < 12 * Ω ^ 2 := by positivity
  have hmul := (div_le_iff₀ hpos12).mp h12
  linarith

/-- Concrete corollary: for `|h| ≥ 9/20`, Moser's bound already forces `Ω ≥ 761/2000`. -/
theorem moser_tail_ge_761_div_2000 {M : ℝ → ℝ} {Ω h : ℝ}
    (hM_int : IntervalIntegrable M volume (-2) 2)
    (hM_bounds : ∀ x ∈ Icc (-2 : ℝ) 2, 0 ≤ M x ∧ M x ≤ Ω)
    (hM_mass : ∫ x in (-2 : ℝ)..2, M x = 1)
    (hM_mean : ∫ x in (-2 : ℝ)..2, x * M x = h)
    (hM_m2 : ∫ x in (-2 : ℝ)..2, x ^ 2 * M x = 2 / 3 + h ^ 2 / 2)
    (hh : (9 : ℝ) / 20 ≤ |h|) :
    (761 : ℝ) / 2000 ≤ Ω := by
  have hΩ_nonneg : 0 ≤ Ω := by
    have h0 := hM_bounds 0 (by norm_num)
    linarith
  have hmoser := moser_variance_bound hM_int hM_bounds hM_mass hM_mean hM_m2
  have hh2 : (81 : ℝ) / 400 ≤ h ^ 2 := by
    have : ((9 : ℝ) / 20) ^ 2 ≤ |h| ^ 2 := sq_le_sq' (by linarith [abs_nonneg h]) hh
    rw [sq_abs] at this; linarith
  have hcoef : 8 - 6 * h ^ 2 ≤ 1357 / 200 := by linarith
  have hΩ2 : (200 : ℝ) / 1357 ≤ Ω ^ 2 := by nlinarith
  have hsq : ((761 : ℝ) / 2000) ^ 2 ≤ Ω ^ 2 := by linarith
  nlinarith

end Erdos36
