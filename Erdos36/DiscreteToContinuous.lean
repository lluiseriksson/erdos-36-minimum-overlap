import Erdos36.FourierOverlap
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Exact Finite-`n` Discrete-to-Continuous Embedding (Haugland 1996, Lemma 1)

Lean 4 formalization of the step-function embedding in Lemma 1 of Jan Kristian Haugland,
"Advances in the minimum overlap problem", *J. Number Theory* 58 (1996), 71–78.

For any `n ≥ 1` and any subset `A ⊆ Fin (2 * n)` with `A.card = n`, define the discrete overlap
at shift `d : ℤ`:
  `discreteOverlap A d = ((A ×ˢ Aᶜ).filter (fun p => (p.2 : ℤ) - (p.1 : ℤ) = d)).card`
and the piecewise-constant step profile `stepProfile n A : ℝ → ℝ` on `[-1, 1]`.

We formalize:
1. `validProfile_stepProfile`: `stepProfile n A` is a `ValidProfile`.
2. `overlap_stepProfile_le`: for EVERY `x : ℝ`, if `∀ d : ℤ, discreteOverlap A d ≤ M`, then
   `overlap (stepProfile n A) x ≤ (M : ℝ) / n`.

Hence ANY continuous lower bound `c ≤ Ω` immediately implies `c * n ≤ max_d discreteOverlap A d`
for EVERY finite `n ≥ 1` inside Lean 4 (recovering Haugland 1996, Lemma 1 without external axioms).
-/

namespace Erdos36

open MeasureTheory Set

/-- Discrete overlap count at integer shift `d : ℤ` for `A ⊆ Fin (2 * n)`. -/
def discreteOverlap {n : ℕ} (A : Finset (Fin (2 * n))) (d : ℤ) : ℕ :=
  ((A ×ˢ Aᶜ).filter (fun p => (p.2 : ℤ) - (p.1 : ℤ) = d)).card

/-- The `j`-th bin `[-1 + j/n, -1 + (j+1)/n)` inside `[-1, 1)`. -/
noncomputable def binIco (n : ℕ) (j : Fin (2 * n)) : Set ℝ :=
  Ico (-1 + (j.val : ℝ) / (n : ℝ)) (-1 + ((j.val : ℝ) + 1) / (n : ℝ))

/-- Step profile `∑ j ∈ A, 1_{binIco n j}(t)` associated to `A ⊆ Fin (2 * n)`. -/
noncomputable def stepProfile (n : ℕ) (A : Finset (Fin (2 * n))) (t : ℝ) : ℝ :=
  ∑ j ∈ A, Set.indicator (binIco n j) (fun _ => (1 : ℝ)) t

private lemma binIco_disjoint {n : ℕ} (hn : 0 < n) {i j : Fin (2 * n)} (hij : i ≠ j) :
    Disjoint (binIco n i) (binIco n j) := by
  rw [Set.disjoint_left]
  intro t hi hj
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · have h1 : ((i.val : ℝ) + 1) ≤ (j.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have h2 : (-1 + ((i.val : ℝ) + 1) / (n : ℝ)) ≤ (-1 + (j.val : ℝ) / (n : ℝ)) := by
      have := div_le_div_of_nonneg_right h1 hnR.le; linarith
    linarith [hi.2, hj.1]
  · have h1 : ((j.val : ℝ) + 1) ≤ (i.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    have h2 : (-1 + ((j.val : ℝ) + 1) / (n : ℝ)) ≤ (-1 + (i.val : ℝ) / (n : ℝ)) := by
      have := div_le_div_of_nonneg_right h1 hnR.le; linarith
    linarith [hj.2, hi.1]

private lemma binIco_subset_Ico {n : ℕ} (hn : 0 < n) (j : Fin (2 * n)) :
    binIco n j ⊆ Ico (-1 : ℝ) 1 := by
  intro t ht
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hj1 : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
  have hj2 : (j.val : ℝ) + 1 ≤ 2 * (n : ℝ) := by
    have : j.val + 1 ≤ 2 * n := j.isLt
    exact_mod_cast this
  constructor
  · have : 0 ≤ (j.val : ℝ) / (n : ℝ) := div_nonneg hj1 hnR.le
    linarith [ht.1]
  · have : ((j.val : ℝ) + 1) / (n : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hnR]; linarith
    linarith [ht.2]

private lemma mem_Ico_exists_bin {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : t ∈ Ico (-1 : ℝ) 1) :
    ∃ j : Fin (2 * n), t ∈ binIco n j := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set m : ℕ := Int.toNat ⌊(t + 1) * (n : ℝ)⌋
  have hnonneg : 0 ≤ (t + 1) * (n : ℝ) := mul_nonneg (by linarith [ht.1]) hnR.le
  have hfl_nonneg : 0 ≤ ⌊(t + 1) * (n : ℝ)⌋ := Int.floor_nonneg.mpr hnonneg
  have hm_cast : (m : ℝ) = (⌊(t + 1) * (n : ℝ)⌋ : ℝ) := by
    simp only [m]
    exact_mod_cast Int.toNat_of_nonneg hfl_nonneg
  have hlt2n : m < 2 * n := by
    have h1 : (⌊(t + 1) * (n : ℝ)⌋ : ℝ) < (2 * n : ℕ) := by
      calc (⌊(t + 1) * (n : ℝ)⌋ : ℝ) ≤ (t + 1) * (n : ℝ) := Int.floor_le _
        _ < 2 * (n : ℝ) := by nlinarith [ht.2]
        _ = ((2 * n : ℕ) : ℝ) := by push_cast; ring
    rw [← hm_cast] at h1
    exact_mod_cast h1
  refine ⟨⟨m, hlt2n⟩, ?_, ?_⟩
  · have hle : (m : ℝ) ≤ (t + 1) * (n : ℝ) := by rw [hm_cast]; exact Int.floor_le _
    have := (div_le_iff₀ hnR).mpr hle
    linarith
  · have hlt : (t + 1) * (n : ℝ) < (m : ℝ) + 1 := by rw [hm_cast]; exact Int.lt_floor_add_one _
    have := (lt_div_iff₀ hnR).mpr hlt
    linarith

lemma validProfile_stepProfile {n : ℕ} (hn : 0 < n) {A : Finset (Fin (2 * n))} (hA : A.card = n) :
    ValidProfile (stepProfile n A) where
  meas := by
    unfold stepProfile
    exact Finset.measurable_sum A fun j _ => measurable_const.indicator measurableSet_Ico
  nonneg t := by
    unfold stepProfile
    exact Finset.sum_nonneg fun j _ => Set.indicator_nonneg (fun _ _ => zero_le_one) t
  le_one t := by
    unfold stepProfile
    by_cases hex : ∃ j ∈ A, t ∈ binIco n j
    · rcases hex with ⟨j0, hj0, ht0⟩
      rw [Finset.sum_eq_single j0]
      · simp [Set.indicator_of_mem ht0]
      · intro j hj hne
        have hnot : t ∉ binIco n j := fun ht => Set.disjoint_left.mp (binIco_disjoint hn hne) ht ht0
        simp [Set.indicator_of_notMem hnot]
      · intro hnot; exact absurd hj0 hnot
    · push Not at hex
      have : ∑ j ∈ A, Set.indicator (binIco n j) (fun _ => (1 : ℝ)) t = 0 :=
        Finset.sum_eq_zero fun j hj => by simp [Set.indicator_of_notMem (hex j hj)]
      linarith
  supp t ht := by
    unfold stepProfile
    refine Finset.sum_eq_zero fun j _ => ?_
    have hnot : t ∉ binIco n j := fun hm => ht (Ico_subset_Icc_self (binIco_subset_Ico hn j hm))
    simp [Set.indicator_of_notMem hnot]
  mass := by
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hsupp : ∀ t, t ∉ Icc (-1 : ℝ) 1 → stepProfile n A t = 0 := by
      intro t ht
      refine Finset.sum_eq_zero fun j _ => ?_
      have hnot : t ∉ binIco n j := fun hm => ht (Ico_subset_Icc_self (binIco_subset_Ico hn j hm))
      simp [Set.indicator_of_notMem hnot]
    rw [← integral_eq_interval_of_supp (by norm_num : (-1 : ℝ) ≤ 1) hsupp]
    unfold stepProfile
    rw [MeasureTheory.integral_finsetSum]
    · have hterm : ∀ j ∈ A, (∫ t : ℝ, Set.indicator (binIco n j) (fun _ => (1 : ℝ)) t) = 1 / (n : ℝ) := by
        intro j _
        unfold binIco
        rw [MeasureTheory.integral_indicator measurableSet_Ico]
        simp only [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, MeasureTheory.Measure.real_def, Real.volume_Ico]
        have hlen : (-1 + ((j.val : ℝ) + 1) / (n : ℝ)) - (-1 + (j.val : ℝ) / (n : ℝ)) = 1 / (n : ℝ) := by
          field_simp [hnR.ne']; ring
        rw [hlen, ENNReal.toReal_ofReal (by positivity)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hA]
      field_simp [hnR.ne']
    · intro j _
      exact (integrableOn_const (C := (1 : ℝ)) (hs := by simp [binIco])).integrable_indicator measurableSet_Ico

/-- Exact length of the intersection of two translated `1/n`-bins equals the hat function. -/
private lemma integral_bin_overlap {n : ℕ} (hn : 0 < n) (j k : Fin (2 * n)) (x : ℝ) :
    ∫ t : ℝ, Set.indicator (binIco n j) (fun _ => (1 : ℝ)) t *
             Set.indicator (binIco n k) (fun _ => (1 : ℝ)) (x + t) =
    max 0 (1 / (n : ℝ) - |((k.val : ℝ) - (j.val : ℝ)) / (n : ℝ) - x|) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set a : ℝ := -1 + (j.val : ℝ) / (n : ℝ)
  set b : ℝ := -1 + (k.val : ℝ) / (n : ℝ) - x
  set h : ℝ := 1 / (n : ℝ)
  have hh : 0 < h := by positivity
  have hfn : (fun t : ℝ => Set.indicator (binIco n j) (fun _ => (1 : ℝ)) t *
             Set.indicator (binIco n k) (fun _ => (1 : ℝ)) (x + t)) =
      Set.indicator (Ico (max a b) (min (a + h) (b + h))) (fun _ => (1 : ℝ)) := by
    ext t
    have hdivj : ((j.val : ℝ) + 1) / (n : ℝ) = (j.val : ℝ) / (n : ℝ) + 1 / (n : ℝ) := by ring
    have hdivk : ((k.val : ℝ) + 1) / (n : ℝ) = (k.val : ℝ) / (n : ℝ) + 1 / (n : ℝ) := by ring
    have h1 : t ∈ binIco n j ↔ a ≤ t ∧ t < a + h := by
      simp only [binIco, mem_Ico, a, h]; constructor <;> intro ⟨p, q⟩ <;> constructor <;> linarith
    have h2 : x + t ∈ binIco n k ↔ b ≤ t ∧ t < b + h := by
      simp only [binIco, mem_Ico, b, h]; constructor <;> intro ⟨p, q⟩ <;> constructor <;> linarith
    by_cases hm : t ∈ Ico (max a b) (min (a + h) (b + h))
    · rw [Set.indicator_of_mem hm]
      simp only [mem_Ico, max_le_iff, lt_min_iff] at hm
      rw [Set.indicator_of_mem (h1.mpr ⟨hm.1.1, hm.2.1⟩),
          Set.indicator_of_mem (h2.mpr ⟨hm.1.2, hm.2.2⟩), mul_one]
    · rw [Set.indicator_of_notMem hm]
      by_cases h1m : t ∈ binIco n j
      · by_cases h2m : x + t ∈ binIco n k
        · exfalso; apply hm
          have ha := h1.mp h1m; have hb := h2.mp h2m
          exact ⟨max_le ha.1 hb.1, lt_min ha.2 hb.2⟩
        · simp [Set.indicator_of_notMem h2m]
      · simp [Set.indicator_of_notMem h1m]
  rw [hfn, MeasureTheory.integral_indicator measurableSet_Ico]
  simp only [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, MeasureTheory.Measure.real_def, Real.volume_Ico]
  have hdiff : min (a + h) (b + h) - max a b = h - |b - a| := by
    by_cases hab : a ≤ b
    · rw [min_eq_left (by linarith), max_eq_right hab, abs_of_nonneg (by linarith)]; ring
    · have hba : b ≤ a := le_of_not_ge hab
      rw [min_eq_right (by linarith), max_eq_left hba, abs_of_nonpos (by linarith)]; ring
  have hba : b - a = ((k.val : ℝ) - (j.val : ℝ)) / (n : ℝ) - x := by
    simp only [a, b]; ring
  rw [hdiff, hba]
  by_cases hpos : 0 ≤ h - |((k.val : ℝ) - (j.val : ℝ)) / (n : ℝ) - x|
  · rw [ENNReal.toReal_ofReal hpos, max_eq_right hpos]
  · rw [ENNReal.ofReal_eq_zero.mpr (le_of_not_ge hpos), ENNReal.toReal_zero, max_eq_left (le_of_not_ge hpos)]

/-- Exact piecewise-linear interpolation upper bound: `overlap (stepProfile n A) x ≤ M / n`. -/
theorem overlap_stepProfile_le {n : ℕ} (hn : 0 < n) {A : Finset (Fin (2 * n))}
    {M : ℕ} (hM : ∀ d : ℤ, discreteOverlap A d ≤ M) (x : ℝ) :
    overlap (stepProfile n A) x ≤ (M : ℝ) / (n : ℝ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  -- First show compFn (stepProfile n A) agrees pointwise off {1} with stepProfile n Aᶜ:
  have hcomp_pt : ∀ s : ℝ, s ≠ (1 : ℝ) → compFn (stepProfile n A) s = stepProfile n Aᶜ s := by
    intro s hs1
    unfold compFn stepProfile
    by_cases hmem : s ∈ Ico (-1 : ℝ) 1
    · rw [Set.indicator_of_mem (Ico_subset_Icc_self hmem)]
      obtain ⟨j0, hj0⟩ := mem_Ico_exists_bin hn hmem
      have huniq : ∀ j : Fin (2 * n), j ≠ j0 → s ∉ binIco n j := fun j hne ht =>
        Set.disjoint_left.mp (binIco_disjoint hn hne) ht hj0
      by_cases hjA : j0 ∈ A
      · have h1 : ∑ j ∈ A, Set.indicator (binIco n j) (fun _ => (1 : ℝ)) s = 1 := by
          rw [Finset.sum_eq_single j0]
          · simp [Set.indicator_of_mem hj0]
          · intro j _ hne; simp [Set.indicator_of_notMem (huniq j hne)]
          · intro hnot; exact absurd hjA hnot
        have h2 : ∑ j ∈ Aᶜ, Set.indicator (binIco n j) (fun _ => (1 : ℝ)) s = 0 :=
          Finset.sum_eq_zero fun j hj => by
            have hne : j ≠ j0 := fun heq => by subst heq; exact (Finset.mem_compl.mp hj) hjA
            simp [Set.indicator_of_notMem (huniq j hne)]
        linarith
      · have hjAc : j0 ∈ Aᶜ := Finset.mem_compl.mpr hjA
        have h1 : ∑ j ∈ A, Set.indicator (binIco n j) (fun _ => (1 : ℝ)) s = 0 :=
          Finset.sum_eq_zero fun j hj => by
            have hne : j ≠ j0 := fun heq => by subst heq; exact hjA hj
            simp [Set.indicator_of_notMem (huniq j hne)]
        have h2 : ∑ j ∈ Aᶜ, Set.indicator (binIco n j) (fun _ => (1 : ℝ)) s = 1 := by
          rw [Finset.sum_eq_single j0]
          · simp [Set.indicator_of_mem hj0]
          · intro j _ hne; simp [Set.indicator_of_notMem (huniq j hne)]
          · intro hnot; exact absurd hjAc hnot
        linarith
    · have hnotIcc : s ∉ Icc (-1 : ℝ) 1 := fun h => hmem ⟨h.1, lt_of_le_of_ne h.2 hs1⟩
      rw [Set.indicator_of_notMem hnotIcc]
      symm
      refine Finset.sum_eq_zero fun j _ => ?_
      have hnot : s ∉ binIco n j := fun hm => hmem (binIco_subset_Ico hn j hm)
      simp [Set.indicator_of_notMem hnot]
  -- Replace compFn by stepProfile n Aᶜ inside overlap integral (off the single point t = 1 - x):
  have hshift_ae : ∀ᵐ t : ℝ, compFn (stepProfile n A) (x + t) = stepProfile n Aᶜ (x + t) := by
    have hne : ∀ᵐ t : ℝ, t ≠ 1 - x := by rw [ae_iff]; simp
    filter_upwards [hne] with t ht
    exact hcomp_pt (x + t) (by intro heq; apply ht; linarith)
  have hover : overlap (stepProfile n A) x =
      ∑ j ∈ A, ∑ k ∈ Aᶜ, max 0 (1 / (n : ℝ) - |((k.val : ℝ) - (j.val : ℝ)) / (n : ℝ) - x|) := by
    unfold overlap
    have hae : (fun t => stepProfile n A t * compFn (stepProfile n A) (x + t)) =ᵐ[volume]
        (fun t => stepProfile n A t * stepProfile n Aᶜ (x + t)) := by
      filter_upwards [hshift_ae] with t ht; rw [ht]
    rw [MeasureTheory.integral_congr_ae hae]
    have hexpand : (fun t => stepProfile n A t * stepProfile n Aᶜ (x + t)) =
        fun t => ∑ j ∈ A, ∑ k ∈ Aᶜ,
          Set.indicator (binIco n j) (fun _ => (1 : ℝ)) t *
          Set.indicator (binIco n k) (fun _ => (1 : ℝ)) (x + t) := by
      ext t; unfold stepProfile; rw [Finset.sum_mul]; apply Finset.sum_congr rfl
      intro j _; rw [Finset.mul_sum]
    rw [hexpand]
    have hint_pair : ∀ j k : Fin (2 * n), Integrable (fun t =>
        Set.indicator (binIco n j) (fun _ => (1 : ℝ)) t *
        Set.indicator (binIco n k) (fun _ => (1 : ℝ)) (x + t)) volume := by
      intro j k
      have h1 : Integrable (Set.indicator (binIco n j) (fun _ => (1 : ℝ))) volume :=
        (integrableOn_const (C := (1 : ℝ)) (hs := by simp [binIco])).integrable_indicator measurableSet_Ico
      refine h1.mono' ((measurable_const.indicator measurableSet_Ico).mul
        ((measurable_const.indicator measurableSet_Ico).comp (measurable_const.add measurable_id))).aestronglyMeasurable ?_
      filter_upwards with t
      have ha : 0 ≤ Set.indicator (binIco n j) (fun _ => (1 : ℝ)) t :=
        Set.indicator_nonneg (fun _ _ => zero_le_one) t
      have hb : 0 ≤ Set.indicator (binIco n k) (fun _ => (1 : ℝ)) (x + t) :=
        Set.indicator_nonneg (fun _ _ => zero_le_one) _
      have hb1 : Set.indicator (binIco n k) (fun _ => (1 : ℝ)) (x + t) ≤ 1 := by
        by_cases h : x + t ∈ binIco n k <;> simp [h]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha hb)]
      exact mul_le_of_le_one_right ha hb1
    rw [MeasureTheory.integral_finsetSum A (fun j _ => integrable_finsetSum Aᶜ (fun k _ => hint_pair j k))]
    apply Finset.sum_congr rfl
    intro j _
    rw [MeasureTheory.integral_finsetSum Aᶜ (fun k _ => hint_pair j k)]
    apply Finset.sum_congr rfl
    intro k _
    exact integral_bin_overlap hn j k x
  rw [hover, ← Finset.sum_product']
  -- Let m = ⌊x * n⌋ and θ = x * n - m ∈ [0, 1). Only shifts d = m and d = m + 1 contribute!
  set m : ℤ := ⌊x * (n : ℝ)⌋
  set θ : ℝ := x * (n : ℝ) - (m : ℝ)
  have hθ0 : 0 ≤ θ := sub_nonneg.mpr (Int.floor_le _)
  have hθ1 : θ < 1 := by linarith [Int.lt_floor_add_one (x * (n : ℝ))]
  let w : Fin (2 * n) × Fin (2 * n) → ℝ := fun p =>
    max 0 (1 / (n : ℝ) - |((p.2.val : ℝ) - (p.1.val : ℝ)) / (n : ℝ) - x|)
  have hw_eval : ∀ p : Fin (2 * n) × Fin (2 * n),
      w p = if (p.2 : ℤ) - (p.1 : ℤ) = m then (1 - θ) / (n : ℝ)
            else if (p.2 : ℤ) - (p.1 : ℤ) = m + 1 then θ / (n : ℝ)
            else 0 := by
    intro p
    set d : ℤ := (p.2 : ℤ) - (p.1 : ℤ)
    have harg : ((p.2.val : ℝ) - (p.1.val : ℝ)) / (n : ℝ) - x = ((d : ℝ) - (m : ℝ) - θ) / (n : ℝ) := by
      have hdR : (d : ℝ) = (p.2.val : ℝ) - (p.1.val : ℝ) := by simp [d]
      rw [hdR]; simp only [θ]; field_simp [hnR.ne']; ring
    have hw_eq : w p = max 0 (1 - |(d : ℝ) - (m : ℝ) - θ|) / (n : ℝ) := by
      simp only [w, harg, abs_div, abs_of_pos hnR]
      rw [← sub_div]
      by_cases hpos : 0 ≤ 1 - |(d : ℝ) - (m : ℝ) - θ|
      · rw [max_eq_right hpos, max_eq_right (div_nonneg hpos hnR.le)]
      · have hle : 1 - |(d : ℝ) - (m : ℝ) - θ| ≤ 0 := le_of_not_ge hpos
        rw [max_eq_left hle, max_eq_left (div_nonpos_of_nonpos_of_nonneg hle hnR.le), zero_div]
    rw [hw_eq]
    split_ifs with hdm hdm1
    · rw [hdm]; simp only [sub_self, zero_sub, abs_neg, abs_of_nonneg hθ0]
      rw [max_eq_right (by linarith)]
    · rw [hdm1]; push_cast
      have : (m : ℝ) + 1 - (m : ℝ) - θ = 1 - θ := by ring
      rw [this, abs_of_nonneg (by linarith), max_eq_right (by linarith)]
      ring
    · have hge1 : 1 ≤ |(d : ℝ) - (m : ℝ) - θ| := by
        have hne : d ≤ m - 1 ∨ m + 2 ≤ d := by omega
        rcases hne with hle | hge
        · have hleR : (d : ℝ) ≤ (m : ℝ) - 1 := by exact_mod_cast hle
          rw [abs_of_nonpos (by linarith)]; linarith
        · have hgeR : (m : ℝ) + 2 ≤ (d : ℝ) := by exact_mod_cast hge
          rw [abs_of_nonneg (by linarith)]; linarith
      rw [max_eq_left (by linarith), zero_div]
  change ∑ p ∈ A ×ˢ Aᶜ, w p ≤ (M : ℝ) / (n : ℝ)
  have hsum : ∑ p ∈ A ×ˢ Aᶜ, w p =
      (discreteOverlap A m : ℝ) * ((1 - θ) / (n : ℝ)) +
      (discreteOverlap A (m + 1) : ℝ) * (θ / (n : ℝ)) := by
    have hsplit : ∀ p ∈ A ×ˢ Aᶜ, w p =
        (if (p.2 : ℤ) - (p.1 : ℤ) = m then (1 - θ) / (n : ℝ) else 0) +
        (if (p.2 : ℤ) - (p.1 : ℤ) = m + 1 then θ / (n : ℝ) else 0) := by
      intro p _
      rw [hw_eval p]
      split_ifs with h1 h2
      · exfalso; omega
      · ring
      · ring
      · ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
               discreteOverlap]
  rw [hsum]
  have hm_le : (discreteOverlap A m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM m
  have hm1_le : (discreteOverlap A (m + 1) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM (m + 1)
  have h1 : (discreteOverlap A m : ℝ) * ((1 - θ) / (n : ℝ)) ≤ (M : ℝ) * ((1 - θ) / (n : ℝ)) :=
    mul_le_mul_of_nonneg_right hm_le (div_nonneg (by linarith) hnR.le)
  have h2 : (discreteOverlap A (m + 1) : ℝ) * (θ / (n : ℝ)) ≤ (M : ℝ) * (θ / (n : ℝ)) :=
    mul_le_mul_of_nonneg_right hm1_le (div_nonneg hθ0 hnR.le)
  linarith [show (M : ℝ) * ((1 - θ) / (n : ℝ)) + (M : ℝ) * (θ / (n : ℝ)) = (M : ℝ) / (n : ℝ) by ring]

end Erdos36
