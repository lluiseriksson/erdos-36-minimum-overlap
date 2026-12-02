import Erdos36.CertChecker
import Erdos36.MoserVariance
import Erdos36.DiscreteToContinuous
import Erdos36.Cert0
import Erdos36.Cert1
import Erdos36.Cert2
import Erdos36.Cert3
import Erdos36.Cert4

/-!
# Erdős's Minimum Overlap Problem (Erdős #36): `μ ≥ 761 / 2000 = 0.3805`

Complete end-to-end Lean 4 + Mathlib formalization of `μ ≥ 761 / 2000 = 0.3805` (improving the
peer-reviewed lower bound `0.379005` of White 2023 and setting a new record for complete
end-to-end Lean 4 formalization of Erdős #36, surpassing Kirschenman's `19/50 = 0.3800` across
28 boxes using only 5 mean-shift intervals and ≤ 8 resonant cosine modes; stronger unformalized
Python/Arb/SDP bounds reach `0.38055470`–`0.38063502`):

1. **Continuous formulation (`erdos_36_continuous_lower_bound`):**
   For every measurable profile `f : ℝ → ℝ` with `0 ≤ f ≤ 1`, `supp(f) ⊆ [-1, 1]`, and `∫ f = 1`,
   `sup_{x ∈ [-2, 2]} M_f(x) ≥ 761 / 2000 = 0.3805`.

2. **Finite discrete formulation (`erdos_36_discrete_lower_bound`):**
   Combining the continuous bound with our Lean 4 formalization of Lemma 1 of Haugland (1996,
   *J. Number Theory* 58, 71–78) in `DiscreteToContinuous.lean`, for EVERY `n ≥ 1` and EVERY
   balanced subset `A ⊆ Fin (2 * n)` with `|A| = n`,
   `2000 * (max_{d ∈ ℤ} |{(a, b) ∈ A × Aᶜ : b - a = d}|) ≥ 761 * n`.
-/

namespace Erdos36

open MeasureTheory Set

private lemma cert0_h1 : cert0.h1 = 0 := by unfold CertData.h1 cert0; norm_num
private lemma cert0_h2 : cert0.h2 = 2 / 100 := by unfold CertData.h2 cert0; norm_num
private lemma cert1_h1 : cert1.h1 = 2 / 100 := by unfold CertData.h1 cert1; norm_num
private lemma cert1_h2 : cert1.h2 = 6 / 100 := by unfold CertData.h2 cert1; norm_num
private lemma cert2_h1 : cert2.h1 = 6 / 100 := by unfold CertData.h1 cert2; norm_num
private lemma cert2_h2 : cert2.h2 = 14 / 100 := by unfold CertData.h2 cert2; norm_num
private lemma cert3_h1 : cert3.h1 = 14 / 100 := by unfold CertData.h1 cert3; norm_num
private lemma cert3_h2 : cert3.h2 = 28 / 100 := by unfold CertData.h2 cert3; norm_num
private lemma cert4_h1 : cert4.h1 = 28 / 100 := by unfold CertData.h1 cert4; norm_num
private lemma cert4_h2 : cert4.h2 = 45 / 100 := by unfold CertData.h2 cert4; norm_num

private lemma erdos_36_continuous_nonneg_mean {f : ℝ → ℝ} {Ω : ℝ}
    (hf : ValidProfile f)
    (hΩ : ∀ x ∈ Icc (-2 : ℝ) 2, overlap f x ≤ Ω)
    (hmean : 0 ≤ ∫ x in (-2 : ℝ)..2, x * overlap f x) :
    (761 : ℝ) / 2000 ≤ Ω := by
  set h : ℝ := ∫ x in (-2 : ℝ)..2, x * overlap f x
  by_cases h0 : h ≤ 2 / 100
  · exact cert0_sound hf hΩ (by rw [cert0_h1]; exact hmean) (by rw [cert0_h2]; exact h0)
  · by_cases h1 : h ≤ 6 / 100
    · exact cert1_sound hf hΩ (by rw [cert1_h1]; linarith) (by rw [cert1_h2]; exact h1)
    · by_cases h2 : h ≤ 14 / 100
      · exact verifyCert_sound cert2 761 2000 (by decide) cert2_verified hf hΩ (by rw [cert2_h1]; linarith) (by rw [cert2_h2]; exact h2)
      · by_cases h3 : h ≤ 28 / 100
        · exact verifyCert_sound cert3 761 2000 (by decide) cert3_verified hf hΩ (by rw [cert3_h1]; linarith) (by rw [cert3_h2]; exact h3)
        · by_cases h4 : h ≤ 45 / 100
          · exact verifyCert_sound cert4 761 2000 (by decide) cert4_verified hf hΩ (by rw [cert4_h1]; linarith) (by rw [cert4_h2]; exact h4)
          · have htail : (9 : ℝ) / 20 ≤ |h| := by
              rw [abs_of_nonneg hmean]; linarith
            have hm2 : ∫ x in (-2 : ℝ)..2, x ^ 2 * overlap f x = 2 / 3 + h ^ 2 / 2 := by
              have hsq := overlap_second_moment hf
              linarith
            exact moser_tail_ge_761_div_2000
              (overlap_intervalIntegrable hf)
              (fun x hx => ⟨overlap_nonneg hf x, hΩ x hx⟩)
              (overlap_mass hf)
              rfl
              hm2
              htail

/-- **Continuous Erdős #36 End-to-End Lean 4 Lower Bound:**
    Every valid overlap profile on `[-1, 1]` has `sup_{x ∈ [-2, 2]} M_f(x) ≥ 761/2000 = 0.3805`. -/
theorem erdos_36_continuous_lower_bound {f : ℝ → ℝ} {Ω : ℝ}
    (hf : ValidProfile f)
    (hΩ : ∀ x ∈ Icc (-2 : ℝ) 2, overlap f x ≤ Ω) :
    (761 : ℝ) / 2000 ≤ Ω := by
  by_cases hsign : 0 ≤ ∫ x in (-2 : ℝ)..2, x * overlap f x
  · exact erdos_36_continuous_nonneg_mean hf hΩ hsign
  · have hrev_mean : 0 ≤ ∫ x in (-2 : ℝ)..2, x * overlap (revProfile f) x := by
      rw [overlap_mean_rev]; linarith
    have hrev_Ω : ∀ x ∈ Icc (-2 : ℝ) 2, overlap (revProfile f) x ≤ Ω := by
      intro x hx
      rw [overlap_rev]
      exact hΩ (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    exact erdos_36_continuous_nonneg_mean (validProfile_rev hf) hrev_Ω hrev_mean

/-- **Discrete Finite-`n` Erdős #36 End-to-End Lean 4 Lower Bound (via Haugland 1996, Lemma 1):**
    For EVERY `n ≥ 1` and EVERY `A ⊆ Fin (2 * n)` with `|A| = n`, if every integer shift `d : ℤ`
    has at most `M` overlaps between `A` and `Aᶜ`, then `761 * n ≤ 2000 * M`. -/
theorem erdos_36_discrete_lower_bound {n : ℕ} (hn : 0 < n)
    (A : Finset (Fin (2 * n))) (hA : A.card = n)
    (M : ℕ) (hM : ∀ d : ℤ, discreteOverlap A d ≤ M) :
    761 * n ≤ 2000 * M := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hcont : (761 : ℝ) / 2000 ≤ (M : ℝ) / (n : ℝ) :=
    erdos_36_continuous_lower_bound
      (validProfile_stepProfile hn hA)
      (fun x _ => overlap_stepProfile_le hn hM x)
  have hreal : (761 : ℝ) * (n : ℝ) ≤ (2000 : ℝ) * (M : ℝ) := by
    have h1 := (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2000) hnR).mp hcont
    linarith
  exact_mod_cast hreal

end Erdos36
