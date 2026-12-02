import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Second-Derivative Secant Bounds & Sign-Certified Positive-Part Integration

Given a `C^2` function `ψ : ℝ → ℝ` on `[u, v]` with `|ψ''(x)| ≤ L2` (`0 ≤ L2`) and an exact
antiderivative `F` (`HasDerivAt F (ψ x) x`), we prove:
1. `secant_lower`: `min (ψ u) (ψ v) - L2 / 8 * (v - u)^2 ≤ ψ x` for all `x ∈ [u, v]`.
2. `secant_upper`: `ψ x ≤ max (ψ u) (ψ v) + L2 / 8 * (v - u)^2` for all `x ∈ [u, v]`.
3. Exact integration of `max 0 (ψ x)` on `[u, v]`:
   - `Pos`: if `L2 / 8 * (v - u)^2 ≤ min (ψ u) (ψ v)`, then `∫ x in u..v, max 0 (ψ x) = F v - F u`.
   - `Neg`: if `max (ψ u) (ψ v) + L2 / 8 * (v - u)^2 ≤ 0`, then `∫ x in u..v, max 0 (ψ x) = 0`.
   - `Mix`: `∫ x in u..v, max 0 (ψ x) ≤ (v - u) * max 0 (max (ψ u) (ψ v) + L2 / 8 * (v - u)^2)`.
-/

namespace Erdos36

/-- If `g` has second derivative `g'' x ≤ 0` on `[u, v]` and `g u = 0, g v = 0`, then `g x ≥ 0` on `[u, v]`. -/
lemma nonneg_of_second_deriv_nonpos {g g' g'' : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v)
    (h1 : ∀ x ∈ Set.Icc u v, HasDerivAt g (g' x) x)
    (h2 : ∀ x ∈ Set.Icc u v, HasDerivAt g' (g'' x) x)
    (hneg : ∀ x ∈ Set.Icc u v, g'' x ≤ 0)
    (hu : g u = 0) (hv : g v = 0) :
    ∀ x ∈ Set.Icc u v, 0 ≤ g x := by
  intro x hx
  by_cases heq : u = v
  · have hxu : x = u := le_antisymm (heq ▸ hx.2) hx.1
    rw [hxu, hu]
  have huv_lt : u < v := lt_of_le_of_ne huv heq
  by_cases hxu : x = u
  · rw [hxu, hu]
  by_cases hxv : x = v
  · rw [hxv, hv]
  have hux : u < x := lt_of_le_of_ne hx.1 (Ne.symm hxu)
  have hxv_lt : x < v := lt_of_le_of_ne hx.2 hxv
  obtain ⟨c1, hc1, hmv1⟩ := exists_hasDerivAt_eq_slope g g' hux
    (fun y hy => (h1 y ⟨hy.1, le_trans hy.2 hx.2⟩).continuousAt.continuousWithinAt)
    (fun y hy => h1 y ⟨le_of_lt hy.1, le_trans (le_of_lt hy.2) hx.2⟩)
  obtain ⟨c2, hc2, hmv2⟩ := exists_hasDerivAt_eq_slope g g' hxv_lt
    (fun y hy => (h1 y ⟨le_trans hx.1 hy.1, hy.2⟩).continuousAt.continuousWithinAt)
    (fun y hy => h1 y ⟨le_trans hx.1 (le_of_lt hy.1), le_of_lt hy.2⟩)
  have hc1c2 : c1 < c2 := lt_trans hc1.2 hc2.1
  obtain ⟨d, hd, hmvd⟩ := exists_hasDerivAt_eq_slope g' g'' hc1c2
    (fun y hy => (h2 y ⟨le_trans (le_of_lt hc1.1) hy.1, le_trans hy.2 (le_of_lt hc2.2)⟩).continuousAt.continuousWithinAt)
    (fun y hy => h2 y ⟨le_trans (le_of_lt hc1.1) (le_of_lt hy.1), le_trans (le_of_lt hy.2) (le_of_lt hc2.2)⟩)
  have hd_mem : d ∈ Set.Icc u v :=
    ⟨le_trans (le_of_lt hc1.1) (le_of_lt hd.1), le_trans (le_of_lt hd.2) (le_of_lt hc2.2)⟩
  have hslope : g' c2 ≤ g' c1 := by
    have hgn : g'' d ≤ 0 := hneg d hd_mem
    rw [hmvd] at hgn
    have hmul := mul_nonpos_of_nonpos_of_nonneg hgn (sub_nonneg.mpr hc1c2.le)
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hc1c2.ne')] at hmul
    linarith
  rw [hmv1, hmv2, hu, hv] at hslope
  have h1pos : 0 < x - u := sub_pos.mpr hux
  have h2pos : 0 < v - x := sub_pos.mpr hxv_lt
  have hmul : (0 - g x) * (x - u) ≤ (g x - 0) * (v - x) := by
    have := (div_le_div_iff₀ h2pos h1pos).mp hslope
    linarith
  nlinarith

/-- Second-derivative lower secant bound on `[u, v]`. -/
lemma secant_lower {ψ ψ' ψ'' : ℝ → ℝ} {u v L2 : ℝ} (huv : u ≤ v) (hL2 : 0 ≤ L2)
    (h1 : ∀ x ∈ Set.Icc u v, HasDerivAt ψ (ψ' x) x)
    (h2 : ∀ x ∈ Set.Icc u v, HasDerivAt ψ' (ψ'' x) x)
    (hb : ∀ x ∈ Set.Icc u v, ψ'' x ≤ L2) :
    ∀ x ∈ Set.Icc u v, min (ψ u) (ψ v) - L2 / 8 * (v - u) ^ 2 ≤ ψ x := by
  intro x hx
  by_cases heq : u = v
  · have hxu : x = u := le_antisymm (heq ▸ hx.2) hx.1
    subst heq; subst hxu; simp
  have huv_lt : u < v := lt_of_le_of_ne huv heq
  have hlen : 0 < v - u := sub_pos.mpr huv_lt
  set s := (ψ v - ψ u) / (v - u)
  let g : ℝ → ℝ := fun t => ψ t - (ψ u + s * (t - u)) + (L2 / 2) * (t - u) * (v - t)
  let g' : ℝ → ℝ := fun t => ψ' t - s + (L2 / 2) * (u + v - 2 * t)
  let g'' : ℝ → ℝ := fun t => ψ'' t - L2
  have hg1 : ∀ t ∈ Set.Icc u v, HasDerivAt g (g' t) t := by
    intro t ht
    have ha := h1 t ht
    have hb1 : HasDerivAt (fun y : ℝ => ψ u + s * (y - u)) s t := by
      have hsub : HasDerivAt (fun y : ℝ => y - u) 1 t := (hasDerivAt_id t).sub_const u
      have hmul : HasDerivAt (fun y : ℝ => s * (y - u)) (s * 1) t := hsub.const_mul s
      have hadd : HasDerivAt (fun y : ℝ => ψ u + s * (y - u)) (0 + s * 1) t := (hasDerivAt_const t (ψ u)).add hmul
      simpa using hadd
    have hc1 : HasDerivAt (fun y : ℝ => (L2 / 2) * (y - u) * (v - y)) ((L2 / 2) * (u + v - 2 * t)) t := by
      have hp1 : HasDerivAt (fun y : ℝ => (L2 / 2) * (y - u)) (L2 / 2) t := by
        simpa using ((hasDerivAt_id t).sub_const u).const_mul (L2 / 2)
      have hp2 : HasDerivAt (fun y : ℝ => v - y) (-1) t := by
        have h := (hasDerivAt_const t v).sub (hasDerivAt_id t)
        simpa [Pi.sub_def] using h
      have hmul := hp1.mul hp2
      have heq : L2 / 2 * (v - t) + L2 / 2 * (t - u) * (-1) = L2 / 2 * (u + v - 2 * t) := by ring
      rwa [heq] at hmul
    exact (ha.sub hb1).add hc1
  have hg2 : ∀ t ∈ Set.Icc u v, HasDerivAt g' (g'' t) t := by
    intro t ht
    have ha := h2 t ht
    have hc2 : HasDerivAt (fun y : ℝ => (L2 / 2) * (u + v - 2 * y)) (-L2) t := by
      have hp : HasDerivAt (fun y : ℝ => u + v - 2 * y) (-2) t := by
        have h := (hasDerivAt_const t (u + v)).sub ((hasDerivAt_id t).const_mul 2)
        simpa [Pi.sub_def] using h
      have hm := hp.const_mul (L2 / 2)
      have heq : L2 / 2 * (-2) = -L2 := by ring
      rwa [heq] at hm
    have hadd := (ha.sub_const s).add hc2
    have heq : ψ'' t + -L2 = g'' t := by simp [g'']; ring
    rwa [heq] at hadd
  have hgu : g u = 0 := by simp [g]
  have hgv : g v = 0 := by
    simp only [g, s, sub_self, mul_zero, add_zero]
    field_simp [hlen.ne']; ring
  have hgnonneg := nonneg_of_second_deriv_nonpos huv hg1 hg2
    (fun t ht => sub_nonpos.mpr (hb t ht)) hgu hgv x hx
  have hquad : (x - u) * (v - x) ≤ (v - u) ^ 2 / 4 := by
    have : 0 ≤ ((x - u) - (v - x)) ^ 2 := sq_nonneg _
    nlinarith
  have hlin : min (ψ u) (ψ v) ≤ ψ u + s * (x - u) := by
    have h1m : min (ψ u) (ψ v) ≤ ψ u := min_le_left _ _
    have h2m : min (ψ u) (ψ v) ≤ ψ v := min_le_right _ _
    have hcx : ψ u + s * (x - u) = ((v - x) * ψ u + (x - u) * ψ v) / (v - u) := by
      simp only [s]; field_simp [hlen.ne']; ring
    rw [hcx, le_div_iff₀ hlen]
    have hxu : 0 ≤ x - u := sub_nonneg.mpr hx.1
    have hvx : 0 ≤ v - x := sub_nonneg.mpr hx.2
    nlinarith
  have hqmul : (L2 / 2) * (x - u) * (v - x) ≤ L2 / 8 * (v - u) ^ 2 := by
    nlinarith
  simp only [g] at hgnonneg
  linarith

/-- Second-derivative upper secant bound on `[u, v]` (applied to `-ψ`). -/
lemma secant_upper {ψ ψ' ψ'' : ℝ → ℝ} {u v L2 : ℝ} (huv : u ≤ v) (hL2 : 0 ≤ L2)
    (h1 : ∀ x ∈ Set.Icc u v, HasDerivAt ψ (ψ' x) x)
    (h2 : ∀ x ∈ Set.Icc u v, HasDerivAt ψ' (ψ'' x) x)
    (hb : ∀ x ∈ Set.Icc u v, -L2 ≤ ψ'' x) :
    ∀ x ∈ Set.Icc u v, ψ x ≤ max (ψ u) (ψ v) + L2 / 8 * (v - u) ^ 2 := by
  intro x hx
  have hlow := secant_lower huv hL2
    (fun t ht => (h1 t ht).neg)
    (fun t ht => (h2 t ht).neg)
    (fun t ht => by linarith [hb t ht]) x hx
  have hmin : min ((-ψ) u) ((-ψ) v) = -max (ψ u) (ψ v) := by
    simp only [Pi.neg_apply, min_def, max_def]
    split_ifs <;> linarith
  have hnegx : (-ψ) x = -ψ x := rfl
  linarith

/-- Certified `Pos` subinterval: `∫ u..v, max 0 (ψ x) = F v - F u`. -/
lemma integral_max_pos_of_secant {F ψ ψ' ψ'' : ℝ → ℝ} {u v L2 : ℝ} (huv : u ≤ v) (hL2 : 0 ≤ L2)
    (hF : ∀ x ∈ Set.Icc u v, HasDerivAt F (ψ x) x)
    (h1 : ∀ x ∈ Set.Icc u v, HasDerivAt ψ (ψ' x) x)
    (h2 : ∀ x ∈ Set.Icc u v, HasDerivAt ψ' (ψ'' x) x)
    (hb : ∀ x ∈ Set.Icc u v, ψ'' x ≤ L2)
    (hcert : L2 / 8 * (v - u) ^ 2 ≤ min (ψ u) (ψ v)) :
    ∫ x in u..v, max 0 (ψ x) = F v - F u := by
  have hnonneg : ∀ x ∈ Set.Icc u v, 0 ≤ ψ x := by
    intro x hx
    linarith [secant_lower huv hL2 h1 h2 hb x hx]
  have hcongr : ∀ x ∈ Set.uIcc u v, max 0 (ψ x) = ψ x := by
    intro x hx
    rw [Set.uIcc_of_le huv] at hx
    exact max_eq_right (hnonneg x hx)
  rw [intervalIntegral.integral_congr hcongr]
  have hcont : ContinuousOn ψ (Set.uIcc u v) := by
    rw [Set.uIcc_of_le huv]
    exact fun x hx => (h1 x hx).continuousAt.continuousWithinAt
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hF x (by rwa [Set.uIcc_of_le huv] at hx))
    (hcont.intervalIntegrable)

/-- Certified `Neg` subinterval: `∫ u..v, max 0 (ψ x) = 0`. -/
lemma integral_max_neg_of_secant {ψ ψ' ψ'' : ℝ → ℝ} {u v L2 : ℝ} (huv : u ≤ v) (hL2 : 0 ≤ L2)
    (h1 : ∀ x ∈ Set.Icc u v, HasDerivAt ψ (ψ' x) x)
    (h2 : ∀ x ∈ Set.Icc u v, HasDerivAt ψ' (ψ'' x) x)
    (hb : ∀ x ∈ Set.Icc u v, -L2 ≤ ψ'' x)
    (hcert : max (ψ u) (ψ v) + L2 / 8 * (v - u) ^ 2 ≤ 0) :
    ∫ x in u..v, max 0 (ψ x) = 0 := by
  have hnonpos : ∀ x ∈ Set.uIcc u v, max 0 (ψ x) = 0 := by
    intro x hx
    rw [Set.uIcc_of_le huv] at hx
    exact max_eq_left (le_trans (secant_upper huv hL2 h1 h2 hb x hx) hcert)
  rw [intervalIntegral.integral_congr hnonpos]
  simp

/-- Certified `Mix` (root-bracket) subinterval upper bound. -/
lemma integral_max_mix_of_secant {ψ ψ' ψ'' : ℝ → ℝ} {u v L2 B : ℝ} (huv : u ≤ v) (hL2 : 0 ≤ L2)
    (h1 : ∀ x ∈ Set.Icc u v, HasDerivAt ψ (ψ' x) x)
    (h2 : ∀ x ∈ Set.Icc u v, HasDerivAt ψ' (ψ'' x) x)
    (hb : ∀ x ∈ Set.Icc u v, -L2 ≤ ψ'' x)
    (hB0 : 0 ≤ B)
    (hB : max (ψ u) (ψ v) + L2 / 8 * (v - u) ^ 2 ≤ B) :
    ∫ x in u..v, max 0 (ψ x) ≤ (v - u) * B := by
  have hcont : ContinuousOn (fun x => max (0 : ℝ) (ψ x)) (Set.uIcc u v) := by
    rw [Set.uIcc_of_le huv]
    exact ContinuousOn.sup continuousOn_const (fun x hx => (h1 x hx).continuousAt.continuousWithinAt)
  have hle : ∀ x ∈ Set.Icc u v, max (0 : ℝ) (ψ x) ≤ B := by
    intro x hx
    exact max_le hB0 (le_trans (secant_upper huv hL2 h1 h2 hb x hx) hB)
  calc ∫ x in u..v, max 0 (ψ x)
      ≤ ∫ _x in u..v, B :=
        intervalIntegral.integral_mono_on huv hcont.intervalIntegrable intervalIntegrable_const hle
    _ = (v - u) * B := by simp

end Erdos36
