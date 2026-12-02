import Erdos36.TrigCore
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-!
# Soundness of Fixed-Point Integer Interval Enclosure for `sin` and `cos`

Proves real-analytic soundness of the zero-Mathlib computable engine in `Erdos36.TrigCore`
at binary fixed-point scale `S = 2^50` (`Iv := Int × Int`), establishing `ivSinCos_mem`
for `(Real.sin (r / S), Real.cos (r / S))` for arbitrary `r : Int`.
-/

namespace Erdos36

noncomputable def Sr : ℝ := (S : ℝ)

lemma Sr_pos : (0 : ℝ) < Sr := by
  unfold Sr S S_nat; positivity

/-- Semantics of a scaled integer interval. -/
def Iv.mem (iv : Iv) (x : ℝ) : Prop :=
  (iv.1 : ℝ) / Sr ≤ x ∧ x ≤ (iv.2 : ℝ) / Sr

lemma fdiv_mul_le (a b : Int) (hb : (0 : Int) < b) : fdiv a b * b ≤ a := by
  unfold fdiv
  have h1 := Int.mul_ediv_add_emod a b
  have h2 := Int.emod_nonneg a (ne_of_gt hb)
  linarith

lemma le_cdiv_mul (a b : Int) (hb : (0 : Int) < b) : a ≤ cdiv a b * b := by
  unfold cdiv
  have h1 := Int.mul_ediv_add_emod (-a) b
  have h2 := Int.emod_nonneg (-a) (ne_of_gt hb)
  linarith

lemma fdiv_le_div (a b : Int) (hb : (0 : Int) < b) :
    ((fdiv a b : Int) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hbR]
  exact_mod_cast fdiv_mul_le a b hb

lemma div_le_cdiv (a b : Int) (hb : (0 : Int) < b) :
    (a : ℝ) / (b : ℝ) ≤ ((cdiv a b : Int) : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_iff₀ hbR]
  exact_mod_cast le_cdiv_mul a b hb

lemma ivAdd_mem {a b : Iv} {x y : ℝ} (hx : a.mem x) (hy : b.mem y) :
    (ivAdd a b).mem (x + y) := by
  rcases hx with ⟨hx1, hx2⟩; rcases hy with ⟨hy1, hy2⟩
  constructor <;> simp only [ivAdd, Int.cast_add, add_div] <;> linarith

lemma ivSub_mem {a b : Iv} {x y : ℝ} (hx : a.mem x) (hy : b.mem y) :
    (ivSub a b).mem (x - y) := by
  rcases hx with ⟨hx1, hx2⟩; rcases hy with ⟨hy1, hy2⟩
  constructor <;> simp only [ivSub, Int.cast_sub, sub_div] <;> linarith

lemma ivNeg_mem {a : Iv} {x : ℝ} (hx : a.mem x) : (ivNeg a).mem (-x) := by
  rcases hx with ⟨hx1, hx2⟩
  constructor <;> simp only [ivNeg, Int.cast_neg, neg_div] <;> linarith

lemma ivFromRat_mem (num den : Int) (hd : (0 : Int) < den) :
    (ivFromRat num den).mem ((num : ℝ) / (den : ℝ)) := by
  have hSr : (0 : ℝ) < Sr := Sr_pos
  constructor
  · have h := fdiv_le_div (num * S) den hd
    rw [div_le_iff₀ hSr]
    calc ((fdiv (num * S) den : Int) : ℝ) ≤ ((num * S : Int) : ℝ) / (den : ℝ) := h
      _ = (num : ℝ) / (den : ℝ) * Sr := by push_cast [Sr]; ring
  · have h := div_le_cdiv (num * S) den hd
    rw [le_div_iff₀ hSr]
    calc (num : ℝ) / (den : ℝ) * Sr = ((num * S : Int) : ℝ) / (den : ℝ) := by push_cast [Sr]; ring
      _ ≤ ((cdiv (num * S) den : Int) : ℝ) := h

lemma ivMulIntDiv_mem {a : Iv} {x : ℝ} (hx : a.mem x) (num den : Int) (hd : (0 : Int) < den) :
    (ivMulIntDiv a num den).mem (x * ((num : ℝ) / (den : ℝ))) := by
  rcases hx with ⟨hx1, hx2⟩
  have hSr : (0 : ℝ) < Sr := Sr_pos
  have hdR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hd
  unfold ivMulIntDiv
  split_ifs with hnum
  · have hnR : (0 : ℝ) ≤ (num : ℝ) := by exact_mod_cast hnum
    have hq : (0 : ℝ) ≤ (num : ℝ) / (den : ℝ) := div_nonneg hnR hdR.le
    constructor
    · have hf := fdiv_le_div (a.1 * num) den hd
      calc ((fdiv (a.1 * num) den : Int) : ℝ) / Sr
          ≤ (((a.1 * num : Int) : ℝ) / (den : ℝ)) / Sr := by gcongr
        _ = ((a.1 : ℝ) / Sr) * ((num : ℝ) / (den : ℝ)) := by push_cast; ring
        _ ≤ x * ((num : ℝ) / (den : ℝ)) := by gcongr
    · have hc := div_le_cdiv (a.2 * num) den hd
      calc x * ((num : ℝ) / (den : ℝ))
          ≤ ((a.2 : ℝ) / Sr) * ((num : ℝ) / (den : ℝ)) := by gcongr
        _ = (((a.2 * num : Int) : ℝ) / (den : ℝ)) / Sr := by push_cast; ring
        _ ≤ ((cdiv (a.2 * num) den : Int) : ℝ) / Sr := by gcongr
  · have hnR : (num : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hnum)
    have hq : (num : ℝ) / (den : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hnR hdR.le
    constructor
    · have hf := fdiv_le_div (a.2 * num) den hd
      calc ((fdiv (a.2 * num) den : Int) : ℝ) / Sr
          ≤ (((a.2 * num : Int) : ℝ) / (den : ℝ)) / Sr := by gcongr
        _ = ((a.2 : ℝ) / Sr) * ((num : ℝ) / (den : ℝ)) := by push_cast; ring
        _ ≤ x * ((num : ℝ) / (den : ℝ)) := mul_le_mul_of_nonpos_right hx2 hq
    · have hc := div_le_cdiv (a.1 * num) den hd
      calc x * ((num : ℝ) / (den : ℝ))
          ≤ ((a.1 : ℝ) / Sr) * ((num : ℝ) / (den : ℝ)) := mul_le_mul_of_nonpos_right hx1 hq
        _ = (((a.1 * num : Int) : ℝ) / (den : ℝ)) / Sr := by push_cast; ring
        _ ≤ ((cdiv (a.1 * num) den : Int) : ℝ) / Sr := by gcongr

private lemma mul_between_endpoints {u v t c : ℝ} (h1 : u ≤ t) (h2 : t ≤ v) :
    min (u * c) (v * c) ≤ t * c ∧ t * c ≤ max (u * c) (v * c) := by
  by_cases hc : 0 ≤ c
  · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right h1 hc),
           le_trans (mul_le_mul_of_nonneg_right h2 hc) (le_max_right _ _)⟩
  · have hcn : c ≤ 0 := le_of_not_ge hc
    exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right h2 hcn),
           le_trans (mul_le_mul_of_nonpos_right h1 hcn) (le_max_left _ _)⟩

lemma prod_mem_corners {a1 a2 b1 b2 x y : ℝ}
    (ha1 : a1 ≤ x) (ha2 : x ≤ a2) (hb1 : b1 ≤ y) (hb2 : y ≤ b2) :
    min (min (a1 * b1) (a1 * b2)) (min (a2 * b1) (a2 * b2)) ≤ x * y ∧
    x * y ≤ max (max (a1 * b1) (a1 * b2)) (max (a2 * b1) (a2 * b2)) := by
  have hx := mul_between_endpoints ha1 ha2 (c := y)
  have h1 := mul_between_endpoints hb1 hb2 (c := a1)
  have h2 := mul_between_endpoints hb1 hb2 (c := a2)
  rw [mul_comm b1 a1, mul_comm b2 a1, mul_comm y a1] at h1
  rw [mul_comm b1 a2, mul_comm b2 a2, mul_comm y a2] at h2
  constructor
  · exact le_trans (min_le_min h1.1 h2.1) hx.1
  · exact le_trans hx.2 (max_le_max h1.2 h2.2)

lemma ivMul_mem {a b : Iv} {x y : ℝ} (hx : a.mem x) (hy : b.mem y) :
    (ivMul a b).mem (x * y) := by
  unfold ivMul; simp only [forceIv_eq, forceInt_eq]
  have hSr : (0 : ℝ) < Sr := Sr_pos
  have hc := prod_mem_corners hx.1 hx.2 hy.1 hy.2
  have hS : (0 : Int) < S := S_pos
  set m := min (min (a.1 * b.1) (a.1 * b.2)) (min (a.2 * b.1) (a.2 * b.2))
  set M := max (max (a.1 * b.1) (a.1 * b.2)) (max (a.2 * b.1) (a.2 * b.2))
  have hm_le : (m : ℝ) / (Sr * Sr) ≤ x * y := by
    refine le_trans ?_ hc.1
    rw [div_le_iff₀ (mul_pos hSr hSr)]
    have h11 : (m : ℝ) ≤ (a.1 : ℝ) * (b.1 : ℝ) := by exact_mod_cast le_trans (min_le_left _ _) (min_le_left _ _)
    have h12 : (m : ℝ) ≤ (a.1 : ℝ) * (b.2 : ℝ) := by exact_mod_cast le_trans (min_le_left _ _) (min_le_right _ _)
    have h21 : (m : ℝ) ≤ (a.2 : ℝ) * (b.1 : ℝ) := by exact_mod_cast le_trans (min_le_right _ _) (min_le_left _ _)
    have h22 : (m : ℝ) ≤ (a.2 : ℝ) * (b.2 : ℝ) := by exact_mod_cast le_trans (min_le_right _ _) (min_le_right _ _)
    have hrw : ∀ u v : ℝ, u / Sr * (v / Sr) * (Sr * Sr) = u * v := fun u v => by field_simp [hSr.ne']
    rw [min_mul_of_nonneg _ _ (mul_pos hSr hSr).le,
        min_mul_of_nonneg _ _ (mul_pos hSr hSr).le,
        min_mul_of_nonneg _ _ (mul_pos hSr hSr).le,
        hrw, hrw, hrw, hrw]
    exact le_min (le_min h11 h12) (le_min h21 h22)
  have hM_ge : x * y ≤ (M : ℝ) / (Sr * Sr) := by
    refine le_trans hc.2 ?_
    rw [le_div_iff₀ (mul_pos hSr hSr)]
    have h11 : (a.1 : ℝ) * (b.1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) (le_max_left _ _)
    have h12 : (a.1 : ℝ) * (b.2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) (le_max_left _ _)
    have h21 : (a.2 : ℝ) * (b.1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) (le_max_right _ _)
    have h22 : (a.2 : ℝ) * (b.2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _)
    have hrw : ∀ u v : ℝ, u / Sr * (v / Sr) * (Sr * Sr) = u * v := fun u v => by field_simp [hSr.ne']
    rw [max_mul_of_nonneg _ _ (mul_pos hSr hSr).le,
        max_mul_of_nonneg _ _ (mul_pos hSr hSr).le,
        max_mul_of_nonneg _ _ (mul_pos hSr hSr).le,
        hrw, hrw, hrw, hrw]
    exact max_le (max_le h11 h12) (max_le h21 h22)
  constructor
  · have hf := fdiv_le_div m S hS
    calc ((fdiv m S : Int) : ℝ) / Sr ≤ ((m : ℝ) / Sr) / Sr := by unfold Sr at *; gcongr
      _ = (m : ℝ) / (Sr * Sr) := div_div _ _ _
      _ ≤ x * y := hm_le
  · have hcc := div_le_cdiv M S hS
    calc x * y ≤ (M : ℝ) / (Sr * Sr) := hM_ge
      _ = ((M : ℝ) / Sr) / Sr := (div_div _ _ _).symm
      _ ≤ ((cdiv M S : Int) : ℝ) / Sr := by unfold Sr at *; gcongr

lemma ivSq_mem {a : Iv} {x : ℝ} (hx : a.mem x) : (ivSq a).mem (x * x) := by
  have hSr : (0 : ℝ) < Sr := Sr_pos
  have hS : (0 : Int) < S := S_pos
  set M := max (a.1 * a.1) (a.2 * a.2)
  have hsq : x * x ≤ (M : ℝ) / (Sr * Sr) := by
    rw [le_div_iff₀ (mul_pos hSr hSr)]
    have h1 : (a.1 : ℝ) * (a.1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_left (a.1 * a.1) (a.2 * a.2)
    have h2 : (a.2 : ℝ) * (a.2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_right (a.1 * a.1) (a.2 * a.2)
    have hx1 : (a.1 : ℝ) ≤ x * Sr := (div_le_iff₀ hSr).mp hx.1
    have hx2 : x * Sr ≤ (a.2 : ℝ) := (le_div_iff₀ hSr).mp hx.2
    have hxx : x * x * (Sr * Sr) = (x * Sr) * (x * Sr) := by ring
    rw [hxx]
    by_cases h0 : 0 ≤ x * Sr <;> nlinarith
  unfold ivSq; simp only [forceIv_eq, forceInt_eq]
  split_ifs with h0
  · constructor
    · simp only [Int.cast_zero, zero_div]; exact mul_self_nonneg x
    · have hcc := div_le_cdiv M S hS
      calc x * x ≤ (M : ℝ) / (Sr * Sr) := hsq
        _ = ((M : ℝ) / Sr) / Sr := (div_div _ _ _).symm
        _ ≤ ((cdiv M S : Int) : ℝ) / Sr := by unfold Sr at *; gcongr
  · set m := min (a.1 * a.1) (a.2 * a.2)
    have hlo : (m : ℝ) / (Sr * Sr) ≤ x * x := by
      rw [div_le_iff₀ (mul_pos hSr hSr)]
      have h1 : (m : ℝ) ≤ (a.1 : ℝ) * (a.1 : ℝ) := by exact_mod_cast min_le_left (a.1 * a.1) (a.2 * a.2)
      have h2 : (m : ℝ) ≤ (a.2 : ℝ) * (a.2 : ℝ) := by exact_mod_cast min_le_right (a.1 * a.1) (a.2 * a.2)
      have hx1 : (a.1 : ℝ) ≤ x * Sr := (div_le_iff₀ hSr).mp hx.1
      have hx2 : x * Sr ≤ (a.2 : ℝ) := (le_div_iff₀ hSr).mp hx.2
      have hxx : x * x * (Sr * Sr) = (x * Sr) * (x * Sr) := by ring
      rw [hxx]
      have hcases : (0 : Int) < a.1 ∨ a.2 < 0 := by omega
      rcases hcases with hpos | hneg
      · have ha1 : (0 : ℝ) ≤ (a.1 : ℝ) := by exact_mod_cast hpos.le
        nlinarith
      · have ha2 : (a.2 : ℝ) ≤ 0 := by exact_mod_cast hneg.le
        nlinarith
    constructor
    · have hf := fdiv_le_div m S hS
      calc ((fdiv m S : Int) : ℝ) / Sr ≤ ((m : ℝ) / Sr) / Sr := by unfold Sr at *; gcongr
        _ = (m : ℝ) / (Sr * Sr) := div_div _ _ _
        _ ≤ x * x := hlo
    · have hcc := div_le_cdiv M S hS
      calc x * x ≤ (M : ℝ) / (Sr * Sr) := hsq
        _ = ((M : ℝ) / Sr) / Sr := (div_div _ _ _).symm
        _ ≤ ((cdiv M S : Int) : ℝ) / Sr := by unfold Sr at *; gcongr

/-! ### Alternating Taylor Bounds on `ℝ` (self-contained, 0 external Taylor API!) -/

private lemma nonneg_of_deriv_nonneg_on_Ici {g g' : ℝ → ℝ}
    (h0 : g 0 = 0)
    (hd : ∀ x, HasDerivAt g (g' x) x)
    (hpos : ∀ x ≥ 0, 0 ≤ g' x) : ∀ x ≥ 0, 0 ≤ g x := by
  intro x hx
  by_cases hx0 : x = 0
  · rw [hx0, h0]
  · have hlt : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope g g' hlt
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => hd y)
    have h1 : 0 ≤ g' c := hpos c (le_of_lt hc.1)
    rw [hmv, h0, sub_zero, sub_zero] at h1
    have h2 := mul_nonneg h1 hlt.le
    rwa [div_mul_cancel₀ _ hlt.ne'] at h2

private lemma hd_pow_div (n : ℕ) (c d t : ℝ) (hcd : (n + 1 : ℝ) / c = 1 / d) :
    HasDerivAt (fun x : ℝ => x ^ (n + 1) / c) (t ^ n / d) t := by
  have h : HasDerivAt (fun x : ℝ => x ^ (n + 1) / c) (((n : ℝ) + 1) * t ^ n / c) t := by
    simpa [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using (hasDerivAt_pow (n + 1) t).div_const c
  have heq : ((n : ℝ) + 1) * t ^ n / c = t ^ n / d := by
    calc ((n : ℝ) + 1) * t ^ n / c = ((n : ℝ) + 1) / c * t ^ n := by ring
      _ = (1 / d) * t ^ n := by rw [hcd]
      _ = t ^ n / d := by ring
  rwa [heq] at h

private lemma sin_le_t1 (x : ℝ) (hx : 0 ≤ x) : Real.sin x ≤ x := by
  have := nonneg_of_deriv_nonneg_on_Ici (g := fun t => t - Real.sin t) (g' := fun t => 1 - Real.cos t)
    (by simp) (fun t => (hasDerivAt_id t).sub (Real.hasDerivAt_sin t))
    (fun t _ => sub_nonneg.mpr (Real.cos_le_one t)) x hx
  linarith

private lemma t2_le_cos (x : ℝ) (hx : 0 ≤ x) : 1 - x^2 / 2 ≤ Real.cos x := by
  have := nonneg_of_deriv_nonneg_on_Ici
    (g := fun t => Real.cos t - (1 - t^2 / 2)) (g' := fun t => t - Real.sin t)
    (by simp)
    (fun t => by
      have h2 := (hasDerivAt_const t (1 : ℝ)).sub (hd_pow_div 1 2 1 t (by norm_num))
      have hd := (Real.hasDerivAt_cos t).sub h2
      have heq : -Real.sin t - (0 - t ^ 1 / 1) = t - Real.sin t := by ring
      rwa [heq] at hd)
    (fun t ht => sub_nonneg.mpr (sin_le_t1 t ht)) x hx
  linarith

private lemma t3_le_sin (x : ℝ) (hx : 0 ≤ x) : x - x^3 / 6 ≤ Real.sin x := by
  have := nonneg_of_deriv_nonneg_on_Ici
    (g := fun t => Real.sin t - (t - t^3 / 6)) (g' := fun t => Real.cos t - (1 - t^2 / 2))
    (by simp)
    (fun t => (Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).sub (hd_pow_div 2 6 2 t (by norm_num))))
    (fun t ht => sub_nonneg.mpr (t2_le_cos t ht)) x hx
  linarith

private lemma cos_le_t4 (x : ℝ) (hx : 0 ≤ x) : Real.cos x ≤ 1 - x^2 / 2 + x^4 / 24 := by
  have := nonneg_of_deriv_nonneg_on_Ici
    (g := fun t => (1 - t^2 / 2 + t^4 / 24) - Real.cos t)
    (g' := fun t => Real.sin t - (t - t^3 / 6))
    (by simp)
    (fun t => by
      have hd := (((hasDerivAt_const t (1 : ℝ)).sub (hd_pow_div 1 2 1 t (by norm_num))).add
        (hd_pow_div 3 24 6 t (by norm_num))).sub (Real.hasDerivAt_cos t)
      have heq : 0 - t ^ 1 / 1 + t ^ 3 / 6 - -Real.sin t = Real.sin t - (t - t ^ 3 / 6) := by ring
      rwa [heq] at hd)
    (fun t ht => sub_nonneg.mpr (t3_le_sin t ht)) x hx
  linarith

private lemma sin_le_t5 (x : ℝ) (hx : 0 ≤ x) : Real.sin x ≤ x - x^3 / 6 + x^5 / 120 := by
  have := nonneg_of_deriv_nonneg_on_Ici
    (g := fun t => (t - t^3 / 6 + t^5 / 120) - Real.sin t)
    (g' := fun t => (1 - t^2 / 2 + t^4 / 24) - Real.cos t)
    (by simp)
    (fun t => (((hasDerivAt_id t).sub (hd_pow_div 2 6 2 t (by norm_num))).add
      (hd_pow_div 4 120 24 t (by norm_num))).sub (Real.hasDerivAt_sin t))
    (fun t ht => sub_nonneg.mpr (cos_le_t4 t ht)) x hx
  linarith

private lemma t6_le_cos (x : ℝ) (hx : 0 ≤ x) :
    1 - x^2 / 2 + x^4 / 24 - x^6 / 720 ≤ Real.cos x := by
  have := nonneg_of_deriv_nonneg_on_Ici
    (g := fun t => Real.cos t - (1 - t^2 / 2 + t^4 / 24 - t^6 / 720))
    (g' := fun t => (t - t^3 / 6 + t^5 / 120) - Real.sin t)
    (by simp)
    (fun t => by
      have hd := (Real.hasDerivAt_cos t).sub ((((hasDerivAt_const t (1 : ℝ)).sub
        (hd_pow_div 1 2 1 t (by norm_num))).add (hd_pow_div 3 24 6 t (by norm_num))).sub
        (hd_pow_div 5 720 120 t (by norm_num)))
      have heq : -Real.sin t - (0 - t ^ 1 / 1 + t ^ 3 / 6 - t ^ 5 / 120) =
          (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t := by ring
      rwa [heq] at hd)
    (fun t ht => sub_nonneg.mpr (sin_le_t5 t ht)) x hx
  linarith

private lemma t7_le_sin (x : ℝ) (hx : 0 ≤ x) :
    x - x^3 / 6 + x^5 / 120 - x^7 / 5040 ≤ Real.sin x := by
  have := nonneg_of_deriv_nonneg_on_Ici
    (g := fun t => Real.sin t - (t - t^3 / 6 + t^5 / 120 - t^7 / 5040))
    (g' := fun t => Real.cos t - (1 - t^2 / 2 + t^4 / 24 - t^6 / 720))
    (by simp)
    (fun t => (Real.hasDerivAt_sin t).sub ((((hasDerivAt_id t).sub
      (hd_pow_div 2 6 2 t (by norm_num))).add (hd_pow_div 4 120 24 t (by norm_num))).sub
      (hd_pow_div 6 5040 720 t (by norm_num))))
    (fun t ht => sub_nonneg.mpr (t6_le_cos t ht)) x hx
  linarith

private lemma cos_le_t8 (x : ℝ) (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x^2 / 2 + x^4 / 24 - x^6 / 720 + x^8 / 40320 := by
  have := nonneg_of_deriv_nonneg_on_Ici
    (g := fun t => (1 - t^2 / 2 + t^4 / 24 - t^6 / 720 + t^8 / 40320) - Real.cos t)
    (g' := fun t => Real.sin t - (t - t^3 / 6 + t^5 / 120 - t^7 / 5040))
    (by simp)
    (fun t => by
      have hd := (((((hasDerivAt_const t (1 : ℝ)).sub (hd_pow_div 1 2 1 t (by norm_num))).add
        (hd_pow_div 3 24 6 t (by norm_num))).sub (hd_pow_div 5 720 120 t (by norm_num))).add
        (hd_pow_div 7 40320 5040 t (by norm_num))).sub (Real.hasDerivAt_cos t)
      have heq : 0 - t ^ 1 / 1 + t ^ 3 / 6 - t ^ 5 / 120 + t ^ 7 / 5040 - -Real.sin t =
          Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040) := by ring
      rwa [heq] at hd)
    (fun t ht => sub_nonneg.mpr (t7_le_sin t ht)) x hx
  linarith

private lemma sin_le_t9 (x : ℝ) (hx : 0 ≤ x) :
    Real.sin x ≤ x - x^3 / 6 + x^5 / 120 - x^7 / 5040 + x^9 / 362880 := by
  have := nonneg_of_deriv_nonneg_on_Ici
    (g := fun t => (t - t^3 / 6 + t^5 / 120 - t^7 / 5040 + t^9 / 362880) - Real.sin t)
    (g' := fun t => (1 - t^2 / 2 + t^4 / 24 - t^6 / 720 + t^8 / 40320) - Real.cos t)
    (by simp)
    (fun t => (((((hasDerivAt_id t).sub (hd_pow_div 2 6 2 t (by norm_num))).add
      (hd_pow_div 4 120 24 t (by norm_num))).sub (hd_pow_div 6 5040 720 t (by norm_num))).add
      (hd_pow_div 8 362880 40320 t (by norm_num))).sub (Real.hasDerivAt_sin t))
    (fun t ht => sub_nonneg.mpr (cos_le_t8 t ht)) x hx
  linarith

private lemma t10_le_cos (x : ℝ) (hx : 0 ≤ x) :
    1 - x^2 / 2 + x^4 / 24 - x^6 / 720 + x^8 / 40320 - x^10 / 3628800 ≤ Real.cos x := by
  have := nonneg_of_deriv_nonneg_on_Ici
    (g := fun t => Real.cos t - (1 - t^2 / 2 + t^4 / 24 - t^6 / 720 + t^8 / 40320 - t^10 / 3628800))
    (g' := fun t => (t - t^3 / 6 + t^5 / 120 - t^7 / 5040 + t^9 / 362880) - Real.sin t)
    (by simp)
    (fun t => by
      have hd := (Real.hasDerivAt_cos t).sub ((((((hasDerivAt_const t (1 : ℝ)).sub
        (hd_pow_div 1 2 1 t (by norm_num))).add (hd_pow_div 3 24 6 t (by norm_num))).sub
        (hd_pow_div 5 720 120 t (by norm_num))).add (hd_pow_div 7 40320 5040 t (by norm_num))).sub
        (hd_pow_div 9 3628800 362880 t (by norm_num)))
      have heq : -Real.sin t - (0 - t ^ 1 / 1 + t ^ 3 / 6 - t ^ 5 / 120 + t ^ 7 / 5040 - t ^ 9 / 362880) =
          (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880) - Real.sin t := by ring
      rwa [heq] at hd)
    (fun t ht => sub_nonneg.mpr (sin_le_t9 t ht)) x hx
  linarith

private lemma t11_le_sin (x : ℝ) (hx : 0 ≤ x) :
    x - x^3 / 6 + x^5 / 120 - x^7 / 5040 + x^9 / 362880 - x^11 / 39916800 ≤ Real.sin x := by
  have := nonneg_of_deriv_nonneg_on_Ici
    (g := fun t => Real.sin t - (t - t^3 / 6 + t^5 / 120 - t^7 / 5040 + t^9 / 362880 - t^11 / 39916800))
    (g' := fun t => Real.cos t - (1 - t^2 / 2 + t^4 / 24 - t^6 / 720 + t^8 / 40320 - t^10 / 3628800))
    (by simp)
    (fun t => (Real.hasDerivAt_sin t).sub ((((((hasDerivAt_id t).sub
      (hd_pow_div 2 6 2 t (by norm_num))).add (hd_pow_div 4 120 24 t (by norm_num))).sub
      (hd_pow_div 6 5040 720 t (by norm_num))).add (hd_pow_div 8 362880 40320 t (by norm_num))).sub
      (hd_pow_div 10 39916800 3628800 t (by norm_num))))
    (fun t ht => sub_nonneg.mpr (t10_le_cos t ht)) x hx
  linarith

private lemma cos_le_t12 (x : ℝ) (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x^2 / 2 + x^4 / 24 - x^6 / 720 + x^8 / 40320 - x^10 / 3628800 + x^12 / 479001600 := by
  have := nonneg_of_deriv_nonneg_on_Ici
    (g := fun t => (1 - t^2 / 2 + t^4 / 24 - t^6 / 720 + t^8 / 40320 - t^10 / 3628800 + t^12 / 479001600) - Real.cos t)
    (g' := fun t => Real.sin t - (t - t^3 / 6 + t^5 / 120 - t^7 / 5040 + t^9 / 362880 - t^11 / 39916800))
    (by simp)
    (fun t => by
      have hd := (((((((hasDerivAt_const t (1 : ℝ)).sub (hd_pow_div 1 2 1 t (by norm_num))).add
        (hd_pow_div 3 24 6 t (by norm_num))).sub (hd_pow_div 5 720 120 t (by norm_num))).add
        (hd_pow_div 7 40320 5040 t (by norm_num))).sub (hd_pow_div 9 3628800 362880 t (by norm_num))).add
        (hd_pow_div 11 479001600 39916800 t (by norm_num))).sub (Real.hasDerivAt_cos t)
      have heq : 0 - t ^ 1 / 1 + t ^ 3 / 6 - t ^ 5 / 120 + t ^ 7 / 5040 - t ^ 9 / 362880 + t ^ 11 / 39916800 - -Real.sin t =
          Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 - t ^ 11 / 39916800) := by ring
      rwa [heq] at hd)
    (fun t ht => sub_nonneg.mpr (t11_le_sin t ht)) x hx
  linarith

private lemma sin_le_t13 (x : ℝ) (hx : 0 ≤ x) :
    Real.sin x ≤ x - x^3 / 6 + x^5 / 120 - x^7 / 5040 + x^9 / 362880 - x^11 / 39916800 + x^13 / 6227020800 := by
  have := nonneg_of_deriv_nonneg_on_Ici
    (g := fun t => (t - t^3 / 6 + t^5 / 120 - t^7 / 5040 + t^9 / 362880 - t^11 / 39916800 + t^13 / 6227020800) - Real.sin t)
    (g' := fun t => (1 - t^2 / 2 + t^4 / 24 - t^6 / 720 + t^8 / 40320 - t^10 / 3628800 + t^12 / 479001600) - Real.cos t)
    (by simp)
    (fun t => (((((((hasDerivAt_id t).sub (hd_pow_div 2 6 2 t (by norm_num))).add
      (hd_pow_div 4 120 24 t (by norm_num))).sub (hd_pow_div 6 5040 720 t (by norm_num))).add
      (hd_pow_div 8 362880 40320 t (by norm_num))).sub (hd_pow_div 10 39916800 3628800 t (by norm_num))).add
      (hd_pow_div 12 6227020800 479001600 t (by norm_num))).sub (Real.hasDerivAt_sin t))
    (fun t ht => sub_nonneg.mpr (cos_le_t12 t ht)) x hx
  linarith

private lemma t14_le_cos (x : ℝ) (hx : 0 ≤ x) :
    1 - x^2 / 2 + x^4 / 24 - x^6 / 720 + x^8 / 40320 - x^10 / 3628800 + x^12 / 479001600 - x^14 / 87178291200 ≤ Real.cos x := by
  have := nonneg_of_deriv_nonneg_on_Ici
    (g := fun t => Real.cos t - (1 - t^2 / 2 + t^4 / 24 - t^6 / 720 + t^8 / 40320 - t^10 / 3628800 + t^12 / 479001600 - t^14 / 87178291200))
    (g' := fun t => (t - t^3 / 6 + t^5 / 120 - t^7 / 5040 + t^9 / 362880 - t^11 / 39916800 + t^13 / 6227020800) - Real.sin t)
    (by simp)
    (fun t => by
      have hd := (Real.hasDerivAt_cos t).sub ((((((((hasDerivAt_const t (1 : ℝ)).sub
        (hd_pow_div 1 2 1 t (by norm_num))).add (hd_pow_div 3 24 6 t (by norm_num))).sub
        (hd_pow_div 5 720 120 t (by norm_num))).add (hd_pow_div 7 40320 5040 t (by norm_num))).sub
        (hd_pow_div 9 3628800 362880 t (by norm_num))).add (hd_pow_div 11 479001600 39916800 t (by norm_num))).sub
        (hd_pow_div 13 87178291200 6227020800 t (by norm_num)))
      have heq : -Real.sin t - (0 - t ^ 1 / 1 + t ^ 3 / 6 - t ^ 5 / 120 + t ^ 7 / 5040 - t ^ 9 / 362880 + t ^ 11 / 39916800 - t ^ 13 / 6227020800) =
          (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 - t ^ 11 / 39916800 + t ^ 13 / 6227020800) - Real.sin t := by ring
      rwa [heq] at hd)
    (fun t ht => sub_nonneg.mpr (sin_le_t13 t ht)) x hx
  linarith

noncomputable def sinPoly11 (x : ℝ) : ℝ :=
  x * (1 - (x * x) * ((1 : ℝ) / 6 - (x * x) * ((1 : ℝ) / 120 - (x * x) *
    ((1 : ℝ) / 5040 - (x * x) * ((1 : ℝ) / 362880 - (x * x) * ((1 : ℝ) / 39916800))))))

noncomputable def cosPoly12 (x : ℝ) : ℝ :=
  1 - (x * x) * ((1 : ℝ) / 2 - (x * x) * ((1 : ℝ) / 24 - (x * x) *
    ((1 : ℝ) / 720 - (x * x) * ((1 : ℝ) / 40320 - (x * x) *
      ((1 : ℝ) / 3628800 - (x * x) * ((1 : ℝ) / 479001600))))))

lemma sin_abs_sub_poly11_le (x : ℝ) (hx : |x| ≤ 1 / 4) :
    |Real.sin x - sinPoly11 x| ≤ 1 / Sr := by
  have hbound : (1 / 4 : ℝ)^13 / 6227020800 ≤ 1 / Sr := by
    unfold Sr S S_nat; norm_num
  have hstep : ∀ y : ℝ, 0 ≤ y → y ≤ 1 / 4 → |Real.sin y - sinPoly11 y| ≤ 1 / Sr := by
    intro y hy0 hy1
    have h1 := t11_le_sin y hy0
    have h2 := sin_le_t13 y hy0
    have hp : sinPoly11 y = y - y^3 / 6 + y^5 / 120 - y^7 / 5040 + y^9 / 362880 - y^11 / 39916800 := by
      unfold sinPoly11; ring
    have hy13 : y^13 / 6227020800 ≤ 1 / Sr := by
      have : y^13 ≤ (1 / 4 : ℝ)^13 := pow_le_pow_left₀ hy0 hy1 13
      linarith
    rw [abs_le]; constructor <;> linarith
  by_cases h0 : 0 ≤ x
  · exact hstep x h0 (by rwa [abs_of_nonneg h0] at hx)
  · have hlt : x < 0 := lt_of_not_ge h0
    have hneg := hstep (-x) (by linarith) (by rwa [abs_of_neg hlt] at hx)
    have hodd : sinPoly11 (-x) = -sinPoly11 x := by unfold sinPoly11; ring
    rw [Real.sin_neg, hodd] at hneg
    have heq : -Real.sin x - -sinPoly11 x = -(Real.sin x - sinPoly11 x) := by ring
    rwa [heq, abs_neg] at hneg

lemma cos_abs_sub_poly12_le (x : ℝ) (hx : |x| ≤ 1 / 4) :
    |Real.cos x - cosPoly12 x| ≤ 1 / Sr := by
  have hbound : (1 / 4 : ℝ)^14 / 87178291200 ≤ 1 / Sr := by
    unfold Sr S S_nat; norm_num
  have hstep : ∀ y : ℝ, 0 ≤ y → y ≤ 1 / 4 → |Real.cos y - cosPoly12 y| ≤ 1 / Sr := by
    intro y hy0 hy1
    have h1 := t14_le_cos y hy0
    have h2 := cos_le_t12 y hy0
    have hp : cosPoly12 y = 1 - y^2 / 2 + y^4 / 24 - y^6 / 720 + y^8 / 40320 - y^10 / 3628800 + y^12 / 479001600 := by
      unfold cosPoly12; ring
    have hy14 : y^14 / 87178291200 ≤ 1 / Sr := by
      have : y^14 ≤ (1 / 4 : ℝ)^14 := pow_le_pow_left₀ hy0 hy1 14
      linarith
    rw [abs_le]; constructor <;> linarith
  by_cases h0 : 0 ≤ x
  · exact hstep x h0 (by rwa [abs_of_nonneg h0] at hx)
  · have hlt : x < 0 := lt_of_not_ge h0
    have hneg := hstep (-x) (by linarith) (by rwa [abs_of_neg hlt] at hx)
    have heven : cosPoly12 (-x) = cosPoly12 x := by unfold cosPoly12; ring
    rwa [Real.cos_neg, heven] at hneg

/-! ### Soundness of `ivSinCos` via Binary Range Reduction + Double-Angle Recursion -/

private lemma cInv2_eq : cInv2 = ivFromRat 1 2 := by decide
private lemma cInv6_eq : cInv6 = ivFromRat 1 6 := by decide
private lemma cInv24_eq : cInv24 = ivFromRat 1 24 := by decide
private lemma cInv120_eq : cInv120 = ivFromRat 1 120 := by decide
private lemma cInv720_eq : cInv720 = ivFromRat 1 720 := by decide
private lemma cInv5040_eq : cInv5040 = ivFromRat 1 5040 := by decide
private lemma cInv40320_eq : cInv40320 = ivFromRat 1 40320 := by decide
private lemma cInv362880_eq : cInv362880 = ivFromRat 1 362880 := by decide
private lemma cInv3628800_eq : cInv3628800 = ivFromRat 1 3628800 := by decide

lemma doubleStep_mem {p : Iv × Iv} {θ : ℝ}
    (hs : p.1.mem (Real.sin θ)) (hc : p.2.mem (Real.cos θ)) :
    (doubleStep p).1.mem (Real.sin (2 * θ)) ∧ (doubleStep p).2.mem (Real.cos (2 * θ)) := by
  have hSr : (0 : ℝ) < Sr := Sr_pos
  have hsc := ivMul_mem hs hc
  have hc2 := ivSq_mem hc
  have hsc1 : ((ivMul p.1 p.2).1 : ℝ) ≤ Real.sin θ * Real.cos θ * Sr := (div_le_iff₀ hSr).mp hsc.1
  have hsc2 : Real.sin θ * Real.cos θ * Sr ≤ ((ivMul p.1 p.2).2 : ℝ) := (le_div_iff₀ hSr).mp hsc.2
  have hc21 : ((ivSq p.2).1 : ℝ) ≤ Real.cos θ * Real.cos θ * Sr := (div_le_iff₀ hSr).mp hc2.1
  have hc22 : Real.cos θ * Real.cos θ * Sr ≤ ((ivSq p.2).2 : ℝ) := (le_div_iff₀ hSr).mp hc2.2
  unfold doubleStep; simp only [forcePairIv_eq, forceIv_eq]
  constructor
  · rw [Real.sin_two_mul]
    have h1 := Real.neg_one_le_sin (2 * θ)
    have h2 := Real.sin_le_one (2 * θ)
    rw [Real.sin_two_mul] at h1 h2
    constructor
    · rw [div_le_iff₀ hSr]
      simp only [Int.cast_max, Int.cast_neg, Int.cast_mul, Int.cast_ofNat]
      apply max_le
      · have : -Sr ≤ (2 * Real.sin θ * Real.cos θ) * Sr := by nlinarith
        simpa [Sr] using this
      · linarith
    · rw [le_div_iff₀ hSr]
      simp only [Int.cast_min, Int.cast_mul, Int.cast_ofNat]
      apply le_min
      · have : (2 * Real.sin θ * Real.cos θ) * Sr ≤ Sr := by nlinarith
        simpa [Sr] using this
      · linarith
  · rw [Real.cos_two_mul]
    have h1 := Real.neg_one_le_cos (2 * θ)
    have h2 := Real.cos_le_one (2 * θ)
    rw [Real.cos_two_mul] at h1 h2
    have hsq : Real.cos θ ^ 2 = Real.cos θ * Real.cos θ := sq _
    constructor
    · rw [div_le_iff₀ hSr]
      simp only [Int.cast_max, Int.cast_neg, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      apply max_le
      · have : -Sr ≤ (2 * Real.cos θ ^ 2 - 1) * Sr := by nlinarith
        simpa [Sr] using this
      · rw [hsq]; unfold Sr at hc21 ⊢; linarith
    · rw [le_div_iff₀ hSr]
      simp only [Int.cast_min, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      apply le_min
      · have : (2 * Real.cos θ ^ 2 - 1) * Sr ≤ Sr := by nlinarith
        simpa [Sr] using this
      · rw [hsq]; unfold Sr at hc22 ⊢; linarith

lemma iterDouble_mem (k : Nat) (p : Iv × Iv) (θ : ℝ)
    (hs : p.1.mem (Real.sin θ)) (hc : p.2.mem (Real.cos θ)) :
    (iterDouble k p).1.mem (Real.sin ((2 ^ k : Nat) * θ)) ∧
    (iterDouble k p).2.mem (Real.cos ((2 ^ k : Nat) * θ)) := by
  induction k generalizing p θ with
  | zero => simpa [iterDouble] using ⟨hs, hc⟩
  | succ k ih =>
    have hd := doubleStep_mem hs hc
    have h := ih (doubleStep p) (2 * θ) hd.1 hd.2
    have hpow : ((2 ^ (k + 1) : Nat) : ℝ) * θ = ((2 ^ k : Nat) : ℝ) * (2 * θ) := by
      push_cast [pow_succ]; ring
    simp only [iterDouble, forcePairIv_eq, Prod.mk.eta]
    rw [hpow]
    exact h

private lemma ivRat_mem (a b : Int) (hb : (0 : Int) < b) (r : ℝ) (hr : (a : ℝ) / (b : ℝ) = r) :
    (ivFromRat a b).mem r := hr ▸ ivFromRat_mem a b hb

lemma ivSinCosSmall_mem {th : Iv} {θ : ℝ} (hth : th.mem θ) (habs : |θ| ≤ 1 / 4) :
    (ivSinCosSmall th).1.mem (Real.sin θ) ∧ (ivSinCosSmall th).2.mem (Real.cos θ) := by
  have hSr : (0 : ℝ) < Sr := Sr_pos
  have h1 : Iv.mem (S, S) (1 : ℝ) := by
    have hdiv : (S : ℝ) / Sr = 1 := div_self hSr.ne'
    exact ⟨hdiv.le, hdiv.ge⟩
  have hth2 := ivSq_mem hth
  have hs0 : Iv.mem (ivMul th (ivSub (S, S) (ivMul (ivSq th) (ivSub (ivFromRat 1 6)
      (ivMul (ivSq th) (ivSub (ivFromRat 1 120) (ivMul (ivSq th) (ivSub (ivFromRat 1 5040)
      (ivMul (ivSq th) (ivSub (ivFromRat 1 362880) (ivMulIntDiv (ivSq th) 1 39916800))))))))))) (sinPoly11 θ) := by
    unfold sinPoly11
    refine ivMul_mem hth (ivSub_mem h1 (ivMul_mem hth2 (ivSub_mem (ivRat_mem 1 6 (by decide) _ (by norm_num))
      (ivMul_mem hth2 (ivSub_mem (ivRat_mem 1 120 (by decide) _ (by norm_num))
      (ivMul_mem hth2 (ivSub_mem (ivRat_mem 1 5040 (by decide) _ (by norm_num))
      (ivMul_mem hth2 (ivSub_mem (ivRat_mem 1 362880 (by decide) _ (by norm_num))
      (by simpa using ivMulIntDiv_mem hth2 1 39916800 (by decide)))))))))))
  have hc0 : Iv.mem (ivSub (S, S) (ivMul (ivSq th) (ivSub (ivFromRat 1 2)
      (ivMul (ivSq th) (ivSub (ivFromRat 1 24) (ivMul (ivSq th) (ivSub (ivFromRat 1 720)
      (ivMul (ivSq th) (ivSub (ivFromRat 1 40320) (ivMul (ivSq th) (ivSub (ivFromRat 1 3628800)
      (ivMulIntDiv (ivSq th) 1 479001600)))))))))))) (cosPoly12 θ) := by
    unfold cosPoly12
    refine ivSub_mem h1 (ivMul_mem hth2 (ivSub_mem (ivRat_mem 1 2 (by decide) _ (by norm_num))
      (ivMul_mem hth2 (ivSub_mem (ivRat_mem 1 24 (by decide) _ (by norm_num))
      (ivMul_mem hth2 (ivSub_mem (ivRat_mem 1 720 (by decide) _ (by norm_num))
      (ivMul_mem hth2 (ivSub_mem (ivRat_mem 1 40320 (by decide) _ (by norm_num))
      (ivMul_mem hth2 (ivSub_mem (ivRat_mem 1 3628800 (by decide) _ (by norm_num))
      (by simpa using ivMulIntDiv_mem hth2 1 479001600 (by decide))))))))))))
  have hs_err := abs_le.mp (sin_abs_sub_poly11_le θ habs)
  have hc_err := abs_le.mp (cos_abs_sub_poly12_le θ habs)
  constructor
  · constructor
    · simp only [ivSinCosSmall, forceIv_eq, cInv6_eq, cInv120_eq, cInv5040_eq, cInv362880_eq,
        Int.cast_sub, Int.cast_one, sub_div]
      linarith [hs0.1, hs_err.1]
    · simp only [ivSinCosSmall, forceIv_eq, cInv6_eq, cInv120_eq, cInv5040_eq, cInv362880_eq,
        Int.cast_add, Int.cast_one, add_div]
      linarith [hs0.2, hs_err.2]
  · constructor
    · simp only [ivSinCosSmall, forceIv_eq, cInv2_eq, cInv24_eq, cInv720_eq, cInv40320_eq, cInv3628800_eq,
        Int.cast_sub, Int.cast_one, sub_div]
      linarith [hc0.1, hc_err.1]
    · simp only [ivSinCosSmall, forceIv_eq, cInv2_eq, cInv24_eq, cInv720_eq, cInv40320_eq, cInv3628800_eq,
        Int.cast_add, Int.cast_one, add_div]
      linarith [hc0.2, hc_err.2]

private lemma findShift_spec (ar fuel k : Nat) (hbound : 4 * ar ≤ S_nat * (2 ^ (k + fuel))) :
    4 * ar ≤ S_nat * (2 ^ (findShift ar fuel k)) := by
  induction fuel generalizing k with
  | zero => simpa [findShift] using hbound
  | succ fuel ih =>
    unfold findShift
    split_ifs with h
    · exact h
    · apply ih (k + 1)
      have heq : k + 1 + fuel = k + (fuel + 1) := by omega
      rwa [heq]

/-- Master soundness theorem for `ivSinCos`: works for any `|rScaled| ≤ 2^80` (`|r| ≤ 2^30`). -/
theorem ivSinCos_mem (rScaled : Int) (hr : 4 * rScaled.natAbs ≤ S_nat * 2 ^ 32) :
    (ivSinCos rScaled).1.mem (Real.sin ((rScaled : ℝ) / Sr)) ∧
    (ivSinCos rScaled).2.mem (Real.cos ((rScaled : ℝ) / Sr)) := by
  set k := findShift rScaled.natAbs 32 0
  have hk : 4 * rScaled.natAbs ≤ S_nat * 2 ^ k := findShift_spec rScaled.natAbs 32 0 (by simpa using hr)
  set d : Int := ((2 ^ k : Nat) : Int)
  have hd : (0 : Int) < d := by positivity
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  set θ : ℝ := ((rScaled : ℝ) / Sr) / (d : ℝ)
  have hth_mem : Iv.mem (fdiv rScaled d, cdiv rScaled d) θ := by
    have hSr : (0 : ℝ) < Sr := Sr_pos
    constructor
    · have hf := fdiv_le_div rScaled d hd
      calc ((fdiv rScaled d : Int) : ℝ) / Sr ≤ ((rScaled : ℝ) / (d : ℝ)) / Sr := by gcongr
        _ = θ := by unfold θ; ring
    · have hc := div_le_cdiv rScaled d hd
      calc θ = ((rScaled : ℝ) / (d : ℝ)) / Sr := by unfold θ; ring
        _ ≤ ((cdiv rScaled d : Int) : ℝ) / Sr := by gcongr
  have habs : |θ| ≤ 1 / 4 := by
    have hSr : (0 : ℝ) < Sr := Sr_pos
    have h1 : |(rScaled : ℝ)| = (rScaled.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
    have h2 : (4 : ℝ) * (rScaled.natAbs : ℝ) ≤ Sr * (d : ℝ) := by
      have hkR : ((4 * rScaled.natAbs : Nat) : ℝ) ≤ ((S_nat * 2 ^ k : Nat) : ℝ) := by exact_mod_cast hk
      simpa [Sr, S, d, Nat.cast_mul, Nat.cast_pow] using hkR
    unfold θ
    rw [abs_div, abs_div, abs_of_pos hSr, abs_of_pos hdR, h1, div_div, div_le_iff₀ (mul_pos hSr hdR)]
    linarith
  have hsmall := ivSinCosSmall_mem hth_mem habs
  have hiter := iterDouble_mem k _ θ hsmall.1 hsmall.2
  have harg : ((2 ^ k : Nat) : ℝ) * θ = (rScaled : ℝ) / Sr := by
    have hdcast : ((2 ^ k : Nat) : ℝ) = (d : ℝ) := by simp [d]
    rw [hdcast]; unfold θ; field_simp [hdR.ne']
  rw [harg] at hiter
  simpa only [ivSinCos, forceInt_eq] using hiter

end Erdos36
