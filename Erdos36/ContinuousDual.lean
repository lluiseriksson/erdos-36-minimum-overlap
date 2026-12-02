import Erdos36.CertCore
import Erdos36.FourierOverlap
import Erdos36.ConcaveSecant
import Mathlib.Tactic

/-!
# Continuous-Frequency Primal-Box Analytic Dual Theorem

Defines the continuous dual potentials `PsiM`, `PsiF`, their exact closed-form antiderivatives
`FM`, `FF`, their second-derivative bounds `L2M`, `L2F`, and proves the **Continuous-Frequency
Primal-Box Analytic Dual Inequality**:
  `-RHSR c - ∫ t in (-1)..1, max 0 (PsiF c t) ≤ Ω * ∫ x in (-2)..2, max 0 (PsiM c x)`
for every valid continuous profile `f` with `overlap f ≤ Ω` and `E(M_f) ∈ [h1, h2]`.
-/

namespace Erdos36

open MeasureTheory Set

noncomputable def freqDr : ℝ := (FREQ_D : ℝ)
noncomputable def wDr : ℝ := (W_D : ℝ)

lemma freqDr_pos : (0 : ℝ) < freqDr := by unfold freqDr FREQ_D; norm_num
lemma wDr_pos : (0 : ℝ) < wDr := by unfold wDr W_D; norm_num

noncomputable def CertData.h1 (c : CertData) : ℝ := (c.h1Num : ℝ) / (c.hDen : ℝ)
noncomputable def CertData.h2 (c : CertData) : ℝ := (c.h2Num : ℝ) / (c.hDen : ℝ)
noncomputable def CertData.alphaR (c : CertData) : ℝ := (c.alpha : ℝ) / wDr
noncomputable def CertData.gloR (c : CertData) : ℝ := (c.glo : ℝ) / wDr
noncomputable def CertData.ghiR (c : CertData) : ℝ := (c.ghi : ℝ) / wDr
noncomputable def CertData.betaR (c : CertData) : ℝ := (c.beta : ℝ) / wDr
noncomputable def CertData.c0R (c : CertData) : ℝ := (c.c0 : ℝ) / wDr
noncomputable def CertData.d0R (c : CertData) : ℝ := (c.d0 : ℝ) / wDr
noncomputable def CertData.linMR (c : CertData) : ℝ :=
  -(1 / 2 : ℝ) * c.alphaR * (c.h1 + c.h2) + c.betaR + c.ghiR - c.gloR

noncomputable def CosTerm.xiR (k : CosTerm) : ℝ := (k.xi : ℝ) / freqDr
noncomputable def CosTerm.lamR (k : CosTerm) : ℝ := (k.lam : ℝ) / wDr
noncomputable def CosTerm.pR (k : CosTerm) : ℝ := (k.p : ℝ) / wDr
noncomputable def CosTerm.qR (k : CosTerm) : ℝ := (k.q : ℝ) / wDr
noncomputable def CosTerm.sincR (k : CosTerm) : ℝ := 2 * Real.sin k.xiR / k.xiR
noncomputable def CosTerm.aCosF (k : CosTerm) : ℝ := k.lamR * (2 * k.pR - k.sincR)
noncomputable def CosTerm.aSinF (k : CosTerm) : ℝ := 2 * k.lamR * k.qR

noncomputable def SinTerm.etR (j : SinTerm) : ℝ := (j.et : ℝ) / freqDr
noncomputable def SinTerm.muR (j : SinTerm) : ℝ := (j.mu : ℝ) / wDr
noncomputable def SinTerm.sincR (j : SinTerm) : ℝ := 2 * Real.sin j.etR / j.etR
noncomputable def SinTerm.aSinF (j : SinTerm) : ℝ := j.muR * j.sincR

/-- Dual test function `Φ_M(x)` on `[-2, 2]`. -/
noncomputable def PhiM (c : CertData) (x : ℝ) : ℝ :=
  (c.cosTerms.map fun k => k.lamR * Real.cos (k.xiR * x)).sum +
  (c.sinTerms.map fun j => j.muR * Real.sin (j.etR * x)).sum +
  c.alphaR * x ^ 2 + c.linMR * x + c.d0R

/-- Negated dual potential `Ψ_M(x) = -Φ_M(x)`. -/
noncomputable def PsiM (c : CertData) (x : ℝ) : ℝ := -PhiM c x

/-- Exact antiderivative `F_M(x)` of `Ψ_M(x)`. -/
noncomputable def FM (c : CertData) (x : ℝ) : ℝ :=
  -((c.cosTerms.map fun k => (k.lamR / k.xiR) * Real.sin (k.xiR * x)).sum -
    (c.sinTerms.map fun j => (j.muR / j.etR) * Real.cos (j.etR * x)).sum +
    c.alphaR * x ^ 3 / 3 + c.linMR * x ^ 2 / 2 + c.d0R * x)

/-- First and second derivatives of `Ψ_M`. -/
noncomputable def PsiM' (c : CertData) (x : ℝ) : ℝ :=
  -((c.cosTerms.map fun k => -(k.lamR * k.xiR) * Real.sin (k.xiR * x)).sum +
    (c.sinTerms.map fun j => (j.muR * j.etR) * Real.cos (j.etR * x)).sum +
    2 * c.alphaR * x + c.linMR)

noncomputable def PsiM'' (c : CertData) (x : ℝ) : ℝ :=
  -((c.cosTerms.map fun k => -(k.lamR * k.xiR ^ 2) * Real.cos (k.xiR * x)).sum +
    (c.sinTerms.map fun j => -(j.muR * j.etR ^ 2) * Real.sin (j.etR * x)).sum +
    2 * c.alphaR)

/-- Dual test function `Φ_f(t)` on `[-1, 1]`. -/
noncomputable def PhiF (c : CertData) (t : ℝ) : ℝ :=
  (c.cosTerms.map fun k => k.aCosF * Real.cos (k.xiR * t) + k.aSinF * Real.sin (k.xiR * t)).sum +
  (c.sinTerms.map fun j => j.aSinF * Real.sin (j.etR * t)).sum +
  2 * c.betaR * t + c.c0R

/-- Negated dual potential `Ψ_f(t) = -Φ_f(t)`. -/
noncomputable def PsiF (c : CertData) (t : ℝ) : ℝ := -PhiF c t

/-- Exact antiderivative `F_f(t)` of `Ψ_f(t)`. -/
noncomputable def FF (c : CertData) (t : ℝ) : ℝ :=
  -((c.cosTerms.map fun k => (k.aCosF / k.xiR) * Real.sin (k.xiR * t) -
                             (k.aSinF / k.xiR) * Real.cos (k.xiR * t)).sum -
    (c.sinTerms.map fun j => (j.aSinF / j.etR) * Real.cos (j.etR * t)).sum +
    c.betaR * t ^ 2 + c.c0R * t)

noncomputable def PsiF' (c : CertData) (t : ℝ) : ℝ :=
  -((c.cosTerms.map fun k => -(k.aCosF * k.xiR) * Real.sin (k.xiR * t) +
                             (k.aSinF * k.xiR) * Real.cos (k.xiR * t)).sum +
    (c.sinTerms.map fun j => (j.aSinF * j.etR) * Real.cos (j.etR * t)).sum +
    2 * c.betaR)

noncomputable def PsiF'' (c : CertData) (t : ℝ) : ℝ :=
  -((c.cosTerms.map fun k => -(k.aCosF * k.xiR ^ 2) * Real.cos (k.xiR * t) -
                             (k.aSinF * k.xiR ^ 2) * Real.sin (k.xiR * t)).sum +
    (c.sinTerms.map fun j => -(j.aSinF * j.etR ^ 2) * Real.sin (j.etR * t)).sum)

/-- Exact rational right-hand side `RHS(c)` of the dual inequality. -/
noncomputable def RHSR (c : CertData) : ℝ :=
  (c.cosTerms.map fun k => k.lamR * (k.pR ^ 2 + k.qR ^ 2)).sum +
  c.alphaR * (2 / 3 - c.h1 * c.h2 / 2) +
  c.ghiR * c.h2 - c.gloR * c.h1 + c.c0R + c.d0R

/-- Global second-derivative bounds `L2M`, `L2F`. -/
noncomputable def L2MR (c : CertData) : ℝ :=
  (c.cosTerms.map fun k => |k.lamR| * k.xiR ^ 2).sum +
  (c.sinTerms.map fun j => |j.muR| * j.etR ^ 2).sum +
  2 * |c.alphaR|

noncomputable def L2FR (c : CertData) : ℝ :=
  (c.cosTerms.map fun k => (|k.aCosF| + |k.aSinF|) * k.xiR ^ 2).sum +
  (c.sinTerms.map fun j => |j.aSinF| * j.etR ^ 2).sum

/-! ### Helper Lemmas for `List.map ... |>.sum` Derivatives and Integrals -/

private lemma hasDerivAt_list_sum {α : Type*} (l : List α) (g : α → ℝ → ℝ) (g' : α → ℝ) (x : ℝ)
    (h : ∀ a ∈ l, HasDerivAt (g a) (g' a) x) :
    HasDerivAt (fun t => (l.map fun a => g a t).sum) ((l.map g').sum) x := by
  induction l with
  | nil => simpa using hasDerivAt_const x (0 : ℝ)
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h a (by simp)).add (ih fun b hb => h b (by simp [hb]))

private lemma continuous_list_sum {α : Type*} (l : List α) (g : α → ℝ → ℝ)
    (h : ∀ a ∈ l, Continuous (g a)) :
    Continuous (fun t => (l.map fun a => g a t).sum) := by
  induction l with
  | nil => simpa using continuous_const
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h a (by simp)).add (ih fun b hb => h b (by simp [hb]))

private lemma integral_list_sum_mul {α : Type*} (l : List α) (g : α → ℝ → ℝ) (w : ℝ → ℝ)
    {a b : ℝ} (hw : IntervalIntegrable w volume a b)
    (hg : ∀ e ∈ l, Continuous (g e)) :
    ∫ x in a..b, (l.map fun e => g e x).sum * w x =
    (l.map fun e => ∫ x in a..b, g e x * w x).sum := by
  induction l with
  | nil => simp
  | cons e tl ih =>
    simp only [List.map_cons, List.sum_cons, add_mul]
    have h1 : IntervalIntegrable (fun x => g e x * w x) volume a b :=
      hw.continuousOn_mul (hg e (by simp)).continuousOn
    have h2 : IntervalIntegrable (fun x => (tl.map fun e' => g e' x).sum * w x) volume a b :=
      hw.continuousOn_mul (continuous_list_sum tl g (fun b hb => hg b (by simp [hb]))).continuousOn
    rw [intervalIntegral.integral_add h1 h2, ih (fun b hb => hg b (by simp [hb]))]

private lemma abs_list_sum_le {α : Type*} (l : List α) (g b : α → ℝ)
    (h : ∀ a ∈ l, |g a| ≤ b a) :
    |(l.map g).sum| ≤ (l.map b).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons]
    calc |g a + (tl.map g).sum| ≤ |g a| + |(tl.map g).sum| := abs_add_le _ _
      _ ≤ b a + (tl.map b).sum := add_le_add (h a (by simp)) (ih fun c hc => h c (by simp [hc]))

private lemma hd_cos_mul (ξ x : ℝ) :
    HasDerivAt (fun t => Real.cos (ξ * t)) (-ξ * Real.sin (ξ * x)) x := by
  have h1 : HasDerivAt (fun t : ℝ => ξ * t) ξ x := by simpa using (hasDerivAt_id x).const_mul ξ
  have h2 := (Real.hasDerivAt_cos (ξ * x)).comp x h1
  have heq : -Real.sin (ξ * x) * ξ = -ξ * Real.sin (ξ * x) := by ring
  rwa [heq] at h2

private lemma hd_sin_mul (ξ x : ℝ) :
    HasDerivAt (fun t => Real.sin (ξ * t)) (ξ * Real.cos (ξ * x)) x := by
  have h1 : HasDerivAt (fun t : ℝ => ξ * t) ξ x := by simpa using (hasDerivAt_id x).const_mul ξ
  have h2 := (Real.hasDerivAt_sin (ξ * x)).comp x h1
  have heq : Real.cos (ξ * x) * ξ = ξ * Real.cos (ξ * x) := by ring
  rwa [heq] at h2

/-! ### Exact Derivatives and `L2` Bounds for `PsiM` and `PsiF` -/

lemma hasDerivAt_FM (c : CertData) (hc : c.validSigns) (x : ℝ) :
    HasDerivAt (FM c) (PsiM c x) x := by
  unfold FM PsiM PhiM
  apply HasDerivAt.neg
  have hcos : HasDerivAt (fun t => (c.cosTerms.map fun k => (k.lamR / k.xiR) * Real.sin (k.xiR * t)).sum)
      ((c.cosTerms.map fun k => k.lamR * Real.cos (k.xiR * x)).sum) x :=
    hasDerivAt_list_sum c.cosTerms (fun k t => (k.lamR / k.xiR) * Real.sin (k.xiR * t))
      (fun k => k.lamR * Real.cos (k.xiR * x)) x fun k hk => by
      have hxi : k.xiR ≠ 0 := by
        unfold CosTerm.xiR
        have hpos : (0 : ℝ) < (k.xi : ℝ) := by exact_mod_cast (hc.2.2.2.2.1 k hk).1
        exact div_ne_zero hpos.ne' freqDr_pos.ne'
      have h := (hd_sin_mul k.xiR x).const_mul (k.lamR / k.xiR)
      have heq : k.lamR / k.xiR * (k.xiR * Real.cos (k.xiR * x)) = k.lamR * Real.cos (k.xiR * x) := by
        field_simp [hxi]
      rwa [heq] at h
  have hsin : HasDerivAt (fun t => (c.sinTerms.map fun j => (j.muR / j.etR) * Real.cos (j.etR * t)).sum)
      ((c.sinTerms.map fun j => -(j.muR * Real.sin (j.etR * x))).sum) x :=
    hasDerivAt_list_sum c.sinTerms (fun j t => (j.muR / j.etR) * Real.cos (j.etR * t))
      (fun j => -(j.muR * Real.sin (j.etR * x))) x fun j hj => by
      have het : j.etR ≠ 0 := by
        unfold SinTerm.etR
        have hpos : (0 : ℝ) < (j.et : ℝ) := by exact_mod_cast hc.2.2.2.2.2 j hj
        exact div_ne_zero hpos.ne' freqDr_pos.ne'
      have h := (hd_cos_mul j.etR x).const_mul (j.muR / j.etR)
      have heq : j.muR / j.etR * (-j.etR * Real.sin (j.etR * x)) = -(j.muR * Real.sin (j.etR * x)) := by
        field_simp [het]
      rwa [heq] at h
  have hpoly1 : HasDerivAt (fun t => c.alphaR * t ^ 3 / 3) (c.alphaR * x ^ 2) x := by
    have h := ((hasDerivAt_pow 3 x).const_mul c.alphaR).div_const 3
    have heq : c.alphaR * (((3 : ℕ) : ℝ) * x ^ (3 - 1)) / 3 = c.alphaR * x ^ 2 := by norm_num; ring
    rwa [heq] at h
  have hpoly2 : HasDerivAt (fun t => c.linMR * t ^ 2 / 2) (c.linMR * x) x := by
    have h := ((hasDerivAt_pow 2 x).const_mul c.linMR).div_const 2
    have heq : c.linMR * (((2 : ℕ) : ℝ) * x ^ (2 - 1)) / 2 = c.linMR * x := by norm_num; ring
    rwa [heq] at h
  have hpoly3 : HasDerivAt (fun t => c.d0R * t) c.d0R x := by
    simpa using (hasDerivAt_id x).const_mul c.d0R
  have hcomb := (((hcos.sub hsin).add hpoly1).add hpoly2).add hpoly3
  have hneg_sum : -((c.sinTerms.map fun j => -(j.muR * Real.sin (j.etR * x))).sum) =
      (c.sinTerms.map fun j => j.muR * Real.sin (j.etR * x)).sum := by
    induction c.sinTerms with
    | nil => simp
    | cons a tl ih => simp only [List.map_cons, List.sum_cons]; linarith
  have heq : (c.cosTerms.map fun k => k.lamR * Real.cos (k.xiR * x)).sum -
      (c.sinTerms.map fun j => -(j.muR * Real.sin (j.etR * x))).sum +
      c.alphaR * x ^ 2 + c.linMR * x + c.d0R =
      (c.cosTerms.map fun k => k.lamR * Real.cos (k.xiR * x)).sum +
      (c.sinTerms.map fun j => j.muR * Real.sin (j.etR * x)).sum +
      c.alphaR * x ^ 2 + c.linMR * x + c.d0R := by linarith
  rwa [heq] at hcomb

lemma hasDerivAt_PsiM (c : CertData) (x : ℝ) : HasDerivAt (PsiM c) (PsiM' c x) x := by
  unfold PsiM PhiM PsiM'
  apply HasDerivAt.neg
  have hcos : HasDerivAt (fun t => (c.cosTerms.map fun k => k.lamR * Real.cos (k.xiR * t)).sum)
      ((c.cosTerms.map fun k => -(k.lamR * k.xiR) * Real.sin (k.xiR * x)).sum) x :=
    hasDerivAt_list_sum c.cosTerms (fun k t => k.lamR * Real.cos (k.xiR * t))
      (fun k => -(k.lamR * k.xiR) * Real.sin (k.xiR * x)) x fun k _ => by
      have h := (hd_cos_mul k.xiR x).const_mul k.lamR
      have heq : k.lamR * (-k.xiR * Real.sin (k.xiR * x)) = -(k.lamR * k.xiR) * Real.sin (k.xiR * x) := by ring
      rwa [heq] at h
  have hsin : HasDerivAt (fun t => (c.sinTerms.map fun j => j.muR * Real.sin (j.etR * t)).sum)
      ((c.sinTerms.map fun j => (j.muR * j.etR) * Real.cos (j.etR * x)).sum) x :=
    hasDerivAt_list_sum c.sinTerms (fun j t => j.muR * Real.sin (j.etR * t))
      (fun j => (j.muR * j.etR) * Real.cos (j.etR * x)) x fun j _ => by
      have h := (hd_sin_mul j.etR x).const_mul j.muR
      have heq : j.muR * (j.etR * Real.cos (j.etR * x)) = (j.muR * j.etR) * Real.cos (j.etR * x) := by ring
      rwa [heq] at h
  have hq : HasDerivAt (fun t => c.alphaR * t ^ 2) (2 * c.alphaR * x) x := by
    have h := (hasDerivAt_pow 2 x).const_mul c.alphaR
    have heq : c.alphaR * (((2 : ℕ) : ℝ) * x ^ (2 - 1)) = 2 * c.alphaR * x := by norm_num; ring
    rwa [heq] at h
  have hl : HasDerivAt (fun t => c.linMR * t) c.linMR x := by
    simpa using (hasDerivAt_id x).const_mul c.linMR
  exact ((((hcos.add hsin).add hq).add hl).add_const c.d0R)

lemma hasDerivAt_PsiM' (c : CertData) (x : ℝ) : HasDerivAt (PsiM' c) (PsiM'' c x) x := by
  unfold PsiM' PsiM''
  apply HasDerivAt.neg
  have hcos : HasDerivAt (fun t => (c.cosTerms.map fun k => -(k.lamR * k.xiR) * Real.sin (k.xiR * t)).sum)
      ((c.cosTerms.map fun k => -(k.lamR * k.xiR ^ 2) * Real.cos (k.xiR * x)).sum) x :=
    hasDerivAt_list_sum c.cosTerms (fun k t => -(k.lamR * k.xiR) * Real.sin (k.xiR * t))
      (fun k => -(k.lamR * k.xiR ^ 2) * Real.cos (k.xiR * x)) x fun k _ => by
      have h := (hd_sin_mul k.xiR x).const_mul (-(k.lamR * k.xiR))
      have heq : -(k.lamR * k.xiR) * (k.xiR * Real.cos (k.xiR * x)) = -(k.lamR * k.xiR ^ 2) * Real.cos (k.xiR * x) := by ring
      rwa [heq] at h
  have hsin : HasDerivAt (fun t => (c.sinTerms.map fun j => (j.muR * j.etR) * Real.cos (j.etR * t)).sum)
      ((c.sinTerms.map fun j => -(j.muR * j.etR ^ 2) * Real.sin (j.etR * x)).sum) x :=
    hasDerivAt_list_sum c.sinTerms (fun j t => (j.muR * j.etR) * Real.cos (j.etR * t))
      (fun j => -(j.muR * j.etR ^ 2) * Real.sin (j.etR * x)) x fun j _ => by
      have h := (hd_cos_mul j.etR x).const_mul (j.muR * j.etR)
      have heq : (j.muR * j.etR) * (-j.etR * Real.sin (j.etR * x)) = -(j.muR * j.etR ^ 2) * Real.sin (j.etR * x) := by ring
      rwa [heq] at h
  have hl : HasDerivAt (fun t => 2 * c.alphaR * t) (2 * c.alphaR) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * c.alphaR)
  exact (((hcos.add hsin).add hl).add_const c.linMR)

lemma abs_PsiM''_le (c : CertData) (x : ℝ) : |PsiM'' c x| ≤ L2MR c := by
  unfold PsiM'' L2MR
  rw [abs_neg]
  calc |(c.cosTerms.map fun k => -(k.lamR * k.xiR ^ 2) * Real.cos (k.xiR * x)).sum +
        (c.sinTerms.map fun j => -(j.muR * j.etR ^ 2) * Real.sin (j.etR * x)).sum + 2 * c.alphaR|
      ≤ |(c.cosTerms.map fun k => -(k.lamR * k.xiR ^ 2) * Real.cos (k.xiR * x)).sum +
         (c.sinTerms.map fun j => -(j.muR * j.etR ^ 2) * Real.sin (j.etR * x)).sum| + |2 * c.alphaR| := abs_add_le _ _
    _ ≤ |(c.cosTerms.map fun k => -(k.lamR * k.xiR ^ 2) * Real.cos (k.xiR * x)).sum| +
        |(c.sinTerms.map fun j => -(j.muR * j.etR ^ 2) * Real.sin (j.etR * x)).sum| + 2 * |c.alphaR| := by
        have h2 : |2 * c.alphaR| = 2 * |c.alphaR| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [abs_add_le ((c.cosTerms.map fun k => -(k.lamR * k.xiR ^ 2) * Real.cos (k.xiR * x)).sum)
                             ((c.sinTerms.map fun j => -(j.muR * j.etR ^ 2) * Real.sin (j.etR * x)).sum)]
    _ ≤ (c.cosTerms.map fun k => |k.lamR| * k.xiR ^ 2).sum +
        (c.sinTerms.map fun j => |j.muR| * j.etR ^ 2).sum + 2 * |c.alphaR| := by
        gcongr
        · apply abs_list_sum_le; intro k _
          rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg k.xiR)]
          exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (sq_nonneg _)) (Real.abs_cos_le_one _)
        · apply abs_list_sum_le; intro j _
          rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg j.etR)]
          exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (sq_nonneg _)) (Real.abs_sin_le_one _)

lemma hasDerivAt_FF (c : CertData) (hc : c.validSigns) (t : ℝ) :
    HasDerivAt (FF c) (PsiF c t) t := by
  unfold FF PsiF PhiF
  apply HasDerivAt.neg
  have hcos : HasDerivAt (fun y => (c.cosTerms.map fun k =>
      (k.aCosF / k.xiR) * Real.sin (k.xiR * y) - (k.aSinF / k.xiR) * Real.cos (k.xiR * y)).sum)
      ((c.cosTerms.map fun k => k.aCosF * Real.cos (k.xiR * t) + k.aSinF * Real.sin (k.xiR * t)).sum) t :=
    hasDerivAt_list_sum c.cosTerms
      (fun k y => (k.aCosF / k.xiR) * Real.sin (k.xiR * y) - (k.aSinF / k.xiR) * Real.cos (k.xiR * y))
      (fun k => k.aCosF * Real.cos (k.xiR * t) + k.aSinF * Real.sin (k.xiR * t)) t fun k hk => by
      have hxi : k.xiR ≠ 0 := by
        unfold CosTerm.xiR
        have hpos : (0 : ℝ) < (k.xi : ℝ) := by exact_mod_cast (hc.2.2.2.2.1 k hk).1
        exact div_ne_zero hpos.ne' freqDr_pos.ne'
      have h1 := (hd_sin_mul k.xiR t).const_mul (k.aCosF / k.xiR)
      have h2 := (hd_cos_mul k.xiR t).const_mul (k.aSinF / k.xiR)
      have hsub := h1.sub h2
      have heq : k.aCosF / k.xiR * (k.xiR * Real.cos (k.xiR * t)) -
          k.aSinF / k.xiR * (-k.xiR * Real.sin (k.xiR * t)) =
          k.aCosF * Real.cos (k.xiR * t) + k.aSinF * Real.sin (k.xiR * t) := by
        field_simp [hxi]; ring
      rwa [heq] at hsub
  have hsin : HasDerivAt (fun y => (c.sinTerms.map fun j => (j.aSinF / j.etR) * Real.cos (j.etR * y)).sum)
      ((c.sinTerms.map fun j => -(j.aSinF * Real.sin (j.etR * t))).sum) t :=
    hasDerivAt_list_sum c.sinTerms
      (fun j y => (j.aSinF / j.etR) * Real.cos (j.etR * y))
      (fun j => -(j.aSinF * Real.sin (j.etR * t))) t fun j hj => by
      have het : j.etR ≠ 0 := by
        unfold SinTerm.etR
        have hpos : (0 : ℝ) < (j.et : ℝ) := by exact_mod_cast hc.2.2.2.2.2 j hj
        exact div_ne_zero hpos.ne' freqDr_pos.ne'
      have h := (hd_cos_mul j.etR t).const_mul (j.aSinF / j.etR)
      have heq : j.aSinF / j.etR * (-j.etR * Real.sin (j.etR * t)) = -(j.aSinF * Real.sin (j.etR * t)) := by
        field_simp [het]
      rwa [heq] at h
  have hq : HasDerivAt (fun y => c.betaR * y ^ 2) (2 * c.betaR * t) t := by
    have h := (hasDerivAt_pow 2 t).const_mul c.betaR
    have heq : c.betaR * (((2 : ℕ) : ℝ) * t ^ (2 - 1)) = 2 * c.betaR * t := by norm_num; ring
    rwa [heq] at h
  have hl : HasDerivAt (fun y => c.c0R * y) c.c0R t := by
    simpa using (hasDerivAt_id t).const_mul c.c0R
  have hcomb := ((hcos.sub hsin).add hq).add hl
  have hneg_sum : -((c.sinTerms.map fun j => -(j.aSinF * Real.sin (j.etR * t))).sum) =
      (c.sinTerms.map fun j => j.aSinF * Real.sin (j.etR * t)).sum := by
    induction c.sinTerms with
    | nil => simp
    | cons a tl ih => simp only [List.map_cons, List.sum_cons]; linarith
  have heq : (c.cosTerms.map fun k => k.aCosF * Real.cos (k.xiR * t) + k.aSinF * Real.sin (k.xiR * t)).sum -
      (c.sinTerms.map fun j => -(j.aSinF * Real.sin (j.etR * t))).sum + 2 * c.betaR * t + c.c0R =
      (c.cosTerms.map fun k => k.aCosF * Real.cos (k.xiR * t) + k.aSinF * Real.sin (k.xiR * t)).sum +
      (c.sinTerms.map fun j => j.aSinF * Real.sin (j.etR * t)).sum + 2 * c.betaR * t + c.c0R := by linarith
  rwa [heq] at hcomb

lemma hasDerivAt_PsiF (c : CertData) (t : ℝ) : HasDerivAt (PsiF c) (PsiF' c t) t := by
  unfold PsiF PhiF PsiF'
  apply HasDerivAt.neg
  have hcos : HasDerivAt (fun y => (c.cosTerms.map fun k =>
      k.aCosF * Real.cos (k.xiR * y) + k.aSinF * Real.sin (k.xiR * y)).sum)
      ((c.cosTerms.map fun k => -(k.aCosF * k.xiR) * Real.sin (k.xiR * t) +
                                (k.aSinF * k.xiR) * Real.cos (k.xiR * t)).sum) t :=
    hasDerivAt_list_sum c.cosTerms
      (fun k y => k.aCosF * Real.cos (k.xiR * y) + k.aSinF * Real.sin (k.xiR * y))
      (fun k => -(k.aCosF * k.xiR) * Real.sin (k.xiR * t) + (k.aSinF * k.xiR) * Real.cos (k.xiR * t)) t fun k _ => by
      have h1 := (hd_cos_mul k.xiR t).const_mul k.aCosF
      have h2 := (hd_sin_mul k.xiR t).const_mul k.aSinF
      have h := h1.add h2
      have heq : k.aCosF * (-k.xiR * Real.sin (k.xiR * t)) + k.aSinF * (k.xiR * Real.cos (k.xiR * t)) =
          -(k.aCosF * k.xiR) * Real.sin (k.xiR * t) + (k.aSinF * k.xiR) * Real.cos (k.xiR * t) := by ring
      rwa [heq] at h
  have hsin : HasDerivAt (fun y => (c.sinTerms.map fun j => j.aSinF * Real.sin (j.etR * y)).sum)
      ((c.sinTerms.map fun j => (j.aSinF * j.etR) * Real.cos (j.etR * t)).sum) t :=
    hasDerivAt_list_sum c.sinTerms
      (fun j y => j.aSinF * Real.sin (j.etR * y))
      (fun j => (j.aSinF * j.etR) * Real.cos (j.etR * t)) t fun j _ => by
      have h := (hd_sin_mul j.etR t).const_mul j.aSinF
      have heq : j.aSinF * (j.etR * Real.cos (j.etR * t)) = (j.aSinF * j.etR) * Real.cos (j.etR * t) := by ring
      rwa [heq] at h
  have hl : HasDerivAt (fun y => 2 * c.betaR * y) (2 * c.betaR) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * c.betaR)
  exact (((hcos.add hsin).add hl).add_const c.c0R)

lemma hasDerivAt_PsiF' (c : CertData) (t : ℝ) : HasDerivAt (PsiF' c) (PsiF'' c t) t := by
  unfold PsiF' PsiF''
  apply HasDerivAt.neg
  have hcos : HasDerivAt (fun y => (c.cosTerms.map fun k =>
      -(k.aCosF * k.xiR) * Real.sin (k.xiR * y) + (k.aSinF * k.xiR) * Real.cos (k.xiR * y)).sum)
      ((c.cosTerms.map fun k => -(k.aCosF * k.xiR ^ 2) * Real.cos (k.xiR * t) -
                                (k.aSinF * k.xiR ^ 2) * Real.sin (k.xiR * t)).sum) t :=
    hasDerivAt_list_sum c.cosTerms
      (fun k y => -(k.aCosF * k.xiR) * Real.sin (k.xiR * y) + (k.aSinF * k.xiR) * Real.cos (k.xiR * y))
      (fun k => -(k.aCosF * k.xiR ^ 2) * Real.cos (k.xiR * t) - (k.aSinF * k.xiR ^ 2) * Real.sin (k.xiR * t)) t fun k _ => by
      have h1 := (hd_sin_mul k.xiR t).const_mul (-(k.aCosF * k.xiR))
      have h2 := (hd_cos_mul k.xiR t).const_mul (k.aSinF * k.xiR)
      have h := h1.add h2
      have heq : -(k.aCosF * k.xiR) * (k.xiR * Real.cos (k.xiR * t)) +
          (k.aSinF * k.xiR) * (-k.xiR * Real.sin (k.xiR * t)) =
          -(k.aCosF * k.xiR ^ 2) * Real.cos (k.xiR * t) - (k.aSinF * k.xiR ^ 2) * Real.sin (k.xiR * t) := by ring
      rwa [heq] at h
  have hsin : HasDerivAt (fun y => (c.sinTerms.map fun j => (j.aSinF * j.etR) * Real.cos (j.etR * y)).sum)
      ((c.sinTerms.map fun j => -(j.aSinF * j.etR ^ 2) * Real.sin (j.etR * t)).sum) t :=
    hasDerivAt_list_sum c.sinTerms
      (fun j y => (j.aSinF * j.etR) * Real.cos (j.etR * y))
      (fun j => -(j.aSinF * j.etR ^ 2) * Real.sin (j.etR * t)) t fun j _ => by
      have h := (hd_cos_mul j.etR t).const_mul (j.aSinF * j.etR)
      have heq : (j.aSinF * j.etR) * (-j.etR * Real.sin (j.etR * t)) = -(j.aSinF * j.etR ^ 2) * Real.sin (j.etR * t) := by ring
      rwa [heq] at h
  exact ((hcos.add hsin).add_const (2 * c.betaR))

lemma abs_PsiF''_le (c : CertData) (t : ℝ) : |PsiF'' c t| ≤ L2FR c := by
  unfold PsiF'' L2FR
  rw [abs_neg]
  calc |(c.cosTerms.map fun k => -(k.aCosF * k.xiR ^ 2) * Real.cos (k.xiR * t) -
          (k.aSinF * k.xiR ^ 2) * Real.sin (k.xiR * t)).sum +
        (c.sinTerms.map fun j => -(j.aSinF * j.etR ^ 2) * Real.sin (j.etR * t)).sum|
      ≤ |(c.cosTerms.map fun k => -(k.aCosF * k.xiR ^ 2) * Real.cos (k.xiR * t) -
          (k.aSinF * k.xiR ^ 2) * Real.sin (k.xiR * t)).sum| +
        |(c.sinTerms.map fun j => -(j.aSinF * j.etR ^ 2) * Real.sin (j.etR * t)).sum| := abs_add_le _ _
    _ ≤ (c.cosTerms.map fun k => (|k.aCosF| + |k.aSinF|) * k.xiR ^ 2).sum +
        (c.sinTerms.map fun j => |j.aSinF| * j.etR ^ 2).sum := by
        gcongr
        · apply abs_list_sum_le; intro k _
          have h1 : |-(k.aCosF * k.xiR ^ 2) * Real.cos (k.xiR * t)| ≤ |k.aCosF| * k.xiR ^ 2 := by
            rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg k.xiR)]
            exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (sq_nonneg _)) (Real.abs_cos_le_one _)
          have h2 : |(k.aSinF * k.xiR ^ 2) * Real.sin (k.xiR * t)| ≤ |k.aSinF| * k.xiR ^ 2 := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg k.xiR)]
            exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (sq_nonneg _)) (Real.abs_sin_le_one _)
          have h3 := abs_sub (-(k.aCosF * k.xiR ^ 2) * Real.cos (k.xiR * t))
                             ((k.aSinF * k.xiR ^ 2) * Real.sin (k.xiR * t))
          linarith
        · apply abs_list_sum_le; intro j _
          rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg j.etR)]
          exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (sq_nonneg _)) (Real.abs_sin_le_one _)

/-! ### The Master Continuous-Frequency Primal-Box Analytic Dual Theorem -/

/-- Exact pairing inequality: `∫_{-2}^2 Φ_M(x) M(x) dx + ∫_{-1}^1 Φ_f(t) f(t) dt ≤ RHS(c)`. -/
theorem dual_pairing_le_rhs (c : CertData) (hc : c.validSigns)
    {f : ℝ → ℝ} (hf : ValidProfile f)
    (hEM_lo : c.h1 ≤ ∫ x in (-2 : ℝ)..2, x * overlap f x)
    (hEM_hi : ∫ x in (-2 : ℝ)..2, x * overlap f x ≤ c.h2) :
    (∫ x in (-2 : ℝ)..2, PhiM c x * overlap f x) +
    (∫ t in (-1 : ℝ)..1, PhiF c t * f t) ≤ RHSR c := by
  have hM_int := overlap_intervalIntegrable hf
  have hf_int := valid_intervalIntegrable_f hf
  set EM := ∫ x in (-2 : ℝ)..2, x * overlap f x
  set Ef := ∫ t in (-1 : ℝ)..1, t * f t
  -- Expand ∫ PhiM * M:
  have hIntM : ∫ x in (-2 : ℝ)..2, PhiM c x * overlap f x =
      (c.cosTerms.map fun k => k.lamR * ∫ x in (-2 : ℝ)..2, Real.cos (k.xiR * x) * overlap f x).sum +
      (c.sinTerms.map fun j => j.muR * ∫ x in (-2 : ℝ)..2, Real.sin (j.etR * x) * overlap f x).sum +
      c.alphaR * (∫ x in (-2 : ℝ)..2, x ^ 2 * overlap f x) + c.linMR * EM + c.d0R := by
    unfold PhiM
    have hc1 : Continuous (fun x => (c.cosTerms.map fun k => k.lamR * Real.cos (k.xiR * x)).sum) :=
      continuous_list_sum _ _ fun k _ => continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    have hs1 : Continuous (fun x => (c.sinTerms.map fun j => j.muR * Real.sin (j.etR * x)).sum) :=
      continuous_list_sum _ _ fun j _ => continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
    have hq1 : Continuous (fun x : ℝ => c.alphaR * x ^ 2) := continuous_const.mul (continuous_pow 2)
    have hl1 : Continuous (fun x : ℝ => c.linMR * x) := continuous_const.mul continuous_id
    have heq : (fun x => ((c.cosTerms.map fun k => k.lamR * Real.cos (k.xiR * x)).sum +
        (c.sinTerms.map fun j => j.muR * Real.sin (j.etR * x)).sum +
        c.alphaR * x ^ 2 + c.linMR * x + c.d0R) * overlap f x) =
        fun x => (((c.cosTerms.map fun k => k.lamR * Real.cos (k.xiR * x)).sum * overlap f x +
        (c.sinTerms.map fun j => j.muR * Real.sin (j.etR * x)).sum * overlap f x) +
        c.alphaR * (x ^ 2 * overlap f x)) + c.linMR * (x * overlap f x) + c.d0R * overlap f x := by
      ext x; ring
    have hxM : IntervalIntegrable (fun x => x * overlap f x) volume (-2) 2 :=
      hM_int.continuousOn_mul (continuous_id : Continuous (fun x : ℝ => x)).continuousOn
    have hx2M : IntervalIntegrable (fun x => x ^ 2 * overlap f x) volume (-2) 2 :=
      hM_int.continuousOn_mul (continuous_pow 2).continuousOn
    rw [heq,
        intervalIntegral.integral_add
          ((((hM_int.continuousOn_mul hc1.continuousOn).add (hM_int.continuousOn_mul hs1.continuousOn)).add
            (hx2M.const_mul c.alphaR)).add (hxM.const_mul c.linMR))
          (hM_int.const_mul c.d0R),
        intervalIntegral.integral_add
          (((hM_int.continuousOn_mul hc1.continuousOn).add (hM_int.continuousOn_mul hs1.continuousOn)).add
            (hx2M.const_mul c.alphaR))
          (hxM.const_mul c.linMR),
        intervalIntegral.integral_add
          ((hM_int.continuousOn_mul hc1.continuousOn).add (hM_int.continuousOn_mul hs1.continuousOn))
          (hx2M.const_mul c.alphaR),
        intervalIntegral.integral_add
          (hM_int.continuousOn_mul hc1.continuousOn) (hM_int.continuousOn_mul hs1.continuousOn),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, overlap_mass hf, mul_one,
        integral_list_sum_mul c.cosTerms (fun k x => k.lamR * Real.cos (k.xiR * x)) (overlap f) hM_int
          (fun k _ => continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))),
        integral_list_sum_mul c.sinTerms (fun j x => j.muR * Real.sin (j.etR * x)) (overlap f) hM_int
          (fun j _ => continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))]
    congr 1; congr 1; congr 1; congr 1
    · congr 1; apply List.map_congr_left; intro k _
      have he : (fun x => k.lamR * Real.cos (k.xiR * x) * overlap f x) =
          fun x => k.lamR * (Real.cos (k.xiR * x) * overlap f x) := by ext x; ring
      rw [he, intervalIntegral.integral_const_mul]
    · congr 1; apply List.map_congr_left; intro j _
      have he : (fun x => j.muR * Real.sin (j.etR * x) * overlap f x) =
          fun x => j.muR * (Real.sin (j.etR * x) * overlap f x) := by ext x; ring
      rw [he, intervalIntegral.integral_const_mul]
  -- Expand ∫ PhiF * f:
  have hIntF : ∫ t in (-1 : ℝ)..1, PhiF c t * f t =
      (c.cosTerms.map fun k => k.aCosF * (∫ t in (-1 : ℝ)..1, Real.cos (k.xiR * t) * f t) +
                               k.aSinF * (∫ t in (-1 : ℝ)..1, Real.sin (k.xiR * t) * f t)).sum +
      (c.sinTerms.map fun j => j.aSinF * (∫ t in (-1 : ℝ)..1, Real.sin (j.etR * t) * f t)).sum +
      2 * c.betaR * Ef + c.c0R := by
    unfold PhiF
    have hc1 : Continuous (fun t => (c.cosTerms.map fun k => k.aCosF * Real.cos (k.xiR * t) + k.aSinF * Real.sin (k.xiR * t)).sum) :=
      continuous_list_sum _ _ fun k _ => (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).add
        (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
    have hs1 : Continuous (fun t => (c.sinTerms.map fun j => j.aSinF * Real.sin (j.etR * t)).sum) :=
      continuous_list_sum _ _ fun j _ => continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
    have heq : (fun t => ((c.cosTerms.map fun k => k.aCosF * Real.cos (k.xiR * t) + k.aSinF * Real.sin (k.xiR * t)).sum +
        (c.sinTerms.map fun j => j.aSinF * Real.sin (j.etR * t)).sum + 2 * c.betaR * t + c.c0R) * f t) =
        fun t => ((c.cosTerms.map fun k => k.aCosF * Real.cos (k.xiR * t) + k.aSinF * Real.sin (k.xiR * t)).sum * f t +
        (c.sinTerms.map fun j => j.aSinF * Real.sin (j.etR * t)).sum * f t) +
        (2 * c.betaR) * (t * f t) + c.c0R * f t := by ext t; ring
    have htf : IntervalIntegrable (fun t => t * f t) volume (-1) 1 :=
      hf_int.continuousOn_mul (continuous_id : Continuous (fun t : ℝ => t)).continuousOn
    rw [heq,
        intervalIntegral.integral_add
          (((hf_int.continuousOn_mul hc1.continuousOn).add (hf_int.continuousOn_mul hs1.continuousOn)).add
            (htf.const_mul (2 * c.betaR)))
          (hf_int.const_mul c.c0R),
        intervalIntegral.integral_add
          ((hf_int.continuousOn_mul hc1.continuousOn).add (hf_int.continuousOn_mul hs1.continuousOn))
          (htf.const_mul (2 * c.betaR)),
        intervalIntegral.integral_add
          (hf_int.continuousOn_mul hc1.continuousOn) (hf_int.continuousOn_mul hs1.continuousOn),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        hf.mass, mul_one,
        integral_list_sum_mul c.cosTerms (fun k t => k.aCosF * Real.cos (k.xiR * t) + k.aSinF * Real.sin (k.xiR * t)) f hf_int
          (fun k _ => (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).add
            (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))),
        integral_list_sum_mul c.sinTerms (fun j t => j.aSinF * Real.sin (j.etR * t)) f hf_int
          (fun j _ => continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))]
    congr 1; congr 1; congr 1
    · congr 1; apply List.map_congr_left; intro k _
      have he : (fun t => (k.aCosF * Real.cos (k.xiR * t) + k.aSinF * Real.sin (k.xiR * t)) * f t) =
          fun t => k.aCosF * (Real.cos (k.xiR * t) * f t) + k.aSinF * (Real.sin (k.xiR * t) * f t) := by ext t; ring
      have hcc : Continuous (fun t => Real.cos (k.xiR * t)) :=
        Real.continuous_cos.comp (continuous_const.mul continuous_id)
      have hss : Continuous (fun t => Real.sin (k.xiR * t)) :=
        Real.continuous_sin.comp (continuous_const.mul continuous_id)
      rw [he, intervalIntegral.integral_add
            ((hf_int.continuousOn_mul hcc.continuousOn).const_mul _)
            ((hf_int.continuousOn_mul hss.continuousOn).const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    · congr 1; apply List.map_congr_left; intro j _
      have he : (fun t => j.aSinF * Real.sin (j.etR * t) * f t) =
          fun t => j.aSinF * (Real.sin (j.etR * t) * f t) := by ext t; ring
      rw [he, intervalIntegral.integral_const_mul]
  -- Bound the cos-term sum via overlap_cos + tangent inequality:
  have hCosBound :
      (c.cosTerms.map fun k => k.lamR * ∫ x in (-2 : ℝ)..2, Real.cos (k.xiR * x) * overlap f x).sum +
      (c.cosTerms.map fun k => k.aCosF * (∫ t in (-1 : ℝ)..1, Real.cos (k.xiR * t) * f t) +
                               k.aSinF * (∫ t in (-1 : ℝ)..1, Real.sin (k.xiR * t) * f t)).sum ≤
      (c.cosTerms.map fun k => k.lamR * (k.pR ^ 2 + k.qR ^ 2)).sum := by
    have haux : ∀ l : List CosTerm, (∀ k ∈ l, 0 < k.xi ∧ 0 ≤ k.lam) →
        (l.map fun k => k.lamR * ∫ x in (-2 : ℝ)..2, Real.cos (k.xiR * x) * overlap f x).sum +
        (l.map fun k => k.aCosF * (∫ t in (-1 : ℝ)..1, Real.cos (k.xiR * t) * f t) +
                        k.aSinF * (∫ t in (-1 : ℝ)..1, Real.sin (k.xiR * t) * f t)).sum ≤
        (l.map fun k => k.lamR * (k.pR ^ 2 + k.qR ^ 2)).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons k tl ih =>
        simp only [List.map_cons, List.sum_cons]
        have hk := hl k (by simp)
        have hxi : k.xiR ≠ 0 := by
          unfold CosTerm.xiR
          exact div_ne_zero (by exact_mod_cast hk.1.ne') freqDr_pos.ne'
        have hlam : 0 ≤ k.lamR := div_nonneg (by exact_mod_cast hk.2) wDr_pos.le
        have hterm : k.lamR * (∫ x in (-2 : ℝ)..2, Real.cos (k.xiR * x) * overlap f x) +
            (k.aCosF * (∫ t in (-1 : ℝ)..1, Real.cos (k.xiR * t) * f t) +
             k.aSinF * (∫ t in (-1 : ℝ)..1, Real.sin (k.xiR * t) * f t)) ≤
            k.lamR * (k.pR ^ 2 + k.qR ^ 2) := by
          rw [overlap_cos hf hxi]
          unfold CosTerm.aCosF CosTerm.aSinF CosTerm.sincR
          set u := ∫ t in (-1 : ℝ)..1, Real.cos (k.xiR * t) * f t
          set v := ∫ t in (-1 : ℝ)..1, Real.sin (k.xiR * t) * f t
          have hsq : 0 ≤ (u - k.pR) ^ 2 + (v - k.qR) ^ 2 := by positivity
          nlinarith
        have htl := ih fun b hb => hl b (by simp [hb])
        linarith
    exact haux c.cosTerms hc.2.2.2.2.1
  -- Exact cancellation of sin-term sum via overlap_sin:
  have hSinZero :
      (c.sinTerms.map fun j => j.muR * ∫ x in (-2 : ℝ)..2, Real.sin (j.etR * x) * overlap f x).sum +
      (c.sinTerms.map fun j => j.aSinF * (∫ t in (-1 : ℝ)..1, Real.sin (j.etR * t) * f t)).sum = 0 := by
    have haux : ∀ l : List SinTerm, (∀ j ∈ l, 0 < j.et) →
        (l.map fun j => j.muR * ∫ x in (-2 : ℝ)..2, Real.sin (j.etR * x) * overlap f x).sum +
        (l.map fun j => j.aSinF * (∫ t in (-1 : ℝ)..1, Real.sin (j.etR * t) * f t)).sum = 0 := by
      intro l hl
      induction l with
      | nil => simp
      | cons j tl ih =>
        simp only [List.map_cons, List.sum_cons]
        have hj := hl j (by simp)
        have het : j.etR ≠ 0 := by
          unfold SinTerm.etR
          exact div_ne_zero (by exact_mod_cast hj.ne') freqDr_pos.ne'
        have hterm : j.muR * (∫ x in (-2 : ℝ)..2, Real.sin (j.etR * x) * overlap f x) +
            j.aSinF * (∫ t in (-1 : ℝ)..1, Real.sin (j.etR * t) * f t) = 0 := by
          rw [overlap_sin hf het]; unfold SinTerm.aSinF SinTerm.sincR; ring
        have htl := ih fun b hb => hl b (by simp [hb])
        linarith
    exact haux c.sinTerms hc.2.2.2.2.2
  -- Combine with second moment secant + EM box + EM = -2 Ef:
  have halpha : 0 ≤ c.alphaR := div_nonneg (by exact_mod_cast hc.2.1) wDr_pos.le
  have hglo : 0 ≤ c.gloR := div_nonneg (by exact_mod_cast hc.2.2.1) wDr_pos.le
  have hghi : 0 ≤ c.ghiR := div_nonneg (by exact_mod_cast hc.2.2.2.1) wDr_pos.le
  have hsec : EM ^ 2 - (c.h1 + c.h2) * EM + c.h1 * c.h2 ≤ 0 := by nlinarith
  have hm2 : ∫ x in (-2 : ℝ)..2, x ^ 2 * overlap f x = 2 / 3 + (1 / 2) * EM ^ 2 :=
    overlap_second_moment hf
  have hmean : EM = -2 * Ef := overlap_mean hf
  have hsec_mul : c.alphaR * (EM ^ 2 - (c.h1 + c.h2) * EM + c.h1 * c.h2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos halpha hsec
  have hglo_mul : c.gloR * (c.h1 - EM) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hglo (by linarith)
  have hghi_mul : c.ghiR * (EM - c.h2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hghi (by linarith)
  have hbeta_eq : c.betaR * (EM + 2 * Ef) = 0 := by rw [hmean]; ring
  rw [hIntM, hIntF, hm2]
  unfold RHSR CertData.linMR
  linarith

/-- Master Analytic Dual Lower Bound Theorem:
    `-RHSR c - ∫_{-1}^1 max 0 (Ψ_f t) dt ≤ Ω * ∫_{-2}^2 max 0 (Ψ_M x) dx`. -/
theorem continuous_dual_ineq (c : CertData) (hc : c.validSigns)
    {f : ℝ → ℝ} (hf : ValidProfile f) {Ω : ℝ}
    (hΩ : ∀ x ∈ Icc (-2 : ℝ) 2, overlap f x ≤ Ω)
    (hEM_lo : c.h1 ≤ ∫ x in (-2 : ℝ)..2, x * overlap f x)
    (hEM_hi : ∫ x in (-2 : ℝ)..2, x * overlap f x ≤ c.h2) :
    -RHSR c - (∫ t in (-1 : ℝ)..1, max 0 (PsiF c t)) ≤
    Ω * (∫ x in (-2 : ℝ)..2, max 0 (PsiM c x)) := by
  have hpair := dual_pairing_le_rhs c hc hf hEM_lo hEM_hi
  have hM_int := overlap_intervalIntegrable hf
  have hf_int := valid_intervalIntegrable_f hf
  have hcontM : Continuous (PsiM c) :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_PsiM c x).continuousAt
  have hcontF : Continuous (PsiF c) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_PsiF c t).continuousAt
  have hM_le : ∫ x in (-2 : ℝ)..2, PsiM c x * overlap f x ≤
      Ω * ∫ x in (-2 : ℝ)..2, max 0 (PsiM c x) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (by norm_num)
      (hM_int.continuousOn_mul hcontM.continuousOn)
      ((continuous_const.mul (continuous_const.sup hcontM)).intervalIntegrable _ _)
    intro x hx
    have h0 : 0 ≤ overlap f x := overlap_nonneg hf x
    have h1 : overlap f x ≤ Ω := hΩ x hx
    have hpos : 0 ≤ max (0 : ℝ) (PsiM c x) := le_max_left _ _
    calc PsiM c x * overlap f x ≤ max 0 (PsiM c x) * overlap f x :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) h0
      _ ≤ max 0 (PsiM c x) * Ω := mul_le_mul_of_nonneg_left h1 hpos
      _ = Ω * max 0 (PsiM c x) := mul_comm _ _
  have hF_le : ∫ t in (-1 : ℝ)..1, PsiF c t * f t ≤
      ∫ t in (-1 : ℝ)..1, max 0 (PsiF c t) := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      (hf_int.continuousOn_mul hcontF.continuousOn)
      ((continuous_const.sup hcontF).intervalIntegrable _ _)
    intro t _
    have h0 : 0 ≤ f t := hf.nonneg t
    have h1 : f t ≤ 1 := hf.le_one t
    calc PsiF c t * f t ≤ max 0 (PsiF c t) * f t :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) h0
      _ ≤ max 0 (PsiF c t) * 1 := mul_le_mul_of_nonneg_left h1 (le_max_left _ _)
      _ = max 0 (PsiF c t) := mul_one _
  have hnegM : ∫ x in (-2 : ℝ)..2, PsiM c x * overlap f x =
      -(∫ x in (-2 : ℝ)..2, PhiM c x * overlap f x) := by
    have : (fun x => PsiM c x * overlap f x) = fun x => -(PhiM c x * overlap f x) := by
      ext x; unfold PsiM; ring
    rw [this, intervalIntegral.integral_neg]
  have hnegF : ∫ t in (-1 : ℝ)..1, PsiF c t * f t =
      -(∫ t in (-1 : ℝ)..1, PhiF c t * f t) := by
    have : (fun t => PsiF c t * f t) = fun t => -(PhiF c t * f t) := by
      ext t; unfold PsiF; ring
    rw [this, intervalIntegral.integral_neg]
  linarith

end Erdos36
