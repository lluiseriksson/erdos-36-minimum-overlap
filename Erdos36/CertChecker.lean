import Erdos36.TrigEnclosure
import Erdos36.ContinuousDual
import Mathlib.Tactic

/-!
# Sound Pure-Integer Fixed-Point Certificate Checker

Implements `verifyCert (c : CertData) (targetNum targetDen : Int) : Bool` using ONLY
pure `Int` arithmetic at scale `S = 2^50` (zero `Float`, zero `Rat`, zero `π`, zero `native_decide`)
and proves its master soundness theorem `verifyCert_sound`:
  if `verifyCert c targetNum targetDen = true` (with `0 < targetDen`), then for EVERY
  `ValidProfile f` with `overlap f ≤ Ω` and `c.h1 ≤ E(M_f) ≤ c.h2`,
    `(targetNum : ℝ) / (targetDen : ℝ) ≤ Ω`.
-/

namespace Erdos36

open MeasureTheory Set

lemma abs_le_maxAbsIv {iv : Iv} {x : ℝ} (h : iv.mem x) :
    |x| ≤ (maxAbsIv iv : ℝ) / Sr := by
  have hSr : (0 : ℝ) < Sr := Sr_pos
  have h1 : (-(maxAbsIv iv : ℝ)) ≤ (iv.1 : ℝ) := by
    have hab1 : -|iv.1| ≤ iv.1 := neg_abs_le iv.1
    have hna1 : |iv.1| = Int.ofNat iv.1.natAbs := Int.abs_eq_natAbs iv.1
    have hm : Int.ofNat iv.1.natAbs ≤ maxAbsIv iv := le_max_left _ _
    have hi : -maxAbsIv iv ≤ iv.1 := by linarith
    exact_mod_cast hi
  have h2 : (iv.2 : ℝ) ≤ (maxAbsIv iv : ℝ) := by
    have hab2 : iv.2 ≤ |iv.2| := le_abs_self iv.2
    have hna2 : |iv.2| = Int.ofNat iv.2.natAbs := Int.abs_eq_natAbs iv.2
    have hm : Int.ofNat iv.2.natAbs ≤ maxAbsIv iv := le_max_right _ _
    have hi : iv.2 ≤ maxAbsIv iv := by linarith
    exact_mod_cast hi
  rw [abs_le]
  constructor
  · have hd : -(maxAbsIv iv : ℝ) / Sr ≤ (iv.1 : ℝ) / Sr := div_le_div_of_nonneg_right h1 hSr.le
    rw [neg_div] at hd
    linarith [h.1]
  · have hd : (iv.2 : ℝ) / Sr ≤ (maxAbsIv iv : ℝ) / Sr := div_le_div_of_nonneg_right h2 hSr.le
    linarith [h.2]

/-! ### Soundness Proofs -/

private lemma foldl_ivAdd_mem {α : Type*} (l : List α) (fIv : α → Iv) (fR : α → ℝ)
    (initIv : Iv) (initR : ℝ)
    (hinit : initIv.mem initR) (hf : ∀ a ∈ l, (fIv a).mem (fR a)) :
    (l.foldl (fun acc a => ivAdd acc (fIv a)) initIv).mem (initR + (l.map fR).sum) := by
  induction l generalizing initIv initR with
  | nil => simpa using hinit
  | cons a tl ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have hstep := ivAdd_mem hinit (hf a (by simp))
    have hrec := ih (ivAdd initIv (fIv a)) (initR + fR a) hstep (fun b hb => hf b (by simp [hb]))
    simpa [add_assoc] using hrec

private lemma computeRhsIv_mem (c : CertData) (hden : 0 < c.hDen) :
    (computeRhsIv c).mem (RHSR c) := by
  unfold computeRhsIv RHSR
  have hWD : (0 : Int) < W_D := W_D_pos
  have h1 : (ivFromRat (c.c0 + c.d0) W_D).mem (c.c0R + c.d0R) := by
    have h := ivFromRat_mem (c.c0 + c.d0) W_D hWD
    have heq : ((c.c0 + c.d0 : Int) : ℝ) / (W_D : ℝ) = c.c0R + c.d0R := by
      unfold CertData.c0R CertData.d0R wDr; push_cast; ring
    rwa [heq] at h
  have h2 : (ivFromRat (c.ghi * c.h2Num - c.glo * c.h1Num) (W_D * c.hDen)).mem
      (c.ghiR * c.h2 - c.gloR * c.h1) := by
    have h := ivFromRat_mem (c.ghi * c.h2Num - c.glo * c.h1Num) (W_D * c.hDen) (mul_pos hWD hden)
    have hdn : (c.hDen : ℝ) ≠ 0 := by exact_mod_cast hden.ne'
    have heq : ((c.ghi * c.h2Num - c.glo * c.h1Num : Int) : ℝ) / ((W_D * c.hDen : Int) : ℝ) =
        c.ghiR * c.h2 - c.gloR * c.h1 := by
      unfold CertData.ghiR CertData.gloR CertData.h1 CertData.h2 wDr
      push_cast; field_simp [wDr_pos.ne', hdn]
    rwa [heq] at h
  have h3 : (ivFromRat (c.alpha * (4 * c.hDen * c.hDen - 3 * c.h1Num * c.h2Num))
                       (6 * c.hDen * c.hDen * W_D)).mem
      (c.alphaR * (2 / 3 - c.h1 * c.h2 / 2)) := by
    have hpos : (0 : Int) < 6 * c.hDen * c.hDen * W_D :=
      mul_pos (mul_pos (mul_pos (by decide) hden) hden) hWD
    have h := ivFromRat_mem (c.alpha * (4 * c.hDen * c.hDen - 3 * c.h1Num * c.h2Num))
      (6 * c.hDen * c.hDen * W_D) hpos
    have hdn : (c.hDen : ℝ) ≠ 0 := by exact_mod_cast hden.ne'
    have heq : ((c.alpha * (4 * c.hDen * c.hDen - 3 * c.h1Num * c.h2Num) : Int) : ℝ) /
        ((6 * c.hDen * c.hDen * W_D : Int) : ℝ) =
        c.alphaR * (2 / 3 - c.h1 * c.h2 / 2) := by
      unfold CertData.alphaR CertData.h1 CertData.h2 wDr
      push_cast; field_simp [wDr_pos.ne', hdn]; ring
    rwa [heq] at h
  have hbase := ivAdd_mem (ivAdd_mem h1 h2) h3
  have hfold := foldl_ivAdd_mem c.cosTerms
    (fun k => ivFromRat (k.lam * (k.p * k.p + k.q * k.q)) (W_D * W_D * W_D))
    (fun k => k.lamR * (k.pR ^ 2 + k.qR ^ 2))
    _ _ hbase (fun k _ => by
      have hpos : (0 : Int) < W_D * W_D * W_D := mul_pos (mul_pos hWD hWD) hWD
      have h := ivFromRat_mem (k.lam * (k.p * k.p + k.q * k.q)) (W_D * W_D * W_D) hpos
      have heq : ((k.lam * (k.p * k.p + k.q * k.q) : Int) : ℝ) / ((W_D * W_D * W_D : Int) : ℝ) =
          k.lamR * (k.pR ^ 2 + k.qR ^ 2) := by
        unfold CosTerm.lamR CosTerm.pR CosTerm.qR wDr
        push_cast; field_simp [wDr_pos.ne']
      rwa [heq] at h)
  have hring : (c.c0R + c.d0R + (c.ghiR * c.h2 - c.gloR * c.h1) +
      c.alphaR * (2 / 3 - c.h1 * c.h2 / 2)) +
      (c.cosTerms.map fun k => k.lamR * (k.pR ^ 2 + k.qR ^ 2)).sum =
      (c.cosTerms.map fun k => k.lamR * (k.pR ^ 2 + k.qR ^ 2)).sum +
      c.alphaR * (2 / 3 - c.h1 * c.h2 / 2) +
      c.ghiR * c.h2 - c.gloR * c.h1 + c.c0R + c.d0R := by ring
  rwa [hring] at hfold

private lemma computeSincIv_mem (freqNum : Int) (hf : 0 < freqNum)
    (hdiv : (S / FREQ_D) * FREQ_D = S)
    (harg : argOK (freqNum * (S / FREQ_D)) = true) :
    (computeSincIv freqNum).mem (2 * Real.sin ((freqNum : ℝ) / freqDr) / ((freqNum : ℝ) / freqDr)) := by
  unfold computeSincIv
  have hsc := (ivSinCos_mem (freqNum * (S / FREQ_D)) (argOK_spec harg)).1
  have hargEq : ((freqNum * (S / FREQ_D) : Int) : ℝ) / Sr = (freqNum : ℝ) / freqDr := by
    have hS : ((S / FREQ_D : Int) : ℝ) * freqDr = Sr := by
      unfold Sr freqDr; exact_mod_cast hdiv
    push_cast
    rw [div_eq_div_iff Sr_pos.ne' freqDr_pos.ne']
    calc (freqNum : ℝ) * ((S / FREQ_D : Int) : ℝ) * freqDr
        = (freqNum : ℝ) * (((S / FREQ_D : Int) : ℝ) * freqDr) := by ring
      _ = (freqNum : ℝ) * Sr := by rw [hS]
  rw [hargEq] at hsc
  have hm := ivMulIntDiv_mem hsc (2 * FREQ_D) freqNum hf
  have hfr : freqDr ≠ 0 := freqDr_pos.ne'
  have hfn : (freqNum : ℝ) ≠ 0 := by exact_mod_cast hf.ne'
  have heq : Real.sin ((freqNum : ℝ) / freqDr) * (((2 * FREQ_D : Int) : ℝ) / (freqNum : ℝ)) =
      2 * Real.sin ((freqNum : ℝ) / freqDr) / ((freqNum : ℝ) / freqDr) := by
    unfold freqDr; push_cast; field_simp [hfr, hfn]
  rwa [heq] at hm

private lemma computeACosFIv_mem (k : CosTerm) (hxi : 0 < k.xi)
    (hdiv : (S / FREQ_D) * FREQ_D = S)
    (harg : argOK (k.xi * (S / FREQ_D)) = true) :
    (computeACosFIv k).mem k.aCosF := by
  unfold computeACosFIv CosTerm.aCosF CosTerm.sincR CosTerm.xiR
  have h2p : (ivFromRat (2 * k.p) W_D).mem (2 * k.pR) := by
    have h := ivFromRat_mem (2 * k.p) W_D W_D_pos
    have heq : ((2 * k.p : Int) : ℝ) / (W_D : ℝ) = 2 * k.pR := by
      unfold CosTerm.pR wDr; push_cast; ring
    rwa [heq] at h
  have hsc := computeSincIv_mem k.xi hxi hdiv harg
  have hsub := ivSub_mem h2p hsc
  have hm := ivMulIntDiv_mem hsub k.lam W_D W_D_pos
  have heq : (2 * k.pR - 2 * Real.sin ((k.xi : ℝ) / freqDr) / ((k.xi : ℝ) / freqDr)) *
      ((k.lam : ℝ) / (W_D : ℝ)) =
      k.lamR * (2 * k.pR - 2 * Real.sin ((k.xi : ℝ) / freqDr) / ((k.xi : ℝ) / freqDr)) := by
    unfold CosTerm.lamR wDr; ring
  rwa [heq] at hm

private lemma computeASinFSIv_mem (j : SinTerm) (het : 0 < j.et)
    (hdiv : (S / FREQ_D) * FREQ_D = S)
    (harg : argOK (j.et * (S / FREQ_D)) = true) :
    (computeASinFSIv j).mem j.aSinF := by
  unfold computeASinFSIv SinTerm.aSinF SinTerm.sincR SinTerm.etR
  have hsc := computeSincIv_mem j.et het hdiv harg
  have hm := ivMulIntDiv_mem hsc j.mu W_D W_D_pos
  have heq : (2 * Real.sin ((j.et : ℝ) / freqDr) / ((j.et : ℝ) / freqDr)) *
      ((j.mu : ℝ) / (W_D : ℝ)) =
      j.muR * (2 * Real.sin ((j.et : ℝ) / freqDr) / ((j.et : ℝ) / freqDr)) := by
    unfold SinTerm.muR wDr; ring
  rwa [heq] at hm

private lemma foldl_add_eq_sum {α : Type*} (l : List α) (f : α → Int) (init : Int) :
    l.foldl (fun acc a => acc + f a) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring

private lemma computeL2MHi_ge (c : CertData) (hc : c.validSigns) :
    L2MR c ≤ (computeL2MHi c : ℝ) / Sr := by
  unfold computeL2MHi L2MR
  set num := (c.cosTerms.foldl (fun acc k => acc + k.lam * k.xi * k.xi) 0) +
    (c.sinTerms.foldl (fun acc j => acc + Int.ofNat j.mu.natAbs * j.et * j.et) 0) +
    2 * c.alpha * FREQ_D * FREQ_D
  have hden_pos : (0 : Int) < W_D * FREQ_D * FREQ_D := by decide
  have hcdiv := div_le_cdiv (num * S) (W_D * FREQ_D * FREQ_D) hden_pos
  have hSr : (0 : ℝ) < Sr := Sr_pos
  have hstep : (num : ℝ) / ((W_D * FREQ_D * FREQ_D : Int) : ℝ) ≤
      (cdiv (num * S) (W_D * FREQ_D * FREQ_D) : ℝ) / Sr := by
    rw [le_div_iff₀ hSr]
    calc (num : ℝ) / ((W_D * FREQ_D * FREQ_D : Int) : ℝ) * Sr
        = ((num * S : Int) : ℝ) / ((W_D * FREQ_D * FREQ_D : Int) : ℝ) := by unfold Sr; push_cast; ring
      _ ≤ (cdiv (num * S) (W_D * FREQ_D * FREQ_D) : ℝ) := hcdiv
  refine le_trans ?_ hstep
  have hcos_eq : ((c.cosTerms.foldl (fun acc k => acc + k.lam * k.xi * k.xi) 0 : Int) : ℝ) /
      ((W_D * FREQ_D * FREQ_D : Int) : ℝ) =
      (c.cosTerms.map fun k => |k.lamR| * k.xiR ^ 2).sum := by
    rw [foldl_add_eq_sum, zero_add]
    have haux : ∀ l : List CosTerm, (∀ k ∈ l, 0 < k.xi ∧ 0 ≤ k.lam) →
        (((l.map fun k => k.lam * k.xi * k.xi).sum : Int) : ℝ) / ((W_D * FREQ_D * FREQ_D : Int) : ℝ) =
        (l.map fun k => |k.lamR| * k.xiR ^ 2).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons k tl ih =>
        simp only [List.map_cons, List.sum_cons, Int.cast_add, add_div]
        rw [ih fun b hb => hl b (by simp [hb])]
        congr 1
        have hlam0 : 0 ≤ k.lamR := div_nonneg (by exact_mod_cast (hl k (by simp)).2) wDr_pos.le
        rw [abs_of_nonneg hlam0]
        unfold CosTerm.lamR CosTerm.xiR wDr freqDr
        push_cast; field_simp [wDr_pos.ne', freqDr_pos.ne']
    exact haux c.cosTerms hc.2.2.2.2.1
  have hsin_eq : ((c.sinTerms.foldl (fun acc j => acc + Int.ofNat j.mu.natAbs * j.et * j.et) 0 : Int) : ℝ) /
      ((W_D * FREQ_D * FREQ_D : Int) : ℝ) =
      (c.sinTerms.map fun j => |j.muR| * j.etR ^ 2).sum := by
    rw [foldl_add_eq_sum, zero_add]
    have haux : ∀ l : List SinTerm,
        (((l.map fun j => Int.ofNat j.mu.natAbs * j.et * j.et).sum : Int) : ℝ) / ((W_D * FREQ_D * FREQ_D : Int) : ℝ) =
        (l.map fun j => |j.muR| * j.etR ^ 2).sum := by
      intro l
      induction l with
      | nil => simp
      | cons j tl ih =>
        simp only [List.map_cons, List.sum_cons, Int.cast_add, add_div, ih]
        congr 1
        unfold SinTerm.muR SinTerm.etR
        rw [abs_div, abs_of_pos wDr_pos]
        have habs : |(j.mu : ℝ)| = ((Int.ofNat j.mu.natAbs : Int) : ℝ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
        rw [habs]; unfold wDr freqDr; push_cast; field_simp [wDr_pos.ne', freqDr_pos.ne']
    exact haux c.sinTerms
  have halpha_eq : ((2 * c.alpha * FREQ_D * FREQ_D : Int) : ℝ) / ((W_D * FREQ_D * FREQ_D : Int) : ℝ) =
      2 * |c.alphaR| := by
    have ha0 : 0 ≤ c.alphaR := div_nonneg (by exact_mod_cast hc.2.1) wDr_pos.le
    rw [abs_of_nonneg ha0]
    have hfrne : (FREQ_D : ℝ) ≠ 0 := freqDr_pos.ne'
    have hwdne : (W_D : ℝ) ≠ 0 := wDr_pos.ne'
    unfold CertData.alphaR wDr
    push_cast; field_simp [hwdne, hfrne]
  have hnum_split : (num : ℝ) / ((W_D * FREQ_D * FREQ_D : Int) : ℝ) =
      ((c.cosTerms.foldl (fun acc k => acc + k.lam * k.xi * k.xi) 0 : Int) : ℝ) / ((W_D * FREQ_D * FREQ_D : Int) : ℝ) +
      ((c.sinTerms.foldl (fun acc j => acc + Int.ofNat j.mu.natAbs * j.et * j.et) 0 : Int) : ℝ) / ((W_D * FREQ_D * FREQ_D : Int) : ℝ) +
      ((2 * c.alpha * FREQ_D * FREQ_D : Int) : ℝ) / ((W_D * FREQ_D * FREQ_D : Int) : ℝ) := by
    simp only [num, Int.cast_add, add_div]
  rw [hnum_split, hcos_eq, hsin_eq, halpha_eq]

private lemma computeL2FHi_ge (c : CertData)
    (aCosList : List (CosTerm × Iv)) (aSinList : List (SinTerm × Iv))
    (hcos_eq : aCosList.map Prod.fst = c.cosTerms)
    (hsin_eq : aSinList.map Prod.fst = c.sinTerms)
    (hcos_mem : ∀ p ∈ aCosList, p.2.mem p.1.aCosF)
    (hsin_mem : ∀ p ∈ aSinList, p.2.mem p.1.aSinF) :
    L2FR c ≤ (computeL2FHi aCosList aSinList : ℝ) / Sr := by
  unfold computeL2FHi L2FR
  rw [foldl_add_eq_sum, foldl_add_eq_sum, zero_add]
  have hSr : (0 : ℝ) < Sr := Sr_pos
  have hfr2_pos : (0 : Int) < FREQ_D * FREQ_D := by decide
  have hwd2_pos : (0 : Int) < W_D * W_D := by decide
  have hs1 : (c.cosTerms.map fun k => (|k.aCosF| + |k.aSinF|) * k.xiR ^ 2).sum ≤
      (((aCosList.map fun p => cdiv ((maxAbsIv p.2 + cdiv (Int.ofNat (2 * p.1.lam * p.1.q).natAbs * S) (W_D * W_D)) *
        p.1.xi * p.1.xi) (FREQ_D * FREQ_D)).sum : Int) : ℝ) / Sr := by
    rw [← hcos_eq, List.map_map]
    have haux : ∀ l : List (CosTerm × Iv), (∀ p ∈ l, p.2.mem p.1.aCosF) →
        (l.map fun p => (|p.1.aCosF| + |p.1.aSinF|) * p.1.xiR ^ 2).sum ≤
        (((l.map fun p => cdiv ((maxAbsIv p.2 + cdiv (Int.ofNat (2 * p.1.lam * p.1.q).natAbs * S) (W_D * W_D)) *
          p.1.xi * p.1.xi) (FREQ_D * FREQ_D)).sum : Int) : ℝ) / Sr := by
      intro l hl
      induction l with
      | nil => simp
      | cons p tl ih =>
        simp only [List.map_cons, List.sum_cons, Int.cast_add, add_div]
        have htl := ih fun q hq => hl q (by simp [hq])
        have h1 : |p.1.aCosF| ≤ (maxAbsIv p.2 : ℝ) / Sr := abs_le_maxAbsIv (hl p (by simp))
        have h2 : |p.1.aSinF| ≤ (cdiv (Int.ofNat (2 * p.1.lam * p.1.q).natAbs * S) (W_D * W_D) : ℝ) / Sr := by
          have hc := div_le_cdiv (Int.ofNat (2 * p.1.lam * p.1.q).natAbs * S) (W_D * W_D) hwd2_pos
          rw [le_div_iff₀ hSr]
          have habs : |p.1.aSinF| * Sr =
              ((Int.ofNat (2 * p.1.lam * p.1.q).natAbs * S : Int) : ℝ) / ((W_D * W_D : Int) : ℝ) := by
            unfold CosTerm.aSinF CosTerm.lamR CosTerm.qR
            have hmul : 2 * ((p.1.lam : ℝ) / wDr) * ((p.1.q : ℝ) / wDr) =
                (2 * (p.1.lam : ℝ) * (p.1.q : ℝ)) / (wDr * wDr) := by ring
            have hna : |(2 * (p.1.lam : ℝ) * (p.1.q : ℝ))| = ((Int.ofNat (2 * p.1.lam * p.1.q).natAbs : Int) : ℝ) := by
              have hcast : ((2 * p.1.lam * p.1.q : Int) : ℝ) = 2 * (p.1.lam : ℝ) * (p.1.q : ℝ) := by push_cast; ring
              rw [← hcast, ← Int.cast_abs, Int.abs_eq_natAbs]; rfl
            rw [hmul, abs_div, abs_of_pos (mul_pos wDr_pos wDr_pos), hna]
            unfold wDr Sr; push_cast; ring
          rw [habs]; exact hc
        have hterm : (|p.1.aCosF| + |p.1.aSinF|) * p.1.xiR ^ 2 ≤
            (cdiv ((maxAbsIv p.2 + cdiv (Int.ofNat (2 * p.1.lam * p.1.q).natAbs * S) (W_D * W_D)) *
              p.1.xi * p.1.xi) (FREQ_D * FREQ_D) : ℝ) / Sr := by
          have hc := div_le_cdiv ((maxAbsIv p.2 + cdiv (Int.ofNat (2 * p.1.lam * p.1.q).natAbs * S) (W_D * W_D)) *
            p.1.xi * p.1.xi) (FREQ_D * FREQ_D) hfr2_pos
          calc (|p.1.aCosF| + |p.1.aSinF|) * p.1.xiR ^ 2
              ≤ ((maxAbsIv p.2 : ℝ) / Sr + (cdiv (Int.ofNat (2 * p.1.lam * p.1.q).natAbs * S) (W_D * W_D) : ℝ) / Sr) * p.1.xiR ^ 2 := by
                gcongr
            _ = (((maxAbsIv p.2 + cdiv (Int.ofNat (2 * p.1.lam * p.1.q).natAbs * S) (W_D * W_D)) *
                  p.1.xi * p.1.xi : Int) : ℝ) / ((FREQ_D * FREQ_D : Int) : ℝ) / Sr := by
                unfold CosTerm.xiR freqDr; push_cast; field_simp [freqDr_pos.ne', hSr.ne']
            _ ≤ (cdiv ((maxAbsIv p.2 + cdiv (Int.ofNat (2 * p.1.lam * p.1.q).natAbs * S) (W_D * W_D)) *
                  p.1.xi * p.1.xi) (FREQ_D * FREQ_D) : ℝ) / Sr := by gcongr
        linarith
    exact haux aCosList hcos_mem
  have hs2 : (c.sinTerms.map fun j => |j.aSinF| * j.etR ^ 2).sum ≤
      (((aSinList.map fun p => cdiv (maxAbsIv p.2 * p.1.et * p.1.et) (FREQ_D * FREQ_D)).sum : Int) : ℝ) / Sr := by
    rw [← hsin_eq, List.map_map]
    have haux : ∀ l : List (SinTerm × Iv), (∀ p ∈ l, p.2.mem p.1.aSinF) →
        (l.map fun p => |p.1.aSinF| * p.1.etR ^ 2).sum ≤
        (((l.map fun p => cdiv (maxAbsIv p.2 * p.1.et * p.1.et) (FREQ_D * FREQ_D)).sum : Int) : ℝ) / Sr := by
      intro l hl
      induction l with
      | nil => simp
      | cons p tl ih =>
        simp only [List.map_cons, List.sum_cons, Int.cast_add, add_div]
        have htl := ih fun q hq => hl q (by simp [hq])
        have h1 : |p.1.aSinF| ≤ (maxAbsIv p.2 : ℝ) / Sr := abs_le_maxAbsIv (hl p (by simp))
        have hc := div_le_cdiv (maxAbsIv p.2 * p.1.et * p.1.et) (FREQ_D * FREQ_D) hfr2_pos
        have hterm : |p.1.aSinF| * p.1.etR ^ 2 ≤
            (cdiv (maxAbsIv p.2 * p.1.et * p.1.et) (FREQ_D * FREQ_D) : ℝ) / Sr := by
          calc |p.1.aSinF| * p.1.etR ^ 2
              ≤ ((maxAbsIv p.2 : ℝ) / Sr) * p.1.etR ^ 2 := by gcongr
            _ = (((maxAbsIv p.2 * p.1.et * p.1.et : Int) : ℝ) / ((FREQ_D * FREQ_D : Int) : ℝ)) / Sr := by
                unfold SinTerm.etR freqDr; push_cast; field_simp [freqDr_pos.ne', hSr.ne']
            _ ≤ (cdiv (maxAbsIv p.2 * p.1.et * p.1.et) (FREQ_D * FREQ_D) : ℝ) / Sr := by gcongr
        linarith
    exact haux aSinList hsin_mem
  simp only [Int.cast_add, add_div]
  linarith

private lemma foldl_pair_mem {α : Type*} (l : List α)
    (stepIv : Iv × Iv → α → Iv × Iv) (stepR1 stepR2 : ℝ → α → ℝ)
    (initIv : Iv × Iv) (initR1 initR2 : ℝ)
    (hinit : initIv.1.mem initR1 ∧ initIv.2.mem initR2)
    (hstep : ∀ acc r1 r2 a, a ∈ l → acc.1.mem r1 → acc.2.mem r2 →
      (stepIv acc a).1.mem (stepR1 r1 a) ∧ (stepIv acc a).2.mem (stepR2 r2 a)) :
    (l.foldl stepIv initIv).1.mem (l.foldl stepR1 initR1) ∧
    (l.foldl stepIv initIv).2.mem (l.foldl stepR2 initR2) := by
  induction l generalizing initIv initR1 initR2 with
  | nil => simpa using hinit
  | cons a tl ih =>
    simp only [List.foldl_cons]
    have h1 := hstep initIv initR1 initR2 a (by simp) hinit.1 hinit.2
    exact ih (stepIv initIv a) (stepR1 initR1 a) (stepR2 initR2 a) h1
      (fun acc r1 r2 b hb => hstep acc r1 r2 b (by simp [hb]))

private lemma foldl_add_real {α : Type*} (l : List α) (f : α → ℝ) (init : ℝ) :
    l.foldl (fun acc a => acc + f a) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a tl ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring

private lemma foldl_sub_real {α : Type*} (l : List α) (f : α → ℝ) (init : ℝ) :
    l.foldl (fun acc a => acc - f a) init = init - (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a tl ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring

private lemma evalMNode_mem (c : CertData) (hc : c.validSigns) (hdM : 0 < c.dM)
    (stepScaleM : Int) (hscale : stepScaleM * (FREQ_D * c.dM) = S) (xI : Int)
    (hargsC : ∀ k ∈ c.cosTerms, argOK (k.xi * xI * stepScaleM) = true)
    (hargsS : ∀ j ∈ c.sinTerms, argOK (j.et * xI * stepScaleM) = true) :
    (evalMNode c stepScaleM (computeLinMNum c) (computeLinMDen c) xI).1.mem (PsiM c ((xI : ℝ) / (c.dM : ℝ))) ∧
    (evalMNode c stepScaleM (computeLinMNum c) (computeLinMDen c) xI).2.mem (FM c ((xI : ℝ) / (c.dM : ℝ))) := by
  unfold evalMNode; simp only [forcePairIv_eq]
  have hdMR : (0 : ℝ) < (c.dM : ℝ) := by exact_mod_cast hdM
  have hdenR : (0 : ℝ) < (c.hDen : ℝ) := by exact_mod_cast hc.1
  have hlinDen_pos : (0 : Int) < computeLinMDen c := by
    unfold computeLinMDen; exact mul_pos (mul_pos (by decide) hc.1) W_D_pos
  have hlin_eq : (computeLinMNum c : ℝ) / (computeLinMDen c : ℝ) = c.linMR := by
    unfold computeLinMNum computeLinMDen CertData.linMR CertData.alphaR CertData.betaR
           CertData.ghiR CertData.gloR CertData.h1 CertData.h2 wDr
    push_cast; field_simp [wDr_pos.ne', hdenR.ne']; ring
  set x : ℝ := (xI : ℝ) / (c.dM : ℝ)
  set phi0 := ivAdd (ivAdd (ivFromRat (c.alpha * xI * xI) (W_D * c.dM * c.dM))
                           (ivFromRat (computeLinMNum c * xI) (computeLinMDen c * c.dM)))
                    (ivFromRat c.d0 W_D)
  set F0 := ivAdd (ivAdd (ivFromRat (c.alpha * xI * xI * xI) (3 * W_D * c.dM * c.dM * c.dM))
                         (ivFromRat (computeLinMNum c * xI * xI) (2 * computeLinMDen c * c.dM * c.dM)))
                  (ivFromRat (c.d0 * xI) (W_D * c.dM))
  have hphi0 : phi0.mem (c.alphaR * x ^ 2 + c.linMR * x + c.d0R) := by
    refine ivAdd_mem (ivAdd_mem ?_ ?_) ?_
    · have h := ivFromRat_mem (c.alpha * xI * xI) (W_D * c.dM * c.dM) (mul_pos (mul_pos W_D_pos hdM) hdM)
      have heq : ((c.alpha * xI * xI : Int) : ℝ) / ((W_D * c.dM * c.dM : Int) : ℝ) = c.alphaR * x ^ 2 := by
        unfold CertData.alphaR wDr x; push_cast; field_simp [wDr_pos.ne', hdMR.ne']
      rwa [heq] at h
    · have h := ivFromRat_mem (computeLinMNum c * xI) (computeLinMDen c * c.dM) (mul_pos hlinDen_pos hdM)
      have heq : ((computeLinMNum c * xI : Int) : ℝ) / ((computeLinMDen c * c.dM : Int) : ℝ) = c.linMR * x := by
        rw [← hlin_eq]; unfold x; push_cast; ring
      rwa [heq] at h
    · exact ivFromRat_mem c.d0 W_D W_D_pos
  have hF0 : F0.mem (c.alphaR * x ^ 3 / 3 + c.linMR * x ^ 2 / 2 + c.d0R * x) := by
    refine ivAdd_mem (ivAdd_mem ?_ ?_) ?_
    · have hpos : (0 : Int) < 3 * W_D * c.dM * c.dM * c.dM :=
        mul_pos (mul_pos (mul_pos (mul_pos (by decide) W_D_pos) hdM) hdM) hdM
      have h := ivFromRat_mem (c.alpha * xI * xI * xI) (3 * W_D * c.dM * c.dM * c.dM) hpos
      have heq : ((c.alpha * xI * xI * xI : Int) : ℝ) / ((3 * W_D * c.dM * c.dM * c.dM : Int) : ℝ) =
          c.alphaR * x ^ 3 / 3 := by
        unfold CertData.alphaR wDr x; push_cast; field_simp [wDr_pos.ne', hdMR.ne']
      rwa [heq] at h
    · have hpos : (0 : Int) < 2 * computeLinMDen c * c.dM * c.dM :=
        mul_pos (mul_pos (mul_pos (by decide) hlinDen_pos) hdM) hdM
      have h := ivFromRat_mem (computeLinMNum c * xI * xI) (2 * computeLinMDen c * c.dM * c.dM) hpos
      have heq : ((computeLinMNum c * xI * xI : Int) : ℝ) / ((2 * computeLinMDen c * c.dM * c.dM : Int) : ℝ) =
          c.linMR * x ^ 2 / 2 := by
        rw [← hlin_eq]; unfold x; push_cast; ring
      rwa [heq] at h
    · have h := ivFromRat_mem (c.d0 * xI) (W_D * c.dM) (mul_pos W_D_pos hdM)
      have heq : ((c.d0 * xI : Int) : ℝ) / ((W_D * c.dM : Int) : ℝ) = c.d0R * x := by
        unfold CertData.d0R wDr x; push_cast; ring
      rwa [heq] at h
  have hargEq : ∀ freq : Int, ((freq * xI * stepScaleM : Int) : ℝ) / Sr = ((freq : ℝ) / freqDr) * x := by
    intro freq
    have hS : (stepScaleM : ℝ) * (freqDr * (c.dM : ℝ)) = Sr := by
      unfold Sr freqDr; exact_mod_cast hscale
    unfold x; push_cast
    rw [div_mul_div_comm, div_eq_div_iff Sr_pos.ne' (mul_ne_zero freqDr_pos.ne' hdMR.ne'), ← hS]
    ring
  set step1 : Iv × Iv → CosTerm → Iv × Iv := fun acc k =>
    let sc := ivSinCos (k.xi * xI * stepScaleM)
    (ivAdd acc.1 (ivMulIntDiv sc.2 k.lam W_D),
     ivAdd acc.2 (ivMulIntDiv sc.1 (k.lam * FREQ_D) (W_D * k.xi)))
  set step2 : Iv × Iv → SinTerm → Iv × Iv := fun acc j =>
    let sc := ivSinCos (j.et * xI * stepScaleM)
    (ivAdd acc.1 (ivMulIntDiv sc.1 j.mu W_D),
     ivSub acc.2 (ivMulIntDiv sc.2 (j.mu * FREQ_D) (W_D * j.et)))
  set res1 := c.cosTerms.foldl step1 (phi0, F0)
  have hfold1 : res1.1.mem (c.cosTerms.foldl (fun r1 k => r1 + k.lamR * Real.cos (k.xiR * x))
      (c.alphaR * x ^ 2 + c.linMR * x + c.d0R)) ∧
    res1.2.mem (c.cosTerms.foldl (fun r2 k => r2 + (k.lamR / k.xiR) * Real.sin (k.xiR * x))
      (c.alphaR * x ^ 3 / 3 + c.linMR * x ^ 2 / 2 + c.d0R * x)) :=
    foldl_pair_mem c.cosTerms step1
      (fun r1 k => r1 + k.lamR * Real.cos (k.xiR * x))
      (fun r2 k => r2 + (k.lamR / k.xiR) * Real.sin (k.xiR * x))
      (phi0, F0) _ _ ⟨hphi0, hF0⟩ (fun acc r1 r2 k hk hr1 hr2 => by
      have hsc := ivSinCos_mem (k.xi * xI * stepScaleM) (argOK_spec (hargsC k hk))
      rw [hargEq k.xi] at hsc
      have hxi_pos : 0 < k.xi := (hc.2.2.2.2.1 k hk).1
      constructor
      · have hm := ivMulIntDiv_mem hsc.2 k.lam W_D W_D_pos
        have heq : Real.cos (((k.xi : ℝ) / freqDr) * x) * ((k.lam : ℝ) / (W_D : ℝ)) =
            k.lamR * Real.cos (k.xiR * x) := by unfold CosTerm.lamR CosTerm.xiR wDr; ring
        rw [heq] at hm; exact ivAdd_mem hr1 hm
      · have hm := ivMulIntDiv_mem hsc.1 (k.lam * FREQ_D) (W_D * k.xi) (mul_pos W_D_pos hxi_pos)
        have hxiR : (k.xi : ℝ) ≠ 0 := by exact_mod_cast hxi_pos.ne'
        have heq : Real.sin (((k.xi : ℝ) / freqDr) * x) * (((k.lam * FREQ_D : Int) : ℝ) / ((W_D * k.xi : Int) : ℝ)) =
            (k.lamR / k.xiR) * Real.sin (k.xiR * x) := by
          unfold CosTerm.lamR CosTerm.xiR wDr freqDr
          push_cast; field_simp [wDr_pos.ne', freqDr_pos.ne', hxiR]
        rw [heq] at hm; exact ivAdd_mem hr2 hm)
  set res2 := c.sinTerms.foldl step2 res1
  have hfold2 : res2.1.mem (c.sinTerms.foldl (fun r1 j => r1 + j.muR * Real.sin (j.etR * x)) _) ∧
    res2.2.mem (c.sinTerms.foldl (fun r2 j => r2 - (j.muR / j.etR) * Real.cos (j.etR * x)) _) :=
    foldl_pair_mem c.sinTerms step2
      (fun r1 j => r1 + j.muR * Real.sin (j.etR * x))
      (fun r2 j => r2 - (j.muR / j.etR) * Real.cos (j.etR * x))
      res1 _ _ hfold1 (fun acc r1 r2 j hj hr1 hr2 => by
      have hsc := ivSinCos_mem (j.et * xI * stepScaleM) (argOK_spec (hargsS j hj))
      rw [hargEq j.et] at hsc
      have het_pos : 0 < j.et := hc.2.2.2.2.2 j hj
      constructor
      · have hm := ivMulIntDiv_mem hsc.1 j.mu W_D W_D_pos
        have heq : Real.sin (((j.et : ℝ) / freqDr) * x) * ((j.mu : ℝ) / (W_D : ℝ)) =
            j.muR * Real.sin (j.etR * x) := by unfold SinTerm.muR SinTerm.etR wDr; ring
        rw [heq] at hm; exact ivAdd_mem hr1 hm
      · have hm := ivMulIntDiv_mem hsc.2 (j.mu * FREQ_D) (W_D * j.et) (mul_pos W_D_pos het_pos)
        have hetR : (j.et : ℝ) ≠ 0 := by exact_mod_cast het_pos.ne'
        have heq : Real.cos (((j.et : ℝ) / freqDr) * x) * (((j.mu * FREQ_D : Int) : ℝ) / ((W_D * j.et : Int) : ℝ)) =
            (j.muR / j.etR) * Real.cos (j.etR * x) := by
          unfold SinTerm.muR SinTerm.etR wDr freqDr
          push_cast; field_simp [wDr_pos.ne', freqDr_pos.ne', hetR]
        rw [heq] at hm; exact ivSub_mem hr2 hm)
  rw [foldl_add_real, foldl_add_real, foldl_sub_real, foldl_add_real] at hfold2
  show (ivNeg res2.1).mem (PsiM c x) ∧ (ivNeg res2.2).mem (FM c x)
  constructor
  · have hneg := ivNeg_mem hfold2.1
    have heq : -(c.alphaR * x ^ 2 + c.linMR * x + c.d0R +
        (c.cosTerms.map fun k => k.lamR * Real.cos (k.xiR * x)).sum +
        (c.sinTerms.map fun j => j.muR * Real.sin (j.etR * x)).sum) = PsiM c x := by
      unfold PsiM PhiM; ring
    rw [heq] at hneg; exact hneg
  · have hneg := ivNeg_mem hfold2.2
    have heq : -(c.alphaR * x ^ 3 / 3 + c.linMR * x ^ 2 / 2 + c.d0R * x +
        (c.cosTerms.map fun k => (k.lamR / k.xiR) * Real.sin (k.xiR * x)).sum -
        (c.sinTerms.map fun j => (j.muR / j.etR) * Real.cos (j.etR * x)).sum) = FM c x := by
      unfold FM; ring
    rw [heq] at hneg; exact hneg

private lemma evalFNode_mem (c : CertData) (hc : c.validSigns) (hdF : 0 < c.dF)
    (stepScaleF : Int) (hscale : stepScaleF * (FREQ_D * c.dF) = S)
    (aCosList : List (CosTerm × Iv)) (aSinList : List (SinTerm × Iv))
    (hcos_eq : aCosList.map Prod.fst = c.cosTerms)
    (hsin_eq : aSinList.map Prod.fst = c.sinTerms)
    (hcos_mem : ∀ p ∈ aCosList, p.2.mem p.1.aCosF)
    (hsin_mem : ∀ p ∈ aSinList, p.2.mem p.1.aSinF)
    (tI : Int)
    (hargsC : ∀ k ∈ c.cosTerms, argOK (k.xi * tI * stepScaleF) = true)
    (hargsS : ∀ j ∈ c.sinTerms, argOK (j.et * tI * stepScaleF) = true) :
    (evalFNode c stepScaleF aCosList aSinList tI).1.mem (PsiF c ((tI : ℝ) / (c.dF : ℝ))) ∧
    (evalFNode c stepScaleF aCosList aSinList tI).2.mem (FF c ((tI : ℝ) / (c.dF : ℝ))) := by
  unfold evalFNode; simp only [forcePairIv_eq, forceIv_eq]
  have hdFR : (0 : ℝ) < (c.dF : ℝ) := by exact_mod_cast hdF
  set t : ℝ := (tI : ℝ) / (c.dF : ℝ)
  set phi0 := ivAdd (ivFromRat (2 * c.beta * tI) (W_D * c.dF)) (ivFromRat c.c0 W_D)
  set F0 := ivAdd (ivFromRat (c.beta * tI * tI) (W_D * c.dF * c.dF)) (ivFromRat (c.c0 * tI) (W_D * c.dF))
  have hphi0 : phi0.mem (2 * c.betaR * t + c.c0R) := by
    refine ivAdd_mem ?_ (ivFromRat_mem c.c0 W_D W_D_pos)
    have h := ivFromRat_mem (2 * c.beta * tI) (W_D * c.dF) (mul_pos W_D_pos hdF)
    have heq : ((2 * c.beta * tI : Int) : ℝ) / ((W_D * c.dF : Int) : ℝ) = 2 * c.betaR * t := by
      unfold CertData.betaR wDr t; push_cast; ring
    rwa [heq] at h
  have hF0 : F0.mem (c.betaR * t ^ 2 + c.c0R * t) := by
    refine ivAdd_mem ?_ ?_
    · have h := ivFromRat_mem (c.beta * tI * tI) (W_D * c.dF * c.dF) (mul_pos (mul_pos W_D_pos hdF) hdF)
      have heq : ((c.beta * tI * tI : Int) : ℝ) / ((W_D * c.dF * c.dF : Int) : ℝ) = c.betaR * t ^ 2 := by
        unfold CertData.betaR wDr t; push_cast; field_simp [wDr_pos.ne', hdFR.ne']
      rwa [heq] at h
    · have h := ivFromRat_mem (c.c0 * tI) (W_D * c.dF) (mul_pos W_D_pos hdF)
      have heq : ((c.c0 * tI : Int) : ℝ) / ((W_D * c.dF : Int) : ℝ) = c.c0R * t := by
        unfold CertData.c0R wDr t; push_cast; ring
      rwa [heq] at h
  have hargEq : ∀ freq : Int, ((freq * tI * stepScaleF : Int) : ℝ) / Sr = ((freq : ℝ) / freqDr) * t := by
    intro freq
    have hS : (stepScaleF : ℝ) * (freqDr * (c.dF : ℝ)) = Sr := by
      unfold Sr freqDr; exact_mod_cast hscale
    unfold t; push_cast
    rw [div_mul_div_comm, div_eq_div_iff Sr_pos.ne' (mul_ne_zero freqDr_pos.ne' hdFR.ne'), ← hS]
    ring
  set step1 : Iv × Iv → CosTerm × Iv → Iv × Iv := fun acc p =>
    let k := p.1; let acIv := p.2
    let sc := ivSinCos (k.xi * tI * stepScaleF)
    let aSinNum := 2 * k.lam * k.q
    (ivAdd (ivAdd acc.1 (ivMul acIv sc.2)) (ivMulIntDiv sc.1 aSinNum (W_D * W_D)),
     ivSub (ivAdd acc.2 (ivMulIntDiv (ivMul acIv sc.1) FREQ_D k.xi))
           (ivMulIntDiv sc.2 (aSinNum * FREQ_D) (W_D * W_D * k.xi)))
  set step2 : Iv × Iv → SinTerm × Iv → Iv × Iv := fun acc p =>
    let j := p.1; let asIv := p.2
    let sc := ivSinCos (j.et * tI * stepScaleF)
    (ivAdd acc.1 (ivMul asIv sc.1),
     ivSub acc.2 (ivMulIntDiv (ivMul asIv sc.2) FREQ_D j.et))
  set res1 := aCosList.foldl step1 (phi0, F0)
  have hfold1 : res1.1.mem (aCosList.foldl (fun r1 p => r1 + (p.1.aCosF * Real.cos (p.1.xiR * t) + p.1.aSinF * Real.sin (p.1.xiR * t)))
      (2 * c.betaR * t + c.c0R)) ∧
    res1.2.mem (aCosList.foldl (fun r2 p => r2 + ((p.1.aCosF / p.1.xiR) * Real.sin (p.1.xiR * t) - (p.1.aSinF / p.1.xiR) * Real.cos (p.1.xiR * t)))
      (c.betaR * t ^ 2 + c.c0R * t)) :=
    foldl_pair_mem aCosList step1
      (fun r1 p => r1 + (p.1.aCosF * Real.cos (p.1.xiR * t) + p.1.aSinF * Real.sin (p.1.xiR * t)))
      (fun r2 p => r2 + ((p.1.aCosF / p.1.xiR) * Real.sin (p.1.xiR * t) - (p.1.aSinF / p.1.xiR) * Real.cos (p.1.xiR * t)))
      (phi0, F0) _ _ ⟨hphi0, hF0⟩ (fun acc r1 r2 p hp hr1 hr2 => by
      have hk_in : p.1 ∈ c.cosTerms := by rw [← hcos_eq]; exact List.mem_map_of_mem hp
      have hsc := ivSinCos_mem (p.1.xi * tI * stepScaleF) (argOK_spec (hargsC p.1 hk_in))
      rw [hargEq p.1.xi] at hsc
      have hxi_pos : 0 < p.1.xi := (hc.2.2.2.2.1 p.1 hk_in).1
      have hxiR : (p.1.xi : ℝ) ≠ 0 := by exact_mod_cast hxi_pos.ne'
      have hac := hcos_mem p hp
      constructor
      · have h1 := ivMul_mem hac hsc.2
        have h2 := ivMulIntDiv_mem hsc.1 (2 * p.1.lam * p.1.q) (W_D * W_D) (mul_pos W_D_pos W_D_pos)
        have heq2 : Real.sin (((p.1.xi : ℝ) / freqDr) * t) * (((2 * p.1.lam * p.1.q : Int) : ℝ) / ((W_D * W_D : Int) : ℝ)) =
            p.1.aSinF * Real.sin (p.1.xiR * t) := by
          unfold CosTerm.aSinF CosTerm.lamR CosTerm.qR CosTerm.xiR wDr; push_cast; ring
        rw [heq2] at h2
        have hadd := ivAdd_mem (ivAdd_mem hr1 h1) h2
        have heq : r1 + p.1.aCosF * Real.cos (((p.1.xi : ℝ) / freqDr) * t) + p.1.aSinF * Real.sin (p.1.xiR * t) =
            r1 + (p.1.aCosF * Real.cos (p.1.xiR * t) + p.1.aSinF * Real.sin (p.1.xiR * t)) := by
          unfold CosTerm.xiR; ring
        rwa [heq] at hadd
      · have h1 := ivMulIntDiv_mem (ivMul_mem hac hsc.1) FREQ_D p.1.xi hxi_pos
        have heq1 : p.1.aCosF * Real.sin (((p.1.xi : ℝ) / freqDr) * t) * ((FREQ_D : ℝ) / (p.1.xi : ℝ)) =
            (p.1.aCosF / p.1.xiR) * Real.sin (p.1.xiR * t) := by
          unfold CosTerm.xiR freqDr; field_simp [freqDr_pos.ne', hxiR]
        rw [heq1] at h1
        have h2 := ivMulIntDiv_mem hsc.2 (2 * p.1.lam * p.1.q * FREQ_D) (W_D * W_D * p.1.xi)
          (mul_pos (mul_pos W_D_pos W_D_pos) hxi_pos)
        have heq2 : Real.cos (((p.1.xi : ℝ) / freqDr) * t) *
            (((2 * p.1.lam * p.1.q * FREQ_D : Int) : ℝ) / ((W_D * W_D * p.1.xi : Int) : ℝ)) =
            (p.1.aSinF / p.1.xiR) * Real.cos (p.1.xiR * t) := by
          unfold CosTerm.aSinF CosTerm.lamR CosTerm.qR CosTerm.xiR wDr freqDr
          push_cast; field_simp [wDr_pos.ne', freqDr_pos.ne', hxiR]
        rw [heq2] at h2
        have hsub := ivSub_mem (ivAdd_mem hr2 h1) h2
        have heq : r2 + (p.1.aCosF / p.1.xiR) * Real.sin (p.1.xiR * t) - (p.1.aSinF / p.1.xiR) * Real.cos (p.1.xiR * t) =
            r2 + ((p.1.aCosF / p.1.xiR) * Real.sin (p.1.xiR * t) - (p.1.aSinF / p.1.xiR) * Real.cos (p.1.xiR * t)) := by ring
        rwa [heq] at hsub)
  set res2 := aSinList.foldl step2 res1
  have hfold2 : res2.1.mem (aSinList.foldl (fun r1 p => r1 + p.1.aSinF * Real.sin (p.1.etR * t)) _) ∧
    res2.2.mem (aSinList.foldl (fun r2 p => r2 - (p.1.aSinF / p.1.etR) * Real.cos (p.1.etR * t)) _) :=
    foldl_pair_mem aSinList step2
      (fun r1 p => r1 + p.1.aSinF * Real.sin (p.1.etR * t))
      (fun r2 p => r2 - (p.1.aSinF / p.1.etR) * Real.cos (p.1.etR * t))
      res1 _ _ hfold1 (fun acc r1 r2 p hp hr1 hr2 => by
      have hj_in : p.1 ∈ c.sinTerms := by rw [← hsin_eq]; exact List.mem_map_of_mem hp
      have hsc := ivSinCos_mem (p.1.et * tI * stepScaleF) (argOK_spec (hargsS p.1 hj_in))
      rw [hargEq p.1.et] at hsc
      have het_pos : 0 < p.1.et := hc.2.2.2.2.2 p.1 hj_in
      have hetR : (p.1.et : ℝ) ≠ 0 := by exact_mod_cast het_pos.ne'
      have has := hsin_mem p hp
      constructor
      · have h1 := ivMul_mem has hsc.1
        unfold SinTerm.etR at *; exact ivAdd_mem hr1 h1
      · have h2 := ivMulIntDiv_mem (ivMul_mem has hsc.2) FREQ_D p.1.et het_pos
        have heq2 : p.1.aSinF * Real.cos (((p.1.et : ℝ) / freqDr) * t) * ((FREQ_D : ℝ) / (p.1.et : ℝ)) =
            (p.1.aSinF / p.1.etR) * Real.cos (p.1.etR * t) := by
          unfold SinTerm.etR freqDr; field_simp [freqDr_pos.ne', hetR]
        rw [heq2] at h2; exact ivSub_mem hr2 h2)
  rw [foldl_add_real, foldl_add_real, foldl_sub_real, foldl_add_real] at hfold2
  have hmapC1 : (aCosList.map fun p => p.1.aCosF * Real.cos (p.1.xiR * t) + p.1.aSinF * Real.sin (p.1.xiR * t)) =
      (c.cosTerms.map fun k => k.aCosF * Real.cos (k.xiR * t) + k.aSinF * Real.sin (k.xiR * t)) := by
    rw [← hcos_eq, List.map_map]; rfl
  have hmapC2 : (aCosList.map fun p => (p.1.aCosF / p.1.xiR) * Real.sin (p.1.xiR * t) - (p.1.aSinF / p.1.xiR) * Real.cos (p.1.xiR * t)) =
      (c.cosTerms.map fun k => (k.aCosF / k.xiR) * Real.sin (k.xiR * t) - (k.aSinF / k.xiR) * Real.cos (k.xiR * t)) := by
    rw [← hcos_eq, List.map_map]; rfl
  have hmapS1 : (aSinList.map fun p => p.1.aSinF * Real.sin (p.1.etR * t)) =
      (c.sinTerms.map fun j => j.aSinF * Real.sin (j.etR * t)) := by
    rw [← hsin_eq, List.map_map]; rfl
  have hmapS2 : (aSinList.map fun p => (p.1.aSinF / p.1.etR) * Real.cos (p.1.etR * t)) =
      (c.sinTerms.map fun j => (j.aSinF / j.etR) * Real.cos (j.etR * t)) := by
    rw [← hsin_eq, List.map_map]; rfl
  rw [hmapC1, hmapS1] at hfold2
  rw [hmapC2, hmapS2] at hfold2
  show (ivNeg res2.1).mem (PsiF c t) ∧ (ivNeg res2.2).mem (FF c t)
  constructor
  · have hneg := ivNeg_mem hfold2.1
    have heq : -(2 * c.betaR * t + c.c0R +
        (c.cosTerms.map fun k => k.aCosF * Real.cos (k.xiR * t) + k.aSinF * Real.sin (k.xiR * t)).sum +
        (c.sinTerms.map fun j => j.aSinF * Real.sin (j.etR * t)).sum) = PsiF c t := by
      unfold PsiF PhiF; ring
    rw [heq] at hneg; exact hneg
  · have hneg := ivNeg_mem hfold2.2
    have heq : -(c.betaR * t ^ 2 + c.c0R * t +
        (c.cosTerms.map fun k => (k.aCosF / k.xiR) * Real.sin (k.xiR * t) - (k.aSinF / k.xiR) * Real.cos (k.xiR * t)).sum -
        (c.sinTerms.map fun j => (j.aSinF / j.etR) * Real.cos (j.etR * t)).sum) = FF c t := by
      unfold FF; ring
    rw [heq] at hneg; exact hneg

/-- Soundness of `checkChainAux` via induction on the partition list. -/
private lemma checkChainAux_sound
    {F ψ ψ' ψ'' : ℝ → ℝ} {eval : Int → Iv × Iv} {D L2Hi : Int}
    (hD : 0 < D) (hL2_nonneg : 0 ≤ (L2Hi : ℝ) / Sr)
    (hF : ∀ x, HasDerivAt F (ψ x) x)
    (h1 : ∀ x, HasDerivAt ψ (ψ' x) x)
    (h2 : ∀ x, HasDerivAt ψ' (ψ'' x) x)
    (hL2 : ∀ x, |ψ'' x| ≤ (L2Hi : ℝ) / Sr)
    (uI : Int) (psiU FU : Iv) (restNodes : List Int) (restTags : List Nat) (acc totalUb : Int)
    (hevalU : psiU.mem (ψ ((uI : ℝ) / (D : ℝ))) ∧ FU.mem (F ((uI : ℝ) / (D : ℝ))))
    (hevalR : ∀ vI ∈ restNodes,
      (eval vI).1.mem (ψ ((vI : ℝ) / (D : ℝ))) ∧ (eval vI).2.mem (F ((vI : ℝ) / (D : ℝ))))
    (hcheck : checkChainAux eval D L2Hi uI psiU FU restNodes restTags acc = some totalUb) :
    (acc : ℝ) / Sr + ∫ x in ((uI : ℝ) / (D : ℝ))..((restNodes.getLastD uI : ℝ) / (D : ℝ)), max 0 (ψ x) ≤
    (totalUb : ℝ) / Sr := by
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hSr : (0 : ℝ) < Sr := Sr_pos
  have hcont : Continuous (fun x => max (0 : ℝ) (ψ x)) :=
    continuous_const.sup (continuous_iff_continuousAt.mpr fun x => (h1 x).continuousAt)
  induction restNodes generalizing uI psiU FU restTags acc with
  | nil =>
    cases restTags with
    | nil =>
      simp only [checkChainAux, Option.some.injEq] at hcheck
      subst hcheck
      simp
    | cons _ _ => simp [checkChainAux] at hcheck
  | cons vI vs ih =>
    cases restTags with
    | nil => simp [checkChainAux] at hcheck
    | cons tag ts =>
      dsimp only [checkChainAux] at hcheck
      simp only [forcePairIv_eq, forceInt_eq] at hcheck
      split_ifs at hcheck with huv htag1 hpos htag0 hneg
      · -- Tag 1 (Pos)
        have hv_mem := hevalR vI (by simp)
        set u : ℝ := (uI : ℝ) / (D : ℝ)
        set v : ℝ := (vI : ℝ) / (D : ℝ)
        have huvR : u ≤ v := div_le_div_of_nonneg_right (by exact_mod_cast huv.le) hDR.le
        have herr : ((L2Hi : ℝ) / Sr) / 8 * (v - u) ^ 2 ≤
            (cdiv (L2Hi * (vI - uI) * (vI - uI)) (8 * D * D) : ℝ) / Sr := by
          have hc := div_le_cdiv (L2Hi * (vI - uI) * (vI - uI)) (8 * D * D) (mul_pos (mul_pos (by decide) hD) hD)
          have heq : ((L2Hi : ℝ) / Sr) / 8 * (v - u) ^ 2 =
              (((L2Hi * (vI - uI) * (vI - uI) : Int) : ℝ) / ((8 * D * D : Int) : ℝ)) / Sr := by
            unfold u v; push_cast; field_simp [hDR.ne', hSr.ne']
          rw [heq]; exact div_le_div_of_nonneg_right hc hSr.le
        have hmin : (cdiv (L2Hi * (vI - uI) * (vI - uI)) (8 * D * D) : ℝ) / Sr ≤ min (ψ u) (ψ v) := by
          have hp1 : (cdiv (L2Hi * (vI - uI) * (vI - uI)) (8 * D * D) : ℝ) / Sr ≤ (psiU.1 : ℝ) / Sr :=
            div_le_div_of_nonneg_right (by exact_mod_cast le_trans hpos (min_le_left _ _)) hSr.le
          have hp2 : (cdiv (L2Hi * (vI - uI) * (vI - uI)) (8 * D * D) : ℝ) / Sr ≤ ((eval vI).1.1 : ℝ) / Sr :=
            div_le_div_of_nonneg_right (by exact_mod_cast le_trans hpos (min_le_right _ _)) hSr.le
          exact le_min (le_trans hp1 hevalU.1.1) (le_trans hp2 hv_mem.1.1)
        have hint_step : ∫ x in u..v, max 0 (ψ x) = F v - F u :=
          integral_max_pos_of_secant huvR hL2_nonneg
            (fun x _ => hF x) (fun x _ => h1 x) (fun x _ => h2 x)
            (fun x _ => (abs_le.mp (hL2 x)).2) (le_trans herr hmin)
        have hstep_ub : ∫ x in u..v, max 0 (ψ x) ≤ (((eval vI).2.2 - FU.1 : Int) : ℝ) / Sr := by
          rw [hint_step]; simp only [Int.cast_sub, sub_div]; linarith [hv_mem.2.2, hevalU.2.1]
        have hrec := ih vI (eval vI).1 (eval vI).2 ts (acc + ((eval vI).2.2 - FU.1))
          hv_mem (fun w hw => hevalR w (by simp [hw])) hcheck
        have hlast : (vI :: vs).getLastD uI = vs.getLastD vI := by
          cases vs <;> simp [List.getLastD]
        rw [hlast, ← intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable u v) (hcont.intervalIntegrable v _)]
        simp only [Int.cast_add, add_div] at hrec
        linarith
      · -- Tag 0 (Neg)
        have hv_mem := hevalR vI (by simp)
        set u : ℝ := (uI : ℝ) / (D : ℝ)
        set v : ℝ := (vI : ℝ) / (D : ℝ)
        have huvR : u ≤ v := div_le_div_of_nonneg_right (by exact_mod_cast huv.le) hDR.le
        have herr : ((L2Hi : ℝ) / Sr) / 8 * (v - u) ^ 2 ≤
            (cdiv (L2Hi * (vI - uI) * (vI - uI)) (8 * D * D) : ℝ) / Sr := by
          have hc := div_le_cdiv (L2Hi * (vI - uI) * (vI - uI)) (8 * D * D) (mul_pos (mul_pos (by decide) hD) hD)
          have heq : ((L2Hi : ℝ) / Sr) / 8 * (v - u) ^ 2 =
              (((L2Hi * (vI - uI) * (vI - uI) : Int) : ℝ) / ((8 * D * D : Int) : ℝ)) / Sr := by
            unfold u v; push_cast; field_simp [hDR.ne', hSr.ne']
          rw [heq]; exact div_le_div_of_nonneg_right hc hSr.le
        have hmax : max (ψ u) (ψ v) ≤ -((cdiv (L2Hi * (vI - uI) * (vI - uI)) (8 * D * D) : ℝ) / Sr) := by
          have hp1 : (psiU.2 : ℝ) / Sr ≤ -((cdiv (L2Hi * (vI - uI) * (vI - uI)) (8 * D * D) : ℝ) / Sr) := by
            rw [← neg_div]
            exact div_le_div_of_nonneg_right (by exact_mod_cast le_trans (le_max_left _ _) hneg) hSr.le
          have hp2 : ((eval vI).1.2 : ℝ) / Sr ≤ -((cdiv (L2Hi * (vI - uI) * (vI - uI)) (8 * D * D) : ℝ) / Sr) := by
            rw [← neg_div]
            exact div_le_div_of_nonneg_right (by exact_mod_cast le_trans (le_max_right _ _) hneg) hSr.le
          exact max_le (le_trans hevalU.1.2 hp1) (le_trans hv_mem.1.2 hp2)
        have hint_step : ∫ x in u..v, max 0 (ψ x) = 0 :=
          integral_max_neg_of_secant huvR hL2_nonneg
            (fun x _ => h1 x) (fun x _ => h2 x) (fun x _ => (abs_le.mp (hL2 x)).1) (by linarith)
        have hrec := ih vI (eval vI).1 (eval vI).2 ts acc
          hv_mem (fun w hw => hevalR w (by simp [hw])) hcheck
        have hlast : (vI :: vs).getLastD uI = vs.getLastD vI := by
          cases vs <;> simp [List.getLastD]
        rw [hlast, ← intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable u v) (hcont.intervalIntegrable v _), hint_step, zero_add]
        exact hrec
      · -- Tag 2 (Mix)
        have hv_mem := hevalR vI (by simp)
        set u : ℝ := (uI : ℝ) / (D : ℝ)
        set v : ℝ := (vI : ℝ) / (D : ℝ)
        have huvR : u ≤ v := div_le_div_of_nonneg_right (by exact_mod_cast huv.le) hDR.le
        set errHi := cdiv (L2Hi * (vI - uI) * (vI - uI)) (8 * D * D)
        set ubVal := max 0 (max psiU.2 (eval vI).1.2 + errHi)
        have herr : ((L2Hi : ℝ) / Sr) / 8 * (v - u) ^ 2 ≤ (errHi : ℝ) / Sr := by
          have hc := div_le_cdiv (L2Hi * (vI - uI) * (vI - uI)) (8 * D * D) (mul_pos (mul_pos (by decide) hD) hD)
          have heq : ((L2Hi : ℝ) / Sr) / 8 * (v - u) ^ 2 =
              (((L2Hi * (vI - uI) * (vI - uI) : Int) : ℝ) / ((8 * D * D : Int) : ℝ)) / Sr := by
            unfold u v; push_cast; field_simp [hDR.ne', hSr.ne']
          rw [heq]; exact div_le_div_of_nonneg_right hc hSr.le
        have hB0 : 0 ≤ (ubVal : ℝ) / Sr :=
          div_nonneg (by exact_mod_cast le_max_left (0 : Int) _) hSr.le
        have hB : max (ψ u) (ψ v) + ((L2Hi : ℝ) / Sr) / 8 * (v - u) ^ 2 ≤ (ubVal : ℝ) / Sr := by
          have hm1 : ψ u ≤ (psiU.2 : ℝ) / Sr := hevalU.1.2
          have hm2 : ψ v ≤ ((eval vI).1.2 : ℝ) / Sr := hv_mem.1.2
          have h1 : (psiU.2 : ℝ) / Sr + (errHi : ℝ) / Sr ≤ (ubVal : ℝ) / Sr := by
            rw [← add_div]
            have hi : psiU.2 + errHi ≤ ubVal := by unfold ubVal; omega
            exact div_le_div_of_nonneg_right (by exact_mod_cast hi) hSr.le
          have h2 : ((eval vI).1.2 : ℝ) / Sr + (errHi : ℝ) / Sr ≤ (ubVal : ℝ) / Sr := by
            rw [← add_div]
            have hi : (eval vI).1.2 + errHi ≤ ubVal := by unfold ubVal; omega
            exact div_le_div_of_nonneg_right (by exact_mod_cast hi) hSr.le
          have hmax : max (ψ u) (ψ v) ≤ (ubVal : ℝ) / Sr - (errHi : ℝ) / Sr :=
            max_le (by linarith) (by linarith)
          linarith
        have hint_step : ∫ x in u..v, max 0 (ψ x) ≤ (v - u) * ((ubVal : ℝ) / Sr) :=
          integral_max_mix_of_secant huvR hL2_nonneg
            (fun x _ => h1 x) (fun x _ => h2 x) (fun x _ => (abs_le.mp (hL2 x)).1) hB0 hB
        have hstep_ub : ∫ x in u..v, max 0 (ψ x) ≤ (cdiv (ubVal * (vI - uI)) D : ℝ) / Sr := by
          have hc := div_le_cdiv (ubVal * (vI - uI)) D hD
          calc ∫ x in u..v, max 0 (ψ x) ≤ (v - u) * ((ubVal : ℝ) / Sr) := hint_step
            _ = (((ubVal * (vI - uI) : Int) : ℝ) / (D : ℝ)) / Sr := by
                unfold u v; push_cast; field_simp [hDR.ne', hSr.ne']
            _ ≤ (cdiv (ubVal * (vI - uI)) D : ℝ) / Sr := div_le_div_of_nonneg_right hc hSr.le
        have hrec := ih vI (eval vI).1 (eval vI).2 ts (acc + cdiv (ubVal * (vI - uI)) D)
          hv_mem (fun w hw => hevalR w (by simp [hw])) hcheck
        have hlast : (vI :: vs).getLastD uI = vs.getLastD vI := by
          cases vs <;> simp [List.getLastD]
        rw [hlast, ← intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable u v) (hcont.intervalIntegrable v _)]
        simp only [Int.cast_add, add_div] at hrec
        linarith

private lemma checkChain_sound
    {F ψ ψ' ψ'' : ℝ → ℝ} {eval : Int → Iv × Iv} {D L2Hi aExp bExp : Int}
    (hD : 0 < D) (hL2_nonneg : 0 ≤ (L2Hi : ℝ) / Sr)
    (hF : ∀ x, HasDerivAt F (ψ x) x)
    (h1 : ∀ x, HasDerivAt ψ (ψ' x) x)
    (h2 : ∀ x, HasDerivAt ψ' (ψ'' x) x)
    (hL2 : ∀ x, |ψ'' x| ≤ (L2Hi : ℝ) / Sr)
    (nodes : List Int) (tags : List Nat) (totalUb : Int)
    (heval : ∀ vI ∈ nodes,
      (eval vI).1.mem (ψ ((vI : ℝ) / (D : ℝ))) ∧ (eval vI).2.mem (F ((vI : ℝ) / (D : ℝ))))
    (hcheck : checkChain eval D L2Hi aExp bExp nodes tags = some totalUb) :
    ∫ x in (aExp : ℝ)..(bExp : ℝ), max 0 (ψ x) ≤ (totalUb : ℝ) / Sr := by
  cases nodes with
  | nil => simp [checkChain] at hcheck
  | cons x0 rest =>
    dsimp only [checkChain] at hcheck
    simp only [forcePairIv_eq] at hcheck
    split_ifs at hcheck with hend
    simp only [Bool.and_eq_true, beq_iff_eq] at hend
    have hDR : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
    have hx0 : (x0 : ℝ) / (D : ℝ) = (aExp : ℝ) := by rw [hend.1]; push_cast; field_simp [hDR]
    have hlast : (rest.getLastD x0 : ℝ) / (D : ℝ) = (bExp : ℝ) := by rw [hend.2]; push_cast; field_simp [hDR]
    have haux := checkChainAux_sound hD hL2_nonneg hF h1 h2 hL2 x0 (eval x0).1 (eval x0).2
      rest tags 0 totalUb (heval x0 (by simp)) (fun v hv => heval v (by simp [hv])) hcheck
    rw [hx0, hlast] at haux
    simpa using haux

/-- MASTER SOUNDNESS THEOREM: any certificate passing `verifyCert c targetNum targetDen = true`
    rigorously proves `(targetNum : ℝ) / (targetDen : ℝ) ≤ Ω` for all `f` with `E(M_f) ∈ [c.h1, c.h2]`! -/
theorem verifyCert_sound (c : CertData) (targetNum targetDen : Int)
    (htDen : 0 < targetDen) (hver : verifyCert c targetNum targetDen = true)
    {f : ℝ → ℝ} {Ω : ℝ} (hf : ValidProfile f)
    (hΩ : ∀ x ∈ Icc (-2 : ℝ) 2, overlap f x ≤ Ω)
    (hEM_lo : c.h1 ≤ (∫ x in (-2 : ℝ)..2, x * overlap f x))
    (hEM_hi : (∫ x in (-2 : ℝ)..2, x * overlap f x) ≤ c.h2) :
    (targetNum : ℝ) / (targetDen : ℝ) ≤ Ω := by
  dsimp only [verifyCert] at hver
  simp only [forceInt_eq, forceIv_eq, forcePairIvList_eq] at hver
  split_ifs at hver with hpre
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or, Bool.not_eq_false] at hpre
  rcases hpre with ⟨⟨hsigns, hscale⟩, hargs⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hsigns hscale hargs
  rcases hsigns with ⟨⟨⟨⟨⟨⟨⟨hhDen, halpha⟩, hglo⟩, hghi⟩, hdM⟩, hdF⟩, hcosSigns⟩, hsinSigns⟩
  rcases hscale with ⟨⟨hscaleM, hscaleF⟩, hscaleFD⟩
  rcases hargs with ⟨⟨⟨hargSincC, hargSincS⟩, hargNodesM⟩, hargNodesF⟩
  have hc : c.validSigns := ⟨hhDen, halpha, hglo, hghi, hcosSigns, hsinSigns⟩
  set stepScaleM := S / (FREQ_D * c.dM)
  set stepScaleF := S / (FREQ_D * c.dF)
  set aCosList := c.cosTerms.map fun k => (k, computeACosFIv k)
  set aSinList := c.sinTerms.map fun j => (j, computeASinFSIv j)
  cases hM : checkChain (evalMNode c stepScaleM (computeLinMNum c) (computeLinMDen c))
      c.dM (computeL2MHi c) (-2) 2 c.nodesM c.tagsM with
  | none => simp [hM] at hver
  | some intMUb =>
    cases hF : checkChain (evalFNode c stepScaleF aCosList aSinList)
        c.dF (computeL2FHi aCosList aSinList) (-1) 1 c.nodesF c.tagsF with
    | none => simp [hM, hF] at hver
    | some intFUb =>
      simp only [hM, hF, Bool.and_eq_true, decide_eq_true_eq] at hver
      rcases hver with ⟨hMpos, hineq⟩
      have hL2M_ge := computeL2MHi_ge c hc
      have hL2M_nonneg : 0 ≤ (computeL2MHi c : ℝ) / Sr := le_trans (by
        unfold L2MR
        have hc0 : 0 ≤ (c.cosTerms.map fun k => |k.lamR| * k.xiR ^ 2).sum :=
          List.sum_nonneg fun x hx => by
            rcases List.mem_map.mp hx with ⟨k, _, rfl⟩; positivity
        have hs0 : 0 ≤ (c.sinTerms.map fun j => |j.muR| * j.etR ^ 2).sum :=
          List.sum_nonneg fun x hx => by
            rcases List.mem_map.mp hx with ⟨j, _, rfl⟩; positivity
        linarith [abs_nonneg c.alphaR]) hL2M_ge
      have hintM_ub : ∫ x in (-2 : ℝ)..2, max 0 (PsiM c x) ≤ (intMUb : ℝ) / Sr := by
        have h := checkChain_sound hdM hL2M_nonneg (hasDerivAt_FM c hc) (hasDerivAt_PsiM c)
          (hasDerivAt_PsiM' c) (fun x => le_trans (abs_PsiM''_le c x) hL2M_ge)
          c.nodesM c.tagsM intMUb (fun xI hxI =>
            evalMNode_mem c hc hdM stepScaleM hscaleM xI (hargNodesM xI hxI).1 (hargNodesM xI hxI).2) hM
        simpa using h
      have haCos_mem : ∀ p ∈ aCosList, p.2.mem p.1.aCosF := by
        intro p hp
        rcases List.mem_map.mp hp with ⟨k, hk, rfl⟩
        exact computeACosFIv_mem k (hc.2.2.2.2.1 k hk).1 hscaleFD (hargSincC k hk)
      have haSin_mem : ∀ p ∈ aSinList, p.2.mem p.1.aSinF := by
        intro p hp
        rcases List.mem_map.mp hp with ⟨j, hj, rfl⟩
        exact computeASinFSIv_mem j (hc.2.2.2.2.2 j hj) hscaleFD (hargSincS j hj)
      have haCos_fst : aCosList.map Prod.fst = c.cosTerms := by simp [aCosList, Function.comp_def]
      have haSin_fst : aSinList.map Prod.fst = c.sinTerms := by simp [aSinList, Function.comp_def]
      have hL2F_ge := computeL2FHi_ge c aCosList aSinList haCos_fst haSin_fst haCos_mem haSin_mem
      have hL2F_nonneg : 0 ≤ (computeL2FHi aCosList aSinList : ℝ) / Sr := le_trans (by
        unfold L2FR
        have hc0 : 0 ≤ (c.cosTerms.map fun k => (|k.aCosF| + |k.aSinF|) * k.xiR ^ 2).sum :=
          List.sum_nonneg fun x hx => by
            rcases List.mem_map.mp hx with ⟨k, _, rfl⟩; positivity
        have hs0 : 0 ≤ (c.sinTerms.map fun j => |j.aSinF| * j.etR ^ 2).sum :=
          List.sum_nonneg fun x hx => by
            rcases List.mem_map.mp hx with ⟨j, _, rfl⟩; positivity
        linarith) hL2F_ge
      have hintF_ub : ∫ t in (-1 : ℝ)..1, max 0 (PsiF c t) ≤ (intFUb : ℝ) / Sr := by
        have h := checkChain_sound hdF hL2F_nonneg (hasDerivAt_FF c hc) (hasDerivAt_PsiF c)
          (hasDerivAt_PsiF' c) (fun t => le_trans (abs_PsiF''_le c t) hL2F_ge)
          c.nodesF c.tagsF intFUb (fun tI htI =>
            evalFNode_mem c hc hdF stepScaleF hscaleF aCosList aSinList
              haCos_fst haSin_fst haCos_mem haSin_mem tI (hargNodesF tI htI).1 (hargNodesF tI htI).2) hF
        simpa using h
      have hrhs_mem := computeRhsIv_mem c hhDen
      have hdual := continuous_dual_ineq c hc hf hΩ hEM_lo hEM_hi
      have hΩ_nonneg : 0 ≤ Ω := le_trans (overlap_nonneg hf 0) (hΩ 0 (by norm_num))
      have hSr : (0 : ℝ) < Sr := Sr_pos
      have hMposR : (0 : ℝ) < (intMUb : ℝ) / Sr := div_pos (by exact_mod_cast hMpos) hSr
      have htDenR : (0 : ℝ) < (targetDen : ℝ) := by exact_mod_cast htDen
      have hineqR : (targetNum : ℝ) * ((intMUb : ℝ) / Sr) ≤
          (-((computeRhsIv c).2 : ℝ) / Sr - (intFUb : ℝ) / Sr) * (targetDen : ℝ) := by
        have hcast : ((targetNum * intMUb : Int) : ℝ) ≤ (((-(computeRhsIv c).2 - intFUb) * targetDen : Int) : ℝ) := by
          exact_mod_cast hineq
        have hdiv := div_le_div_of_nonneg_right hcast hSr.le
        push_cast at hdiv
        linarith [show (targetNum : ℝ) * (intMUb : ℝ) / Sr = (targetNum : ℝ) * ((intMUb : ℝ) / Sr) by ring,
                  show (-(computeRhsIv c).2 - (intFUb : ℝ)) * (targetDen : ℝ) / Sr =
                    (-((computeRhsIv c).2 : ℝ) / Sr - (intFUb : ℝ) / Sr) * (targetDen : ℝ) by ring]
      have hchain : -(((computeRhsIv c).2 : ℝ) / Sr) - (intFUb : ℝ) / Sr ≤ Ω * ((intMUb : ℝ) / Sr) := by
        have h1 : Ω * (∫ x in (-2 : ℝ)..2, max 0 (PsiM c x)) ≤ Ω * ((intMUb : ℝ) / Sr) :=
          mul_le_mul_of_nonneg_left hintM_ub hΩ_nonneg
        linarith [hrhs_mem.2, hintF_ub, hdual, h1]
      have hnegd : -((computeRhsIv c).2 : ℝ) / Sr = -(((computeRhsIv c).2 : ℝ) / Sr) := neg_div _ _
      rw [hnegd] at hineqR
      have hmul : (targetNum : ℝ) * ((intMUb : ℝ) / Sr) ≤ Ω * ((intMUb : ℝ) / Sr) * (targetDen : ℝ) := by
        nlinarith
      rw [div_le_iff₀ htDenR]
      nlinarith

/-! ### Soundness of Modular Segment Verifier -/

theorem checkSegM_sound (c : CertData) (uExp vExp : Int) (nodes : List Int) (tags : List Nat) (ub : Int)
    (h : checkSegM c uExp vExp nodes tags ub = true) :
    ∫ x in ((uExp : ℝ) / (c.dM : ℝ))..((vExp : ℝ) / (c.dM : ℝ)), max 0 (PsiM c x) ≤ (ub : ℝ) / Sr := by
  dsimp only [checkSegM] at h
  simp only [forceInt_eq, forcePairIv_eq] at h
  split_ifs at h with hpre
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or, Bool.not_eq_false] at hpre
  rcases hpre with ⟨⟨hsigns, hscaleM⟩, hargsM⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hsigns hscaleM hargsM
  rcases hsigns with ⟨⟨⟨⟨⟨⟨hhDen, halpha⟩, hglo⟩, hghi⟩, hdM⟩, hcosSigns⟩, hsinSigns⟩
  have hc : c.validSigns := ⟨hhDen, halpha, hglo, hghi, hcosSigns, hsinSigns⟩
  cases nodes with
  | nil => simp at h
  | cons x0 rest =>
    dsimp only at h
    split_ifs at h with hend
    simp only [Bool.and_eq_true, beq_iff_eq] at hend
    set stepScaleM := S / (FREQ_D * c.dM)
    cases hres : checkChainAux (evalMNode c stepScaleM (computeLinMNum c) (computeLinMDen c))
        c.dM (computeL2MHi c) x0
        (evalMNode c stepScaleM (computeLinMNum c) (computeLinMDen c) x0).1
        (evalMNode c stepScaleM (computeLinMNum c) (computeLinMDen c) x0).2 rest tags 0 with
    | none => simp [hres] at h
    | some tot =>
      simp only [hres, decide_eq_true_eq] at h
      have hL2M_ge := computeL2MHi_ge c hc
      have hL2M_nonneg : 0 ≤ (computeL2MHi c : ℝ) / Sr := le_trans (by
        unfold L2MR
        have hc0 : 0 ≤ (c.cosTerms.map fun k => |k.lamR| * k.xiR ^ 2).sum :=
          List.sum_nonneg fun x hx => by rcases List.mem_map.mp hx with ⟨k, _, rfl⟩; positivity
        have hs0 : 0 ≤ (c.sinTerms.map fun j => |j.muR| * j.etR ^ 2).sum :=
          List.sum_nonneg fun x hx => by rcases List.mem_map.mp hx with ⟨j, _, rfl⟩; positivity
        linarith [abs_nonneg c.alphaR]) hL2M_ge
      have haux := checkChainAux_sound hdM hL2M_nonneg (hasDerivAt_FM c hc) (hasDerivAt_PsiM c)
        (hasDerivAt_PsiM' c) (fun x => le_trans (abs_PsiM''_le c x) hL2M_ge)
        x0 _ _ rest tags 0 tot
        (evalMNode_mem c hc hdM stepScaleM hscaleM x0 (hargsM x0 (by simp)).1 (hargsM x0 (by simp)).2)
        (fun vI hvI => evalMNode_mem c hc hdM stepScaleM hscaleM vI
          (hargsM vI (by simp [hvI])).1 (hargsM vI (by simp [hvI])).2) hres
      rw [hend.2, hend.1] at haux
      have htot : (tot : ℝ) / Sr ≤ (ub : ℝ) / Sr := div_le_div_of_nonneg_right (by exact_mod_cast h) Sr_pos.le
      simp only [Int.cast_zero, zero_div, zero_add] at haux
      linarith

theorem checkSegF_sound (c : CertData) (uExp vExp : Int) (nodes : List Int) (tags : List Nat) (ub : Int)
    (h : checkSegF c uExp vExp nodes tags ub = true) :
    ∫ t in ((uExp : ℝ) / (c.dF : ℝ))..((vExp : ℝ) / (c.dF : ℝ)), max 0 (PsiF c t) ≤ (ub : ℝ) / Sr := by
  dsimp only [checkSegF] at h
  simp only [forceInt_eq, forcePairIv_eq, forcePairIvList_eq] at h
  split_ifs at h with hpre
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or, Bool.not_eq_false] at hpre
  rcases hpre with ⟨⟨hsigns, hscale⟩, hargs⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hsigns hscale hargs
  rcases hsigns with ⟨⟨⟨⟨⟨⟨hhDen, halpha⟩, hglo⟩, hghi⟩, hdF⟩, hcosSigns⟩, hsinSigns⟩
  rcases hscale with ⟨hscaleF, hscaleFD⟩
  rcases hargs with ⟨⟨hargSincC, hargSincS⟩, hargsF⟩
  have hc : c.validSigns := ⟨hhDen, halpha, hglo, hghi, hcosSigns, hsinSigns⟩
  set stepScaleF := S / (FREQ_D * c.dF)
  set aCosList := c.cosTerms.map fun k => (k, computeACosFIv k)
  set aSinList := c.sinTerms.map fun j => (j, computeASinFSIv j)
  cases nodes with
  | nil => simp at h
  | cons t0 rest =>
    dsimp only at h
    split_ifs at h with hend
    simp only [Bool.and_eq_true, beq_iff_eq] at hend
    cases hres : checkChainAux (evalFNode c stepScaleF aCosList aSinList)
        c.dF (computeL2FHi aCosList aSinList) t0
        (evalFNode c stepScaleF aCosList aSinList t0).1
        (evalFNode c stepScaleF aCosList aSinList t0).2 rest tags 0 with
    | none => simp [hres] at h
    | some tot =>
      simp only [hres, decide_eq_true_eq] at h
      have haCos_mem : ∀ p ∈ aCosList, p.2.mem p.1.aCosF := by
        intro p hp; rcases List.mem_map.mp hp with ⟨k, hk, rfl⟩
        exact computeACosFIv_mem k (hc.2.2.2.2.1 k hk).1 hscaleFD (hargSincC k hk)
      have haSin_mem : ∀ p ∈ aSinList, p.2.mem p.1.aSinF := by
        intro p hp; rcases List.mem_map.mp hp with ⟨j, hj, rfl⟩
        exact computeASinFSIv_mem j (hc.2.2.2.2.2 j hj) hscaleFD (hargSincS j hj)
      have haCos_fst : aCosList.map Prod.fst = c.cosTerms := by simp [aCosList, Function.comp_def]
      have haSin_fst : aSinList.map Prod.fst = c.sinTerms := by simp [aSinList, Function.comp_def]
      have hL2F_ge := computeL2FHi_ge c aCosList aSinList haCos_fst haSin_fst haCos_mem haSin_mem
      have hL2F_nonneg : 0 ≤ (computeL2FHi aCosList aSinList : ℝ) / Sr := le_trans (by
        unfold L2FR
        have hc0 : 0 ≤ (c.cosTerms.map fun k => (|k.aCosF| + |k.aSinF|) * k.xiR ^ 2).sum :=
          List.sum_nonneg fun x hx => by rcases List.mem_map.mp hx with ⟨k, _, rfl⟩; positivity
        have hs0 : 0 ≤ (c.sinTerms.map fun j => |j.aSinF| * j.etR ^ 2).sum :=
          List.sum_nonneg fun x hx => by rcases List.mem_map.mp hx with ⟨j, _, rfl⟩; positivity
        linarith) hL2F_ge
      have haux := checkChainAux_sound hdF hL2F_nonneg (hasDerivAt_FF c hc) (hasDerivAt_PsiF c)
        (hasDerivAt_PsiF' c) (fun t => le_trans (abs_PsiF''_le c t) hL2F_ge)
        t0 _ _ rest tags 0 tot
        (evalFNode_mem c hc hdF stepScaleF hscaleF aCosList aSinList haCos_fst haSin_fst haCos_mem haSin_mem
          t0 (hargsF t0 (by simp)).1 (hargsF t0 (by simp)).2)
        (fun vI hvI => evalFNode_mem c hc hdF stepScaleF hscaleF aCosList aSinList haCos_fst haSin_fst haCos_mem haSin_mem
          vI (hargsF vI (by simp [hvI])).1 (hargsF vI (by simp [hvI])).2) hres
      rw [hend.2, hend.1] at haux
      have htot : (tot : ℝ) / Sr ≤ (ub : ℝ) / Sr := div_le_div_of_nonneg_right (by exact_mod_cast h) Sr_pos.le
      simp only [Int.cast_zero, zero_div, zero_add] at haux
      linarith

lemma seg_combine_M {c : CertData} {a b d : ℝ} {u1 u2 : Int}
    (h1 : ∫ x in a..b, max 0 (PsiM c x) ≤ (u1 : ℝ) / Sr)
    (h2 : ∫ x in b..d, max 0 (PsiM c x) ≤ (u2 : ℝ) / Sr) :
    ∫ x in a..d, max 0 (PsiM c x) ≤ ((u1 + u2 : Int) : ℝ) / Sr := by
  have hcont : Continuous (fun x => max (0 : ℝ) (PsiM c x)) :=
    continuous_const.sup (continuous_iff_continuousAt.mpr fun x => (hasDerivAt_PsiM c x).continuousAt)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable a b) (hcont.intervalIntegrable b d)]
  simp only [Int.cast_add, add_div]
  linarith

lemma seg_combine_F {c : CertData} {a b d : ℝ} {u1 u2 : Int}
    (h1 : ∫ t in a..b, max 0 (PsiF c t) ≤ (u1 : ℝ) / Sr)
    (h2 : ∫ t in b..d, max 0 (PsiF c t) ≤ (u2 : ℝ) / Sr) :
    ∫ t in a..d, max 0 (PsiF c t) ≤ ((u1 + u2 : Int) : ℝ) / Sr := by
  have hcont : Continuous (fun t => max (0 : ℝ) (PsiF c t)) :=
    continuous_const.sup (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_PsiF c t).continuousAt)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable a b) (hcont.intervalIntegrable b d)]
  simp only [Int.cast_add, add_div]
  linarith

theorem verifyCertSummary_sound (c : CertData) (intMUb intFUb targetNum targetDen : Int)
    (htDen : 0 < targetDen)
    (hsum : checkCertSummary c intMUb intFUb targetNum targetDen = true)
    (hintM_ub : ∫ x in (-2 : ℝ)..2, max 0 (PsiM c x) ≤ (intMUb : ℝ) / Sr)
    (hintF_ub : ∫ t in (-1 : ℝ)..1, max 0 (PsiF c t) ≤ (intFUb : ℝ) / Sr)
    {f : ℝ → ℝ} {Ω : ℝ} (hf : ValidProfile f)
    (hΩ : ∀ x ∈ Icc (-2 : ℝ) 2, overlap f x ≤ Ω)
    (hEM_lo : c.h1 ≤ (∫ x in (-2 : ℝ)..2, x * overlap f x))
    (hEM_hi : (∫ x in (-2 : ℝ)..2, x * overlap f x) ≤ c.h2) :
    (targetNum : ℝ) / (targetDen : ℝ) ≤ Ω := by
  dsimp only [checkCertSummary] at hsum
  simp only [forceIv_eq] at hsum
  split_ifs at hsum with hpre
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hpre hsum
  rcases hpre with ⟨⟨⟨⟨⟨hhDen, halpha⟩, hglo⟩, hghi⟩, hcosSigns⟩, hsinSigns⟩
  rcases hsum with ⟨hMpos, hineq⟩
  have hc : c.validSigns := ⟨hhDen, halpha, hglo, hghi, hcosSigns, hsinSigns⟩
  have hrhs_mem := computeRhsIv_mem c hhDen
  have hdual := continuous_dual_ineq c hc hf hΩ hEM_lo hEM_hi
  have hΩ_nonneg : 0 ≤ Ω := le_trans (overlap_nonneg hf 0) (hΩ 0 (by norm_num))
  have hSr : (0 : ℝ) < Sr := Sr_pos
  have hMposR : (0 : ℝ) < (intMUb : ℝ) / Sr := div_pos (by exact_mod_cast hMpos) hSr
  have htDenR : (0 : ℝ) < (targetDen : ℝ) := by exact_mod_cast htDen
  have hineqR : (targetNum : ℝ) * ((intMUb : ℝ) / Sr) ≤
      (-((computeRhsIv c).2 : ℝ) / Sr - (intFUb : ℝ) / Sr) * (targetDen : ℝ) := by
    have hcast : ((targetNum * intMUb : Int) : ℝ) ≤ (((-(computeRhsIv c).2 - intFUb) * targetDen : Int) : ℝ) := by
      exact_mod_cast hineq
    have hdiv := div_le_div_of_nonneg_right hcast hSr.le
    push_cast at hdiv
    linarith [show (targetNum : ℝ) * (intMUb : ℝ) / Sr = (targetNum : ℝ) * ((intMUb : ℝ) / Sr) by ring,
              show (-(computeRhsIv c).2 - (intFUb : ℝ)) * (targetDen : ℝ) / Sr =
                (-((computeRhsIv c).2 : ℝ) / Sr - (intFUb : ℝ) / Sr) * (targetDen : ℝ) by ring]
  have hchain : -(((computeRhsIv c).2 : ℝ) / Sr) - (intFUb : ℝ) / Sr ≤ Ω * ((intMUb : ℝ) / Sr) := by
    have h1 : Ω * (∫ x in (-2 : ℝ)..2, max 0 (PsiM c x)) ≤ Ω * ((intMUb : ℝ) / Sr) :=
      mul_le_mul_of_nonneg_left hintM_ub hΩ_nonneg
    linarith [hrhs_mem.2, hintF_ub, hdual, h1]
  have hnegd : -((computeRhsIv c).2 : ℝ) / Sr = -(((computeRhsIv c).2 : ℝ) / Sr) := neg_div _ _
  rw [hnegd] at hineqR
  have hmul : (targetNum : ℝ) * ((intMUb : ℝ) / Sr) ≤ Ω * ((intMUb : ℝ) / Sr) * (targetDen : ℝ) := by
    nlinarith
  rw [div_le_iff₀ htDenR]
  nlinarith

end Erdos36
