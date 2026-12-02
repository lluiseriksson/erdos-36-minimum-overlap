/-!
# Pure-Core Fixed-Point Integer Interval Arithmetic for `sin` and `cos`

Zero-Mathlib computable core (`Init` only) at binary fixed-point scale `S = 2^50`.
Soundness against `Real.sin` / `Real.cos` is proved in `Erdos36.TrigEnclosure`.
-/

namespace Erdos36

def S_nat : Nat := 2 ^ 50
def S : Int := (S_nat : Int)

theorem S_pos : (0 : Int) < S := by decide

/-- Closed integer interval `[lo, hi]` representing `[lo / 2^50, hi / 2^50] ⊆ ℝ`. -/
abbrev Iv := Int × Int

/-- Kernel call-by-value combinators: force an `Int` / `Iv` to WHNF constructor form before
    passing it to a continuation, preventing exponential call-by-name duplication in `decide`. -/
@[noinline] def forceNat {α : Type u} (x : Nat) (k : Nat → α) : α :=
  match x with
  | 0 => k 0
  | n + 1 => k (n + 1)

@[noinline] def forceInt {α : Type u} (x : Int) (k : Int → α) : α :=
  match x with
  | Int.ofNat n => forceNat n fun m => k (Int.ofNat m)
  | Int.negSucc n => forceNat n fun m => k (Int.negSucc m)

@[noinline] def forceIv {α : Type u} (iv : Iv) (k : Iv → α) : α :=
  match iv with
  | (a, b) => forceInt a fun a' => forceInt b fun b' => k (a', b')

@[noinline] def forcePairIv {α : Type u} (p : Iv × Iv) (k : Iv → Iv → α) : α :=
  match p with
  | (u, v) => forceIv u fun u' => forceIv v fun v' => k u' v'

@[simp] theorem forceNat_eq {α : Type u} (x : Nat) (k : Nat → α) : forceNat x k = k x := by
  cases x <;> rfl

@[simp] theorem forceInt_eq {α : Type u} (x : Int) (k : Int → α) : forceInt x k = k x := by
  cases x <;> simp only [forceInt, forceNat_eq]

@[simp] theorem forceIv_eq {α : Type u} (iv : Iv) (k : Iv → α) : forceIv iv k = k iv := by
  cases iv with | mk a b => simp only [forceIv, forceInt_eq]

@[simp] theorem forcePairIv_eq {α : Type u} (p : Iv × Iv) (k : Iv → Iv → α) : forcePairIv p k = k p.1 p.2 := by
  cases p with | mk u v => simp only [forcePairIv, forceIv_eq]

/-- Exact floor division `⌊a / b⌋` for `b > 0` (uses Euclidean `Int.ediv`, equal to floor for `b > 0`). -/
def fdiv (a b : Int) : Int := a / b

/-- Exact ceiling division `⌈a / b⌉` for `b > 0`. -/
def cdiv (a b : Int) : Int := -((-a) / b)

def ivAdd (a b : Iv) : Iv := (a.1 + b.1, a.2 + b.2)
def ivSub (a b : Iv) : Iv := (a.1 - b.2, a.2 - b.1)
def ivNeg (a : Iv) : Iv := (-a.2, -a.1)

def ivFromRat (num den : Int) : Iv :=
  (fdiv (num * S) den, cdiv (num * S) den)

def ivMulIntDiv (a : Iv) (num den : Int) : Iv :=
  if 0 ≤ num then (fdiv (a.1 * num) den, cdiv (a.2 * num) den)
  else (fdiv (a.2 * num) den, cdiv (a.1 * num) den)

def ivMul (a b : Iv) : Iv :=
  forceIv a fun a => forceIv b fun b =>
    forceInt (a.1 * b.1) fun p1 =>
    forceInt (a.1 * b.2) fun p2 =>
    forceInt (a.2 * b.1) fun p3 =>
    forceInt (a.2 * b.2) fun p4 =>
      (fdiv (min (min p1 p2) (min p3 p4)) S,
       cdiv (max (max p1 p2) (max p3 p4)) S)

def ivSq (a : Iv) : Iv :=
  forceIv a fun a =>
    if a.1 ≤ 0 ∧ 0 ≤ a.2 then
      (0, cdiv (max (a.1 * a.1) (a.2 * a.2)) S)
    else
      forceInt (a.1 * a.1) fun p1 =>
      forceInt (a.2 * a.2) fun p2 =>
        (fdiv (min p1 p2) S, cdiv (max p1 p2) S)

def findShift (ar : Nat) (fuel : Nat := 32) (k : Nat := 0) : Nat :=
  match fuel with
  | 0 => k
  | fuel' + 1 =>
    if 4 * ar ≤ S_nat * (2 ^ k) then k
    else findShift ar fuel' (k + 1)

def doubleStep (p : Iv × Iv) : Iv × Iv :=
  forcePairIv p fun s c =>
    forceIv (ivMul s c) fun sc =>
      let s' := (max (-S) (2 * sc.1), min S (2 * sc.2))
      forceIv (ivSq c) fun c2 =>
        let c' := (max (-S) (2 * c2.1 - S), min S (2 * c2.2 - S))
        (s', c')

def iterDouble : Nat → Iv × Iv → Iv × Iv
  | 0, p => p
  | k + 1, p =>
    forcePairIv (doubleStep p) fun s' c' => iterDouble k (s', c')

def cInv2 : Iv := (562949953421312, 562949953421312)
def cInv6 : Iv := (187649984473770, 187649984473771)
def cInv24 : Iv := (46912496118442, 46912496118443)
def cInv120 : Iv := (9382499223688, 9382499223689)
def cInv720 : Iv := (1563749870614, 1563749870615)
def cInv5040 : Iv := (223392838659, 223392838660)
def cInv40320 : Iv := (27924104832, 27924104833)
def cInv362880 : Iv := (3102678314, 3102678315)
def cInv3628800 : Iv := (310267831, 310267832)

def ivSinCosSmall (th : Iv) : Iv × Iv :=
  forceIv th fun th =>
    forceIv (ivSq th) fun th2 =>
      let t := ivMulIntDiv th2 1 39916800
      let t := ivSub cInv362880 t
      let t := ivMul th2 t
      let t := ivSub cInv5040 t
      let t := ivMul th2 t
      let t := ivSub cInv120 t
      let t := ivMul th2 t
      let t := ivSub cInv6 t
      let t := ivMul th2 t
      let t := ivSub (S, S) t
      forceIv (ivMul th t) fun s0 =>
        let sIv := (s0.1 - 1, s0.2 + 1)
        let u := ivMulIntDiv th2 1 479001600
        let u := ivSub cInv3628800 u
        let u := ivMul th2 u
        let u := ivSub cInv40320 u
        let u := ivMul th2 u
        let u := ivSub cInv720 u
        let u := ivMul th2 u
        let u := ivSub cInv24 u
        let u := ivMul th2 u
        let u := ivSub cInv2 u
        let u := ivMul th2 u
        forceIv (ivSub (S, S) u) fun c0 =>
          let cIv := (c0.1 - 1, c0.2 + 1)
          (sIv, cIv)

def ivSinCos (rScaled : Int) : Iv × Iv :=
  let k := findShift rScaled.natAbs
  forceInt ((2 ^ k : Nat) : Int) fun d =>
    let th : Iv := (fdiv rScaled d, cdiv rScaled d)
    iterDouble k (ivSinCosSmall th)

end Erdos36
