import Erdos36.TrigCore

/-!
# Pure-Core Computable Certificate Checker

Zero-Mathlib computable certificate data types and pure-`Int` checkers (`verifyCert`,
`checkSegM`, `checkSegF`, `checkCertSummary`). Soundness against real Lebesgue integrals
is proved in `Erdos36.CertChecker`.
-/

namespace Erdos36

def FREQ_D : Int := 64
def W_D : Int := 2 ^ 20

theorem FREQ_D_pos : (0 : Int) < FREQ_D := by decide
theorem W_D_pos : (0 : Int) < W_D := by decide

structure CosTerm where
  xi  : Int   -- frequency = xi / 64  (xi > 0)
  lam : Int   -- dual weight = lam / 2^20  (lam ≥ 0)
  p   : Int   -- tangent point u* = p / 2^20
  q   : Int   -- tangent point v* = q / 2^20

structure SinTerm where
  et : Int    -- frequency = et / 64  (et > 0)
  mu : Int    -- dual weight = mu / 2^20

structure CertData where
  h1Num : Int
  h2Num : Int
  hDen  : Int
  cosTerms : List CosTerm
  sinTerms : List SinTerm
  alpha : Int
  glo   : Int
  ghi   : Int
  beta  : Int
  c0    : Int
  d0    : Int
  dM     : Int
  nodesM : List Int
  tagsM  : List Nat
  dF     : Int
  nodesF : List Int
  tagsF  : List Nat

/-- Validity of sign/positivity fields of `CertData`. -/
def CertData.validSigns (c : CertData) : Prop :=
  0 < c.hDen ∧ 0 ≤ c.alpha ∧ 0 ≤ c.glo ∧ 0 ≤ c.ghi ∧
  (∀ k ∈ c.cosTerms, 0 < k.xi ∧ 0 ≤ k.lam) ∧
  (∀ j ∈ c.sinTerms, 0 < j.et)

def maxAbsIv (iv : Iv) : Int := max (Int.ofNat iv.1.natAbs) (Int.ofNat iv.2.natAbs)

def argOK (r : Int) : Bool := decide (4 * r.natAbs ≤ S_nat * 2 ^ 32)

theorem argOK_spec {r : Int} (h : argOK r = true) : 4 * r.natAbs ≤ S_nat * 2 ^ 32 :=
  of_decide_eq_true h

def computeRhsIv (c : CertData) : Iv :=
  let base0 := ivFromRat (c.c0 + c.d0) W_D
  let base1 := ivAdd base0 (ivFromRat (c.ghi * c.h2Num - c.glo * c.h1Num) (W_D * c.hDen))
  let base2 := ivAdd base1 (ivFromRat (c.alpha * (4 * c.hDen * c.hDen - 3 * c.h1Num * c.h2Num))
                                      (6 * c.hDen * c.hDen * W_D))
  c.cosTerms.foldl (fun acc k =>
    ivAdd acc (ivFromRat (k.lam * (k.p * k.p + k.q * k.q)) (W_D * W_D * W_D))) base2

def computeLinMNum (c : CertData) : Int :=
  2 * c.hDen * (c.beta + c.ghi - c.glo) - c.alpha * (c.h1Num + c.h2Num)

def computeLinMDen (c : CertData) : Int :=
  2 * c.hDen * W_D

def computeSincIv (freqNum : Int) : Iv :=
  ivMulIntDiv (ivSinCos (freqNum * (S / FREQ_D))).1 (2 * FREQ_D) freqNum

def computeACosFIv (k : CosTerm) : Iv :=
  ivMulIntDiv (ivSub (ivFromRat (2 * k.p) W_D) (computeSincIv k.xi)) k.lam W_D

def computeASinFSIv (j : SinTerm) : Iv :=
  ivMulIntDiv (computeSincIv j.et) j.mu W_D

def computeL2MHi (c : CertData) : Int :=
  let num :=
    (c.cosTerms.foldl (fun acc k => acc + k.lam * k.xi * k.xi) 0) +
    (c.sinTerms.foldl (fun acc j => acc + Int.ofNat j.mu.natAbs * j.et * j.et) 0) +
    2 * c.alpha * FREQ_D * FREQ_D
  cdiv (num * S) (W_D * FREQ_D * FREQ_D)

def computeL2FHi (aCosList : List (CosTerm × Iv)) (aSinList : List (SinTerm × Iv)) : Int :=
  let s1 := aCosList.foldl (fun acc p =>
    let k := p.1
    let acAbs := maxAbsIv p.2
    let asAbs := cdiv (Int.ofNat (2 * k.lam * k.q).natAbs * S) (W_D * W_D)
    acc + cdiv ((acAbs + asAbs) * k.xi * k.xi) (FREQ_D * FREQ_D)) 0
  aSinList.foldl (fun acc p =>
    let j := p.1
    let asAbs := maxAbsIv p.2
    acc + cdiv (asAbs * j.et * j.et) (FREQ_D * FREQ_D)) s1

def evalMNode (c : CertData) (stepScaleM linMNum linMDen xI : Int) : Iv × Iv :=
  let dM := c.dM
  let phi0 := ivAdd (ivAdd (ivFromRat (c.alpha * xI * xI) (W_D * dM * dM))
                           (ivFromRat (linMNum * xI) (linMDen * dM)))
                    (ivFromRat c.d0 W_D)
  let F0 := ivAdd (ivAdd (ivFromRat (c.alpha * xI * xI * xI) (3 * W_D * dM * dM * dM))
                         (ivFromRat (linMNum * xI * xI) (2 * linMDen * dM * dM)))
                  (ivFromRat (c.d0 * xI) (W_D * dM))
  let res1 := c.cosTerms.foldl (fun (acc : Iv × Iv) k =>
    forcePairIv acc fun a1 a2 =>
      forcePairIv (ivSinCos (k.xi * xI * stepScaleM)) fun sIv cIv =>
        (ivAdd a1 (ivMulIntDiv cIv k.lam W_D),
         ivAdd a2 (ivMulIntDiv sIv (k.lam * FREQ_D) (W_D * k.xi)))) (phi0, F0)
  let res2 := c.sinTerms.foldl (fun (acc : Iv × Iv) j =>
    forcePairIv acc fun a1 a2 =>
      forcePairIv (ivSinCos (j.et * xI * stepScaleM)) fun sIv cIv =>
        (ivAdd a1 (ivMulIntDiv sIv j.mu W_D),
         ivSub a2 (ivMulIntDiv cIv (j.mu * FREQ_D) (W_D * j.et)))) res1
  forcePairIv res2 fun r1 r2 => (ivNeg r1, ivNeg r2)

def evalFNode (c : CertData) (stepScaleF : Int)
    (aCosList : List (CosTerm × Iv)) (aSinList : List (SinTerm × Iv)) (tI : Int) : Iv × Iv :=
  let dF := c.dF
  let phi0 := ivAdd (ivFromRat (2 * c.beta * tI) (W_D * dF)) (ivFromRat c.c0 W_D)
  let F0 := ivAdd (ivFromRat (c.beta * tI * tI) (W_D * dF * dF)) (ivFromRat (c.c0 * tI) (W_D * dF))
  let res1 := aCosList.foldl (fun (acc : Iv × Iv) p =>
    forcePairIv acc fun a1 a2 =>
      let k := p.1
      let acIv := p.2
      forcePairIv (ivSinCos (k.xi * tI * stepScaleF)) fun sIv cIv =>
        let aSinNum := 2 * k.lam * k.q
        forceIv (ivMul acIv sIv) fun acs =>
          (ivAdd (ivAdd a1 (ivMul acIv cIv)) (ivMulIntDiv sIv aSinNum (W_D * W_D)),
           ivSub (ivAdd a2 (ivMulIntDiv acs FREQ_D k.xi))
                 (ivMulIntDiv cIv (aSinNum * FREQ_D) (W_D * W_D * k.xi)))) (phi0, F0)
  let res2 := aSinList.foldl (fun (acc : Iv × Iv) p =>
    forcePairIv acc fun a1 a2 =>
      let j := p.1
      let asIv := p.2
      forcePairIv (ivSinCos (j.et * tI * stepScaleF)) fun sIv cIv =>
        forceIv (ivMul asIv cIv) fun asc =>
          (ivAdd a1 (ivMul asIv sIv),
           ivSub a2 (ivMulIntDiv asc FREQ_D j.et))) res1
  forcePairIv res2 fun r1 r2 => (ivNeg r1, ivNeg r2)

def checkChainAux (eval : Int → Iv × Iv) (D L2Hi : Int) :
    Int → Iv → Iv → List Int → List Nat → Int → Option Int
  | _, _, _, [], [], acc => some acc
  | uI, psiU, FU, vI :: vs, tag :: ts, acc =>
    if uI < vI then
      forcePairIv (eval vI) fun psiV FV =>
        forceInt acc fun acc =>
          let dh := vI - uI
          forceInt (cdiv (L2Hi * dh * dh) (8 * D * D)) fun errHi =>
            if tag == 1 then
              if errHi ≤ min psiU.1 psiV.1 then
                checkChainAux eval D L2Hi vI psiV FV vs ts (acc + (FV.2 - FU.1))
              else none
            else if tag == 0 then
              if max psiU.2 psiV.2 ≤ -errHi then
                checkChainAux eval D L2Hi vI psiV FV vs ts acc
              else none
            else
              let ubVal := max 0 (max psiU.2 psiV.2 + errHi)
              let contrib := cdiv (ubVal * dh) D
              checkChainAux eval D L2Hi vI psiV FV vs ts (acc + contrib)
    else none
  | _, _, _, _, _, _ => none

def checkChain (eval : Int → Iv × Iv) (D L2Hi aExp bExp : Int)
    (nodes : List Int) (tags : List Nat) : Option Int :=
  match nodes with
  | [] => none
  | x0 :: rest =>
    if x0 == aExp * D && rest.getLastD x0 == bExp * D then
      forcePairIv (eval x0) fun psi0 F0 =>
        checkChainAux eval D L2Hi x0 psi0 F0 rest tags 0
    else none

def forcePairIvList {α : Type u} {β : Type v} : List (α × Iv) → (List (α × Iv) → β) → β
  | [], k => k []
  | (a, iv) :: tl, k =>
    forceIv iv fun iv' => forcePairIvList tl fun tl' => k ((a, iv') :: tl')

@[simp] theorem forcePairIvList_eq {α : Type u} {β : Type v} (l : List (α × Iv)) (k : List (α × Iv) → β) :
    forcePairIvList l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons p tl ih =>
    cases p with | mk a iv =>
    simp [forcePairIvList, ih]

/-- Master computable pure-`Int` verifier for a single Erdős #36 dual certificate. -/
def verifyCert (c : CertData) (targetNum targetDen : Int) : Bool :=
  let signsOK :=
    decide (0 < c.hDen) && decide (0 ≤ c.alpha) && decide (0 ≤ c.glo) && decide (0 ≤ c.ghi) &&
    decide (0 < c.dM) && decide (0 < c.dF) &&
    c.cosTerms.all (fun k => decide (0 < k.xi) && decide (0 ≤ k.lam)) &&
    c.sinTerms.all (fun j => decide (0 < j.et))
  forceInt (S / (FREQ_D * c.dM)) fun stepScaleM =>
  forceInt (S / (FREQ_D * c.dF)) fun stepScaleF =>
  let scaleOK :=
    decide (stepScaleM * (FREQ_D * c.dM) = S) &&
    decide (stepScaleF * (FREQ_D * c.dF) = S) &&
    decide ((S / FREQ_D) * FREQ_D = S)
  let argsOK :=
    c.cosTerms.all (fun k => argOK (k.xi * (S / FREQ_D))) &&
    c.sinTerms.all (fun j => argOK (j.et * (S / FREQ_D))) &&
    c.nodesM.all (fun xI =>
      c.cosTerms.all (fun k => argOK (k.xi * xI * stepScaleM)) &&
      c.sinTerms.all (fun j => argOK (j.et * xI * stepScaleM))) &&
    c.nodesF.all (fun tI =>
      c.cosTerms.all (fun k => argOK (k.xi * tI * stepScaleF)) &&
      c.sinTerms.all (fun j => argOK (j.et * tI * stepScaleF)))
  if !(signsOK && scaleOK && argsOK) then false
  else
    forceIv (computeRhsIv c) fun rhsIv =>
    forceInt (computeLinMNum c) fun linMNum =>
    forceInt (computeLinMDen c) fun linMDen =>
    forceInt (computeL2MHi c) fun l2MHi =>
    forcePairIvList (c.cosTerms.map fun k => (k, computeACosFIv k)) fun aCosList =>
    forcePairIvList (c.sinTerms.map fun j => (j, computeASinFSIv j)) fun aSinList =>
    forceInt (computeL2FHi aCosList aSinList) fun l2FHi =>
    match checkChain (evalMNode c stepScaleM linMNum linMDen) c.dM l2MHi (-2) 2 c.nodesM c.tagsM,
          checkChain (evalFNode c stepScaleF aCosList aSinList) c.dF l2FHi (-1) 1 c.nodesF c.tagsF with
    | some intMUb, some intFUb =>
      decide (0 < intMUb) && decide (targetNum * intMUb ≤ (-rhsIv.2 - intFUb) * targetDen)
    | _, _ => false

/-- Verify a single sub-interval `[uExp / c.dM, vExp / c.dM]` of the `PsiM` integral. -/
def checkSegM (c : CertData) (uExp vExp : Int) (nodes : List Int) (tags : List Nat) (ub : Int) : Bool :=
  let signsOK :=
    decide (0 < c.hDen) && decide (0 ≤ c.alpha) && decide (0 ≤ c.glo) && decide (0 ≤ c.ghi) &&
    decide (0 < c.dM) &&
    c.cosTerms.all (fun k => decide (0 < k.xi) && decide (0 ≤ k.lam)) &&
    c.sinTerms.all (fun j => decide (0 < j.et))
  forceInt (S / (FREQ_D * c.dM)) fun stepScaleM =>
  let scaleOK := decide (stepScaleM * (FREQ_D * c.dM) = S)
  let argsOK :=
    nodes.all (fun xI =>
      c.cosTerms.all (fun k => argOK (k.xi * xI * stepScaleM)) &&
      c.sinTerms.all (fun j => argOK (j.et * xI * stepScaleM)))
  if !(signsOK && scaleOK && argsOK) then false
  else
    forceInt (computeLinMNum c) fun linMNum =>
    forceInt (computeLinMDen c) fun linMDen =>
    forceInt (computeL2MHi c) fun l2MHi =>
    match nodes with
    | [] => false
    | x0 :: rest =>
      if x0 == uExp && rest.getLastD x0 == vExp then
        forcePairIv (evalMNode c stepScaleM linMNum linMDen x0) fun psi0 F0 =>
        match checkChainAux (evalMNode c stepScaleM linMNum linMDen) c.dM l2MHi x0 psi0 F0 rest tags 0 with
        | some tot => decide (tot ≤ ub)
        | none => false
      else false

/-- Verify a single sub-interval `[uExp / c.dF, vExp / c.dF]` of the `PsiF` integral. -/
def checkSegF (c : CertData) (uExp vExp : Int) (nodes : List Int) (tags : List Nat) (ub : Int) : Bool :=
  let signsOK :=
    decide (0 < c.hDen) && decide (0 ≤ c.alpha) && decide (0 ≤ c.glo) && decide (0 ≤ c.ghi) &&
    decide (0 < c.dF) &&
    c.cosTerms.all (fun k => decide (0 < k.xi) && decide (0 ≤ k.lam)) &&
    c.sinTerms.all (fun j => decide (0 < j.et))
  forceInt (S / (FREQ_D * c.dF)) fun stepScaleF =>
  let scaleOK :=
    decide (stepScaleF * (FREQ_D * c.dF) = S) &&
    decide ((S / FREQ_D) * FREQ_D = S)
  let argsOK :=
    c.cosTerms.all (fun k => argOK (k.xi * (S / FREQ_D))) &&
    c.sinTerms.all (fun j => argOK (j.et * (S / FREQ_D))) &&
    nodes.all (fun tI =>
      c.cosTerms.all (fun k => argOK (k.xi * tI * stepScaleF)) &&
      c.sinTerms.all (fun j => argOK (j.et * tI * stepScaleF)))
  if !(signsOK && scaleOK && argsOK) then false
  else
    forcePairIvList (c.cosTerms.map fun k => (k, computeACosFIv k)) fun aCosList =>
    forcePairIvList (c.sinTerms.map fun j => (j, computeASinFSIv j)) fun aSinList =>
    forceInt (computeL2FHi aCosList aSinList) fun l2FHi =>
    match nodes with
    | [] => false
    | t0 :: rest =>
      if t0 == uExp && rest.getLastD t0 == vExp then
        forcePairIv (evalFNode c stepScaleF aCosList aSinList t0) fun psi0 F0 =>
        match checkChainAux (evalFNode c stepScaleF aCosList aSinList) c.dF l2FHi t0 psi0 F0 rest tags 0 with
        | some tot => decide (tot ≤ ub)
        | none => false
      else false

/-- Final scalar inequality check combining summed M- and F-integral upper bounds. -/
def checkCertSummary (c : CertData) (intMUb intFUb targetNum targetDen : Int) : Bool :=
  let signsOK :=
    decide (0 < c.hDen) && decide (0 ≤ c.alpha) && decide (0 ≤ c.glo) && decide (0 ≤ c.ghi) &&
    c.cosTerms.all (fun k => decide (0 < k.xi) && decide (0 ≤ k.lam)) &&
    c.sinTerms.all (fun j => decide (0 < j.et))
  if !signsOK then false
  else
    forceIv (computeRhsIv c) fun rhsIv =>
    decide (0 < intMUb) && decide (targetNum * intMUb ≤ (-rhsIv.2 - intFUb) * targetDen)

end Erdos36
