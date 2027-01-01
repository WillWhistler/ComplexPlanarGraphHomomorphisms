module

public import SymPlGH.Even.Record.EvenOldLaws
public import SymPlGH.Even.Record.EvenOldUnit
public import SymPlGH.Evaluation.Frames.SlotResolutionPositive
public import SymPlGH.Evaluation.Odd.Record.ComplexRootReading
public import SymPlGH.Evaluation.Odd.Record.ExpansionCoupons
public import Mathlib.Tactic.DeriveFintype

/-!
# The odd record datum on a code family (assembly)

Theorems 15.1 and 15.20, Lemma 15.7 and Section 13. The odd record datum is the datum of the even builder
(`evenComplexData`) on the old letters (`EvenLetterFamily.ofOld`) of a code family `F` with a slot
resolution `R`:

* four letters of dimension `q`: the leg `V_s` of each shore (carriers `V`, `W`) and its dual
  `V_s^v` (carriers `Vd`, `Wd`, the mates of `V`, `W`);
* the coupons of the expanded diagram (`OddCoupon`): unit states, nodes, counits, field effects,
  edge maps and caps on the legs, and the leg expansion `v ↦ seed ⊗ v` into the word `V_s^v V_s`
  and its adjoint;
* the ordinary cups and caps of each letter with its dual;
* on each letter the opened readers of a natural action `rd a` of the code of its sort
  (`EvenRecordInputs.withActionReaders`; a point reader is the special case);
* the root `e`, a minimal central idempotent, and the reading `χ_e ∘ E`.

`oddFrameDatum_laws`: the datum satisfies `ComplexRecordData.Laws`, given the mates of the dual
carriers, the right linearity of the opened readers and the minimal central idempotent `e`;
`exists_oddFrameDatum_laws`: some `e` has them, with no hypothesis on `e`.
The coupon matrices are read off their kinds (`couponMatrix_odd`); the charge-typed coupons of the
expansion table are in `ChargedFrame`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Structure
open SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Record.ExpansionCoupons

/-- The kinds of coupons of the expanded diagram, with `nf s` fields on the shore `s`. -/
inductive OddCoupon (nf : Bool → ℕ)
  | unitState (s : Bool)
  | node (s : Bool)
  | counit (s : Bool)
  | field (s : Bool) (i : Fin (nf s))
  | edgeMap (s : Bool)
  | edgeCap (s : Bool)
  | legIn (s : Bool)
  | legOut (s : Bool)
  deriving DecidableEq, Fintype

namespace OddFrame

/-- The leg letter of a shore. -/
def leg (s : Bool) : Fin 4 := if s then 1 else 0

/-- The dual leg letter of a shore. -/
def dualLeg (s : Bool) : Fin 4 := if s then 3 else 2

/-- The duality of the letters. -/
def dual : Fin 4 → Fin 4 := fun x => x + 2

variable {nf : Bool → ℕ}

/-- The input word of a coupon. -/
def inWord : OddCoupon nf → List (Fin 4)
  | .unitState _ => []
  | .node s => [leg s]
  | .counit s => [leg s]
  | .field s _ => [leg s]
  | .edgeMap s => [leg s]
  | .edgeCap s => [leg s, leg (!s)]
  | .legIn s => [leg s]
  | .legOut s => [dualLeg s, leg s]

/-- The output word of a coupon. -/
def outWord : OddCoupon nf → List (Fin 4)
  | .unitState s => [leg s]
  | .node s => [leg s, leg s]
  | .counit _ => []
  | .field _ _ => []
  | .edgeMap s => [leg (!s)]
  | .edgeCap _ => []
  | .legIn s => [dualLeg s, leg s]
  | .legOut s => [leg s]

variable {q : ℕ}

/-- The matrix of a coupon. -/
def couponMat (fields : ∀ s, Fin (nf s) → Fin q → ℂ) (block : Bool → Fin q → Fin q → ℂ)
    (invRoot : ℂ) (seed : Bool → Fin q → ℂ) :
    (c : OddCoupon nf) → Matrix (WordIdx (fun _ : Fin 4 => q) (outWord c))
      (WordIdx (fun _ : Fin 4 => q) (inWord c)) ℂ
  | .unitState _ => unitStateMat q
  | .node _ => nodeMat q
  | .counit _ => counitMat q
  | .field s i => fieldMat (fields s i)
  | .edgeMap s => edgeMapMat invRoot (block s)
  | .edgeCap s => edgeCapMat invRoot (block s)
  | .legIn s => legInMat (seed s)
  | .legOut s => legOutMat (seed s)

end OddFrame

open OddFrame

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {q : ℕ} (V Vd W Wd : F.Carrier (Fin q))

/-- The carriers of the four letters. -/
def oddCarrier : Fin 4 → F.Carrier (Fin q)
  | 0 => W
  | 1 => V
  | 2 => Wd
  | 3 => Vd

variable {nf : Bool → ℕ} (fields : ∀ s, Fin (nf s) → Fin q → ℂ) (block : Bool → Fin q → Fin q → ℂ)
  (invRoot : ℂ) (seed : Bool → Fin q → ℂ) (letterSort : Fin 4 → σ) (e : Fin k → ℂ)

variable (rd : ∀ a, F.Reader (oddCarrier V Vd W Wd a) (letterSort a))

end SymPlGH.Evaluation.Odd.Record
