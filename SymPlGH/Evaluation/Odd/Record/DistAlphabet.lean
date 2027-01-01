module

public import SymPlGH.Evaluation.Odd.Record.Slot.SlotCodes
public import SymPlGH.Evaluation.Odd.Record.DTree

/-!
# The bounded tensors of the distributed trees of a record

See Section 15.

The edges of a distributed tree are the unit edge and the positions (a letter position `R × Y_a`
or a multiplier position `R`). The node types:
* `pair`: two unit children (juxtaposition);
* `cupRoot`: the unit of `R` at one multiplier position (the empty cup state);
* `state k g`: the coupon `k` without input at label `g`, its value `X(1)` written on `canon V`;
* `grow k g`: the coupon `k` with one input letter at label `g`, the column of its value at the input
  position written on `canon V`;
* `read a i`: the reader `Θ_i` of the letter `a`, written on `canon [a]`;
* `twist o h`: the slot action `α_h` on one position;
* `cup k g`: the adjoint of the cap coupon `k` at label `g`, at a multiplier position, written on
  `canon` of its input word;
* `insert k g`: the coupon `k` without input at label `g`, inserted at a multiplier position, its
  column at the coordinate of that position written on `canon V`.
The values of the coupons are those of the record terms at the unit (`couponMat`).

* `DNode`, `distAlphabet`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

/-- **The node types of the distributed trees of a record.** -/
inductive DNode {L : ExactFieldPresentation} (R : RecordDatum L) where
  | pair
  | cupRoot
  | state (k : Fin R.signature.coupons) (g : R.Perms)
  | grow (k : Fin R.signature.coupons) (g : R.Perms)
  | read (a : Fin R.letters) (i : Fin (R.readerCount a))
  | twist (o : Option (Fin R.letters)) (h : R.Perms)
  | cup (k : Fin R.signature.coupons) (g : R.Perms)
  | insert (k : Fin R.signature.coupons) (g : R.Perms)

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

/-- The value at the unit of the term of a coupon at a label. -/
def couponMat (k : Fin R.signature.coupons) (g : R.Perms) :
    Matrix (R.Reg × WordIdx R.letterDim (R.signature.output k))
      (R.Reg × WordIdx R.letterDim (R.signature.input k)) L.K :=
  atUnit (R.regAlgebra laws) (Expr.term (R.regAlgebra laws) R.letterDim (R.refPassage laws)
    R.signatureMat R.resolution R.readerCount R.wordReader (Expr.coupon k) g)

/-- The dimension of an edge: `1` for the unit edge, the dimension of a position otherwise. -/
def dEdgeDim : Option (Option (Fin R.letters)) → ℕ
  | none => 1
  | some o => R.posDim o

/-- The edge types of `canon V`. -/
def canonEdges (V : List (Fin R.letters)) : List (Option (Option (Fin R.letters))) :=
  (R.slotTypes (canon V)).map some

/-- The input position of a coupon with one input letter. -/
def growInput (k : Fin R.signature.coupons) : Option (Option (Fin R.letters)) :=
  match R.signature.input k with
  | [a] => some (some a)
  | _ => none

/-- The coefficient of a vector of `F(V)` written on `canon V`, at the codes `js`. -/
def canonCoeff (V : List (Fin R.letters)) (θ : R.Reg × WordIdx R.letterDim V → L.K)
    (js : List ℕ) : L.K :=
  match R.decodeS (canon V) js with
  | some d => R.canonVec θ d
  | none => 0

/-- The coordinate of `R` with code `c`, zero off range. -/
def regAt (f : R.Reg → L.K) (c : ℕ) : L.K := if h : c < R.rdim then f ⟨c, h⟩ else 0

/-- The column of a map with input word `u` at the input code `e` (the coordinate of `R` and the
letter coordinates of `u`, zero off range). -/
def growColumn {W : Type} (u : List (Fin R.letters))
    (X : Matrix (R.Reg × W) (R.Reg × WordIdx R.letterDim u) L.K) (e : ℕ) : R.Reg × W → L.K :=
  fun q => match R.wordOfCodes u [e / R.rdim] with
    | some x => R.regAt (fun ρ => X q (ρ, x)) (e % R.rdim)
    | none => 0

/-- The value at the unit of a map with empty input word `u`. -/
def stateColumn {W : Type} (u : List (Fin R.letters))
    (X : Matrix (R.Reg × W) (R.Reg × WordIdx R.letterDim u) L.K) : R.Reg × W → L.K :=
  fun q => match R.wordOfCodes u [] with
    | some x => ∑ τ, X q (τ, x) * R.unit τ
    | none => 0

/-- The column of a map with empty input word `u` at the coordinate `e` of `R`. -/
def multColumn {W : Type} (u : List (Fin R.letters))
    (X : Matrix (R.Reg × W) (R.Reg × WordIdx R.letterDim u) L.K) (e : ℕ) : R.Reg × W → L.K :=
  fun q => match R.wordOfCodes u [] with
    | some x => R.regAt (fun ρ => X q (ρ, x)) e
    | none => 0

/-- **The coefficients of the node types.** -/
def dCoeff : DNode R → ℕ → List ℕ → L.K
  | .pair, _, js => if js = [0, 0] then 1 else 0
  | .cupRoot, _, js => match js with
    | [c] => R.regAt R.unit c
    | _ => 0
  | .state k g, _, js => R.canonCoeff (R.signature.output k)
      (R.stateColumn (R.signature.input k) (R.couponMat laws k g)) js
  | .grow k g, e, js => R.canonCoeff (R.signature.output k)
      (R.growColumn (R.signature.input k) (R.couponMat laws k g) e) js
  | .read a i, e, js => R.canonCoeff [a] (R.growColumn [a] (R.wordReader a i) e) js
  | .twist (some _) h, e, js => match js with
    | [e'] => (if e' / R.rdim = e / R.rdim then 1 else 0) *
        R.regAt (fun ρ' => R.regAt (fun ρ => R.slotAction h ρ' ρ) (e % R.rdim)) (e' % R.rdim)
    | _ => 0
  | .twist none h, e, js => match js with
    | [e'] => R.regAt (fun ρ' => R.regAt (fun ρ => R.slotAction h ρ' ρ) e) e'
    | _ => 0
  | .cup k g, e, js => R.canonCoeff (R.signature.input k)
      (R.multColumn (R.signature.output k) (R.adj (R.couponMat laws k g)) e) js
  | .insert k g, e, js => R.canonCoeff (R.signature.output k)
      (R.multColumn (R.signature.input k) (R.couponMat laws k g) e) js

/-- The input edge types of the node types. -/
def dInput : DNode R → Option (Option (Fin R.letters))
  | .pair => none
  | .cupRoot => none
  | .state _ _ => none
  | .grow k _ => R.growInput k
  | .read a _ => some (some a)
  | .twist o _ => some o
  | .cup _ _ => some none
  | .insert _ _ => some none

/-- The output edge types of the node types. -/
def dOutputs : DNode R → List (Option (Option (Fin R.letters)))
  | .pair => [none, none]
  | .cupRoot => [some none]
  | .state k _ => R.canonEdges (R.signature.output k)
  | .grow k _ => R.canonEdges (R.signature.output k)
  | .read a _ => R.canonEdges [a]
  | .twist o _ => [some o]
  | .cup k _ => R.canonEdges (R.signature.input k)
  | .insert k _ => R.canonEdges (R.signature.output k)

/-- **The alphabet of the distributed trees of a record.** -/
abbrev distAlphabet : DAlphabet L.K where
  edge := Option (Option (Fin R.letters))
  node := DNode R
  dim := R.dEdgeDim
  input := R.dInput
  outputs := R.dOutputs
  coeff := R.dCoeff laws

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
