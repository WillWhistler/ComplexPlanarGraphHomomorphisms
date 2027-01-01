module

public import Mathlib.Computability.Partrec
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.MinMax
public import Mathlib.Order.RelIso.Set
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# Certificates of Lemma 45.1

Lemma 45.1(b). In the sorted case these checks are run first. A
certificate of the calculation of Lemma 45.1 at a sorted sheet code lists the
finite choices the calculation makes; every number is then computed from the
entries `B` of the code:

* `q`, `leftClass`, `rightClass`: the number of twin classes (the same on both
  shores) and the class of every row and every column colour;
* `leftRep`, `rightRep`: a colour of every row class and of every column class;
  the dephased core is `K(i,j) = B(rᵢ,sⱼ) B(0,0) / (B(rᵢ,0) B(0,sⱼ))`, the scalar
  `κ = B(0,0)`, and the phases `ξₓ = B(x,0)/B(0,0)`, `η_y = B(0,y)/B(0,0)` (the
  colour `0` of either shore lies in the class `0` and represents it, so the row and
  the column of the class `0` of `K` are one);
* `m`, `n`, `rowSplit`, `colSplit`: the split of Lemma 45.1, a bijection of the
  classes of each shore with pairs (odd label `< m`, two-power label `< n`);
* `oddPeriod`, `t`: the odd part and the exponent of the two-power part of a period
  `oddPeriod · 2^t` of the phases, the core and the moments;
* `period`: the period of the dephased datum, a divisor of `oddPeriod · 2^t`;
* `couponExponent`: the coupon exponent of the dephased datum;
* `cExp`: the two-power table `C` of the split as exponents, `C(x,y) = ζ^{cExp x y}` with
  `ζ = exp(2πi/2^t)`, on the two-power labels;
* `moments`: for each shore (`0` rows, `1` columns) and each exponent `j` below `period`,
  `none` when the class moment `W(j)` vanishes identically (no generator) and otherwise the
  two-power part `f_j` of `W(j)/b_j` on the two-power labels, `none` for the value `0`
  and `some e` for `ζ^e`;
* `bLoc`: for each shore and each `j`, the class at which the chosen nonzero entry
  `b_j = W(j)` of a nonzero moment is read.

The odd group `G` of the split and its identification with the characters are
not listed: `G` is the group of rows of the odd table under entrywise
multiplication and the columns act on it by evaluation.

`PrimCert` is a product of naturals and lists, hence a code type
(`Primcodable`); `PrimCert.decode` reads it from a natural number.
-/

@[expose] public section

namespace SymPlGH.Decision.Branch

/-- **A certificate of Lemma 45.1**:
`((q, leftClass, rightClass, leftRep, rightRep), (m, n, rowSplit, colSplit),
(oddPeriod, t, period, couponExponent, cExp, moments, bLoc))`. -/
abbrev PrimCert : Type :=
  (ℕ × List ℕ × List ℕ × List ℕ × List ℕ) × (ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) ×
    (ℕ × ℕ × ℕ × ℕ × List (List ℕ) × List (List (Option (List (Option ℕ)))) × List (List (Option ℕ)))

namespace PrimCert

variable (w : PrimCert)

/-- The number of classes on each shore. -/
def q : ℕ := w.1.1
/-- The class of each row colour. -/
def leftClass : List ℕ := w.1.2.1
/-- The class of each column colour. -/
def rightClass : List ℕ := w.1.2.2.1
/-- A row colour of each class. -/
def leftRep : List ℕ := w.1.2.2.2.1
/-- A column colour of each class. -/
def rightRep : List ℕ := w.1.2.2.2.2
/-- The number of odd labels. -/
def m : ℕ := w.2.1.1
/-- The number of two-power labels. -/
def n : ℕ := w.2.1.2.1
/-- The labels (odd, two-power) of each row class. -/
def rowSplit : List (ℕ × ℕ) := w.2.1.2.2.1
/-- The labels (odd, two-power) of each column class. -/
def colSplit : List (ℕ × ℕ) := w.2.1.2.2.2
/-- The odd part of the period. -/
def oddPeriod : ℕ := w.2.2.1
/-- The exponent of the two-power part `2^t` of the period. -/
def t : ℕ := w.2.2.2.1
/-- The period of the dephased datum. -/
def period : ℕ := w.2.2.2.2.1
/-- The coupon exponent. -/
def couponExponent : ℕ := w.2.2.2.2.2.1
/-- The two-power table as exponents of `exp(2πi/2^t)`. -/
def cExp : List (List ℕ) := w.2.2.2.2.2.2.1
/-- The two-power parts `f_j` of the nonzero moments, per shore and exponent. -/
def moments : List (List (Option (List (Option ℕ)))) := w.2.2.2.2.2.2.2.1
/-- The class of the chosen entry `b_j`, per shore and exponent. -/
def bLoc : List (List (Option ℕ)) := w.2.2.2.2.2.2.2.2
/-- The certificate numbered `k`. -/
def decode (k : ℕ) : Option PrimCert := Encodable.decode k

/-- Decoding the encoding of a certificate of Lemma 45.1 gives it back. -/
theorem decode_encode : decode (Encodable.encode w) = some w := Encodable.encodek w

/-- Decoding certificates of Lemma 45.1 is computable. -/
theorem decode_computable : Computable decode := Computable.decode

end PrimCert

end SymPlGH.Decision.Branch
