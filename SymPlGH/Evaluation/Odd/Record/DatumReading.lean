module

public import SymPlGH.Evaluation.Odd.Record.Compiler
public import SymPlGH.Evaluation.Odd.DatumFiniteType

/-!
# The tensors of the datum as a typed alphabet

Theorem 15.22 (a collection of even tensors closed under the
symmetric operations, adjoints and positive bending, every finite sublist of whole finite
type, the tensors algebraic in fixed coordinates).

* `RecordDatum.tensors`, `RecordDatum.tensorReading`: the datum's tensors (coupons, cups, caps,
  passages, readers, product, unit and slot permutations of `R`) as a typed alphabet
  (`Odd.DatumTensors`), read through the complex embedding of `L`.
* `RecordDatum.FiniteType`: typed diagrams of these tensors lie on finitely many projective rays
  between every two words (`DatumTensors.FiniteType`): the collection of Theorem 15.22.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L)

/-- The datum's tensor kinds (`DatumTensors`). -/
def tensors : DatumTensors where
  letters := R.letters
  letterDim := R.letterDim
  rdim := R.rdim
  dual := R.dual
  perms := R.Perms
  readerCount := R.readerCount
  coupons := R.coupons
  couponIn := R.couponIn
  couponOut := R.couponOut

/-- The coordinates of a letter word as a word of the typed alphabet are those of the word. -/
def indexEquiv : ∀ w : List (Fin R.letters),
    Decision.Spaces.Word.Index R.tensors.dim (listWord w) ≃ WordIdx R.letterDim w
  | [] => Equiv.refl _
  | _ :: w => Equiv.prodCongr (Equiv.refl _) (indexEquiv w)

/-- The complex image of a matrix over `L`. -/
abbrev toComplex {m k : Type} (M : Matrix m k L.K) : Matrix m k ℂ := M.map L.complexEmbedding

/-- **The reading of the datum's tensors** in `ℂ`, on the typed alphabet. -/
def tensorReading : R.tensors.Reading where
  read := fun {X Y} gen => match X, Y, gen with
    | _, _, .coupon k => (toComplex (R.coupon k)).submatrix (R.indexEquiv (R.couponOut k))
        (R.indexEquiv (R.couponIn k))
    | _, _, .cup a => (toComplex (R.cup a)).submatrix (R.indexEquiv [a, R.dual a]) (R.indexEquiv [])
    | _, _, .cap a => (toComplex (R.cap a)).submatrix (R.indexEquiv []) (R.indexEquiv [R.dual a, a])
    | _, _, .passage a => toComplex (R.passage a)
    | _, _, .reader a i => toComplex (R.reader a i)
    | _, _, .mul => toComplex R.mul
    | _, _, .unit => toComplex (Matrix.of fun i (_ : Unit) => R.unit i)
    | _, _, .slot g => toComplex (R.slotAction g)

/-- **The collection of Theorem 15.22 has whole finite type**: typed diagrams of the datum's tensors
lie on finitely many projective rays between every two words. -/
def FiniteType : Prop := R.tensors.FiniteType R.tensorReading

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
