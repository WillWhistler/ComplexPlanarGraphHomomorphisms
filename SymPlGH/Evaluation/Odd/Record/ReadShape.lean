module

public import SymPlGH.Evaluation.Odd.Record.Entry
public import SymPlGH.Evaluation.Odd.Record.ReadPass

/-!
# The record with a reader on every letter: the compilation and the entry program

Lemma 15.23 (a reader of Lemma 15.17 at both ends of every segment, and every
perimeter letter a selected piece), Theorem 15.20 and Lemma 15.24 ( `P_U u = u`).

The record expression of Lemma 15.23 carries a reader on every letter of its tree state: it is
`readAll t ≫ c` with `t` a tree state without grows and `c` a cap system (`Bend.ReadRecordShape`).
At such an expression every position of the tree state is read, so the selecting reader at every
position fixes it (`RecordDatum.readFixed_readAll`).

* `ReadRecordCompilationProgram`: a record compilation with its program whose expressions all have
  this shape.
* `RecordReadEntryProgram`: an entry program correct on the expressions of this shape;
  `RecordEntryProgram.toRead`: every entry program of the flat shape is one;
  `RecordReadEntryProgramOn`: one correct on the expressions of this shape in a domain.
* `oddRecordEvaluationOfReadPrograms`: `OddRecordEvaluation` from these, as
  `oddRecordEvaluation_of_programs`, the domain containing the expressions of the compilation.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen
open SymPlGH.Evaluation.Summation

namespace Bend

variable {n : ℕ}

/-- **The shape of the record expression with a reader on every letter** (for Lemma 15.24): a tree
state without grows, read at every position, followed by a cap system. -/
def ReadRecordShape {S' : CouponSignature n} (e : Expr S' [] []) : Prop :=
  ∃ (w : List (Fin n)) (t : Expr S' [] w) (c : Expr S' w []),
    e = Expr.comp (readAll t) c ∧ IsFlatTreeState t ∧ IsCapSystem c

/-- The record with a reader on every letter has the flat shape. -/
theorem ReadRecordShape.flat {S' : CouponSignature n} {e : Expr S' [] []} (h : ReadRecordShape e) :
    FlatRecordShape e := by
  obtain ⟨w, t, c, he, ht, hc⟩ := h
  exact ⟨w, readAll t, c, he, readAll_flat ht, hc⟩

end Bend

open Bend

variable {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P}
  {D : FramedProductData P Rp} {period : ℕ} {L : ExactFieldPresentation}

/-- **The record compilation with a reader on every letter** (for Lemma 15.23): a record
compilation with its program whose expression at every input is a tree state without grows read at
every position, followed by a cap system. -/
structure ReadRecordCompilationProgram (ι : D.presentation.field.K →ₐ[ℚ] L.K) (R : RecordDatum L)
    (root : L.K) extends RecordCompilationProgram (period := period) ι R root where
  readShape : ∀ x, ReadRecordShape (expr x)

/-- **The entry program on the records with a reader on every letter** (Section 15): from the
token word of a closed expression of the shape `ReadRecordShape` and a tuple, the entry of the record
on tuples. -/
structure RecordReadEntryProgram (R : RecordDatum L) (laws : R.Laws) {d : ℕ} (code : R.Perms ↪ Fin d) where
  program : Program (List ExprToken × List (Fin d)) L.K
    (prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d))) (fieldBits L)
  correct : ∀ (e : Expr R.signature [] []), ReadRecordShape e →
    ∀ z : Fin (Expr.arity e) → Fin d,
      program.run (e.tokens, List.ofFn z) = Expr.tupleRecord code (R.recordOf laws e) z

/-- **The entry program on the records of a domain with a reader on every letter** (for
Lemma 15.24): from the token word
of a closed expression of the shape `ReadRecordShape` in the domain `Dom` and a tuple, the entry of the record on
tuples. -/
structure RecordReadEntryProgramOn (R : RecordDatum L) (laws : R.Laws) {d : ℕ} (code : R.Perms ↪ Fin d)
    (Dom : Expr R.signature [] [] → Prop) where
  program : Program (List ExprToken × List (Fin d)) L.K
    (prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d))) (fieldBits L)
  correct : ∀ (e : Expr R.signature [] []), ReadRecordShape e → Dom e →
    ∀ z : Fin (Expr.arity e) → Fin d,
      program.run (e.tokens, List.ofFn z) = Expr.tupleRecord code (R.recordOf laws e) z
/-- An entry program on the records with a reader on every letter is one on every domain. -/
def RecordReadEntryProgram.toOn {R : RecordDatum L} {laws : R.Laws} {d : ℕ} {code : R.Perms ↪ Fin d}
    (E : RecordReadEntryProgram R laws code) (Dom : Expr R.signature [] [] → Prop) :
    RecordReadEntryProgramOn R laws code Dom :=
  ⟨E.program, fun e h _ z => E.correct e h z⟩


/-- The entry field of the odd record evaluation: print the token word of the input's expression and
run the entry program. -/
def readEntryProgram {ι : D.presentation.field.K →ₐ[ℚ] L.K} {R : RecordDatum L} {root : L.K}
    (C : ReadRecordCompilationProgram (period := period) ι R root) {laws : R.Laws} {d : ℕ}
    {code : R.Perms ↪ Fin d} {Dom : Expr R.signature [] [] → Prop} (E : RecordReadEntryProgramOn R laws code Dom) :
    Program (RecordEntryQuery (OddContext D period ι) d) L.K
      (recordEntryQueryBits (oddContextBits D period ι)) (fieldBits L) :=
  E.program.comp
    ((C.exprProgram.comp (projectFirst (oddContextBits D period ι)
        (listBitEncoding (finBitEncoding d)))).fanout
      (projectSecond (oddContextBits D period ι) (listBitEncoding (finBitEncoding d))))

/-- Running the read entry program computes the compiled record entry. -/
theorem readEntryProgram_run {ι : D.presentation.field.K →ₐ[ℚ] L.K} {R : RecordDatum L} {root : L.K}
    (C : ReadRecordCompilationProgram (period := period) ι R root) {laws : R.Laws} {d : ℕ}
    {code : R.Perms ↪ Fin d} {Dom : Expr R.signature [] [] → Prop} (E : RecordReadEntryProgramOn R laws code Dom)
    (hC : ∀ x, Dom (C.expr x)) (x : OddContext D period ι) (z : Fin (compiledArity C.toRecordCompilation x) → Fin d) :
    (readEntryProgram C E).run (x, List.ofFn z) = compiledRecord C.toRecordCompilation laws code x z := by
  change E.program.run (C.exprProgram.run x, List.ofFn z) = _
  rw [C.exprProgram_eq]
  exact E.correct (C.expr x) (C.readShape x) (hC x) z

/-- **The odd record evaluation from programs on the records with a reader on every letter**: as
`oddRecordEvaluation_of_programs`, with the entry program correct on the shape of the compilation in a domain
containing its expressions. -/
def oddRecordEvaluationOfReadPrograms (ι : D.presentation.field.K →ₐ[ℚ] L.K) (R : RecordDatum L)
    (laws : R.Laws) (root : L.K) (C : ReadRecordCompilationProgram (period := period) ι R root)
    {d : ℕ} (hd : 0 < d) (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)
    {Dom : Expr R.signature [] [] → Prop} (E : RecordReadEntryProgramOn R laws code Dom) (hC : ∀ x, Dom (C.expr x))
    (K : RecordLegKinds R laws code)
    (family : ClosedRecordFamily (L.toMatrixValuePresentation K.q))
    (finite : (projectiveRay (L.toMatrixValuePresentation K.q).K '' family.functions (K.q * K.q)).Finite)
    (member : ∀ x, blockRecord (fun j => K.width (Expr.kindAt (C.expr x) j))
        (fun j => K.decode (Expr.kindAt (C.expr x) j)) (compiledRecord C.toRecordCompilation laws code x) = 0 ∨
      blockRecord (fun j => K.width (Expr.kindAt (C.expr x) j))
        (fun j => K.decode (Expr.kindAt (C.expr x) j)) (compiledRecord C.toRecordCompilation laws code x) ∈
        family.scaled.functions (∑ j, K.width (Expr.kindAt (C.expr x) j)))
    (witness : Program (OddContext D period ι) (List Unit × List (List (Fin K.q)))
      (oddContextBits D period ι) (physicalTypeSearchSourceEncoding K.q))
    (witness_sound : ∀ x, IsSupportWitness L (blockRecord (fun j => K.width (Expr.kindAt (C.expr x) j))
      (fun j => K.decode (Expr.kindAt (C.expr x) j)) (compiledRecord C.toRecordCompilation laws code x))
      (witness.run x)) :
    OddRecordEvaluation D period where
  L := L
  ι := ι
  datum := R
  laws := laws
  root := root
  compilation := C.toRecordCompilation
  d := d
  hd := hd
  code := code
  hr := hr
  q := K.q
  hq := K.hq
  kinds := R.letters + 1
  width := K.width
  decode := K.decode
  decode_injective := K.decode_injective
  kindOf x := Expr.kindAt (C.expr x)
  kindProgram := kindProgramOf C.toRecordCompilationProgram
  kindProgram_eq := kindProgramOf_run C.toRecordCompilationProgram
  support x z := K.support (C.expr x) z
  family := family
  finite := finite
  member := member
  witness := witness
  witness_sound := witness_sound
  entry := readEntryProgram C E
  entry_eq := readEntryProgram_run C E hC
  factor := factorProgram ι root
  factor_eq := factorProgram_run ι root

end SymPlGH.Evaluation.Odd.Record
