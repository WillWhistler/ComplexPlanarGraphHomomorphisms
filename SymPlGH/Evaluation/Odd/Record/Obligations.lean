module

public import SymPlGH.Evaluation.Odd.Record.Entry
public import SymPlGH.Evaluation.Odd.Record.ReadShape
public import SymPlGH.Evaluation.Odd.Record.Expansion
public import SymPlGH.Evaluation.Odd.Record.BendingDatum
public import SymPlGH.Geometry.PlaneTreeData
public import SymPlGH.Evaluation.Odd.CommonRoute

/-!
# The odd cyclic evaluator from the record obligations

Lemmas 15.18, 15.19, 15.23, 15.24 and 15.25, and Lemma 15.7.

* `OddRecordInputs`: the datum of Theorem 15.1 at a support pair: a record field with its embedding,
  the datum of the coupons of the expanded diagram (`base`) with its laws, the duality of its
  letters an involution and its snake identities, the fixed root `√q`, the coupons of the
  expanded diagram with their laws (`ExpansionTable`, on letters typed by degrees, read by their
  charges modulo the period), and the alphabet coding the labels. The record datum (`OddRecordInputs.datum`) is
  `base` with the rotations of its coupons (`RecordDatum.bendDatum`): the record of Lemma 15.18 has
  no strand between two coupons, every such strand being bent to the perimeter and closed by a
  cap.
* `OddRecordInputs.Obligations I`: the remaining statements for these inputs: the plane tree program
  of the inputs (`planeTree`), the record compilation program from it, with a reader on every
  letter of its tree state (`compile`, Lemma 15.18), the entry program on the records of
  that shape (`entry`, Lemma 15.24), the blocks of labels of the kinds with the numerical
  family of the block records (`numerical`, Lemma 15.19) and the support witness (`support`,
  Lemma 15.23) of every compilation.
* `oddRecordEvaluation_of_obligations`: the odd record evaluation from them (the factor (v) is
  `factorProgram`).
* `oddCyclicEvaluatorsAtRoots_of_obligations`: inputs with their obligations at every support
  pair with flat normalizations of every two-power cyclic presentation with finite raw type and
  conjugation roots give `Sorted.OddCyclicEvaluatorsAtRoots`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen
open SymPlGH.Evaluation.Summation

variable {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P}

/-- The graph of an input of the record. -/
abbrev oddGraph {D : FramedProductData P Rp} {period : ℕ} {L : ExactFieldPresentation}
    {ι : D.presentation.field.K →ₐ[ℚ] L.K} (x : OddContext D period ι) : GraphCode :=
  x.val.val.val.val.graph.val

/-- **The datum of Theorem 15.1 at a support pair.** -/
structure OddRecordInputs (D : FramedProductData P Rp) (period : ℕ) where
  L : ExactFieldPresentation
  ι : D.presentation.field.K →ₐ[ℚ] L.K
  /-- The datum of the coupons of the expanded diagram. -/
  base : RecordDatum L
  baseLaws : base.Laws
  /-- The duality of the letters is an involution (Section 15). -/
  dual_dual : ∀ a, base.dual (base.dual a) = a
  /-- The snake identities of the cups and caps of the letters (Section 15). -/
  snake : base.Snake
  root : L.K
  /-- Lemma 15.18: the record compilation along every plane tree program, with the shape of Lemmas 15.18 and 15.23 and a
  reader on every letter of its tree state. -/
  compile : Geometry.PlaneTreeProgram (oddContextBits D period ι) oddGraph →
    Nonempty (ReadRecordCompilationProgram (period := period) ι (base.bendDatum dual_dual) root)
  d : ℕ
  hd : 0 < d
  code : (base.bendDatum dual_dual).Perms ↪ Fin d
  hr : ∀ a, (base.bendDatum dual_dual).readerCount a ≤ d

/-- **The record datum of the inputs**: the datum of the coupons with the rotations of its coupons
(Lemma 15.18: every strand between two coupons is bent to the perimeter). -/
abbrev OddRecordInputs.datum {D : FramedProductData P Rp} {period : ℕ} (I : OddRecordInputs D period) :
    RecordDatum I.L :=
  I.base.bendDatum I.dual_dual

/-- The laws of the record datum are those of the datum of the coupons. -/
theorem OddRecordInputs.laws {D : FramedProductData P Rp} {period : ℕ} (I : OddRecordInputs D period) :
    I.datum.Laws :=
  I.base.bendDatum_laws I.dual_dual I.baseLaws

/-- **(Section 15) for given inputs**: blocks of labels for the kinds of the record terms (`K`), one closed
family on the labels with finitely many rays containing the block record of every record (ii), and for every read
record compilation a support witness program of its block records (iii). Both read the records on the same blocks. -/
def OddRecordInputs.NumericalSupport {D : FramedProductData P Rp} {period : ℕ} (I : OddRecordInputs D period) : Prop :=
  ∃ (K : RecordLegKinds I.datum I.laws I.code)
    (family : ClosedRecordFamily (I.L.toMatrixValuePresentation K.q)),
    (projectiveRay (I.L.toMatrixValuePresentation K.q).K '' family.functions (K.q * K.q)).Finite ∧
    (∀ e : Expr I.datum.signature [] [],
      blockRecord (fun j => K.width (Expr.kindAt e j)) (fun j => K.decode (Expr.kindAt e j))
          (Expr.tupleRecord I.code (I.datum.recordOf I.laws e)) = 0 ∨
        blockRecord (fun j => K.width (Expr.kindAt e j)) (fun j => K.decode (Expr.kindAt e j))
          (Expr.tupleRecord I.code (I.datum.recordOf I.laws e)) ∈
          family.scaled.functions (∑ j, K.width (Expr.kindAt e j))) ∧
    ∀ C : ReadRecordCompilationProgram (period := period) I.ι I.datum I.root,
      ∃ witness : Program (OddContext D period I.ι) (List Unit × List (List (Fin K.q)))
        (oddContextBits D period I.ι) (physicalTypeSearchSourceEncoding K.q),
        ∀ x, IsSupportWitness I.L (blockRecord (fun j => K.width (Expr.kindAt (C.expr x) j))
          (fun j => K.decode (Expr.kindAt (C.expr x) j)) (compiledRecord C.toRecordCompilation I.laws I.code x))
          (witness.run x)

/-- **The obligations of Lemmas 15.18, 15.19, 15.23 and 15.24 for given inputs.** -/
structure OddRecordInputs.Obligations {D : FramedProductData P Rp} {period : ℕ}
    (I : OddRecordInputs D period) : Prop where
  /-- A plane tree program for the inputs (Section 12 and Lemma 13.28). -/
  planeTree : Nonempty (Geometry.PlaneTreeProgram (oddContextBits D period I.ι) oddGraph)
  /-- Lemma 15.18: the record compilation program from a plane tree program, with the shape of
  Lemmas 15.18 and 15.23 and a reader on every letter of its tree state (Section 15). -/
  compile : Geometry.PlaneTreeProgram (oddContextBits D period I.ι) oddGraph →
    Nonempty (ReadRecordCompilationProgram (period := period) I.ι I.datum I.root)
  /-- Lemma 15.24: the entry program on the records with a reader on every letter. -/
  entry : Nonempty (RecordReadEntryProgram I.datum I.laws I.code)
  /-- Lemmas 15.19 and 15.23: blocks of labels for the kinds of the record terms, one closed family on the labels with
  finitely many rays containing the block record of every record, and a support witness program of the block
  record of every compiled record. -/
  numericalSupport : I.NumericalSupport

/-- **(for Theorem 15.1) at a cyclic presentation**, from the odd record evaluation at every support pair
with flat normalizations. -/
theorem supportPairCommonEvaluationAt_of_records {D : FramedProductData P Rp} {period : ℕ}
    (C : FramedCyclicPresentation D period)
    (records : C.HasFiniteRawType → D.ConjugationRoots →
      ∀ pair : OddSupportPair (FramedCyclicPresentation.localPalette D period),
        pair.left.FlatSupportResources → pair.right.FlatSupportResources →
          Nonempty (OddRecordEvaluation D period)) :
    SupportPairCommonEvaluationAt C := by
  intro finite roots pair left right
  obtain ⟨E⟩ := records finite roots pair left right
  exact ⟨E.L, E.ι, OddContext D period E.ι, oddContextBits D period E.ι, E.q,
    commonEvaluation_of_record E.ι E.datum E.laws E.root E.compilation E.hd E.code E.hr E.hq E.width
      E.decode E.decode_injective E.kindOf E.kindProgram E.kindProgram_eq E.support E.family E.finite
      E.member E.witness E.witness_sound E.entry E.entry_eq E.factor E.factor_eq⟩

end SymPlGH.Evaluation.Odd.Record
