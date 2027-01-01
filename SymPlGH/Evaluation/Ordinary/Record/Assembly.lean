module

public import SymPlGH.Evaluation.Ordinary.Record.Tagged
public import SymPlGH.Evaluation.Summation.Direct
public import SymPlGH.Evaluation.Ordinary.Normal

/-!
# The typed parity evaluator from its record

Theorem 17.1 (the five statements Table, Family, Support, Entries and Scale, to which Theorem 12.10
applies, values multiplying over components), Theorem 17.23 (the tagged closed diagram and the averaged trace
`[D] = tr(D) / |J₀|`).

**Tables.** `TypedRecordTables L` is the fixed finite data of the record over a presented field
`L`: a coupon signature over finitely many letters with their dimensions, the matrix of every
coupon, and on every letter a finite family of tags summing to the identity (the readers of
Lemma 17.27; on a typed `X` the operators `E_k = j^* Π_k j`, which need not be orthogonal
projections). A tagged closed diagram is a closed plane expression over the signature
(`Odd.Record.Expr`) with a tag at every reader.

**Record.** The record of a closed expression `e` at tags `z` is the value of `e` with every
reader replaced by its tag (`TypedRecordTables.record`, through `taggedValue`). Summing all tags
restores the value of `e` (`TypedRecordTables.record_sum`, Theorem 17.23). On tuples of one alphabet
`Fin d`, one letter per reader, the record is read by `tupleTagged`.

**Evaluation.** `TypedRecordEvaluation P` collects, at a presentation `P`, a record field `L`
with an embedding of the coefficient field, the tables, the expression of every nonempty connected input, the
factor `c`, the record identity `Z = c · value(e)` (Theorem 17.23), and the inputs Family, Support, Entries and
Scale of Theorem 12.10 for the record on tuples: the numerical family with finitely many rays (Lemma 17.24), the
support witness program (Lemma 17.26), the complete-entry program (Lemma 17.27) and the factor program (Lemma 17.28).

* `TypedRecordEvaluation.commonEvaluation`: the five hypotheses of Theorem 12.10.
* `typedParityConnectedRecords_of_recordEvaluation`: Lemma 17.26 on connected inputs.
* `typedParityEvaluation_of_recordEvaluations`: the typed parity evaluator (Theorem 17.1) from a
  record evaluation at every presentation of the normal form of Section 17.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen
open SymPlGH.Evaluation.Summation SymPlGH.Evaluation.Odd.Record
open scoped BigOperators

/-- **The fixed tables of the typed parity record** (Lemmas 17.27 and 17.19) over `L`:
letters with their dimensions, coupons with their matrices, and on every letter a finite family
of tags summing to the identity. -/
structure TypedRecordTables (L : ExactFieldPresentation) where
  /-- The number of letters (wire types). -/
  letters : ℕ
  /-- The dimension of every letter. -/
  dim : Fin letters → ℕ
  /-- The coupons with their input and output words. -/
  signature : CouponSignature letters
  /-- The matrix of every coupon. -/
  mat : ∀ k, Matrix (WordIdx dim (signature.output k)) (WordIdx dim (signature.input k)) L.K
  /-- The number of tags on every letter. -/
  readers : Fin letters → ℕ
  /-- The tags on every letter. -/
  tag : ∀ a, Fin (readers a) → Matrix (Fin (dim a)) (Fin (dim a)) L.K
  /-- The tags on every letter resolve the identity (Lemma 17.27; `∑_k j^* Π_k j = I` on `X`). -/
  complete : ∀ a, ∑ i, tag a i = 1

namespace TypedRecordTables

variable {L : ExactFieldPresentation} (T : TypedRecordTables L)

/-- The value of a closed expression over the tables. -/
def value (e : Expr T.signature [] []) : L.K :=
  Expr.value T.dim T.mat e () ()

/-- **The record of a closed expression** (Lemma 17.27): its value with every reader at
its tag. -/
def record (e : Expr T.signature [] []) (z : Tags T.readers e) : L.K :=
  taggedValue T.readers T.dim T.mat T.tag e z () ()

/-- **Summing the tags restores the value** (Theorem 17.23). -/
theorem record_sum (e : Expr T.signature [] []) : ∑ z, T.record e z = T.value e := by
  have := congrFun (congrFun (sum_taggedValue T.readers T.dim T.mat T.tag T.complete e) ()) ()
  rw [Matrix.sum_apply] at this
  exact this

/-- The record on tuples of the alphabet `Fin d`. -/
def tupleRecord {d : ℕ} (e : Expr T.signature [] []) : (Fin (tagCount e) → Fin d) → L.K :=
  tupleTagged e (T.record e)

/-- The record on tuples sums to the value. -/
theorem tupleRecord_sum {d : ℕ} (hr : ∀ a, T.readers a ≤ d) (e : Expr T.signature [] []) :
    ∑ t, T.tupleRecord (d := d) e t = T.value e := by
  rw [← T.record_sum e]
  exact sum_tupleTagged hr e (T.record e)

end TypedRecordTables

/-- **The record evaluation of the typed parity branch** (for Lemma 17.27) at a presentation
`P`: a record field `L` with an embedding `ι` of the coefficient field, the fixed tables, the closed expression
of every nonempty connected input with the record identity `Z(G) = c(G) · value(e(G))`, and the inputs Family,
Support, Entries and Scale of Theorem 12.10 for the record on tuples of one alphabet `Fin d`. -/
structure TypedRecordEvaluation {q : ℕ} (P : Presentation q) where
  /-- The record field. -/
  L : ExactFieldPresentation
  /-- The embedding of the coefficient field. -/
  ι : P.field.K →ₐ[ℚ] L.K
  /-- The fixed tables. -/
  tables : TypedRecordTables L
  /-- The tagged closed diagram of every input (Theorem 17.23). -/
  expr : NonemptyConnectedPublicGraphInput → Expr tables.signature [] []
  /-- The factor `c` (Theorem 17.23). -/
  scalar : NonemptyConnectedPublicGraphInput → L.K
  /-- **The record identity** `Z = c · value(e)` (Theorem 17.23). -/
  value_eq : ∀ G, ι (value P G.val.val) = scalar G * tables.value (expr G)
  /-- The size of the alphabet. -/
  d : ℕ
  /-- The alphabet is nonempty. -/
  hd : 0 < d
  /-- Every tag has a letter. -/
  hr : ∀ a, tables.readers a ≤ d
  /-- (ii) The numerical family Lemma 17.24. -/
  family : ClosedRecordFamily (L.toMatrixValuePresentation d)
  /-- (ii) Finitely many rays at the square arity. -/
  finite : (projectiveRay (L.toMatrixValuePresentation d).K '' family.functions (d * d)).Finite
  /-- (ii) Every nonzero record is a nonzero multiple of a member. -/
  member : ∀ G, tables.tupleRecord (d := d) (expr G) = 0 ∨
    tables.tupleRecord (d := d) (expr G) ∈ family.scaled.functions (tagCount (expr G))
  /-- (iii) The support witness program (Lemma 17.26). -/
  witness : Program NonemptyConnectedPublicGraphInput (List Unit × List (List (Fin d)))
    nonemptyConnectedPublicGraphBits (physicalTypeSearchSourceEncoding d)
  /-- (iii) Its correctness. -/
  witness_sound : ∀ G, IsSupportWitness L (tables.tupleRecord (d := d) (expr G)) (witness.run G)
  /-- (iv) The complete-entry program (Lemma 17.27). -/
  entry : Program (RecordEntryQuery NonemptyConnectedPublicGraphInput d) L.K
    (recordEntryQueryBits nonemptyConnectedPublicGraphBits) L.toValueCodecPresentation.bitEncoding
  /-- (iv) Its correctness on complete tuples. -/
  entry_eq : ∀ G (z : Fin (tagCount (expr G)) → Fin d),
    entry.run (G, List.ofFn z) = tables.tupleRecord (d := d) (expr G) z
  /-- (v) The factor program (Lemma 17.28). -/
  factor : Program NonemptyConnectedPublicGraphInput L.K nonemptyConnectedPublicGraphBits L.toValueCodecPresentation.bitEncoding
  /-- (v) Its correctness. -/
  factor_eq : ∀ G, factor.run G = scalar G

namespace TypedRecordEvaluation

variable {q : ℕ} {P : Presentation q} (E : TypedRecordEvaluation P)

/-- **Theorem 17.23 and Lemmas 17.24, 17.26, 17.27 and 17.28 are the five hypotheses of Theorem 12.10.** -/
def commonEvaluation :
    CommonEvaluation E.L nonemptyConnectedPublicGraphBits nonemptyConnectedPublicGraphBits E.d
      (fun G => E.ι (value P G.val.val)) :=
  let arity : NonemptyConnectedPublicGraphInput → ℕ := fun G => tagCount (E.expr G)
  let record : (G : NonemptyConnectedPublicGraphInput) → (Fin (arity G) → Fin E.d) → E.L.K :=
    fun G => E.tables.tupleRecord (d := E.d) (E.expr G)
  { alphabet_pos := E.hd
    arity := arity
    record := record
    scalar := E.scalar
    compile := Program.identity nonemptyConnectedPublicGraphBits
    value_eq := fun G => by
      change E.ι (value P G.val.val) = E.scalar G * ∑ z, E.tables.tupleRecord (d := E.d) (E.expr G) z
      rw [E.tables.tupleRecord_sum E.hr, E.value_eq]
    family := E.family
    finite := E.finite
    member := E.member
    witness := E.witness
    witness_sound := E.witness_sound
    ratio := directRatio E.L arity record E.entry
    ratio_eq := by
      intro reference z₀ hz₀ z
      refine (directRatio_run E.L arity record E.entry _).trans ?_
      change E.entry.run (reference.val.1, List.ofFn z) *
        ((E.entry.run (reference.val.1, reference.val.2) : E.L.K))⁻¹ = _
      rw [← hz₀, E.entry_eq, E.entry_eq]
      exact (div_eq_mul_inv _ _).symm
    scale := directScale E.L arity record E.entry E.factor
    scale_eq := by
      intro reference z₀ hz₀ _
      refine (directScale_run E.L arity record E.entry E.factor _).trans ?_
      change E.factor.run reference.val.1 * E.entry.run (reference.val.1, reference.val.2) * _ = _
      rw [← hz₀, E.entry_eq, E.factor_eq] }

end TypedRecordEvaluation

/-- **(Lemma 17.26) on connected inputs** from a record evaluation. -/
theorem typedParityConnectedRecords_of_recordEvaluation {q : ℕ} {P : Presentation q}
    (E : TypedRecordEvaluation P) : TypedParityConnectedRecords P :=
  ⟨E.L, E.ι, NonemptyConnectedPublicGraphInput, nonemptyConnectedPublicGraphBits, E.d,
    ⟨E.commonEvaluation⟩⟩

/-- **The typed parity evaluator** (Theorem 17.1) from a record evaluation at every
presentation of the normal form of Section 17 (scale one, unit diagonal, class size and order at
least two, finite raw type, a nonzero odd moment). -/
theorem typedParityEvaluation_of_recordEvaluations
    (records : ∀ {q : ℕ} (P : Presentation q)
      (L : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (P.interaction.table x y)),
      L.scale = 1 → (∀ a, L.core a a = 1) → 2 ≤ L.rowSize → 2 ≤ L.order →
      SymPlGH.Assembly.EdgeProblem.FRT (.ordinary P) →
      (∃ a n, Odd n ∧ SymPlGH.Evaluation.Parity.liftMoment L a n ≠ 0) →
      Nonempty (TypedRecordEvaluation P)) :
    TypedParityEvaluation := by
  intro q P L scale diag rowSize order finite odd
  obtain ⟨E⟩ := records P L scale diag rowSize order finite odd
  exact typedParityConnectedRecords_of_recordEvaluation E

end SymPlGH.Evaluation.Ordinary.TypedRecord
