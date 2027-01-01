module

public import SymPlGH.Problem.CaiChenClass.CaiChenClassLabelSequenceRow
public import SymPlGH.Problem.CaiChenAdjacent.CaiChenAdjacentCompressedSequence
public import SymPlGH.Encoding.Table

/-!
# Class labels after a physical swap sequence

The encoded context carries the original fixed-language context and a
list of numeric coordinate pairs. On a queried new-order row, the
costed row machine runs those swaps in reverse and calls the original
class-label oracle.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev Row_caiChenClassLabelSequenceOracle (d : ℕ) := listBitEncoding (finBitEncoding d)
abbrev Pair_caiChenClassLabelSequenceOracle := prodBitEncoding natBitEncoding natBitEncoding
abbrev CaiChenClassLabelSequenceOracle.Pairs := listBitEncoding Pair_caiChenClassLabelSequenceOracle
open CaiChenClassLabelSequenceOracle

/-- Original context plus the complete forward numeric swap row. -/
abbrev NumericSwapSequenceContext (Context : Type) :=
  Context × List (ℕ × ℕ)

/-- The bit encoding of `NumericSwapSequenceContext Context`, as pairs of `contextEncoding` and
    `Pairs`. -/
abbrev numericSwapSequenceContextEncoding
    {Context : Type} (contextEncoding : BitEncoding Context) :
    BitEncoding (NumericSwapSequenceContext Context) :=
  prodBitEncoding contextEncoding Pairs

/-- The arity of a swap-sequence context: that of its base context. -/
abbrev numericSwapSequenceArity
    {Context : Type} (arity : Context → ℕ) :
    NumericSwapSequenceContext Context → ℕ :=
  fun context => arity context.1

/-- Apply the typed inverse of a forward swap sequence. -/
def inverseTypedSwapSequence {d n : ℕ}
    (positions : List (Fin n × Fin n))
    (tuple : Fin n → Fin d) : Fin n → Fin d :=
  match positions with
  | [] => tuple
  | pair :: rest =>
      swapTuple pair.1 pair.2
        (inverseTypedSwapSequence rest tuple)

/-- The recursively transported relation is the original relation
on the inverse-transformed tuple. -/
theorem adjacentSwapRelationSequence_iff_inverse
    {d n : ℕ}
    (relation : (Fin n → Fin d) → Prop)
    (positions : List (Fin n × Fin n))
    (tuple : Fin n → Fin d) :
    AdjacentSwapRelationSequence relation positions tuple ↔
      relation (inverseTypedSwapSequence positions tuple) := by
  induction positions generalizing relation with
  | nil => rfl
  | cons pair rest ih =>
      simpa only [AdjacentSwapRelationSequence,
        inverseTypedSwapSequence, SwappedRelation] using
        (ih (SwappedRelation relation pair.1 pair.2))

/-- Interpret the inverse physical row as a typed tuple, including
for out-of-range numeric positions. -/
def numericSwapSequenceTuple
    {d n : ℕ} (default : Fin d)
    (positions : List (ℕ × ℕ))
    (tuple : Fin n → Fin d) : Fin n → Fin d :=
  SymPlGH.Encoding.Table.entry
    (numericSwapSequenceRow default
      (List.ofFn tuple) positions.reverse)
    (by simp)

/-- Serialising a swapped tuple is swapping the serialised row. -/
@[simp] theorem numericSwapSequenceTuple_serialization
    {d n : ℕ} (default : Fin d)
    (positions : List (ℕ × ℕ))
    (tuple : Fin n → Fin d) :
    List.ofFn (numericSwapSequenceTuple default positions tuple) =
      numericSwapSequenceRow default
        (List.ofFn tuple) positions.reverse := by
  exact SymPlGH.Encoding.Table.ofFn_entry _ _

/-- Reversing the physical swap list realizes the typed inverse of a
forward sequence on every canonical full row. -/
theorem numericSwapSequenceRow_reverse_typed
    {d n : ℕ} (default : Fin d)
    (positions : List (Fin n × Fin n))
    (tuple : Fin n → Fin d) :
    numericSwapSequenceRow default (List.ofFn tuple)
      ((positions.map fun pair =>
        (pair.1.val, pair.2.val)).reverse) =
      List.ofFn (inverseTypedSwapSequence positions tuple) := by
  induction positions with
  | nil => rfl
  | cons pair rest ih =>
      rw [List.map_cons, List.reverse_cons]
      rw [numericSwapSequenceRow_append]
      rw [ih]
      simp only [numericSwapSequenceRow,
        List.foldl_cons, List.foldl_nil]
      exact SymPlGH.Problem.numericSwapList_ofFn
        default (inverseTypedSwapSequence rest tuple)
          pair.1 pair.2

/-- Typed positions identify the total numeric interpretation with
the inverse of the actual forward swap sequence. -/
theorem numericSwapSequenceTuple_of_valid
    {d n : ℕ} (default : Fin d)
    (positions : List (Fin n × Fin n))
    (tuple : Fin n → Fin d) :
    numericSwapSequenceTuple default
      (positions.map fun pair =>
        (pair.1.val, pair.2.val)) tuple =
      inverseTypedSwapSequence positions tuple := by
  apply List.ofFn_injective
  rw [numericSwapSequenceTuple_serialization]
  exact numericSwapSequenceRow_reverse_typed default positions tuple

/-- Total transported support read through the inverse physical row. -/
def NumericSwapSequenceSupport
    {Context : Type}
    (d : ℕ) (default : Fin d)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop) :
    (context : NumericSwapSequenceContext Context) →
      (Fin (numericSwapSequenceArity arity context) → Fin d) → Prop :=
  fun context tuple =>
    support context.1
      (numericSwapSequenceTuple default context.2 tuple)

/-- Total transported class label on the same inverse row. -/
def numericSwapSequenceLabel
    {Context : Type}
    (d : ℕ) (default : Fin d)
    (arity : Context → ℕ)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d) :
    (context : NumericSwapSequenceContext Context) →
      (Fin (numericSwapSequenceArity arity context) → Fin d) → Fin d :=
  fun context tuple =>
    label context.1
      (numericSwapSequenceTuple default context.2 tuple)

/-- On typed positions, the total numeric support is exactly the
relation obtained by the physical frame's swap sequence. -/
theorem numericSwapSequenceSupport_of_valid
    {Context : Type}
    (d : ℕ) (default : Fin d)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (context : Context)
    (positions : List (Fin (arity context) × Fin (arity context)))
    (tuple : Fin (arity context) → Fin d) :
    NumericSwapSequenceSupport d default arity support
      (context, positions.map fun pair =>
        (pair.1.val, pair.2.val)) tuple ↔
      AdjacentSwapRelationSequence
        (support context) positions tuple := by
  rw [adjacentSwapRelationSequence_iff_inverse]
  simp only [NumericSwapSequenceSupport,
    numericSwapSequenceTuple_of_valid]

/-- On typed positions, the transported class label is the original
class label of the inverse-transformed row. -/
theorem numericSwapSequenceLabel_of_valid
    {Context : Type}
    (d : ℕ) (default : Fin d)
    (arity : Context → ℕ)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d)
    (context : Context)
    (positions : List (Fin (arity context) × Fin (arity context)))
    (tuple : Fin (arity context) → Fin d) :
    numericSwapSequenceLabel d default arity label
      (context, positions.map fun pair =>
        (pair.1.val, pair.2.val)) tuple =
      label context (inverseTypedSwapSequence positions tuple) := by
  simp only [numericSwapSequenceLabel,
    numericSwapSequenceTuple_of_valid]

/-- Physically invert the supplied swap row, then query the original
costed class-label oracle once. -/
noncomputable def numericSwapSequenceClassLabelProgram
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (default : Fin d)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d)
    (oracle : CostedClassLabelOracle
      Context contextEncoding d arity support label) :
    Program
      (NumericSwapSequenceContext Context × List (Fin d)) ℕ
      (prodBitEncoding
        (numericSwapSequenceContextEncoding contextEncoding)
        (Row_caiChenClassLabelSequenceOracle d)) natBitEncoding := by
  let C := numericSwapSequenceContextEncoding contextEncoding
  let In := prodBitEncoding C (Row_caiChenClassLabelSequenceOracle d)
  let context : Program _ _ In C := projectFirst C (Row_caiChenClassLabelSequenceOracle d)
  let original : Program _ Context In contextEncoding :=
    (projectFirst contextEncoding Pairs).comp context
  let positions : Program _ (List (ℕ × ℕ)) In Pairs :=
    (projectSecond contextEncoding Pairs).comp context
  let row : Program _ (List (Fin d)) In (Row_caiChenClassLabelSequenceOracle d) :=
    projectSecond C (Row_caiChenClassLabelSequenceOracle d)
  let oldOrder : Program _ (List (Fin d)) In (Row_caiChenClassLabelSequenceOracle d) :=
    (numericInverseSwapSequenceRowProgram d default).comp
      (row.fanout positions)
  exact oracle.program.comp (original.fanout oldOrder)

/-- The swap sequence class label program queries the oracle on the swapped row. -/
@[simp] theorem numericSwapSequenceClassLabelProgram_run
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (default : Fin d)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d)
    (oracle : CostedClassLabelOracle
      Context contextEncoding d arity support label)
    (context : Context) (positions : List (ℕ × ℕ))
    (row : List (Fin d)) :
    (numericSwapSequenceClassLabelProgram
      contextEncoding d default arity support label oracle).run
        ((context, positions), row) =
      oracle.program.run
        (context,
          numericSwapSequenceRow default row positions.reverse) := by
  rfl

/-- One costed label oracle for the complete physically supplied
swap list. Its correctness holds for the total numeric support. -/
noncomputable def numericSwapSequenceClassLabelOracle
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (default : Fin d)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d)
    (oracle : CostedClassLabelOracle
      Context contextEncoding d arity support label) :
    CostedClassLabelOracle
      (NumericSwapSequenceContext Context)
      (numericSwapSequenceContextEncoding contextEncoding)
      d (numericSwapSequenceArity arity)
      (NumericSwapSequenceSupport d default arity support)
      (numericSwapSequenceLabel d default arity label) where
  program := numericSwapSequenceClassLabelProgram
    contextEncoding d default arity support label oracle
  correct := by
    intro context tuple hsupport
    rw [numericSwapSequenceClassLabelProgram_run,
      ← numericSwapSequenceTuple_serialization]
    exact oracle.correct context.1
      (numericSwapSequenceTuple default context.2 tuple) hsupport

/-- On the support carried by the checked multi-swap frame, the
physical composite oracle returns the original class identifier of
the inverse-transformed tuple. -/
theorem numericSwapSequenceClassLabelOracle_valid
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (default : Fin d)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d)
    (oracle : CostedClassLabelOracle
      Context contextEncoding d arity support label)
    (context : Context)
    (positions : List (Fin (arity context) × Fin (arity context)))
    (tuple : Fin (arity context) → Fin d)
    (hsupport : AdjacentSwapRelationSequence
      (support context) positions tuple) :
    (numericSwapSequenceClassLabelOracle contextEncoding d default
      arity support label oracle).program.run
        ((context,
          positions.map fun pair =>
            (pair.1.val, pair.2.val)),
          List.ofFn tuple) =
      (label context
        (inverseTypedSwapSequence positions tuple)).val := by
  have hnumeric : NumericSwapSequenceSupport d default arity support
      (context, positions.map fun pair =>
        (pair.1.val, pair.2.val)) tuple :=
    (numericSwapSequenceSupport_of_valid d default arity support
      context positions tuple).2 hsupport
  have hcorrect :=
    (numericSwapSequenceClassLabelOracle contextEncoding d default
      arity support label oracle).correct
        (context, positions.map fun pair =>
          (pair.1.val, pair.2.val)) tuple hnumeric
  simpa only [numericSwapSequenceLabel_of_valid] using hcorrect

end SymPlGH.Problem.CaiChen
