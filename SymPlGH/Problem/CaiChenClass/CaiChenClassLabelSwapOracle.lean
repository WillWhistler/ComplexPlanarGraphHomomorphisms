module

public import SymPlGH.Problem.CaiChen.CaiChenTypeSplitInterface
public import SymPlGH.Problem.CaiChenAdjacent.CaiChenAdjacentSwapCoPrefix
public import SymPlGH.Problem.PresentationPfaffianSwapMachine
public import SymPlGH.Encoding.Table

/-!
# Transporting a costed class-label oracle through a numeric swap

The swap positions remain in the encoded context. A total numeric
list swap defines the transported support and label on every input;
at valid positions it is the typed coordinate transposition. The
original costed class-label oracle supplies the only label query.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- A fixed-language context together with two physically encoded
coordinate positions. -/
abbrev NumericSwapContext (Context : Type) :=
  Context × (ℕ × ℕ)

/-- The bit encoding of `NumericSwapContext Context`. -/
abbrev numericSwapContextEncoding
    {Context : Type}
    (contextEncoding : BitEncoding Context) :
    BitEncoding (NumericSwapContext Context) :=
  prodBitEncoding contextEncoding
    (prodBitEncoding natBitEncoding natBitEncoding)

/-- The arity of a swap context: that of its base context. -/
abbrev numericSwapArity
    {Context : Type}
    (arity : Context → ℕ) :
    NumericSwapContext Context → ℕ :=
  fun context => arity context.1

/-- Interpret the total numeric list swap as a typed tuple. The
list has the original length even for invalid numeric positions. -/
def numericSwapTuple
    {d n : ℕ} (default : Fin d)
    (left right : ℕ)
    (tuple : Fin n → Fin d) :
    Fin n → Fin d :=
  Encoding.Table.entry
    (numericSwapList default (List.ofFn tuple) left right)
    (by simp [numericSwapList])

/-- Serialising a swapped tuple is swapping the serialised list. -/
@[simp] theorem numericSwapTuple_serialization
    {d n : ℕ} (default : Fin d)
    (left right : ℕ)
    (tuple : Fin n → Fin d) :
    List.ofFn (numericSwapTuple default left right tuple) =
      numericSwapList default (List.ofFn tuple)
        left right := by
  exact Encoding.Table.ofFn_entry _ _

/-- The transported support uses the same total numeric operation
as the physical label program, including malformed positions. -/
def NumericSwapSupport
    {Context : Type}
    (d : ℕ) (default : Fin d)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop) :
    (context : NumericSwapContext Context) →
      (Fin (numericSwapArity arity context) → Fin d) → Prop :=
  fun context tuple =>
    support context.1
      (numericSwapTuple default context.2.1 context.2.2 tuple)

/-- The transported label reads the original label after the same
numeric swap. -/
def numericSwapLabel
    {Context : Type}
    (d : ℕ) (default : Fin d)
    (arity : Context → ℕ)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d) :
    (context : NumericSwapContext Context) →
      (Fin (numericSwapArity arity context) → Fin d) → Fin d :=
  fun context tuple =>
    label context.1
      (numericSwapTuple default context.2.1 context.2.2 tuple)

/-- Source-paid row swap followed by the supplied original label
oracle. The context and both positions are retained physically. -/
noncomputable def numericSwapClassLabelProgram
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
      (NumericSwapContext Context × List (Fin d)) ℕ
      (prodBitEncoding
        (numericSwapContextEncoding contextEncoding)
        (listBitEncoding (finBitEncoding d)))
      natBitEncoding := by
  let Row := listBitEncoding (finBitEncoding d)
  let Pair := prodBitEncoding natBitEncoding natBitEncoding
  let C := numericSwapContextEncoding contextEncoding
  let In := prodBitEncoding C Row
  let contextAndPositions : Program _
      (NumericSwapContext Context) In C :=
    projectFirst C Row
  let inputRow : Program _ (List (Fin d)) In Row :=
    projectSecond C Row
  let originalContext : Program _ Context In
      contextEncoding :=
    (projectFirst contextEncoding Pair).comp
      contextAndPositions
  let positions : Program _ (ℕ × ℕ) In Pair :=
    (projectSecond contextEncoding Pair).comp
      contextAndPositions
  let swappedRow : Program _ (List (Fin d)) In Row :=
    (numericSwapFramedListProgram
      (finBitEncoding d) default).comp
        (inputRow.fanout positions)
  exact oracle.program.comp
    (originalContext.fanout swappedRow)

/-- The swap class label program queries the oracle on the swapped row. -/
@[simp] theorem numericSwapClassLabelProgram_run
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
    (context : Context) (left right : ℕ)
    (row : List (Fin d)) :
    (numericSwapClassLabelProgram contextEncoding d
      default arity support label oracle).run
        ((context, (left, right)), row) =
      oracle.program.run
        (context, numericSwapList default row left right) := by
  rfl

/-- The transported program satisfies the standard class-label
oracle interface on the total numerically swapped support. -/
noncomputable def numericSwapClassLabelOracle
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
      (NumericSwapContext Context)
      (numericSwapContextEncoding contextEncoding)
      d (numericSwapArity arity)
      (NumericSwapSupport d default arity support)
      (numericSwapLabel d default arity label) where
  program := numericSwapClassLabelProgram
    contextEncoding d default arity support label oracle
  correct := by
    intro context tuple hsupport
    rw [numericSwapClassLabelProgram_run,
      ← numericSwapTuple_serialization]
    exact oracle.correct context.1
      (numericSwapTuple default
        context.2.1 context.2.2 tuple) hsupport

end SymPlGH.Problem.CaiChen
