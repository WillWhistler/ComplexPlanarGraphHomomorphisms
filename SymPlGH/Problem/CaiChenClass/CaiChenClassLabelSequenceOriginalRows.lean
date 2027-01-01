module

public import SymPlGH.Problem.CaiChenClass.CaiChenClassLabelSequenceInverseRows
public import SymPlGH.Problem.CaiChenClass.CaiChenClassRepresentativeRowProgram

/-!
# Class-representative rows printed in the original coordinate order

The moved-order class-representative program is followed by a retained
inverse-swap row map. The swap list is read from the same encoded
context used by the class-label oracle.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev F_caiChenClassLabelSequenceOriginalRows (d : ℕ) := finBitEncoding d
abbrev Row_caiChenClassLabelSequenceOriginalRows (d : ℕ) := listBitEncoding (F_caiChenClassLabelSequenceOriginalRows d)
abbrev Rows_caiChenClassLabelSequenceOriginalRows (d : ℕ) := listBitEncoding (Row_caiChenClassLabelSequenceOriginalRows d)
abbrev CaiChenClassLabelSequenceOriginalRows.Cache (d : ℕ) := listBitEncoding (Rows_caiChenClassLabelSequenceOriginalRows d)
open CaiChenClassLabelSequenceOriginalRows
abbrev Markers_caiChenClassLabelSequenceOriginalRows := listBitEncoding unitBitEncoding
abbrev State_caiChenClassLabelSequenceOriginalRows (d : ℕ) :=
  prodBitEncoding Markers_caiChenClassLabelSequenceOriginalRows (Rows_caiChenClassLabelSequenceOriginalRows d)
abbrev Pair_caiChenClassLabelSequenceOriginalRows :=
  prodBitEncoding natBitEncoding natBitEncoding
abbrev CaiChenClassLabelSequenceOriginalRows.Pairs := listBitEncoding Pair_caiChenClassLabelSequenceOriginalRows

/-- A single costed program prints the selected class representatives
back in the original coordinate order. It consumes a supplied moved
frame and fresh cache. -/
noncomputable def numericSwapSequenceOriginalClassRowsProgram
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d)
    (oracle : CostedClassLabelOracle
      Context contextEncoding d arity support label) :
    Program
      (((NumericSwapSequenceContext Context ×
          ((List Unit × List (List (Fin d))) ×
            List (List (List (Fin d))))) × Fin d))
      (List (List (Fin d)))
      (prodBitEncoding
        (prodBitEncoding
          (numericSwapSequenceContextEncoding contextEncoding)
          (prodBitEncoding (State_caiChenClassLabelSequenceOriginalRows d) (Cache d)))
        (F_caiChenClassLabelSequenceOriginalRows d))
      (Rows_caiChenClassLabelSequenceOriginalRows d) := by
  let C := numericSwapSequenceContextEncoding contextEncoding
  let StateCache := prodBitEncoding (State_caiChenClassLabelSequenceOriginalRows d) (Cache d)
  let ContextState := prodBitEncoding C StateCache
  let Input := prodBitEncoding ContextState (F_caiChenClassLabelSequenceOriginalRows d)
  let original : Program _ _ Input ContextState :=
    projectFirst ContextState (F_caiChenClassLabelSequenceOriginalRows d)
  let context : Program _ _ Input C :=
    (projectFirst C StateCache).comp original
  let positions : Program _ _ Input Pairs :=
    (projectSecond contextEncoding Pairs).comp context
  let movedRows : Program _ _ Input (Rows_caiChenClassLabelSequenceOriginalRows d) :=
    classRepresentativeRowProgram
      C d default operation
      (numericSwapSequenceArity arity)
      (NumericSwapSequenceSupport d default arity support)
      (numericSwapSequenceLabel d default arity label)
      (numericSwapSequenceClassLabelOracle
        contextEncoding d default arity support label oracle)
  exact (numericInverseSwapSequenceRowsProgram d default).comp
    (positions.fanout movedRows)

/-- The original rows program prints the class-representative rows in the original coordinate
    order. -/
@[simp] theorem numericSwapSequenceOriginalClassRowsProgram_run
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d)
    (oracle : CostedClassLabelOracle
      Context contextEncoding d arity support label)
    (context : Context) (positions : List (ℕ × ℕ))
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (cache : List (List (List (Fin d))))
    (classId : Fin d) :
    (numericSwapSequenceOriginalClassRowsProgram
      contextEncoding d default operation arity support label
      oracle).run
        (((context, positions), ((markers, rows), cache)), classId) =
      (numericInverseSwapSequenceRowsProgram d default).run
        (positions,
          (classRepresentativeRowProgram
            (numericSwapSequenceContextEncoding contextEncoding)
            d default operation
            (numericSwapSequenceArity arity)
            (NumericSwapSequenceSupport d default arity support)
            (numericSwapSequenceLabel d default arity label)
            (numericSwapSequenceClassLabelOracle
              contextEncoding d default arity support label oracle)).run
                (((context, positions),
                  ((markers, rows), cache)), classId)) := by
  rfl

end SymPlGH.Problem.CaiChen
