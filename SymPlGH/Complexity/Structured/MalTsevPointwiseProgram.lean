module

public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.Finite
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Encoding.Table

/-!
# Source-paid pointwise finite-domain ternary operation

The Dyer–Richerby witness machines repeatedly combine three tuples
under one fixed Mal'tsev table. This program prints the pointwise
combination of three framed lists in standard TM2 time. A supplied
default makes it total on unequal list lengths. Equal-length rows
recover the exact finite-index tuple operation.

This is an arithmetic primitive, not the witness-table update or
membership machine.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH

abbrev MalTsevPointwiseProgram.E (d : ℕ) := finBitEncoding d
open MalTsevPointwiseProgram
abbrev MalTsevPointwiseProgram.L (d : ℕ) := listBitEncoding (E d)
abbrev MalTsevPointwiseProgram.P (d : ℕ) := prodBitEncoding (E d) (E d)
abbrev MalTsevPointwiseProgram.T (d : ℕ) :=
  prodBitEncoding (prodBitEncoding (L d) (L d)) (L d)

/-- The fixed operation table is compiled into finite TM2 control. -/
noncomputable def malTsevEntryProgram (d : ℕ)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program ((Fin d × Fin d) × Fin d) (Fin d)
      (prodBitEncoding (P d) (E d)) (E d) :=
  ofFiniteDomain (prodBitEncoding (P d) (E d)) (E d)
    (fun entry => operation entry.1.1 entry.1.2 entry.2)

/-- The program applies the ternary operation to three domain values. -/
@[simp] theorem malTsevEntryProgram_run (d : ℕ)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (first second third : Fin d) :
    (malTsevEntryProgram d operation).run
      ((first, second), third) =
      operation first second third := rfl

/-- Pointwise ternary operation over framed lists. The first list
determines the output length; missing later entries use `default`. -/
noncomputable def malTsevPointwiseProgram (d : ℕ)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program
      ((List (Fin d) × List (Fin d)) × List (Fin d))
      (List (Fin d))
      (prodBitEncoding (prodBitEncoding (L d) (L d)) (L d))
      (L d) :=
  (mapFramedList (malTsevEntryProgram d operation)).comp
    ((zipFramedListsWithDefault (P d) (E d) default).comp
      ((zipFramedListsWithDefault (E d) (E d) default).mapFirst
        (L d)))

/-- The program applies the ternary operation pointwise to three lists, reading missing entries of
    the second and third as the default. -/
@[simp] theorem malTsevPointwiseProgram_run (d : ℕ)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (first second third : List (Fin d)) :
    (malTsevPointwiseProgram d default operation).run
      ((first, second), third) =
      (first.mapIdx fun index left =>
        (left, second[index]?.getD default)).mapIdx
          (fun index pair =>
            operation pair.1 pair.2
              (third[index]?.getD default)) := by
  simp [malTsevPointwiseProgram, List.mapIdx_eq_ofFn]
  funext i
  rfl

/-- The pointwise combination has the length of the first list. -/
theorem malTsevPointwiseProgram_length (d : ℕ)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (first second third : List (Fin d)) :
    ((malTsevPointwiseProgram d default operation).run
      ((first, second), third)).length = first.length := by
  simp

/-- On equal-length rows, the machine's list is exactly the canonical
serialization of the pointwise operation on finite-index tuples. -/
theorem malTsevPointwiseProgram_eq_ofFn (d n : ℕ)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (first second third : List (Fin d))
    (hfirst : first.length = n)
    (hsecond : second.length = n)
    (hthird : third.length = n) :
    (malTsevPointwiseProgram d default operation).run
      ((first, second), third) =
      List.ofFn (fun i : Fin n =>
        operation
          (SymPlGH.Encoding.Table.entry first hfirst i)
          (SymPlGH.Encoding.Table.entry second hsecond i)
          (SymPlGH.Encoding.Table.entry third hthird i)) := by
  apply List.ext_getElem
  · simp [hfirst]
  · intro index houtput htarget
    simp only [malTsevPointwiseProgram_run,
      List.getElem_mapIdx, List.getElem_ofFn]
    have hleft : index < first.length := by
      simpa [malTsevPointwiseProgram_length] using houtput
    have hright : index < second.length := by omega
    have hlast : index < third.length := by omega
    simp [SymPlGH.Encoding.Table.entry,
      List.getElem?_eq_getElem hright,
      List.getElem?_eq_getElem hlast]

/-- A source-paid length guard accompanies the pointwise result.
Consumers may use the result only when the Boolean flag is true. -/
noncomputable def malTsevPointwiseCheckedProgram (d : ℕ)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program
      ((List (Fin d) × List (Fin d)) × List (Fin d))
      (Bool × List (Fin d))
      (T d) (prodBitEncoding boolBitEncoding (L d)) := by
  let rows := projectFirst (prodBitEncoding (L d) (L d)) (L d)
  let first := (projectFirst (L d) (L d)).comp rows
  let second := (projectSecond (L d) (L d)).comp rows
  let third := projectSecond (prodBitEncoding (L d) (L d)) (L d)
  let lengthFirst := (lengthFramedList (E d)).comp first
  let lengthSecond := (lengthFramedList (E d)).comp second
  let lengthThird := (lengthFramedList (E d)).comp third
  let sameFirstSecond := equal.comp
    (lengthFirst.fanout lengthSecond)
  let sameFirstThird := equal.comp
    (lengthFirst.fanout lengthThird)
  let both : Program (Bool × Bool) Bool
      (prodBitEncoding boolBitEncoding boolBitEncoding)
      boolBitEncoding :=
    ofFiniteDomain
      (prodBitEncoding boolBitEncoding boolBitEncoding)
      boolBitEncoding (fun pair => pair.1 && pair.2)
  let valid := both.comp
    (sameFirstSecond.fanout sameFirstThird)
  exact valid.fanout
    (malTsevPointwiseProgram d default operation)

/-- The checked program reports whether the three lists have equal length, together with their
    pointwise combination. -/
@[simp] theorem malTsevPointwiseCheckedProgram_run (d : ℕ)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (first second third : List (Fin d)) :
    (malTsevPointwiseCheckedProgram d default operation).run
      ((first, second), third) =
    (decide (first.length = second.length ∧
      first.length = third.length),
      (malTsevPointwiseProgram d default operation).run
        ((first, second), third)) := by
  simp [malTsevPointwiseCheckedProgram]

end SymPlGH.Complexity.Structured
