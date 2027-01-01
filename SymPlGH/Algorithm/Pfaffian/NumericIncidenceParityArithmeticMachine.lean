module

public import SymPlGH.Algorithm.Pfaffian.NumericIncidenceParityBasisCorrect
public import SymPlGH.Complexity.Structured.Finite
public import SymPlGH.Complexity.Structured.ThreadedListFold
public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Standard-machine Boolean row arithmetic

These programs implement the two arithmetic primitives used by incidence
parity elimination: componentwise XOR and the `ZMod 2` dot product. All
Boolean operations have finite lookup tables; list lengths are paid for
by their physical frames.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev NumericIncidenceParityArithmeticMachine.B := boolBitEncoding
open NumericIncidenceParityArithmeticMachine
abbrev NumericIncidenceParityArithmeticMachine.BB := prodBitEncoding B B
abbrev NumericIncidenceParityArithmeticMachine.LB := listBitEncoding B
abbrev LBLB := prodBitEncoding LB LB

noncomputable def NumericIncidenceParityArithmeticMachine.xorProgram :
    Program (Bool × Bool) Bool BB B :=
  ofFiniteDomain BB B (fun input => input.1 ^^ input.2)

noncomputable def NumericIncidenceParityArithmeticMachine.andProgram :
    Program (Bool × Bool) Bool BB B :=
  ofFiniteDomain BB B (fun input => input.1 && input.2)

theorem xor_prefix_bound :
    IntermediateStateSizeBound B B xorProgram.run
      (monomialMajorant 1 0) := by
  intro initial entries consumed remaining hprefix
  simp [monomialMajorant_eval]

/-- XOR all bits of a framed list in a standard two-tape polynomial-time
threaded fold. -/
noncomputable def xorFramedListProgram : Program (List Bool) Bool LB B := by
  let initial := constant LB B false
  let loop := threadedListFold B B xorProgram 1 0 xor_prefix_bound
  exact (loop.comp (initial.fanout (Program.identity LB))).transport
    (fun entries => entries.foldl Bool.xor false)
    (by intro entries; rfl)

/-- The XOR program computes the exclusive or of a list of bits. -/
@[simp] theorem xorFramedListProgram_run (values : List Bool) :
    xorFramedListProgram.run values =
      values.foldl Bool.xor false := rfl

noncomputable def paddedPairProgram :
    Program (List Bool × List Bool) (List (Bool × Bool))
      LBLB (listBitEncoding BB) :=
  zipFramedListsWithDefault B B false

/-- Componentwise XOR, padding a short second row with zeros. The
first row's physical length is always retained. -/
def boolRowXorPadded (first second : List Bool) : List Bool :=
  first.mapIdx fun index bit => bit ^^ second[index]?.getD false

/-- A concrete standard-machine program for componentwise XOR with
zero padding. -/
noncomputable def boolRowXorPaddedProgram :
    Program (List Bool × List Bool) (List Bool) LBLB LB := by
  exact ((mapFramedList xorProgram).comp paddedPairProgram).transport
    (fun input => boolRowXorPadded input.1 input.2)
    (by
      rintro ⟨first, second⟩
      simp [boolRowXorPadded, paddedPairProgram,
        List.mapIdx_eq_ofFn]
      funext index
      rfl)

/-- The padded row XOR program computes the padded componentwise XOR of two rows. -/
@[simp] theorem boolRowXorPaddedProgram_run
    (first second : List Bool) :
    boolRowXorPaddedProgram.run (first, second) =
      boolRowXorPadded first second := rfl

/-- For equal-width coefficient rows, zero-padded XOR is the exact
componentwise XOR used by the triangular-basis semantics. -/
theorem boolRowXorPadded_eq_boolRowXor
    (first second : List Bool)
    (hlength : first.length = second.length) :
    boolRowXorPadded first second = boolRowXor first second := by
  apply List.ext_getElem
  · simp [boolRowXorPadded, boolRowXor, hlength]
  · intro index hleft hright
    have hi : index < second.length := by
      simpa [boolRowXorPadded, hlength] using hleft
    simp [boolRowXorPadded, boolRowXor,
      List.getElem_mapIdx, List.getElem_zipWith,
      hlength, List.getElem?_eq_getElem hi]

private theorem paddedAndBits_cons (head : Bool)
    (tail values : List Bool) :
    (head :: tail).mapIdx
        (fun index bit => bit && values[index]?.getD false) =
      (head && values.head?.getD false) ::
        tail.mapIdx (fun index bit =>
          bit && (values.drop 1)[index]?.getD false) := by
  rw [List.mapIdx_cons]
  congr 1
  · cases values <;> rfl
  · simp only [List.getElem?_drop]
    congr 1
    funext index bit
    congr 1
    rw [Nat.add_comm index 1]

theorem paddedAndBits_fold (coeff values : List Bool)
    (initial : Bool) :
    (coeff.mapIdx (fun index bit =>
        bit && values[index]?.getD false)).foldl
          Bool.xor initial =
      (initial ^^ boolDot coeff values) := by
  induction coeff generalizing values initial with
  | nil => simp [boolDot]
  | cons head tail ih =>
      rw [paddedAndBits_cons, List.foldl_cons]
      rw [ih]
      cases values with
      | nil =>
          simp [boolDot]
      | cons value rest =>
          simp only [List.head?_cons, Option.getD_some,
            List.drop_one, List.tail_cons, boolDot_cons]
          rw [Bool.xor_assoc]

/-- Exact Boolean dot product of two physically framed rows. A short
second row is padded with zero bits, matching `boolDot`. -/
noncomputable def boolDotProgram :
    Program (List Bool × List Bool) Bool LBLB B := by
  let products := (mapFramedList andProgram).comp paddedPairProgram
  exact (xorFramedListProgram.comp products).transport
    (fun input => boolDot input.1 input.2)
    (by
      rintro ⟨coeff, values⟩
      simp [products, paddedPairProgram,
        List.mapIdx_eq_ofFn, Function.comp_def]
      simpa [List.mapIdx_eq_ofFn, andProgram] using
        (paddedAndBits_fold coeff values false))

/-- The Boolean dot product program computes the Boolean dot product. -/
@[simp] theorem boolDotProgram_run
    (coeff values : List Bool) :
    boolDotProgram.run (coeff, values) =
      boolDot coeff values := rfl

end SymPlGH.Algorithm.Pfaffian
