module

public import SymPlGH.Bridge.Boolean.BooleanFullPhaseAtRepresented
public import SymPlGH.Complexity.Structured.BooleanFullPhaseAffineUnary
public import Mathlib.Algebra.Module.Pi

/-!
# Meaning of the physical affine unary cell

On a represented canonical packet and a correctly framed offset
word, the costed unary cell is the exact mod-four difference between
the quadratic phase at the translated generator and at the offset.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity.Structured
open LinearMap (BilinForm)

local instance (priority := high) representedAffineUnaryFieldGroup : AddCommGroup (ZMod 2) :=
  (inferInstance : Field (ZMod 2)).toDivisionRing.toRing.toAddCommGroup
local instance (priority := high) representedAffineUnaryPiAdd (n : ℕ) :
    AddCommMonoid (Fin n → ZMod 2) :=
  Pi.addCommMonoid
local instance (priority := high) representedAffineUnaryPiModule (n : ℕ) :
    Module (ZMod 2) (Fin n → ZMod 2) :=
  Pi.Function.module (Fin n) (ZMod 2) (ZMod 2)

/-- Interpret one framed Boolean word as a field-two vector, with
missing coordinates set to zero. -/
def booleanWordVector (n : ℕ)
    (bits : List Bool) : Fin n → ZMod 2 :=
  fun i => boolToF2 (bits[i.val]?.getD false)

private theorem boolRowXorPadded_getD
    (first second : List Bool) (index : ℕ)
    (hindex : index < first.length) :
    (boolRowXorPadded first second)[index]?.getD false =
      (first[index]?.getD false ^^ second[index]?.getD false) := by
  have hpadded : index < (boolRowXorPadded first second).length := by
    simpa [boolRowXorPadded] using hindex
  rw [List.getElem?_eq_getElem hpadded,
    List.getElem?_eq_getElem hindex]
  simp [boolRowXorPadded, List.getElem_mapIdx]

/-- A padded Boolean XOR is vector addition over the two-element
field when its first word has the declared width. -/
theorem booleanWordVector_xor
    (n : ℕ) (offset generator : List Bool)
    (hoffset : offset.length = n) :
    booleanWordVector n (boolRowXorPadded offset generator) =
      booleanWordVector n offset +
        booleanWordVector n generator := by
  funext index
  have hindex : index.val < offset.length := by
    rw [hoffset]
    exact index.isLt
  change boolToF2
      ((boolRowXorPadded offset generator)[index.val]?.getD false) =
    boolToF2 (offset[index.val]?.getD false) +
      boolToF2 (generator[index.val]?.getD false)
  rw [boolRowXorPadded_getD offset generator index.val hindex,
    boolToF2_xor]

/-- Exact mod-four meaning of one source-paid translated unary
coefficient. The generator may be shorter than the offset; missing
bits are then zero by the program's total input convention. -/
theorem booleanFullPhaseAffineUnaryProgram_represented
    {n : ℕ}
    (C : BilinForm (ZMod 2) (Fin n → ZMod 2))
    (Q : BooleanModFourQuadratic C)
    (matrix : Fin n → Fin n → Bool)
    (phases : Fin n → Fin 4)
    (hmatrix : ∀ i j,
      boolToF2 (matrix i j) =
        C (Pi.single i 1) (Pi.single j 1))
    (hphases : ∀ i,
      ((phases i).val : ZMod 4) = Q (Pi.single i 1))
    (offset generator : List Bool)
    (hoffset : offset.length = n) :
    ((booleanFullPhaseAffineUnaryProgram.run
      (((booleanMatrixOfFn matrix, List.ofFn phases), offset),
        generator)).val : ZMod 4) =
      Q (booleanWordVector n offset +
          booleanWordVector n generator) -
        Q (booleanWordVector n offset) := by
  let packet : BooleanFullPhaseBranchInput :=
    (booleanMatrixOfFn matrix, List.ofFn phases)
  have hshift :
      (boolRowXorPadded offset generator).length = n := by
    simpa [boolRowXorPadded] using hoffset
  have hshiftPhase := booleanFullPhaseAtProgram_represented_list
    C Q matrix phases hmatrix hphases
    (boolRowXorPadded offset generator) hshift
  have hbasePhase := booleanFullPhaseAtProgram_represented_list
    C Q matrix phases hmatrix hphases offset hoffset
  rw [booleanFullPhaseAffineUnaryProgram_run]
  change ((booleanPhase4Sub
    (booleanFullPhaseAt packet (boolRowXorPadded offset generator))
    (booleanFullPhaseAt packet offset)).val : ZMod 4) = _
  rw [booleanPhase4Sub, phaseFin4_cast,
    ← booleanFullPhaseAtProgram_run,
    ← booleanFullPhaseAtProgram_run,
    hshiftPhase, hbasePhase]
  rw [← booleanWordVector_xor n offset generator hoffset]
  change Q (booleanWordVector n
      (boolRowXorPadded offset generator)) -
      Q (booleanWordVector n offset) =
    Q (booleanWordVector n
      (boolRowXorPadded offset generator)) -
      Q (booleanWordVector n offset)
  rfl

end SymPlGH.Bridge
