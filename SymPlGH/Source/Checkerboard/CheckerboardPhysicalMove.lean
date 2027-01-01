module

public import SymPlGH.Source.Numeric.NumericCheckerboardMoveCorrect
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.Finite

/-!
# Physical branches of a checkerboard edit

The same leaf deletion works on either face colour. The
physical evaluation distinguishes a black leaf petal from an
unfolded black bigon and from a folded white leaf petal.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity SymPlGH.Complexity.Structured

/-- Refine a rotation edit by the face bit at its own dart.
The tags are degree two, black bigon, black leaf petal, unfolded
white bigon and folded white leaf petal, in that order. -/
def checkerboardPhysicalMoveKind (kind : Fin 3) (black : Bool) : Fin 5 :=
  if kind = 0 then 0
  else if kind = 1 then if black then 1 else 3
  else if black then 2 else 4

/-- The physical tag, the live dart and its original address. -/
abbrev NumericCheckerboardPhysicalMove := Fin 5 × (ℕ × ℕ)

/-- The bit encoding of numeric physical checkerboard moves. -/
def numericCheckerboardPhysicalMoveBits : BitEncoding NumericCheckerboardPhysicalMove :=
  prodBitEncoding (finBitEncoding 5) (prodBitEncoding natBitEncoding natBitEncoding)

abbrev coloursBits := listBitEncoding boolBitEncoding
abbrev crosswalkBits := prodBitEncoding (listBitEncoding natBitEncoding) coloursBits
/-- The bit encoding of a move address together with a crosswalk. -/
def checkerboardPhysicalMoveInputBits :
    BitEncoding (NumericCheckerboardMoveAddress × (List ℕ × List Bool)) :=
  prodBitEncoding numericCheckerboardMoveAddressBits crosswalkBits

/-- Look up the face of the selected numbered dart and attach its
physical value branch in polynomial time. Keep both addresses. -/
noncomputable def numericCheckerboardPhysicalMoveProgram :
    Program (NumericCheckerboardMoveAddress × (List ℕ × List Bool)) NumericCheckerboardPhysicalMove
      checkerboardPhysicalMoveInputBits numericCheckerboardPhysicalMoveBits := by
  let address := projectFirst numericCheckerboardMoveAddressBits crosswalkBits
  let kind := (projectFirst (finBitEncoding 3) natBitEncoding).comp address
  let dart := (projectSecond (finBitEncoding 3) natBitEncoding).comp address
  let tables := projectSecond numericCheckerboardMoveAddressBits crosswalkBits
  let origins := (projectFirst (listBitEncoding natBitEncoding) coloursBits).comp tables
  let colours := (projectSecond (listBitEncoding natBitEncoding) coloursBits).comp tables
  let original := (selectFramedListGetD natBitEncoding 0).comp (dart.fanout origins)
  let bit := (selectFramedListGetD boolBitEncoding false).comp (original.fanout colours)
  let tag := ofFiniteDomain (prodBitEncoding (finBitEncoding 3) boolBitEncoding)
    (finBitEncoding 5) (fun (input : Fin 3 × Bool) => checkerboardPhysicalMoveKind input.1 input.2)
  exact (tag.comp (kind.fanout bit)).fanout (dart.fanout original)

/-- The physical move program applies the move of the given kind at the dart to the address and
    colour tables. -/
theorem numericCheckerboardPhysicalMoveProgram_run
    (kind : Fin 3) (dart : ℕ) (addresses : List ℕ) (colours : List Bool) :
    let original := addresses[dart]?.getD 0
    numericCheckerboardPhysicalMoveProgram.run ((kind,dart),addresses,colours) =
      (checkerboardPhysicalMoveKind kind (colours[original]?.getD false),dart,original) := rfl

namespace PermutationSystem

open Equiv Equiv.Perm

variable {D : Type*} (S : PermutationSystem D)
  (C : S.CheckerboardColouring) {root d : D}

/-- Separate the two petal proofs even though their numbered
deletions share the same rotation update. -/
def PhysicalMoveAt (root d : D) (kind : Fin 5) : Prop :=
  if kind = 0 then S.DegreeTwoMove root d
  else if kind = 1 then S.BigonMove root d ∧ C.faceColour d = true
  else if kind = 2 then S.LeafMove root d ∧ C.faceColour d = true
  else if kind = 3 then S.BigonMove root d ∧ C.faceColour d = false
  else S.LeafMove root d ∧ C.faceColour d = false

end PermutationSystem

namespace PermutationSystem

variable {n : ℕ} (S : PermutationSystem (Fin n))
  (C : S.CheckerboardColouring) {root d : Fin n}

/-- The original move and its exact colour establish the typed
physical case, including the black leaf petal. -/
theorem physicalMoveAt_of_eligible (kind : Fin 3) (h : S.EligibleCheckerboardMove root d kind) :
    S.PhysicalMoveAt C root d (checkerboardPhysicalMoveKind kind (C.faceColour d)) := by
  fin_cases kind <;> cases bit : C.faceColour d <;>
    simpa [PhysicalMoveAt, EligibleCheckerboardMove, checkerboardPhysicalMoveKind, bit] using h

end PermutationSystem
end SymPlGH.Source
