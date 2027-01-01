module

public import SymPlGH.Bridge.Challenge.ChallengeClosedPartnerTM
public import SymPlGH.Bridge.Challenge.ChallengeClosedPortTableUniform
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.IndexedRetainedWordRow

/-!
# Uniform pairing table from physical port frames

The indexed row host numbers the actual input port frames in physical order.
On a unit-incidence input there are exactly two port frames per edge, so
those indices are precisely the closed diagram's flag ranks. The input
port values themselves are immaterial to this construction.
-/

@[expose] public section

namespace SymPlGH.Bridge.ClosedPairingUniform

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- The complete physical port row as ordinary natural numbers. -/
noncomputable def flatPortListProgram :
    Program RawCode (List ℕ)
      rawCodeBitEncoding (listBitEncoding natBitEncoding) :=
  (flattenFramedList natBitEncoding).comp
    ClosedPortTableUniform.program

/-- The port list program flattens the port flags of the closed raw shape. -/
@[simp] theorem flatPortListProgram_run (code : RawCode) :
    flatPortListProgram.run code =
      (closedRawShape code).portFlag.flatten :=
  rfl

/-- Ignore the retained unit and actual port value; flip the generated
physical index to obtain its edge partner. -/
noncomputable def indexedPartnerClient :
    Program (Unit × (ℕ × ℕ)) ℕ
      (prodBitEncoding unitBitEncoding
        (prodBitEncoding natBitEncoding natBitEncoding))
      natBitEncoding :=
  ClosedPartnerTM.program.comp
    ((projectFirst natBitEncoding natBitEncoding).comp
      (projectSecond unitBitEncoding
        (prodBitEncoding natBitEncoding natBitEncoding)))

/-- A total pairing-list operation on arbitrary raw codes. For malformed
codes its length is the number of supplied port frames, rather than `2e`. -/
def pairingFromPortFrames (code : RawCode) : List ℕ :=
  (closedRawShape code).portFlag.flatten.mapIdx
    fun index _ => closedPartnerIndex index

/-- One standard TM2 computes the pairing list uniformly from the
provided port frames, with no binary numeric loop bound. -/
noncomputable def program :
    Program RawCode (List ℕ)
      rawCodeBitEncoding (listBitEncoding natBitEncoding) :=
  ((indexedRetainedWordRow indexedPartnerClient).comp
    ((attachUnit (listBitEncoding natBitEncoding)).comp
      flatPortListProgram)).transport
        pairingFromPortFrames
        (fun code => by
          simp [pairingFromPortFrames, indexedPartnerClient,
            ClosedPartnerTM.program, flatPortListProgram])

/-- A unit-incidence side has exactly one supplied port per edge. -/
alias sidePorts_length := SymPlGH.Statement.sidePorts_length_of_count_one

/-- The physical port table has two entries per edge under unit
incidence, including in the presence of isolated vertices. -/
theorem flatPortList_length (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1) :
    (closedRawShape code).portFlag.flatten.length =
      code.edgeCount * 2 := by
  have hports :
      (closedRawShape code).portFlag.flatten.length =
        (sidePorts code.left).length +
          (sidePorts code.right).length := by
    simp [closedRawShape, sidePorts, closedPortIndexRow,
      List.length_flatten, List.length_flatMap, List.map_map,
      Function.comp_def]
  rw [hports, sidePorts_length code.left hleft,
    sidePorts_length code.right hright]
  omega

/-- On the well-formed domain, the indexed row machine constructs the
exact pairing field of `closedRawShape`. -/
theorem pairingFromPortFrames_eq_closedRawShape (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1) :
    pairingFromPortFrames code =
      (closedRawShape code).pairing := by
  unfold pairingFromPortFrames
  rw [List.mapIdx_eq_ofFn]
  change (List.ofFn fun i : Fin
      (closedRawShape code).portFlag.flatten.length =>
        closedPartnerIndex i.val) =
    (List.ofFn fun i : Fin (code.edgeCount * 2) =>
      closedPartnerIndex i.val)
  rw [flatPortList_length code hleft hright]

end SymPlGH.Bridge.ClosedPairingUniform
