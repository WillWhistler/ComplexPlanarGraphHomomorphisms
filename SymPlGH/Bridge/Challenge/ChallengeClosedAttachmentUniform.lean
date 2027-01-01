module

public import SymPlGH.Bridge.Challenge.ChallengeClosedSideLookupUniform
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.Natural

/-!
# Uniform attachment table for the closed input diagram

The closed constructor's endpoint row is obtained by first finding the
vertex row carrying each flag's edge on its parity-selected side, then
adding the left-vertex offset on the right. All arithmetic and framed-list
lookups below have explicit standard TM2 witnesses.
-/

@[expose] public section

namespace SymPlGH.Bridge.ClosedAttachmentUniform

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open ClosedPortTableUniform

/-- A flat code: an edge count and the left and right rows. -/
abbrev FlatCode := ℕ × (List FlatRow × List FlatRow)

/-- The bit encoding of `FlatCode × ℕ`, as pairs of `flatCodeEncoding` and `natBitEncoding`. -/
def flagInputEncoding : BitEncoding (FlatCode × ℕ) :=
  prodBitEncoding flatCodeEncoding natBitEncoding

/-- The bit encoding of `List FlatRow`, as lists encoded by `flatRowEncoding`. -/
def rowsEncoding : BitEncoding (List FlatRow) :=
  listBitEncoding flatRowEncoding

/-- The attachment index of a flag of a flat code. -/
def flatAttachmentIndex (input : FlatCode × ℕ) : ℕ :=
  let code := input.1
  let flag := input.2
  let edge := flag / 2
  if decide (flag % 2 = 1) then
    2 * (code.2.1.length +
      ClosedSideLookupUniform.vertexLookup edge code.2.2)
  else
    2 * ClosedSideLookupUniform.vertexLookup edge code.2.1

/-- The projection to the flag. -/
noncomputable def flagProgram :
    Program (FlatCode × ℕ) ℕ
      flagInputEncoding natBitEncoding :=
  projectSecond flatCodeEncoding natBitEncoding

/-- The edge of a flag: half the flag. -/
noncomputable def edgeProgram :
    Program (FlatCode × ℕ) ℕ
      flagInputEncoding natBitEncoding :=
  divTwo.comp flagProgram

/-- The projection to the two sides. -/
noncomputable def sidesProgram :
    Program (FlatCode × ℕ)
      (List FlatRow × List FlatRow)
      flagInputEncoding flatSidesEncoding :=
  (projectSecond natBitEncoding flatSidesEncoding).comp
    (projectFirst flatCodeEncoding natBitEncoding)

/-- The projection to the left rows. -/
noncomputable def leftRowsProgram :
    Program (FlatCode × ℕ) (List FlatRow)
      flagInputEncoding rowsEncoding :=
  (projectFirst rowsEncoding rowsEncoding).comp sidesProgram

/-- The projection to the right rows. -/
noncomputable def rightRowsProgram :
    Program (FlatCode × ℕ) (List FlatRow)
      flagInputEncoding rowsEncoding :=
  (projectSecond rowsEncoding rowsEncoding).comp sidesProgram

/-- The position of the edge in the left rows. -/
noncomputable def leftLookupProgram :
    Program (FlatCode × ℕ) ℕ
      flagInputEncoding natBitEncoding :=
  ClosedSideLookupUniform.program.comp
    (edgeProgram.fanout leftRowsProgram)

/-- The position of the edge in the right rows. -/
noncomputable def rightLookupProgram :
    Program (FlatCode × ℕ) ℕ
      flagInputEncoding natBitEncoding :=
  ClosedSideLookupUniform.program.comp
    (edgeProgram.fanout rightRowsProgram)

/-- The number of left rows. -/
noncomputable def leftCountProgram :
    Program (FlatCode × ℕ) ℕ
      flagInputEncoding natBitEncoding :=
  (lengthFramedList flatRowEncoding).comp leftRowsProgram

/-- The attachment flag on the left side. -/
noncomputable def leftAttachmentProgram :
    Program (FlatCode × ℕ) ℕ
      flagInputEncoding natBitEncoding :=
  TM2NatShift.doubleProgram.comp leftLookupProgram

/-- The attachment flag on the right side, offset by the left rows. -/
noncomputable def rightAttachmentProgram :
    Program (FlatCode × ℕ) ℕ
      flagInputEncoding natBitEncoding :=
  TM2NatShift.doubleProgram.comp
    (add.comp (leftCountProgram.fanout rightLookupProgram))

/-- The parity of the flag. -/
noncomputable def oddProgram :
    Program (FlatCode × ℕ) Bool
      flagInputEncoding boolBitEncoding :=
  parity.comp flagProgram

/-- The parity-selected endpoint attachment for one natural flag rank. -/
noncomputable def flagAttachmentProgram :
    Program (FlatCode × ℕ) ℕ
      flagInputEncoding natBitEncoding :=
  ((selectByBool natBitEncoding).comp
    (oddProgram.fanout
      (rightAttachmentProgram.fanout
        leftAttachmentProgram))).transport
          flatAttachmentIndex
          (fun input => by
            rcases input with ⟨code, flag⟩
            rfl)

/-- Flatten the certified numeric port table. Its values supply
input frames for the indexed host, which supplies the flag ranks. -/
noncomputable def flatPortListProgram :
    Program FlatCode (List ℕ)
      flatCodeEncoding (listBitEncoding natBitEncoding) :=
  (flattenFramedList natBitEncoding).comp
    ClosedPortTableUniform.flatCodeProgram

/-- The program computing the attachment of an indexed flag. -/
noncomputable def indexedAttachmentClient :
    Program (FlatCode × (ℕ × ℕ)) ℕ
      (prodBitEncoding flatCodeEncoding
        (prodBitEncoding natBitEncoding natBitEncoding))
      natBitEncoding :=
  flagAttachmentProgram.comp
    ((projectFirst flatCodeEncoding
      (prodBitEncoding natBitEncoding natBitEncoding)).fanout
      ((projectFirst natBitEncoding natBitEncoding).comp
        (projectSecond flatCodeEncoding
          (prodBitEncoding natBitEncoding natBitEncoding))))

/-- The attachment table of a flat code. -/
noncomputable def flatAttachmentList (code : FlatCode) : List ℕ :=
  (flatPortListProgram.run code).mapIdx fun index _ =>
    flatAttachmentIndex (code, index)

/-- The program computing the attachment table of a flat code. -/
noncomputable def flatAttachmentListProgram :
    Program FlatCode (List ℕ)
      flatCodeEncoding (listBitEncoding natBitEncoding) :=
  ((indexedRetainedWordRow indexedAttachmentClient).comp
    ((Program.identity flatCodeEncoding).fanout
      flatPortListProgram)).transport
        flatAttachmentList
        (fun code => by
          simp [flatAttachmentList, indexedAttachmentClient]
          congr 1)

/-- A total raw-code attachment-list candidate. On malformed codes its
length follows supplied port frames. -/
noncomputable def attachmentFromPortFrames (code : RawCode) : List ℕ :=
  flatAttachmentList (flattenCode code)

/-- Exact flat-code bytes transport the standard machine to the
dependent statement input encoding. -/
noncomputable def program :
    Program RawCode (List ℕ)
      rawCodeBitEncoding (listBitEncoding natBitEncoding) where
  run := attachmentFromPortFrames
  outputSize :=
    PolynomialOutputSize.transport_encoding
      (inputMap := flattenCode)
      (function := attachmentFromPortFrames)
      flattenCode_encode_eq
      (fun _ => rfl)
      flatAttachmentListProgram.outputSize
  polytime :=
    PolytimeComputable.transport_encoding
      (inputMap := flattenCode)
      (function := attachmentFromPortFrames)
      flattenCode_encode_eq
      (fun _ => rfl)
      flatAttachmentListProgram.polytime

/-- On each bounded flag, the flat arithmetic and first-occurrence
search agree with the closed raw formula. -/
theorem flatAttachmentIndex_flattenCode (code : RawCode)
    (flag : Fin (code.edgeCount * 2)) :
    flatAttachmentIndex (flattenCode code, flag.val) =
      closedAttachmentIndex code flag := by
  let edge : Fin code.edgeCount := ⟨flag.val / 2, by omega⟩
  have hleft :=
    ClosedSideLookupUniform.vertexLookup_eq_sideVertexLookup
      code.left edge
  have hright :=
    ClosedSideLookupUniform.vertexLookup_eq_sideVertexLookup
      code.right edge
  by_cases heven : flag.val % 2 = 0
  · have hodd : flag.val % 2 ≠ 1 := by omega
    simpa [flatAttachmentIndex, closedAttachmentIndex,
      flattenCode, edge, heven, hodd] using hleft
  · have hodd : flag.val % 2 = 1 := by omega
    simpa [flatAttachmentIndex, closedAttachmentIndex,
      flattenCode, edge, heven, hodd] using hright

/-- The attachment-list machine has precisely the raw shape's attach
field on unit-incidence inputs. -/
theorem attachmentFromPortFrames_eq_closedRawShape (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1) :
    attachmentFromPortFrames code =
      (closedRawShape code).attach := by
  have hports :
      flatPortListProgram.run (flattenCode code) =
        (closedRawShape code).portFlag.flatten := by
    change (ClosedPortTableUniform.flatCodeProgram.run
      (flattenCode code)).flatten = _
    rw [ClosedPortTableUniform.flatCodeProgram_run]
  unfold attachmentFromPortFrames flatAttachmentList
  rw [hports, List.mapIdx_eq_ofFn]
  change (List.ofFn fun i : Fin
      (closedRawShape code).portFlag.flatten.length =>
        flatAttachmentIndex (flattenCode code, i.val)) =
    (List.ofFn fun i : Fin (code.edgeCount * 2) =>
      closedAttachmentIndex code i)
  rw [ClosedPairingUniform.flatPortList_length code hleft hright]
  apply congrArg List.ofFn
  funext flag
  exact flatAttachmentIndex_flattenCode code flag

end SymPlGH.Bridge.ClosedAttachmentUniform
