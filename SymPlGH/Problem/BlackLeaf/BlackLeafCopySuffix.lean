module

public import SymPlGH.Problem.BlackLeaf.BlackLeafPairedOwner
public import SymPlGH.Problem.OwnerPhysicalOccurrenceBindings
public import SymPlGH.Complexity.Structured.FramedListSplitAt

/-!
# Save the COPY instructions of a black-leaf record

The earlier rows retain their original occurrence bindings. The
new COPY rows refer to two already numbered children and use no
physical label at the new instruction itself.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured

variable {Kind : Type} {a w cols : ℕ} (kindBits : BitEncoding Kind)

local notation "Bound" => OwnerColumnInstruction Kind a w cols
local notation "Raw" => OwnerCornerInstruction Kind a w cols
local notation "BoundBits" => ownerColumnInstructionBits kindBits a w cols
local notation "RawBits" => ownerCornerInstructionBits kindBits a w cols
local notation "BoundBundle" => Fin cols → Bound
local notation "RawBundle" => Fin cols → Raw
local notation "BoundBundleBits" => finitePiBitEncoding (fun _ : Fin cols => BoundBits)
local notation "RawBundleBits" => finitePiBitEncoding (fun _ : Fin cols => RawBits)

def rawCopyBundle : Program BoundBundle RawBundle BoundBundleBits RawBundleBits := by
  let labelBits := finitePiBitEncoding (fun _ : Fin a => natBitEncoding)
  let rawLabels := finitePiBitEncoding (fun _ : Fin a => optionBitEncoding cornerAddressBits)
  let headBits := prodBitEncoding kindBits labelBits
  let children := finitePiBitEncoding (fun _ : Fin w => optionBitEncoding (ownerColumnBits cols))
  let line (c : Fin cols) := finitePiGet (fun _ : Fin cols => BoundBits) c
  let tag (c : Fin cols) := ((projectFirst kindBits labelBits).comp (projectFirst headBits children)).comp (line c)
  let empty := constant BoundBundleBits rawLabels (fun _ => none)
  exact tableFixedPrograms BoundBundleBits RawBits fun c =>
    ((tag c).fanout empty).fanout ((projectSecond headBits children).comp (line c))

/-- Keep the emitted suffix with its literal child numbers. The caller
supplies the size of the original owner chart at the cut. -/
def blackLeafCopySuffixProgram : Program (ℕ × List BoundBundle) (List RawBundle)
    (prodBitEncoding natBitEncoding (listBitEncoding BoundBundleBits)) (listBitEncoding RawBundleBits) :=
  (mapFramedList (rawCopyBundle kindBits)).comp (dropVariableFramedList BoundBundleBits)

/-- Ordered child pairs of the host products followed by the
single product with the carried tip. -/
def blackLeafCopyPairs (base empty : ℕ) (members : List ℕ) (carried : ℕ) : List (ℕ × ℕ) :=
  members.reverse.mapIdx (fun i leaf => (leaf,if i = 0 then empty else base+i-1)) ++
    [(if members.length = 0 then empty else base+members.length-1,carried)]

/-- There is one more copy pair than there are members. -/
@[simp]
theorem blackLeafCopyPairs_length (base empty : ℕ) (members : List ℕ) (carried : ℕ) :
    (blackLeafCopyPairs base empty members carried).length = members.length+1 := by
  simp [blackLeafCopyPairs]

variable (kinds : Fin cols → Kind) (ports : Fin 2 ↪ Fin w)

local notation "Owner" => BlackLeafOwnerQuery Kind a w cols
local notation "COPY" p => blackLeafGroupedOwnerRow (a := a) kinds ports (Prod.fst p) (Prod.snd p)

attribute [local irreducible] blackLeafPairedOwnerProgram blackLeafGroupedOwnerProgram
  blackLeafHostOwnerProductProgram blackLeafNumberedHostOwnerProgram blackLeafCopySuffixProgram

end SymPlGH.Record
