module

public import SymPlGH.Core.Native.NativeWordAddressedInterval
public import SymPlGH.Problem.Measured.MeasuredRedexForestCollar
public import SymPlGH.Complexity.Structured.FramedListLookup
public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.NaturalListSum

/-!
# Read the original old-word cuts at the two measured host corners

The pre-move host uses one addressed portion per successive collar
interval. Read the two physical labels in this same frame and sum
only the recorded lengths of preceding portions.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open SymPlGH SymPlGH.Complexity.Structured

variable {Name : Type} [BEq Name] [LawfulBEq Name] (encoding : BitEncoding Name)

/-- The input of the addressed host cut. -/
abbrev AddressedHostCutInput (Name : Type) := (Name × Name) × (List Name × List ℕ)

/-- The bit encoding of `AddressedHostCutInput Name`. -/
abbrev addressedHostCutBits : BitEncoding (AddressedHostCutInput Name) :=
  prodBitEncoding (prodBitEncoding encoding encoding)
    (prodBitEncoding (listBitEncoding encoding) (listBitEncoding natBitEncoding))

local notation "N" => natBitEncoding
local notation "K" => listBitEncoding encoding
local notation "L" => listBitEncoding N
local notation "R" => prodBitEncoding K L
local notation "M" => prodBitEncoding encoding encoding

/-- Both cut offsets are read from the same emitted row of physical
addresses. Every length is a natural count stored on one old node. -/
def addressedHostCutProgram :
    Program (AddressedHostCutInput Name) (ℕ × ℕ) (addressedHostCutBits encoding) (prodBitEncoding N N) := by
  let controls := projectFirst M R
  let state := projectSecond M R
  let keys := (projectFirst K L).comp state
  let sizes := (projectSecond K L).comp state
  let offset (key : Program (AddressedHostCutInput Name) Name (addressedHostCutBits encoding) encoding) :=
    let point := (firstIndexFramedList encoding).comp (key.fanout keys)
    naturalListSum.comp ((takeFramedList N).comp (point.fanout sizes))
  exact (offset ((projectFirst encoding encoding).comp controls)).fanout
    (offset ((projectSecond encoding encoding).comp controls))

/-- Running `addressedHostCutProgram` on `((x,y),(keys,sizes))` returns `((sizes.take (keys.idxOf
    x)).sum,(sizes.take (keys.idxOf y)).sum)`. -/
@[simp] theorem addressedHostCutProgram_run (x y : Name) (keys : List Name) (sizes : List ℕ) :
    (addressedHostCutProgram encoding).run ((x,y),(keys,sizes)) =
      ((sizes.take (keys.idxOf x)).sum,(sizes.take (keys.idxOf y)).sum) := by
  simp only [addressedHostCutProgram,Program.fanout_run,Program.comp_run,projectFirst_run,projectSecond_run,
    naturalListSum_run,takeFramedList_run,firstIndexFramedList_run]

end SymPlGH

namespace PlanarHom.MultiGraph.OrderedRedexCollar

open Set Kasteleyn PlaneDrawing SymPlGH SymPlGH.NativeOwner

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
  {selected common : SelectedSubgraph G} {location : Dart E → Plane} {filled region : Set Plane}
  (C : OrderedRedexCollar D selected common location filled region)

-- The ordered geometric readings are the two binary positions in
-- the one original addressed word.

end PlanarHom.MultiGraph.OrderedRedexCollar
