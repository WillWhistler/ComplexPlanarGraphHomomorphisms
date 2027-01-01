module

public import SymPlGH.Core.Native.NativeWordAddressedIntervalProgram
public import SymPlGH.Problem.Degree.DegreeTwoAddressedHostCut

/-!
# The measured host interval in the original printed word

The collar roster carries the original corner labels and the
addresses of the old word portions. The two binary offsets,
both descent paths and three output addresses are computed from
that roster and the same original word table.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured

variable {Name : Type} [BEq Name] [LawfulBEq Name] (encoding : BitEncoding Name)

abbrev N_degreeTwoAddressedHostProgram := natBitEncoding
abbrev L_degreeTwoAddressedHostProgram := listBitEncoding N_degreeTwoAddressedHostProgram
abbrev DegreeTwoAddressedHostProgram.P := prodBitEncoding N_degreeTwoAddressedHostProgram N_degreeTwoAddressedHostProgram
open DegreeTwoAddressedHostProgram
abbrev DegreeTwoAddressedHostProgram.W := addressedWordBits

/-- The input of the measured host interval. -/
abbrev MeasuredHostIntervalInput (Name : Type) :=
  AddressedWord × ((ℕ × ℕ) × AddressedHostCutInput Name)

/-- The bit encoding of `MeasuredHostIntervalInput Name`. -/
abbrev measuredHostIntervalBits : BitEncoding (MeasuredHostIntervalInput Name) :=
  prodBitEncoding W (prodBitEncoding P (addressedHostCutBits encoding))

/-- Read lengths in the already printed constructor table, sum
the two measured prefixes and cut the actual old word twice. -/
def measuredHostIntervalProgram :
    Program (MeasuredHostIntervalInput Name) (AddressedWord × (ℕ × ℕ × ℕ))
      (measuredHostIntervalBits encoding) addressedWordIntervalResultBits := by
  let K := listBitEncoding encoding
  let M := prodBitEncoding encoding encoding
  let R := prodBitEncoding K L_degreeTwoAddressedHostProgram
  let H := addressedHostCutBits encoding
  let table := projectFirst W (prodBitEncoding P H)
  let data := projectSecond W (prodBitEncoding P H)
  let roots := (projectFirst P H).comp data
  let collars := (projectSecond P H).comp data
  let controls := (projectFirst M R).comp collars
  let names := (projectFirst K L_degreeTwoAddressedHostProgram).comp ((projectSecond M R).comp collars)
  let portions := (projectSecond K L_degreeTwoAddressedHostProgram).comp ((projectSecond M R).comp collars)
  let counts := addressedWordCountProgram.comp table
  let portionCount := (selectFramedListGetD N_degreeTwoAddressedHostProgram 0).comp
    ((projectSecond L_degreeTwoAddressedHostProgram N_degreeTwoAddressedHostProgram).fanout (projectFirst L_degreeTwoAddressedHostProgram N_degreeTwoAddressedHostProgram))
  let sizes := (retainedWordRow portionCount).comp (counts.fanout portions)
  let offsets := (addressedHostCutProgram encoding).comp (controls.fanout (names.fanout sizes))
  exact addressedWordIntervalProgram.comp (table.fanout (roots.fanout offsets))

end SymPlGH

namespace PlanarHom.MultiGraph.OrderedRedexCollar

open Set PlanarHom.MultiGraph Kasteleyn PlaneDrawing
open SymPlGH SymPlGH.NativeOwner

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
  {selected common : SelectedSubgraph G} {location : Dart E → Plane} {filled region : Set Plane}
  (C : OrderedRedexCollar D selected common location filled region)

end PlanarHom.MultiGraph.OrderedRedexCollar
