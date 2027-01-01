module

public import SymPlGH.Problem.Initial.InitialLeftCarryLookup

/-!
# The marked field and mirrored carry selected at the original left site

A selected two-dart left vertex has one original signed arm.
The field program and the carry program use its unchanged numeral.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.TwoSorted FieldReaderCycle

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (D : FramedProductData P R)
  (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2^a)
  (last : NativeSourceUnit period phasePeriod)

local notation "pal" => D.residuePalette
local notation "Input" => FieldedNonzeroConnectedInput D.residuePalette
private abbrev old (x : Input) := x.val.val.val.val
private abbrev graph (x : Input) := (old D x).graph
private abbrev map (x : Input) := publicBlockFaceMap (graph D x)

attribute [local irreducible] publicBoundaryDiscMap framedInitialLeftCarryLookup
  framedInitialDegreeTwoDecoderLabelProgram

end SymPlGH.Record
