module

public import SymPlGH.Problem.Fielded.FieldedSignedReplayEntrance
public import SymPlGH.Core.Native.NativeWordAddressedExtension

/-!
# Read the actual live recipe emitted by the signed entrance
-/

@[expose] public section

noncomputable section
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted FieldReaderCycle

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (D : FramedProductData P R) (leftWide : 1 < period)
  (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2^a)
  (rightBase : NativeSourceUnit period phasePeriod)
  {G : Type} [CommGroup G] [torsionFinite : Fintype (CommGroup.torsion G)] {k : ℕ}

abbrev A_fieldedSignedReplaySeed := FieldedNonzeroConnectedInput D.residuePalette
private abbrev I := fieldedNonzeroConnectedInputBits D.residuePalette
private abbrev C := checkerboardReplayStateBits G k
local notation "Reply" => optionBitEncoding (C (G := G) (k := k))

variable (x : A_fieldedSignedReplaySeed D)

private abbrev graph := x.val.val.val.val.graph
private abbrev occurrences := (graph D x).val.leftVertices + (graph D x).val.rightVertices
private abbrev width (period phasePeriod : ℕ) :=
  Fintype.card (RightCarryLabel period phasePeriod) + Fintype.card (RightCarryLabel period phasePeriod)

end SymPlGH.Record
