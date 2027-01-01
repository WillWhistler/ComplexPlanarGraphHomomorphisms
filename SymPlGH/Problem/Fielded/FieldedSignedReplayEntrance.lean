module

public import SymPlGH.Problem.Checkerboard.CheckerboardReplaySignedEntrance
public import SymPlGH.Problem.Initial.InitialMixedSignedByEdge
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Read the signed clock-zero tape from the original fielded graph
-/

@[expose] public section

noncomputable section
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted FieldReaderCycle

private abbrev N := natBitEncoding
private abbrev B := boolBitEncoding
private abbrev Pair := prodBitEncoding N N
private abbrev Dart := prodBitEncoding N B
private abbrev Darts := listBitEncoding Dart

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (D : FramedProductData P R) (leftWide : 1 < period)
  (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2^a)
  (rightBase : NativeSourceUnit period phasePeriod)

private abbrev Input := FieldedNonzeroConnectedInput D.residuePalette
private abbrev I := fieldedNonzeroConnectedInputBits D.residuePalette
private abbrev alphabet (period phasePeriod : ℕ) :=
  Fintype.card (RightCarryLabel period phasePeriod) + Fintype.card (RightCarryLabel period phasePeriod)

variable (x : FieldedNonzeroConnectedInput D.residuePalette)

local notation "graph" => x.val.val.val.val.graph
local notation "run" => ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val
local notation "kind" => initialMixedSignedKind D x divides twoPower (leftMirrorBase leftWide divides) rightBase
local notation "number" => initialMixedSignedKindNumber period phasePeriod

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

end SymPlGH.Record
