module

public import SymPlGH.Problem.Checkerboard.CheckerboardReplayState
public import SymPlGH.Problem.Fielded.FieldedCheckerboardReplayProgram
public import SymPlGH.Complexity.Structured.OptionBindWithRetained
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Carry the addressed owner recipe beside the numbered replay core

A successful step commits the new core and its owner recipe together.
The coefficient writer sees the actual emitted core receipt and the
same entering state and selected row.
-/

@[expose] public section

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2400

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Complexity.Structured SymPlGH.TwoSorted

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}
  {Owners : Type} (ownerBits : BitEncoding Owners)

local notation "Core" => CheckerboardReplayState G k
local notation "CoreBits" => checkerboardReplayStateBits G k
local notation "Pair" => (Core × Owners)
local notation "PairBits" => prodBitEncoding (CoreBits) ownerBits
local notation "Reply" => optionBitEncoding (PairBits)
local notation "Move" => (Pair × FieldedCheckerboardStep)
local notation "MoveBits" => prodBitEncoding (PairBits) fieldedCheckerboardStepBits

abbrev ownerReplayEntryBits (ownerBits : BitEncoding Owners) :=
  prodBitEncoding (prodBitEncoding (checkerboardReplayStateBits G k) ownerBits) fieldedCheckerboardStepBits

variable (core : Program ((CheckerboardReplayState G k × Owners) × FieldedCheckerboardStep)
    (Option (CheckerboardReplayState G k)) (ownerReplayEntryBits (G := G) (k := k) ownerBits)
    (optionBitEncoding (checkerboardReplayStateBits G k)))
  (writeOwner : Program (CheckerboardReplayState G k ×
      ((CheckerboardReplayState G k × Owners) × FieldedCheckerboardStep))
    (Option Owners) (prodBitEncoding (checkerboardReplayStateBits G k)
        (ownerReplayEntryBits (G := G) (k := k) ownerBits))
    (optionBitEncoding ownerBits))

/-- The two replies consume the same marked cut and entering recipe. -/
def checkerboardOwnerCutProgram (fallback : Owners) : Program Move (Option Pair) (MoveBits) (Reply) :=
  followWithOptionalWrite core writeOwner (default : Core) fallback

variable (branch : Fin 5 → Program ((CheckerboardReplayState G k × Owners) × FieldedCheckerboardStep)
    (Option (CheckerboardReplayState G k)) (ownerReplayEntryBits (G := G) (k := k) ownerBits)
    (optionBitEncoding (checkerboardReplayStateBits G k)))
  (write : Fin 5 → Program (CheckerboardReplayState G k ×
      ((CheckerboardReplayState G k × Owners) × FieldedCheckerboardStep))
    (Option Owners) (prodBitEncoding (checkerboardReplayStateBits G k)
        (ownerReplayEntryBits (G := G) (k := k) ownerBits))
    (optionBitEncoding ownerBits))

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)

private abbrev Input := FieldedNonzeroConnectedInput D.residuePalette
private abbrev I := fieldedNonzeroConnectedInputBits D.residuePalette

end SymPlGH.Record
