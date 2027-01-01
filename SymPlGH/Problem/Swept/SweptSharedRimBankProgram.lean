module

public import SymPlGH.Problem.Swept.SweptSharedRimAtGate
public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.FramedListAppend

/-!
# Print both original banks from their two numbered cuts

The first cut sets the origin of the slot word. The second cut
splits the slots before concatenating the occupied payloads.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open SymPlGH SymPlGH.Complexity.Structured

abbrev SweptSharedRimBankProgram.N := natBitEncoding
open SweptSharedRimBankProgram
abbrev SweptSharedRimBankProgram.Cut := prodBitEncoding N N

/-- Two ordered banks of the inherited original payloads. -/
def numberedRimBankProgram {A : Type} (code : BitEncoding A) :
    Program ((ℕ × ℕ) × List (List A)) (List A × List A)
      (prodBitEncoding Cut (listBitEncoding (listBitEncoding code)))
      (prodBitEncoding (listBitEncoding code) (listBitEncoding code)) := by
  let one := listBitEncoding code
  let slots := listBitEncoding one
  let cuts := projectFirst Cut slots
  let rows := projectSecond Cut slots
  let first := (projectFirst N N).comp cuts
  let span := (projectSecond N N).comp cuts
  let ring := first.fanout rows
  let tail := (dropVariableFramedList one).comp ring
  let head := (takeFramedList one).comp ring
  let recut := (appendFramedList one).comp (tail.fanout head)
  let bank := span.fanout recut
  exact ((flattenFramedList code).comp ((takeFramedList one).comp bank)).fanout
    ((flattenFramedList code).comp ((dropVariableFramedList one).comp bank))

end SymPlGH

namespace PlanarHom.MultiGraph.RoundRimRow

end PlanarHom.MultiGraph.RoundRimRow

namespace PlanarHom.MultiGraph.PlaneDrawing.SweptSharedComponentRim

open SymPlGH SymPlGH Set unitInterval Kasteleyn

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G} {W : Plane ≃ₜ Plane}
  {clear : ∀ e t, Inside t → D.curve e t ∉ frontier (homeomorphicClosedDisk W)}
  {row : D.SweptWindowRimRow W} (Q : D.SweptSharedComponentRim W clear row)

local notation "Port" => D.SweptCutPort W
local notation "idx" => originalRimIndex (clear := clear) (row := row)
local notation "slot" => originalRimPortAt (clear := clear) (row := row)
local notation "N" => Nat.card (D.SweptWindowRimSite W)

end PlanarHom.MultiGraph.PlaneDrawing.SweptSharedComponentRim
