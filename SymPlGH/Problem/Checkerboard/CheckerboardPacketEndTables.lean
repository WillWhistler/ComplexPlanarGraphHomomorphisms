module

public import SymPlGH.Problem.Marked.MarkedCheckerboardIdentityAnchor
public import SymPlGH.Problem.Marked.MarkedCheckerboardPacketEnds
public import SymPlGH.Problem.Marked.MarkedChartSupport

/-!
# Whole-table reads of the checkerboard identity and anchor

The same two-site projector supplies the packet through-wire,
its state and its anchor. The complete original pin numbering
lifts their coefficient tables into the physical chart.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I X : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [DecidableEq X]
  {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}

local notation "Colour" => Fin l ⊕ Fin r
local notation "pin" => singleHostNumbering colour
local notation "pins" => returnAppendPins pin pin
local notation "site" => (fun _ : Fin 1 => side)
local notation "host" => Fin.append site site

private def emptyPin : Unit ↪ (Fin 0 → Colour) := ⟨fun _ => Fin.elim0, fun _ _ _ => Subsingleton.elim _ _⟩

private theorem empty_complete (x : Fin 0 → Colour) :
    x ∈ Set.range (emptyPin (l := l) (r := r)) :=
  ⟨(),Subsingleton.elim _ _⟩

private theorem emptyNumberingChart : physicalPinChart (emptyPin (l := l) (r := r)) = emptyPacketChart := by
  ext x ⟨⟩
  simp [physicalPinChart, emptyPacketChart, Subsingleton.elim x (emptyPin (l := l) (r := r) ())]

omit [Nonempty I] in
/-- The native host identity acts on the complete chart of the one-site shore. -/
theorem CheckerboardEncoderControl.table_map_wireProjection
    (C : CheckerboardEncoderControl R side colour embed) :
    C.wire.table.map embed = embed (C.wireScale : P.field.K) • (physicalPinChart pin * (physicalPinChart pin)ᴴ) := by
  have complete := singleHostNumbering_complete colour C.complete
  have read : (C.wire.table.submatrix pin pin).map embed =
      embed (C.wireScale : P.field.K) • (1 : Matrix I I ℂ) := by
    ext i j
    change embed (C.wire.table (pin i) (pin j)) = _
    rw [C.readWire]
    by_cases same : i = j <;> simp [same, Matrix.smul_apply]
  simpa only [Matrix.mul_one] using
    C.wire.table_map_numberedSupport pin pin complete complete embed 1 C.wireScale read

end SymPlGH.TwoSorted
