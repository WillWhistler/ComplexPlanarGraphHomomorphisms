module

public import SymPlGH.Even.Direct.ActualTable
public import SymPlGH.Even.Direct.Even.EvenRouteCodeInputs

/-!
# The placement of a physical strand on one port

Theorem 14.1 (the physical strands `A_L`, `A_R` of `q` colours), Lemma 14.37 (the
rails of the island probes).

The strand of the shore `s` is placed on one port of that shore with the current `0`; its chart sends the colour
`j` to the colour `j` of the shore (`railChart`, an isometry by `railChart_iso`). Its placed identity is a straight
wire of the shore, an actual gadget whose table is a nonzero scalar on equal colours of the shore and zero
otherwise (`railChart_wire`; at a cyclic presentation such a wire is `cyclicFineWire s 0`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Matrix

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

/-- Strand colours are injective. -/
theorem strandColour_injective (s : Bool) : Function.Injective (strandColour (q := q) s) := by
  intro i j h
  cases s <;> simpa [strandColour] using h

/-- A sum over one-letter colourings is a sum over colours. -/
theorem sum_fin_one_fun {α : Type} [Fintype α] (f : α → ℂ) : ∑ z : Fin 1 → α, f (z 0) = ∑ c : α, f c :=
  (Equiv.funUnique (Fin 1) α).sum_comp f

end SymPlGH.Record.Direct
