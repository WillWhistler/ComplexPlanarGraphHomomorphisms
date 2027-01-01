module

public import SymPlGH.Bridge.Palette.PaletteProjectiveFrame
public import SymPlGH.Core.TwoUnitCupCapMatrix
public import SymPlGH.Diagram.OrderedGadgetJuxtapositionPlanarity

/-!
# Palette-free unit gadgets at alternating four-port boundaries

Two disjoint free strands realize the cup-cap pairing. One cyclic
rotation realizes the vertical identity pairing. Both are actual
gadgets of every palette: their diagrams have no labelled vertices,
and each free strand can be given either orientation of its bipartite
endpoint colours.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget

variable {F : Type} [Field F] {d : ℕ}

/-- The same free strand with its two endpoint colours reversed. -/
def reverseStrandCertificate (palette : Palette F d) :
    PaletteFlagGadget palette (OrderedGadget.strand F d) := by
  classical
  exact {
    labels := Fin.elim0
    supported := by intro vertex; exact vertex.elim0
    decoded := by intro vertex; exact vertex.elim0
    flagColour := fun flag : Fin 2 => decide (flag = 0)
    boundaryColour := fun boundary : Fin 2 => decide (boundary = 0)
    alternating := by
      intro flag
      fin_cases flag <;>
        simp [OrderedGadget.strand, ShapeCode.strand]
    vertexColour := by intro vertex; exact vertex.elim0
    boundaryColour_eq := by intro boundary; rfl }

/-- Choose the orientation of a free strand's endpoint colours. -/
def orientedStrandCertificate (palette : Palette F d)
    (first : Bool) :
    PaletteFlagGadget palette (OrderedGadget.strand F d) :=
  if first then reverseStrandCertificate palette
  else PaletteFlagGadget.strand palette

/-- The oriented strand certificate colours port `0` by `first` and port `1` by `!first`. -/
theorem orientedStrandCertificate_colour
    (palette : Palette F d) (first : Bool) :
    (orientedStrandCertificate palette first).typedColour =
      fun port : Fin 2 => if port = 0 then first else !first := by
  cases first <;> funext port <;> fin_cases port <;>
    rfl

end SymPlGH.Bridge
