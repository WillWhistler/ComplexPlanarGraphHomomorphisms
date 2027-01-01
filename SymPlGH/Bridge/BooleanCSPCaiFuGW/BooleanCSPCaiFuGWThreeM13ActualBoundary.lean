module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWThreeM13PhysicalShape
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuGWF2ActualBoundary

/-!
# Actual fixed-palette boundary for cubic gadget 13

The ten physical vertices use only the six named right generators and
four left EQ₃ copies.  The source boundary is ordered top-generator,
bottom-EQ₃, with colour word `[false,true]`.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram

variable {K : Type} [Field K]

/-- The palette labels of the ten vertices of gadget 13. -/
def m13Labels : Fin 10 → Bool × ℕ :=
  ![(true,0), (false,3), (true,0), (true,0),
    (false,3), (false,3), (true,0), (true,0),
    (true,0), (false,3)]

def m13FlagColour : Fin 26 → Bool :=
  ![true,false,false,true,false,true,true,false,true,false,
    false,true,true,false,false,true,false,true,true,false,
    true,false,true,false,false,true]

/-- Cubic gadget 13 as an ordered gadget. -/
noncomputable def kowalczykDegreeThreeM13Gadget (a b : K) :
    OrderedGadget K 2 2 where
  shape := kowalczykDegreeThreeM13Shape
  boundaryCount_eq := rfl
  wellFormed := kowalczykDegreeThreeM13Shape_wellFormed
  signature := fun vertex =>
    closedPaletteSignature (guoWilliamsF2Palette a b)
      (kowalczykDegreeThreeM13Shape.arity vertex)
      (m13Labels vertex)

theorem m13_supported (a b : K) :
    PaletteSupported (guoWilliamsF2Palette a b)
      ⟨kowalczykDegreeThreeM13Shape, m13Labels⟩ := by
  intro vertex
  fin_cases vertex <;>
    simp [PaletteLabelValid, m13Labels,
      kowalczykDegreeThreeM13Shape,
      guoWilliamsF2Palette, caiFuBoundedCopyPalette,
      paletteSide, caiFuBinaryCoreSignature,
      caiFuCopySignature]
  all_goals exact ⟨⟨3, by simp⟩, rfl⟩

/-- The palette certificate of gadget 13. -/
noncomputable def kowalczykDegreeThreeM13Cert (a b : K) :
    PaletteFlagGadget (guoWilliamsF2Palette a b)
      (kowalczykDegreeThreeM13Gadget a b) where
  labels := m13Labels
  supported := m13_supported a b
  decoded := by intro vertex; rfl
  flagColour := m13FlagColour
  boundaryColour := ![false,true]
  alternating := by
    change kowalczykDegreeThreeM13Shape.AlternatingFlagColour m13FlagColour
    intro flag
    fin_cases flag <;> decide
  vertexColour := by
    change kowalczykDegreeThreeM13Shape.VertexFlagColour
      m13FlagColour (fun vertex => (m13Labels vertex).1)
    intro vertex port
    fin_cases vertex <;> fin_cases port <;> decide
  boundaryColour_eq := by
    change kowalczykDegreeThreeM13Shape.BoundaryFlagColour
      m13FlagColour ![false,true]
    intro boundary
    fin_cases boundary <;> decide

/-- Gadget 13 as an actual two-port boundary over the palette. -/
noncomputable def kowalczykDegreeThreeM13ActualBoundary (a b : K) :
    PaletteFormalBoundary (guoWilliamsF2Palette a b)
      ![false,true] where
  gadget := kowalczykDegreeThreeM13Gadget a b
  planar := kowalczykDegreeThreeM13Shape_outerPlane
  cert := kowalczykDegreeThreeM13Cert a b
  word := by
    funext port
    fin_cases port <;> rfl

/-- The degree-three `M13` boundary has no circles. -/
theorem kowalczykDegreeThreeM13ActualBoundary_circles_zero
    (a b : K) :
    (kowalczykDegreeThreeM13ActualBoundary a b).gadget.shape.circles = 0 :=
  rfl

/-- The literal fixed-palette planar diagram as a standard width-one
operator, with its top right-generator and bottom left-EQ₃ ports. -/
noncomputable def guoWilliamsThreeM13ActualOperator (a b : K) :
    ActualPaletteFixedWidthOperator (guoWilliamsF2Palette a b) 1 :=
  ⟨(kowalczykDegreeThreeM13ActualBoundary a b).gadget,
    ⟨(kowalczykDegreeThreeM13ActualBoundary a b).planar,
      ⟨(kowalczykDegreeThreeM13ActualBoundary a b).cert, by
        change (kowalczykDegreeThreeM13ActualBoundary a b).cert.typedColour =
          PaletteFlagGadget.standardColour 1 1
        rw [(kowalczykDegreeThreeM13ActualBoundary a b).word]
        funext port
        fin_cases port <;> decide⟩⟩⟩

/-- The degree-three `M13` operator has no closed circles. -/
theorem guoWilliamsThreeM13ActualOperator_circles_zero (a b : K) :
    (guoWilliamsThreeM13ActualOperator a b).val.shape.circles = 0 :=
  kowalczykDegreeThreeM13ActualBoundary_circles_zero a b

end SymPlGH.Bridge
