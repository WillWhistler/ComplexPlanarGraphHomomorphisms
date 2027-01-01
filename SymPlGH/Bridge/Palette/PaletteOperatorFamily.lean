module

public import SymPlGH.Bridge.Palette.PaletteOperatorBoundary

/-!
# The fixed-palette planar operator family

An admitted rectangular gadget has actual fixed-palette labels at every
vertex, alternating colours on all flags (including free strands), and
standard input/output boundary colours. Its underlying diagram is
componentwise outer-plane. Identity and rectangular composition are
proved for this concrete class, not assumed.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget

variable {F : Type} [Field F] {d : ℕ}

/-- The actual planar gadget class generated over a fixed bipartite
palette, with boundary colours making rectangular gluing sound. -/
def paletteRectangularGadgetClass (palette : Palette F d) :
    OrderedGadget.RectangularGadgetClass F d where
  allowed := fun _ _ => {gadget | gadget.IsComponentwiseOuterPlane ∧
    ∃ cert : PaletteFlagGadget palette gadget, cert.IsStandard}
  planar := by
    intro input output gadget hallowed
    exact hallowed.1
  identity_mem := by
    intro width
    exact ⟨OrderedGadget.identity_isComponentwiseOuterPlane F d width,
      ⟨PaletteFlagGadget.identity palette width,
        PaletteFlagGadget.identity_isStandard palette width⟩⟩
  compose_mem := by
    intro a b c first second hfirst hsecond
    obtain ⟨hfirstPlanar, firstCert, hfirstStandard⟩ := hfirst
    obtain ⟨hsecondPlanar, secondCert, hsecondStandard⟩ := hsecond
    refine ⟨OrderedGadget.rectangularVerticalCompose_isComponentwiseOuterPlane
      first second hfirstPlanar hsecondPlanar, ?_⟩
    exact ⟨firstCert.rectangularVerticalCompose secondCert
        hfirstStandard hsecondStandard,
      PaletteFlagGadget.rectangularVerticalCompose_isStandard
        firstCert secondCert hfirstStandard hsecondStandard⟩

/-- A right palette signature is an admitted effect with no output ports.
The arity cast changes only the type-level bracketing of its boundary. -/
theorem right_palette_corolla_mem
    (palette : Palette F d) (index : Fin palette.right.length) :
    let arity := (palette.right.get index).arity
    let gadget := LabelledCode.decodedOrderedGadgetDependent
      (paletteCorolla palette true index)
      (paletteCorolla_wellFormed palette true index)
      (closedPaletteSignature palette)
    gadget.castPortCount (by
      simp [gadget, arity, LabelledCode.decodedOrderedGadgetDependent,
        paletteCorolla, paletteSide, LabelledCode.corollaDependent,
        ShapeCode.corolla] :
        gadget.shape.boundaryCount = arity + 0) ∈
      (paletteRectangularGadgetClass palette).allowed arity 0 := by
  dsimp
  refine ⟨OrderedGadget.castPortCount_isComponentwiseOuterPlane _ _
      (paletteCorolla_isComponentwiseOuterPlane palette true index),
    ⟨(PaletteFlagGadget.corolla palette true index).castPortCount (by
      simp [paletteCorolla, paletteSide, LabelledCode.corollaDependent,
        ShapeCode.corolla]),
      ?_⟩⟩
  apply PaletteFlagGadget.isStandard_castPortCount_allInput
  intro boundary
  rfl

end SymPlGH.Bridge
