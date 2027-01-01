module

public import SymPlGH.Bridge.Group.GroupActualFaceLensCanonicalCorolla
public import SymPlGH.Bridge.Palette.PaletteBlockRotation
public import SymPlGH.Diagram.CodeUniformBoundaryVertexEnded

/-!
# Free circles in physical inversion turns

Boundary relabelling and the cap-and-rotate operation preserve
vertex-ended exposed strands. A cap-and-rotate step adds exactly the
free circles already present in its supplied binary cap.
-/

@[expose] public section

namespace SymPlGH.Diagram.ShapeCode

/-- Relabelling exposed ports preserves their physical vertex ends. -/
theorem BoundaryVertexEnded.relabelBoundary
    (code : ShapeCode) (hended : code.BoundaryVertexEnded)
    (permutation : Equiv.Perm (Fin code.boundaryCount)) :
    (code.relabelBoundary permutation).BoundaryVertexEnded := by
  intro boundary
  exact hended (permutation.symm boundary)

end SymPlGH.Diagram.ShapeCode

namespace SymPlGH.Diagram.OrderedGadget

/-- External port relabelling preserves physical vertex ends. -/
theorem relabel_boundaryVertexEnded
    {R : Type} {d n : ℕ} (gadget : OrderedGadget R d n)
    (permutation : Equiv.Perm (Fin n))
    (hended : gadget.shape.BoundaryVertexEnded) :
    (gadget.relabel permutation).shape.BoundaryVertexEnded := by
  exact hended.relabelBoundary gadget.shape
    (gadget.codePermutation permutation)

end SymPlGH.Diagram.OrderedGadget

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget

variable {F : Type} [Field F] {d : ℕ} {palette : Palette F d}

namespace PaletteFormalBoundary

/-- A selected palette corolla has no free circles. -/
theorem paletteCorollaBoundary_circles
    (shore : Bool) (index : Fin (paletteSide palette shore).length) :
    (paletteCorollaBoundary palette shore
      index).gadget.shape.circles = 0 := by
  rfl

/-- A uniform-shore actual boundary has physical vertex ends. -/
theorem uniform_boundaryVertexEnded
    {n : ℕ} {side : Bool}
    (diagram : PaletteFormalBoundary palette (fun _ : Fin n => side)) :
    diagram.gadget.shape.BoundaryVertexEnded := by
  apply ShapeCode.boundaryVertexEnded_of_uniformBoundaryColour
    diagram.gadget.shape diagram.gadget.wellFormed
    diagram.cert.flagColour diagram.cert.boundaryColour
    diagram.cert.alternating diagram.cert.boundaryColour_eq
  intro first second
  have hfirst := congrFun diagram.word
    (diagram.gadget.boundaryEquiv first)
  have hsecond := congrFun diagram.word
    (diagram.gadget.boundaryEquiv second)
  have hfirst' : diagram.cert.boundaryColour first = side := by
    simpa [PaletteFlagGadget.typedColour,
      OrderedGadget.codePort] using hfirst
  have hsecond' : diagram.cert.boundaryColour second = side := by
    simpa [PaletteFlagGadget.typedColour,
      OrderedGadget.codePort] using hsecond
  exact hfirst'.trans hsecond'.symm

/-- A colour-word cast preserves the raw gadget and its vertex ends. -/
theorem relabelColour_boundaryVertexEnded
    {n : ℕ} {word newWord : Fin n → Bool}
    (diagram : PaletteFormalBoundary palette word)
    (h : word = newWord)
    (hended : diagram.gadget.shape.BoundaryVertexEnded) :
    (diagram.relabelColour h).gadget.shape.BoundaryVertexEnded := by
  cases h
  exact hended

/-- A colour-word cast preserves the free-circle count. -/
theorem relabelColour_circles
    {n : ℕ} {word newWord : Fin n → Bool}
    (diagram : PaletteFormalBoundary palette word)
    (h : word = newWord) :
    (diagram.relabelColour h).gadget.shape.circles =
      diagram.gadget.shape.circles := by
  cases h
  rfl

/-- A type-level port-count cast preserves the circle counter. -/
theorem castPortCount_circles
    {m n : ℕ} {word : Fin m → Bool}
    (diagram : PaletteFormalBoundary palette word)
    (h : m = n) :
    (diagram.castPortCount h).gadget.shape.circles =
      diagram.gadget.shape.circles := by
  cases h
  rfl

/-- A uniform port-count cast preserves the circle counter. -/
theorem castUniform_circles
    {m n : ℕ} {side : Bool}
    (diagram : PaletteFormalBoundary palette (fun _ : Fin m => side))
    (h : m = n) :
    (diagram.castUniform side h).gadget.shape.circles =
      diagram.gadget.shape.circles := by
  rw [PaletteFormalBoundary.castUniform,
    relabelColour_circles, castPortCount_circles]

/-- Reindexing a selected corolla's arity retains zero free circles. -/
theorem paletteCorollaBoundaryAtArity_circles
    (shore : Bool) (index : Fin (paletteSide palette shore).length)
    (arity : ℕ)
    (harity : ((paletteSide palette shore).get index).arity = arity) :
    (paletteCorollaBoundaryAtArity palette shore index arity
      harity).gadget.shape.circles = 0 := by
  rw [paletteCorollaBoundaryAtArity, castUniform_circles]
  exact paletteCorollaBoundary_circles shore index

/-- Cyclic rotation preserves vertex-ended exposed strands. -/
theorem rotate_boundaryVertexEnded
    {n : ℕ} {word : Fin n → Bool}
    (diagram : PaletteFormalBoundary palette word)
    (hended : diagram.gadget.shape.BoundaryVertexEnded) :
    diagram.rotate.gadget.shape.BoundaryVertexEnded := by
  exact diagram.gadget.relabel_boundaryVertexEnded (finRotate n) hended

/-- Cyclic rotation preserves the free-circle count. -/
theorem rotate_circles
    {n : ℕ} {word : Fin n → Bool}
    (diagram : PaletteFormalBoundary palette word) :
    diagram.rotate.gadget.shape.circles =
      diagram.gadget.shape.circles := rfl

/-- Repeated cyclic rotation preserves vertex-ended exposed strands. -/
theorem rotateN_boundaryVertexEnded
    {n : ℕ} {word : Fin n → Bool} (steps : ℕ)
    (diagram : PaletteFormalBoundary palette word)
    (hended : diagram.gadget.shape.BoundaryVertexEnded) :
    (diagram.rotateN steps).gadget.shape.BoundaryVertexEnded := by
  induction steps generalizing word diagram with
  | zero => exact hended
  | succ steps ih =>
      exact ih diagram.rotate
        (diagram.rotate_boundaryVertexEnded hended)

/-- Repeated cyclic rotation preserves the free-circle count. -/
theorem rotateN_circles
    {n : ℕ} {word : Fin n → Bool} (steps : ℕ)
    (diagram : PaletteFormalBoundary palette word) :
    (diagram.rotateN steps).gadget.shape.circles =
      diagram.gadget.shape.circles := by
  induction steps generalizing word diagram with
  | zero => rfl
  | succ steps ih =>
      exact (ih diagram.rotate).trans
        diagram.rotate_circles

/-- Juxtaposition preserves vertex-ended boundaries. -/
theorem juxtapose_boundaryVertexEnded
    {m n : ℕ} {firstWord : Fin m → Bool}
    {secondWord : Fin n → Bool}
    (first : PaletteFormalBoundary palette firstWord)
    (second : PaletteFormalBoundary palette secondWord)
    (hfirst : first.gadget.shape.BoundaryVertexEnded)
    (hsecond : second.gadget.shape.BoundaryVertexEnded) :
    (first.juxtapose second).gadget.shape.BoundaryVertexEnded :=
  first.gadget.juxtapose_boundaryVertexEnded second.gadget hfirst hsecond

/-- Juxtaposition adds only the free circles of its inputs. -/
theorem juxtapose_circles
    {m n : ℕ} {firstWord : Fin m → Bool}
    {secondWord : Fin n → Bool}
    (first : PaletteFormalBoundary palette firstWord)
    (second : PaletteFormalBoundary palette secondWord) :
    (first.juxtapose second).gadget.shape.circles =
      first.gadget.shape.circles + second.gadget.shape.circles := rfl

/-- Adjacent gluing preserves vertex-ended boundaries. -/
theorem closeAdjacentCanonical_boundaryVertexEnded
    {n : ℕ} {word : Fin n → Bool}
    (diagram : PaletteFormalBoundary palette word)
    (first second third : Fin n)
    (hdistinct : first ≠ second)
    (hthirdFirst : third ≠ first)
    (hthirdSecond : third ≠ second)
    (hfirst : (finRotate n).symm first = third)
    (hsecond : (finRotate n).symm second = first)
    (hcolour : word first ≠ word second)
    (hended : diagram.gadget.shape.BoundaryVertexEnded) :
    (diagram.closeAdjacentCanonical first second third hdistinct
      hthirdFirst hthirdSecond hfirst hsecond hcolour).gadget.shape.BoundaryVertexEnded := by
  unfold closeAdjacentCanonical
  apply relabelColour_boundaryVertexEnded
  exact diagram.gadget.closePair_boundaryVertexEnded hended
    first second hdistinct

/-- Adjacent gluing of vertex-ended boundaries creates no free circle. -/
theorem closeAdjacentCanonical_circles_of_boundaryVertexEnded
    {n : ℕ} {word : Fin n → Bool}
    (diagram : PaletteFormalBoundary palette word)
    (first second third : Fin n)
    (hdistinct : first ≠ second)
    (hthirdFirst : third ≠ first)
    (hthirdSecond : third ≠ second)
    (hfirst : (finRotate n).symm first = third)
    (hsecond : (finRotate n).symm second = first)
    (hcolour : word first ≠ word second)
    (hended : diagram.gadget.shape.BoundaryVertexEnded) :
    (diagram.closeAdjacentCanonical first second third hdistinct
      hthirdFirst hthirdSecond hfirst hsecond hcolour).gadget.shape.circles =
      diagram.gadget.shape.circles := by
  unfold closeAdjacentCanonical
  rw [relabelColour_circles]
  exact diagram.gadget.closePair_circles_of_boundaryVertexEnded hended
    first second hdistinct

end PaletteFormalBoundary

namespace ActualWordBoundary

variable {G : Type} [Group G] {basis : G ≃ Domain d}
variable {n : ℕ} (caps : ActualGroupInversionCaps palette basis)

end ActualWordBoundary
end SymPlGH.Bridge
