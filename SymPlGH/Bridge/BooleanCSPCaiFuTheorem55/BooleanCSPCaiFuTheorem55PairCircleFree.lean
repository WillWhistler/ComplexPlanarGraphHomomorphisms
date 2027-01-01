module

public import SymPlGH.Bridge.BooleanCSPCaiFuTheorem55.BooleanCSPCaiFuTheorem55PairFoldProgram
public import SymPlGH.Bridge.Group.GroupActualInversionCircleFree

/-!
# Circle count of the physical four-port chain

The four closures of each copy step meet vertex-ended boundary
flags. They create no free circle, so a circle-free selected source
and equality cap yield circle-free power samples for the official
all-occurrence substitution query.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram.OrderedGadget

variable {K : Type} [Field K] {palette : Palette K 2}

/-- The two-copy contraction adds exactly the preexisting circle
counts of its four actual resource diagrams. -/
theorem caiFuLemma46QuaternaryPair_circles
    (first second : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (wireA wireB : PaletteFormalBoundary palette (fun _ : Fin 2 => true)) :
    (caiFuLemma46QuaternaryPair first second wireA wireB).gadget.shape.circles =
      first.gadget.shape.circles + second.gadget.shape.circles +
        wireA.gadget.shape.circles + wireB.gadget.shape.circles := by
  rw [caiFuLemma46QuaternaryPair_gadget]
  let a := ((first.gadget.rotateExternal.juxtapose wireA.gadget).juxtapose
      second.gadget.rotateExternal).juxtapose wireB.gadget
  let b := a.closePair (3 : Fin 12) 4 (by decide)
  let c := b.closePair (3 : Fin 10) 4 (by decide)
  let d := c.closePair (5 : Fin 8) 6 (by decide)
  have hfirst : first.gadget.rotateExternal.shape.BoundaryVertexEnded := by
    change first.rotate.gadget.shape.BoundaryVertexEnded
    exact first.rotate_boundaryVertexEnded first.uniform_boundaryVertexEnded
  have hsecond : second.gadget.rotateExternal.shape.BoundaryVertexEnded := by
    change second.rotate.gadget.shape.BoundaryVertexEnded
    exact second.rotate_boundaryVertexEnded second.uniform_boundaryVertexEnded
  have ha1 : (first.gadget.rotateExternal.juxtapose
      wireA.gadget).shape.BoundaryVertexEnded :=
    juxtapose_boundaryVertexEnded first.gadget.rotateExternal
      wireA.gadget hfirst wireA.uniform_boundaryVertexEnded
  have ha2 : ((first.gadget.rotateExternal.juxtapose
      wireA.gadget).juxtapose
        second.gadget.rotateExternal).shape.BoundaryVertexEnded :=
    juxtapose_boundaryVertexEnded _ _ ha1 hsecond
  have ha : a.shape.BoundaryVertexEnded :=
    juxtapose_boundaryVertexEnded _ _ ha2
      wireB.uniform_boundaryVertexEnded
  have hb : b.shape.BoundaryVertexEnded :=
    a.closePair_boundaryVertexEnded ha (3 : Fin 12) 4 (by decide)
  have hc : c.shape.BoundaryVertexEnded :=
    b.closePair_boundaryVertexEnded hb (3 : Fin 10) 4 (by decide)
  have hd : d.shape.BoundaryVertexEnded :=
    c.closePair_boundaryVertexEnded hc (5 : Fin 8) 6 (by decide)
  have h₁ : b.shape.circles = a.shape.circles :=
    a.closePair_circles_of_boundaryVertexEnded ha (3 : Fin 12) 4 (by decide)
  have h₂ : c.shape.circles = b.shape.circles :=
    b.closePair_circles_of_boundaryVertexEnded hb (3 : Fin 10) 4 (by decide)
  have h₃ : d.shape.circles = c.shape.circles :=
    c.closePair_circles_of_boundaryVertexEnded hc (5 : Fin 8) 6 (by decide)
  have h₄ : (d.closePair (5 : Fin 6) 0 (by decide)).shape.circles =
      d.shape.circles :=
    d.closePair_circles_of_boundaryVertexEnded hd (5 : Fin 6) 0 (by decide)
  have hstart : a.shape.circles =
      first.gadget.shape.circles + second.gadget.shape.circles +
        wireA.gadget.shape.circles + wireB.gadget.shape.circles := by
    simp only [a, juxtapose_circles]
    change first.rotate.gadget.shape.circles + wireA.gadget.shape.circles +
      second.rotate.gadget.shape.circles + wireB.gadget.shape.circles = _
    rw [first.rotate_circles, second.rotate_circles]
    omega
  calc
    (d.closePair (5 : Fin 6) 0 (by decide)).shape.circles =
        d.shape.circles := h₄
    _ = c.shape.circles := h₃
    _ = b.shape.circles := h₂
    _ = a.shape.circles := h₁
    _ = _ := hstart

/-- Every selected positive power is circle-free under circle-free
source and supplied unit equality wire. -/
theorem caiFuFourPowerBoundary_circles
    (caps : ActualEqualityCaps palette)
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (hsource : source.gadget.shape.circles = 0)
    (hcap : (caps.cap false).gadget.shape.circles = 0)
    (n : ℕ) :
    (caiFuFourPowerBoundary caps source n).gadget.shape.circles = 0 := by
  induction n with
  | zero => exact hsource
  | succ n ih =>
      rw [caiFuFourPowerBoundary,
        caiFuLemma46QuaternaryPair_circles]
      have hrot : (caiFuFourRotateTwo source).gadget.shape.circles = 0 := by
        rw [caiFuFourRotateTwo,
          PaletteFormalBoundary.relabelColour_circles,
          PaletteFormalBoundary.rotateN_circles]
        exact hsource
      simp [ih, hrot, hcap]

end SymPlGH.Bridge
