module

public import SymPlGH.Problem.CableValue
public import SymPlGH.Problem.CableWriter
public import SymPlGH.Problem.HolantDrawnCompile

/-!
# The planar compiler of a palette of drawn signatures of width `w`

Every argument of the palette is a `w`-tuple of colours. The compiled graph
of a code is the gate compile of its cable (`cableGraph`), with the drawings
read as binary drawings on the strands. It is plane when the code is plane
(`cableCode_isPlane`), its value is the Holant value of the code
(`holant_cable`), and it is printed in polynomial time (`fp_cableGraph`). The
plane Holant problem of the palette therefore reduces to the compiled graphs
(`cableCompileOn`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Cable

open PlanarHom PlanarHom.MultiGraph PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.FixedGadgetNetwork
open SymPlGH.OrderedGateFamily SymPlGH.HolantNetwork SymPlGH.Statement SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact SymPlGH.Bridge PlanarCounting.Statement
open scoped Classical

variable {d b w : ℕ} (pal : Presentation d) {F : ExactFieldPresentation}
variable {C : Type} [Fintype C] {M : Fin b → Matrix C C F.K} {colour : Fin d ≃ (Fin w → C)}
variable {ι : pal.K →+* F.K} (r : F.K →ₗ[ℚ] pal.K) (left : ∀ x, r (ι x) = x)
variable (drawLeft : ∀ i : Fin pal.palette.left.length, CableDrawing w ι M colour false (pal.palette.left.get i))
variable (drawRight : ∀ i : Fin pal.palette.right.length, CableDrawing w ι M colour true (pal.palette.right.get i))
variable (tie : Fin b)

/-- The presentation of the palette on the strands. -/
def cablePresentation (w : ℕ) (C : Type) [Fintype C] (colour : Fin d ≃ (Fin w → C)) :
    Presentation (Fintype.card C) where
  K := pal.K
  dimension := pal.dimension
  coordinates := pal.coordinates
  intoQbar := pal.intoQbar
  palette := cablePalette w colour pal.palette

/-- The `i`-th entry of a mapped list is the image of the corresponding entry. -/
theorem get_map_cast {α β : Type} (f : α → β) (l : List α) (i : Fin (l.map f).length) :
    (l.map f).get i = f (l.get (Fin.cast (List.length_map f) i)) := by
  simp

/-- The left signatures of the cable presentation are the cable signatures of the original left
    signatures. -/
theorem cable_left_get (i : Fin (cablePresentation pal w C colour).palette.left.length) :
    cableSig w colour false (pal.palette.left.get (Fin.cast (by simp [cablePresentation, cablePalette]) i)) =
      (cablePresentation pal w C colour).palette.left.get i := by
  exact (get_map_cast (cableSig w colour false) pal.palette.left i).symm

/-- The right signatures of the cable presentation are the cable signatures of the original right
    signatures. -/
theorem cable_right_get (i : Fin (cablePresentation pal w C colour).palette.right.length) :
    cableSig w colour true (pal.palette.right.get (Fin.cast (by simp [cablePresentation, cablePalette]) i)) =
      (cablePresentation pal w C colour).palette.right.get i := by
  exact (get_map_cast (cableSig w colour true) pal.palette.right i).symm

/-- The left drawings on the strands. -/
def cableLeft (i : Fin (cablePresentation pal w C colour).palette.left.length) :
    BinaryDrawing ι M (colourIndex C) ((cablePresentation pal w C colour).palette.left.get i) :=
  castDrawing (cable_left_get pal i) (drawLeft _).toBinary

/-- The right drawings on the strands. -/
def cableRight (i : Fin (cablePresentation pal w C colour).palette.right.length) :
    BinaryDrawing ι M (colourIndex C) ((cablePresentation pal w C colour).palette.right.get i) :=
  castDrawing (cable_right_get pal i) (drawRight _).toBinary

/-- **The compiled graph of a code**: the gate compile of its cable. -/
abbrev cableGraph (code : RawCode) : MixedCode :=
  compiledGraph (cablePresentation pal w C colour) (cableLeft pal drawLeft) (cableRight pal drawRight) tie
    (cableCode w code)

variable (good : MixedCode → Prop)
variable (hgood : ∀ code : RawCode, code.WellFormed pal.palette → code.IsPlane →
  good (cableGraph pal drawLeft drawRight tie code))

end SymPlGH.Cable
