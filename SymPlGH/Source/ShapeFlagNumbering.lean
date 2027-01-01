module

public import SymPlGH.Source.AdjacentPortMatching

/-!
# Numbering the flags and boundary of a paired shape

A change of flag and boundary names leaves the ordered local rows and
their mate positions intact.
-/

@[expose] public section

namespace SymPlGH.Diagram.ShapeCode

variable (code : ShapeCode) {n b : ℕ}
  (flag : Fin code.flag_count ≃ Fin n) (boundary : Fin code.boundaryCount ≃ Fin b)

/-- Transport the shape to a specified flag and boundary numbering. -/
def numberFlags : ShapeCode where
  flag_count := n
  vertexCount := code.vertexCount
  boundaryCount := b
  attach f := (code.attach (flag.symm f)).map id boundary
  pairing f := flag (code.pairing (flag.symm f))
  arity := code.arity
  portFlag v i := flag (code.portFlag v i)
  boundaryFlag j := flag (code.boundaryFlag (boundary.symm j))
  circles := code.circles

/-- Renumbering flags keeps the pairing. -/
@[simp] theorem numberFlags_pairing (f : Fin code.flag_count) :
    (code.numberFlags flag boundary).pairing (flag f) = flag (code.pairing f) :=
  congrArg (flag ∘ code.pairing) (flag.symm_apply_apply f)

/-- Renumbering flags keeps the attachment, with boundaries renumbered. -/
@[simp] theorem numberFlags_attach (f : Fin code.flag_count) :
    (code.numberFlags flag boundary).attach (flag f) =
      (code.attach f).map id boundary :=
  congrArg (fun g => (code.attach g).map id boundary) (flag.symm_apply_apply f)

/-- Numbering the flags renumbers the boundary flags. -/
@[simp] theorem numberFlags_boundaryFlag (j : Fin code.boundaryCount) :
    (code.numberFlags flag boundary).boundaryFlag (boundary j) = flag (code.boundaryFlag j) :=
  congrArg (flag ∘ code.boundaryFlag) (boundary.symm_apply_apply j)

end SymPlGH.Diagram.ShapeCode

namespace SymPlGH.Source.FixedPortPairing

open SymPlGH.Diagram

variable {code : ShapeCode} {n b : ℕ} (pairing : FixedPortPairing code)
  (flag : Fin code.flag_count ≃ Fin n) (boundary : Fin code.boundaryCount ≃ Fin b)

/-- Keep each local mate position under a change of physical flag names. -/
def numberFlags : FixedPortPairing (code.numberFlags flag boundary) where
  mate := pairing.mate
  mate_involutive := pairing.mate_involutive
  mate_fixedPointFree := pairing.mate_fixedPointFree

end SymPlGH.Source.FixedPortPairing
