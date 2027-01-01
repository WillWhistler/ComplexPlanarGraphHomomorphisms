module

public import SymPlGH.Problem.Marked.MarkedBoundarySeamValue
public import SymPlGH.Problem.Marked.MarkedBoundarySeamContinuation
public import SymPlGH.Problem.Marked.MarkedOrderedReindex
public import SymPlGH.Problem.Marked.MarkedSeamCurrent
public import SymPlGH.Problem.Native.NativeBoundarySeam
/-!
# Two consecutive marked interval joins

Sew the record and its supplied mirror to opposite intervals of
a middle piece in the same marked residue language. Both residue
tests are on the original pieces. The only exterior ports after
both joins are the kept intervals of the record and its mirror.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ResidueBoundaryGadget

open PlanarHom.MultiGraph SymPlGH
open scoped Classical

variable {l r a b c : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {u : Fin (a+b) → Bool} {middle : Fin (b+b) → Bool} {v : Fin (c+b) → Bool}
  (G : ResidueBoundaryGadget R u) (T : ResidueBoundaryGadget R middle) (H : ResidueBoundaryGadget R v)

/-- The combined residue test for the mirror and the reflected
first interval of the original middle piece. -/
def MarkedRecordSecondLaw : Prop :=
  ∀ j : Fin b,
    let p : T.SeamPieceVertex := .inl j.rev
    let q : H.SeamPieceVertex := .inr (.inl j)
    let degree := T.seamPiece.degree p + H.seamPiece.degree q
    (T.seamPieceSide p = false →
      (((T.seamPieceLeftRows p ++ H.seamPieceLeftRows q).map R.left_grade).sum) %
        R.leftOrder = degree % R.leftOrder) ∧
    (T.seamPieceSide p = true →
      (((T.seamPieceRightRows p ++ H.seamPieceRightRows q).map R.right_grade).sum) %
        R.rightOrder = degree % R.rightOrder)

variable (firstTags : ∀ i : Fin b, u (Fin.natAdd a i) = middle (Fin.natAdd b i))
  (secondTags : ∀ i : Fin b, middle (Fin.castAdd b i.rev) = v (Fin.natAdd c i))
  (firstLaw : G.MarkedSeamLaw T) (secondLaw : T.MarkedRecordSecondLaw H)

variable {G H}

end SymPlGH.TwoSorted.ResidueBoundaryGadget
