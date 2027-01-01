module

public import SymPlGH.Problem.Native.NativeBareCornerReplay
public import SymPlGH.Problem.White.WhiteBigonArchivedHostValue

/-!
# Keep the retained live projectors in the opened white-bigon host

A live corner is a named COPY colour on its original physical
shore. Retired decoder factors keep their own leaf labels and old
strip paths. The measured cut inserts both original projectors
around the same paid whole-host passage.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.CopyPartition SymPlGH.TwoSorted

/-- A retained live projector is identified by its shore and
original directed corner flag. -/
abbrev LiveHostProjectorMark := Bool × ℕ

/-- Retired decoder factors and live corner projectors have
separate labels in the opened expression. -/
abbrev ProjectedHostLeaf := ArchivedHostFringe ⊕ LiveHostProjectorMark
/-- A projected host tree: a layered host product over projected leaves. -/
abbrev ProjectedHostTree := LayeredHostProduct ProjectedHostLeaf

/-- Embed the original saved fringe and strip factors verbatim
in an expression that can also name the retained live corners. -/
def SavedHostTree.withProjectorMarks : SavedHostTree → ProjectedHostTree
  | .leaf value localChoices => .leaf (value.map Sum.inl) localChoices
  | .unary address localChoices child => .unary address localChoices (withProjectorMarks child)
  | .binary tag localChoices
      first second => .binary tag localChoices (withProjectorMarks first) (withProjectorMarks second)

/-- The shore of a projected leaf: that of its fringe or of its projector mark. -/
def ProjectedHostLeaf.shore : ProjectedHostLeaf → Bool
  | .inl fringe => fringe.2.1
  | .inr mark => mark.1

variable {I : Type} [Fintype I] [DecidableEq I] (H : Matrix I I ℂ)

/-- A live named colour is evaluated on the original shore with
its exact standard basis coefficient. -/
def projectedHostLeafRead (fringe : ArchivedHostFringe → I → ℂ) (colour : LiveHostProjectorMark → I) :
    ProjectedHostLeaf → I → ℂ
  | .inl slot => fringe slot
  | .inr mark => Pi.single (colour mark) 1

variable (strips : ℕ → ArchivedHostStrip (K := ℂ)
    (fun side => hostRegularVector (checkerboardRegularHost H side)))
  (fringe : ArchivedHostFringe → I → ℂ) (colour : LiveHostProjectorMark → I)

local notation "Eval" => LayeredHostProduct.value strips ProjectedHostLeaf.shore (projectedHostLeafRead fringe colour)
local notation "Old" => LayeredHostProduct.value strips (fun f : ArchivedHostFringe => Prod.fst (Prod.snd f)) fringe

/-- Keep the ordered host factors in their original word order. -/
def projectedProduct (trees : List ProjectedHostTree) : ProjectedHostTree :=
  trees.foldr (.binary () []) (.leaf none [])

end SymPlGH.Record
