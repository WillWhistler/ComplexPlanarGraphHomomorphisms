module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostRealizeWire
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortHostCable
public import SymPlGH.Evaluation.Odd.Record.Cell.CellGradeBridge
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostSquareNat
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSlotReadingsHom
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The host cable of a sort code forms a square with the slot conjugates of realized maps (Section 15)

Lemma 15.17 (the crossings of the codes are those of the lifts on their ranges; the relative
crossing at two independent slot pairs), Lemma 15.16 (the projection rule), Section 15.

The host cable of a sort code of the cell is bridged to the lifts when it forms a square with every map of words of
letters whose realization the word passages of the lifts carry (`HostCabBridge`); this holds for a code bridged to the
anchored range of the word of two lifts (`hostCabBridge_of_anchor`), in particular for the grade code
(`gradeHostCabBridge`). The slot conjugate of the realization of an actual map is a map of the words of the realization
lists supported over the whole bank; when the lifts carry it, the bridged host cable forms a square with it
(`exists_conj_hostSquare`), and they carry it when the map is idempotent, by the projection rule
(`exists_conj_hostSquare_idem`). These are the squares of the base naturality of the host cable for the slot twists.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
  SymPlGH.Evaluation.Odd.Detectors.Alpha
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.EDagY Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY Notation.FullCY
  Notation.RY

/-- **The host cable of a sort code is bridged to the lifts** (Lemma 15.17): it forms a square with every map of the
words of two trees of letters whose realization is natural for the word passages of the lifts of the cell. -/
def HostCabBridge (c : Y.CellSortCode) : Prop :=
  ∀ (x x' : WireTree) (ψ : (RY).evalTree x ⟶ (RY).evalTree x'),
    (∀ y : Bool ⊕ Bool, WordNatural (Y.codeLifts y).wordPassage ((AlphY).realize ψ.hom.hom)) →
      (c.U ◁ ψ.hom) ≫ treeHostCab Y c.Pw x' = treeHostCab Y c.Pw x ≫ (ψ.hom ▷ c.U)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
