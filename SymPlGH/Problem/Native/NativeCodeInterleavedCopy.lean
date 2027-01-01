module

public import SymPlGH.Problem.Native.NativeProbePaidCodeOperations
public import SymPlGH.Problem.Native.NativeThreeCodeBank

/-!
# Repeat the paid atom COPY at each original code position

The output order is the two ports of the first copy, then the
two ports of the second, and so on. The two adjacent ports of
each copy come from the one original calibrated probe coupon.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.NativePacketCut Matrix
open scoped Classical Matrix Kronecker

namespace NativeCodeDiagramPlacement

variable {l r width : ℕ} {P : Presentation l r} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}
  {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] {side : Bool} {S : CodeDiagramSeed A}
  (G : NativeCodeDiagramPlacement R side width emb S)

/-- Rename a code-length equality while leaving the physical
ports and their occupied columns in their original order. -/
def reindexOccupiedLength {m n : ℕ} (h : n = m) :
    (G.occupiedReference m).cut.OrderedReindex (G.occupiedReference n).cut := by
  subst n
  exact OrderedReindex.refl (G.occupiedReference m).cut

/-- Reindexing an occupied cable along an equality of lengths relabels it by the cable assignment
    equivalence. -/
@[simp]
theorem reindexOccupiedLength_labels {m n : ℕ} (h : n = m) :
    (G.reindexOccupiedLength h).labels = cableAssignmentEquiv h := by
  subst n
  rfl

end NativeCodeDiagramPlacement

namespace FramedProductData

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)
  {I A Source : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [Nonempty A]
  {side : Bool} {colour : I ↪ Fin l ⊕ Fin r}
  (L : NativeRegularBankFactor D side colour Source A) (name : Source)

local notation "Code[" k "]" => (L.placement.occupiedReference k)

end FramedProductData
end SymPlGH.TwoSorted
