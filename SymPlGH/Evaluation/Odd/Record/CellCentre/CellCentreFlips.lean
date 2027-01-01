module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeFlips
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The mixed point flips of the centre code of the cell (Lemma 15.17 and Section 15)

See Section 15.

Every position of a copied point acts equally on both sides of the host word (`host_posComm`, `host_posCommW`). Hence
for every code on the host word, the centre code (`zWordCode`) among them, the block at the copied point of the
passage of its code through the opened word fixes the reading of its projection at either shore
(`CellWordCode.host_fix`), and the copied point of either outer code crosses the code on its range literally
(`CellWordCode.host_flipL`, `CellWordCode.host_flipR`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.HostY

/-- **Every position of a copied point acts equally on both sides of the host word** (for Lemma 15.17). -/
theorem host_posCommW : Y.PosComm (HostY).obj := fun s j => host_posComm Y s j

namespace CellWordCode

variable {Y} {e : (HostY).obj ⟶ (HostY).obj} {mu : (HostY).obj ⊗ (HostY).obj ⟶ (HostY).obj}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ (HostY).obj} (K : CellWordCode Y (HostY).obj e mu u)

/-- **The mixed point flip of the left outer code at a code on the host word** (for Lemma 15.17), for the
centre code (`zWordCode`) the field `flipL`. -/
theorem host_flipL :
    oldMix S K.codeR (keptWord Y (HostY).obj) K.embR false *
      (Matrix.single (id S.charts.left.referenceClass : S.outer.X false) () (1 : ℂ) ⊗ₖ K.codeR.P) =
      (K.codeR.P ⊗ₖ Matrix.single (id S.charts.left.referenceClass : S.outer.X false) () (1 : ℂ)).submatrix id
        (Equiv.prodComm _ _) :=
  K.flipL_copied (host_posCommW Y)

/-- **The mixed point flip of the right outer code at a code on the host word** (for Lemma 15.17), for the
centre code (`zWordCode`) the field `flipR`. -/
theorem host_flipR :
    oldMix S K.codeR (keptWord Y (HostY).obj) K.embR true *
      (Matrix.single (id S.charts.right.referenceClass : S.outer.X true) () (1 : ℂ) ⊗ₖ K.codeR.P) =
      (K.codeR.P ⊗ₖ Matrix.single (id S.charts.right.referenceClass : S.outer.X true) () (1 : ℂ)).submatrix id
        (Equiv.prodComm _ _) :=
  K.flipR_copied (host_posCommW Y)

end CellWordCode

end RNatCell

end SymPlGH.Evaluation.Odd.Record
