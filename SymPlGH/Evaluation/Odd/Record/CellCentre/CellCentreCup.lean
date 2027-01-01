module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreBundle
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCentre.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The transported coproduct of the unit of a code on the pairs of its bundle columns (Lemma 15.17)

Lemma 15.17
(the bundle of a lifted code is a special dagger Frobenius algebra), Lemma 15.17.

* `Codes.FrobCode.compress_coproductUnit`: the coproduct of the unit of a code compressed to the coordinates of the
  range of its projection, carried back by the isometry, is the coproduct of the unit of the code;
* `Codes.BundleCodeReads.J_code_coproductUnit`: through the multiplication map, the coproduct of the unit of the code
  of reads is the adjoint of the product of the reads at the unit of the reads, scaled by `ā b`;
* `Codes.sum_smul_pairSel`: a vector on pairs as a combination of its coordinate vectors;
* `RNatCell.reads_J_rangeCoproduct`: for a code of the cell, the multiplication map after the tensor square of the
  isometry onto the range at the coproduct of the unit of the range code is `ā b` times `Mᴴ η₀`;
* `RNatCell.colU_cup_whole`: **the transport of the coproduct of the unit of a code**, `u (μ^*)`, read on the pairs of
  the coordinates of its word, is the combination `Σ_{x,y} (ā b)⁻¹ (m^* η)(y, x) (1 ⊗ col x) col y` of the pairs of
  its bundle columns.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Fine SymPlGH.CopyPartition
open scoped Kronecker

namespace BundleCodeReads

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

end BundleCodeReads

end SymPlGH.Evaluation.Odd.Codes

namespace SymPlGH.Evaluation.Odd.Record.RNatCell

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY Notation.CBaseY Notation.CRY Notation.YB
  Notation.PcY Notation.ExtCY_2 Notation.RngY Notation.WAY Notation.CentresOneY Notation.EDagY Notation.AWY

section Cup

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)

include K in
/-- The coproduct of the unit of a code is actual. -/
theorem cup_actual : (u ≫ (AWY).adjoint mu).hom ∈ (EActY).actual :=
  (EActY).comp_mem (CellWordCode.hu K) ((EActY).adjoint_mem (CellWordCode.hmu K))

end Cup

end SymPlGH.Evaluation.Odd.Record.RNatCell
