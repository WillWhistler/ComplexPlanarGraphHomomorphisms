module

public import SymPlGH.Evaluation.Odd.Record.R.RNatCellTwoSlot
public import SymPlGH.Evaluation.Odd.Record.Cell.CellOnePairRead
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The reading of the lifted words of a cell at its pair of slots

Lemma 15.17 (in its proof, the base change: the realisation of a lift `X` at the first pair of slots of `K`
is `X^1 := F_B(U X)`; for (b), the ordinary passage of `X_` through `T`), Lemma 15.16.

At the cell of a support pair the words of the letters `W`, `Wᵛ` (the full monoidal subcategory `cellWireWords`), with
the actual maps, the coordinates of their base words, the passages of the pair of points past them and the reading
`pairReadAll` at the pair of slots, are a reading of lifted words at one pair (`RNatCell.onePairRead`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.EActY Notation.CBaseY Notation.YB

/-- **The reading of the lifted words of a cell at its pair of slots** (for Lemma 15.17): the words of the
letters `W`, `Wᵛ` with the actual maps, the coordinates of their base words, the passages of the pair of points past
the base words and the reading `pairReadAll` at the pair of slots of the cell. -/
def onePairRead : OnePairRead S where
  𝒜 := (cellWireWords Y).FullSubcategory
  act := fun {U V : (cellWireWords Y).FullSubcategory} (g : U ⟶ V) => g.hom.hom ∈ (EActY).actual
  act_comp := cellWire_act_comp Y
  act_whiskerLeft := cellWire_act_whiskerLeft Y
  act_whiskerRight := cellWire_act_whiskerRight Y
  act_assoc := cellWire_act_assoc Y
  act_assoc_inv := cellWire_act_assoc_inv Y
  act_rightUnitor := cellWire_act_rightUnitor Y
  act_leftUnitor_inv := cellWire_act_leftUnitor_inv Y
  letter := cellWireLetter Y
  idx U := Fine.wordTy (YB) ((CBaseY) U.obj)
  tensorEquiv := cellWireTensorEquiv Y
  unitEquiv := cellWireUnitEquiv Y
  letterEquiv := cellWireLetterEquiv Y
  pass U := cellPairPassMat Y U.obj
  pass_tensor := cellWire_pass_tensor Y
  pass_unit := cellWire_pass_unit Y
  pass_letter := cellWire_pass_letter Y
  read := fun {U V : (cellWireWords Y).FullSubcategory} (g : U ⟶ V) => pairReadAll Y g.hom
  read_comp := cellWire_read_comp Y
  read_whiskerRight := cellWire_read_whiskerRight Y
  read_whiskerLeft := cellWire_read_whiskerLeft Y
  read_assoc := cellWire_read_assoc Y
  read_assoc_inv := cellWire_read_assoc_inv Y
  read_rightUnitor := cellWire_read_rightUnitor Y
  read_leftUnitor_inv := cellWire_read_leftUnitor_inv Y

end RNatCell

end SymPlGH.Evaluation.Odd.Record
