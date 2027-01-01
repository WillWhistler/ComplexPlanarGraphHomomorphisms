module

public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinActCarries
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeRangeOpened
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The action of a code of the cell carries its product: the product of the coordinates (Lemma 15.17)

Lemma 15.17 (the product), Lemma 15.17.

For a code of the cell on a word `U` whose opened word is that of `X₁ X₂` (`hw`), the isometry of its range carries
its product to the product `mulW` of the opened word (`mulW_embR_apply`); on the split coordinates this is the premise
`hM` of `coordMidKappa_of_mul` (`CellWordCode.mulW_embR_prodE`). With the product of the coordinates at the copied pair
in the form through a passage `P` (`hMt`), the code passage `qJ` as `P` restricted to the range (`hq`) and the range
literal for the passage of the copied point through the second wire twin (`hQi`), the action of the legs of the chart
of the host letters carries the product of the code (`jHostChartW_carries_of_code`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.EActY Notation.CBaseY Notation.AlphY Notation.PosEY Notation.PBY
  Notation.ExtCY_2 Notation.RngY

/-- **The product of a code of the cell on the split coordinates of its opened word** (Lemma 15.17): the premise `hM`
of `coordMidKappa_of_mul`. -/
theorem CellWordCode.mulW_embR_prodE {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
    {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
    (hpass : (cellPairPassMat Y U).submatrix (Prod.map (cellKeptEquiv Y U) id)
      (Prod.map id (cellKeptEquiv Y U)) = pairPassage (oldWordCarrier S (keptWord Y U)))
    {X₁ X₂ : Detectors.Alpha.AWords (LObjY)} (hw : keptWord Y U = keptWord Y (X₁ ⊗ X₂))
    (x' : oneSlotPt S × (Fine.wordTy (YB) ((CBaseY) X₁) × Fine.wordTy (YB) ((CBaseY) X₂))) (y₁ y₂ : K.codeR.H) :
    ∑ g, K.codeR.m g (y₁, y₂) * K.embR ((cellPinProdE Y hw).symm x') g =
      ∑ v, ∑ w, K.embR ((cellPinProdE Y hw).symm v) y₁ * K.embR ((cellPinProdE Y hw).symm w) y₂ *
        K.mulW ((cellPinProdE Y hw).symm x') ((cellPinProdE Y hw).symm v, (cellPinProdE Y hw).symm w) := by
  rw [← K.mulW_embR_apply hpass ((cellPinProdE Y hw).symm x') y₁ y₂, ← Equiv.sum_comp (cellPinProdE Y hw).symm]
  exact Finset.sum_congr rfl fun v _ => (Equiv.sum_comp (cellPinProdE Y hw).symm _).symm

end RNatCell

end SymPlGH.Evaluation.Odd.Record
