module

public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinActCarriesMul
public import SymPlGH.Evaluation.Odd.Codes.CoordMidKappaPin
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The action of a code of the cell carries its product from the form at the cut pin (Lemma 15.17)

Lemma 15.17 (the product; one position at both ends of a letter), Lemma 15.17.

`jHostChartW_carries_of_code` with the product of the coordinates at the copied pair in the form at every pair of
coordinates, and the passage `P` of the form restricting to the code passage only at the copied pin
(`jHostChartW_carries_of_code_pin`, through `coordMidKappa_of_mul_pin`): the form carries the cut of both passed
coordinates to the copied pin, so `P` is used only there.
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

/-- **The action of the legs of the chart of the host letters carries the product of a code of the cell, from
the form at the copied pair, with the passage restricting to the code at the copied pin** (Lemma 15.17). -/
theorem jHostChartW_carries_of_code_pin {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
    {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
    (hpass : (cellPairPassMat Y U).submatrix (Prod.map (cellKeptEquiv Y U) id)
      (Prod.map id (cellKeptEquiv Y U)) = pairPassage (oldWordCarrier S (keptWord Y U)))
    (hw : keptWord Y U = keptWord Y ((Y.jRealWord ⊗ Y.jRealWord) ⊗ (Y.jRealWord ⊗ Y.jRealWord)))
    (hχ : Y.jHostChartW.hom ∈ (EActY).actual) (hμ : Y.jHostMulW.hom ∈ (EActY).actual)
    (qJ : Matrix (openedIdx S (keptWord Y U) × K.codeR.H) (K.codeR.H × openedIdx S (keptWord Y U)) ℂ)
    (P : Matrix ((oneSlotPt S × (Fine.wordTy (YB) ((CBaseY) (Y.jRealWord ⊗ Y.jRealWord)) ×
        Fine.wordTy (YB) ((CBaseY) (Y.jRealWord ⊗ Y.jRealWord)))) ×
        (oneSlotPt S × (Fine.wordTy (YB) ((CBaseY) (Y.jRealWord ⊗ Y.jRealWord)) ×
        Fine.wordTy (YB) ((CBaseY) (Y.jRealWord ⊗ Y.jRealWord)))))
      ((oneSlotPt S × (Fine.wordTy (YB) ((CBaseY) (Y.jRealWord ⊗ Y.jRealWord)) ×
        Fine.wordTy (YB) ((CBaseY) (Y.jRealWord ⊗ Y.jRealWord)))) ×
        (oneSlotPt S × (Fine.wordTy (YB) ((CBaseY) (Y.jRealWord ⊗ Y.jRealWord)) ×
        Fine.wordTy (YB) ((CBaseY) (Y.jRealWord ⊗ Y.jRealWord))))) ℂ)
    (hQi : ∀ a b₁ y, ∑ b, (cellPtRead Y).passCut (Y.jRealWord ⊗ Y.jRealWord) (cellPairPt S) (cellPairPt S) b₁ b *
        K.embR ((cellPinProdE Y hw).symm (cellPairPt S, (a, b))) y =
      K.embR ((cellPinProdE Y hw).symm (cellPairPt S, (a, b₁))) y)
    (hMt : ∀ c d v w, K.mulW ((cellPinProdE Y hw).symm (cellPairPt S, (c, d)))
        ((cellPinProdE Y hw).symm v, (cellPinProdE Y hw).symm w) =
      ∑ v', ∑ w₁, P (w₁, v') (v, w) * ((if v'.1 = cellPairPt S then 1 else 0) *
        (if w₁.1 = cellPairPt S then 1 else 0) * jHostMulRd Y c (w₁.2.1, v'.2.1) * jHostMulRd Y d (v'.2.2, w₁.2.2)))
    (hq : ∀ a b y₁ w, ∑ v, K.embR ((cellPinProdE Y hw).symm v) y₁ *
        P ((cellPairPt S, a), (cellPairPt S, b)) (v, w) =
      ∑ y, qJ ((cellPinProdE Y hw).symm (cellPairPt S, a), y) (y₁, (cellPinProdE Y hw).symm w) *
        K.embR ((cellPinProdE Y hw).symm (cellPairPt S, b)) y)
    (y₁ y₂ : K.codeR.H) :
    ∑ y, ∑ v, ∑ w', ∑ w₁, (K.embR v y * K.embR w' y₂ * qJ (w₁, y) (y₁, w')) •
        (cellPinAct Y (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW)
            (Equiv.cast (congrArg (openedIdx S) hw) v) *
          cellPinAct Y (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW)
            (Equiv.cast (congrArg (openedIdx S) hw) w₁)) =
      ∑ w', (∑ g, K.codeR.m g (y₁, y₂) * K.embR w' g) •
        cellPinAct Y (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW)
          (Equiv.cast (congrArg (openedIdx S) hw) w') :=
  jHostChartW_carries Y hw hχ hμ K.embR qJ K.codeR.m hQi
    (fun y₁ y₂ c d => coordMidKappa_of_mul_pin (fun x' g => K.embR ((cellPinProdE Y hw).symm x') g) K.codeR.m
      (fun x' p => K.mulW ((cellPinProdE Y hw).symm x') ((cellPinProdE Y hw).symm p.1, (cellPinProdE Y hw).symm p.2))
      P (fun p r' => qJ ((cellPinProdE Y hw).symm p.1, p.2) (r'.1, (cellPinProdE Y hw).symm r'.2))
      (jHostMulRd Y) (jHostMulRd Y) (cellPairPt S) (fun x' y₁ y₂ => K.mulW_embR_prodE Y hpass hw x' y₁ y₂)
      (fun c d y₁ y₂ => Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ =>
        congrArg (fun z => K.embR ((cellPinProdE Y hw).symm v) y₁ * K.embR ((cellPinProdE Y hw).symm w) y₂ * z)
          (hMt c d v w))
      hq y₁ y₂ c d) y₁ y₂

end RNatCell

end SymPlGH.Evaluation.Odd.Record
