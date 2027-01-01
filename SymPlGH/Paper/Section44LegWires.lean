module

public import SymPlGH.Evaluation.Odd.Record.FamGradingSizes
public import SymPlGH.Evaluation.Odd.Fine.OpenedUnit

/-!
# The leg wires of (PC2) (Theorem 44.4)

Theorem 44.4, (PC2): for each of the two legs `Y = L, L^∨` the wire `ν ⊗ Y` of the numbering algebra `ν`, whose
left action is the product on the first factor; its dimension is the dimension of the numbering algebra times
`n⁴`, the dimension of the leg. In the library the numbering algebra is the reference of the corner `V` of the
joint old opening (`cornerRefFrobenius hV`, of dimension the rank `r` of the corner), and the wire of a leg is the
opened carrier of the leg at the corner, with coordinates `Fin r × Y` and the left action of the corner on the
first factor.

* `card_famWire_eq`: **the wires `W`, `Wᵛ` of the cell have dimension `dim ν · q`**, `q` the dimension of the leg.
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
open Idempotents SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion
  SymPlGH.Decision.Loops SymPlGH.Decision.Loops.Cut SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.Evaluation.Odd.Detectors.Alpha
open SymPlGH.Decision.Compile.Bal
open scoped Kronecker

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr) (d : FineCodeData M.X S.charts.right S.charts.left)
  (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pDR : CPass O.res V M.DR) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))

local notation "Fm" => M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv

local notation "Act" => pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite

variable (c₀ : Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hL ×
  Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hR)

open scoped Notation.Sides Notation.Real Notation.Bridge

/-- **The wires of a leg have dimension `dim ν · q`** (Theorem 44.4, (PC2)): the wire `W` is the opened carrier of
`V_(L,1)` at the corner, with coordinates `Fin r × Fin q`, and `r` is the dimension of the reference of the corner;
`Wᵛ` is its dual. -/
theorem card_famWire_eq (b : Bool) :
    Fintype.card ((ReadWords.functor _).obj
      ((famExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀).letter b)).bim.ι =
      (cornerRefFrobenius hV).k * q := by
  have hW : Fintype.card ((ReadWords.functor _).obj
      ((famExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀).letter b)).bim.ι =
      Fintype.card (carrierData O.res M.L1 hV hp pL1).letter.bim.ι := by
    cases b <;> rfl
  rw [hW, OpenedCarrierData.card_letter_eq,
    cornerRefFrobenius_k (laws := O.res.specialDaggerFrobenius) (hp := hp)]
  exact congrArg (r * ·) (Fintype.card_fin q)

end SymPlGH.Evaluation.Odd.Record
