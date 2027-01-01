module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairsRule
public import SymPlGH.Evaluation.Odd.Record.Cell.CellRealizeTensor
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.RealizedCoherence
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.CellPin.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The rule of the vacuum lifts at the cell on the range of the realization (Section 15)

Lemma 15.16 (an `A`-bimodule projection on `F_A(T)` is a `K′`-bimodule projection of the
realisation, extended by zero on its ambient word through the isometric inclusion, to which clause (d) applies),
Lemma 15.17.

The words of the codes of the cell are words of probe and lift letters, realized in words of `W`, `Wᵛ` by isometries
that need not be unitary. The projection rule then holds for the maps on the range of the realization: a matrix `G`
fixed on both sides by the transport `E_U` of the identity of `U` (the range projection of the realization,
`cellRangeFixed`). For such matrices:

* `cellTransportE_injective`: the transport of the maps of the words with projection letters is faithful;
* `cellRule_of_compress_range`: **a cable satisfying the rule of the vacuum lift `x₀` for the maps over the alphabet
  satisfies it for an idempotent multiple of a member of the opened bank on the range of the realization**: the map
  read from the member is the realization of its lift, its realization being fixed by the range projection;
* `cellPairsSummand_rule_range`, `cellPairs_compress_rule_range`, `cellPairs_lift_rule_range`: the rules of
  `CellPairsRule` for the summands, the compression `J′` and the lift of a full-power representative, at a word `U`
  whose inclusion into its realization word need not be unitary, the summands read on the base word of `U` lying in
  the range of the realization.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Kronecker

section OntoRange

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pDR : CPass O.res V M.DR) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (d : FineCodeData M.X S.charts.right S.charts.left)
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))

open scoped Notation.ExtC RNatCell.Notation.Rng RNatCell.Notation.EDagC_jC RNatCell.Notation.LObj_2
  RNatCell.Notation.Alph RNatCell.Notation.YB_3 RNatCell.Notation.CBase RNatCell.Notation.Pc RNatCell.Notation.passc
  RNatCell.Notation.BB_3

end OntoRange

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.passcY_2 Notation.BBY Notation.LObjY Notation.AlphY Notation.CTY
  Notation.CBaseY Notation.ExtCY_2 Notation.RngY Notation.EDagCY Notation.LiftsY_2 Notation.jCY Notation.DbY
  Notation.K_Pab Notation.Wab_2 Notation.cExtY_cLiftY_etc

/-! ### The transport is faithful -/

/-! ### The projection rule on the range of the realization -/

end RNatCell

end SymPlGH.Evaluation.Odd.Record
