module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireFields
public import SymPlGH.Evaluation.Odd.Record.FamLiftTuples
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.Ranges
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The inputs (a) of the odd columns of a support pair on the words of the wires (Section 44)

Section 44 (the category whose objects are the products of `W` and `Wᵛ`, `K` included, and the orthogonal ranges
of projections on finite sums of them; the table with the detectors; the tuple bound), Lemma 15.16.

At the matrices of a support pair, with the total-zero lifts of all the shores (`famLift`), their realized alphabet and
detector family, the chain datum on the words of the wires of the lift detectors (`wireWordsChainData`), the twisted
lines of the slot permutations read on the words of the wires and the leaves of a table read through `wireRead`
(`wireLeaves`), the inputs (a) of the odd columns in the form of `OddColumnInputs`:

* `famWords_amb`: **the products of two expressions on one line are realized maps of the scalar closure of the
  actual maps of the words**, when the record matrices of the leaves are realized (`famRealMixed`);
* `famWords_tup`: **the tuple bound `oddTableN Q h` at the realized passages of the lift detectors**, `h` the tag
  period, for every `Q ≥ q`, when the record matrices of the leaves are realized (`famLiftTuples`);
* `famWords_rule`: **the projection rule** of Lemma 15.16 on the words of the wires (`famLifts_projRule`);
* `famWords_cup_natural`, `famWords_μE_natural`, `famWords_εE_natural`, `famWords_dagE`, `famWords_letter_eq`: the
  cups, the tensorator and the unit comparison of the embedding, the embedding as a dagger tensor functor, and the
  wires of the natural category of the lift detectors as the images of the letters.
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Word
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha SymPlGH.Decision.Arithmetic
  SymPlGH.Evaluation.Symmetric
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Decision.Compile.Bal (oddTableN)
open SymPlGH.Decision.Compile.Bal.OddCol (tabPassages)


without_info_trees
open scoped Notation.Fm

without_info_trees
open scoped Notation.Act

without_info_trees
open scoped Notation.Sides

without_info_trees
open scoped Notation.Real

without_info_trees
open scoped Notation.Bridge

without_info_trees
open scoped Notation.Lifts

without_info_trees
open scoped Notation.Tlf

without_info_trees
open scoped Notation.SN

without_info_trees
open scoped Notation.mN

without_info_trees
open scoped Notation.hN

without_info_trees
open scoped Notation.ExtN

without_info_trees
open scoped Notation.GW_2

without_info_trees
open scoped Notation.rlN

without_info_trees
open scoped Notation.ExtAct

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "FixN" => famLifts_fix M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "HutN" => famHut M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀

without_info_trees
open scoped Notation.Dw

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "Ew" => Mat_.embedding (AWords (lobj (Lifts)))

without_info_trees
variable (L : ExactFieldPresentation) {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P}
  {D : FramedProductData P R₀} {period : ℕ}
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
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))
  (h_vv : V * Vᴴ = 1)
  (c₀ : Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hL ×
  Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hR)
  (kP kQ : Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hR ⊕
  Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hL)
  (law : ∀ y : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL), AnchorLaw ((Lifts) y).wordPassage)

end SymPlGH.Evaluation.Odd.Record
