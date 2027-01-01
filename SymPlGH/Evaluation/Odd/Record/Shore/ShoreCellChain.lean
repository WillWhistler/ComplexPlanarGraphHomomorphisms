module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreCellAct
public import SymPlGH.Evaluation.Odd.Record.Shore.ShorePairActual

/-!
# The one-shore chains at the last pair of slots over the opened members (Lemma 15.16)

Section 15 and Lemma 15.16 (the argument also works for one
slot of each sort kept last together; the corner and passage formulas are proved before the copied points in
different slots of one sort are required to resolve the identity; in its proof the realization
of a lift at a pair of slots is `F_B(U X)`).

At an outer opening `O` whose last two slots carry the cell `c₀ = (l₀, r₀)` (the left slot `l₀` and the right slot
`r₀` of the cell are the slot before the last and the last slot), over the actual class `cellOpenedAct` of the
members opened by the slots before the last two:

* `cellPkgsL`, `cellSquaresL`, `cellPkgsR`, `cellSquaresR`, `pairPreCell`: the inputs of Lemma 15.16 at the cell, with
one
  position on each side and no resolution of the identity: the packages and squares of the left shore at the right
  position of the slot `r₀` and of the mirror shore at the left position of the slot `l₀` (those of the inputs
  `pairPreAt (l₀, r₀)` of the cell), reindexed to the left position `z^L_{l₀}` and the right position `z^R_{r₀}` of the
  cell, the mirror read on `W` along the source identification `u = q^(-1/2) F(H)`;
* `pairPreCell_wireSupport`: the full support of its wire (Theorem 15.11), from the two rank statements at the cell;
* `cellOpenedAct_posUnitCell`, `cellOpenedAct_posUnitCellL`: the positions of the two copied points at the slots of
  the cell are actual over `cellOpenedAct`;
* `cellLeftInputs`, `cellRightInputs`, `cellRange`, `cellLeftActual`, `cellRightActual`: the letters of the cell as
  range letters and the inputs of the two shores as supported actual maps over `cellOpenedAct`, from the base
  memberships of the class (`jointBase_cellOpenedAct`) and the positions of the cell;
* `exists_chainCore_cell`: **the one-shore chains at the cell** (`ChainCore`, with the full support of the wires) in
  the word category of the letters of the cell, over `cellOpenedAct`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker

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
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))

include M l₀ hl₀ in
/-- The slot before the last has the sort `false` of the left position of the cell. -/
theorem cell_sortL : O.sort (Fin.castSucc (Fin.last O.n)) = false := by
  rw [← hl₀]
  exact M.outerFamily.sort_slotAt (sort := O.sort) false l₀

include M r₀ hr₀ in
/-- The last slot has the sort `true` of the right position of the cell. -/
theorem cell_sortR : O.sort (Fin.last (O.n + 1)) = true := by
  rw [← hr₀]
  exact M.outerFamily.sort_slotAt (sort := O.sort) true r₀

/-- **The packages of the left shore at the cell**: at the right position of the slot `r₀`, with the left position
`z^L_{l₀}` and the right position `z^R_{r₀}` of the cell. -/
abbrev cellPkgsL :=
  (M.toPair.shorePkgsL O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1 pLv pAL
    (M.outerFamily.sort_slotAt (sort := O.sort) true r₀)).reindex (fun _ : Fin 1 => l₀) (fun _ : Fin 1 => r₀)

/-- **The squares of the left shore at the cell.** -/
abbrev cellSquaresL :=
  (M.toPair.shoreSquaresL O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1 pLv pAL
    (M.outerFamily.sort_slotAt (sort := O.sort) true r₀)).reindex (fun _ : Fin 1 => l₀) (fun _ : Fin 1 => r₀)

/-- **The packages of the mirror shore at the cell**: at the left position of the slot `l₀`, with the right position
`z^R_{r₀}` as own position and the left position `z^L_{l₀}` as opposite position. -/
abbrev cellPkgsR :=
  (M.toPair.shorePkgsR O hV hp (M.outerFamily.slotAt O.sort false l₀) pDR pAL pR1 pRv pAR
    (M.outerFamily.sort_slotAt (sort := O.sort) false l₀)).reindex (fun _ : Fin 1 => r₀) (fun _ : Fin 1 => l₀)

/-- **The squares of the mirror shore at the cell.** -/
abbrev cellSquaresR :=
  (M.toPair.shoreSquaresR O hV hp (M.outerFamily.slotAt O.sort false l₀) pDR pAL pR1 pRv pAR
    (M.outerFamily.sort_slotAt (sort := O.sort) false l₀)).reindex (fun _ : Fin 1 => r₀) (fun _ : Fin 1 => l₀)

/-- The left positions of the cell are orthogonal idempotents. -/
theorem cell_idemL : ∀ i j : Fin 1, (M.toPair.leftPosS O hV ∘ fun _ : Fin 1 => l₀) i ≫
    (M.toPair.leftPosS O hV ∘ fun _ : Fin 1 => l₀) j =
      if i = j then (M.toPair.leftPosS O hV ∘ fun _ : Fin 1 => l₀) i else 0 := fun i j => by
  rw [Subsingleton.elim i j, ite_eq_left rfl]
  exact M.toPair.leftPosS_idem O hV l₀

/-- The right positions of the cell are orthogonal idempotents. -/
theorem cell_idemR : ∀ i j : Fin 1, (M.toPair.rightPosS O hV ∘ fun _ : Fin 1 => r₀) i ≫
    (M.toPair.rightPosS O hV ∘ fun _ : Fin 1 => r₀) j =
      if i = j then (M.toPair.rightPosS O hV ∘ fun _ : Fin 1 => r₀) i else 0 := fun i j => by
  rw [Subsingleton.elim i j, ite_eq_left rfl]
  exact M.toPair.rightPosS_idem O hV r₀

/-- **The inputs of Lemma 15.16 at the cell** (Section 15 and Lemma 15.16): the packages
and the squares of the two shores at the cell, the mirror shore read on `W` along the source identification, with one
position on each side and no resolution of the identity. -/
abbrev pairPreCell : ReadWords.SupportPairPreCore (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)) BimCat.allMaps :=
  BimCat.pairPreTCore (cellPkgsL M O hV hp pDL pAR pL1 pLv pAL l₀ r₀)
    (cellSquaresL M O hV hp pDL pAR pL1 pLv pAL l₀ r₀) (cellPkgsR M O hV hp pAR pAL pR1 pRv pDR l₀ r₀)
    (cellSquaresR M O hV hp pAR pAL pR1 pRv pDR l₀ r₀) (M.toPair.srcWire O hV hp pR1 pL1)
    (M.toPair.srcWire_iso O hV hp pR1 pL1) (M.toPair.srcWire_coiso O hV hp pR1 pL1)
    (M.toPair.shoreSeedR_srcWire O hV hp pR1 pL1) (cell_idemL M O hV l₀) (cell_idemR M O hV r₀)

/-- **The full support of the wire at the cell** (Theorems 15.11 and 44.3): `z_{c₀} Y e ≠ 0` for
`Y ∈ {W, Wᵛ}` and every nonzero self-adjoint idempotent `e` of the unit, from the two rank statements of the wire at
the cell with the constant `|S| |T| / q`. -/
theorem pairPreCell_wireSupport :
    (pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).WireSupport :=
  BimCat.pairPreTCore_wireSupport (cellPkgsL M O hV hp pDL pAR pL1 pLv pAL l₀ r₀)
    (cellSquaresL M O hV hp pDL pAR pL1 pLv pAL l₀ r₀) (cellPkgsR M O hV hp pAR pAL pR1 pRv pDR l₀ r₀)
    (cellSquaresR M O hV hp pAR pAL pR1 pRv pDR l₀ r₀) (M.toPair.srcWire O hV hp pR1 pL1)
    (M.toPair.srcWire_iso O hV hp pR1 pL1) (M.toPair.srcWire_coiso O hV hp pR1 pL1)
    (M.toPair.shoreSeedR_srcWire O hV hp pR1 pL1) (cell_idemL M O hV l₀) (cell_idemR M O hV r₀)
    (fun _ => M.toPair.cellPos O hV (l₀, r₀)) (fun _ => M.toPair.cellPos_central O hV (l₀, r₀))
    (fun _ => M.toPair.leftPosS_comp_rightPosS O hV (l₀, r₀))
    (fun _ => (M.toPair.left.S.card : ℂ) * M.toPair.mirror.S.card * (q : ℂ)⁻¹) (fun _ => M.toPair.cellScale_ne)
    (fun _ k => M.toPair.trace_wire_cell O hV hp pL1 (l₀, r₀) k)
    (fun _ k => M.toPair.trace_wire_cell_right O hV hp pL1 (l₀, r₀) k)

include hr₀ in
/-- **The position of the copied point of the right code at the slot `r₀` of the cell is actual** over the members
opened by the slots before the last two. -/
theorem cellOpenedAct_posUnitCell :
    (InducedCategory.homMk (M.leftSide.posUnit O hV (M.outerFamily.slotAt O.sort true r₀)) :
        @Quiver.Hom (Chains.ReadWords.Words (jointRead M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp
          pDL pAR pL1 pLv pAL pR1 pRv pDR)) _ .empty .empty) ∈
      (cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite).actual := by
  rw [hr₀]
  exact cellOpenedAct_posUnit M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
    (cell_sortR M O r₀ hr₀)

include hl₀ in
/-- **The position of the copied point of the left code at the slot `l₀` of the cell is actual** over the members
opened by the slots before the last two. -/
theorem cellOpenedAct_posUnitCellL :
    (InducedCategory.homMk (M.rightSide.posUnit O hV (M.outerFamily.slotAt O.sort false l₀)) :
        @Quiver.Hom (Chains.ReadWords.Words (jointRead M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp
          pDL pAR pL1 pLv pAL pR1 pRv pDR)) _ .empty .empty) ∈
      (cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite).actual := by
  rw [hl₀]
  exact cellOpenedAct_posUnitL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
    (cell_sortL M O l₀ hl₀)

variable (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))

/-- **The inputs of the supported actuality of the left shore at the cell** (for Lemma 15.17), over the
members opened by the slots before the last two. -/
abbrev cellLeftInputs :=
  (jointBase_cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots).leftSideInputs hw
    (M.outerFamily.slotAt O.sort true r₀) (M.outerFamily.sort_slotAt (sort := O.sort) true r₀)
    (cellOpenedAct_posUnitCell M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots r₀ hr₀)

/-- **The inputs of the supported actuality of the mirror shore at the cell** (Section 15 and Lemma 15.16). -/
abbrev cellRightInputs :=
  (jointBase_cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots).rightSideInputs hw
    (M.outerFamily.slotAt O.sort false l₀) (M.outerFamily.sort_slotAt (sort := O.sort) false l₀)
    (cellOpenedAct_posUnitCellL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀)

/-- **The letters of the cell as range letters** (for Lemma 15.17): those of the left shore and of
the mirror shore from the
inputs of the two shores at the cell. -/
def cellRange : ∀ a, ReadWords.RangeLetterData
      (cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite)
      ((pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.read a)
  | .W => (cellLeftInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots r₀ hr₀ hw).rW
  | .Wd => (cellLeftInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots r₀ hr₀ hw).rangeWd
  | .M false => (cellLeftInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots r₀ hr₀ hw).rangeM
  | .Md false =>
    (cellLeftInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots r₀ hr₀ hw).rangeMd
  | .D false => (cellLeftInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots r₀ hr₀ hw).rangeD
  | .P false => (cellLeftInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots r₀ hr₀ hw).rangeP
  | .N false => (cellLeftInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots r₀ hr₀ hw).rN
  | .M true => (cellRightInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ hw).rangeM
  | .Md true =>
    (cellRightInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ hw).rangeMd
  | .D true => (cellRightInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ hw).rangeD
  | .P true => (cellRightInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ hw).rangeP
  | .N true => (cellRightInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ hw).rN

/-- The supported actual maps on the words in the letters of the cell. -/
abbrev cellChainAct :=
  (pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.rangeAct
    (cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite)
    (cellRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)

/-- **The inputs of the left shore at the cell are supported actual maps** (Section 15 and Lemma 15.16). -/
theorem cellLeftActual :
    (pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.ShoreActual false
      (cellChainAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw) where
  c := mem_rangeLetterAct_of_transport _
    (cellLeftInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots r₀ hr₀ hw).hostCorner
  ev := mem_rangeLetterAct_of_transport _
    (cellLeftInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots r₀ hr₀ hw).endEv
  ι := mem_rangeLetterAct_of_transport _
    (cellLeftInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots r₀ hr₀ hw).probeι
  Dmul := mem_rangeLetterAct_of_transport _
    (cellLeftInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots r₀ hr₀ hw).Dmul
  Dunit := mem_rangeLetterAct_of_transport _
    (cellLeftInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots r₀ hr₀ hw).Dunit
  v := mem_rangeLetterAct_of_transport _
    (cellLeftInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots r₀ hr₀ hw).cutSeed
  r := mem_rangeLetterAct_of_transport _
    (cellLeftInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots r₀ hr₀ hw).cutAct
  φ := mem_rangeLetterAct_of_transport _
    (cellLeftInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots r₀ hr₀ hw).phi
  Nunit := mem_rangeLetterAct_of_transport _
    (cellLeftInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots r₀ hr₀ hw).Nunit
  W := mem_rangeLetterAct_of_transport _
    (cellLeftInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots r₀ hr₀ hw).wireSplit

/-- **The inputs of the mirror shore at the cell are supported actual maps** (Section 15 and Lemma 15.16): its
splitting of the wire read along the source identification `u^*`. -/
theorem cellRightActual :
    (pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.ShoreActual true
      (cellChainAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw) where
  c := mem_rangeLetterAct_of_transport _
    (cellRightInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ hw).hostCorner
  ev := mem_rangeLetterAct_of_transport _
    (cellRightInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ hw).endEv
  ι := mem_rangeLetterAct_of_transport _
    (cellRightInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ hw).probeι
  Dmul := mem_rangeLetterAct_of_transport _
    (cellRightInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ hw).Dmul
  Dunit := mem_rangeLetterAct_of_transport _
    (cellRightInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ hw).Dunit
  v := mem_rangeLetterAct_of_transport _
    (cellRightInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ hw).cutSeed
  r := mem_rangeLetterAct_of_transport _
    (cellRightInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ hw).cutAct
  φ := mem_rangeLetterAct_of_transport _
    (cellRightInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ hw).phi
  Nunit := mem_rangeLetterAct_of_transport _
    (cellRightInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ hw).Nunit
  W := mem_rangeLetterAct_of_transport _
    (((jointBase_cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots).rangeActual_srcAdj).comp
      (cellRightInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ hw).wireSplit)

/-- **The position of the left shore at the cell is actual** over the members opened by the slots before the last
two. -/
theorem cellChainAct_leftPos : ∀ i : Fin 1,
    (pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.hmU
      ((M.toPair.leftPosS O hV ∘ fun _ : Fin 1 => l₀) i) ∈
      (cellChainAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw).actual :=
  fun _ => mem_rangeLetterAct_of_transport _ (RangeActual.ofBase (b := .empty) (b' := .empty) (by
    change (InducedCategory.homMk (O.unitPos hV M.flipsL (M.outerFamily.slotAt O.sort false l₀)) :
        @Quiver.Hom (ReadWords.Words (jointRead M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp
          pDL pAR pL1 pLv pAL pR1 pRv pDR)) _ .empty .empty) ∈ _
    exact cellOpenedAct_posUnitCellL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀))

/-- **The position of the mirror shore at the cell is actual** over the members opened by the slots before the last
two. -/
theorem cellChainAct_rightPos : ∀ j : Fin 1,
    (pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.hmU
      ((M.toPair.rightPosS O hV ∘ fun _ : Fin 1 => r₀) j) ∈
      (cellChainAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw).actual :=
  fun _ => mem_rangeLetterAct_of_transport _ (RangeActual.ofBase (b := .empty) (b' := .empty) (by
    change (InducedCategory.homMk (O.unitPos hV M.flipsR (M.outerFamily.slotAt O.sort true r₀)) :
        @Quiver.Hom (ReadWords.Words (jointRead M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp
          pDL pAR pL1 pLv pAL pR1 pRv pDR)) _ .empty .empty) ∈ _
    exact cellOpenedAct_posUnitCell M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots r₀ hr₀))

/-- **The inputs of Lemma 15.16 at the cell read in the words of its letters** (Section 15): the wire, the two positions
and the two shores of the cell over the supported actual maps on the words in the letters of the cell. -/
abbrev cellWordInputs :
    SupportPairInputsCore (ReadWords.dagger (pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.read
        (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)))
      (cellChainAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw) :=
  (pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toWords
    (cellChainAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
    (mem_rangeLetterAct_of_transport _
      (cellLeftInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots r₀ hr₀ hw).wire_cup)
    (mem_rangeLetterAct_of_transport _
      (cellLeftInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots r₀ hr₀ hw).wire_cap)
    (mem_rangeLetterAct_of_transport _
      (cellLeftInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots r₀ hr₀ hw).seed)
    (cellChainAct_leftPos M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
    (cellChainAct_rightPos M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
    (cellLeftActual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
    (cellRightActual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
    ((pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.rangeAct_finite _ _
      (Fine.frameAct_finite O.res hV hp _ _ _))

/-- **The one-shore chains at the cell** (Lemma 15.16 at the last pair of slots):
the chain datum of the inputs of the cell read in the words of its letters, with one position on each side. -/
abbrev cellChainCore :
    ChainCore (ReadWords.dagger (pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.read
        (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)))
      (cellChainAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw) :=
  (cellWordInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw).chainCore

/-- **The wires of the chains at the cell have full support** (Theorem 15.11). -/
theorem cellChainCore_fullSupport :
    (cellChainCore M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
      hw).FullSupport :=
  (pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toWords_fullSupport _ _ _ _ _ _ _ _ _
    (pairPreCell_wireSupport M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀)

end SymPlGH.Evaluation.Odd.Record
