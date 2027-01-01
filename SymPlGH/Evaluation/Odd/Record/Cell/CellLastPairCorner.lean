module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLastPairData
public import SymPlGH.Evaluation.Odd.Record.Cell.CellJointCorner
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreCellCharts
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreCellVacua
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The joint crossing at the cell of the last pair of slots over the opened members (Section 15)

Lemma 15.16 (the unitary `C : P Q -> Q P` with `e`-corner `e F(tau)`; its corner `C_0 := e F(tau)`
is an actual unitary with both unit flips),
Lemma 15.16 (`eP = Pe = e calA`), Lemma 15.17 (the realisation of a lift at a pair of slots, also for one slot of
each sort kept last together).

At an outer opening whose last two slots carry the cell `c₀ = (l₀, r₀)`, over the members opened by the slots before
them, on the chains of the cell with the projection letters (`cellExt`, with the trivial positions):

* `cellPosE`: the position `e = z^L_{l₀} z^R_{r₀}` of the cell on these words, an actual self-adjoint idempotent
  commuting with the two descended probes (`cellPosE_idem`, `cellPosE_adjoint`, `cellPosE_actual`, `cellPosE_P`,
  `cellPosE_Q`);
* `cellPosE_faith_W`, `cellPosE_faith_Wd`: `eW` is faithful on the right and `Wᵛe` on the left, from the full support of
  the wires of the chains at the cell (Section 15).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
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
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))

open scoped RNatCell.Notation.Core Notation.ExtC Notation.PRC RNatCell.Notation.EDagC

/-- The first and only position of each side of the chains at the cell. -/
abbrev cellIdx₀ : Fin 1 := 0

/-! ### The position of the cell on the words with the projection letters -/

/-- **The position of the cell** `e = z^L_{l₀} z^R_{r₀}` on the words with the projection letters. -/
abbrev cellPosE :=
  ReadWords.inlHom (B' := PRC) ((Core).zL (cellIdx₀) ≫ (Core).zR (cellIdx₀))

/-- The position of the cell reads as the product of the two slot positions. -/
theorem cellPosE_hom :
    (cellPosE M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw).hom =
      M.leftPosS O hV l₀ ≫ M.rightPosS O hV r₀ := by
  change 𝟙 _ ≫ (M.toPair.leftPosS O hV l₀ ≫ M.toPair.rightPosS O hV r₀) ≫ 𝟙 _ = _
  simp only [Category.id_comp, Category.comp_id]

/-- The position of the cell is idempotent. -/
theorem cellPosE_idem :
    cellPosE M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw ≫
        cellPosE M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw =
      cellPosE M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw := by
  apply InducedCategory.hom_ext
  change (cellPosE M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw).hom ≫
      (cellPosE M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw).hom = _
  rw [cellPosE_hom]
  exact cellPosC_idem M O hV l₀ r₀

/-- The position of the cell is self-adjoint. -/
theorem cellPosE_adjoint :
    (EDagC).adjoint
        (cellPosE M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw) =
      cellPosE M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw := by
  apply InducedCategory.hom_ext
  change BimCat.adj (cellPosE M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
    hw).hom = _
  rw [cellPosE_hom]
  exact cellPosC_adjoint M O hV l₀ r₀

/-- The position of the cell is actual on the words with the projection letters. -/
theorem cellPosE_actual :
    cellPosE M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw ∈
      (ReadWords.extAct (pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.read
        (fun a => (cellRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
          hw a).base)
        (fun a => (cellRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
          hw a).j)
        (fun a => (cellRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
          hw a).iso)
        (fun a => (cellRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
          hw a).proj)).actual :=
  ReadWords.extAct_inl _ _ _ _ _ _ ((cellChainAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
    roots l₀ hl₀ r₀ hr₀ hw).comp_mem ((Core).zL_actual cellIdx₀) ((Core).zR_actual cellIdx₀))

/-- The position of the cell acts equally on both sides of the left probe. -/
theorem cellPosE_P :
    UnitCommutes (cellPosE M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
      (ExtC).P.obj :=
  ReadWords.unitCommutes_inl (unitCommutes_comp_of ((Core).P_positions.1 cellIdx₀) ((Core).P_positions.2 cellIdx₀))

/-- The position of the cell acts equally on both sides of the mirror probe. -/
theorem cellPosE_Q :
    UnitCommutes (cellPosE M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
      (ExtC).Q.obj :=
  ReadWords.unitCommutes_inl (unitCommutes_comp_of ((Core).Q_positions.1 cellIdx₀) ((Core).Q_positions.2 cellIdx₀))

/-! ### Faithfulness of the cut wires -/

set_option maxHeartbeats 400000 in
/-- A position with `z Y k₀ ≠ 0` for every nonzero central projection `k₀` of the words of the cell keeps this on the
words with the projection letters. -/
theorem cellPosE_faith_of (Y : ReadWords.Words (pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀
  r₀).toShores.read)
    (hY : ∀ k₀ : 𝟙_ (ReadWords.Words (pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.read) ⟶
        𝟙_ (ReadWords.Words (pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.read),
      k₀ ≫ k₀ = k₀ → (ReadWords.dagger (pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.read
        (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))).adjoint k₀ = k₀ → k₀ ≠ 0 →
        lact ((Core).zL cellIdx₀ ≫ (Core).zR cellIdx₀) Y ≫ ract k₀ Y ≠ 0)
    (k : @Quiver.Hom (ReadWords.Words (ReadWords.extRead (cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
      positive conj keep roots C finite) (pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.read))
      _ Word.empty Word.empty)
    (hk : k ≫ k = k) (hs : (EDagC).adjoint k = k) (hne : k ≠ 0) :
    lact (cellPosE M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
        (ReadWords.inlWord Y) ≫ ract k (ReadWords.inlWord Y) ≠ 0 := by
  intro hz
  set k₀ : 𝟙_ (ReadWords.Words (pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.read) ⟶
    𝟙_ (ReadWords.Words (pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.read) :=
    InducedCategory.homMk k.hom with hk₀
  have ie : ReadWords.inlHom (B' := PRC) k₀ = k := ReadWords.inlHom_unitEnd k
  have i1 : k₀ ≫ k₀ = k₀ := ReadWords.inlHom_injective (B' := PRC) (by rw [ReadWords.inlHom_comp, ie]; exact hk)
  have i2 : (ReadWords.dagger (pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.read
      (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))).adjoint k₀ = k₀ :=
    ReadWords.inlHom_injective (B' := PRC) (by rw [ReadWords.inlHom_adjoint, ie]; exact hs)
  have i3 : k₀ ≠ 0 := fun h0 => hne (by rw [← ie, h0]; exact ReadWords.inlHom_zero _ _)
  apply hY k₀ i1 i2 i3
  apply ReadWords.inlHom_injective (B' := PRC)
  rw [ReadWords.inlHom_comp, ReadWords.inlHom_lact, ReadWords.inlHom_ract, ie, ReadWords.inlHom_zero]
  exact hz

/-- **`eW` is faithful on the right** at the cell (Section 15), from the full support of the wire (Section 15). -/
theorem cellPosE_faith_W (k : @Quiver.Hom (ReadWords.Words (ReadWords.extRead (cellOpenedAct M xfer O hV hp pDL pAR
      pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite)
      (pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.read)) _ Word.empty Word.empty)
    (hk : k ≫ k = k) (hs : (EDagC).adjoint k = k) (hne : k ≠ 0) :
    lact (cellPosE M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
        (ExtC).W ≫ ract k (ExtC).W ≠ 0 :=
  cellPosE_faith_of M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw (Core).W
    (fun k₀ hk₀ hs₀ hne₀ => (cellChainCore_fullSupport M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj
      keep roots l₀ hl₀ r₀ hr₀ hw).W (cellIdx₀, cellIdx₀) k₀ hk₀ hs₀ hne₀) k hk hs hne

set_option maxHeartbeats 1100000 in
/-- **`Wᵛe` is faithful on the left** at the cell (Section 15), from the full support of the wire (Section 15). -/
theorem cellPosE_faith_Wd (k : @Quiver.Hom (ReadWords.Words (ReadWords.extRead (cellOpenedAct M xfer O hV hp pDL pAR
      pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite)
      (pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.read)) _ Word.empty Word.empty)
    (hk : k ≫ k = k) (hs : (EDagC).adjoint k = k) (hne : k ≠ 0) :
    lact k (ExtC).Wd ≫ ract (cellPosE M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
      hr₀ hw) (ExtC).Wd ≠ 0 := by
  intro h0
  apply cellPosE_faith_W M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw k hk
    hs hne
  rw [← ChainCore.bend_cup (ExtC).toChainCore (lact (cellPosE M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
    conj keep roots l₀ hl₀ r₀ hr₀ hw) (ExtC).W ≫ ract k (ExtC).W), ← ChainCore.cup_scalars, h0]
  simp

end SymPlGH.Evaluation.Odd.Record
