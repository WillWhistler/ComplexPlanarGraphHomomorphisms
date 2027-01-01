module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPDDReads
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreCodeCables
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The code projections of the two probes at the cell of the last pair of slots (Lemmas 15.17 and 15.16)

Lemma 15.17 (the maximal codes of the two fine probes among the neutral generators; the bundle of
a lifted maximal code), Lemma 15.16 (the total-zero projections and the maximal code projection pass the original
words).

At an outer opening whose last two slots carry the cell `c₀ = (l₀, r₀)`, on the chains of the cell with the projection
letters (`cellExt`), for each shore of the cell: the code projection `Q_K` of its fine strand (the commutant channel of
the maximal code; its conjugate at the mirror shore) is a carrier map of the pair for the outer codes and passes the
cables of the S-host (`ShoreCodeCables`), so it is cut at the position of the cell's slot and descended to the square
`P (P 𝟙)` of the probe exactly as the total-zero pair (`CellPDDLift`).

* `Shores.hostComm₂_hm`: a map of the two letters of the probe of a shore commuting with the cabled host passage
  commutes with it in the words of the shores;
* `cellCodeMat`, `cellCodeCut`: the code projection of each shore and its cut on the two letters of the probe;
  `cellCodeCut_host`, `cellCodeCut_idem`, `cellCodeCut_adjoint`;
* `codeL_mem`, `codeR_mem`, `cellRangeActual_openedCodeL`, `cellRangeActual_openedCodeR`, `cellCodeHm_actual`: the
  code projections are members, their openings are actual, and the cuts are supported actual maps of the words;
* `cellCodeW`, `cellCodeProj`: **the code projection of the probe of each shore at the cell on the square of the
  probe**, in the words of the cell and on the words with the projection letters: a supported actual map, idempotent,
  self-adjoint, passing the passages of the square through `W` and `Wᵛ` (`cellCodeProj_passes`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

/-! ### Host commutation in the words of the shores -/

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Chains.ReadWords EndAlgebra.FrobeniusProbe

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act'' : ActualClass d}
  {σ : Type} (Sh : Shores act'' σ) (s : σ)

attribute [local simp] InducedCategory.comp_hom InducedCategory.id_hom

/-- **A map of the two letters of the probe of a shore commuting with the cabled host passage commutes with it in the
words of the shores** (Section 15: the same underlying maps). -/
theorem _root_.SymPlGH.Evaluation.Odd.Chains.ReadWords.Shores.hostComm₂_hm
    {g : (Sh.sh s).S.X.DF.obj ⊗ (Sh.sh s).S.X.DF.obj ⟶ (Sh.sh s).S.X.DF.obj ⊗ (Sh.sh s).S.X.DF.obj}
    (h : (Sh.sh s).S.X.HostComm₂ g) :
    (Sh.liftProbe s).HostComm₂ (hm (B := Sh.read) (X := .tensor (.letter (.D s)) (.letter (.D s)))
      (Y := .tensor (.letter (.D s)) (.letter (.D s))) g) := by
  unfold HostComm₂ hostCable₂ at *
  ext
  exact h

end SymPlGH.Evaluation.Odd.Detectors

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.TwoSorted.MarkedRectangularOperator (orderedProductChart)
open scoped Kronecker

/-! ### The code projections are members -/

section Members

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr) (d : FineCodeData M.X S.charts.right S.charts.left)

include xfer in
/-- **The code projection of the left shore is a member** at the fine chart of `D_L`, transferred to the local
palette. -/
theorem codeL_mem :
    (d.D false).commutantChannel ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (shores (leftHostAL M).word) (shores (leftHostAL M).word))
      (Fin.append (shores (leftHostAL M).word) (shores (leftHostAL M).word))
      (Fin.append (currents (leftHostAL M).word) (currents (leftHostAL M).word))
      (Fin.append (currents (leftHostAL M).word) (currents (leftHostAL M).word))
      (orderedProductChart (wordPinChart (leftHostAL M).word * fineIncidence S.charts.right)
        (wordPinChart (leftHostAL M).word * fineIncidence S.charts.right))
      (orderedProductChart (wordPinChart (leftHostAL M).word * fineIncidence S.charts.right)
        (wordPinChart (leftHostAL M).word * fineIncidence S.charts.right)) := by
  have hm := d.code false
  rw [d.chartL, d.shore] at hm
  have hl := fineToLocal_zero xfer hm
  have hc2 : Fin.append (currents (leftHostAL M).word) (currents (leftHostAL M).word) =
      (0 : Fin 2 → (FramedCyclicPresentation.localPalette D period).PortCurrent) := by
    rw [leftHostAL_currents M]
    exact append_zero_currents' 1 1
  rw [hc2]
  exact hl

include xfer in
/-- **The conjugate code projection of the mirror shore is a member** at the fine chart of `D_R`, transferred to the
local palette. -/
theorem codeR_mem :
    (d.D true).commutantChannel.map star ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (shores (rightHostAR M).word) (shores (rightHostAR M).word))
      (Fin.append (shores (rightHostAR M).word) (shores (rightHostAR M).word))
      (Fin.append (currents (rightHostAR M).word) (currents (rightHostAR M).word))
      (Fin.append (currents (rightHostAR M).word) (currents (rightHostAR M).word))
      (orderedProductChart (wordPinChart (rightHostAR M).word * fineIncidence S.charts.left)
        (wordPinChart (rightHostAR M).word * fineIncidence S.charts.left))
      (orderedProductChart (wordPinChart (rightHostAR M).word * fineIncidence S.charts.left)
        (wordPinChart (rightHostAR M).word * fineIncidence S.charts.left)) := by
  have hm := d.codeProj_map_star_actual true
  rw [d.chartR, d.shore] at hm
  have hl := fineToLocal_zero xfer hm
  have hc2 : Fin.append (currents (rightHostAR M).word) (currents (rightHostAR M).word) =
      (0 : Fin 2 → (FramedCyclicPresentation.localPalette D period).PortCurrent) := by
    rw [rightHostAR_currents M]
    exact append_zero_currents' 1 1
  rw [hc2]
  exact hl

end Members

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

open scoped Notation.Pre RNatCell.Notation.ChAct Notation.ExtC Notation.PRC RNatCell.Notation.EDagC
  RNatCell.Notation.EActC Notation.actc RNatCell.Notation.Sw RNatCell.Notation.hostc RNatCell.Notation.hostR

/-! ### The openings of the code projections are actual -/

/-- **The opened code projection `F(Q_K)` of the left shore is actual over the members opened by the slots before the
last two.** -/
theorem cellRangeActual_openedCodeL :
    RangeActual (actc)
      (rangeTensor _ (rangeBase _ (.letter (Sum.inr false))) (rangeBase _ (.letter (Sum.inr false))))
      (rangeTensor _ (rangeBase _ (.letter (Sum.inr false))) (rangeBase _ (.letter (Sum.inr false))))
      (tensorOpened O.res hV hp (M.codeProj_outerHom d) pDL pDL (passesCarrier_tensor O.res hV hp _ _ pDL pDL) pDL pDL
        (passesCarrier_tensor O.res hV hp _ _ pDL pDL)) := by
  refine RangeActual.ofBase_tensor₂ ?_
  have h := (jointBase_cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots).wordHom
    (u := .tensor (.letter (Sum.inr false)) (.letter (Sum.inr false)))
    (v := .tensor (.letter (Sum.inr false)) (.letter (Sum.inr false))) (M.codeProj_outerHom d) (codeL_mem M xfer d)
  exact baseHom_mem_of_eq _ (jointMap_letters_letters M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL
    pAR pL1 pLv pAL pR1 pRv pDR (a := Sum.inr false) (b := Sum.inr false) (c := Sum.inr false) (d := Sum.inr false)
    (M.codeProj_outerHom d)).symm h

/-- **The opened conjugate code projection of the mirror shore is actual over the members opened by the slots before
the last two.** -/
theorem cellRangeActual_openedCodeR :
    RangeActual (actc)
      (rangeTensor _ (rangeBase _ (.letter (Sum.inr true))) (rangeBase _ (.letter (Sum.inr true))))
      (rangeTensor _ (rangeBase _ (.letter (Sum.inr true))) (rangeBase _ (.letter (Sum.inr true))))
      (tensorOpened O.res hV hp (M.rightCodeProj_hom d) pDR pDR (passesCarrier_tensor O.res hV hp _ _ pDR pDR) pDR pDR
        (passesCarrier_tensor O.res hV hp _ _ pDR pDR)) := by
  refine RangeActual.ofBase_tensor₂ ?_
  have h := (jointBase_cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots).wordHom
    (u := .tensor (.letter (Sum.inr true)) (.letter (Sum.inr true)))
    (v := .tensor (.letter (Sum.inr true)) (.letter (Sum.inr true))) (M.rightCodeProj_hom d) (codeR_mem M xfer d)
  exact baseHom_mem_of_eq _ (jointMap_letters_letters M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL
    pAR pL1 pLv pAL pR1 pRv pDR (a := Sum.inr true) (b := Sum.inr true) (c := Sum.inr true) (d := Sum.inr true)
    (M.rightCodeProj_hom d)).symm h

/-! ### The cuts of the code projections -/

/-- The code projection of the fine strand of each shore of the cell: `Q_K` of `D_L` at the left shore, its conjugate
for `D_R` at the mirror shore. -/
abbrev cellCodeMat : ∀ b : Bool,
    Matrix (cellLetter pair b × cellLetter pair b) (cellLetter pair b × cellLetter pair b) ℂ
  | false => (d.D false).commutantChannel
  | true => (d.D true).commutantChannel.map star

/-- **The cut of the code projection of each shore of the cell on the two letters of its probe** (Lemma 15.16), at the
position of the cell's slot. -/
abbrev cellCodeCut : ∀ b : Bool,
    ((Pre).toShores.sh b).S.X.DF.obj ⊗ ((Pre).toShores.sh b).S.X.DF.obj ⟶
      ((Pre).toShores.sh b).S.X.DF.obj ⊗ ((Pre).toShores.sh b).S.X.DF.obj
  | false => M.leftSide.cutPair O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1 pLv
      (M.outerFamily.sort_slotAt true r₀) (M.codeProj_outerHom d)
  | true => M.rightSide.cutPair O hV hp (M.outerFamily.slotAt O.sort false l₀) pDR pAL pR1 pRv
      (M.outerFamily.sort_slotAt false l₀) (M.rightCodeProj_hom d)

open scoped RNatCell.Notation.QC

/-- **The cut of the code projection passes the S-host of the probe of its shore** (`ShoreSide.shoreProbe_hostComm₂`:
the code projection is a carrier map of the pair passing the cables of the self-passage and of the host passage). -/
theorem cellCodeCut_host : ∀ b, ((Pre).toShores.sh b).S.X.HostComm₂ ((QC) b)
  | false => M.leftSide.shoreProbe_hostComm₂ O hV hp _ pDL pAR pL1 pLv _ (M.codeProj_outerHom d)
      (M.codeProj_cableRL d) (M.codeProj_cableS d)
  | true => M.rightSide.shoreProbe_hostComm₂ O hV hp _ pDR pAL pR1 pRv _ (M.rightCodeProj_hom d)
      (M.rightCodeProj_cableR d) (M.rightCodeProj_cableS d)

/-- The cut of a carrier map of the pair depends only on its matrix. -/
theorem pairCut_matrix_congr {σ' : Type} [Fintype σ'] [DecidableEq σ'] {F : CodeFamily σ'} {n : ℕ}
    {sort : Fin (n + 2) → σ'} {k : ℕ} (R : F.SlotResolution sort k) {r' : ℕ} {V' : Matrix (Fin k) (Fin r') ℂ}
    (hV' : CornerData R.refAlg V') (hp' : V' * V'ᴴ ∈ R.refAlg) {Y : Type} [Fintype Y] [DecidableEq Y]
    (Pc : F.Carrier Y) (pP : CPass R V' Pc) (pPP : CPass R V' (Pc.tensor Pc))
    {Dc : BimCat (cornerRefFrobenius hV')} (ι : Dc ⟶ FO R hV' hp' Pc pP) {A A' : Matrix (Y × Y) (Y × Y) ℂ}
    (e : A = A') (hA : CodeFamily.Carrier.Hom (Pc.tensor Pc) (Pc.tensor Pc) A)
    (hA' : CodeFamily.Carrier.Hom (Pc.tensor Pc) (Pc.tensor Pc) A') :
    pairCut R hV' hp' Pc pP pPP ι hA = pairCut R hV' hp' Pc pP pPP ι hA' := by
  subst e
  rfl

/-- The cut of the code projection is idempotent. -/
theorem cellCodeCut_idem : ∀ b, (QC) b ≫ (QC) b = (QC) b
  | false => (pairCut_comp O.res hV hp M.DL pDL (passesCarrier_tensor O.res hV hp _ _ pDL pDL) _ (hostc).kiso
      (hostc).krange (hostc).hpA (M.codeProj_outerHom d) (M.codeProj_outerHom d)).trans
      (pairCut_matrix_congr O.res hV hp M.DL pDL (passesCarrier_tensor O.res hV hp _ _ pDL pDL) _
        (d.D false).commutantChannel_idempotent.eq _ _)
  | true => (pairCut_comp O.res hV hp M.DR pDR (passesCarrier_tensor O.res hV hp _ _ pDR pDR) _ (hostR).kiso
      (hostR).krange (hostR).hpA (M.rightCodeProj_hom d) (M.rightCodeProj_hom d)).trans
      (pairCut_matrix_congr O.res hV hp M.DR pDR (passesCarrier_tensor O.res hV hp _ _ pDR pDR) _
        (d.codeProj_map_star_idem true).eq _ _)

/-- The cut of the code projection is self-adjoint. -/
theorem cellCodeCut_adjoint : ∀ b, BimCat.adj ((QC) b) = (QC) b
  | false => (adj_pairCut O.res hV hp M.DL pDL (passesCarrier_tensor O.res hV hp _ _ pDL pDL) _
      (M.codeProj_outerHom d)).trans
      (pairCut_matrix_congr O.res hV hp M.DL pDL (passesCarrier_tensor O.res hV hp _ _ pDL pDL) _
        (d.D false).commutantChannel_hermitian.eq _ _)
  | true => (adj_pairCut O.res hV hp M.DR pDR (passesCarrier_tensor O.res hV hp _ _ pDR pDR) _
      (M.rightCodeProj_hom d)).trans
      (pairCut_matrix_congr O.res hV hp M.DR pDR (passesCarrier_tensor O.res hV hp _ _ pDR pDR) _
        (d.codeProj_map_star_hermitian true).eq _ _)

/-! ### The code projections in the words of the cell -/

/-- The cut of the code projection read in the words of the cell. -/
abbrev cellCodeHm (b : Bool) :=
  ReadWords.hm (B := (Pre).toShores.read) (X := .tensor (.letter (.D b)) (.letter (.D b)))
    (Y := .tensor (.letter (.D b)) (.letter (.D b))) ((QC) b)

open scoped RNatCell.Notation.QH

attribute [local simp] InducedCategory.comp_hom InducedCategory.id_hom

/-- **The cut of the code projection is a supported actual map of the words of the cell** (`cutPair_actual` at the
opened code projection). -/
theorem cellCodeHm_actual : ∀ b, (QH) b ∈ (ChAct).actual
  | false => mem_rangeLetterAct_of_transport _
      ((cellLeftInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots r₀ hr₀
        hw).cutPair_actual (M.codeProj_outerHom d)
        (cellRangeActual_openedCodeL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d))
  | true => mem_rangeLetterAct_of_transport _
      ((cellRightInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
        hw).cutPair_actual (M.rightCodeProj_hom d)
        (cellRangeActual_openedCodeR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d))

/-- The code projection of a probe is idempotent. -/
theorem cellCodeHm_idem (b : Bool) : (QH) b ≫ (QH) b = (QH) b := by
  ext
  exact cellCodeCut_idem M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀ b

/-- The code projection of a probe is self-adjoint. -/
theorem cellCodeHm_adjoint (b : Bool) :
    (ReadWords.dagger (Pre).toShores.read (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))).adjoint ((QH) b) =
      (QH) b := by
  ext
  exact cellCodeCut_adjoint M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀ b

/-- The code projection of a probe commutes with the host. -/
theorem cellCodeHm_host (b : Bool) : ((Pre).toShores.liftProbe b).HostComm₂ ((QH) b) :=
  (Pre).toShores.hostComm₂_hm b (cellCodeCut_host M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀ b)

/-! ### The code projections on the square of the probe -/

/-- **The code projection of the probe of each shore at the cell, on the square `P (P 𝟙)`, in the words of the cell**:
the descent of the cut of the opened code projection. -/
abbrev cellCodeW (b : Bool) := FrobeniusPair.pairPower ((Sw) b).X ((QH) b)

open scoped RNatCell.Notation.CW

/-- The code projection on the word is actual. -/
theorem cellCodeW_actual (b : Bool) : (CW) b ∈ (ChAct).actual :=
  FrobeniusPair.pairPower_actual ((Sw) b).X (ChAct) ((Sw) b).c_actual ((Sw) b).ev_actual ((Sw) b).ι_actual
    (cellCodeHm_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw b)

/-- The code projection on the word is idempotent. -/
theorem cellCodeW_idem (b : Bool) : (CW) b ≫ (CW) b = (CW) b :=
  (FrobeniusPair.pairPower_comp ((Sw) b).X ((Sw) b).he
    (cellCodeHm_host M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀ b)
    (cellCodeHm_host M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀ b)).symm.trans
    (congrArg (FrobeniusPair.pairPower ((Sw) b).X)
      (cellCodeHm_idem M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀ b))

/-- The code projection on the word is self-adjoint. -/
theorem cellCodeW_adjoint (b : Bool) :
    (ReadWords.dagger (Pre).toShores.read (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))).adjoint ((CW) b) =
      (CW) b :=
  (FrobeniusPair.pairPower_adjoint ((Sw) b).X ((Sw) b).he
    (cellCodeHm_host M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀ b)).symm.trans
    (congrArg (FrobeniusPair.pairPower ((Sw) b).X)
      (cellCodeHm_adjoint M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀ b))

/-- **The code projection on the square of the probe passes the passages of the square through `W`**, cabled from the
chain. -/
theorem cellCodeW_chain (b : Bool) :
    ((CW) b ▷ (Pre).toShores.liftWire.W) ≫
        (((Sw) b).chainPassage.tensorLeft (((Sw) b).chainPassage.tensorLeft
          (Passage.ofUnit (Pre).toShores.liftWire.W))).map =
      (((Sw) b).chainPassage.tensorLeft (((Sw) b).chainPassage.tensorLeft
          (Passage.ofUnit (Pre).toShores.liftWire.W))).map ≫
        ((Pre).toShores.liftWire.W ◁ (CW) b) :=
  powerTwo_comm ((Sw) b).chainPassage
    (((Sw) b).pair_chain_comm (cellCodeHm_host M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀ b))

/-- **The code projection on the square of the probe passes the passages of the square through `Wᵛ`**, cabled from the
genuine mate of the chain. -/
theorem cellCodeW_mate (b : Bool) :
    ((CW) b ▷ (Pre).toShores.liftWire.Wd) ≫
        (((Sw) b).matePassage.tensorLeft (((Sw) b).matePassage.tensorLeft
          (Passage.ofUnit (Pre).toShores.liftWire.Wd))).map =
      (((Sw) b).matePassage.tensorLeft (((Sw) b).matePassage.tensorLeft
          (Passage.ofUnit (Pre).toShores.liftWire.Wd))).map ≫
        ((Pre).toShores.liftWire.Wd ◁ (CW) b) :=
  powerTwo_comm ((Sw) b).matePassage
    (((Sw) b).pair_mate_comm (cellCodeHm_host M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀ b))

/-! ### The code projections on the words with the projection letters -/

/-- **The code projection of the probe of each shore at the cell on the words with the projection
letters** (Lemma 15.17,
proof; Lemma 15.16), on the square of the probe of the side of the cell. -/
abbrev cellCodeProj : ∀ b : Bool, ((ExtC).side b).power 2 ⟶ ((ExtC).side b).power 2
  | false => ReadWords.inlHom (B' := PRC) ((CW) false)
  | true => ReadWords.inlHom (B' := PRC) ((CW) true)

open scoped RNatCell.Notation.CE

/-- **The code projection on the words with the projection letters is a supported actual map.** -/
theorem cellCodeProj_actual : ∀ b, (CE) b ∈ (EActC).actual
  | false => ReadWords.extAct_inl _ _ _ _ _ _
      (cellCodeW_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
        false)
  | true => ReadWords.extAct_inl _ _ _ _ _ _
      (cellCodeW_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
        true)

/-- **The code projection on the words with the projection letters is idempotent.** -/
theorem cellCodeProj_idem (b : Bool) : (CE) b ≫ (CE) b = (CE) b := by
  have e := (ReadWords.inlHom_comp (B' := PRC) _ _).symm.trans (congrArg (ReadWords.inlHom (B' := PRC))
    (cellCodeW_idem M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw b))
  cases b <;> exact e

/-- **The code projection on the words with the projection letters is self-adjoint.** -/
theorem cellCodeProj_adjoint (b : Bool) : (EDagC).adjoint ((CE) b) = (CE) b := by
  have e := (ReadWords.inlHom_adjoint (B' := PRC) _).symm.trans (congrArg (ReadWords.inlHom (B' := PRC))
    (cellCodeW_adjoint M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw b))
  cases b <;> exact e

/-- **The code projection on the square of the probe passes the passages of the square through `W` and `Wᵛ`**
(Lemma 15.17, proof: the maximal code projection passes the S-host and the seed cables). -/
theorem cellCodeProj_passes (b c : Bool) :
    ObjNatural (((ExtC).side b).powerPassage c 2) (((ExtC).side b).powerPassage c 2) ((CE) b) := by
  cases b <;> cases c
  · exact ReadWords.powerTwo_comm_inl (B' := PRC) ((Sw) false).chainPassage
      (cellCodeW_chain M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw false)
  · exact ReadWords.powerTwo_comm_inl (B' := PRC) ((Sw) false).matePassage
      (cellCodeW_mate M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw false)
  · exact ReadWords.powerTwo_comm_inl (B' := PRC) ((Sw) true).chainPassage
      (cellCodeW_chain M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw true)
  · exact ReadWords.powerTwo_comm_inl (B' := PRC) ((Sw) true).matePassage
      (cellCodeW_mate M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw true)

/-! ### The readings of the code projections -/

open scoped Notation.rlc RNatCell.Notation.Pc RNatCell.Notation.passc RNatCell.Notation.hsdc RNatCell.Notation.hsdR
  RNatCell.Notation.PadL RNatCell.Notation.PadR

/-- **The code projection of the left probe on the square of the probe is the descent of the cut of `Q_K`** on the two
letters of the probe, read through the right unitor of the second letter. -/
theorem cellCodeProj_false_eq :
    (CE) false =
      ((Pre).toShores.inlProbe false (PRC) ◁ (ρ_ ((Pre).toShores.inlProbe false (PRC))).hom) ≫
        (InducedCategory.homMk (((Pre).toShores.sh false).S.X.descend₂ (((Pre).toShores.sh false).S.X.letters₂
          (pairCut O.res hV hp M.DL pDL (passesCarrier_tensor O.res hV hp _ _ pDL pDL) (hostc).k
            (M.codeProj_outerHom d)))) :
          (Pre).toShores.inlProbe false (PRC) ⊗ (Pre).toShores.inlProbe false (PRC) ⟶
            (Pre).toShores.inlProbe false (PRC) ⊗ (Pre).toShores.inlProbe false (PRC)) ≫
        ((Pre).toShores.inlProbe false (PRC) ◁ (ρ_ ((Pre).toShores.inlProbe false (PRC))).inv) :=
  (Pre).toShores.inlHom_pairPower false _

/-- **The code projection of the left fine strand as a coordinate projection** of the padded coordinates of `P²`. -/
abbrev cellCodeΦL : (PadL).toPaddingData.Xo ⊗ ((PadL).toPaddingData.Xo ⊗ 𝟙_ SymPlGH.Evaluation.Frames.Coord) ⟶
    (PadL).toPaddingData.Xo ⊗ ((PadL).toPaddingData.Xo ⊗ 𝟙_ SymPlGH.Evaluation.Frames.Coord) :=
  rightUnitorConj (Coord.ofMat (X := (PadL).toPaddingData.Xo ⊗ (PadL).toPaddingData.Xo)
    (Y := (PadL).toPaddingData.Xo ⊗ (PadL).toPaddingData.Xo) (d.D false).commutantChannel)

/-- **Both presentations of `P²` read the code projection of the left probe as the code projection** (Lemma 15.16). -/
theorem cellCodeProj_reads_false :
    (Detectors.PaddingPresentations.power ((ExtC).side false) (PadL) 2).ReadsL ((CE) false)
      (cellCodeΦL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw) ∧
    (Detectors.PaddingPresentations.power ((ExtC).side false) (PadL) 2).ReadsR ((CE) false)
      (cellCodeΦL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw) := by
  have e := cellCodeProj_false_eq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw
  have hg := cellCodeCut_host M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀ false
  exact ⟨Detectors.PaddingPresentations.readsL_congr e
      (Detectors.PaddingPresentations.readsL_tensor_tensor_unit (PadL).left_cancel (PadL).right_cancel
        ((Pre).toShores.extPadding_tensor_readsL O.res hV hp (actc) (Fine.wordCar (Pc) (rlc (.D false)).base)
          ((passc) (rlc (.D false)).base) false (hostc).k (hostc).kiso (hostc).krange (hostc).hpA (hsdc) hg
          (pairCut_reads O.res hV hp M.DL pDL (passesCarrier_tensor O.res hV hp _ _ pDL pDL) _ (hostc).kiso
            (hostc).krange (hostc).hpA _))),
    Detectors.PaddingPresentations.readsR_congr e
      (Detectors.PaddingPresentations.readsR_tensor_tensor_unit (PadL).left_cancel (PadL).right_cancel
        ((Pre).toShores.extPadding_tensor_readsR O.res hV hp (actc) (Fine.wordCar (Pc) (rlc (.D false)).base)
          ((passc) (rlc (.D false)).base) false (hostc).k (hostc).kiso (hostc).krange (hostc).hpA (hsdc) hg
          (pairCut_readsR O.res hV hp M.DL pDL (passesCarrier_tensor O.res hV hp _ _ pDL pDL) _ (hostc).kiso
            (hostc).krange (hostc).hpA _)))⟩

/-- **The code projection of the mirror probe on the square of the probe is the descent of the cut of its conjugate
`Q_K`**, read through the right unitor of the second letter. -/
theorem cellCodeProj_true_eq :
    (CE) true =
      ((Pre).toShores.inlProbe true (PRC) ◁ (ρ_ ((Pre).toShores.inlProbe true (PRC))).hom) ≫
        (InducedCategory.homMk (((Pre).toShores.sh true).S.X.descend₂ (((Pre).toShores.sh true).S.X.letters₂
          (pairCut O.res hV hp M.DR pDR (passesCarrier_tensor O.res hV hp _ _ pDR pDR) (hostR).k
            (M.rightCodeProj_hom d)))) :
          (Pre).toShores.inlProbe true (PRC) ⊗ (Pre).toShores.inlProbe true (PRC) ⟶
            (Pre).toShores.inlProbe true (PRC) ⊗ (Pre).toShores.inlProbe true (PRC)) ≫
        ((Pre).toShores.inlProbe true (PRC) ◁ (ρ_ ((Pre).toShores.inlProbe true (PRC))).inv) :=
  (Pre).toShores.inlHom_pairPower true _

/-- **The conjugate code projection of the mirror fine strand as a coordinate projection** of the padded coordinates
of `P²`. -/
abbrev cellCodeΦR : (PadR).toPaddingData.Xo ⊗ ((PadR).toPaddingData.Xo ⊗ 𝟙_ SymPlGH.Evaluation.Frames.Coord) ⟶
    (PadR).toPaddingData.Xo ⊗ ((PadR).toPaddingData.Xo ⊗ 𝟙_ SymPlGH.Evaluation.Frames.Coord) :=
  rightUnitorConj (Coord.ofMat (X := (PadR).toPaddingData.Xo ⊗ (PadR).toPaddingData.Xo)
    (Y := (PadR).toPaddingData.Xo ⊗ (PadR).toPaddingData.Xo) ((d.D true).commutantChannel.map star))

/-- **Both presentations of `P²` read the code projection of the mirror probe as the conjugate code projection**
(Lemma 15.16). -/
theorem cellCodeProj_reads_true :
    (Detectors.PaddingPresentations.power ((ExtC).side true) (PadR) 2).ReadsL ((CE) true)
      (cellCodeΦR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw) ∧
    (Detectors.PaddingPresentations.power ((ExtC).side true) (PadR) 2).ReadsR ((CE) true)
      (cellCodeΦR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw) := by
  have e := cellCodeProj_true_eq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw
  have hg := cellCodeCut_host M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀ true
  exact ⟨Detectors.PaddingPresentations.readsL_congr e
      (Detectors.PaddingPresentations.readsL_tensor_tensor_unit (PadR).left_cancel (PadR).right_cancel
        ((Pre).toShores.extPadding_tensor_readsL O.res hV hp (actc) (Fine.wordCar (Pc) (rlc (.D true)).base)
          ((passc) (rlc (.D true)).base) true (hostR).k (hostR).kiso (hostR).krange (hostR).hpA (hsdR) hg
          (pairCut_reads O.res hV hp M.DR pDR (passesCarrier_tensor O.res hV hp _ _ pDR pDR) _ (hostR).kiso
            (hostR).krange (hostR).hpA _))),
    Detectors.PaddingPresentations.readsR_congr e
      (Detectors.PaddingPresentations.readsR_tensor_tensor_unit (PadR).left_cancel (PadR).right_cancel
        ((Pre).toShores.extPadding_tensor_readsR O.res hV hp (actc) (Fine.wordCar (Pc) (rlc (.D true)).base)
          ((passc) (rlc (.D true)).base) true (hostR).k (hostR).kiso (hostR).krange (hostR).hpA (hsdR) hg
          (pairCut_readsR O.res hV hp M.DR pDR (passesCarrier_tensor O.res hV hp _ _ pDR pDR) _ (hostR).kiso
            (hostR).krange (hostR).hpA _)))⟩

end SymPlGH.Evaluation.Odd.Record
