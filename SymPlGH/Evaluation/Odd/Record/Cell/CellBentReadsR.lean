module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentReads
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The vacuum reads of the bent densities at the mirror shore of the cell (Lemma 15.16, Steps 1–3)

Lemma 15.16, at the
ordinary passages of the padding of the mirror shore at an outer opening whose last two slots carry the cell (the same
construction on the other shore).

* `cell_D_rangeR`: the range projection of the letter `D` of the mirror shore on its base word is the left action of
  the seed position;
* `cell_padPass_carrierBlocksR`: the restricted full-frame padded passage `c^A` of the mirror shore has checkerboard
  block projections, through a carrier read as a range;
* `cellCarrierPassR`, `cellCarrierPassR_blocks`, `cellCarrierChartR`, `cellCarrierChartR_iso`, `cell_carrier_wire_r`,
  `cellCarrierPassR_mem`: the facts of `cellCarrierPass` at the mirror shore;
* `CellWordR`, `cellPaddingR`, `CellWordR.cA`, `CellWordR.cA_blocks`, `CellWordR.cA_reduces`, `CellWordR.cA_mem`,
  `CellWordR.rangeWire`, `CellWordR.compress_mem`, `CellWordR.compress_reads`, `CellWordR.bentReads`: the words of the
  cell for the padded passages of the mirror shore and the facts of `CellWord` for them (`cellCarrierPassR` at the
  range of the word);
* `cell_vacuumReadsR`: **the vacuum reads of the bent densities at the padding of the mirror shore**, on the vacuum
  range `P_0 D_R` of the fine strand `D_R`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open SymPlGH.TwoSorted.MarkedRectangularOperator (orderedProductChart)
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
  (h_vv : V * Vᴴ = 1)

open scoped Notation.Shc Notation.rlc Notation.actc RNatCell.Notation.chainc RNatCell.Notation.Yc RNatCell.Notation.Pc
  RNatCell.Notation.passc RNatCell.Notation.Bc_2 RNatCell.Notation.hostR RNatCell.Notation.hsdR RNatCell.Notation.hacR
  RNatCell.Notation.hunitR RNatCell.Notation.Lc RNatCell.Notation.Fdc RNatCell.Notation.hmemc

/-- **The cut probe of the mirror shore at the cell is the cut of `calA = F(D_R)` by the position** (Lemma 15.16):
the range projection of the letter `D` of the mirror shore on its base word is the left action of the seed position. -/
theorem cell_D_rangeR :
    BimCat.bimMonoidalDagger.adjoint (rlc (.D true)).j ≫ (rlc (.D true)).j =
      unitLeft ((Shc).sh true).S.G.p
        (Words.real (jointRead M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1
          pRv pDR) (rlc (.D true)).base) := by
  change BimCat.bimMonoidalDagger.adjoint ((hostR).k ≫ 𝟙 _) ≫ ((hostR).k ≫ 𝟙 _) = _
  rw [Category.comp_id]
  exact (hostR).krange

open scoped RNatCell.Notation.hkR

include h_vv in
/-- **The checkerboard block projections of the padded passage of the mirror shore at the cell**
(Lemmas 13.4 and 15.16): the mirror of `cell_padPass_carrierBlocks`, with the COPY and the column of
ones of `D_R`, for a carrier
`T` read as a range. -/
theorem cell_padPass_carrierBlocksR {T : BimCat (cornerRefFrobenius hV)} (rT : ReadWords.RangeLetterData (actc) T)
    (Fm : (Shc).read (.P true) ⊗ T ⟶ T ⊗ (Shc).read (.P true))
    (hr' : RangeActual (actc) (rangeTensor _ (rlc (.P true)) rT) (rangeTensor _ rT (rlc (.P true))) Fm)
    (ur : Fm ≫ BimCat.bimMonoidalDagger.adjoint Fm = 𝟙 _ ∧ BimCat.bimMonoidalDagger.adjoint Fm ≫ Fm = 𝟙 _)
    (hmulF : MoritaDict.Rel (MoritaDict.tens Fm Fm) Fm ((Shc).sh true).S.X.mulP ((Shc).sh true).S.X.mulP)
    (hunitF : MoritaDict.Rel (MoritaDict.unitDict T) Fm ((Shc).sh true).S.X.unitP ((Shc).sh true).S.X.unitP)
    {K : Type} [Fintype K] [DecidableEq K]
    {ι : Matrix (S.outer.Tup O.sort × Fine.wordTy Yc (rangeTensor _ (rangeTensor _ (rlc (.M true)) rT)
      (rlc (.Md true))).base) K ℂ}
    (iso : ιᴴ * ι = 1)
    (range : ι * ιᴴ = padRangeMember (Bc) (rangeTensor _ (rangeTensor _ (rlc (.M true)) rT) (rlc (.Md true)))) :
    CheckerboardBlockProjections
      (Fine.rangePass (S.outer.framePassage (Fine.wordCar Pc (rlc (.D true)).base) O.sort)
        (padPassMember (Bc) (rangeTensor _ (rangeTensor _ (rlc (.M true)) rT) (rlc (.Md true))) (rlc (.D true))
          (Chains.padPass BimCat.bimMonoidalDagger ((Shc).sh true).S.X.chiL
            (Chains.evMate (A := ((Shc).sh true).S.A) ((Shc).sh true).S.X.chiL) Fm)) ι) := by
  have hg := Carrier.hom_copy_of_carrierMagic M.DR M.DR_magic
  have hη := hom_onesCol M.DR M.DR_rowUnit
  have e : (hostR).cA.mul =
      jointMap M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
        (u := .tensor (.letter (Sum.inr true)) (.letter (Sum.inr true))) (v := .letter (Sum.inr true)) hg :=
    (letterMul_eq O.res M.DR coordinateCopy_specialDaggerFrobenius hV hp hg hη pDR
      (passesCarrier_tensor O.res hV hp _ _ pDR pDR)).trans
      (jointMap_letters_letter M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1
        pRv pDR (a := Sum.inr true) (b := Sum.inr true) (c := Sum.inr true) hg).symm
  have eu : (hostR).cA.unit =
      jointMap M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
        (u := .empty) (v := .letter (Sum.inr true)) hη :=
    (letterUnit_eq O.res M.DR coordinateCopy_specialDaggerFrobenius hV hp hg hη pDR
      (passesCarrier_unitC O.res hV hp)).trans
      (jointMap_empty_letter M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1
        pRv pDR (c := Sum.inr true) hη).symm
  have hjμ := (jointBase_cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
    roots).wordHom (u := .tensor (.letter (Sum.inr true)) (.letter (Sum.inr true)))
    (v := .letter (Sum.inr true)) hg (rightFineCopy_mem M xfer conj keep)
  have hjη := (jointBase_cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
    roots).wordHom (u := .empty) (v := .letter (Sum.inr true)) hη (rightFineUnit_mem M roots)
  have hj : (rlc (.D true)).j = (hostR).k := Category.comp_id _
  have sq := ShoreHost.corner_squares_of_eq (hostR) hj
  exact (Shc).chainPadding_rangeBlocks (rlc) true (hacR) (hunitR) (hsdR) rT Fm hr' ur hmulF hunitF (hkR)
    (hostR).hpA (cell_slotCount_le O) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv (hostR).cA.mul sq.1 sq.2.1
    (baseHom_mem_of_eq _ e hjμ)
    (fullMember_wordHom (P := Pc) (u := .tensor (.letter (Sum.inr true)) (.letter (Sum.inr true)))
      (v := .letter (Sum.inr true)) (cell_slotCount_le O) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv hg e
      (baseHom_mem_of_eq _ e hjμ))
    M.DR_magic (hostR).cA.unit sq.2.2 (baseHom_mem_of_eq _ eu hjη)
    (fullMember_wordHom (P := Pc) (u := .empty) (v := .letter (Sum.inr true)) (cell_slotCount_le O)
      (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv hη eu (baseHom_mem_of_eq _ eu hjη))
    M.DR_rowUnit iso range

/-! ### Carriers read as ranges at the mirror shore -/

section Carrier

variable {T : BimCat (cornerRefFrobenius hV)} (rT : ReadWords.RangeLetterData (actc) T)
  (F : (Shc).read (.P true) ⊗ T ⟶ T ⊗ (Shc).read (.P true))
  (hF : RangeActual (actc) (rangeTensor _ (rlc (.P true)) rT) (rangeTensor _ rT (rlc (.P true))) F)
  (ur : F ≫ BimCat.bimMonoidalDagger.adjoint F = 𝟙 _ ∧ BimCat.bimMonoidalDagger.adjoint F ≫ F = 𝟙 _)
  {K : Type} [Fintype K] [DecidableEq K]
  {ι : Matrix (S.outer.Tup O.sort × Fine.wordTy Yc (rangeTensor _ (rangeTensor _ (rlc (.M true)) rT)
    (rlc (.Md true))).base) K ℂ}
  (iso : ιᴴ * ι = 1)
  (range : ι * ιᴴ = padRangeMember (Bc) (rangeTensor _ (rangeTensor _ (rlc (.M true)) rT) (rlc (.Md true))))

/-- The range of the padded carrier `M T Mᵛ` at the mirror shore. -/
abbrev cellCarrierRangeR :=
  rangeTensor (actc) (rangeTensor (actc) (rlc (.M true)) rT) (rlc (.Md true))

include h_vv in
/-- **The restricted full-frame padded passage `c^A` of a passage through a carrier** at the mirror shore of the cell,
as a passage of coordinate spaces. -/
abbrev cellCarrierPassR : SymPlGH.Evaluation.Odd.Structure.Passage Coord.dagger
    (⟨Fine.wordTy Yc (rlc (.D true)).base⟩ : SymPlGH.Evaluation.Frames.Coord)
    (⟨K⟩ : SymPlGH.Evaluation.Frames.Coord) :=
  Detectors.matPassage (Fine.rangePass (S.outer.framePassage (Fine.wordCar Pc (rlc (.D true)).base) O.sort)
      (padPassMember (Bc) (cellCarrierRangeR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
        hl₀ r₀ hr₀ hw rT) (rlc (.D true))
        (Chains.padPass BimCat.bimMonoidalDagger ((Shc).sh true).S.X.chiL
          (Chains.evMate (A := ((Shc).sh true).S.A) ((Shc).sh true).S.X.chiL) F)) ι)
    (padPass_restrict_unitary _ _ ((Shc).rangeActual_padPass (rlc) true (hacR) (hunitR) rT hF)
      (cell_slotCount_le O) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv ((Shc).padPass_unitary true (hsdR) ur)
      ((Shc).padRange_left (rlc) true (hkR) (hostR).hpA rT) ((Shc).padRange_right (rlc) true (hkR) (hsdR) rT)
      iso range)

/-- **The passage `c^A` through a carrier has checkerboard block projections** (Lemma 13.4), for a passage natural
for the product and the unit of the probe. -/
theorem cellCarrierPassR_blocks
    (hmul : MoritaDict.Rel (MoritaDict.tens F F) F ((Shc).sh true).S.X.mulP ((Shc).sh true).S.X.mulP)
    (hunit : MoritaDict.Rel (MoritaDict.unitDict T) F ((Shc).sh true).S.X.unitP ((Shc).sh true).S.X.unitP) :
    CheckerboardBlockProjections (Coord.mat (cellCarrierPassR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
      conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv rT F hF ur iso range).map) :=
  cell_padPass_carrierBlocksR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    h_vv rT F hF ur hmul hunit iso range

/-- The range chart `J ι` of a carrier at the mirror shore. -/
abbrev cellCarrierChartR :=
  (Fdc).fullChart O.sort (cellCarrierRangeR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
    hl₀ r₀ hr₀ hw rT).base * ι

include iso in
/-- The carrier chart of the cell at the mirror shore is an isometry. -/
theorem cellCarrierChartR_iso :
    (cellCarrierChartR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw rT
      (ι := ι))ᴴ *
      cellCarrierChartR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw rT
        (ι := ι) = 1 :=
  rangeChart_isometry (Fd := Fdc) (cellCarrierRangeR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
    roots l₀ hl₀ r₀ hr₀ hw rT) iso

variable (lxfer : LocalToFine D period M.X hl hr)

include lxfer h_vv iso range in
/-- **The identity of the range of `E_T` is a member of the fine palette at the range chart.** -/
theorem cell_carrier_wire_r [Nonempty K] :
    (1 : Matrix K K ℂ) ∈ M.X.palette.currentCodeMapBank
      ((Fdc).fullShores O.sort (cellCarrierRangeR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
        roots l₀ hl₀ r₀ hr₀ hw rT).base)
      ((Fdc).fullShores O.sort (cellCarrierRangeR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
        roots l₀ hl₀ r₀ hr₀ hw rT).base)
      (fun i => liftCurrent (Lc) hl hr ((Fdc).fullCurrents O.sort (cellCarrierRangeR M xfer O hV hp pDL pAR pL1 pLv pAL
        pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw rT).base i))
      (fun i => liftCurrent (Lc) hl hr ((Fdc).fullCurrents O.sort (cellCarrierRangeR M xfer O hV hp pDL pAR pL1 pLv pAL
        pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw rT).base i))
      (cellCarrierChartR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw rT
        (ι := ι))
      (cellCarrierChartR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw rT
        (ι := ι)) :=
  lxfer.mem_lift (rangeChart_wire (Fd := Fdc) hmemc (cell_slotCount_le O) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv
    (cellCarrierRangeR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw rT) iso
    range)

variable (d : FineCodeData M.X S.charts.right S.charts.left)

set_option maxHeartbeats 400000 in
include lxfer in
/-- **The passage `c^A` through a carrier is a scaled member of the fine palette** from the strand `D_R` followed by
the range of `E_T` to the range followed by the strand, at the lifted currents and the range chart. -/
theorem cellCarrierPassR_mem [Nonempty K] :
    Coord.mat (cellCarrierPassR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
        h_vv rT F hF ur iso range).map ∈
      M.X.palette.ScaledMem
        (Fin.append (fun _ : Fin 1 => d.F.shore true) ((Fdc).fullShores O.sort (cellCarrierRangeR M xfer O hV hp pDL pAR
          pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw rT).base))
        (Fin.append ((Fdc).fullShores O.sort (cellCarrierRangeR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
          conj keep roots l₀ hl₀ r₀ hr₀ hw rT).base) (fun _ : Fin 1 => d.F.shore true))
        (Fin.append 0 (fun i => liftCurrent (Lc) hl hr ((Fdc).fullCurrents O.sort (cellCarrierRangeR M xfer O hV hp pDL
          pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw rT).base i)))
        (Fin.append (fun i => liftCurrent (Lc) hl hr ((Fdc).fullCurrents O.sort (cellCarrierRangeR M xfer O hV hp pDL
          pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw rT).base i)) 0)
        (orderedProductChart (d.F.chart true) (cellCarrierChartR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
          conj keep roots l₀ hl₀ r₀ hr₀ hw rT (ι := ι)))
        (orderedProductChart (cellCarrierChartR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
          l₀ hl₀ r₀ hr₀ hw rT (ι := ι)) (d.F.chart true)) := by
  have hL := rangePass_padPassMember_scaledMem (Fd := Fdc) hmemc (cell_slotCount_le O)
    (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv (cellCarrierRangeR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
      conj keep roots l₀ hl₀ r₀ hr₀ hw rT) (rlc (.D true)) (fun h => local_adjoint C conj keep h)
    (fun a s => ResiduePalette.scaledMem_of_mem (baseFrameData_slotPasses (shoreCharged M (mirrorR1 M) (mirrorRv M))
      (shoreFine M xfer (rightFine M xfer)) xfer C positive conj keep roots a s)) _
    ((Shc).rangeActual_padPass (rlc) true (hacR) (hunitR) rT hF) iso range
  have hX := lxfer.scaledMem_lift hL
  have probe : (fun i => liftCurrent (Lc) hl hr ((Fdc).palCurrents (rlc (.D true)).base i)) = 0 := by
    funext i
    show liftCurrent (Lc) hl hr (currents (rightHostAR M).word i) = 0
    rw [rightHostAR_currents M]
    exact liftCurrent_zero _ _ _
  rw [liftCurrent_append (Lc) hl hr ((Fdc).palCurrents (rlc (.D true)).base)
      ((Fdc).fullCurrents O.sort (cellCarrierRangeR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
        roots l₀ hl₀ r₀ hr₀ hw rT).base),
    liftCurrent_append (Lc) hl hr ((Fdc).fullCurrents O.sort (cellCarrierRangeR M xfer O hV hp pDL pAR pL1 pLv pAL pR1
        pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw rT).base)
      ((Fdc).palCurrents (rlc (.D true)).base), probe] at hX
  rw [show d.F.shore true = true from congrFun d.shore true, d.chartR]
  exact hX

end Carrier

/-- **A word of the cell for the padded passages of the mirror shore** (Lemma 15.16): a word with an actual unitary
passage of the descended probe of the mirror shore through it, natural for the product and the unit of the probe, and
an isometry `ι` onto the range of the member `E_T` of the range projection of the padded word `M T Mᵛ`. -/
structure CellWordR where
  /-- The word. -/
  A : ReadWords.Words (Shc).read
  /-- The passage of the descended probe through the word. -/
  cP : Passage (ReadWords.dagger (Shc).read BimCat.bimMonoidalDagger) (Word.letter (.P true)) A
  actual : cP.map ∈ (chainc).actual
  ur : cP.map.hom ≫ BimCat.bimMonoidalDagger.adjoint cP.map.hom = 𝟙 _ ∧
    BimCat.bimMonoidalDagger.adjoint cP.map.hom ≫ cP.map.hom = 𝟙 _
  hmul : MoritaDict.Rel (MoritaDict.tens cP.map.hom cP.map.hom) cP.map.hom ((Shc).sh true).S.X.mulP
    ((Shc).sh true).S.X.mulP
  hunit : MoritaDict.Rel (MoritaDict.unitDict (Words.real (Shc).read A)) cP.map.hom ((Shc).sh true).S.X.unitP
    ((Shc).sh true).S.X.unitP
  /-- The range of `E_T`. -/
  K : Type
  [fin : Fintype K]
  [dec : DecidableEq K]
  ι : Matrix (S.outer.Tup O.sort × Fine.wordTy Yc (rangeTensor _ (rangeTensor _ (rlc (.M true))
    (wordRange (Shc).read (rlc) A)) (rlc (.Md true))).base) K ℂ
  iso : ιᴴ * ι = 1
  range : ι * ιᴴ = padRangeMember (Bc) (rangeTensor _ (rangeTensor _ (rlc (.M true)) (wordRange (Shc).read (rlc) A))
    (rlc (.Md true)))

local notation "CWR" =>
  CellWordR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw

/-- The coordinates of a mirror cell word are finite. -/
instance CellWordR.instFintypeK (W : CWR) : Fintype W.K := W.fin

/-- The coordinates of a mirror cell word have decidable equality. -/
instance CellWordR.instDecidableEqK (W : CWR) : DecidableEq W.K := W.dec

/-- **The padding of the mirror shore at the cell** (Lemma 15.16): the descended probe of the
mirror shore presented through the cut `k` of its shore host. -/
abbrev cellPaddingR :=
  (Shc).chainPadding O.res hV hp (Fine.wordCar Pc (rlc (.D true)).base) (passc (rlc (.D true)).base) true
    (hostR).k (hostR).kiso (hostR).krange (hostR).hpA (hsdR)

namespace CellWordR

variable {M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw}

/-- The range of the padded word `M T Mᵛ` of a cell word of the mirror shore. -/
abbrev padRange (W : CWR) :=
  rangeTensor (actc) (rangeTensor (actc) (rlc (.M true)) (wordRange (Shc).read (rlc) W.A)) (rlc (.Md true))

/-- The passage of a cell word of the mirror shore is range-actual between the ranges of its words. -/
theorem rangeActual_cP (W : CWR) :
    RangeActual (actc) (rangeTensor _ (rlc (.P true)) (wordRange (Shc).read (rlc) W.A))
      (rangeTensor _ (wordRange (Shc).read (rlc) W.A) (rlc (.P true))) W.cP.map.hom :=
  rangeActual_of_rangeLetterAct W.actual

/-- **The restricted full-frame padded passage `c^A` of a cell word of the mirror shore**, as a passage of coordinate
spaces. -/
def cA (W : CWR) : SymPlGH.Evaluation.Odd.Structure.Passage Coord.dagger
    (⟨Fine.wordTy Yc (rlc (.D true)).base⟩ : SymPlGH.Evaluation.Frames.Coord)
    (⟨W.K⟩ : SymPlGH.Evaluation.Frames.Coord) :=
  cellCarrierPassR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
    (wordRange (Shc).read (rlc) W.A) W.cP.map.hom W.rangeActual_cP W.ur W.iso W.range

/-- **The passage `c^A` of a cell word of the mirror shore has checkerboard block projections.** -/
theorem cA_blocks (W : CWR) : CheckerboardBlockProjections (Coord.mat (W.cA h_vv).map) :=
  cellCarrierPassR_blocks M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
    (wordRange (Shc).read (rlc) W.A) W.cP.map.hom W.rangeActual_cP W.ur W.iso W.range W.hmul W.hunit

/-- **The ordinary passage of a cell word of the mirror shore is the reduction of `c^A`** along the adjoint of
`J_T = ιᴴ J`. -/
theorem cA_reduces (W : CWR) :
    Detectors.CarrierReduces
      ((cellPaddingR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
        hw).toPaddingData.ordinaryPassage W.cP).map (W.cA h_vv).map
      (Coord.dagger.adjoint (Coord.ofMat (W.ιᴴ * rangeFrame W.padRange))) :=
  (Shc).chainPadding_reduces (rlc) true (hacR) (hunitR) (hsdR) (wordRange (Shc).read (rlc) W.A) W.cP W.rangeActual_cP
    (hostR).k
    (by
      change (((hostR).k ≫ 𝟙 _) ≫ 𝟙 _) = _
      rw [Category.comp_id, Category.comp_id])
    (hostR).kiso (hostR).krange (hostR).hpA (hkR) (hostR).hpA (cell_slotCount_le O)
    (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv W.ur W.iso W.range

/-- The word of the frame beside the padded word of a cell word of the mirror shore. -/
abbrev xW (W : CWR) := (Fdc).fullShores O.sort W.padRange.base

/-- The lifted currents of the frame beside the padded word of a cell word of the mirror shore. -/
abbrev cW (W : CWR) := fun i => liftCurrent (Lc) hl hr ((Fdc).fullCurrents O.sort W.padRange.base i)

/-- The range chart `J ι` of a cell word of the mirror shore. -/
abbrev HW (W : CWR) := (Fdc).fullChart O.sort W.padRange.base * W.ι

/-- The chart of a mirror cell word is an isometry. -/
theorem HW_iso (W : CWR) : (HW W)ᴴ * HW W = 1 :=
  rangeChart_isometry (Fd := Fdc) W.padRange W.iso

variable (lxfer : LocalToFine D period M.X hl hr)

include lxfer h_vv in
/-- **The identity of the range of `E_T` is a member of the fine palette at the range chart.** -/
theorem rangeWire (W : CWR) [Nonempty W.K] :
    (1 : Matrix W.K W.K ℂ) ∈ M.X.palette.currentCodeMapBank (xW W) (xW W) (cW W) (cW W) (HW W) (HW W) :=
  cell_carrier_wire_r M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
    (wordRange (Shc).read (rlc) W.A) W.iso W.range lxfer

variable (d : FineCodeData M.X S.charts.right S.charts.left)

include lxfer in
/-- **The passage `c^A` of a cell word of the mirror shore is a scaled member of the fine palette** from the strand
`D_R` followed by the range of `E_T` to the range followed by the strand, at the lifted currents and the range
chart. -/
theorem cA_mem (W : CWR) [Nonempty W.K] :
    Coord.mat (W.cA h_vv).map ∈ M.X.palette.ScaledMem (Fin.append (fun _ : Fin 1 => d.F.shore true) (xW W))
      (Fin.append (xW W) (fun _ : Fin 1 => d.F.shore true)) (Fin.append 0 (cW W)) (Fin.append (cW W) 0)
      (orderedProductChart (d.F.chart true) (HW W)) (orderedProductChart (HW W) (d.F.chart true)) :=
  cellCarrierPassR_mem M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
    (wordRange (Shc).read (rlc) W.A) W.cP.map.hom W.rangeActual_cP W.ur W.iso W.range lxfer d

/-- The padded map `M f Mᵛ` of a map of cell words of the mirror shore, in the opened coordinates. -/
abbrev padHom {W W' : CWR} (f : W.A ⟶ W'.A) :=
  ((Shc).read (.M true) ◁ f.hom) ▷ (Shc).read (.Md true)

/-- **The padded map of a supported actual map is range-actual between the padded ranges.** -/
theorem rangeActual_padHom {W W' : CWR} {f : W.A ⟶ W'.A} (hf : f ∈ (chainc).actual) :
    RangeActual (actc) W.padRange W'.padRange (padHom f) :=
  RangeActual.whiskerRight (RangeActual.whiskerLeft (rlc (.M true)) (rangeActual_of_rangeLetterAct hf))
    (rlc (.Md true))

include lxfer h_vv in
/-- **The compression `ι'ᴴ G ι` of the full member of the padded map of a supported actual map is a scaled member of
the fine palette** between the range charts, at the lifted currents. -/
theorem compress_mem (W W' : CWR) [Nonempty W.K] [Nonempty W'.K] {f : W.A ⟶ W'.A} (hf : f ∈ (chainc).actual) :
    W'.ιᴴ * rangeMapMember W.padRange W'.padRange (padHom f) * W.ι ∈
      M.X.palette.ScaledMem (xW W) (xW W') (cW W) (cW W') (HW W) (HW W') :=
  lxfer.scaledMem_lift (compress_rangeMapMember_scaledMem (Fd := Fdc) hmemc (cell_slotCount_le O)
    (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv W.padRange W'.padRange (rangeActual_padHom hf) W.iso W'.iso W.range
    W'.range)

end CellWordR

variable (lxfer : LocalToFine D period M.X hl hr) (d : FineCodeData M.X S.charts.right S.charts.left)

end SymPlGH.Evaluation.Odd.Record
