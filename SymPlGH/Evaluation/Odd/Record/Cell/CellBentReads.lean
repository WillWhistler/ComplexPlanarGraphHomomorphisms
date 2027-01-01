module

public import SymPlGH.Evaluation.Odd.Record.PaddedFrameMembers
public import SymPlGH.Evaluation.Odd.Record.Bent.BentVacuum
public import SymPlGH.Evaluation.Odd.Record.CurrentLift
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The vacuum reads of the bent densities at the left shore of the cell (Lemma 15.16, Steps 1–3)

Lemma 15.16, at the ordinary passages of the padding of the left
shore at an outer opening whose last two slots carry the cell; Section 15.

* `wordRange`, `rangeActual_of_rangeLetterAct`: the range of a word in range letters, and the transport of a supported
  actual map between the ranges of its words;
* `PaddingPresentations.vacuumReads_of_frame`: **the vacuum reads from larger carriers**: from reductions of the
  ordinary passages to passages `Aᵢ` along `Jᵢ^*`, matrices `G` reading the maps through the `Jᵢ`, and the literal
  passage of the bent densities of the `G` through the bent passages of the `Aᵢ`;
* `CellWord`, `cellPadding`: a word of the cell with an actual unitary passage of the descended probe of the left shore
  through it, natural for the product and the unit of the probe, and an isometry onto the range of `E_T`; the padding
  of the left shore at the cut of the shore host;
* `cellCarrierPass`, `cellCarrierPass_blocks`, `cellCarrierChart`, `cellCarrierChart_iso`, `cell_carrier_wire`,
  `cellCarrierPass_mem`: for a carrier `T` read as a range (a word of the cell, or the range of an actual orthogonal
  projection, Lemma 15.16), a range-actual unitary passage `F` of the descended probe through it and
  an isometry `ι` onto
  the range of `E_T`: the restricted full-frame padded passage `c^A` of `F`, with checkerboard block projections
  (Lemma 13.4) when `F` is natural for the product and the unit of the probe; the range chart `J ι` and the membership
  of the identity of the range in the fine palette; **`c^A` is a scaled member of the fine palette at the range
  chart**;
* `CellWord.cA`, `CellWord.cA_blocks`, `CellWord.cA_reduces`: the restricted full-frame padded passage `c^A` of the
  word (`cellCarrierPass` at the range of the word), with checkerboard block projections, of which the ordinary
  passage is the reduction;
* `CellWord.cA_mem`, `CellWord.rangeWire`, `CellWord.compress_mem`: the memberships in the fine palette at the lifted
  currents; `CellWord.compress_reads`: the compressed member `G` reads the padded map `f⁺` through the restricted frame
  coordinates; `CellWord.bentReads`: the bent passage of two cell words passes the density of the bent state of `G`
  literally on the vacuum range;
* `cell_vacuumReads`: **the vacuum reads of the bent densities at the padding of the left shore**, on the vacuum range
  `P_0 D_L` of the fine strand, for every family of words of the cell and the supported actual maps between them.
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

section WordRange

universe u v

variable {Cc : Type u} [Category.{v} Cc] [MonoidalCategory Cc] [Preadditive Cc] [Linear ℂ Cc]
  [MonoidalPreadditive Cc] [MonoidalLinear ℂ Cc] {d : MonoidalDagger Cc} {L₀ : Type} {read₀ : L₀ → Cc}
  {act₀ : ActualClass (ReadWords.dagger read₀ d)} {Lx : Type} (B : Lx → Cc)
  (rl : ∀ a, ReadWords.RangeLetterData act₀ (B a))

/-- **The range of a word in range letters**: the tensor product of the isometries of its letters. -/
def wordRange (w : Word Lx) : ReadWords.RangeLetterData act₀ (Words.real B w) where
  base := ReadWords.baseWord (fun a => (rl a).base) w
  j := ReadWords.liftJ B (fun a => (rl a).base) (fun a => (rl a).j) w
  iso := ReadWords.liftJ_iso (fun a => (rl a).iso) w
  proj := ReadWords.liftJ_proj act₀ (fun a => (rl a).proj) w

variable {B rl}

/-- **A supported actual map is range-actual between the ranges of its words.** -/
theorem rangeActual_of_rangeLetterAct {w w' : Word Lx} {f : @Quiver.Hom (ReadWords.Words B) _ w w'}
    (h : f ∈ (ReadWords.rangeLetterAct act₀ B (fun a => (rl a).base) (fun a => (rl a).j) (fun a => (rl a).iso)
      (fun a => (rl a).proj)).actual) :
    RangeActual act₀ (wordRange B rl w) (wordRange B rl w') f.hom :=
  transport_mem_of_rangeLetterAct h

end WordRange

section FrameReads

universe u v

variable {Cc : Type u} [Category.{v} Cc] [MonoidalCategory Cc] [Preadditive Cc] [Linear ℂ Cc]
  [MonoidalPreadditive Cc] [MonoidalLinear ℂ Cc] {d : MonoidalDagger Cc}

end FrameReads

section Cell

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
  RNatCell.Notation.passc RNatCell.Notation.Bc_2 RNatCell.Notation.hostc RNatCell.Notation.hsdc RNatCell.Notation.hac
  RNatCell.Notation.hunitc RNatCell.Notation.hkc

/-- **A word of the cell for the padded passages of the left shore** (Lemma 15.16): a word with an actual unitary
passage of the descended probe of the left shore through it, natural for the product and the unit of the probe, and an
isometry `ι` onto the range of the member `E_T` of the range projection of the padded word `M T Mᵛ`. -/
structure CellWord where
  /-- The word. -/
  A : ReadWords.Words (Shc).read
  /-- The passage of the descended probe through the word. -/
  cP : Passage (ReadWords.dagger (Shc).read BimCat.bimMonoidalDagger) (Word.letter (.P false)) A
  actual : cP.map ∈ (chainc).actual
  ur : cP.map.hom ≫ BimCat.bimMonoidalDagger.adjoint cP.map.hom = 𝟙 _ ∧
    BimCat.bimMonoidalDagger.adjoint cP.map.hom ≫ cP.map.hom = 𝟙 _
  hmul : MoritaDict.Rel (MoritaDict.tens cP.map.hom cP.map.hom) cP.map.hom ((Shc).sh false).S.X.mulP
    ((Shc).sh false).S.X.mulP
  hunit : MoritaDict.Rel (MoritaDict.unitDict (Words.real (Shc).read A)) cP.map.hom ((Shc).sh false).S.X.unitP
    ((Shc).sh false).S.X.unitP
  /-- The range of `E_T`. -/
  K : Type
  [fin : Fintype K]
  [dec : DecidableEq K]
  ι : Matrix (S.outer.Tup O.sort × Fine.wordTy Yc (rangeTensor _ (rangeTensor _ (rlc (.M false))
    (wordRange (Shc).read (rlc) A)) (rlc (.Md false))).base) K ℂ
  iso : ιᴴ * ι = 1
  range : ι * ιᴴ = padRangeMember (Bc) (rangeTensor _ (rangeTensor _ (rlc (.M false)) (wordRange (Shc).read (rlc) A))
    (rlc (.Md false)))

local notation "CW" => CellWord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw

/-- The coordinates of a cell word are finite. -/
instance CellWord.instFintypeK (W : CW) : Fintype W.K := W.fin

/-- The coordinates of a cell word have decidable equality. -/
instance CellWord.instDecidableEqK (W : CW) : DecidableEq W.K := W.dec

/-- **The padding of the left shore at the cell** (Lemma 15.16): the descended probe presented through the
cut `k` of the shore host. -/
abbrev cellPadding :=
  (Shc).chainPadding O.res hV hp (Fine.wordCar Pc (rlc (.D false)).base) (passc (rlc (.D false)).base) false
    (hostc).k (hostc).kiso (hostc).krange (hostc).hpA (hsdc)

open scoped RNatCell.Notation.Lc RNatCell.Notation.Fdc RNatCell.Notation.hmemc

/-! ### Carriers read as ranges at the left shore -/

section Carrier

variable {T : BimCat (cornerRefFrobenius hV)} (rT : ReadWords.RangeLetterData (actc) T)
  (F : (Shc).read (.P false) ⊗ T ⟶ T ⊗ (Shc).read (.P false))
  (hF : RangeActual (actc) (rangeTensor _ (rlc (.P false)) rT) (rangeTensor _ rT (rlc (.P false))) F)
  (ur : F ≫ BimCat.bimMonoidalDagger.adjoint F = 𝟙 _ ∧ BimCat.bimMonoidalDagger.adjoint F ≫ F = 𝟙 _)
  {K : Type} [Fintype K] [DecidableEq K]
  {ι : Matrix (S.outer.Tup O.sort × Fine.wordTy Yc (rangeTensor _ (rangeTensor _ (rlc (.M false)) rT)
    (rlc (.Md false))).base) K ℂ}
  (iso : ιᴴ * ι = 1)
  (range : ι * ιᴴ = padRangeMember (Bc) (rangeTensor _ (rangeTensor _ (rlc (.M false)) rT) (rlc (.Md false))))

/-- The range of the padded carrier `M T Mᵛ` at the left shore. -/
abbrev cellCarrierRange :=
  rangeTensor (actc) (rangeTensor (actc) (rlc (.M false)) rT) (rlc (.Md false))

include h_vv in
/-- **The restricted full-frame padded passage `c^A` of a passage through a carrier** at the left shore of the cell,
as a passage of coordinate spaces. -/
abbrev cellCarrierPass : SymPlGH.Evaluation.Odd.Structure.Passage Coord.dagger
    (⟨Fine.wordTy Yc (rlc (.D false)).base⟩ : SymPlGH.Evaluation.Frames.Coord)
    (⟨K⟩ : SymPlGH.Evaluation.Frames.Coord) :=
  Detectors.matPassage (Fine.rangePass (S.outer.framePassage (Fine.wordCar Pc (rlc (.D false)).base) O.sort)
      (padPassMember (Bc) (cellCarrierRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
        hl₀ r₀ hr₀ hw rT) (rlc (.D false))
        (Chains.padPass BimCat.bimMonoidalDagger ((Shc).sh false).S.X.chiL
          (Chains.evMate (A := ((Shc).sh false).S.A) ((Shc).sh false).S.X.chiL) F)) ι)
    (padPass_restrict_unitary _ _ ((Shc).rangeActual_padPass (rlc) false (hac) (hunitc) rT hF)
      (cell_slotCount_le O) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv ((Shc).padPass_unitary false (hsdc) ur)
      ((Shc).padRange_left (rlc) false (hkc) (hostc).hpA rT) ((Shc).padRange_right (rlc) false (hkc) (hsdc) rT)
      iso range)

/-- **The passage `c^A` through a carrier has checkerboard block projections** (Lemma 13.4), for a passage natural
for the product and the unit of the probe. -/
theorem cellCarrierPass_blocks
    (hmul : MoritaDict.Rel (MoritaDict.tens F F) F ((Shc).sh false).S.X.mulP ((Shc).sh false).S.X.mulP)
    (hunit : MoritaDict.Rel (MoritaDict.unitDict T) F ((Shc).sh false).S.X.unitP ((Shc).sh false).S.X.unitP) :
    CheckerboardBlockProjections (Coord.mat (cellCarrierPass M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
      conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv rT F hF ur iso range).map) :=
  cell_padPass_carrierBlocks M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    h_vv rT F hF ur hmul hunit iso range

/-- The range chart `J ι` of a carrier at the left shore. -/
abbrev cellCarrierChart :=
  (Fdc).fullChart O.sort (cellCarrierRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
    hl₀ r₀ hr₀ hw rT).base * ι

include iso in
/-- The carrier chart of the cell is an isometry. -/
theorem cellCarrierChart_iso :
    (cellCarrierChart M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw rT
      (ι := ι))ᴴ *
      cellCarrierChart M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw rT
        (ι := ι) = 1 :=
  rangeChart_isometry (Fd := Fdc) (cellCarrierRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
    roots l₀ hl₀ r₀ hr₀ hw rT) iso

variable (lxfer : LocalToFine D period M.X hl hr)

include lxfer h_vv iso range in
/-- **The identity of the range of `E_T` is a member of the fine palette at the range chart.** -/
theorem cell_carrier_wire [Nonempty K] :
    (1 : Matrix K K ℂ) ∈ M.X.palette.currentCodeMapBank
      ((Fdc).fullShores O.sort (cellCarrierRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
        l₀ hl₀ r₀ hr₀ hw rT).base)
      ((Fdc).fullShores O.sort (cellCarrierRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
        l₀ hl₀ r₀ hr₀ hw rT).base)
      (fun i => liftCurrent (Lc) hl hr ((Fdc).fullCurrents O.sort (cellCarrierRange M xfer O hV hp pDL pAR pL1 pLv pAL
        pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw rT).base i))
      (fun i => liftCurrent (Lc) hl hr ((Fdc).fullCurrents O.sort (cellCarrierRange M xfer O hV hp pDL pAR pL1 pLv pAL
        pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw rT).base i))
      (cellCarrierChart M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw rT
        (ι := ι))
      (cellCarrierChart M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw rT
        (ι := ι)) :=
  lxfer.mem_lift (rangeChart_wire (Fd := Fdc) hmemc (cell_slotCount_le O) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv
    (cellCarrierRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw rT) iso
    range)

variable (d : FineCodeData M.X S.charts.right S.charts.left)

set_option maxHeartbeats 400000 in
include lxfer in
/-- **The passage `c^A` through a carrier is a scaled member of the fine palette** from the strand `D_L` followed by
the range of `E_T` to the range followed by the strand, at the lifted currents and the range chart. -/
theorem cellCarrierPass_mem [Nonempty K] :
    Coord.mat (cellCarrierPass M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
        h_vv rT F hF ur iso range).map ∈
      M.X.palette.ScaledMem
        (Fin.append (fun _ : Fin 1 => d.F.shore false) ((Fdc).fullShores O.sort (cellCarrierRange M xfer O hV hp pDL pAR
          pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw rT).base))
        (Fin.append ((Fdc).fullShores O.sort (cellCarrierRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
          conj keep roots l₀ hl₀ r₀ hr₀ hw rT).base) (fun _ : Fin 1 => d.F.shore false))
        (Fin.append 0 (fun i => liftCurrent (Lc) hl hr ((Fdc).fullCurrents O.sort (cellCarrierRange M xfer O hV hp pDL
          pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw rT).base i)))
        (Fin.append (fun i => liftCurrent (Lc) hl hr ((Fdc).fullCurrents O.sort (cellCarrierRange M xfer O hV hp pDL pAR
          pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw rT).base i)) 0)
        (orderedProductChart (d.F.chart false) (cellCarrierChart M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
          conj keep roots l₀ hl₀ r₀ hr₀ hw rT (ι := ι)))
        (orderedProductChart (cellCarrierChart M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
          l₀ hl₀ r₀ hr₀ hw rT (ι := ι)) (d.F.chart false)) := by
  have hL := rangePass_padPassMember_scaledMem (Fd := Fdc) hmemc (cell_slotCount_le O)
    (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv (cellCarrierRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
      conj keep roots l₀ hl₀ r₀ hr₀ hw rT) (rlc (.D false)) (fun h => local_adjoint C conj keep h)
    (fun a s => ResiduePalette.scaledMem_of_mem (baseFrameData_slotPasses (shoreCharged M (mirrorR1 M) (mirrorRv M))
      (shoreFine M xfer (rightFine M xfer)) xfer C positive conj keep roots a s)) _
    ((Shc).rangeActual_padPass (rlc) false (hac) (hunitc) rT hF) iso range
  have hX := lxfer.scaledMem_lift hL
  have probe : (fun i => liftCurrent (Lc) hl hr ((Fdc).palCurrents (rlc (.D false)).base i)) = 0 := by
    funext i
    show liftCurrent (Lc) hl hr (currents (leftHostAL M).word i) = 0
    rw [leftHostAL_currents M]
    exact liftCurrent_zero _ _ _
  rw [liftCurrent_append (Lc) hl hr ((Fdc).palCurrents (rlc (.D false)).base)
      ((Fdc).fullCurrents O.sort (cellCarrierRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
        roots l₀ hl₀ r₀ hr₀ hw rT).base),
    liftCurrent_append (Lc) hl hr ((Fdc).fullCurrents O.sort (cellCarrierRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1
        pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw rT).base)
      ((Fdc).palCurrents (rlc (.D false)).base), probe] at hX
  rw [show d.F.shore false = false from congrFun d.shore false, d.chartL]
  exact hX

end Carrier

namespace CellWord

variable {M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw}

/-- The range of the padded word `M T Mᵛ` of a cell word. -/
abbrev padRange (W : CW) :=
  rangeTensor (actc) (rangeTensor (actc) (rlc (.M false)) (wordRange (Shc).read (rlc) W.A)) (rlc (.Md false))

/-- The passage of a cell word is range-actual between the ranges of its words. -/
theorem rangeActual_cP (W : CW) :
    RangeActual (actc) (rangeTensor _ (rlc (.P false)) (wordRange (Shc).read (rlc) W.A))
      (rangeTensor _ (wordRange (Shc).read (rlc) W.A) (rlc (.P false))) W.cP.map.hom :=
  rangeActual_of_rangeLetterAct W.actual

/-- **The restricted full-frame padded passage `c^A` of a cell word** (Lemma 15.16), as a passage of coordinate
spaces. -/
def cA (W : CW) : SymPlGH.Evaluation.Odd.Structure.Passage Coord.dagger
    (⟨Fine.wordTy Yc (rlc (.D false)).base⟩ : SymPlGH.Evaluation.Frames.Coord)
    (⟨W.K⟩ : SymPlGH.Evaluation.Frames.Coord) :=
  cellCarrierPass M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
    (wordRange (Shc).read (rlc) W.A) W.cP.map.hom W.rangeActual_cP W.ur W.iso W.range

/-- **The passage `c^A` of a cell word has checkerboard block projections** (Lemma 13.4). -/
theorem cA_blocks (W : CW) : CheckerboardBlockProjections (Coord.mat (W.cA h_vv).map) :=
  cellCarrierPass_blocks M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
    (wordRange (Shc).read (rlc) W.A) W.cP.map.hom W.rangeActual_cP W.ur W.iso W.range W.hmul W.hunit

/-- **The ordinary passage of a cell word is the reduction of `c^A`** along the adjoint of `J_T = ιᴴ J`. -/
theorem cA_reduces (W : CW) :
    Detectors.CarrierReduces
      ((cellPadding M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
        hw).toPaddingData.ordinaryPassage W.cP).map (W.cA h_vv).map
      (Coord.dagger.adjoint (Coord.ofMat (W.ιᴴ * rangeFrame W.padRange))) :=
  (Shc).chainPadding_reduces (rlc) false (hac) (hunitc) (hsdc) (wordRange (Shc).read (rlc) W.A) W.cP W.rangeActual_cP
    (hostc).k
    (by
      change (((hostc).k ≫ 𝟙 _) ≫ 𝟙 _) = _
      rw [Category.comp_id, Category.comp_id])
    (hostc).kiso (hostc).krange (hostc).hpA (hkc) (hostc).hpA (cell_slotCount_le O)
    (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv W.ur W.iso W.range

/-- The word of the frame beside the padded word of a cell word. -/
abbrev xW (W : CW) := (Fdc).fullShores O.sort W.padRange.base

/-- The lifted currents of the frame beside the padded word of a cell word. -/
abbrev cW (W : CW) := fun i => liftCurrent (Lc) hl hr ((Fdc).fullCurrents O.sort W.padRange.base i)

/-- The range chart `J ι` of a cell word. -/
abbrev HW (W : CW) := (Fdc).fullChart O.sort W.padRange.base * W.ι

/-- The chart of a cell word is an isometry. -/
theorem HW_iso (W : CW) : (HW W)ᴴ * HW W = 1 :=
  rangeChart_isometry (Fd := Fdc) W.padRange W.iso

variable (lxfer : LocalToFine D period M.X hl hr)

include lxfer h_vv in
/-- **The identity of the range of `E_T` is a member of the fine palette at the range chart.** -/
theorem rangeWire (W : CW) [Nonempty W.K] :
    (1 : Matrix W.K W.K ℂ) ∈ M.X.palette.currentCodeMapBank (xW W) (xW W) (cW W) (cW W) (HW W) (HW W) :=
  cell_carrier_wire M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
    (wordRange (Shc).read (rlc) W.A) W.iso W.range lxfer

variable (d : FineCodeData M.X S.charts.right S.charts.left)

include lxfer in
/-- **The passage `c^A` of a cell word is a scaled member of the fine palette** from the strand `D_L` followed by the
range of `E_T` to the range followed by the strand, at the lifted currents and the range chart. -/
theorem cA_mem (W : CW) [Nonempty W.K] :
    Coord.mat (W.cA h_vv).map ∈ M.X.palette.ScaledMem (Fin.append (fun _ : Fin 1 => d.F.shore false) (xW W))
      (Fin.append (xW W) (fun _ : Fin 1 => d.F.shore false)) (Fin.append 0 (cW W)) (Fin.append (cW W) 0)
      (orderedProductChart (d.F.chart false) (HW W)) (orderedProductChart (HW W) (d.F.chart false)) :=
  cellCarrierPass_mem M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
    (wordRange (Shc).read (rlc) W.A) W.cP.map.hom W.rangeActual_cP W.ur W.iso W.range lxfer d

/-- The padded map `M f Mᵛ` of a map of cell words, in the opened coordinates. -/
abbrev padHom {W W' : CW} (f : W.A ⟶ W'.A) :=
  ((Shc).read (.M false) ◁ f.hom) ▷ (Shc).read (.Md false)

/-- **The padded map of a supported actual map is range-actual between the padded ranges.** -/
theorem rangeActual_padHom {W W' : CW} {f : W.A ⟶ W'.A} (hf : f ∈ (chainc).actual) :
    RangeActual (actc) W.padRange W'.padRange (padHom f) :=
  RangeActual.whiskerRight (RangeActual.whiskerLeft (rlc (.M false)) (rangeActual_of_rangeLetterAct hf))
    (rlc (.Md false))

include lxfer h_vv in
/-- **The compression `ι'ᴴ G ι` of the full member of the padded map of a supported actual map is a scaled member of
the fine palette** between the range charts, at the lifted currents. -/
theorem compress_mem (W W' : CW) [Nonempty W.K] [Nonempty W'.K] {f : W.A ⟶ W'.A} (hf : f ∈ (chainc).actual) :
    W'.ιᴴ * rangeMapMember W.padRange W'.padRange (padHom f) * W.ι ∈
      M.X.palette.ScaledMem (xW W) (xW W') (cW W) (cW W') (HW W) (HW W') :=
  lxfer.scaledMem_lift (compress_rangeMapMember_scaledMem (Fd := Fdc) hmemc (cell_slotCount_le O)
    (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv W.padRange W'.padRange (rangeActual_padHom hf) W.iso W'.iso W.range
    W'.range)

end CellWord

variable (lxfer : LocalToFine D period M.X hl hr) (d : FineCodeData M.X S.charts.right S.charts.left)

end Cell

end SymPlGH.Evaluation.Odd.Record
