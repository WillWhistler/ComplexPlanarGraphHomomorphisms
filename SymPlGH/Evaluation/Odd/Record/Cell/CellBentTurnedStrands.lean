module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentInputsBlockPasses
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireLaws
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLiftCableLaws
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedStrandOrbitElement
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentCentreCopies
public import SymPlGH.Util.InlineProofs
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation

/-!
# The turned actions of the host of the cell on the cut unit at a record frame (Lemmas 13.27, 15.16 and 15.17)

Lemmas 13.27, 15.16 and 15.17.

`RNatCell.cellBent_turnedCut_element`: at a record frame, **the turned actions of the host of the cell on the unit
cut by a block are the actions of one element of the middle pair** (`RecordVacua.turnedCut_element_of_orbit` at the
host of the cell and its block data `cellBentInputsBP`): the record cable of the host through `d` and `dᵛ` is the
record cable of the two vacuum lifts (`letterCable_eq_strandCable` with the base passages of the wire), the realized
passages of the lifts absorb the realized identities of the strand words and are partial isometries onto them
(`liftCable_absorb_left`, `liftCable_absorb_right`, `liftCable_partialIso`), and the realized projection of the host
lies under them (`cellHostE_under_strands`); the naturality of the first passage for the chart action of the second
block through the crosses remains a premise.
-/

@[expose] public section

noncomputable section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.OrderedCoordinateMatrix

section Bent

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell

without_info_trees
set_option hygiene false in
local macro "Eb" : term => `(E)
without_info_trees
set_option hygiene false in
local macro "Rb" : term => `(X.bendWireDatum (Eb) false)
without_info_trees
set_option hygiene false in
local macro "lawsb" : term => `(X.bendWireDatum_laws (Eb) false)
without_info_trees
set_option hygiene false in
local macro "Cfc" : term => `(FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R')
without_info_trees
set_option hygiene false in
local macro "srcD" : term => `(OddSupportPair.ShoreMatrices.srcU D)
without_info_trees
open scoped Notation.HostY_3
without_info_trees
open scoped Notation.LObjY_2
without_info_trees
open scoped Notation.AlphY_2
without_info_trees
open scoped SymPlGH.Evaluation.Odd.Record.Notation.CTY
without_info_trees
set_option hygiene false in
local macro "KW" : term => `(wholeHostCode Y)
without_info_trees
set_option hygiene false in
local macro "PW" : term => `(hostLetterPassesWhole Y)
without_info_trees
set_option hygiene false in
local macro "hWW" : term => `(cellHostWord Y N R' X (Eb) (HostY).obj)
without_info_trees
set_option hygiene false in
local macro "eH" : term => `(cellHostE Y N R' X (Eb) hK hO (KW))
without_info_trees
set_option hygiene false in
local macro "mH" : term => `(cellHostMul Y N R' X (Eb) hK hO (KW))
without_info_trees
set_option hygiene false in
local macro "uH" : term => `(cellHostUnit Y N R' X (Eb) hK hO (KW))
without_info_trees
set_option hygiene false in
local macro "Rn" : term => `(X.adjoinWireDatum (Eb) false)
without_info_trees
open scoped Notation.TPk_2
without_info_trees
set_option hygiene false in
local macro "W0" : term => `(wireListWord Y ((AlphY).rword (HostY).obj))
without_info_trees
set_option hygiene false in
local macro "UL₀" : term => `(cellSrcUL Y X)
without_info_trees
set_option hygiene false in
local macro "p₀" : term => `(cellWirePass₀ Y N R' X (Eb) hK hO (KW) (PW) (UL₀))
without_info_trees
set_option hygiene false in
local macro "X₀" : term => `(cellWireCross₀ Y N R' X (Eb) hK hO (KW) (PW) (UL₀))
without_info_trees
set_option hygiene false in
local macro "c₀b" : term => `(bentCentreCopy0 Y R' X (Eb) hK hO hF)
without_info_trees
set_option hygiene false in
local macro "rH" : term => `((Rn).conj (X.ι (KW).b_field.choose * (X.ι (zWordCode Y).b_field.choose)⁻¹))
without_info_trees
set_option hygiene false in
local macro "s₀b" : term => `(bentCentreSupp0 Y R' X (Eb) hK hO hF (rH))
without_info_trees
set_option hygiene false in
local macro "Ob" : term => `(bentCellOrbit Y N R' X (Eb))
without_info_trees
set_option hygiene false in
local macro "Ab" : term => `(bentCentreLabels N R' zs X (Eb))
without_info_trees
set_option hygiene false in
local macro "CuI" : term => `(cellWireCell Y N R' X (Eb) hK hO (KW) hNe hNm hNu (Ob) (Ab) (p₀) (X₀) (c₀b) (s₀b) Unit
  (Rb).unitIncZ (hostDB Y) (cellBlockRoot Y X) (Rb).unitSlotInc ⊤
  (obimod_cellWirePass₀ Y N R' X (Eb) hK hO (KW) (PW) (UL₀) hN hper (cellSrcU_hom Y Np hper)
    (cellSrcU_dual_hom Y Np hper) (cellSrcUL_emb Y X))
  (obimod_cellWireCross₀ Y N R' X (Eb) hK hO (KW) (PW) (UL₀) hN hper (cellSrcU_hom Y Np hper)
    (cellSrcU_dual_hom Y Np hper) (cellSrcUL_emb Y X) hNe) rest.hcd rest.hQs
  (RecordDatum.unitIncZ_central (lawsb)) (RecordDatum.unitIncZ_star (lawsb)) (RecordDatum.unitIncZ_idem (lawsb))
  (RecordDatum.unitIncZ_letter (lawsb)) (cellBlockRoot_spec Y X) (bent_hstabm Y N R' (KW) X (Eb) hK hO)
  (bent_hstabc Y N R' (zWordCode Y) zs hZ X (Eb) hK hO hF (cellBlockRoot Y X))
  (bent_hstabs_host Y Np R' X E hK hO (zWordCode Y) zs hZ hF)
  (RecordDatum.slotAction_unitIncZ (lawsb) ⊤) (RecordDatum.unitSlotInc_surj (R := Rb) ⊤))
without_info_trees
open scoped Notation.ExtCY
without_info_trees
open scoped Notation.EActY_2
without_info_trees
open scoped Notation.EDagY_2
without_info_trees
open scoped Notation.cw
without_info_trees
open scoped Notation.LiftsY
without_info_trees
open scoped Notation.URealY
without_info_trees
open scoped Notation.FixY
without_info_trees
open scoped Notation.HutY
without_info_trees
open scoped Notation.StrandY
without_info_trees
set_option hygiene false in
local macro "dW" : term => `((show Fin (Rb).letters from RecordDatum.wireDual (R := X.fusedDatum (Eb))))
without_info_trees
set_option hygiene false in
local macro "Bw" : term => `((⟨[dW, (Rb).dual dW, dW, (Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb)))
without_info_trees
variable (Y : RNatCell S C finite) {N : FrobNewCodes S} (Np : N.Placement) {Cd : N.family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (E : X.ExtendedReaders) (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
  (hδ : (Np.familyRanges Y.xfer Y.roots C Y.conj Y.keep).FusedReadersActual Cd R' X E rd)


























without_info_trees
variable (hK : MatOverL X.L (Cfc).K) (hO : MatOverL X.L Y.O.res.ι)
  (hN : ∀ b, CellNatural Y N R' X (Eb) (cellPassMap Y (PW) b)) (hper : 1 < period)
  (hNe : CellNatural Y N R' X (Eb) (CellWordCode.eOf (KW))) (hNm : CellNatural Y N R' X (Eb) (CellWordCode.muOf (KW)))
  (hNu : CellNatural Y N R' X (Eb) (CellWordCode.uOf (KW))) (zs : N.τ) (hZ : N.G.code zs = (zWordCode Y).codeR)
  (hF : CentreCopyField Y N R' (zWordCode Y) zs hZ X) (rest : CellBentRest Y Np R' X E hK hO zs hZ hF)












with_proofs_inline
without_info_trees
/-- **The wire cell of the host of the cell at a record frame**: `cellWireCell` at the data of the copies of the
centre. -/
abbrev cellBentWireCell : RecordDatum.WireCell (lawsb) := CuI

without_info_trees
set_option hygiene false in
local macro "CuJ" : term => `(cellBentWireCell Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest)

without_info_trees
set_option hygiene false in
local macro "BB" : term => `(cellBentInputsBP Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest)

without_info_trees
/-- **The turned actions of the host of the cell on the unit cut by a block are the actions of one element of the
middle pair** at a record frame (Lemmas 13.27, 15.16 and 15.17), for the block data of the cell,
the projections of the strands the slot twists of the realized identities of the strand words, and the crosses `c`,
`c'` agreeing on the cut unit through which the passage of the first block is natural for the chart action of the
second and the return of the second for the chart action of the first. -/
theorem cellBent_turnedCut_element (hX : (CuJ).vacua.RecordLaws)
    (hNB : ∀ b x, CellNatural Y N R' X (Eb) (blockPassMap Y b x)) (hNC : ∀ b, CellNatural Y N R' X (Eb) (cellChart Y b))
    (hNS : ∀ b, CellNatural Y N R' X (Eb) (𝟙 (StrandY b).obj))
    (Pr : ExactPairing (⟨[(Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb)) ⟨[dW]⟩)
    (hε : Pr.evaluation' = RecordDatum.wordRd (lawsb) (RecordDatum.capDual (lawsb) dW (BB).hdd))
    (v : (CuJ).vacua.V) (i : (CuJ).vacua.ι v)
    (hH : (CuJ).vacua.host v = [dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW])
    (c c' : Bw ⊗ Bw ⟶ Bw ⊗ Bw)
    (hNt : letI := Pr
      (Bw ◁ chartActR (⟨[(Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb)) ⟨[dW]⟩
          (RecordDatum.wordRd (lawsb) ((BB).chart v false))) ≫ RecordDatum.wordRd (lawsb) ((BB).passD v true) =
      (α_ Bw (⟨[dW]⟩ : RecordDatum.WordCat (lawsb)) Bw).inv ≫ (RecordDatum.wordRd (lawsb) ((BB).passD v true) ▷ Bw) ≫
        (α_ (⟨[dW]⟩ : RecordDatum.WordCat (lawsb)) Bw Bw).hom ≫ ((⟨[dW]⟩ : RecordDatum.WordCat (lawsb)) ◁ c) ≫
        (α_ (⟨[dW]⟩ : RecordDatum.WordCat (lawsb)) Bw Bw).inv ≫
        (chartActR (⟨[(Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb)) ⟨[dW]⟩
          (RecordDatum.wordRd (lawsb) ((BB).chart v false)) ▷ Bw))
    (hNf : letI := Pr
      (chartActL (⟨[(Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb)) ⟨[dW]⟩
          (RecordDatum.wordRd (lawsb) ((BB).chart v true)) ▷ Bw) ≫
        (RecordDatum.wordDagger (lawsb)).adjoint (RecordDatum.wordRd (lawsb) ((BB).passDv v false)) =
      (α_ Bw (⟨[(Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb)) Bw).hom ≫
        (Bw ◁ (RecordDatum.wordDagger (lawsb)).adjoint (RecordDatum.wordRd (lawsb) ((BB).passDv v false))) ≫
        (α_ Bw Bw (⟨[(Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb))).inv ≫
        (c' ▷ (⟨[(Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb))) ≫
        (α_ Bw Bw (⟨[(Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb))).hom ≫
        (Bw ◁ chartActL (⟨[(Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb)) ⟨[dW]⟩
          (RecordDatum.wordRd (lawsb) ((BB).chart v true))))
    (hc : (CuJ).vacua.blockImage v hH ((CuJ).vacua.rU v ≫ (CuJ).vacua.rQ v i) ≫ c =
      (CuJ).vacua.blockImage v hH ((CuJ).vacua.rU v ≫ (CuJ).vacua.rQ v i) ≫ c') :
    letI := Pr
    (λ_ (⟨[dW]⟩ : RecordDatum.WordCat (lawsb))).inv ≫
        (((CuJ).vacua.rU v ≫ (CuJ).vacua.rQ v i) ▷ (⟨[dW]⟩ : RecordDatum.WordCat (lawsb))) ≫
        RecordDatum.wordRd (lawsb) ((CuJ).vacua.turnedSideRU (BB) v hH) =
        elementActR (⟨[(Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb)) ⟨[dW]⟩
          ((CuJ).vacua.blockImage v hH ((CuJ).vacua.rU v ≫ (CuJ).vacua.rQ v i) ≫
            twoBlockChart (⟨[(Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb)) ⟨[dW]⟩ c
              (RecordDatum.wordRd (lawsb) ((BB).chart v true)) (RecordDatum.wordRd (lawsb) ((BB).chart v false))) ∧
      (ρ_ (⟨[(Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb))).inv ≫
          ((⟨[(Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb)) ◁ ((CuJ).vacua.rU v ≫ (CuJ).vacua.rQ v i)) ≫
          RecordDatum.wordRd (lawsb) ((CuJ).vacua.turnedSideLU (BB) v hH) =
        elementActL (⟨[(Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb)) ⟨[dW]⟩
          ((CuJ).vacua.blockImage v hH ((CuJ).vacua.rU v ≫ (CuJ).vacua.rQ v i) ≫
            twoBlockChart (⟨[(Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb)) ⟨[dW]⟩ c
              (RecordDatum.wordRd (lawsb) ((BB).chart v true)) (RecordDatum.wordRd (lawsb) ((BB).chart v false))) := by
  have hpass : ∀ b, p₀ (cw b) = cellHostWirePass Y N R' X (Eb) hK hO (KW) (PW) b := fun b =>
    cellWirePass₀_cellWireLetter Y N R' X (Eb) hK hO (KW) (PW) (UL₀) b
  have HS := letterCable_eq_strandCable Y N R' X (Eb) hK hO (KW) (PW) (hostLetterPassesWhole_map Y) p₀ hpass [true]
  have HSv := letterCable_eq_strandCable Y N R' X (Eb) hK hO (KW) (PW) (hostLetterPassesWhole_map Y) p₀ hpass [false]
  have hE := cellHostE_under_strands Y N R' X (Eb) hK hO (KW)
  have hBo := cellBentInputsBP_obimod Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest hNB hNC
  have a := kapp% (@RecordDatum.RecordVacua.turnedCut_element_of_orbit) X.L (Rb) (lawsb) (CuJ).vacua hX dW (BB)
    hBo Pr hε (Ob) v v i hH (eH)
    (obimod_bendDatum N R' X (Eb) (obimod_cellHostE Y N R' X (Eb) hK hO (KW) hNe)) (p₀)
    (Eq.refl ((CuJ).vacua.e v)) (fun c : Fin (Rb).letters => Eq.refl ((CuJ).vacua.pass v c))
    (fun b : Bool => realNat Y N R' X (Eb) hK hO (𝟙 (StrandY b).obj) ((EActY).id_mem _))
    (fun b : Bool => obimod_bendDatum N R' X (Eb)
      (obimod_realNat Y N R' X (Eb) hK hO (g := 𝟙 (StrandY b).obj) ((EActY).id_mem _) (hNS b)))
    (fun b : Bool => cellBlockPass Y N R' X (Eb) hK hO b true)
    (fun b : Bool => cellBlockPass Y N R' X (Eb) hK hO b false)
    (fun b : Bool => obimod_bentPassD₀ Y N R' X (Eb) hK hO b (hNB b true))
    (fun b : Bool => obimod_bentPassDv₀ Y N R' X (Eb) hK hO b (hNB b false))
    (fun b : Bool => Eq.refl ((BB).passD v b)) (fun b : Bool => Eq.refl ((BB).passDv v b)) HS HSv
    (fun b : Bool => liftCable_absorb_left Y N R' X (Eb) hK hO b [true])
    (fun b : Bool => liftCable_absorb_right Y N R' X (Eb) hK hO b [true])
    (fun b : Bool => liftCable_absorb_left Y N R' X (Eb) hK hO b [false])
    (fun b : Bool => liftCable_absorb_right Y N R' X (Eb) hK hO b [false])
    (fun b : Bool => liftCable_partialIso Y N R' X (Eb) hK hO b [false]) hE c c' hNt hNf hc
  kernel_exact a

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
