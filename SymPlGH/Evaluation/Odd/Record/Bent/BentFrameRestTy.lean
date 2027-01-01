module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentFrameRestCorner
public import SymPlGH.Evaluation.Odd.Record.Bent.BentTurnedLawsTyCell
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Evaluation.Odd.Record.Bent.NotationBent

/-!
# The facts of the frame parts at the class corners from the laws of the turned pair actions at any type
(Lemmas 15.17 and 15.24)

Lemmas 15.17 and 15.24.

The laws of the turned pair actions at the class corners at any type at the vacuum of the class corner
(`RNatCell.BentCellPremises.TurnedLawsTy`) give them at the chosen types of the pieces
(`RNatCell.BentCellPremises.turnedLawsMem_of_turnedLawsTy`), and so with the class laws the facts of the frame parts
at the class corners (`rnatBentFrameRestMem_of_partsTy`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open scoped BentInputs

open CategoryTheory MonoidalCategory
open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)

open scoped Notation.NC Notation.NpC Notation.EbC Notation.hδC Notation.hcC Notation.lawsC Notation.WFPC Notation.KWC
  Notation.hFC Notation.IbZ_WbZ Notation.RbZ Notation.PremC


namespace RNatCell

section TyBridge

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
  {cell : RNatCell S C finite} {N : FrobNewCodes S} {Np : N.Placement} {Cd : N.family.Coords} {k' : ℕ}
  {R' : Cd.FrameResolution k'}
  {X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R'))}
  {E : X.ExtendedReaders}

set_option hygiene false in
local notation "IbT" => X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws

set_option hygiene false in
local notation "WbT" => RecordDatum.WireLetters.toBend (X.fused_dual_dualSys E.srt E.rs E.readerL)
  (X.fusedWireSys E.srt E.rs E.readerL false)

set_option hygiene false in
local notation "RbT" => (IbT).datum.adjoinWire (WbT)

set_option hygiene false in
local notation "rdT" => RecordDatum.wireSmReader (WbT) (IbT).laws

/-- **The laws of the turned pair actions at the chosen types from the laws at any type**
(Lemmas 15.17 and 15.24): the chosen type of a live piece at a class corner is a type at the vacuum
of the piece whose cut units act
as the identity on the piece (`BentCellPremises.pieceTyMem_spec`, `RecordVacua.cornerTy_live`). -/
theorem BentCellPremises.turnedLawsMem_of_turnedLawsTy (B : BentCellPremises cell Np R' X E)
    (Mb : ((RbT).Reg → (IbT).L.K) → ((RbT).Reg → (IbT).L.K) → Prop)
    (vsel : ((RbT).Reg → (IbT).L.K) → Fin (IbT).datum.slotMatePieces → B.Cw.vacua.V) (hP : B.PieceTypesMem Mb vsel)
    (h : B.TurnedLawsTy Mb vsel) : B.TurnedLawsMem Mb vsel hP := fun c₀ hc hζ e he a ha => by
  have e1 : B.Cw.vacua.cornerTy (rdT) e (B.pieceTyMem Mb vsel hP hc hζ he) (B.cornerType hc) a =
      B.pieceTyMem Mb vsel hP hc hζ he a := RecordDatum.RecordVacua.cornerTy_live ha
  have hs := B.pieceTyMem_spec Mb vsel hP hc hζ he ha
  exact h c₀ hc hζ e he a _ ha (e1 ▸ hs.1) (e1 ▸ hs.2.2)

end TyBridge

end RNatCell

/-- **The facts of the frame parts with the member laws from the class laws and the laws of the turned pair actions at
any type** (Section 15): as `rnatBentFrameRestMem_of_parts`, with
the laws of the turned pair actions of `RNatBentTurnedLawsTyZMem` at the chosen types
(`BentCellPremises.turnedLawsMem_of_turnedLawsTy`). -/
theorem rnatBentFrameRestMem_of_partsTy (hcut : RNatBentCopyCuts) (hcls : RNatBentClassLaws)
    (hturn : RNatBentTurnedLawsTyZMem) : RNatBentFrameRestMem := by
  intro q P Rp D s C hs finite roots pair inR inL S cell Lc L J hLc hNc hper Hz hLz Cd k' R' X hmem H HL LR hHA hcnt hHZ
    hHZc
    hK hO hR hE hD hav hsupp
    hN hNe hNm hNu hZ hcore hNB hNC hnat
  have hLc' := RNatCell.OwnCodesJ.to_own_codes hLc
  have hcd := kapp% (@hcut) q P Rp D s C hs finite roots pair inR inL S cell Lc L (@J) hLc' hNc hper Hz hLz Cd k'
    R' X hmem H HL LR hHA hcnt hK hO hR hE hav hsupp hN hNe hNm hNu hZ hcore
  have Rr := kapp% (@RNatCell.CellBentRest.of_copyCuts) q P Rp D (2 ^ s) (inferInstance : NeZero (2 ^ s)) pair S C
    finite inR inL cell (NC) (NpC) Cd k' R' X (EbC) hK hO RNatSort.centre hZ (hFC) hNm hcd
  refine ⟨by kernel_exact Rr, fun rd hδ hc hw hc₀ => ?_⟩
  have hx := kapp% (@hcls) q P Rp D s C hs finite roots pair
    inR inL S cell Lc L (@J) hLc' hNc hper Hz hLz Cd k' R' X hmem H HL LR hHA hcnt hHZ hHZc hK hO hR hE hD hav hsupp hN
    hNe hNm hNu hZ hcore hNB hNC hnat Rr rd hδ hc hw hc₀
  refine hx.elim fun Mb hx => hx.elim fun vsel hx => hx.elim fun hMb hx => hx.elim fun hP hx => ?_
  have hV := hx.1
  have hT := hx.2.1
  have hcr := hx.2.2.1
  have hcl := hx.2.2.2.1
  have hcov := hx.2.2.2.2.1
  have hcovr := hx.2.2.2.2.2.1
  have hor := hx.2.2.2.2.2.2.1
  have hS := hx.2.2.2.2.2.2.2.1
  have hvsel := hx.2.2.2.2.2.2.2.2
  exact ⟨Mb, by kernel_exact @hMb, by kernel_exact @hV, by kernel_exact @hT, by kernel_exact @hcr,
    by kernel_exact @hcl, by kernel_exact @hcov, by kernel_exact @hcovr, by kernel_exact @hor, by kernel_exact @hS, by
    kernel_exact RNatCell.BentCellPremises.cornerPartsMem_of_turnedLawsMem _ Mb vsel @hP
      (RNatCell.BentCellPremises.turnedLawsMem_of_turnedLawsTy _ Mb vsel @hP (by
        kernel_exact kapp% (@hturn) q P Rp D s C hs finite roots pair inR inL S cell Lc L (@J) hLc' hNc hper Hz hLz
          Cd k' R' X hmem H HL LR hHA hcnt hHZ hHZc hK hO hR hE hD hav hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat Rr rd
          hδ hc hw hc₀ Mb (@hMb) (@hV) vsel (@hP) (@hvsel)))⟩

/-- **The data of the host of the cell with the member laws from the class laws and the turned laws at any type**
(Lemmas 15.16, 15.17, 15.19 and 15.24). -/
theorem rnatBentCellDataMem_of_partsTy (hcore : RNatHostLiftCore) (hC2 : RNatBentC2) (hpin : RNatBentPinRule)
    (hcut : RNatBentCopyCuts) (hcls : RNatBentClassLaws) (hturn : RNatBentTurnedLawsTyZMem) : RNatBentCellDataMem :=
  @rnatBentCellDataMem_of_rest @hcore (@rnatBentRuleInputs_of_parts @hC2 @hpin)
    (@rnatBentFrameRestMem_of_partsTy @hcut @hcls @hturn)

end SymPlGH.Evaluation.Odd.Record
