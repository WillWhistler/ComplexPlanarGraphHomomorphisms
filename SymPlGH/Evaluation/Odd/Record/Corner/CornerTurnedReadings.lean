module

public import SymPlGH.Evaluation.Odd.Record.EntryBentHostParts
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLambdaCrossed
public import SymPlGH.Evaluation.Odd.Structure.ChartPadActions
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJChartMul
public import SymPlGH.Evaluation.Odd.Chains.EndPairMid
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLambdaCrossedRight
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPadEndUnits
public import SymPlGH.Evaluation.Odd.Structure.BalancedPointComm
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostReaderLeft
public import SymPlGH.Evaluation.Odd.Record.HostReadingsIsom
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Bent.NotationBent

/-!
# The laws of the turned pair actions at the corners from the readings of the pieces through isometries
(Section 15 and Lemma 15.17)

Section 15 and Lemma 15.17.

The two blocks of the host of the type of a piece act on its fused pair word by the turned pair actions
(Lemma 15.17). The cell words read uncut, so the cut pair word of the opened category sits inside the reading of the
cell word of a pair word through an isometry. `RNatCell.BentCellPremises.PieceRightReadingT` and `PieceLeftReadingT`
are the readings of the right and left turned actions of a piece at a corner with the half-passages on the vacuum
range, through isometries (`HostReadingsI`, `HostReadingsLI`); they give the right and left reader laws of the piece
(`PieceRightReadingT.readerRight`, `PieceLeftReadingT.readerLeft`). With the contraction identities of the turned
one-letter actions they give the laws of the turned pair actions at every corner
(`RNatCell.BentCellPremises.turnedLaws_of_readings`), hence the positions and carriers
(`RNatCell.BentCellPremises.cornerParts_of_turnedReadings`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum RecordDatum.WholeLifts
open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Typed

universe uA vA

section VacHalf

variable {K : Type*} [Category K] [MonoidalCategory K]

/-- **The data of the right reader law of a piece through a half-passage into a range `D_v`**
(Section 15 and Lemma 15.17), in a monoidal category, with the conditions as predicates: a cut `c` and vacuum readings
`hv`; a vacuum range `D₀` with a gauge `g` into the opened word `R` and its passage `rD` (condition `HG`); a point `s`
of `R ⊗ R` (condition `HS`) balanced through `rD`; a host `H` with its half-passage `pH` past `M` into `D_v` and the
passages `cmv`, `cm₀` of `M ⊗ Mᵛ` through `D_v` and `D₀` (conditions `HP`, `HQ`); the map `π` of `D_v` into `D₀`
carrying `cmv` to `cm₀`; the leg `F` (condition `HF`); and the readings `Rd` at `s`, `pH`, `F`. -/
structure VacHalfReadingsR (Cu : Sort*) (Hv : Prop) (R M Md : K)
    (HG : (D₀ : K) → (D₀ ⟶ R) → (R ⊗ D₀ ⟶ D₀ ⊗ R) → Prop) (HS : (𝟙_ K ⟶ R ⊗ R) → Prop)
    (HQ : (D₀ : K) → (R ⊗ D₀ ⟶ D₀ ⊗ R) → ((M ⊗ Md) ⊗ D₀ ⟶ D₀ ⊗ (M ⊗ Md)) → Prop)
    (HF : (D₀ Dv : K) → (D₀ ⟶ R) → (Dv ⟶ D₀) → (Dv ⟶ M ⊗ Md) → Prop)
    (HP : (H Dv : K) → (M ⊗ H ⟶ Dv ⊗ M) → ((M ⊗ Md) ⊗ Dv ⟶ Dv ⊗ (M ⊗ Md)) → Prop)
    (RdT : (𝟙_ K ⟶ R ⊗ R) → (H Dv : K) → (M ⊗ H ⟶ Dv ⊗ M) → (Dv ⟶ M ⊗ Md) → Sort*) where
  /-- The fine cut. -/
  c : Cu
  /-- The vacuum readings. -/
  hv : Hv
  /-- The vacuum range `D₀` and the range `D_v` of the passage. -/
  D₀ : K
  Dv : K
  /-- The gauge of the vacuum range and its passage. -/
  g : D₀ ⟶ R
  rD : R ⊗ D₀ ⟶ D₀ ⊗ R
  hg : HG D₀ g rD
  /-- The point. -/
  s : 𝟙_ K ⟶ R ⊗ R
  hsΛ : HS s
  ht : (λ_ D₀).inv ≫ (s ▷ D₀) ≫ (α_ R R D₀).hom ≫ (R ◁ rD) ≫ (α_ R D₀ R).inv ≫ (rD ▷ R) =
    (ρ_ D₀).inv ≫ (D₀ ◁ s) ≫ (α_ D₀ R R).inv
  /-- The host and its half-passage into `D_v`. -/
  H : K
  pH : M ⊗ H ⟶ Dv ⊗ M
  /-- The passages of `M ⊗ Mᵛ` through `D_v` and `D₀`, and the map `π`. -/
  cmv : (M ⊗ Md) ⊗ Dv ⟶ Dv ⊗ (M ⊗ Md)
  cm₀ : (M ⊗ Md) ⊗ D₀ ⟶ D₀ ⊗ (M ⊗ Md)
  π : Dv ⟶ D₀
  hπ : ((M ⊗ Md) ◁ π) ≫ cm₀ = cmv ≫ (π ▷ (M ⊗ Md))
  hq : HQ D₀ rD cm₀
  /-- The leg of the host. -/
  F : Dv ⟶ M ⊗ Md
  hF : HF D₀ Dv g π F
  /-- The half-passage is natural. -/
  hpf : HP H Dv pH cmv
  /-- The readings. -/
  Rd : RdT s H Dv pH F

/-- **The data of the left reader law of a piece through a half-passage past `Mᵛ` into a range `D_v`** (Section 15 and
Lemma 15.17): as `VacHalfReadingsR` with the passages on the other side. -/
structure VacHalfReadingsL (Cu : Sort*) (Hv : Prop) (R M Md : K)
    (HG : (D₀ : K) → (D₀ ⟶ R) → (D₀ ⊗ R ⟶ R ⊗ D₀) → Prop) (HS : (𝟙_ K ⟶ R ⊗ R) → Prop)
    (HQ : (D₀ : K) → (D₀ ⊗ R ⟶ R ⊗ D₀) → (D₀ ⊗ (M ⊗ Md) ⟶ (M ⊗ Md) ⊗ D₀) → Prop)
    (HF : (D₀ Dv : K) → (D₀ ⟶ R) → (Dv ⟶ D₀) → (Dv ⟶ M ⊗ Md) → Prop)
    (HP : (H Dv : K) → (H ⊗ Md ⟶ Md ⊗ Dv) → (Dv ⊗ (M ⊗ Md) ⟶ (M ⊗ Md) ⊗ Dv) → Prop)
    (RdT : (𝟙_ K ⟶ R ⊗ R) → (H Dv : K) → (H ⊗ Md ⟶ Md ⊗ Dv) → (Dv ⟶ M ⊗ Md) → Sort*) where
  /-- The fine cut. -/
  c : Cu
  /-- The vacuum readings. -/
  hv : Hv
  /-- The vacuum range `D₀` and the range `D_v` of the passage. -/
  D₀ : K
  Dv : K
  /-- The gauge of the vacuum range and its passage. -/
  g : D₀ ⟶ R
  rD : D₀ ⊗ R ⟶ R ⊗ D₀
  hg : HG D₀ g rD
  /-- The point. -/
  s : 𝟙_ K ⟶ R ⊗ R
  hsΛ : HS s
  ht : (ρ_ D₀).inv ≫ (D₀ ◁ s) ≫ (α_ D₀ R R).inv ≫ (rD ▷ R) ≫ (α_ R D₀ R).hom ≫ (R ◁ rD) =
    (λ_ D₀).inv ≫ (s ▷ D₀) ≫ (α_ R R D₀).hom
  /-- The host and its half-passage past `Mᵛ` into `D_v`. -/
  H : K
  pH : H ⊗ Md ⟶ Md ⊗ Dv
  /-- The passages of `M ⊗ Mᵛ` through `D_v` and `D₀`, and the map `π`. -/
  cmv : Dv ⊗ (M ⊗ Md) ⟶ (M ⊗ Md) ⊗ Dv
  cm₀ : D₀ ⊗ (M ⊗ Md) ⟶ (M ⊗ Md) ⊗ D₀
  π : Dv ⟶ D₀
  hπ : (π ▷ (M ⊗ Md)) ≫ cm₀ = cmv ≫ ((M ⊗ Md) ◁ π)
  hq : HQ D₀ rD cm₀
  /-- The leg of the host. -/
  F : Dv ⟶ M ⊗ Md
  hF : HF D₀ Dv g π F
  /-- The half-passage is natural. -/
  hpf : HP H Dv pH cmv
  /-- The readings. -/
  Rd : RdT s H Dv pH F

end VacHalf

section Bent

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell

variable (cell : RNatCell S C finite) {N : FrobNewCodes S} (Np : N.Placement) {Cd : N.family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (E : X.ExtendedReaders) (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
  (hδ : (Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).FusedReadersActual Cd R' X E rd)

open scoped Notation.Eb Notation.Ib Notation.Wb Notation.hWb Notation.PFB_WFPB_etc Notation.Rb Notation.lawsb
  Notation.wW Notation.dW Notation.HW Notation.baseW Notation.rdW Notation.hbW_hιW

variable {cell Np R' X E}

open scoped Notation.tyK Notation.Pf Notation.κc_2 Notation.MLk_MRk Notation.Pck

set_option hygiene false in
local notation "AY" => BimCat.cutEnd (cell.M.cellPos cell.O (corner_one cell.O.res) (cell.lastSlotL, cell.lastSlotR))
  (cell.M.cellPos_central cell.O (corner_one cell.O.res) (cell.lastSlotL, cell.lastSlotR))
  (carrierData cell.O.res cell.M.L1 (corner_one cell.O.res) (one_mem_refAlg' cell.O.res)
  (cpass_whole cell.O.res cell.M.L1)).letter
  (cell.M.cellPos_mul_self cell.O (corner_one cell.O.res) (cell.lastSlotL, cell.lastSlotR))
  (cell.M.cellPos_star cell.O (corner_one cell.O.res) (cell.lastSlotL, cell.lastSlotR))
  (hadamardClassScale (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) * chartUnitScale (Fin q) pair.leftSupport)

open scoped SymPlGH.Evaluation.Odd.Record.Notation.ExtCY

set_option hygiene false in
local notation "ShcY" => (pairPreCell cell.M cell.O (corner_one cell.O.res) (one_mem_refAlg' cell.O.res)
  (cpass_whole cell.O.res cell.M.DL)
  (cpass_whole cell.O.res cell.M.AR) (cpass_whole cell.O.res cell.M.L1) (cpass_whole cell.O.res cell.M.Lv)
  (cpass_whole cell.O.res cell.M.AL) (cpass_whole cell.O.res cell.M.R1) (cpass_whole cell.O.res cell.M.Rv)
  (cpass_whole cell.O.res cell.M.DR) cell.lastSlotL cell.lastSlotR).toShores

set_option hygiene false in
local notation "EvY" => cellJVacE cell.M cell.xfer cell.O (corner_one cell.O.res) (one_mem_refAlg' cell.O.res)
  (cpass_whole cell.O.res cell.M.DL) (cpass_whole cell.O.res cell.M.AR) (cpass_whole cell.O.res cell.M.L1)
  (cpass_whole cell.O.res cell.M.Lv) (cpass_whole cell.O.res cell.M.AL) (cpass_whole cell.O.res cell.M.R1)
  (cpass_whole cell.O.res cell.M.Rv)
  (cpass_whole cell.O.res cell.M.DR) cell.positive cell.conj cell.keep cell.roots cell.d cell.lastSlotL
  cell.lastSlotL_spec cell.lastSlotR cell.lastSlotR_spec cell.hw

set_option hygiene false in
local notation "VpY" => cellJVacPass cell.M cell.xfer cell.O (corner_one cell.O.res) (one_mem_refAlg' cell.O.res)
  (cpass_whole cell.O.res cell.M.DL) (cpass_whole cell.O.res cell.M.AR) (cpass_whole cell.O.res cell.M.L1)
  (cpass_whole cell.O.res cell.M.Lv) (cpass_whole cell.O.res cell.M.AL) (cpass_whole cell.O.res cell.M.R1)
  (cpass_whole cell.O.res cell.M.Rv)
  (cpass_whole cell.O.res cell.M.DR) cell.positive cell.conj cell.keep cell.roots cell.d cell.lastSlotL
  cell.lastSlotL_spec cell.lastSlotR cell.lastSlotR_spec cell.hw cell.h_vv cell.lxfer

set_option hygiene false in
local notation "LamY" => cellLambda cell.M cell.xfer cell.O (corner_one cell.O.res) (one_mem_refAlg' cell.O.res)
  (cpass_whole cell.O.res cell.M.DL) (cpass_whole cell.O.res cell.M.AR) (cpass_whole cell.O.res cell.M.L1)
  (cpass_whole cell.O.res cell.M.Lv) (cpass_whole cell.O.res cell.M.AL) (cpass_whole cell.O.res cell.M.R1)
  (cpass_whole cell.O.res cell.M.Rv)
  (cpass_whole cell.O.res cell.M.DR) cell.positive cell.conj cell.keep cell.roots cell.d cell.lastSlotL
  cell.lastSlotL_spec cell.lastSlotR cell.lastSlotR_spec cell.hw cell.h_vv cell.lxfer
  cell.gradeVe_corner cell.gradeVe_mem cell.gradeVe_pos

set_option hygiene false in
local notation "ActcY" => cellOpenedAct cell.M cell.xfer cell.O (corner_one cell.O.res) (one_mem_refAlg' cell.O.res)
  (cpass_whole cell.O.res cell.M.DL) (cpass_whole cell.O.res cell.M.AR) (cpass_whole cell.O.res cell.M.L1)
  (cpass_whole cell.O.res cell.M.Lv) (cpass_whole cell.O.res cell.M.AL) (cpass_whole cell.O.res cell.M.R1)
  (cpass_whole cell.O.res cell.M.Rv)
  (cpass_whole cell.O.res cell.M.DR) cell.positive cell.conj cell.keep cell.roots C finite

set_option hygiene false in
local notation "RCoY" => Decision.Spaces.Words.real (ReadWords.extRead (ActcY) (ShcY).read) (ExtCY).Q.obj ⊗
  Decision.Spaces.Words.real (ReadWords.extRead (ActcY) (ShcY).read) (ExtCY).P.obj

set_option hygiene false in
local notation "CrossEY" => cellLastCross cell.M cell.xfer cell.O (corner_one cell.O.res) (one_mem_refAlg' cell.O.res)
  (cpass_whole cell.O.res cell.M.DL) (cpass_whole cell.O.res cell.M.AR) (cpass_whole cell.O.res cell.M.L1)
  (cpass_whole cell.O.res cell.M.Lv) (cpass_whole cell.O.res cell.M.AL) (cpass_whole cell.O.res cell.M.R1)
  (cpass_whole cell.O.res cell.M.Rv)
  (cpass_whole cell.O.res cell.M.DR) cell.positive cell.conj cell.keep cell.roots cell.lastSlotL
  cell.lastSlotL_spec cell.lastSlotR cell.lastSlotR_spec cell.hw cell.gradeVe_corner
  cell.gradeVe_mem cell.gradeVe_pos

set_option hygiene false in
local notation "MuCY" => Fine.twistedMul (ExtCY).Q (ExtCY).P (CrossEY)

open scoped SymPlGH.Evaluation.Odd.Record.Notation.CoY

set_option hygiene false in
local notation "EDagCY" => ReadWords.dagger (ReadWords.extRead (ActcY) (ShcY).read)
  (BimCat.bimMonoidalDagger (F := cornerRefFrobenius (corner_one cell.O.res)))

set_option hygiene false in
local notation "sdA" a:max => B.Fl.side dW (base := baseW) a

set_option maxHeartbeats 2200000

set_option maxHeartbeats 200000

set_option maxHeartbeats 2200000

set_option maxHeartbeats 200000

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
