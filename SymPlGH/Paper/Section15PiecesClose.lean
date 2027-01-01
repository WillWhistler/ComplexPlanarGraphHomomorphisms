module

public import SymPlGH.Paper.Section15Pieces
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Paper.Section15RootsPresentation
public import SymPlGH.Evaluation.Odd.Record.CarriedMetSelector
public import SymPlGH.Evaluation.Odd.Codes.FrobOpenedPlacesRight
public import SymPlGH.Evaluation.Odd.Codes.FrobOpenedPlaceReader
public import SymPlGH.Evaluation.Odd.Record.LegsCentreSelector
public import SymPlGH.Evaluation.Odd.Record.Cell.CellStrandBlockCountFine
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPadUnitNonempty
public import SymPlGH.Assembly.CellsJLegsNatural
public import SymPlGH.Assembly.CellsJLegsActualAdj
public import SymPlGH.Decision.Even.Exist.Replica

/-!
# Lemma 15.17: the projections of the labels, the further cut, the residual dimension

* `labelProjections_of`: **the labels of a code act by orthogonal projections**: for a dagger action of a code on a
  strand and a resolution of the frame (the numbering adjoined), the projections `Θ_x` of the labels `x` are
  self-adjoint, orthogonal, add up to `1`, commute with the left action and, for an action natural for the passages
  through a carrier, with the right action through the passage of the carrier (`LabelProjections`).
* `pieces_a_labels`: at every cell the labels of the two structures of piece labels act on the doubled wire by such
  projections, and the slices of the action are realisable.
* `furtherCut_eq`, `furtherCutsAgree_of`, `pieces_b_furtherCut`: **a further cut by a summand agrees with the piece on
  every summand that it meets**: the cut `C D₃` of the piece `D₃` by a label of the centre satisfies
  `(E_α ⊗ 1) C D₃ = (E_α ⊗ 1) D₃` at every block `E_α` with `(E_α ⊗ 1) C D₃ ≠ 0`.
* `residualDimension`: **the residual dimension is the block dimension `d` of the host** at every cell: on every
  component of the unit acting on the host, the vacuum is read as a sum of graded-simple standard superalgebras, each
  of dimension `d`, and `d` is the block dimension of the vacuum of the fine cut.
* `exists_rootsPresentation`: a cyclic datum of finite type has a presentation of the same matrix, with the same
  fields, over a field with a conjugation and the square roots, still of finite type.
* `lemma_15_12_b_finiteType`: **Lemma 15.16(b)** for every cyclic datum of finite type, with no condition on its field.

Paper: Lemma 15.16(b); Lemma 15.17; Section 15.12, Steps 3, 5d and 6.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open Matrix
open scoped Kronecker

/-! ### The projections of the labels -/

section Labels

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Structure SymPlGH.Even.Record

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Cc : F.Coords} {k : ℕ}
  (R : Cc.FrameResolution k) {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The labels of a code act by orthogonal projections commuting with the two actions**: the projections `Θ_x` of
the labels `x` of the code of the sort `s` at the resolution are self-adjoint, orthogonal, add up to `1`, commute with
the left action of the frame, and commute with its right action through the passage of the carrier `V`. -/
def LabelProjections (s : σ) (ρ : Matrix Y ((F.code s).H × Y) ℂ) (V : F.Carrier Y) : Prop :=
  (∀ x, (R.openedProj s ρ x)ᴴ = R.openedProj s ρ x) ∧
  (∀ x x', R.openedProj s ρ x * R.openedProj s ρ x' = if x = x' then R.openedProj s ρ x else 0) ∧
  ∑ x, R.openedProj s ρ x = 1 ∧
  (∀ x (v : Fin k → ℂ), (leftMulM R.toSlotFrame.mul v ⊗ₖ (1 : Matrix Y Y ℂ)) * R.openedProj s ρ x =
      R.openedProj s ρ x * (leftMulM R.toSlotFrame.mul v ⊗ₖ (1 : Matrix Y Y ℂ))) ∧
  ∀ x, R.openedProj s ρ x * rightActThrough R.toSlotFrame.mul (R.carrierPass V)ᴴ =
    rightActThrough R.toSlotFrame.mul (R.carrierPass V)ᴴ *
      (R.openedProj s ρ x ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))

/-- **The labels of a code act by orthogonal projections commuting with the two actions**, for a dagger action of the
code natural for the passages of every code through the carrier and through the line of the code. -/
theorem labelProjections_of {s : σ} {ρ : Matrix Y ((F.code s).H × Y) ℂ} (hρ : (F.code s).PlaceAction ρ)
    (V : F.Carrier Y) (nat : ∀ t, PassReaderNatural (V.pass t) (F.T t s) (placeSlice ρ)) :
    LabelProjections R s ρ V :=
  ⟨R.openedProj_conjTranspose hρ, R.openedProj_mul hρ, R.openedProj_sum hρ, fun x v => by
    rw [R.openedProj_eq_placeReader hρ x]
    exact SymPlGH.Evaluation.Odd.Record.leftComm_of_left _ _
      (fun p a b y => actionReader_left _ R.toSlotFrame.mul_assoc _ _ p a b y) v,
    fun x => R.openedProj_natural hρ V nat x⟩

end Labels

/-! ### The further cut -/

/-- **A further cut agrees with the piece on every block that it meets**: if the cut `C D₃` of `D₃` by an idempotent
`C` commuting with `D₃` is `G D₃` for a `G` with `B G = g B`, then `B C D₃ ≠ 0` gives `B C D₃ = B D₃`. -/
theorem furtherCut_eq {M : Type} [Fintype M] [DecidableEq M] (B G PZ D3 : Matrix M M ℂ) (g : ℂ)
    (hBG : B * G = g • B) (hsel : PZ * D3 = G * D3) (hcomm : PZ * D3 = D3 * PZ) (hPZ : PZ * PZ = PZ)
    (hne : B * (PZ * D3) ≠ 0) : B * (PZ * D3) = B * D3 := by
  have hfix : G * (PZ * D3) = PZ * D3 := by
    calc G * (PZ * D3) = G * (D3 * PZ) := by rw [hcomm]
      _ = (G * D3) * PZ := (Matrix.mul_assoc _ _ _).symm
      _ = (PZ * D3) * PZ := by rw [hsel]
      _ = PZ * (D3 * PZ) := Matrix.mul_assoc _ _ _
      _ = PZ * (PZ * D3) := by rw [hcomm]
      _ = PZ * D3 := by rw [← Matrix.mul_assoc, hPZ]
  have h1 : B * (PZ * D3) = g • (B * (PZ * D3)) := by
    calc B * (PZ * D3) = B * (G * (PZ * D3)) := by rw [hfix]
      _ = (B * G) * (PZ * D3) := (Matrix.mul_assoc _ _ _).symm
      _ = g • (B * (PZ * D3)) := by rw [hBG, Matrix.smul_mul]
  have hg : g = 1 := by
    by_contra hg
    apply hne
    have e : (1 - g) • (B * (PZ * D3)) = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
    exact (smul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr (Ne.symm hg))
  calc B * (PZ * D3) = B * (G * D3) := by rw [hsel]
    _ = (B * G) * D3 := (Matrix.mul_assoc _ _ _).symm
    _ = B * D3 := by rw [hBG, hg, one_smul]

/-- **A further cut by a central combination of block units agrees with the piece on every block that it meets.** -/
theorem furtherCut_blocks {β K W : Type} [Fintype β] [DecidableEq β] [Fintype K] [DecidableEq K] [Fintype W]
    [DecidableEq W] (E : β → Matrix K K ℂ) (hE : ∀ α γ, E α * E γ = if α = γ then E α else 0) (g : β → ℂ) (α : β)
    (PZ D3 : Matrix (K × W) (K × W) ℂ) (hsel : PZ * D3 = ((∑ γ, g γ • E γ) ⊗ₖ (1 : Matrix W W ℂ)) * D3)
    (hcomm : PZ * D3 = D3 * PZ) (hPZ : PZ * PZ = PZ) (hne : (E α ⊗ₖ (1 : Matrix W W ℂ)) * (PZ * D3) ≠ 0) :
    (E α ⊗ₖ (1 : Matrix W W ℂ)) * (PZ * D3) = (E α ⊗ₖ (1 : Matrix W W ℂ)) * D3 :=
  furtherCut_eq _ _ PZ D3 (g α) (by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul,
      SymPlGH.Evaluation.Odd.Record.blockE_mul_blockSum E hE g α, Matrix.smul_kronecker]) hsel hcomm hPZ hne

section FurtherCut

open SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Record
open SymPlGH.Even.Record (pointReaders)
open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

set_option quotPrecheck false

set_option hygiene false in
local notation "EXs" => X.extendedReadersOfOpened J' hmem hright

set_option hygiene false in
local notation "D3s" a:max i:max c:max => (X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inl false)
  (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) false a) c.1 *
  X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inl true)
  (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) true a) c.2) *
  X.legPairReader (EXs).srt (EXs).rs (EXs).img (EXs).act a i

set_option hygiene false in
local notation "PZs" a:max x:max => X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inr RNatSort.centre)
  (ResolvedChargedData.centreHostAction Dt L (RNatCell.centreHeadAct (Y := cell) (Dt := Dt) hwZ
    κ (RNatCell.zWordCode cell).eOf) a) x

set_option hygiene false in
local notation "GSs" a:max i:max c:max x:max => (∑ β, Gs a i c x β • X.blockE β)

set_option hygiene false in
local notation "IW" a:max =>
  (1 : Matrix (WordIdx X.base.letterDim (X.pairOf a)) (WordIdx X.base.letterDim (X.pairOf a)) ℂ)

set_option maxHeartbeats 1600000 in
set_option linter.unusedVariables false in
/-- **A further cut by a label of the centre agrees with the piece on every block that it meets** (Lemma 15.17(b)):
for block weights `G_β` with which the centre selects on the readers (`RNatCell.LegsCentreSelector`: the place cut `C`
of the centre on the old piece `D₃ = D^L D^R Θ_i` is `(Σ_β G_β E_β ⊗ 1) D₃`, and `C` commutes with `D₃`),
`(E_α ⊗ 1) C D₃ = (E_α ⊗ 1) D₃` at every block unit `E_α` of the reference with `(E_α ⊗ 1) C D₃ ≠ 0`. -/
def RNatCell.FurtherCutsAgree (cell : RNatCell S C finite) {Dt : RNatSort → OpenedCode S} (L : CrossLaws Dt)
    {Cd : (openedNewCodes Dt L).family.Coords} {k : ℕ} (R' : Cd.FrameResolution k)
    (ρ : ∀ j, Matrix (WordIdx (fun _ : Fin (Charged.dLetters period) => q) (chargedPair period j))
      ((Dt (RNatSort.comp j)).code.H × WordIdx (fun _ : Fin (Charged.dLetters period) => q) (chargedPair period j)) ℂ) :
    Prop :=
  ∀ (hwZ : (Dt RNatSort.centre).word = RNatCell.keptWord cell (cellLastHostN cell.M cell.xfer cell.O
      (corner_one cell.O.res) (one_mem_refAlg' cell.O.res) (cpass_whole cell.O.res cell.M.DL)
      (cpass_whole cell.O.res cell.M.AR) (cpass_whole cell.O.res cell.M.L1) (cpass_whole cell.O.res cell.M.Lv)
      (cpass_whole cell.O.res cell.M.AL) (cpass_whole cell.O.res cell.M.R1) (cpass_whole cell.O.res cell.M.Rv)
      (cpass_whole cell.O.res cell.M.DR) cell.positive cell.conj cell.keep cell.roots cell.d cell.lastSlotL
      cell.lastSlotL_spec cell.lastSlotR cell.lastSlotR_spec cell.hw cell.vacLaw cell.symm).obj)
    (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
      (openedNewCodes Dt L).letterSort
      (pointReaders R'.toSlotFrame ((openedNewCodes Dt L).points R') ((openedNewCodes Dt L).readers R')))
    (J' : OpenedCompReaders Dt L R')
    (hmem : ∀ j (i : Fin (X.base.slots ((ResolvedChargedData.srtJ (L := L)) j))) p q,
      X.openedReaderJ J' j i p q ∈ X.L.complexEmbedding.range)
    (hright : X.ActionReadersRight (ResolvedChargedData.srtJ (L := L)) (Λ := ResolvedChargedData.ΛJ (L := L))
      X.imgJ (X.actJ J')),
    J'.ρ = ρ → ∀ κ : ℂ, κ = (RNatCell.zWordCode cell).a /
      (hadamardClassScale (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) *
        chartUnitScale (Fin q) pair.leftSupport) →
    ∀ Gs : ∀ a, Fin ((EXs).rs a).n → Fin (X.base.slots (Sum.inl false)) × Fin (X.base.slots (Sum.inl true)) →
        Fin (X.base.slots (Sum.inr RNatSort.centre)) → Fin X.refUnits.blocks → ℂ,
      (∀ a i (c : Fin (X.base.slots (Sum.inl false)) × Fin (X.base.slots (Sum.inl true)))
        x, PZs a x * D3s a i c = (GSs a i c x ⊗ₖ (IW a)) * D3s a i c) →
      (∀ a i (c : Fin (X.base.slots (Sum.inl false)) × Fin (X.base.slots (Sum.inl true)))
        x, PZs a x * D3s a i c = D3s a i c * PZs a x) →
      ∀ a i (c : Fin (X.base.slots (Sum.inl false)) × Fin (X.base.slots (Sum.inl true))) x α,
        (X.blockE α ⊗ₖ (IW a)) * (PZs a x * D3s a i c) ≠ 0 →
          (X.blockE α ⊗ₖ (IW a)) * (PZs a x * D3s a i c) = (X.blockE α ⊗ₖ (IW a)) * D3s a i c

set_option maxHeartbeats 8000000 in
/-- **The further cuts agree with the pieces** wherever the centre selects on the readers, the host action of the
centre acting by places. -/
theorem RNatCell.furtherCutsAgree_of (cell : RNatCell S C finite) {Dt : RNatSort → OpenedCode S} (L : CrossLaws Dt)
    {Cd : (openedNewCodes Dt L).family.Coords} {k : ℕ} (R' : Cd.FrameResolution k)
    (ρ : ∀ j, Matrix (WordIdx (fun _ : Fin (Charged.dLetters period) => q) (chargedPair period j))
      ((Dt (RNatSort.comp j)).code.H × WordIdx (fun _ : Fin (Charged.dLetters period) => q) (chargedPair period j)) ℂ)
    (hP : ∀ (hwZ : (Dt RNatSort.centre).word = RNatCell.keptWord cell (cellLastHostN cell.M cell.xfer cell.O
      (corner_one cell.O.res) (one_mem_refAlg' cell.O.res) (cpass_whole cell.O.res cell.M.DL)
      (cpass_whole cell.O.res cell.M.AR) (cpass_whole cell.O.res cell.M.L1) (cpass_whole cell.O.res cell.M.Lv)
      (cpass_whole cell.O.res cell.M.AL) (cpass_whole cell.O.res cell.M.R1) (cpass_whole cell.O.res cell.M.Rv)
      (cpass_whole cell.O.res cell.M.DR) cell.positive cell.conj cell.keep cell.roots cell.d cell.lastSlotL
      cell.lastSlotL_spec cell.lastSlotR cell.lastSlotR_spec cell.hw cell.vacLaw cell.symm).obj) (κ : ℂ),
      κ = (RNatCell.zWordCode cell).a /
        (hadamardClassScale (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) *
          chartUnitScale (Fin q) pair.leftSupport) → ∀ a,
      ((openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre)).PlaceAction
        (ResolvedChargedData.centreHostAction Dt L (RNatCell.centreHeadAct (Y := cell) (Dt := Dt) hwZ
          κ (RNatCell.zWordCode cell).eOf) a)) :
    RNatCell.FurtherCutsAgree cell L R' ρ := by
  intro hwZ X J' hmem hright _ κ hκ Gs h1 h2 a i c x α hne
  kernel_exact furtherCut_blocks X.blockE X.blockE_mul (Gs a i c x) α _ _ (h1 a i c x) (h2 a i c x)
    ((X.placeCut_orth (hP hwZ κ hκ a) x x).trans (ite_eq_left_of_eq_true _ _ (eq_self x))) hne

end FurtherCut

/-! ### At every cell -/

section Cells

open PlanarCounting.Statement SymPlGH.GHStatement
open CategoryTheory MonoidalCategory SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Assembly.OuterJoin
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Frames.CodeFamily
open SymPlGH.Even.Record (pointReaders PassReaderNatural)
open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Record

set_option quotPrecheck false
set_option hygiene false in
local notation "SCc" => (RNatCell.cellSorts cell cell.gradeLetterDataOld cell.centreLetterDataOld
  (jCutCompEvery jCutDataEvery C hs finite roots pair S cell))

set_option hygiene false in
local notation "DtD" => (cellCodes cell (RNatCell.sortsLeftD cell (two_lt_two_pow hs) SCc
  (cellsJWholeDiag C hs finite roots pair S cell).1 (cellsJWholeDiag C hs finite roots pair S cell).2.1))

set_option hygiene false in
local notation "HWc" => (cells_j_legs_words_diag jCutDataEvery cellsJWholeDiag C hs finite roots pair S cell)

set_option hygiene false in
local notation "cSc" => (RNatCell.jCutScale (jCutDataEvery C hs finite roots pair S cell))

set_option hygiene false in
local notation "ActC" => (fun (j : Fin 2) x => ((cellsJWholeDiag C hs finite roots pair S cell).2.2.2.1 * cSc) •
  cell.cellLegsAct DtD cell.jHostChartW HWc j x)

set_option maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
/-- **Lemma 15.17(a), the projections of the labels**: at every cell, with the numbering adjoined (at every resolution
of the frame), the labels of each of the two structures of piece labels act on the doubled wire by orthogonal
projections that add up to `1` and commute with the two actions (`LabelProjections`), and the slices of the action are
realisable (their adjoint coaction is actual). -/
theorem pieces_a_labels :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) (j : Fin 2) {Cd : (openedNewCodes DtD L).family.Coords} {k : ℕ}
          (R' : Cd.FrameResolution k),
      LabelProjections R' (Sum.inr (RNatSort.comp j)) (openedPointAction DtD L ActC j)
        (frobPairCarrier (2 ^ s) (openedNewCodes DtD L).V' (openedNewCodes DtD L).W' j) := by
  intro q P Rp D s C hs finite roots pair _ _ S cell L j Cd k R'
  exact labelProjections_of R' (SymPlGH.Assembly.Final.cellsJLegs_placeAction C hs finite roots pair S cell L j) _
    (fun t => cellsJLegs_natural C hs finite roots pair S cell L j t)

set_option maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
/-- **Lemma 15.17(b), the further cut, at every cell**: at every resolution of the frame, the centre selects on the
readers of the piece labels, and a further cut by a label of the centre agrees with the piece on every block that it
meets (`RNatCell.FurtherCutsAgree`). -/
theorem pieces_b_furtherCut :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) {Cd : (openedNewCodes DtD L).family.Coords} {k : ℕ} (R' : Cd.FrameResolution k),
      cell.LegsCentreSelector L R' (openedPointAction DtD L ActC) ∧
        RNatCell.FurtherCutsAgree cell L R' (openedPointAction DtD L ActC) := by
  intro q P Rp D s C hs finite roots pair _ _ S cell L Cd k R'
  refine ⟨by kernel_exact (SymPlGH.Assembly.Final.cellsJReadersSelector C hs finite roots pair S cell L).1 R',
    RNatCell.furtherCutsAgree_of cell L R' _ ?_⟩
  intro hwZ κ hκ a
  subst hκ
  kernel_exact SymPlGH.Assembly.Final.cellsJCentre_placeAction C hs finite roots pair S cell L a

end Cells

/-! ### The residual dimension -/

section Residual

open CategoryTheory MonoidalCategory SymPlGH.TwoSorted SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.Evaluation.Odd.Fine

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

set_option quotPrecheck false
set_option hygiene false in
local notation "CentresOneY" => cellHostCentresOne Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm

set_option maxHeartbeats 4000000 in
/-- **The residual dimension is the block dimension `d` of the host** (clause (R), Lemma 15.17): at the cell, on every
component `o_i` of the unit that acts on the host, the vacuum (the grade-zero algebra cut by `o_i`, with the cut
projection, product, unit and self-passage of the host, `RangeCentre`, whose centre column `μ^* (1 ⊗ Z) μ` is
`d⁻¹` times its projection) is read in signed coordinates as a sum of graded-simple standard superalgebras, all of
dimension `d = hostDB` as vector spaces; and `d` is also the block dimension of the vacuum of the fine cut of the
cell. -/
theorem residualDimension :
    ((Y.hostDB : ℕ) : ℝ) = Y.jFineCut.vacuum.V.dB ∧
    ∀ i, ((CentresOneY).Vr i).e ≠ 0 →
      ((CentresOneY).W i).dB = Y.hostDB ∧ ((CentresOneY).Vr i).dB = (Y.hostDB : ℝ) ∧
      (∀ a, (((CentresOneY).W i).B a).GradedSimple ∧ (((CentresOneY).W i).B a).Standard ∧
        (((CentresOneY).W i).B a).N = Y.hostDB) := by
  refine ⟨Y.hostDB_eq_fineCut Y.jFineCut Y.cellPadUnit_nonempty, fun i hi => ?_⟩
  have h1 : ((CentresOneY).W i).dB = Y.hostDB := (CentresOneY).one i (((CentresOneY).e_eq i) ▸ hi)
  refine ⟨h1, ((CentresOneY).dB_eq i).trans (congrArg (fun n : ℕ => (n : ℝ)) h1), fun a =>
    ⟨((CentresOneY).W i).gradedSimple a,
    ((CentresOneY).W i).standard a, (((CentresOneY).W i).dim a).trans h1⟩⟩

end Residual

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
open SymPlGH.TwoSorted in
/-- **Lemma 15.17**, every part as printed, for every cyclic datum of finite type: a cyclic datum of finite type is
presented, with the same weighted matrix, over a field with a conjugation and the square roots, with finite type
(`exists_rootsPresentation`), and at every cell of such a presentation:
(a) the four equality structures (`pieces_a`), the projections of the piece labels, orthogonal, adding up to `1`,
commuting with the two actions (`pieces_a_labels`), and realisable (`cellsJLegs_actualAdj`);
(b) the grades, the group `Γ₀`, the first count, the Gram of the slices and the partial traces (`pieces_b`), the further
cut (`pieces_b_furtherCut`) and the residual dimension `d` (`residualDimension`);
(c) the algebras of the pieces in signed coordinates (`pieces_c`);
(d) the transport of minimal projections (`pieces_d`). -/
theorem lemma_15_13_full :
    (∀ {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R} {period : ℕ}
      (C : FramedCyclicPresentation D period), C.HasFiniteRawType →
      ∃ (P' : Presentation (q ^ 1) (q ^ 1)) (R' : ResiduePalette P') (D' : FramedProductData P' R')
        (C' : FramedCyclicPresentation D' period),
        D'.ConjugationRoots ∧ C'.HasFiniteRawType ∧ RootsPresentationOf D C D' C') ∧
    type_of% @pieces_a ∧ type_of% @pieces_a_labels ∧ type_of% @SymPlGH.Assembly.OuterJoin.cellsJLegs_actualAdj ∧
    type_of% @pieces_b ∧ type_of% @pieces_b_furtherCut ∧ type_of% @residualDimension ∧ type_of% @pieces_c ∧
    RNatBentWholePieces :=
  ⟨fun C raw => exists_rootsPresentation C raw, pieces_a, @pieces_a_labels,
    @SymPlGH.Assembly.OuterJoin.cellsJLegs_actualAdj, pieces_b, @pieces_b_furtherCut, @residualDimension, @pieces_c,
    pieces_d⟩

end SymPlGH.Paper.Section15
