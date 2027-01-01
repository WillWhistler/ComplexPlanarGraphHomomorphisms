module

public import SymPlGH.Evaluation.Odd.Record.PassMirrorMateTwist
public import SymPlGH.Evaluation.Odd.Record.Cell.CellChartHchart
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The mirror of the passages of the blocks of the cell at every vacuum (Lemmas 15.16 and 15.17)

Lemmas 15.16 and 15.17.

When the bends of the realized passages of a block of the cell through `d` and `dᵛ` through the cap of the letters
and the nested cap of the block agree, the adjoint of the bend of the adjoint of the realized passage through `dᵛ`,
for the pairings of the letters by their cups and caps, is the realized passage through `d`
(`RNatCell.cellPassMirror_obend`); the identity holds at the bent datum, which differs only in its coupons
(`RNatCell.cellPassMirror_obend_bend`). Since the pairings of the letters are fixed by every slot twist, the mirror of
the passages holds at every vacuum whose passages are slot twists of the realized passages
(`RNatCell.cellPassMirror_vacua`): the input `hpass` of `RecordDatum.RecordVacua.turnBlockMirrorSame_of_parts`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RNatCell

open SymPlGH.Even.Record

open scoped Notation.Rn Notation.RLaws Notation.Rb_3 Notation.lawsb_3 Notation.cw Notation.B4

set_option hygiene false in
set_option quotPrecheck false in
local notation "B4b" => [cw true, (Rb).dual (cw true), cw true, (Rb).dual (cw true)]

open scoped Notation.DW_EW_etc Notation.O₁n Notation.O₂n Notation.PBn Notation.O₁b_O₂b Notation.PBb

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

/-- **The realized passage of the block `b` through `d`**, on the letters of the block word. -/
abbrev cellPassD₀ (b : Bool) : (Rn).OMap ((B4) ++ [cw true]) ([cw true] ++ (B4)) :=
  cellBlockPass Y N R' X E hK hO b true

/-- **The realized passage of the block `b` through `dᵛ`**, on the letters of the block word. -/
abbrev cellPassDv₀ (b : Bool) : (Rn).OMap ((B4) ++ [(Rn).dual (cw true)]) ([(Rn).dual (cw true)] ++ (B4)) :=
  cellBlockPass Y N R' X E hK hO b false

variable (snake : (Rn).Snake) (b : Bool) (hN : ∀ x, CellNatural Y N R' X E (blockPassMap Y b x))

include hN in
set_option maxHeartbeats 800000 in
/-- **The mirror of the realized passages of a block as an identity of opened maps** (Lemmas 15.16 and 15.17): when
the bends of the realized passages through `d` and `dᵛ` through the cap of the letters and the nested cap of the
block agree, the adjoint of the bend of the adjoint of the passage through `dᵛ` is the passage through `d`. -/
theorem cellPassMirror_obend
    (hG : ((RecordDatum.wordDagger (RLaws)).adjoint (show BW ⊗ DW ⟶ DW ⊗ BW from
        RecordDatum.wordRd (RLaws) (cellBlockPass Y N R' X E hK hO b true)) ▷ (EW ⊗ BW)) ≫
        (𝟙 _ ⊗≫ BW ◁ ((O₂n).P.evaluation' ▷ BW) ⊗≫ (PBn).P.evaluation') =
      ((DW ⊗ BW) ◁ (RecordDatum.wordDagger (RLaws)).adjoint (show BW ⊗ EW ⟶ EW ⊗ BW from
        RecordDatum.wordRd (RLaws) (cellBlockPass Y N R' X E hK hO b false))) ≫
        (𝟙 _ ⊗≫ DW ◁ ((PBn).P.evaluation' ▷ EW) ⊗≫ (O₂n).P.evaluation')) :
    RecordDatum.oadj (RLaws) (RecordDatum.OPairing.obend ((O₂n).tensor (PBn)) ((PBn).tensor (O₂n))
      (RecordDatum.oadj (RLaws) (cellPassDv₀ Y N R' X E hK hO b))) = cellPassD₀ Y N R' X E hK hO b :=
  RecordDatum.OPairing.passMirror_obend (O₁n) (O₂n) (cD := cellPassD₀ Y N R' X E hK hO b)
    (cDv := cellPassDv₀ Y N R' X E hK hO b) (obimod_cellBlockPass Y N R' X E hK hO b true (hN true))
    (obimod_cellBlockPass Y N R' X E hK hO b false (hN false)) hG

include hN in
set_option maxHeartbeats 800000 in
/-- **The mirror of the realized passages of a block at the bent datum**, which differs from the datum with the wire
only in its coupons. -/
theorem cellPassMirror_obend_bend
    (hG : ((RecordDatum.wordDagger (RLaws)).adjoint (show BW ⊗ DW ⟶ DW ⊗ BW from
        RecordDatum.wordRd (RLaws) (cellBlockPass Y N R' X E hK hO b true)) ▷ (EW ⊗ BW)) ≫
        (𝟙 _ ⊗≫ BW ◁ ((O₂n).P.evaluation' ▷ BW) ⊗≫ (PBn).P.evaluation') =
      ((DW ⊗ BW) ◁ (RecordDatum.wordDagger (RLaws)).adjoint (show BW ⊗ EW ⟶ EW ⊗ BW from
        RecordDatum.wordRd (RLaws) (cellBlockPass Y N R' X E hK hO b false))) ≫
        (𝟙 _ ⊗≫ DW ◁ ((PBn).P.evaluation' ▷ EW) ⊗≫ (O₂n).P.evaluation')) :
    RecordDatum.oadj (lawsb) (RecordDatum.OPairing.obend ((O₂b).tensor (PBb)) ((PBb).tensor (O₂b))
      (RecordDatum.oadj (lawsb) (cellPassDv₀ Y N R' X E hK hO b))) = cellPassD₀ Y N R' X E hK hO b := by
  kernel_exact cellPassMirror_obend Y N R' X E hK hO snake b hN hG

set_option maxHeartbeats 800000 in
/-- **The mirror of the passages of the blocks at every vacuum of the bent datum** (Lemmas 15.16 and 15.17): for block
data whose passages at each vacuum `v` are the slot twists by `sh v` of the realized passages (as `RNatCell.bentPassD`,
`RNatCell.bentPassDv` are, by `RecordDatum.SlotOrbit.mapAt`), when the bends of the realized passages agree, the adjoint
of the mate of the adjoint of the passage through `dᵛ` is the passage through `d`, for the pairings of the letters by
their cups and caps (the input `hpass` of `RecordDatum.RecordVacua.turnBlockMirrorSame_of_parts`). -/
theorem cellPassMirror_vacua (hN : ∀ b x, CellNatural Y N R' X E (blockPassMap Y b x))
    (hG : ∀ b, ((RecordDatum.wordDagger (RLaws)).adjoint (show BW ⊗ DW ⟶ DW ⊗ BW from
        RecordDatum.wordRd (RLaws) (cellBlockPass Y N R' X E hK hO b true)) ▷ (EW ⊗ BW)) ≫
        (𝟙 _ ⊗≫ BW ◁ ((O₂n).P.evaluation' ▷ BW) ⊗≫ (PBn).P.evaluation') =
      ((DW ⊗ BW) ◁ (RecordDatum.wordDagger (RLaws)).adjoint (show BW ⊗ EW ⟶ EW ⊗ BW from
        RecordDatum.wordRd (RLaws) (cellBlockPass Y N R' X E hK hO b false))) ≫
        (𝟙 _ ⊗≫ DW ◁ ((PBn).P.evaluation' ▷ EW) ⊗≫ (O₂n).P.evaluation'))
    {Xv : RecordDatum.RecordVacua (lawsb)} (B : Xv.BlockLetterActs (cw true)) (sh : Xv.V → (Rb).Perms)
    (hpD : ∀ v b, B.passD v b = RecordDatum.otwist (lawsb) (sh v) (cellPassD₀ Y N R' X E hK hO b))
    (hpDv : ∀ v b, B.passDv v b = RecordDatum.otwist (lawsb) (sh v) (cellPassDv₀ Y N R' X E hK hO b))
    (v : Xv.V) (b : Bool) :
    mateAdjoint (RecordDatum.wordDagger (lawsb))
      (@ExactPairing.tensor (RecordDatum.WordCat (lawsb)) _ _ _ _ _ _ (O₂b).P
        (@ExactPairing.tensor (RecordDatum.WordCat (lawsb)) _ _ _ _ _ _
          (@ExactPairing.tensor (RecordDatum.WordCat (lawsb)) _ _ _ _ _ _ (O₁b).P (O₂b).P)
          (@ExactPairing.tensor (RecordDatum.WordCat (lawsb)) _ _ _ _ _ _ (O₁b).P (O₂b).P)))
      (@ExactPairing.tensor (RecordDatum.WordCat (lawsb)) _ _ _ _ _ _
        (@ExactPairing.tensor (RecordDatum.WordCat (lawsb)) _ _ _ _ _ _
          (@ExactPairing.tensor (RecordDatum.WordCat (lawsb)) _ _ _ _ _ _ (O₁b).P (O₂b).P)
          (@ExactPairing.tensor (RecordDatum.WordCat (lawsb)) _ _ _ _ _ _ (O₁b).P (O₂b).P)) (O₂b).P)
      ((RecordDatum.wordDagger (lawsb)).adjoint (show (⟨B4b⟩ : RecordDatum.WordCat (lawsb)) ⊗ ⟨[(Rb).dual (cw true)]⟩ ⟶
          (⟨[(Rb).dual (cw true)]⟩ : RecordDatum.WordCat (lawsb)) ⊗ ⟨B4b⟩ from
        RecordDatum.wordRd (lawsb) (B.passDv v b))) =
      (RecordDatum.wordRd (lawsb) (B.passD v b) : (⟨B4b⟩ : RecordDatum.WordCat (lawsb)) ⊗ ⟨[cw true]⟩ ⟶
        (⟨[cw true]⟩ : RecordDatum.WordCat (lawsb)) ⊗ ⟨B4b⟩) :=
  RecordDatum.RecordVacua.passMirror_vacua B (O₁b) (O₂b) sh
    (fun v => RecordDatum.OPairing.fixed_ofLetter (laws := lawsb) (snake_bend N R' X E snake) (cw true) (sh v))
    (fun v => RecordDatum.OPairing.fixed_dualLetter (laws := lawsb) (snake_bend N R' X E snake) (d := cw true) rfl
      (sh v))
    (cellPassD₀ Y N R' X E hK hO) (cellPassDv₀ Y N R' X E hK hO)
    (fun b => obimod_toBend N R' X E (obimod_cellBlockPass Y N R' X E hK hO b false (hN b false)))
    (fun b => cellPassMirror_obend_bend Y N R' X E hK hO snake b (hN b) (hG b)) hpD hpDv v b

end RNatCell

end SymPlGH.Evaluation.Odd.Record
