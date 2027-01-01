module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostSideRealize
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBlockPasses
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJHostChartActual
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedLetterActions
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWordRead
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The turned one-letter actions of the vacuum blocks at the cell through the middle pair (Section 15)

Lemma 15.17 (the half-passages through `V` and `Vᵛ`), Section 15 (the code passes the letter by
its half-passage, then acts on `Wᵛ e` and `eW` in the middle by the `C`-actions), Lemma 15.16 (the caps of the wire),
Lemma 15.17 (the leg `F_b` of a block: the letter of its lift beside the unit state of the other lift,
the vacuum projection and the chart `χ` of the host letters).

At the cell the host word is `[d, dᵛ]⁴` with `d = cw true`, and each vacuum `b` has the block word `[d, dᵛ, d, dᵛ]`.

* `RNatCell.cellUnitWord b`: the unscaled unit `η ι^*` of the vacuum `b`; `RNatCell.cellLiftIncl b`: the inclusion of
  the letter of the lift `b` into its probe;
* `RNatCell.cellChart b`: **the chart of the block `b` into the middle pair** `[dᵛ, d]` (the letters `W Wᵛ`): the
  letter of the lift `b` beside the unscaled unit of the other lift, both included into their probes, then the chart
  `χ` of the host letters on the pad included into `W Wᵛ` (`jHostChartL`); it is actual (`cellChart_actual`);
* `RNatCell.cellRightActD`, `RNatCell.cellLeftActDv`: the caps of `d` with `dᵛ` on `[d, dᵛ, d]` (first two letters)
  and on `[dᵛ, d, dᵛ]` (last two letters), realized as `RecordDatum.rightActD` and `RecordDatum.leftActDv`;
* `RNatCell.cellActD b := (d ◁ cellChart b) ≫ cellRightActD`, `RNatCell.cellActDv b := (cellChart b ▷ dᵛ) ≫
  cellLeftActDv`: the right `C`-action of the block on `d` and the left one on `dᵛ`;
* `RNatCell.cellTurnD b`: **the turned left action on `d`**, the passage of the block through `d` followed by its
  action; realized as the record action after the realized passage `cellBlockPass b true` (`heq_realNat_cellTurnD`);
* `RNatCell.cellTurnDv b`: **the turned right action on `dᵛ`**, the adjoint of the passage of the block through `dᵛ`
  followed by its action; realized after the adjoint of `cellBlockPass b false` (`heq_realNat_cellTurnDv`).
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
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

open scoped Notation.Rn Notation.RLaws Notation.Cfc Notation.YB Notation.RngY Notation.ExtCY_2 Notation.WAY
  Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY Notation.CBaseY Notation.EDagY Notation.EWY Notation.cw
  Notation.VacY Notation.ExtY Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.PassY


/-! ### The chart of a block -/

/-- **The unscaled unit of the vacuum `b`**: the unit of its probe followed by the adjoint of the inclusion of the
letter of the lift. -/
abbrev cellUnitWord (b : Bool) : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ blockWord Y b :=
  InducedCategory.homMk (((ExtCY).side b).probe.unit ≫ (EDagY).adjoint ((VacY) b).ι)

/-- The unit words of the cell are actual. -/
theorem cellUnitWord_actual (b : Bool) : (cellUnitWord Y b).hom ∈ (EActY).actual :=
  ((VacY) b).unit₀_actual

/-- **The inclusion of the letter of the lift `b` into its probe.** -/
abbrev cellLiftIncl (b : Bool) :
    blockWord Y b ⟶ (FreeMonoidalCategory.of (Sum.inr (Sum.inl b)) : Detectors.Alpha.AWords (LObjY)) :=
  ((VacY) b).ιW

/-- The lift inclusions of the cell are actual. -/
theorem cellLiftIncl_actual (b : Bool) : (cellLiftIncl Y b).hom ∈ (EActY).actual :=
  ((VacY) b).actual

/-- The letters `W Wᵛ` as the words of the one-letter lists. -/
abbrev cellPadUnitors : (FreeMonoidalCategory.of (Sum.inl false) ⊗ FreeMonoidalCategory.of (Sum.inl true) :
      Detectors.Alpha.AWords (LObjY)) ⟶ wireListWord Y [false] ⊗ wireListWord Y [true] :=
  (ρ_ _).inv ⊗ₘ (ρ_ _).inv

/-- The pad unitors of the cell are actual. -/
theorem cellPadUnitors_actual : (cellPadUnitors Y).hom ∈ (EActY).actual :=
  actual_tensorHom_cell Y (actual_rightUnitorInv (EActY) _) (actual_rightUnitorInv (EActY) _)

/-- **The chart of the block `b` into the middle pair `W Wᵛ`** (Lemma 15.17): the letter of the lift `b`
beside the unscaled unit of the other lift, both included into their probes, then the chart of the host letters on
the pad included into `W Wᵛ`. -/
def cellChart : (b : Bool) → blockWord Y b ⟶ wireListWord Y [false] ⊗ wireListWord Y [true]
  | true => (ρ_ (blockWord Y true)).inv ≫ (blockWord Y true ◁ cellUnitWord Y false) ≫
      (cellLiftIncl Y true ⊗ₘ cellLiftIncl Y false) ≫ Y.jHostChartL ≫ cellPadUnitors Y
  | false => (λ_ (blockWord Y false)).inv ≫ (cellUnitWord Y true ▷ blockWord Y false) ≫
      (cellLiftIncl Y true ⊗ₘ cellLiftIncl Y false) ≫ Y.jHostChartL ≫ cellPadUnitors Y

/-- **The chart of a block is actual.** -/
theorem cellChart_actual : ∀ b, (cellChart Y b).hom ∈ (EActY).actual
  | true => (EActY).comp_mem (actual_rightUnitorInv (EActY) _) ((EActY).comp_mem
      ((EActY).whiskerLeft_mem _ (cellUnitWord_actual Y false)) ((EActY).comp_mem
        (actual_tensorHom_cell Y (cellLiftIncl_actual Y true) (cellLiftIncl_actual Y false))
        ((EActY).comp_mem (jHostChartL_actual Y) (cellPadUnitors_actual Y))))
  | false => (EActY).comp_mem (ChainData.leftUnitor_inv_actual (act := EActY) _) ((EActY).comp_mem
      ((EActY).whiskerRight_mem _ (cellUnitWord_actual Y true)) ((EActY).comp_mem
        (actual_tensorHom_cell Y (cellLiftIncl_actual Y true) (cellLiftIncl_actual Y false))
        ((EActY).comp_mem (jHostChartL_actual Y) (cellPadUnitors_actual Y))))

/-- **The realized chart of a block** at the record words `[d, dᵛ, d, dᵛ] → [dᵛ, d]`. -/
abbrev cellChartRec (b : Bool) :
    (Rn).OMap [cw true, (Rn).dual (cw true), cw true, (Rn).dual (cw true)] [(Rn).dual (cw true), cw true] :=
  realNat Y N R' X E hK hO (cellChart Y b) (cellChart_actual Y b)

/-! ### The caps of the middle pair -/

/-- The realization list of `d dᵛ d`, bracketed as the source of the right action. -/
theorem rword_rightActD :
    (AlphY).rword (wireListWord Y [true] ⊗ (wireListWord Y [false] ⊗ wireListWord Y [true])) =
      [true, false] ++ [true] := rfl

/-- The realization list of `d`, bracketed as the output of the right action. -/
theorem rword_dR : (AlphY).rword (wireListWord Y [true]) = [] ++ [true] := rfl

/-- The realization list of `dᵛ d dᵛ`, bracketed as the source of the left action. -/
theorem rword_leftActDv :
    (AlphY).rword ((wireListWord Y [false] ⊗ wireListWord Y [true]) ⊗ wireListWord Y [false]) =
      [false] ++ [true, false] := rfl

/-- The realization list of `dᵛ`, bracketed as the output of the left action. -/
theorem rword_dvL : (AlphY).rword (wireListWord Y [false]) = [false] ++ [] := rfl

/-- The cap of `d` with `dᵛ` on the first two letters of `d dᵛ d`, in the words of the wire. -/
abbrev rightWireD : (ExtCY).wordObj ([true, false] ++ [true]) ⟶ (ExtCY).wordObj ([] ++ [true]) :=
  wireTensor Y (capWireT Y) (𝟙 ((ExtCY).wordObj [true]))

/-- The cap of `d` with `dᵛ` on the last two letters of `dᵛ d dᵛ`, in the words of the wire. -/
abbrev leftWireDv : (ExtCY).wordObj ([false] ++ [true, false]) ⟶ (ExtCY).wordObj ([false] ++ []) :=
  wireTensor Y (𝟙 ((ExtCY).wordObj [false])) (capWireT Y)

variable (hcup : cupWire Y ∈ (EActY).actual)

include hcup in
/-- The right wire map on `d` is actual. -/
theorem rightWireD_actual : rightWireD Y ∈ (EActY).actual :=
  wireTensor_actual Y ((EActY).adjoint_mem hcup) ((EActY).id_mem _)

include hcup in
/-- The left wire map on `dᵛ` is actual. -/
theorem leftWireDv_actual : leftWireDv Y ∈ (EActY).actual :=
  wireTensor_actual Y ((EActY).id_mem _) ((EActY).adjoint_mem hcup)

/-- **The right action of the middle pair on `d`** as a map of words over the alphabet of the cell. -/
def cellRightActD : wireListWord Y [true] ⊗ (wireListWord Y [false] ⊗ wireListWord Y [true]) ⟶ wireListWord Y [true] :=
  InducedCategory.homMk ((AlphY).rincl (wireListWord Y [true] ⊗ (wireListWord Y [false] ⊗ wireListWord Y [true])) ≫
    eqToHom (congrArg (ExtCY).wordObj (rword_rightActD Y)) ≫ rightWireD Y ≫
      eqToHom (congrArg (ExtCY).wordObj (rword_dR Y)).symm ≫ (EDagY).adjoint ((AlphY).rincl (wireListWord Y [true])))

/-- **The left action of the middle pair on `dᵛ`** as a map of words over the alphabet of the cell. -/
def cellLeftActDv : (wireListWord Y [false] ⊗ wireListWord Y [true]) ⊗ wireListWord Y [false] ⟶
    wireListWord Y [false] :=
  InducedCategory.homMk ((AlphY).rincl ((wireListWord Y [false] ⊗ wireListWord Y [true]) ⊗ wireListWord Y [false]) ≫
    eqToHom (congrArg (ExtCY).wordObj (rword_leftActDv Y)) ≫ leftWireDv Y ≫
      eqToHom (congrArg (ExtCY).wordObj (rword_dvL Y)).symm ≫
        (EDagY).adjoint ((AlphY).rincl (wireListWord Y [false])))

include hcup in
/-- The right action on `d` is actual. -/
theorem cellRightActD_actual : (cellRightActD Y).hom ∈ (EActY).actual :=
  (EActY).comp_mem ((AlphY).rincl_actual _) ((EActY).comp_mem (ReadWords.eqToHom_mem (EActY) _)
    ((EActY).comp_mem (rightWireD_actual Y hcup) ((EActY).comp_mem (ReadWords.eqToHom_mem (EActY) _)
      ((EActY).adjoint_mem ((AlphY).rincl_actual _)))))

include hcup in
/-- The left action on `dᵛ` is actual. -/
theorem cellLeftActDv_actual : (cellLeftActDv Y).hom ∈ (EActY).actual :=
  (EActY).comp_mem ((AlphY).rincl_actual _) ((EActY).comp_mem (ReadWords.eqToHom_mem (EActY) _)
    ((EActY).comp_mem (leftWireDv_actual Y hcup) ((EActY).comp_mem (ReadWords.eqToHom_mem (EActY) _)
      ((EActY).adjoint_mem ((AlphY).rincl_actual _)))))

/-- The realization of the right action on `d` is `rightWireD` up to the identifications of the
    words. -/
theorem realize_cellRightActD :
    (AlphY).realize (cellRightActD Y).hom =
      eqToHom (congrArg (ExtCY).wordObj (rword_rightActD Y)) ≫ rightWireD Y ≫
        eqToHom (congrArg (ExtCY).wordObj (rword_dR Y)).symm := by
  have hs : (EDagY).adjoint ((AlphY).rincl
      (wireListWord Y [true] ⊗ (wireListWord Y [false] ⊗ wireListWord Y [true]))) ≫
        (AlphY).rincl (wireListWord Y [true] ⊗ (wireListWord Y [false] ⊗ wireListWord Y [true])) = 𝟙 _ :=
    rproj_wire Y ⟨wireListWord_wire Y [true], wireListWord_wire Y [false], wireListWord_wire Y [true]⟩
  have hp : (EDagY).adjoint ((AlphY).rincl (wireListWord Y [true])) ≫ (AlphY).rincl (wireListWord Y [true]) =
      𝟙 _ := rproj_wire Y (wireListWord_wire Y [true])
  show (EDagY).adjoint ((AlphY).rincl _) ≫ ((AlphY).rincl _ ≫ _ ≫ rightWireD Y ≫ _ ≫
    (EDagY).adjoint ((AlphY).rincl (wireListWord Y [true]))) ≫ (AlphY).rincl (wireListWord Y [true]) = _
  simp only [Category.assoc, hp, Category.comp_id]
  exact (reassoc_of% hs) _

/-- The realization of the left action on `dᵛ` is `leftWireDv` up to the identifications of the
    words. -/
theorem realize_cellLeftActDv :
    (AlphY).realize (cellLeftActDv Y).hom =
      eqToHom (congrArg (ExtCY).wordObj (rword_leftActDv Y)) ≫ leftWireDv Y ≫
        eqToHom (congrArg (ExtCY).wordObj (rword_dvL Y)).symm := by
  have hs : (EDagY).adjoint ((AlphY).rincl
      ((wireListWord Y [false] ⊗ wireListWord Y [true]) ⊗ wireListWord Y [false])) ≫
        (AlphY).rincl ((wireListWord Y [false] ⊗ wireListWord Y [true]) ⊗ wireListWord Y [false]) = 𝟙 _ :=
    rproj_wire Y ⟨⟨wireListWord_wire Y [false], wireListWord_wire Y [true]⟩, wireListWord_wire Y [false]⟩
  have hp : (EDagY).adjoint ((AlphY).rincl (wireListWord Y [false])) ≫ (AlphY).rincl (wireListWord Y [false]) =
      𝟙 _ := rproj_wire Y (wireListWord_wire Y [false])
  show (EDagY).adjoint ((AlphY).rincl _) ≫ ((AlphY).rincl _ ≫ _ ≫ leftWireDv Y ≫ _ ≫
    (EDagY).adjoint ((AlphY).rincl (wireListWord Y [false]))) ≫ (AlphY).rincl (wireListWord Y [false]) = _
  simp only [Category.assoc, hp, Category.comp_id]
  exact (reassoc_of% hs) _

variable (hpiv : (Rn).PivotalBends')

include hcup hpiv in
/-- The cap on the first two letters of `d dᵛ d` in the words of the wire is realized as `rightActD`. -/
theorem realWire_rightWireD :
    realWire Y N R' X E hK hO (rightWireD Y) (rightWireD_actual Y hcup) =
      RecordDatum.rightActD (RLaws) (cw true) rfl := by
  have hA := (EActY).adjoint_mem hcup
  have h1 := (EActY).id_mem ((ExtCY).wordObj [true])
  have t := realWire_tensor Y N R' X E hK hO hA h1 (rightWireD_actual Y hcup)
  exact t.trans (RecordDatum.ocast_otensor_congr _ _ (realWire_capWireT Y N R' X E hK hO hpiv hcup hA)
    (realWire_id Y N R' X E hK hO _ h1))

include hcup hpiv in
/-- The cap on the last two letters of `dᵛ d dᵛ` in the words of the wire is realized as `leftActDv`. -/
theorem realWire_leftWireDv :
    realWire Y N R' X E hK hO (leftWireDv Y) (leftWireDv_actual Y hcup) =
      RecordDatum.leftActDv (RLaws) (cw true) rfl := by
  have hA := (EActY).adjoint_mem hcup
  have h1 := (EActY).id_mem ((ExtCY).wordObj [false])
  have t := realWire_tensor Y N R' X E hK hO h1 hA (leftWireDv_actual Y hcup)
  exact t.trans (RecordDatum.ocast_otensor_congr _ _ (realWire_id Y N R' X E hK hO _ h1)
    (realWire_capWireT Y N R' X E hK hO hpiv hcup hA))

include hcup hpiv in
/-- **The right action of the middle pair on `d` is realized as `rightActD`.** -/
theorem heq_realNat_cellRightActD :
    HEq (realNat Y N R' X E hK hO (cellRightActD Y) (cellRightActD_actual Y hcup))
      (RecordDatum.rightActD (RLaws) (cw true) rfl) := by
  have e := ocast_realNat_eq_realWire Y N R' X E hK hO (cellRightActD Y) (cellRightActD_actual Y hcup)
    (rword_rightActD Y) (rword_dR Y) _ (rightWireD_actual Y hcup) (realize_cellRightActD Y)
  exact (RecordDatum.heq_ocast _ _ _).symm.trans (heq_of_eq (e.trans (realWire_rightWireD Y N R' X E hK hO hcup hpiv)))

include hcup hpiv in
/-- **The left action of the middle pair on `dᵛ` is realized as `leftActDv`.** -/
theorem heq_realNat_cellLeftActDv :
    HEq (realNat Y N R' X E hK hO (cellLeftActDv Y) (cellLeftActDv_actual Y hcup))
      (RecordDatum.leftActDv (RLaws) (cw true) rfl) := by
  have e := ocast_realNat_eq_realWire Y N R' X E hK hO (cellLeftActDv Y) (cellLeftActDv_actual Y hcup)
    (rword_leftActDv Y) (rword_dvL Y) _ (leftWireDv_actual Y hcup) (realize_cellLeftActDv Y)
  exact (RecordDatum.heq_ocast _ _ _).symm.trans
    (heq_of_eq (e.trans (realWire_leftWireDv Y N R' X E hK hO hcup hpiv)))

/-! ### The actions of a block through its chart -/

/-- The realization of an actual map depends only on the map. -/
theorem realNat_of_eq {V W : Detectors.Alpha.AWords (LObjY)} {g g' : V ⟶ W} (e : g = g')
    (hg : g.hom ∈ (EActY).actual) (hg' : g'.hom ∈ (EActY).actual) :
    realNat Y N R' X E hK hO g hg = realNat Y N R' X E hK hO g' hg' := by
  subst e
  rfl

/-- **The right `C`-action of the block `b` on the letter `d`**: the chart on the block, then the cap of `d` with
`dᵛ`. -/
abbrev cellActD (b : Bool) : wireListWord Y [true] ⊗ blockWord Y b ⟶ wireListWord Y [true] :=
  (wireListWord Y [true] ◁ cellChart Y b) ≫ cellRightActD Y

/-- **The left `C`-action of the block `b` on the letter `dᵛ`**: the chart on the block, then the cap of `d` with
`dᵛ`. -/
abbrev cellActDv (b : Bool) : blockWord Y b ⊗ wireListWord Y [false] ⟶ wireListWord Y [false] :=
  (cellChart Y b ▷ wireListWord Y [false]) ≫ cellLeftActDv Y

/-- **The turned left action of a block on the letter `d`**: the passage of the block through `d`, then its
action. -/
abbrev cellTurnD (b : Bool) : blockWord Y b ⊗ wireListWord Y [true] ⟶ wireListWord Y [true] :=
  blockPassMap Y b true ≫ cellActD Y b

/-- **The turned right action of a block on the letter `dᵛ`**: the return of the block over `dᵛ` (the adjoint of its
passage through `dᵛ`), then its action. -/
abbrev cellTurnDv (b : Bool) : wireListWord Y [false] ⊗ blockWord Y b ⟶ wireListWord Y [false] :=
  (Detectors.Alpha.AWords.dagger (EDagY) (LObjY)).adjoint (blockPassMap Y b false) ≫ cellActDv Y b

omit hpiv in
include hcup in
/-- The actions on `d` are actual. -/
theorem cellActD_actual (b : Bool) : (cellActD Y b).hom ∈ (EActY).actual :=
  (EActY).comp_mem ((EActY).whiskerLeft_mem _ (cellChart_actual Y b)) (cellRightActD_actual Y hcup)

omit hpiv in
include hcup in
/-- The actions on `dᵛ` are actual. -/
theorem cellActDv_actual (b : Bool) : (cellActDv Y b).hom ∈ (EActY).actual :=
  (EActY).comp_mem ((EActY).whiskerRight_mem _ (cellChart_actual Y b)) (cellLeftActDv_actual Y hcup)

omit hpiv in
include hcup in
/-- The turned actions on `d` are actual. -/
theorem cellTurnD_actual (b : Bool) : (cellTurnD Y b).hom ∈ (EActY).actual :=
  (EActY).comp_mem (blockPassMap_actual Y b true) (cellActD_actual Y hcup b)

omit hpiv in
include hcup in
/-- The turned actions on `dᵛ` are actual. -/
theorem cellTurnDv_actual (b : Bool) : (cellTurnDv Y b).hom ∈ (EActY).actual :=
  (EActY).comp_mem (blockPassMap_adjoint_actual Y b false) (cellActDv_actual Y hcup b)

include hcup hpiv in
/-- **The right `C`-action of a block on `d` is realized as the record action** `(d ◁ F_b) ≫ rightActD` with the
realized chart `F_b`. -/
theorem heq_realNat_cellActD (b : Bool) :
    HEq (realNat Y N R' X E hK hO (cellActD Y b) (cellActD_actual Y hcup b))
      (RecordDatum.ocomp (RLaws) (RecordDatum.rightActD (RLaws) (cw true) rfl)
        (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) [cw true]) (cellChartRec Y N R' X E hK hO b))) := by
  have hC := cellChart_actual Y b
  have hW : (wireListWord Y [true] ◁ cellChart Y b).hom ∈ (EActY).actual := (EActY).whiskerLeft_mem _ hC
  have hR := cellRightActD_actual Y hcup
  have s2 := (ocomp_realNat Y N R' X E hK hO hW hR).symm
  have h0 : InducedCategory.Hom.hom (𝟙 (wireListWord Y [true])) ∈ (EActY).actual := (EActY).id_mem _
  have s3 := (realNat_of_eq Y N R' X E hK hO (MonoidalCategory.id_tensorHom _ _).symm hW
    (actual_tensorHom_cell Y h0 hC)).trans (realNat_tensorHom Y N R' X E hK hO h0 hC)
  refine (heq_of_eq s2).trans ?_
  refine RecordDatum.heq_ocomp (cellWord_tensor Y N R' X E _ _).symm (cellWord_tensor Y N R' X E _ _).symm rfl
    (heq_realNat_cellRightActD Y N R' X E hK hO hcup hpiv) ?_
  refine (heq_of_eq s3).trans ((RecordDatum.heq_ocast _ _ _).trans ?_)
  exact RecordDatum.heq_otensor rfl rfl rfl rfl (heq_of_eq (realNat_id_wireSingle Y N R' X E hK hO true)) HEq.rfl

include hcup hpiv in
/-- **The left `C`-action of a block on `dᵛ` is realized as the record action** `(F_b ▷ dᵛ) ≫ leftActDv` with the
realized chart `F_b`. -/
theorem heq_realNat_cellActDv (b : Bool) :
    HEq (realNat Y N R' X E hK hO (cellActDv Y b) (cellActDv_actual Y hcup b))
      (RecordDatum.ocomp (RLaws) (RecordDatum.leftActDv (RLaws) (cw true) rfl)
        (RecordDatum.otensor (RLaws) (cellChartRec Y N R' X E hK hO b) (RecordDatum.oid (RLaws) [cw false]))) := by
  have hC := cellChart_actual Y b
  have hW : (cellChart Y b ▷ wireListWord Y [false]).hom ∈ (EActY).actual := (EActY).whiskerRight_mem _ hC
  have hL := cellLeftActDv_actual Y hcup
  have s2 := (ocomp_realNat Y N R' X E hK hO hW hL).symm
  have h0 : InducedCategory.Hom.hom (𝟙 (wireListWord Y [false])) ∈ (EActY).actual := (EActY).id_mem _
  have s3 := (realNat_of_eq Y N R' X E hK hO (MonoidalCategory.tensorHom_id _ _).symm hW
    (actual_tensorHom_cell Y hC h0)).trans (realNat_tensorHom Y N R' X E hK hO hC h0)
  refine (heq_of_eq s2).trans ?_
  refine RecordDatum.heq_ocomp (cellWord_tensor Y N R' X E _ _).symm (cellWord_tensor Y N R' X E _ _).symm rfl
    (heq_realNat_cellLeftActDv Y N R' X E hK hO hcup hpiv) ?_
  refine (heq_of_eq s3).trans ((RecordDatum.heq_ocast _ _ _).trans ?_)
  exact RecordDatum.heq_otensor rfl rfl rfl rfl HEq.rfl (heq_of_eq (realNat_id_wireSingle Y N R' X E hK hO false))

include hcup hpiv in
/-- **The turned left action of a block on `d` is realized as the record action after the realized passage**
(Lemma 15.17): `ρ_b ∘ r_b` with `r_b` the realized passage `cellBlockPass b true` of the block through `d`. -/
theorem heq_realNat_cellTurnD (b : Bool) :
    HEq (realNat Y N R' X E hK hO (cellTurnD Y b) (cellTurnD_actual Y hcup b))
      (RecordDatum.ocomp (RLaws) (RecordDatum.ocomp (RLaws) (RecordDatum.rightActD (RLaws) (cw true) rfl)
          (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) [cw true]) (cellChartRec Y N R' X E hK hO b)))
        (cellBlockPass Y N R' X E hK hO b true)) := by
  have hg := blockPassMap_actual Y b true
  have s := (ocomp_realNat Y N R' X E hK hO hg (cellActD_actual Y hcup b)).symm
  refine (heq_of_eq s).trans ?_
  refine RecordDatum.heq_ocomp (cellWord_tensor Y N R' X E _ _).symm (cellWord_tensor Y N R' X E _ _).symm rfl
    (heq_realNat_cellActD Y N R' X E hK hO hcup hpiv b) ?_
  exact (RecordDatum.heq_ocast _ _ _).symm.trans (heq_of_eq (cellBlockPass_eq_ocast Y N R' X E hK hO b true).symm)

set_option maxHeartbeats 800000

include hcup hpiv in
/-- **The turned right action of a block on `dᵛ` is realized as the record action after the realized return**
(Lemma 15.17 and Section 15, the opposite action and the right trace): `λ_b ∘ r_b^*` with `r_b` the
realized passage `cellBlockPass b
false` of the block through `dᵛ`. -/
theorem heq_realNat_cellTurnDv (b : Bool) :
    HEq (realNat Y N R' X E hK hO (cellTurnDv Y b) (cellTurnDv_actual Y hcup b))
      (RecordDatum.ocomp (RLaws) (RecordDatum.ocomp (RLaws) (RecordDatum.leftActDv (RLaws) (cw true) rfl)
          (RecordDatum.otensor (RLaws) (cellChartRec Y N R' X E hK hO b) (RecordDatum.oid (RLaws) [cw false])))
        (RecordDatum.oadj (RLaws) (cellBlockPass Y N R' X E hK hO b false))) := by
  have hg := blockPassMap_adjoint_actual Y b false
  have s := (ocomp_realNat Y N R' X E hK hO hg (cellActDv_actual Y hcup b)).symm
  have e6 := oadj_realNat Y N R' X E hK hO (blockPassMap_actual Y b false) hg
  have hc : ∀ {u v u' v' : List (Fin (Rn).letters)} (hu : u = u') (hv : v = v') (f : (Rn).OMap u v),
      HEq (RecordDatum.oadj (RLaws) (RecordDatum.ocast (Rn) hu hv f)) (RecordDatum.oadj (RLaws) f) := by
    intro u v u' v' hu hv f
    subst hu hv
    rfl
  have e7 : HEq (RecordDatum.oadj (RLaws) (cellBlockPass Y N R' X E hK hO b false))
      (RecordDatum.oadj (RLaws) (realNat Y N R' X E hK hO (blockPassMap Y b false) (blockPassMap_actual Y b false))) :=
    (heq_of_eq (congrArg (RecordDatum.oadj (RLaws)) (cellBlockPass_eq_ocast Y N R' X E hK hO b false))).trans
      (hc _ _ _)
  refine (heq_of_eq s).trans ?_
  refine RecordDatum.heq_ocomp (cellWord_tensor Y N R' X E _ _).symm (cellWord_tensor Y N R' X E _ _).symm rfl
    (heq_realNat_cellActDv Y N R' X E hK hO hcup hpiv b) ?_
  exact (heq_of_eq e6.symm).trans e7.symm

set_option maxHeartbeats 400000

end RNatCell

set_option maxHeartbeats 200000

end SymPlGH.Evaluation.Odd.Record
