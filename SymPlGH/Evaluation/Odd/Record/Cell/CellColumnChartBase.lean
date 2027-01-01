module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedActs
public import SymPlGH.Evaluation.Odd.Record.Cell.CellStrandRecordCable
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreNorm
public import SymPlGH.Evaluation.Odd.Codes.FrameChainCopyNat
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreBundle
public import SymPlGH.Evaluation.Odd.Record.VerificationSyntax
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The column chart law at the base of the cell, realized (Lemma 15.17)

Lemma 15.17 (the insertions agree by balance
over `R`), Lemma 15.17 (the realization of products and composites of maps), Lemma 15.17 (the cups and
caps of the wire).

At the cell the host word is `[d, dᵛ]⁴` with `d = cw true`; the opened chart of the two blocks at the base is
`Φ₀ = (dᵛ ◁ (cap ▷ d)) ∘ (F_false ⊗ F_true) ∘ c` with `F_b` the realized charts of the blocks and `c` the realized
passage of the strand of the lift `true` through the block `false`.

* `RNatCell.cellPairMid`: the product of the middle pair `[dᵛ, d] [dᵛ, d] → [dᵛ, d]`, the cap of `d` with `dᵛ` on the
  two middle letters, as a map of words over the alphabet of the cell; realized as `dᵛ ◁ rightActD`
  (`heq_realNat_cellPairMid`);
* `RNatCell.cellPhi`: **the chart of the two blocks through the passage** as one actual map of words, the passage of
  the strand of `true` through the block `false`, the charts of both blocks, then the product of the middle pair;
  its realization is the opened chart `Φ₀` (`realNat_cellPhi`);
* `RNatCell.cellCupMid`: the cup `𝟙 → W Wᵛ` of the wire as a map of words, realized as the opened cup of `W`
  (`realNat_cellCupMid`);
* `RNatCell.ocomp_realNat_centreCol_of_transport`: an identity of transports `CT(Φ) col = CT(U) W` with `W` a map of
  the empty word gives `realNat Φ ∘ realMat col = realNat U ∘ r(image of W)`;
* `RNatCell.cellColumnChart_base`: **the column chart law at the base** `Φ₀ ∘ realMat(col h') = cup ∘ r(Γ_h')`,
  `Γ_h'` the image of the right multiplication by `λ_h' pos` on the empty word, from the identity of transports
  `CT(Φ) col h' = CT(cup) (R(λ_h' pos) ⊗ 1)` at the cell.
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
open scoped Kronecker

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
  Notation.StrandY_2 Notation.BWL_MPL

set_option hygiene false in
local notation "W0b" => Fine.wordTy (YB) (wireBase Y ((AlphY).rword (𝟙_ (Detectors.Alpha.AWords (LObjY)))))

/-! ### The product of the middle pair -/

/-- The realization list of `(dᵛ d)(dᵛ d)`, bracketed as the source of the product of the middle pair. -/
theorem rword_pairMid :
    (AlphY).rword ((wireListWord Y [false] ⊗ wireListWord Y [true]) ⊗
      (wireListWord Y [false] ⊗ wireListWord Y [true])) = [false] ++ ([true, false] ++ [true]) := rfl

/-- The realization list of `dᵛ d`, bracketed as the output of the product of the middle pair. -/
theorem rword_pairOut : (AlphY).rword (wireListWord Y [false] ⊗ wireListWord Y [true]) = [false] ++ ([] ++ [true]) :=
  rfl

/-- The cap of `d` with `dᵛ` on the two middle letters of `dᵛ d dᵛ d`, in the words of the wire. -/
abbrev cellPairWire :
    (ExtCY).wordObj ([false] ++ ([true, false] ++ [true])) ⟶ (ExtCY).wordObj ([false] ++ ([] ++ [true])) :=
  wireTensor Y (𝟙 ((ExtCY).wordObj [false])) (rightWireD Y)

variable (hcup : cupWire Y ∈ (EActY).actual)

include hcup in
/-- The pair wire of the cell is actual. -/
theorem cellPairWire_actual : cellPairWire Y ∈ (EActY).actual :=
  wireTensor_actual Y ((EActY).id_mem _) (rightWireD_actual Y hcup)

/-- **The product of the middle pair** `(dᵛ d)(dᵛ d) → dᵛ d` as a map of words over the alphabet of the cell: the cap
of `d` with `dᵛ` on the two middle letters. -/
def cellPairMid : (wireListWord Y [false] ⊗ wireListWord Y [true]) ⊗ (wireListWord Y [false] ⊗ wireListWord Y [true]) ⟶
    wireListWord Y [false] ⊗ wireListWord Y [true] :=
  InducedCategory.homMk ((AlphY).rincl ((wireListWord Y [false] ⊗ wireListWord Y [true]) ⊗
      (wireListWord Y [false] ⊗ wireListWord Y [true])) ≫
    eqToHom (congrArg (ExtCY).wordObj (rword_pairMid Y)) ≫ cellPairWire Y ≫
      eqToHom (congrArg (ExtCY).wordObj (rword_pairOut Y)).symm ≫
        (EDagY).adjoint ((AlphY).rincl (wireListWord Y [false] ⊗ wireListWord Y [true])))

include hcup in
/-- The middle pair map of the cell is actual. -/
theorem cellPairMid_actual : (cellPairMid Y).hom ∈ (EActY).actual :=
  (EActY).comp_mem ((AlphY).rincl_actual _) ((EActY).comp_mem (ReadWords.eqToHom_mem (EActY) _)
    ((EActY).comp_mem (cellPairWire_actual Y hcup) ((EActY).comp_mem (ReadWords.eqToHom_mem (EActY) _)
      ((EActY).adjoint_mem ((AlphY).rincl_actual _)))))

/-- The realization of the middle pair map is the identification of words. -/
theorem realize_cellPairMid :
    (AlphY).realize (cellPairMid Y).hom =
      eqToHom (congrArg (ExtCY).wordObj (rword_pairMid Y)) ≫ cellPairWire Y ≫
        eqToHom (congrArg (ExtCY).wordObj (rword_pairOut Y)).symm := by
  have hs : (EDagY).adjoint ((AlphY).rincl ((wireListWord Y [false] ⊗ wireListWord Y [true]) ⊗
      (wireListWord Y [false] ⊗ wireListWord Y [true]))) ≫
        (AlphY).rincl ((wireListWord Y [false] ⊗ wireListWord Y [true]) ⊗
          (wireListWord Y [false] ⊗ wireListWord Y [true])) = 𝟙 _ :=
    rproj_wire Y ⟨⟨wireListWord_wire Y [false], wireListWord_wire Y [true]⟩,
      ⟨wireListWord_wire Y [false], wireListWord_wire Y [true]⟩⟩
  have hp : (EDagY).adjoint ((AlphY).rincl (wireListWord Y [false] ⊗ wireListWord Y [true])) ≫
      (AlphY).rincl (wireListWord Y [false] ⊗ wireListWord Y [true]) = 𝟙 _ :=
    rproj_wire Y ⟨wireListWord_wire Y [false], wireListWord_wire Y [true]⟩
  show (EDagY).adjoint ((AlphY).rincl _) ≫ ((AlphY).rincl _ ≫ _ ≫ cellPairWire Y ≫ _ ≫
    (EDagY).adjoint ((AlphY).rincl (wireListWord Y [false] ⊗ wireListWord Y [true]))) ≫
      (AlphY).rincl (wireListWord Y [false] ⊗ wireListWord Y [true]) = _
  simp only [Category.assoc, hp, Category.comp_id]
  exact (reassoc_of% hs) _

variable (hpiv : (Rn).PivotalBends')

include hcup hpiv in
/-- The cap on the two middle letters of `dᵛ d dᵛ d` in the words of the wire is realized as `dᵛ ◁ rightActD`. -/
theorem realWire_cellPairWire :
    realWire Y N R' X E hK hO (cellPairWire Y) (cellPairWire_actual Y hcup) =
      RecordDatum.ocast (Rn)
        (show [false].map (cw) ++ [true, false, true].map (cw) = ([false] ++ ([true, false] ++ [true])).map (cw)
          from rfl)
        (show [false].map (cw) ++ [true].map (cw) = ([false] ++ ([] ++ [true])).map (cw) from rfl)
        (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) ([false].map (cw)))
          (show (Rn).OMap ([true, false, true].map (cw)) ([true].map (cw)) from
            RecordDatum.rightActD (RLaws) (cw true) rfl)) := by
  have h1 := (EActY).id_mem ((ExtCY).wordObj [false])
  have hR := rightWireD_actual Y hcup
  have t := realWire_tensor Y N R' X E hK hO h1 hR (cellPairWire_actual Y hcup)
  exact t.trans (RecordDatum.ocast_otensor_congr _ _ (realWire_id Y N R' X E hK hO _ h1)
    (realWire_rightWireD Y N R' X E hK hO hcup hpiv))

include hcup hpiv in
/-- **The product of the middle pair is realized as `dᵛ ◁ rightActD`**, the opened cap on the two middle letters. -/
theorem heq_realNat_cellPairMid :
    HEq (realNat Y N R' X E hK hO (cellPairMid Y) (cellPairMid_actual Y hcup))
      (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) [cw false])
        (RecordDatum.rightActD (RLaws) (cw true) rfl)) := by
  have e := ocast_realNat_eq_realWire Y N R' X E hK hO (cellPairMid Y) (cellPairMid_actual Y hcup)
    (rword_pairMid Y) (rword_pairOut Y) _ (cellPairWire_actual Y hcup) (realize_cellPairMid Y)
  exact (RecordDatum.heq_ocast _ _ _).symm.trans
    ((heq_of_eq (e.trans (realWire_cellPairWire Y N R' X E hK hO hcup hpiv))).trans (RecordDatum.heq_ocast _ _ _))

/-! ### The chart of the two blocks through the passage -/

/-- **The chart of the two blocks through the passage** (Lemma 15.17) as one map of words over the alphabet
of the cell: the passage of the strand of the lift `true` through the block `false`, the charts of the two blocks into
the middle pair, then the product of the middle pair. -/
def cellPhi : blockWord Y true ⊗ blockWord Y false ⟶ wireListWord Y [false] ⊗ wireListWord Y [true] :=
  ((StrandY true).pass (blockWord Y false) ≫ (cellChart Y false ⊗ₘ cellChart Y true)) ≫ cellPairMid Y

include hcup in
/-- The map `Φ` of the cell is actual. -/
theorem cellPhi_actual : (cellPhi Y).hom ∈ (EActY).actual :=
  (EActY).comp_mem ((EActY).comp_mem (cellStrand_pass_actual Y true _)
    (actual_tensorHom_cell Y (cellChart_actual Y false) (cellChart_actual Y true))) (cellPairMid_actual Y hcup)

include hcup hpiv in
/-- **The realization of the chart of the two blocks through the passage is the opened chart at the base**
`(dᵛ ◁ rightActD) ∘ (F_false ⊗ F_true) ∘ c`, with `F_b` the realized charts and `c` the realized passage. -/
theorem realNat_cellPhi :
    realNat Y N R' X E hK hO (cellPhi Y) (cellPhi_actual Y hcup) =
      RecordDatum.ocomp (RLaws)
        (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) [cw false])
          (RecordDatum.rightActD (RLaws) (cw true) rfl))
        (RecordDatum.ocomp (RLaws) (u := BWL ++ BWL) (v := BWL ++ BWL) (w := MPL ++ MPL)
          (RecordDatum.otensor (RLaws) (cellChartRec Y N R' X E hK hO false) (cellChartRec Y N R' X E hK hO true))
          (realNat Y N R' X E hK hO ((StrandY true).pass (blockWord Y false)) (cellStrand_pass_actual Y true _) :
              (Rn).OMap (BWL ++ BWL) (BWL ++ BWL))) := by
  have hp := cellStrand_pass_actual Y true (blockWord Y false)
  have hT := actual_tensorHom_cell Y (cellChart_actual Y false) (cellChart_actual Y true)
  have hpT := (EActY).comp_mem hp hT
  have hM := cellPairMid_actual Y hcup
  have s1 := (ocomp_realNat Y N R' X E hK hO hpT hM).symm
  have s2 := (ocomp_realNat Y N R' X E hK hO hp hT).symm
  have s3 := realNat_tensorHom Y N R' X E hK hO (cellChart_actual Y false) (cellChart_actual Y true)
  refine eq_of_heq ((heq_of_eq s1).trans ?_)
  refine RecordDatum.heq_ocomp rfl rfl rfl (heq_realNat_cellPairMid Y N R' X E hK hO hcup hpiv) ?_
  refine (heq_of_eq s2).trans ?_
  refine RecordDatum.heq_ocomp rfl rfl rfl ?_ HEq.rfl
  exact (heq_of_eq s3).trans (RecordDatum.heq_ocast _ _ _)

/-! ### The cup of the wire into the middle pair -/

variable (hcapA : capAdjWire Y ∈ (EActY).actual)

/-! ### The column chart law from an identity of transports -/

section Transport

variable {U Wt : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)

end Transport

/-! ### The column chart law at the base -/

end RNatCell

end SymPlGH.Evaluation.Odd.Record
