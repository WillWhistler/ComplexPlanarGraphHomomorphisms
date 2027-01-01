module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellVacChartStar
public import SymPlGH.Evaluation.Odd.Record.Cell.CellActRead
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedActs
public import SymPlGH.Decision.Spaces.Pair.LetterActionStar
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedCopyWordCup
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The `*`-law of the chart of the twisted vacuum at the record (Lemma 15.17)

Lemma 15.17 (the right action of the lifted opposite is a
`*`-action), Lemma 15.17 (the realization at the record), Lemma 15.17 (every structural map lifts).

At the cell the letter `d = cw true` of the record is `Wᵛ` and `dᵛ` is `W`, so the middle pair `[dᵛ, d]` of the record
is the pair `W Wᵛ` into which the chart `ψ` of the twisted vacuum maps, and the cap `capDual d : [d, dᵛ] → []` of the
record reads as the evaluation of `W` (the contraction of `W.dualEnd s` up to the real scale `s`).

* `RNatCell.heq_realNat_rightAct`: the realization of `(d ◁ g) ≫ cellRightActD` is `(1 ⊗ g) ≫ rightActD`;
* `RNatCell.heq_realNat_rightUnitor_inv_comp`: a realization after the inverse right unitor is the realization;
* `RNatCell.record_star_of_actR`: **the realized element obeys the `*`-law of the record** when its right action on
  `d`, as a map of words over the alphabet of the cell, is self-adjoint;
* `RNatCell.actR_selfAdjoint`: the right action of an element whose reading is `u (ρ⁻¹ ⊗ ρ⁻¹)` is self-adjoint when the
  right action of `u` through the evaluation of `W` is;
* `RNatCell.cellVacChart_record_star`: **the `*`-law at the record of the image `(η₀ Q) ψ` of a block cut of the
  twisted vacuum**, realized from any actual natural map of words reading as `(η₀ Q) ψ (ρ⁻¹ ⊗ ρ⁻¹)`.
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
  Notation.LObjY Notation.AlphY Notation.EActY Notation.EDagY Notation.cw Notation.WY Notation.padIncl_2 Notation.posY
  Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.VacY Notation.Mul₀Y_2 Notation.Unit₀Y_2
  Notation.sY Notation.dB

/-! ### The right action of an element on `d`, read in the bimodules -/

/-! ### The realization of the right action -/

variable (hcup : cupWire Y ∈ (EActY).actual) (hpiv : (Rn).PivotalBends')

include hcup hpiv in
/-- **The realization of the right action on `d` of a map into the middle pair** is the record right action after the
realized map: `(1 ⊗ g) ≫ rightActD`. -/
theorem heq_realNat_rightAct {U : Detectors.Alpha.AWords (LObjY)}
    (g : U ⟶ wireListWord Y [false] ⊗ wireListWord Y [true]) (hg : g.hom ∈ (EActY).actual) :
    HEq (realNat Y N R' X E hK hO ((wireListWord Y [true] ◁ g) ≫ cellRightActD Y)
        ((EActY).comp_mem ((EActY).whiskerLeft_mem _ hg) (cellRightActD_actual Y hcup)))
      (RecordDatum.ocomp (RLaws) (RecordDatum.rightActD (RLaws) (cw true) rfl)
        (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) [cw true]) (realNat Y N R' X E hK hO g hg))) := by
  have hW : (wireListWord Y [true] ◁ g).hom ∈ (EActY).actual := (EActY).whiskerLeft_mem _ hg
  have hR := cellRightActD_actual Y hcup
  have s2 := (ocomp_realNat Y N R' X E hK hO hW hR).symm
  have h0 : InducedCategory.Hom.hom (𝟙 (wireListWord Y [true])) ∈ (EActY).actual := (EActY).id_mem _
  have s3 := (realNat_of_eq Y N R' X E hK hO (MonoidalCategory.id_tensorHom _ _).symm hW
    (actual_tensorHom_cell Y h0 hg)).trans (realNat_tensorHom Y N R' X E hK hO h0 hg)
  refine (heq_of_eq s2).trans ?_
  refine RecordDatum.heq_ocomp (cellWord_tensor Y N R' X E _ _).symm (cellWord_tensor Y N R' X E _ _).symm rfl
    (heq_realNat_cellRightActD Y N R' X E hK hO hcup hpiv) ?_
  refine (heq_of_eq s3).trans ((RecordDatum.heq_ocast _ _ _).trans ?_)
  exact RecordDatum.heq_otensor rfl rfl rfl rfl (heq_of_eq (realNat_id_wireSingle Y N R' X E hK hO true)) HEq.rfl

/-- **A realization after the inverse right unitor is the realization** (along the identification of the record words
of `U` and `U ⊗ 𝟙`). -/
theorem heq_realNat_rightUnitor_inv_comp {U Z : Detectors.Alpha.AWords (LObjY)} {g : U ⊗ 𝟙_ _ ⟶ Z}
    (hg : g.hom ∈ (EActY).actual) (hg' : ((ρ_ U).inv ≫ g).hom ∈ (EActY).actual) :
    HEq (realNat Y N R' X E hK hO ((ρ_ U).inv ≫ g) hg') (realNat Y N R' X E hK hO g hg) := by
  have e1 := realNatAt_rightUnitor_inv Y N R' X E hK hO hg hg' (cellWordEquiv Y N R' X E Z)
  have hA := appendIdx_cellWordEquiv Y N R' X E U (𝟙_ _)
  have hx : cellWord Y N R' X E (U ⊗ 𝟙_ _) = cellWord Y N R' X E U ++ cellWord Y N R' X E (𝟙_ _) :=
    List.map_append (f := cw) (l₁ := (AlphY).rword U) (l₂ := (AlphY).rword (𝟙_ _))
  have e2 := ocast_realNatAt Y N R' X E hK hO g hg hx (rfl : cellWord Y N R' X E Z = cellWord Y N R' X E Z)
    (cellWordEquiv Y N R' X E (U ⊗ 𝟙_ _)) (cellWordEquiv Y N R' X E Z)
  have hey : (Equiv.cast (congrArg (WordIdx (Rn).letterDim)
      (rfl : cellWord Y N R' X E Z = cellWord Y N R' X E Z).symm)).trans (cellWordEquiv Y N R' X E Z) =
      cellWordEquiv Y N R' X E Z := Equiv.ext fun _ => rfl
  have c1 := congrArg (fun ex => realNatAt Y N R' X E hK hO g hg ex (cellWordEquiv Y N R' X E Z)) hA
  have c2 := congrArg (fun ey => realNatAt Y N R' X E hK hO g hg
    ((Equiv.cast (congrArg (WordIdx (Rn).letterDim) hx.symm)).trans (cellWordEquiv Y N R' X E (U ⊗ 𝟙_ _))) ey)
    hey.symm
  have chain := c1.trans (c2.trans e2.symm)
  refine (heq_of_eq (e1.symm.trans (congrArg (RecordDatum.ocast (Rn)
    (List.append_nil (cellWord Y N R' X E U)) rfl) chain))).trans ?_
  exact (RecordDatum.heq_ocast _ _ _).trans (RecordDatum.heq_ocast _ _ _)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
