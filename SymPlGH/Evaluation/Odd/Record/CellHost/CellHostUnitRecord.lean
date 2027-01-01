module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireMapRealize
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

/-!
# The realized unit of the host of the cell at the record (Lemma 15.17)

Section 15 (the realized unit of a probe is a multiple of the nested cup of the cup and the
adjoint cap of the wire, cut at a position; so is the tensor of units on the words of these realisations),
Lemma 15.17 (the cups and caps of the wire), Lemma 15.17 (the realization at the record).

* `realize_liftHostUnit₀_smul`, `unitPowCut_one`: in a chain datum, the realized unscaled unit of the host is the
  product of the scales of the realized units times the tensor of the uncut nested cups followed by the cut of their
  letters `W`;
* `nestedCup_one_eq_cupWire`, `cutW_eq_cellCutWord`: at the cell, the uncut nested cup is the cup of the wire followed
  by the insertion of the adjoint cap, and the cut of a letter `W` is a product with the cut of the empty word;
* `realWire_nestedCup`, `realWire_cutPair`: they are realized at the record as the nested cup of the opened cups of
  `Wᵛ` and `W` (`sideCupRec`) and as the cut of the record letters `W` by the realized position (`letterCut`);
* `realNat_hostUnit₀`: **the realization at the record of the unscaled unit of the host** is `c` times the nested cups
  on the two blocks `Wᵛ W Wᵛ W` followed by the cuts of their letters `W` by the realized positions (`posRec`), for `c`
  in the field of the record with value the product of the scales of the realized units of the two probes.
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

/-! ### The scales of the realized units, in a chain datum -/

section GenericScale

universe u v

variable {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞]
  [MonoidalPreadditive 𝒞] [MonoidalLinear ℂ 𝒞] {d : MonoidalDagger 𝒞} {act : ActualClass d} {Dc : ChainData d act}
  {Pk : Type} {Sd : Pk → Dc.ProbeSide} [Dc.FamilyLaws Sd] (U : ∀ b, Dc.UnitRealization (Sd b))

/-- A multiple of a map tensored with an identity is the multiple of the tensor product. -/
theorem smul_tensorHom_id_gen {A B : 𝒞} (a : ℂ) (f : A ⟶ B) (Z : 𝒞) : (a • f) ⊗ₘ 𝟙 Z = a • (f ⊗ₘ 𝟙 Z) := by
  rw [MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_id, MonoidalLinear.smul_whiskerRight]

/-- **The first tensor power of an uncut realized unit is its scale times the uncut nested cup.** -/
theorem unitPowCut_one (b : Pk) :
    Detectors.Alpha.unitPowCut U b 1 = (U b).κ • ((λ_ (𝟙_ 𝒞)).inv ≫ (Dc.nestedCup (𝟙 _) ⊗ₘ 𝟙 (Dc.wordObj [])) ≫
      (Dc.appendIso _ _).inv) := by
  change (λ_ _).inv ≫ (((U b).κ • Dc.nestedCup (𝟙 _)) ⊗ₘ 𝟙 _) ≫ _ = _
  rw [smul_tensorHom_id_gen, Linear.smul_comp, Linear.comp_smul]
  rfl

variable (ru : ∀ b, (Sd b).probe.obj ⟶ 𝟙_ 𝒞) {side : Bool → Pk} (Xl : ∀ x, Detectors.TotalZeroLift (Sd (side x)))
  (hru : ∀ b, (Sd b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (Sd (side x)).unitPow (Xl x).n ≫ (Xl x).proj = (Sd (side x)).unitPow (Xl x).n)
  (hut : ∀ a b, (Dc.probeWordPassage (Sd a) ((U b).toReal).word).Transparent
    ((Sd b).probe.unit ≫ ((U b).toReal).incl))
  (law : ∀ x, Detectors.Alpha.AnchorLaw (Xl x).wordPassage) (V : ∀ x, Detectors.Alpha.LiftVacuum Xl x)
  (symm : Detectors.Alpha.LiftSymm (fun k => (U k).toReal) Xl)

end GenericScale

namespace RNatCell

open SymPlGH.Even.Record
open SymPlGH.Evaluation.Odd.Detectors.Alpha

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

open scoped Notation.Rn Notation.RLaws Notation.cw Notation.YB Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY
  Notation.ExtCY_2 Notation.EDagY Notation.crWord Notation.RY Notation.Cfc Notation.EWY Notation.UReal Notation.LiftsY_2
  Notation.FixY_2 Notation.HutY_2 Notation.VacY Notation.Unit₀Y

/-! ### The nested cup and the cut of the letters `W` in the words of the wire -/

/-- **The insertion of the adjoint cap of the wire between the letters of `Wᵛ W`**, as a map of words of the wire. -/
abbrev capInsert : (ExtCY).wordObj [true, false] ⟶ (ExtCY).wordObj [true, false, true, false] :=
  ((ExtCY).appendIso [true] [false]).hom ≫ (𝟙 ((ExtCY).wordObj [true]) ⊗ₘ
    (((ExtCY).appendIso [] [false]).hom ≫ (capAdjWire Y ⊗ₘ 𝟙 ((ExtCY).wordObj [false])) ≫
      ((ExtCY).appendIso [false, true] [false]).inv)) ≫ ((ExtCY).appendIso [true] [false, true, false]).inv

/-- **The uncut nested cup of the wire is the cup followed by the insertion of the adjoint cap** (Section 15). -/
theorem nestedCup_one_eq_cupWire : (ExtCY).nestedCup (𝟙 _) = cupWire Y ≫ capInsert Y := by
  rw [ChainData.nestedCup_one_eq]
  simp only [nestCup, ChainData.pairWords, capInsert, cupWire, capAdjWire, ChainData.appendIso, ChainData.appendHom,
    ChainData.appendInv, List.cons_append, List.nil_append]
  monoidal

/-- **The cut of the letter `W` of `Wᵛ W` by a closed arrow** as a map of words of the wire. -/
abbrev cellCutWord (b : 𝟙_ EWY ⟶ 𝟙_ EWY) : (ExtCY).wordObj [true, false] ⟶ (ExtCY).wordObj [true, false] :=
  ((ExtCY).appendIso [true] [false]).hom ≫ (𝟙 ((ExtCY).wordObj [true]) ⊗ₘ
    (((ExtCY).appendIso [] [false]).hom ≫ ((b : (ExtCY).wordObj [] ⟶ (ExtCY).wordObj []) ⊗ₘ
      𝟙 ((ExtCY).wordObj [false])) ≫ ((ExtCY).appendIso [] [false]).inv)) ≫ ((ExtCY).appendIso [true] [false]).inv

/-- The cut of the letter `W` of `Wᵛ W` is the product of the identity of `Wᵛ` with the cut of the empty word beside
`W`. -/
theorem cutW_eq_cellCutWord (b : 𝟙_ EWY ⟶ 𝟙_ EWY) : (ExtCY).cutW b = cellCutWord Y b := by
  simp only [ChainData.cutW, unitLeft, cellCutWord, ChainData.appendIso, ChainData.appendHom, ChainData.appendInv,
    List.cons_append, List.nil_append]
  monoidal

/-! ### Actual maps of the words of the wire -/

/-- A product of actual maps through the comparisons of juxtaposed words is actual. -/
theorem appendConj_actual {l m l' m' : List Bool} {A : (ExtCY).wordObj l ⟶ (ExtCY).wordObj l'}
    {B : (ExtCY).wordObj m ⟶ (ExtCY).wordObj m'} (hA : A ∈ (EActY).actual) (hB : B ∈ (EActY).actual) :
    ((ExtCY).appendIso l m).hom ≫ (A ⊗ₘ B) ≫ ((ExtCY).appendIso l' m').inv ∈ (EActY).actual :=
  (EActY).comp_mem ((ExtCY).appendIso_hom_actual _ _)
    ((EActY).comp_mem (actual_tensorHom_mem (EActY) hA hB) ((ExtCY).appendIso_inv_actual _ _))

/-- The cup of the wire of the cell is actual. -/
theorem cupWire_actual : cupWire Y ∈ (EActY).actual :=
  (EActY).comp_mem (ExtCY).cup_actual ((EActY).whiskerLeft_mem _ ((AlphY).ι_actual (Sum.inl false)))

/-- The adjoint cap of the wire of the cell is actual. -/
theorem capAdjWire_actual : capAdjWire Y ∈ (EActY).actual := by
  rw [← realize_cellCapW_adj Y]
  exact Detectors.Alpha.DetectorFamily.realize_actual (A := AlphY)
    (g := ((Detectors.Alpha.AWords.dagger (EDagY) (LObjY)).adjoint (cellCapW Y)).hom)
    ((EActY).adjoint_mem (ExtCY).cap_actual)

/-- The insertion of the adjoint cap is actual. -/
theorem capInsert_actual : capInsert Y ∈ (EActY).actual :=
  appendConj_actual Y (l := [true]) (m := [false]) (l' := [true]) (m' := [false, true, false]) ((EActY).id_mem _)
    (appendConj_actual Y (l := []) (m := [false]) (l' := [false, true]) (m' := [false]) (capAdjWire_actual Y)
      ((EActY).id_mem _))

/-- The uncut nested cup of the wire of the cell is actual. -/
theorem nestedCup_one_actual : (ExtCY).nestedCup (𝟙 _) ∈ (EActY).actual :=
  (nestedCup_one_eq_cupWire Y).symm ▸ (EActY).comp_mem (cupWire_actual Y) (capInsert_actual Y)

/-- The cut of the letter `W` of `Wᵛ W` by an actual arrow is actual. -/
theorem cellCutWord_actual {b : 𝟙_ EWY ⟶ 𝟙_ EWY} (hb : b ∈ (EActY).actual) : cellCutWord Y b ∈ (EActY).actual :=
  appendConj_actual Y (l := [true]) (m := [false]) (l' := [true]) (m' := [false]) ((EActY).id_mem _)
    (appendConj_actual Y (l := []) (m := [false]) (l' := []) (m' := [false]) (A := b) hb ((EActY).id_mem _))

/-- The cut of the letter `W` of the word `Wᵛ W` of the chain datum by an actual arrow is actual. -/
theorem cutW_actual {b : 𝟙_ EWY ⟶ 𝟙_ EWY} (hb : b ∈ (EActY).actual) : (ExtCY).cutW b ∈ (EActY).actual :=
  (cutW_eq_cellCutWord Y b).symm ▸ cellCutWord_actual Y hb

/-! ### The realized nested cup and the realized cut -/

/-- **The nested cup of the letters `Wᵛ W Wᵛ W` at the record**: the cup of `Wᵛ` around the cup of `W`. -/
abbrev sideCupRec : (Rn).OMap [] [cw true, cw false, cw true, cw false] :=
  RecordDatum.ocomp (RLaws) (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) [cw true])
    (RecordDatum.otensor (RLaws) (RecordDatum.ocup (RLaws) (cw false)) (RecordDatum.oid (RLaws) [cw false])))
    (RecordDatum.ocup (RLaws) (cw true))

/-- **The cut of the letter `W` of `Wᵛ W` by an opened map of the empty word.** -/
abbrev letterCut (p : (Rn).OMap [] []) : (Rn).OMap [cw true, cw false] [cw true, cw false] :=
  RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) [cw true])
    (RecordDatum.otensor (RLaws) p (RecordDatum.oid (RLaws) [cw false]))

/-- The insertion of the adjoint cap is realized as the opened cup of `W` between the letters. -/
theorem realWire_capInsert :
    realWire Y N R' X E hK hO (capInsert Y) (capInsert_actual Y) =
      RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) [cw true])
        (RecordDatum.otensor (RLaws) (RecordDatum.ocup (RLaws) (cw false)) (RecordDatum.oid (RLaws) [cw false])) :=
  (realWire_tensor Y N R' X E hK hO ((EActY).id_mem _)
    (appendConj_actual Y (capAdjWire_actual Y) ((EActY).id_mem _)) _).trans
    (congrArg₂ (RecordDatum.otensor (RLaws)) (realWire_id Y N R' X E hK hO [true] _)
      ((realWire_tensor Y N R' X E hK hO (capAdjWire_actual Y) ((EActY).id_mem _) _).trans
        (congrArg₂ (RecordDatum.otensor (RLaws)) (realWire_capAdj Y N R' X E hK hO _)
          (realWire_id Y N R' X E hK hO [false] _))))

/-- **The uncut nested cup of the wire is realized as the nested cup of the record** (Lemma 15.17). -/
theorem realWire_nestedCup :
    realWire Y N R' X E hK hO (l := []) (l' := [true, false, true, false]) ((ExtCY).nestedCup (𝟙 _))
      (nestedCup_one_actual Y) = sideCupRec N R' X E :=
  (realWire_congr Y N R' X E hK hO (nestedCup_one_eq_cupWire Y) _
    ((EActY).comp_mem (cupWire_actual Y) (capInsert_actual Y))).trans
    ((realWire_comp Y N R' X E hK hO (cupWire_actual Y) (capInsert_actual Y) _).trans
      (congrArg₂ (RecordDatum.ocomp (RLaws)) (realWire_capInsert Y N R' X E hK hO)
        (realWire_cup Y N R' X E hK hO _)))

set_option maxHeartbeats 290000 in
/-- The cut of the letter `W` of `Wᵛ W` is realized as the cut of the record letter `W`. -/
theorem realWire_cutW {b : 𝟙_ EWY ⟶ 𝟙_ EWY} (hb : b ∈ (EActY).actual) :
    realWire Y N R' X E hK hO (l := [true, false]) (l' := [true, false]) ((ExtCY).cutW b) (cutW_actual Y hb) =
      letterCut N R' X E (realWire Y N R' X E hK hO (l := []) (l' := []) b hb) :=
  (realWire_congr Y N R' X E hK hO (cutW_eq_cellCutWord Y b) _ (cellCutWord_actual Y hb)).trans
    ((realWire_tensor Y N R' X E hK hO ((EActY).id_mem _) (appendConj_actual Y hb ((EActY).id_mem _)) _).trans
      (congrArg₂ (RecordDatum.otensor (RLaws)) (realWire_id Y N R' X E hK hO [true] _)
        ((realWire_tensor Y N R' X E hK hO hb ((EActY).id_mem _) _).trans
          (congrArg (RecordDatum.otensor (RLaws) _) (realWire_id Y N R' X E hK hO [false] _)))))

/-- **The cut of the two letters `W` of `Wᵛ W Wᵛ W` is realized as the cut of the record letters.** -/
theorem realWire_cutPair {b : 𝟙_ EWY ⟶ 𝟙_ EWY} (hb : b ∈ (EActY).actual)
    (h : (ExtCY).cutPair b ∈ (EActY).actual) :
    realWire Y N R' X E hK hO (l := [true, false, true, false]) (l' := [true, false, true, false])
      ((ExtCY).cutPair b) h =
      RecordDatum.otensor (RLaws) (letterCut N R' X E (realWire Y N R' X E hK hO (l := []) (l' := []) b hb))
        (letterCut N R' X E (realWire Y N R' X E hK hO (l := []) (l' := []) b hb)) :=
  (realWire_tensor Y N R' X E hK hO (cutW_actual Y hb) (cutW_actual Y hb) h).trans
    (congrArg₂ (RecordDatum.otensor (RLaws)) (realWire_cutW Y N R' X E hK hO hb)
      (realWire_cutW Y N R' X E hK hO hb))

/-! ### The realized unit of the host -/

/-- **The uncut realized unit of a probe at the cell** without its scale: the nested cup of the wire on `Wᵛ W Wᵛ W`. -/
abbrev cellBlockUnit : (ExtCY).wordObj [] ⟶ (ExtCY).wordObj ([true, false, true, false] ++ []) :=
  ((ExtCY).appendIso [] []).hom ≫ ((ExtCY).nestedCup (𝟙 _) ⊗ₘ 𝟙 ((ExtCY).wordObj [])) ≫
    ((ExtCY).appendIso [true, false, true, false] []).inv

/-- The cut of the realized unit of the probe of side `b` by its position. -/
abbrev cellBlockCut (b : Bool) : (ExtCY).wordObj ([true, false, true, false] ++ []) ⟶
    (ExtCY).wordObj ([true, false, true, false] ++ []) :=
  ((ExtCY).appendIso [true, false, true, false] []).hom ≫ ((ExtCY).cutPair ((UReal) b).pos ⊗ₘ
    𝟙 ((ExtCY).wordObj [])) ≫ ((ExtCY).appendIso [true, false, true, false] []).inv

/-- **The record cut of the realized unit of a probe**: the cut of its two letters `W` by `p`. -/
abbrev cellBlockCutRec (p : (Rn).OMap [] []) :
    (Rn).OMap [cw true, cw false, cw true, cw false] [cw true, cw false, cw true, cw false] :=
  RecordDatum.otensor (RLaws) (letterCut N R' X E p) (letterCut N R' X E p)

/-- The realized position of the probe of side `b`: an opened map of the empty word. -/
abbrev posRec (b : Bool) : (Rn).OMap [] [] :=
  realWire Y N R' X E hK hO (l := []) (l' := []) ((UReal) b).pos (cellUnitReal_pos Y b).1

/-- The uncut unscaled unit of a probe is actual. -/
theorem cellBlockUnit_actual : cellBlockUnit Y ∈ (EActY).actual :=
  appendConj_actual Y (l := []) (m := []) (l' := [true, false, true, false]) (m' := []) (nestedCup_one_actual Y)
    ((EActY).id_mem _)

/-- The cut of the realized unit of a probe is actual. -/
theorem cellBlockCut_actual (b : Bool) : cellBlockCut Y b ∈ (EActY).actual :=
  appendConj_actual Y ((ExtCY).cutPair_actual (cellUnitReal_pos Y b).1) ((EActY).id_mem _)

/-- The uncut unscaled unit of a probe is realized as the nested cup of the record. -/
theorem realWire_cellBlockUnit :
    realWire Y N R' X E hK hO (cellBlockUnit Y) (cellBlockUnit_actual Y) =
      RecordDatum.otensor (RLaws) (sideCupRec N R' X E) (RecordDatum.oid (RLaws) []) :=
  (realWire_tensor Y N R' X E hK hO (nestedCup_one_actual Y) ((EActY).id_mem _) _).trans
    (congrArg₂ (RecordDatum.otensor (RLaws)) (realWire_nestedCup Y N R' X E hK hO)
      (realWire_id Y N R' X E hK hO [] _))

/-- The cut of the realized unit of a probe is realized as the cut of its record letters. -/
theorem realWire_cellBlockCut (b : Bool) :
    realWire Y N R' X E hK hO (cellBlockCut Y b) (cellBlockCut_actual Y b) =
      RecordDatum.otensor (RLaws) (cellBlockCutRec N R' X E (posRec Y N R' X E hK hO b)) (RecordDatum.oid (RLaws) []) :=
  (realWire_tensor Y N R' X E hK hO ((ExtCY).cutPair_actual (cellUnitReal_pos Y b).1) ((EActY).id_mem _) _).trans
    (congrArg₂ (RecordDatum.otensor (RLaws)) (realWire_cutPair Y N R' X E hK hO (cellUnitReal_pos Y b).1 _)
      (realWire_id Y N R' X E hK hO [] _))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
