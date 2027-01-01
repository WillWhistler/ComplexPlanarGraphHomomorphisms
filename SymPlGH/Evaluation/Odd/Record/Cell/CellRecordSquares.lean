module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellActDvNatural
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedActs
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLiftCableLaws
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBlockPassRead
public import SymPlGH.Evaluation.Odd.Record.BaseNaturalAbsorb
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The base identities of the turned mirrors at the cell, realized from the strand squares (Lemmas 15.16 and 15.17)

Lemma 15.17 (the realization at the record), Lemma 15.17 (the `C`-actions are natural for the code
passages), Lemma 15.16 (the strands are partial isometries onto the projections of their words).

At the cell, for a lift `x` passing and a block `b` acting through its chart:

* `RNatCell.cellCross`, `RNatCell.cellRet`: the realized passage of the strand of `x` through the word of `b`, and its
  adjoint;
* `RNatCell.cellActD_record_square`, `RNatCell.cellActDv_record_square`: **the realizations of the strand squares**
  `(B_x ◁ ρ_b) r_x(d) = r_x(d ⊗ B_b) (ρ_b ▷ B_x)` and of their returns over `dᵛ`, beside the realized projections of
  the strand words;
* `RNatCell.cellPassD_base_natural`, `RNatCell.cellPassDv_base_natural`: **the base identities `H` of
  `passD_natural_of_orbit` and `passDv_return_natural_of_orbit`** at `D₀` the realized passage of `x`, `F₀` the
  realized chart of `b` and `c₀` the realized cross (`natural_oid_of_absorb`, `return_oid_of_absorb`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces.Pair

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- The passage of a detector through a product, followed by a map, is the cable of the passages followed by it. -/
theorem pass_tensor_comp (Xp : DetectorPassage d) (T T' : C) {Z : C} (f : (T ⊗ T') ⊗ Xp.obj ⟶ Z) :
    Xp.pass (T ⊗ T') ≫ f = (α_ Xp.obj T T').inv ≫ (Xp.pass T ▷ T') ≫ (α_ T Xp.obj T').hom ≫
      (T ◁ Xp.pass T') ≫ (α_ T T' Xp.obj).inv ≫ f := by
  rw [Xp.tensor T T']
  simp only [Category.assoc]

/-- The adjoint of the passage of a detector through a product, followed by a map, is the cable of the adjoints
followed by it. -/
theorem adjoint_pass_tensor_comp (Xp : DetectorPassage d) (T T' : C) {Z : C} (f : Xp.obj ⊗ (T ⊗ T') ⟶ Z) :
    d.adjoint (Xp.pass (T ⊗ T')) ≫ f = (α_ T T' Xp.obj).hom ≫ (T ◁ d.adjoint (Xp.pass T')) ≫
      (α_ T Xp.obj T').inv ≫ (d.adjoint (Xp.pass T) ▷ T') ≫ (α_ Xp.obj T T').hom ≫ f := by
  rw [Detectors.adjoint_pass_tensor Xp T T']
  simp only [Category.assoc]

end SymPlGH.Evaluation.Odd.Chains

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
  Notation.StrandY_2 Notation.RN Notation.bwl_ADY_etc

/-- **The realized passage of the strand of the lift `x` through the word of the block `b`.** -/
abbrev cellCross (x b : Bool) : (Rn).OMap (bwl ++ bwl) (bwl ++ bwl) :=
  RN ((StrandY x).pass (blockWord Y b)) (cellStrand_pass_actual Y x _)

/-- **The realized return of the strand of the lift `x` over the word of the block `b`.** -/
abbrev cellRet (x b : Bool) : (Rn).OMap (bwl ++ bwl) (bwl ++ bwl) :=
  RN ((Detectors.Alpha.AWords.dagger (EDagY) (LObjY)).adjoint ((StrandY x).pass (blockWord Y b)))
    ((EActY).adjoint_mem (cellStrand_pass_actual Y x _))

/-! ### Realizations along the record words -/

/-- The realization of a map precomposed with the inverse associator. -/
theorem heq_realNat_assocInv' {U V W Z : Detectors.Alpha.AWords (LObjY)} {G : (U ⊗ V) ⊗ W ⟶ Z}
    (hG : G.hom ∈ (EActY).actual) (hαG : ((α_ U V W).inv ≫ G).hom ∈ (EActY).actual) :
    HEq (RN ((α_ U V W).inv ≫ G) hαG) (RN G hG) := by
  have hG' : ((α_ U V W).hom ≫ (α_ U V W).inv ≫ G).hom ∈ (EActY).actual :=
    (EActY).comp_mem ((EActY).associator_mem _ _ _) hαG
  have e := realNat_assoc_comp Y N R' X E hK hO hαG hG'
  have e' := realNat_of_eq Y N R' X E hK hO (Iso.hom_inv_id_assoc (α_ U V W) G) hG' hG
  exact ((RecordDatum.heq_ocast _ _ _).symm.trans (heq_of_eq e.symm)).trans (heq_of_eq e')

/-- The realization of a map precomposed with the associator. -/
theorem heq_realNat_assocHom' {U V W Z : Detectors.Alpha.AWords (LObjY)} {G : U ⊗ (V ⊗ W) ⟶ Z}
    (hG : G.hom ∈ (EActY).actual) (hαG : ((α_ U V W).hom ≫ G).hom ∈ (EActY).actual) :
    HEq (RN ((α_ U V W).hom ≫ G) hαG) (RN G hG) :=
  (heq_of_eq (realNat_assoc_comp Y N R' X E hK hO hG hαG)).trans (RecordDatum.heq_ocast _ _ _)

/-- The realization of a left whiskering. -/
theorem heq_realNat_whiskerLeft' (U : Detectors.Alpha.AWords (LObjY)) {V W : Detectors.Alpha.AWords (LObjY)}
    {g : V ⟶ W} (hg : g.hom ∈ (EActY).actual) (hW : (U ◁ g).hom ∈ (EActY).actual) :
    HEq (RN (U ◁ g) hW) (RecordDatum.otensor (RLaws) (RN (𝟙 U) ((EActY).id_mem _)) (RN g hg)) :=
  (heq_of_eq ((realNat_of_eq Y N R' X E hK hO (MonoidalCategory.id_tensorHom U g).symm hW
    (actual_tensorHom_cell Y ((EActY).id_mem _) hg)).trans
      (realNat_tensorHom Y N R' X E hK hO ((EActY).id_mem _) hg))).trans (RecordDatum.heq_ocast _ _ _)

/-- The realization of a right whiskering. -/
theorem heq_realNat_whiskerRight' {V W : Detectors.Alpha.AWords (LObjY)} {g : V ⟶ W}
    (hg : g.hom ∈ (EActY).actual) (U : Detectors.Alpha.AWords (LObjY)) (hW : (g ▷ U).hom ∈ (EActY).actual) :
    HEq (RN (g ▷ U) hW) (RecordDatum.otensor (RLaws) (RN g hg) (RN (𝟙 U) ((EActY).id_mem _))) :=
  (heq_of_eq ((realNat_of_eq Y N R' X E hK hO (MonoidalCategory.tensorHom_id g U).symm hW
    (actual_tensorHom_cell Y hg ((EActY).id_mem _))).trans
      (realNat_tensorHom Y N R' X E hK hO hg ((EActY).id_mem _)))).trans (RecordDatum.heq_ocast _ _ _)

/-- The realization of the identity of `A ⊗ B` is the tensor of the realizations of the identities
    of `A` and `B`. -/
theorem heq_realNat_id_tensor' (A B : Detectors.Alpha.AWords (LObjY)) :
    HEq (RN (𝟙 (A ⊗ B)) ((EActY).id_mem _))
      (RecordDatum.otensor (RLaws) (RN (𝟙 A) ((EActY).id_mem _)) (RN (𝟙 B) ((EActY).id_mem _))) := by
  have e := realNat_tensorHom Y N R' X E hK hO ((EActY).id_mem _) ((EActY).id_mem _) (g := 𝟙 A) (h := 𝟙 B)
  have e' := realNat_of_eq Y N R' X E hK hO (MonoidalCategory.id_tensorHom_id A B)
    (actual_tensorHom_cell Y ((EActY).id_mem _) ((EActY).id_mem _)) ((EActY).id_mem _)
  exact (heq_of_eq (e'.symm.trans e)).trans (RecordDatum.heq_ocast _ _ _)

/-- The realization of a map from a tensor product absorbs the realized identities of the factors. -/
theorem heq_realNat_absorb_in {A B W : Detectors.Alpha.AWords (LObjY)} (G : A ⊗ B ⟶ W)
    (hG : G.hom ∈ (EActY).actual) :
    HEq (RecordDatum.ocomp (RLaws) (RecordDatum.ocast (Rn) (cellWord_tensor Y N R' X E A B).symm rfl (RN G hG))
        (RecordDatum.otensor (RLaws) (RN (𝟙 A) ((EActY).id_mem _)) (RN (𝟙 B) ((EActY).id_mem _))))
      (RN G hG) := by
  have e := (ocomp_realNat Y N R' X E hK hO ((EActY).id_mem _) hG).trans
    (realNat_of_eq Y N R' X E hK hO (Category.id_comp G) _ hG)
  exact (RecordDatum.heq_ocomp (cellWord_tensor Y N R' X E A B) (cellWord_tensor Y N R' X E A B) rfl
    (RecordDatum.heq_ocast _ _ _) (heq_realNat_id_tensor' Y N R' X E hK hO A B).symm).trans (heq_of_eq e)

/-- The realization of a map into a tensor product is absorbed by the realized identities of the factors. -/
theorem heq_realNat_absorb_out {Z A B : Detectors.Alpha.AWords (LObjY)} (G : Z ⟶ A ⊗ B)
    (hG : G.hom ∈ (EActY).actual) :
    HEq (RecordDatum.ocomp (RLaws)
        (RecordDatum.otensor (RLaws) (RN (𝟙 A) ((EActY).id_mem _)) (RN (𝟙 B) ((EActY).id_mem _)))
        (RecordDatum.ocast (Rn) rfl (cellWord_tensor Y N R' X E A B).symm (RN G hG)))
      (RN G hG) := by
  have e := (ocomp_realNat Y N R' X E hK hO hG ((EActY).id_mem _)).trans
    (realNat_of_eq Y N R' X E hK hO (Category.comp_id G) _ hG)
  exact (RecordDatum.heq_ocomp rfl (cellWord_tensor Y N R' X E A B) (cellWord_tensor Y N R' X E A B)
    (heq_realNat_id_tensor' Y N R' X E hK hO A B).symm (RecordDatum.heq_ocast _ _ _)).trans (heq_of_eq e)

/-- The realized projection of a strand word is idempotent. -/
theorem cellBlockE_idem (x : Bool) :
    RecordDatum.ocomp (RLaws) (cellBlockE Y N R' X E hK hO x) (cellBlockE Y N R' X E hK hO x) =
      cellBlockE Y N R' X E hK hO x :=
  (ocomp_realNat Y N R' X E hK hO ((EActY).id_mem _) ((EActY).id_mem _)).trans
    (realNat_of_eq Y N R' X E hK hO (Category.id_comp _) _ _)

/-- The realized passage of a lift through a block word as the realization of the passage map. -/
theorem heq_cellBlockPass (x c : Bool) :
    HEq (RN ((StrandY x).pass (wireListWord Y [c])) (cellStrand_pass_actual Y x _))
      (cellBlockPass Y N R' X E hK hO x c) :=
  ((heq_of_eq (cellBlockPass_eq_ocast Y N R' X E hK hO x c)).trans (RecordDatum.heq_ocast _ _ _)).symm

/-- The realized return of a lift over a letter is the adjoint of its realized passage. -/
theorem heq_cellBlockRet (x c : Bool) :
    HEq (RN ((Detectors.Alpha.AWords.dagger (EDagY) (LObjY)).adjoint ((StrandY x).pass (wireListWord Y [c])))
      ((EActY).adjoint_mem (cellStrand_pass_actual Y x _)))
      (RecordDatum.oadj (RLaws) (cellBlockPass Y N R' X E hK hO x c)) := by
  have e6 := oadj_realNat Y N R' X E hK hO (cellStrand_pass_actual Y x (wireListWord Y [c]))
    ((EActY).adjoint_mem (cellStrand_pass_actual Y x _))
  have hc : ∀ {u v u' v' : List (Fin (Rn).letters)} (hu : u = u') (hv : v = v') (f : (Rn).OMap u v),
      HEq (RecordDatum.oadj (RLaws) (RecordDatum.ocast (Rn) hu hv f)) (RecordDatum.oadj (RLaws) f) := by
    intro u v u' v' hu hv f
    subst hu hv
    rfl
  exact (heq_of_eq e6.symm).trans ((hc _ _ _).symm.trans (heq_of_eq (congrArg (RecordDatum.oadj (RLaws))
    (cellBlockPass_eq_ocast Y N R' X E hK hO x c).symm)))

/-! ### Actual maps of words over the alphabet of the cell -/

/-- A whiskering on the left of an actual map of words over the alphabet of the cell is actual. -/
theorem actual_whiskerLeft_cell (U : Detectors.Alpha.AWords (LObjY)) {V W : Detectors.Alpha.AWords (LObjY)}
    {g : V ⟶ W} (hg : g.hom ∈ (EActY).actual) : (U ◁ g).hom ∈ (EActY).actual :=
  (EActY).whiskerLeft_mem _ hg

/-- A whiskering on the right of an actual map of words over the alphabet of the cell is actual. -/
theorem actual_whiskerRight_cell (U : Detectors.Alpha.AWords (LObjY)) {V W : Detectors.Alpha.AWords (LObjY)}
    {g : V ⟶ W} (hg : g.hom ∈ (EActY).actual) : (g ▷ U).hom ∈ (EActY).actual :=
  (EActY).whiskerRight_mem _ hg

/-- The associator of three words over the alphabet of the cell is actual. -/
theorem actual_assocHom_cell (U V W : Detectors.Alpha.AWords (LObjY)) : (α_ U V W).hom.hom ∈ (EActY).actual :=
  (EActY).associator_mem _ _ _

/-- The inverse associator of three words over the alphabet of the cell is actual. -/
theorem actual_assocInv_cell (U V W : Detectors.Alpha.AWords (LObjY)) : (α_ U V W).inv.hom ∈ (EActY).actual :=
  ChainData.associator_inv_actual (act := EActY) _ _ _

variable (hcup : cupWire Y ∈ (EActY).actual) (hpiv : (Rn).PivotalBends')

set_option maxHeartbeats 1600000 in
include hcup hpiv in
/-- **The realization of the strand square of the right `C`-action** (Lemmas 15.16 and 15.17):
`r_x (e_x ⊗ ρ_b) = (ρ_b ⊗ e_x) (1 ⊗ c) (r_x ⊗ e_b)` for the realized passage `r_x` of `x` through `d`, the realized
action `ρ_b`, the realized cross `c` and the realized projections of the strand words. -/
theorem cellActD_record_square (x b : Bool) :
    RecordDatum.ocomp (RLaws) (cellBlockPass Y N R' X E hK hO x true)
        (RecordDatum.otensor (RLaws) (cellBlockE Y N R' X E hK hO x) (ADY) :
          (Rn).OMap (bwl ++ ([cw true] ++ bwl)) (bwl ++ [cw true])) =
      RecordDatum.ocomp (RLaws) (RecordDatum.ocomp (RLaws)
          (RecordDatum.otensor (RLaws) (ADY) (cellBlockE Y N R' X E hK hO x) :
            (Rn).OMap (([cw true] ++ bwl) ++ bwl) ([cw true] ++ bwl))
          (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) [cw true]) (cellCross Y N R' X E hK hO x b) :
            (Rn).OMap ([cw true] ++ (bwl ++ bwl)) ([cw true] ++ (bwl ++ bwl))))
        (RecordDatum.otensor (RLaws) (cellBlockPass Y N R' X E hK hO x true) (cellBlockE Y N R' X E hK hO b) :
          (Rn).OMap ((bwl ++ [cw true]) ++ bwl) (([cw true] ++ bwl) ++ bwl)) := by
  have hA := cellActD_actual Y hcup b
  have hAr := heq_realNat_cellActD Y N R' X E hK hO hcup hpiv b
  have hPt := cellStrand_pass_actual Y x (wireListWord Y [true])
  have hC := cellStrand_pass_actual Y x (blockWord Y b)
  have hW := actual_whiskerLeft_cell Y (cellLiftLetter Y x) hA
  have nat := strand_natural_cellActD Y x b hcup
  have e1 := Chains.pass_tensor_comp (StrandY x) (wireListWord Y [true]) (blockWord Y b)
    (cellActD Y b ▷ cellLiftLetter Y x)
  -- the left side
  have L : HEq (RN ((cellLiftLetter Y x ◁ cellActD Y b) ≫ (StrandY x).pass (wireListWord Y [true]))
      ((EActY).comp_mem hW hPt))
      (RecordDatum.ocomp (RLaws) (cellBlockPass Y N R' X E hK hO x true)
        (RecordDatum.otensor (RLaws) (cellBlockE Y N R' X E hK hO x) (ADY))) :=
    (heq_of_eq (ocomp_realNat Y N R' X E hK hO hW hPt).symm).trans (RecordDatum.heq_ocomp rfl rfl rfl
      (heq_cellBlockPass Y N R' X E hK hO x true)
      ((heq_realNat_whiskerLeft' Y N R' X E hK hO (cellLiftLetter Y x) hA hW).trans
        (RecordDatum.heq_otensor rfl rfl rfl rfl HEq.rfl hAr)))
  -- the right side
  have hAx := actual_whiskerRight_cell Y (cellLiftLetter Y x) hA
  have hK4 := (EActY).comp_mem (actual_assocInv_cell Y (wireListWord Y [true])
    (blockWord Y b) (cellLiftLetter Y x)) hAx
  have hWC := actual_whiskerLeft_cell Y (wireListWord Y [true]) hC
  have hK3 := (EActY).comp_mem hWC hK4
  have hK2 := (EActY).comp_mem (actual_assocHom_cell Y (wireListWord Y [true]) (cellLiftLetter Y x)
    (blockWord Y b)) hK3
  have hPB := actual_whiskerRight_cell Y (blockWord Y b) hPt
  have hK1 := (EActY).comp_mem hPB hK2
  have hK0 := (EActY).comp_mem (actual_assocInv_cell Y (cellLiftLetter Y x)
    (wireListWord Y [true]) (blockWord Y b)) hK1
  have R4 := (heq_realNat_assocInv' Y N R' X E hK hO hAx hK4).trans
    ((heq_realNat_whiskerRight' Y N R' X E hK hO hA (cellLiftLetter Y x) hAx).trans
      (RecordDatum.heq_otensor rfl rfl rfl rfl hAr (HEq.rfl (a := cellBlockE Y N R' X E hK hO x))))
  have RC := (heq_realNat_whiskerLeft' Y N R' X E hK hO (wireListWord Y [true]) hC hWC).trans
    (RecordDatum.heq_otensor rfl rfl rfl rfl (heq_of_eq (realNat_id_wireSingle Y N R' X E hK hO true))
      (HEq.rfl (a := cellCross Y N R' X E hK hO x b)))
  have R3 := (heq_of_eq (ocomp_realNat Y N R' X E hK hO hWC hK4).symm).trans
    (RecordDatum.heq_ocomp rfl rfl rfl R4 RC)
  have R2 := (heq_realNat_assocHom' Y N R' X E hK hO hK3 hK2).trans R3
  have RPB := (heq_realNat_whiskerRight' Y N R' X E hK hO hPt (blockWord Y b) hPB).trans
    (RecordDatum.heq_otensor rfl rfl rfl rfl (heq_cellBlockPass Y N R' X E hK hO x true)
      (HEq.rfl (a := cellBlockE Y N R' X E hK hO b)))
  have R1 := (heq_of_eq (ocomp_realNat Y N R' X E hK hO hPB hK2).symm).trans
    (RecordDatum.heq_ocomp rfl rfl rfl R2 RPB)
  have R0 := (heq_realNat_assocInv' Y N R' X E hK hO hK1 hK0).trans R1
  have eq1 := realNat_of_eq Y N R' X E hK hO (nat.trans e1) ((EActY).comp_mem hW hPt) hK0
  exact eq_of_heq (L.symm.trans ((heq_of_eq eq1).trans R0))

set_option maxHeartbeats 1600000 in
include hcup hpiv in
/-- **The realization of the return square of the left `C`-action** (Lemmas 15.16 and 15.17):
`r_x^* (λ_b ⊗ e_x) = (e_x ⊗ λ_b) (c' ⊗ 1) (e_b ⊗ r_x^*)` for the realized passage `r_x` of `x` through `dᵛ`, the
realized action `λ_b`, the realized return `c'` and the realized projections of the strand words. -/
theorem cellActDv_record_square (x b : Bool) :
    RecordDatum.ocomp (RLaws) (RecordDatum.oadj (RLaws) (cellBlockPass Y N R' X E hK hO x false))
        (RecordDatum.otensor (RLaws) (ADvY) (cellBlockE Y N R' X E hK hO x) :
          (Rn).OMap ((bwl ++ [(Rn).dual (cw true)]) ++ bwl) ([(Rn).dual (cw true)] ++ bwl)) =
      RecordDatum.ocomp (RLaws) (RecordDatum.ocomp (RLaws)
          (RecordDatum.otensor (RLaws) (cellBlockE Y N R' X E hK hO x) (ADvY) :
            (Rn).OMap (bwl ++ (bwl ++ [(Rn).dual (cw true)])) (bwl ++ [(Rn).dual (cw true)]))
          (RecordDatum.otensor (RLaws) (cellRet Y N R' X E hK hO x b)
              (RecordDatum.oid (RLaws) [(Rn).dual (cw true)]) :
            (Rn).OMap ((bwl ++ bwl) ++ [(Rn).dual (cw true)]) ((bwl ++ bwl) ++ [(Rn).dual (cw true)])))
        (RecordDatum.otensor (RLaws) (cellBlockE Y N R' X E hK hO b)
            (RecordDatum.oadj (RLaws) (cellBlockPass Y N R' X E hK hO x false)) :
          (Rn).OMap (bwl ++ ([(Rn).dual (cw true)] ++ bwl)) (bwl ++ (bwl ++ [(Rn).dual (cw true)]))) := by
  have hA := cellActDv_actual Y hcup b
  have hAr := heq_realNat_cellActDv Y N R' X E hK hO hcup hpiv b
  have hPf := (EActY).adjoint_mem (cellStrand_pass_actual Y x (wireListWord Y [false]))
  have hRb := (EActY).adjoint_mem (cellStrand_pass_actual Y x (blockWord Y b))
  have hW := actual_whiskerRight_cell Y (cellLiftLetter Y x) hA
  have nat := return_natural_cellActDv Y x b hcup
  have e1 := Chains.adjoint_pass_tensor_comp (StrandY x) (blockWord Y b) (wireListWord Y [false])
    (cellLiftLetter Y x ◁ cellActDv Y b)
  have hP := heq_cellBlockRet Y N R' X E hK hO x false
  -- the left side
  have L : HEq (RN ((cellActDv Y b ▷ cellLiftLetter Y x) ≫
      (Detectors.Alpha.AWords.dagger (EDagY) (LObjY)).adjoint ((StrandY x).pass (wireListWord Y [false])))
      ((EActY).comp_mem hW hPf))
      (RecordDatum.ocomp (RLaws) (RecordDatum.oadj (RLaws) (cellBlockPass Y N R' X E hK hO x false))
        (RecordDatum.otensor (RLaws) (ADvY) (cellBlockE Y N R' X E hK hO x))) :=
    (heq_of_eq (ocomp_realNat Y N R' X E hK hO hW hPf).symm).trans (RecordDatum.heq_ocomp rfl rfl rfl hP
      ((heq_realNat_whiskerRight' Y N R' X E hK hO hA (cellLiftLetter Y x) hW).trans
        (RecordDatum.heq_otensor rfl rfl rfl rfl hAr HEq.rfl)))
  -- the right side
  have hAx := actual_whiskerLeft_cell Y (cellLiftLetter Y x) hA
  have hK4 := (EActY).comp_mem (actual_assocHom_cell Y (cellLiftLetter Y x) (blockWord Y b)
    (wireListWord Y [false])) hAx
  have hRW := actual_whiskerRight_cell Y (wireListWord Y [false]) hRb
  have hK3 := (EActY).comp_mem hRW hK4
  have hK2 := (EActY).comp_mem (actual_assocInv_cell Y (blockWord Y b)
    (cellLiftLetter Y x) (wireListWord Y [false])) hK3
  have hBP := actual_whiskerLeft_cell Y (blockWord Y b) hPf
  have hK1 := (EActY).comp_mem hBP hK2
  have hK0 := (EActY).comp_mem (actual_assocHom_cell Y (blockWord Y b) (wireListWord Y [false])
    (cellLiftLetter Y x)) hK1
  have R4 := (heq_realNat_assocHom' Y N R' X E hK hO hAx hK4).trans
    ((heq_realNat_whiskerLeft' Y N R' X E hK hO (cellLiftLetter Y x) hA hAx).trans
      (RecordDatum.heq_otensor rfl rfl rfl rfl (HEq.rfl (a := cellBlockE Y N R' X E hK hO x)) hAr))
  have RC := (heq_realNat_whiskerRight' Y N R' X E hK hO hRb (wireListWord Y [false]) hRW).trans
    (RecordDatum.heq_otensor rfl rfl rfl rfl (HEq.rfl (a := cellRet Y N R' X E hK hO x b))
      (heq_of_eq (realNat_id_wireSingle Y N R' X E hK hO false)))
  have R3 := (heq_of_eq (ocomp_realNat Y N R' X E hK hO hRW hK4).symm).trans
    (RecordDatum.heq_ocomp rfl rfl rfl R4 RC)
  have R2 := (heq_realNat_assocInv' Y N R' X E hK hO hK3 hK2).trans R3
  have RBP := (heq_realNat_whiskerLeft' Y N R' X E hK hO (blockWord Y b) hPf hBP).trans
    (RecordDatum.heq_otensor rfl rfl rfl rfl (HEq.rfl (a := cellBlockE Y N R' X E hK hO b)) hP)
  have R1 := (heq_of_eq (ocomp_realNat Y N R' X E hK hO hBP hK2).symm).trans
    (RecordDatum.heq_ocomp rfl rfl rfl R2 RBP)
  have R0 := (heq_realNat_assocHom' Y N R' X E hK hO hK1 hK0).trans R1
  have eq1 := realNat_of_eq Y N R' X E hK hO (nat.trans e1) ((EActY).comp_mem hW hPf) hK0
  exact eq_of_heq (L.symm.trans ((heq_of_eq eq1).trans R0))


set_option maxHeartbeats 800000 in
include hcup hpiv in
/-- **The base identity of the turned mirror for `d`** (the premise `H` of `passD_natural_of_orbit`,
Lemmas 15.16 and 15.17): at the realized passage `D₀` of the lift `x` through `d`, the realized chart `F₀` of the block
`b` and the realized cross `c₀` of `x` through the word of `b`, `D₀ (1 ⊗ ρ_b) = (ρ_b ⊗ 1) (1 ⊗ c₀) (D₀ ⊗ 1)`, when the
realized identities, passages and chart are bimodule maps. -/
theorem cellPassD_base_natural (x b : Bool) (hNSx : CellNatural Y N R' X E (𝟙 (blockWord Y x)))
    (hNSb : CellNatural Y N R' X E (𝟙 (blockWord Y b))) (hNB : CellNatural Y N R' X E (blockPassMap Y x true))
    (hNC : CellNatural Y N R' X E (cellChart Y b))
    (hNX : CellNatural Y N R' X E ((StrandY x).pass (blockWord Y b))) :
    RecordDatum.ocomp (RLaws) (cellBlockPass Y N R' X E hK hO x true)
        (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) bwl) (ADY) :
          (Rn).OMap (bwl ++ ([cw true] ++ bwl)) (bwl ++ [cw true])) =
      RecordDatum.ocomp (RLaws) (RecordDatum.otensor (RLaws) (ADY) (RecordDatum.oid (RLaws) bwl) :
          (Rn).OMap (([cw true] ++ bwl) ++ bwl) ([cw true] ++ bwl))
        (RecordDatum.ocomp (RLaws)
          (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) [cw true]) (cellCross Y N R' X E hK hO x b) :
            (Rn).OMap ([cw true] ++ (bwl ++ bwl)) ([cw true] ++ (bwl ++ bwl)))
          (RecordDatum.otensor (RLaws) (cellBlockPass Y N R' X E hK hO x true) (RecordDatum.oid (RLaws) bwl) :
            (Rn).OMap ((bwl ++ [cw true]) ++ bwl) (([cw true] ++ bwl) ++ bwl))) := by
  have hC := cellStrand_pass_actual Y x (blockWord Y b)
  have hD := obimod_cellBlockPass Y N R' X E hK hO x true hNB
  have hA : (Rn).OBimod (RLaws) (ADY) :=
    RecordDatum.obimod_ocomp (RecordDatum.obimod_rightActD (laws := RLaws) (cw true) rfl)
      (RecordDatum.obimod_otensor (RecordDatum.obimod_oid (RLaws) _)
        (obimod_realNat Y N R' X E hK hO (cellChart_actual Y b) hNC))
  have hc := obimod_realNat Y N R' X E hK hO hC hNX
  have hex := obimod_realNat Y N R' X E hK hO (g := 𝟙 (blockWord Y x)) ((EActY).id_mem _) hNSx
  have heb := obimod_realNat Y N R' X E hK hO (g := 𝟙 (blockWord Y b)) ((EActY).id_mem _) hNSb
  have a3 : RecordDatum.ocomp (RLaws) (cellCross Y N R' X E hK hO x b)
      (RecordDatum.otensor (RLaws) (cellBlockE Y N R' X E hK hO x) (cellBlockE Y N R' X E hK hO b)) =
        cellCross Y N R' X E hK hO x b :=
    eq_of_heq ((RecordDatum.heq_ocomp rfl rfl rfl (RecordDatum.heq_ocast _ _ _).symm HEq.rfl).trans
      (heq_realNat_absorb_in Y N R' X E hK hO ((StrandY x).pass (blockWord Y b)) hC))
  have a4 : RecordDatum.ocomp (RLaws)
      (RecordDatum.otensor (RLaws) (cellBlockE Y N R' X E hK hO b) (cellBlockE Y N R' X E hK hO x))
        (cellCross Y N R' X E hK hO x b) = cellCross Y N R' X E hK hO x b :=
    eq_of_heq ((RecordDatum.heq_ocomp rfl rfl rfl HEq.rfl (RecordDatum.heq_ocast _ _ _).symm).trans
      (heq_realNat_absorb_out Y N R' X E hK hO ((StrandY x).pass (blockWord Y b)) hC))
  exact RecordDatum.natural_oid_of_absorb (RLaws) (d := cw true) (cellBlockPass Y N R' X E hK hO x true) (ADY)
    (cellCross Y N R' X E hK hO x b) (cellBlockE Y N R' X E hK hO x) (cellBlockE Y N R' X E hK hO b) hD hA hc hex
    heb (cellBlockE_idem Y N R' X E hK hO x) (liftCable_absorb_left Y N R' X E hK hO x [true])
    (liftCable_absorb_right Y N R' X E hK hO x [true]) a3 a4
    (cellActD_record_square Y N R' X E hK hO hcup hpiv x b)

set_option maxHeartbeats 800000 in
include hcup hpiv in
/-- **The base identity of the turned mirror for `dᵛ`** (the premise `H` of `passDv_return_natural_of_orbit`,
Lemmas 15.16 and 15.17): at the realized passage `D₀` of the lift `x` through `dᵛ`, the realized chart `F₀` of the
block `b` and the realized return `c₀` of `x` over the word of `b`, `D₀^* (λ_b ⊗ 1) = (1 ⊗ λ_b) (c₀ ⊗ 1) (1 ⊗ D₀^*)`,
when the realized identities, returns and chart are bimodule maps. -/
theorem cellPassDv_base_natural (x b : Bool) (hNSx : CellNatural Y N R' X E (𝟙 (blockWord Y x)))
    (hNSb : CellNatural Y N R' X E (𝟙 (blockWord Y b))) (hNC : CellNatural Y N R' X E (cellChart Y b))
    (hNX : CellNatural Y N R' X E ((StrandY x).pass (blockWord Y b))) :
    RecordDatum.ocomp (RLaws) (RecordDatum.oadj (RLaws) (cellBlockPass Y N R' X E hK hO x false))
        (RecordDatum.otensor (RLaws) (ADvY) (RecordDatum.oid (RLaws) bwl) :
          (Rn).OMap ((bwl ++ [(Rn).dual (cw true)]) ++ bwl) ([(Rn).dual (cw true)] ++ bwl)) =
      RecordDatum.ocomp (RLaws) (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) bwl) (ADvY) :
          (Rn).OMap (bwl ++ (bwl ++ [(Rn).dual (cw true)])) (bwl ++ [(Rn).dual (cw true)]))
        (RecordDatum.ocomp (RLaws)
          (RecordDatum.otensor (RLaws) (cellRet Y N R' X E hK hO x b)
              (RecordDatum.oid (RLaws) [(Rn).dual (cw true)]) :
            (Rn).OMap ((bwl ++ bwl) ++ [(Rn).dual (cw true)]) ((bwl ++ bwl) ++ [(Rn).dual (cw true)]))
          (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) bwl)
              (RecordDatum.oadj (RLaws) (cellBlockPass Y N R' X E hK hO x false)) :
            (Rn).OMap (bwl ++ ([(Rn).dual (cw true)] ++ bwl)) (bwl ++ (bwl ++ [(Rn).dual (cw true)])))) := by
  have hC := cellStrand_pass_actual Y x (blockWord Y b)
  have hRb := (EActY).adjoint_mem hC
  have hPf := (EActY).adjoint_mem (cellStrand_pass_actual Y x (wireListWord Y [false]))
  have hP := heq_cellBlockRet Y N R' X E hK hO x false
  have hA : (Rn).OBimod (RLaws) (ADvY) :=
    RecordDatum.obimod_ocomp (RecordDatum.obimod_leftActDv (laws := RLaws) (cw true) rfl)
      (RecordDatum.obimod_otensor (obimod_realNat Y N R' X E hK hO (cellChart_actual Y b) hNC)
        (RecordDatum.obimod_oid (RLaws) _))
  have hc : (Rn).OBimod (RLaws) (cellRet Y N R' X E hK hO x b) := by
    have k := RecordDatum.obimod_oadj (RLaws) (obimod_realNat Y N R' X E hK hO hC hNX)
    exact cast (congrArg (fun f => (Rn).OBimod (RLaws) f) (oadj_realNat Y N R' X E hK hO hC hRb)) k
  have hex := obimod_realNat Y N R' X E hK hO (g := 𝟙 (blockWord Y x)) ((EActY).id_mem _) hNSx
  have heb := obimod_realNat Y N R' X E hK hO (g := 𝟙 (blockWord Y b)) ((EActY).id_mem _) hNSb
  have hF := realNat_id_wireSingle Y N R' X E hK hO false
  have a1 : RecordDatum.ocomp (RLaws) (RecordDatum.oadj (RLaws) (cellBlockPass Y N R' X E hK hO x false))
      (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) [(Rn).dual (cw true)])
        (cellBlockE Y N R' X E hK hO x)) = RecordDatum.oadj (RLaws) (cellBlockPass Y N R' X E hK hO x false) :=
    eq_of_heq ((RecordDatum.heq_ocomp rfl rfl rfl (hP.symm.trans (RecordDatum.heq_ocast _ _ _).symm)
      (RecordDatum.heq_otensor rfl rfl rfl rfl (heq_of_eq hF.symm) HEq.rfl)).trans
      ((heq_realNat_absorb_in Y N R' X E hK hO _ hPf).trans hP))
  have a2 : RecordDatum.ocomp (RLaws)
      (RecordDatum.otensor (RLaws) (cellBlockE Y N R' X E hK hO x) (RecordDatum.oid (RLaws) [(Rn).dual (cw true)]))
        (RecordDatum.oadj (RLaws) (cellBlockPass Y N R' X E hK hO x false)) =
          RecordDatum.oadj (RLaws) (cellBlockPass Y N R' X E hK hO x false) :=
    eq_of_heq ((RecordDatum.heq_ocomp rfl rfl rfl (RecordDatum.heq_otensor rfl rfl rfl rfl HEq.rfl
      (heq_of_eq hF.symm)) (hP.symm.trans (RecordDatum.heq_ocast _ _ _).symm)).trans
      ((heq_realNat_absorb_out Y N R' X E hK hO _ hPf).trans hP))
  have a3 : RecordDatum.ocomp (RLaws) (cellRet Y N R' X E hK hO x b)
      (RecordDatum.otensor (RLaws) (cellBlockE Y N R' X E hK hO b) (cellBlockE Y N R' X E hK hO x)) =
        cellRet Y N R' X E hK hO x b :=
    eq_of_heq ((RecordDatum.heq_ocomp rfl rfl rfl (RecordDatum.heq_ocast _ _ _).symm HEq.rfl).trans
      (heq_realNat_absorb_in Y N R' X E hK hO _ hRb))
  have a4 : RecordDatum.ocomp (RLaws)
      (RecordDatum.otensor (RLaws) (cellBlockE Y N R' X E hK hO x) (cellBlockE Y N R' X E hK hO b))
        (cellRet Y N R' X E hK hO x b) = cellRet Y N R' X E hK hO x b :=
    eq_of_heq ((RecordDatum.heq_ocomp rfl rfl rfl HEq.rfl (RecordDatum.heq_ocast _ _ _).symm).trans
      (heq_realNat_absorb_out Y N R' X E hK hO _ hRb))
  exact RecordDatum.return_oid_of_absorb (RLaws) (d := cw true)
    (RecordDatum.oadj (RLaws) (cellBlockPass Y N R' X E hK hO x false)) (ADvY) (cellRet Y N R' X E hK hO x b)
    (cellBlockE Y N R' X E hK hO x) (cellBlockE Y N R' X E hK hO b) hA hc hex heb
    (cellBlockE_idem Y N R' X E hK hO x) a1 a2 a3 a4 (cellActDv_record_square Y N R' X E hK hO hcup hpiv x b)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
