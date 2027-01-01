module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCable
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTreeHostCup
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireCupsRecord
public import SymPlGH.Evaluation.Odd.Record.LetterCableBends
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The realized host of the cell passes the cup of the wire letter (Lemma 15.17)

Lemma 15.17, Section 15 (the passages of the host through the cups and caps of the letters).

The realization of a map followed by the inverse right unitor of its target is the realization of the map followed
by the comparison of the realization words (`Realized.realize_comp_rightUnitor_inv`, `realNatAt_comp_rightUnitor_inv`).
So the cup of the wire into the word of the list `[Wᵛ, W]` is realized as the opened cup of the letter `Wᵛ`
(`ocup_eq_realNatAt_cupList`), and the record cable of the realized host through `Wᵛ W` passes that cup
(`letterCable_wire_cup`), from the host cable passing the cup of the wire (`treeHostCab_cup`). By the snake identities
it passes the cap of `Wᵛ` (`letterCable_wire_cap`); the cup of `W` being the adjoint of that cap (the pivotal bend of
the wire), it passes the cup of `W` (`letterCable_wireDual_cup`) and the cap of `W` (`letterCable_wireDual_cap`).

The host cable carries the cup beside the projection of the host on either side (`letterCable_wire_cupE`, from
`cup_tensor_of_whiskerLeft`); since the passages are cut by the projection, the cable absorbs it on the host, which
gives the cup beside the identity of the host word (`RecordDatum.letterCable_cup_of_cut_cup`). The host word of the
cell's native host is four pairs `[V^∨, V]` (`cellHostWord_eq`).
-/

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha.Realized

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains

universe u v

without_info_trees
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}
  {D : ChainData d act} {L : Type} (A : Realized D L)

/-- **The realization of a map followed by the inverse right unitor** is the realization of the map followed by the
comparison of the realization words of `V` and `V ⊗ 𝟙`. -/
theorem realize_comp_rightUnitor_inv {Z V : FreeMonoidalCategory L} (g : aread A.obj Z ⟶ aread A.obj V) :
    A.realize (V := V.tensor FreeMonoidalCategory.unit) (g ≫ (ρ_ (aread A.obj V)).inv) =
      A.realize g ≫ unitWordIso (D := D) (A.rword V) := by
  have key : (ρ_ (aread A.obj V)).inv ≫ A.rincl (V.tensor FreeMonoidalCategory.unit) =
      A.rincl V ≫ unitWordIso (D := D) (A.rword V) := by
    show (ρ_ (aread A.obj V)).inv ≫ ((A.rincl V ⊗ₘ A.rincl FreeMonoidalCategory.unit) ≫ (D.appendIso _ _).inv) =
      A.rincl V ≫ (ρ_ (D.wordObj (A.rword V))).inv ≫ (D.appendIso (A.rword V) []).inv
    have h0 : A.rincl FreeMonoidalCategory.unit = 𝟙 _ := rfl
    erw [h0, MonoidalCategory.tensorHom_id, ← Category.assoc, ← rightUnitor_inv_naturality, Category.assoc]
    rfl
  unfold realize
  simp only [Category.assoc]
  exact congrArg (d.adjoint (A.rincl Z) ≫ ·) (congrArg (g ≫ ·) key)

end SymPlGH.Evaluation.Odd.Detectors.Alpha.Realized

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker



section CutCup

without_info_trees
variable {C : Type*} [Category C] [MonoidalCategory C]

/-- **A cup carried beside the identity is carried beside an idempotent**: if `T` carries `1_U ⊗ c` to `c ⊗ e` up to
the unitors, it carries `e ⊗ c` to `c ⊗ e`. -/
theorem cup_tensor_of_whiskerLeft {U W : C} {e : U ⟶ U} (he : e ≫ e = e) {c : 𝟙_ C ⟶ W} {T : U ⊗ W ⟶ W ⊗ U}
    (h0 : (ρ_ U).inv ≫ (U ◁ c ≫ T) = (λ_ U).inv ≫ (c ⊗ₘ e)) :
    (ρ_ U).inv ≫ ((e ⊗ₘ c) ≫ T) = (λ_ U).inv ≫ (c ⊗ₘ e) := by
  calc (ρ_ U).inv ≫ ((e ⊗ₘ c) ≫ T) = e ≫ ((ρ_ U).inv ≫ (U ◁ c ≫ T)) := by
        rw [MonoidalCategory.tensorHom_def, Category.assoc, ← MonoidalCategory.rightUnitor_inv_naturality_assoc]
    _ = e ≫ ((λ_ U).inv ≫ (c ⊗ₘ e)) := by rw [h0]
    _ = (λ_ U).inv ≫ (c ⊗ₘ e) := by
        rw [MonoidalCategory.leftUnitor_inv_naturality_assoc, ← MonoidalCategory.id_tensorHom,
          MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, he]

end CutCup

namespace RecordDatum

without_info_trees
variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws) {h : List (Fin R.letters)}
  {e : R.OMap h h} {pass : ∀ c, R.OMap (h ++ [c]) ([c] ++ h)} (he : R.OBimod laws e)
  (hp : ∀ c, R.OBimod laws (pass c))

include he hp in
/-- **A cut host passing a cup beside its projection passes it beside the identity**: when the passage through the
first letter is cut by the idempotent projection `e`, the record cable through `[x, y]` absorbs `e` on the host, so
the cup law with `e ⊗ η` on the left gives the cup law with `1 ⊗ η`. -/
theorem letterCable_cup_of_cut_cup {x y : Fin R.letters} {η : R.OMap [] [x, y]} (hη : R.OBimod laws η)
    (hEE : ocomp laws e e = e)
    (hsx : ocomp laws (otensor laws (oid laws [x]) e) (ocomp laws (pass x) (otensor laws e (oid laws [x]))) = pass x)
    (hcup : ocomp laws (letterCable laws e pass [x, y]) (otensor laws e η) =
      ocast R (List.append_nil _).symm rfl (otensor laws η e)) :
    ocomp laws (letterCable laws e pass [x, y]) (otensor laws (oid laws h) η) =
      ocast R (List.append_nil _).symm rfl (otensor laws η e) := by
  refine letterCable_cup_of_cab laws he hp hη ?_
  have cE := wordRd_idem laws he hEE
  have cx := wordRd_pass_supp laws he hp hsx
  have H := congrArg (wordRd laws) hcup
  rw [wordRd_ocomp laws (obimod_otensor he hη) (obimod_letterCable laws he hp _),
    wordRd_otensor laws he hη, wordRd_letterCable laws he hp, wcable_pair, wordRd_ocast,
    wordRd_otensor laws hη he] at H
  have hab : wordRd laws e ▷ ((⟨[x]⟩ : WordCat laws) ⊗ ⟨[y]⟩) ≫ cab (A := (⟨[x]⟩ : WordCat laws)) (B := ⟨[y]⟩)
      (wordRd laws (pass x)) (wordRd laws (pass y) ≫ (⟨[y]⟩ : WordCat laws) ◁ wordRd laws e) =
      cab (A := (⟨[x]⟩ : WordCat laws)) (B := ⟨[y]⟩) (wordRd laws (pass x))
        (wordRd laws (pass y) ≫ (⟨[y]⟩ : WordCat laws) ◁ wordRd laws e) := by
    rw [whiskerRight_cab, pass_absorb_left cE cx]
  rw [MonoidalCategory.tensorHom_def', Category.assoc] at H
  erw [hab] at H
  rw [H, eqToHom_refl, Category.comp_id, show (λ_ (⟨h⟩ : WordCat laws)).inv = 𝟙 _ from rfl, Category.id_comp]
  rfl

end RecordDatum

namespace RNatCell

open SymPlGH.Even.Record


without_info_trees
open scoped Notation.Rn

without_info_trees
open scoped Notation.RLaws

without_info_trees
open scoped Notation.Cfc

without_info_trees
open scoped Notation.YB

without_info_trees
open scoped Notation.RngY

without_info_trees
open scoped Notation.ExtCY_2

without_info_trees
open scoped Notation.WAY

without_info_trees
open scoped Notation.LObjY

without_info_trees
open scoped Notation.AlphY

without_info_trees
open scoped Notation.EActY

without_info_trees
open scoped Notation.CTY

without_info_trees
open scoped Notation.CBaseY

without_info_trees
open scoped Notation.EDagY

without_info_trees
open scoped Notation.EWY

without_info_trees
open scoped Notation.cw

without_info_trees
open scoped Notation.crWord

without_info_trees
open scoped Notation.Z1

without_info_trees
open scoped Notation.HostY

without_info_trees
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
  {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  {Pi : Detectors.Alpha.aread (AlphY).obj U ⟶ Detectors.Alpha.aread (AlphY).obj U}
  (Pp : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom)


/-- **The realization of a map followed by the inverse right unitor** is the realization of the map in the target
coordinates moved back by the comparison of the base words of `W ⊗ 𝟙` and `W`. -/
theorem realNatAt_comp_rightUnitor_inv {Z W : Detectors.Alpha.AWords (LObjY)} {g : Z ⟶ W}
    (hg : g.hom ∈ (EActY).actual) (hg' : (g ≫ (ρ_ W).inv).hom ∈ (EActY).actual) {z t : List (Fin (Rn).letters)}
    (ez : WordIdx (Rn).letterDim z ≃ Fine.wordTy (YB) ((CBaseY) Z))
    (et : WordIdx (Rn).letterDim t ≃ Fine.wordTy (YB) ((CBaseY) (W ⊗ 𝟙_ _))) :
    realNatAt Y N R' X E hK hO (g ≫ (ρ_ W).inv) hg' ez et =
      realNatAt Y N R' X E hK hO g hg ez
        (et.trans ((Equiv.prodPUnit _).symm.trans ((WAY) ((AlphY).rword W) []).symm).symm) :=
  realNatAt_comp_wordIso_target Y N R' X E hK hO hg hg'
    (Detectors.Alpha.Realized.unitWordIso (D := ExtCY) ((AlphY).rword W))
    (Detectors.Alpha.Realized.realize_comp_rightUnitor_inv (AlphY) g.hom) _ (cellTransportE_unitWordIso Y _) ez et

/-- **The cup of the wire into the word of the list `[Wᵛ, W]`**: the cup `𝟙 → Wᵛ W` with the unit adjoined. -/
abbrev cupList : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ wireListWord Y [true, false] :=
  cellCupW Y ≫ wireLetterObj Y true ◁ (ρ_ (wireLetterObj Y false)).inv

/-- The cup of the wire list is actual. -/
theorem cupList_actual : (cupList Y).hom ∈ (EActY).actual := by
  have hr := (EActY).adjoint_mem ((EActY).rightUnitor_mem (Detectors.Alpha.aread (AlphY).obj (wireLetterObj Y false)))
  rw [SymPlGH.MonoidalDagger.adjoint_rightUnitor] at hr
  exact (EActY).comp_mem (ExtCY).cup_actual ((EActY).whiskerLeft_mem _ hr)

/-- The comparison of the base words of `Wᵛ W` and `Wᵛ W 𝟙`. -/
abbrev cupUnitEquiv : Fine.wordTy (YB) ((CBaseY) (wireLetterObj Y true ⊗ wireLetterObj Y false)) ≃
    Fine.wordTy (YB) ((CBaseY) ((wireLetterObj Y true ⊗ wireLetterObj Y false) ⊗ 𝟙_ _)) :=
  (Equiv.prodPUnit _).symm.trans ((WAY) ((AlphY).rword (wireLetterObj Y true ⊗ wireLetterObj Y false)) []).symm

/-- The comparison of the base words of `Wᵛ (W 𝟙)` and `(Wᵛ W) 𝟙`. -/
abbrev cupAssocEquiv : Fine.wordTy (YB) ((CBaseY) ((wireLetterObj Y true ⊗ wireLetterObj Y false) ⊗ 𝟙_ _)) ≃
    Fine.wordTy (YB) ((CBaseY) (wireListWord Y [true, false])) :=
  (((WAY) ((AlphY).rword (wireLetterObj Y true))
    ((AlphY).rword (wireLetterObj Y false) ++ (AlphY).rword (𝟙_ (Detectors.Alpha.AWords (LObjY))))).trans
    (((Equiv.refl _).prodCongr ((WAY) ((AlphY).rword (wireLetterObj Y false))
      ((AlphY).rword (𝟙_ (Detectors.Alpha.AWords (LObjY)))))).trans
      ((Equiv.prodAssoc _ _ _).symm.trans
      ((((WAY) ((AlphY).rword (wireLetterObj Y true)) ((AlphY).rword (wireLetterObj Y false))).symm.prodCongr
        (Equiv.refl _)).trans
        ((WAY) ((AlphY).rword (wireLetterObj Y true) ++ (AlphY).rword (wireLetterObj Y false))
          ((AlphY).rword (𝟙_ (Detectors.Alpha.AWords (LObjY))))).symm)))).symm

/-- The coordinates of the cup word moved by the two comparisons are those of the word of the list. -/
theorem cupCoord_trans : ((cellCupCoord N R' X E).trans (cupUnitEquiv Y)).trans (cupAssocEquiv Y) =
    cellWordEquiv Y N R' X E (wireListWord Y [true, false]) := by
  ext v
  · rfl
  · rfl

set_option maxHeartbeats 450000 in
/-- **The cup of the wire into the word of the list `[Wᵛ, W]` is realized as the opened cup of `Wᵛ`.** -/
theorem ocup_eq_realNatAt_cupList :
    RecordDatum.ocup (RLaws) (cw true) = realNatAt Y N R' X E hK hO (cupList Y) (cupList_actual Y) (Z1)
      (cellWordEquiv Y N R' X E (wireListWord Y [true, false])) := by
  have hρ := (EActY).adjoint_mem ((EActY).rightUnitor_mem
    (Detectors.Alpha.aread (AlphY).obj (wireLetterObj Y true ⊗ wireLetterObj Y false)))
  rw [SymPlGH.MonoidalDagger.adjoint_rightUnitor] at hρ
  have hg0 : (cellCupW Y ≫ (ρ_ (wireLetterObj Y true ⊗ wireLetterObj Y false)).inv).hom ∈ (EActY).actual :=
    (EActY).comp_mem (ExtCY).cup_actual hρ
  have h0 : cupList Y ≫ (α_ (wireLetterObj Y true) (wireLetterObj Y false) (𝟙_ _)).inv =
      cellCupW Y ≫ (ρ_ (wireLetterObj Y true ⊗ wireLetterObj Y false)).inv := by
    unfold cupList
    simp only [Category.assoc]
    congr 1
    monoidal
  have hgA : (cupList Y ≫ (α_ (wireLetterObj Y true) (wireLetterObj Y false) (𝟙_ _)).inv).hom ∈ (EActY).actual :=
    (EActY).comp_mem (cupList_actual Y) (ChainData.associator_inv_actual (act := EActY) _ _ _)
  have hA := realNatAt_comp_associator_inv Y N R' X E hK hO (cupList_actual Y) hgA (Z1)
    ((cellCupCoord N R' X E).trans (cupUnitEquiv Y))
  have hR := realNatAt_comp_rightUnitor_inv Y N R' X E hK hO (g := cellCupW Y) (ExtCY).cup_actual hg0 (Z1)
    ((cellCupCoord N R' X E).trans (cupUnitEquiv Y))
  rw [← cupCoord_trans]
  refine (realNatAt_cellCupW Y N R' X E hK hO).symm.trans ?_
  refine Eq.trans ?_ hA
  refine Eq.trans ?_ (realNatAt_congr Y N R' X E hK hO h0.symm hg0 hgA _ _)
  refine Eq.trans ?_ hR.symm
  have hq : (cellCupCoord N R' X E).trans ((cupUnitEquiv Y).trans (cupUnitEquiv Y).symm) = cellCupCoord N R' X E :=
    Equiv.ext fun v => (cupUnitEquiv Y).symm_apply_apply (cellCupCoord N R' X E v)
  rw [Equiv.trans_assoc]
  exact (congrArg (realNatAt Y N R' X E hK hO (cellCupW Y) (ExtCY).cup_actual (Z1)) hq).symm


/-- The realization of the identity of a word in the wire is the opened identity. -/
theorem realNat_id_wire (hU : cellWireWords Y U) :
    realNatAt Y N R' X E hK hO (𝟙 U) ((EActY).id_mem _) (cellWordEquiv Y N R' X E U) (cellWordEquiv Y N R' X E U) =
      RecordDatum.oid (RLaws) (cellWord Y N R' X E U) :=
  have hT : (CTY) (𝟙 U) = 1 :=
    (congrArg (cellTransportE Y) ((Detectors.Alpha.Realized.realize_id (AlphY) _).trans
      (rproj_wire Y hU))).trans (cellTransportE_id_of_coiso Y (crWord ((AlphY).rword U)))
  (realMat_congr Y N R' X E hK hO hT _ MatOverL.one).trans (realMat_one Y N R' X E hK hO ((AlphY).rword U))

without_info_trees
variable (hNe : CellNatural Y N R' X E e) (hsn : (Rn).Snake)
  (pass : ∀ c, (Rn).OMap (cellHostWord Y N R' X E U ++ [c]) ([c] ++ cellHostWord Y N R' X E U))
  (hp : ∀ c, (Rn).OBimod (RLaws) (pass c)) (hpass : ∀ b, pass (cw b) = cellHostWirePass Y N R' X E hK hO K Pp b)

variable (he : e.hom ∈ (EActY).actual) (hei : e ≫ e = e)
  (hpass' : ∀ b, pass (cw b) = hostWirePassOf Y N R' X E hK hO Pp he b)

set_option maxHeartbeats 510000 in
include he hei hpass' in
/-- **The realized cut passages of an actual idempotent pass the cup of the letter `Wᵛ` beside it** (Lemma 15.17): the
record cable of its passages through `Wᵛ W` carries the cup of `Wᵛ` beside the projection on the left to the cup beside the
projection on the right, when the passages through the wire letters are the realized cut passages. -/
theorem letterCable_wire_cupE_of :
    RecordDatum.ocomp (RLaws) (RecordDatum.letterCable (RLaws) (realNat Y N R' X E hK hO e he) pass
        [cw true, (Rn).dual (cw true)])
      (RecordDatum.otensor (RLaws) (realNat Y N R' X E hK hO e he) (RecordDatum.ocup (RLaws) (cw true))) =
    RecordDatum.ocast (Rn) (List.append_nil _).symm rfl
      (RecordDatum.otensor (RLaws) (RecordDatum.ocup (RLaws) (cw true)) (realNat Y N R' X E hK hO e he)) := by
  have hρ := (EActY).adjoint_mem ((EActY).rightUnitor_mem (Detectors.Alpha.aread (AlphY).obj U))
  rw [SymPlGH.MonoidalDagger.adjoint_rightUnitor] at hρ
  have hlu := (EActY).adjoint_mem ((EActY).leftUnitor_mem (Detectors.Alpha.aread (AlphY).obj U))
  rw [SymPlGH.MonoidalDagger.adjoint_leftUnitor] at hlu
  have h1c := actual_tensorHom_cell Y (g := e) he (cupList_actual Y)
  have hce := actual_tensorHom_cell Y (cupList_actual Y) he
  have hT := hostCable_actual_of Y Pp he [true, false]
  have hL := letterCable_hostCable_of Y N R' X E hK hO Pp he pass hpass' [true, false]
  have hCup := ocup_eq_realNatAt_cupList Y N R' X E hK hO
  have hG0 : (ρ_ U).inv ≫ ((U ◁ cupList Y) ≫ treeHostCab Y Pp (WireTree.ofList [true, false])) =
      (λ_ U).inv ≫ (cupList Y ⊗ₘ e) :=
    (congrArg ((ρ_ U).inv ≫ ·) (treeHostCab_cup Y Pp hei)).trans (Iso.inv_hom_id_assoc _ _)
  have hG : (ρ_ U).inv ≫ ((e ⊗ₘ cupList Y) ≫ treeHostCab Y Pp (WireTree.ofList [true, false])) =
      (λ_ U).inv ≫ (cupList Y ⊗ₘ e) :=
    cup_tensor_of_whiskerLeft hei hG0
  have hlhs := otensor_realNatAt_cast Y N R' X E hK hO (g := e) (h := cupList Y) he
    (cupList_actual Y) (ex := cellWordEquiv Y N R' X E U) (ey := cellWordEquiv Y N R' X E U) (ex' := Z1)
    (ey' := cellWordEquiv Y N R' X E (wireListWord Y [true, false])) rfl rfl rfl rfl
    (Equiv.ext fun _ => rfl) (Equiv.ext fun _ => rfl) (Equiv.ext fun _ => rfl) (Equiv.ext fun _ => rfl)
  have hrhs := otensor_realNatAt_cast Y N R' X E hK hO (g := cupList Y) (h := e) (cupList_actual Y) he
    (ex := Z1)
    (ey := cellWordEquiv Y N R' X E (wireListWord Y [true, false])) (ex' := cellWordEquiv Y N R' X E U)
    (ey' := cellWordEquiv Y N R' X E U) rfl rfl rfl rfl
    (Equiv.ext fun _ => rfl) (Equiv.ext fun _ => rfl) (Equiv.ext fun _ => rfl) (Equiv.ext fun _ => rfl)
  have hR := realNatAt_rightUnitor_inv Y N R' X E hK hO ((EActY).comp_mem h1c hT)
    ((EActY).comp_mem hρ ((EActY).comp_mem h1c hT)) (jSrc Y N R' X E (wireListWord Y [true, false]) U)
  have hLu := realNatAt_leftUnitor Y N R' X E hK hO hce ((EActY).comp_mem hlu hce)
    (jSrc Y N R' X E (wireListWord Y [true, false]) U)
  have hC := realNatAt_congr Y N R' X E hK hO hG ((EActY).comp_mem hρ ((EActY).comp_mem h1c hT))
    ((EActY).comp_mem hlu hce) (cellWordEquiv Y N R' X E U) (jSrc Y N R' X E (wireListWord Y [true, false]) U)
  change RecordDatum.ocomp (RLaws) (RecordDatum.letterCable (RLaws) (realNat Y N R' X E hK hO e he) pass
      (cellWord Y N R' X E (wireListWord Y [true, false])))
    (RecordDatum.otensor (RLaws) (realNatAt Y N R' X E hK hO e he (cellWordEquiv Y N R' X E U)
      (cellWordEquiv Y N R' X E U)) (RecordDatum.ocup (RLaws) (cw true))) = _
  rw [hL, hCup]
  refine (congrArg (RecordDatum.ocomp (RLaws) _) hlhs).trans ?_
  refine (ocomp_realNatAt Y N R' X E hK hO h1c hT _ _ _).trans ?_
  refine Eq.trans ?_ (congrArg (RecordDatum.ocast (Rn) (List.append_nil _).symm rfl) hrhs).symm
  refine (RecordDatum.ocast_ocast_symm (List.append_nil (cellWord Y N R' X E U)).symm rfl _).symm.trans ?_
  exact congrArg (RecordDatum.ocast (Rn) (List.append_nil _).symm rfl) (hR.trans (hC.trans hLu.symm))

include K hpass in
/-- **The realized host of the cell passes the cup of the letter `Wᵛ` beside its projection** (Lemma 15.17): the record
cable of its passages through `Wᵛ W` carries the cup of `Wᵛ` beside the projection on the left to the cup beside the
projection on the right, when the passages through the wire letters are the realized cut passages. -/
theorem letterCable_wire_cupE :
    RecordDatum.ocomp (RLaws) (RecordDatum.letterCable (RLaws) (cellHostE Y N R' X E hK hO K) pass
        [cw true, (Rn).dual (cw true)])
      (RecordDatum.otensor (RLaws) (cellHostE Y N R' X E hK hO K) (RecordDatum.ocup (RLaws) (cw true))) =
    RecordDatum.ocast (Rn) (List.append_nil _).symm rfl
      (RecordDatum.otensor (RLaws) (RecordDatum.ocup (RLaws) (cw true)) (cellHostE Y N R' X E hK hO K)) :=
  letterCable_wire_cupE_of Y N R' X E hK hO Pp pass (CellWordCode.he K) (CellWordCode.e_idem K) hpass

variable (he₀ : (Rn).OBimod (RLaws) (realNat Y N R' X E hK hO e he))
  (hEE : RecordDatum.ocomp (RLaws) (realNat Y N R' X E hK hO e he) (realNat Y N R' X E hK hO e he) = realNat Y N R' X E hK hO e he)
  (hEa : RecordDatum.oadj (RLaws) (realNat Y N R' X E hK hO e he) = realNat Y N R' X E hK hO e he)
  (hsw : ∀ b, RecordDatum.ocomp (RLaws) (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) [cw b]) (realNat Y N R' X E hK hO e he))
    (RecordDatum.ocomp (RLaws) (pass (cw b)) (RecordDatum.otensor (RLaws) (realNat Y N R' X E hK hO e he) (RecordDatum.oid (RLaws) [cw b]))) =
      pass (cw b))
  (huw : ∀ b, RecordDatum.ocomp (RLaws) (RecordDatum.oadj (RLaws) (pass (cw b))) (pass (cw b)) =
    RecordDatum.otensor (RLaws) (realNat Y N R' X E hK hO e he) (RecordDatum.oid (RLaws) [cw b]))
  (huw' : ∀ b, RecordDatum.ocomp (RLaws) (pass (cw b)) (RecordDatum.oadj (RLaws) (pass (cw b))) =
    RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) [cw b]) (realNat Y N R' X E hK hO e he))

include he hei hpass' he₀ hEE hsw hp in
/-- **The realized cut passages of an actual idempotent pass the cup of the letter `Wᵛ`** (Lemma 15.17): the record
cable of the passages through `Wᵛ W` carries the cup of `Wᵛ` beside the word to the cup beside the projection, the cable
absorbing the projection on the word. -/
theorem letterCable_wire_cup_of :
    RecordDatum.ocomp (RLaws) (RecordDatum.letterCable (RLaws) (realNat Y N R' X E hK hO e he) pass [cw true, (Rn).dual (cw true)])
      (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) (cellWord Y N R' X E U))
        (RecordDatum.ocup (RLaws) (cw true))) =
    RecordDatum.ocast (Rn) (List.append_nil _).symm rfl
      (RecordDatum.otensor (RLaws) (RecordDatum.ocup (RLaws) (cw true)) (realNat Y N R' X E hK hO e he)) :=
  RecordDatum.letterCable_cup_of_cut_cup (RLaws) he₀ hp (RecordDatum.obimod_ocup (RLaws) _) hEE (hsw true)
    (letterCable_wire_cupE_of Y N R' X E hK hO Pp pass he hei hpass')

include he hei hpass' he₀ hEE hsw huw hp hsn in
/-- **The realized cut passages of an actual idempotent pass the cap of the letter `Wᵛ`** (Lemma 13.25 and Section 15):
the snake partner of the cup they pass. -/
theorem letterCable_wire_cap_of :
    RecordDatum.ocomp (RLaws) (RecordDatum.otensor (RLaws) (RecordDatum.ocap (RLaws) (cw true))
        (RecordDatum.oid (RLaws) (cellWord Y N R' X E U)))
      (RecordDatum.letterCable (RLaws) (realNat Y N R' X E hK hO e he) pass [(Rn).dual (cw true), cw true]) =
    RecordDatum.ocast (Rn) rfl (List.append_nil _)
      (RecordDatum.otensor (RLaws) (realNat Y N R' X E hK hO e he) (RecordDatum.ocap (RLaws) (cw true))) :=
  RecordDatum.letterCable_cap_of_cup (RLaws) he₀ hp (RecordDatum.obimod_ocup (RLaws) _)
    (RecordDatum.obimod_ocap (RLaws) _) hEE (hsw true) (hsw false) (huw false)
    (RecordDatum.snake_opened (RLaws) hsn (cw true)) (RecordDatum.snake_opened_right (RLaws) hsn (cw true))
    (letterCable_wire_cup_of Y N R' X E hK hO Pp pass hp he hei hpass' he₀ hEE hsw)

include he hei hpass' he₀ hEE hEa hsw huw huw' hp hsn in
/-- **The realized cut passages of an actual idempotent pass the cup of the letter `W`** (Section 15): the cup of `W` is
the adjoint of the cap of `Wᵛ` (the pivotal bend of the wire). -/
theorem letterCable_wireDual_cup_of
    (hpiv : RecordDatum.oadj (RLaws) (RecordDatum.ocup (RLaws) (cw false)) = RecordDatum.ocap (RLaws) (cw true)) :
    RecordDatum.ocomp (RLaws) (RecordDatum.letterCable (RLaws) (realNat Y N R' X E hK hO e he) pass [cw false, (Rn).dual (cw false)])
      (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) (cellWord Y N R' X E U))
        (RecordDatum.ocup (RLaws) (cw false))) =
    RecordDatum.ocast (Rn) (List.append_nil _).symm rfl
      (RecordDatum.otensor (RLaws) (RecordDatum.ocup (RLaws) (cw false)) (realNat Y N R' X E hK hO e he)) := by
  have hc : RecordDatum.ocup (RLaws) (cw false) = RecordDatum.oadj (RLaws) (RecordDatum.ocap (RLaws) (cw true)) := by
    rw [← hpiv]
    exact (RecordDatum.oadj_oadj (RLaws) _ (RecordDatum.obimod_ocup (RLaws) _).1).symm
  rw [hc]
  exact RecordDatum.letterCable_cup_of_cap (RLaws) he₀ hp (RecordDatum.obimod_ocap (RLaws) _) hEa hEE
    (hsw false) (hsw true) (huw' false) (huw' true)
    (letterCable_wire_cap_of Y N R' X E hK hO Pp hsn pass hp he hei hpass' he₀ hEE hsw huw)

include he hei hpass' he₀ hEE hEa hsw huw huw' hp hsn in
/-- **The realized cut passages of an actual idempotent pass the cap of the letter `W`**: the snake partner of the cup
they pass. -/
theorem letterCable_wireDual_cap_of
    (hpiv : RecordDatum.oadj (RLaws) (RecordDatum.ocup (RLaws) (cw false)) = RecordDatum.ocap (RLaws) (cw true)) :
    RecordDatum.ocomp (RLaws) (RecordDatum.otensor (RLaws) (RecordDatum.ocap (RLaws) (cw false))
        (RecordDatum.oid (RLaws) (cellWord Y N R' X E U)))
      (RecordDatum.letterCable (RLaws) (realNat Y N R' X E hK hO e he) pass [(Rn).dual (cw false), cw false]) =
    RecordDatum.ocast (Rn) rfl (List.append_nil _)
      (RecordDatum.otensor (RLaws) (realNat Y N R' X E hK hO e he) (RecordDatum.ocap (RLaws) (cw false))) :=
  RecordDatum.letterCable_cap_of_cup (RLaws) he₀ hp (RecordDatum.obimod_ocup (RLaws) _)
    (RecordDatum.obimod_ocap (RLaws) _) hEE (hsw false) (hsw true) (huw true)
    (RecordDatum.snake_opened (RLaws) hsn (cw false)) (RecordDatum.snake_opened_right (RLaws) hsn (cw false))
    (letterCable_wireDual_cup_of Y N R' X E hK hO Pp hsn pass hp he hei hpass' he₀ hEE hEa hsw huw huw' hpiv)

include hNe hp hpass in
/-- **The realized host of the cell passes the cup of the letter `Wᵛ`** (Lemma 15.17): the record cable
of its passages through `Wᵛ W` carries the cup of `Wᵛ` beside the host to the cup beside the projection, the cable
absorbing the projection on the host. -/
theorem letterCable_wire_cup :
    RecordDatum.ocomp (RLaws) (RecordDatum.letterCable (RLaws) (cellHostE Y N R' X E hK hO K) pass
        [cw true, (Rn).dual (cw true)])
      (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) (cellHostWord Y N R' X E U))
        (RecordDatum.ocup (RLaws) (cw true))) =
    RecordDatum.ocast (Rn) (List.append_nil _).symm rfl
      (RecordDatum.otensor (RLaws) (RecordDatum.ocup (RLaws) (cw true)) (cellHostE Y N R' X E hK hO K)) :=
  letterCable_wire_cup_of Y N R' X E hK hO Pp pass hp (CellWordCode.he K) (CellWordCode.e_idem K) hpass (obimod_cellHostE Y N R' X E hK hO K hNe)
    (cellHostE_idem Y N R' X E hK hO K)
    (fun b => by rw [hpass b]; exact cellHostWirePass_supp Y N R' X E hK hO K Pp b)

include hNe hsn hp hpass in
/-- **The realized host of the cell passes the cap of the letter `Wᵛ`** (Lemma 13.25 and Section 15): the snake partner
of the cup it passes. -/
theorem letterCable_wire_cap :
    RecordDatum.ocomp (RLaws) (RecordDatum.otensor (RLaws) (RecordDatum.ocap (RLaws) (cw true))
        (RecordDatum.oid (RLaws) (cellHostWord Y N R' X E U)))
      (RecordDatum.letterCable (RLaws) (cellHostE Y N R' X E hK hO K) pass [(Rn).dual (cw true), cw true]) =
    RecordDatum.ocast (Rn) rfl (List.append_nil _)
      (RecordDatum.otensor (RLaws) (cellHostE Y N R' X E hK hO K) (RecordDatum.ocap (RLaws) (cw true))) :=
  letterCable_wire_cap_of Y N R' X E hK hO Pp hsn pass hp (CellWordCode.he K) (CellWordCode.e_idem K) hpass (obimod_cellHostE Y N R' X E hK hO K hNe)
    (cellHostE_idem Y N R' X E hK hO K)
    (fun b => by rw [hpass b]; exact cellHostWirePass_supp Y N R' X E hK hO K Pp b)
    (fun b => by rw [hpass b]; exact cellHostWirePass_unitary Y N R' X E hK hO K Pp b)

include hNe hsn hp hpass in
/-- **The realized host of the cell passes the cup of the letter `W`** (Section 15): the cup of `W` is the adjoint
of the cap of `Wᵛ` (the pivotal bend of the wire), whose passage is the adjoint of the passage of the cap. -/
theorem letterCable_wireDual_cup
    (hpiv : RecordDatum.oadj (RLaws) (RecordDatum.ocup (RLaws) (cw false)) = RecordDatum.ocap (RLaws) (cw true)) :
    RecordDatum.ocomp (RLaws) (RecordDatum.letterCable (RLaws) (cellHostE Y N R' X E hK hO K) pass
        [cw false, (Rn).dual (cw false)])
      (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) (cellHostWord Y N R' X E U))
        (RecordDatum.ocup (RLaws) (cw false))) =
    RecordDatum.ocast (Rn) (List.append_nil _).symm rfl
      (RecordDatum.otensor (RLaws) (RecordDatum.ocup (RLaws) (cw false)) (cellHostE Y N R' X E hK hO K)) :=
  letterCable_wireDual_cup_of Y N R' X E hK hO Pp hsn pass hp (CellWordCode.he K) (CellWordCode.e_idem K) hpass (obimod_cellHostE Y N R' X E hK hO K hNe)
    (cellHostE_idem Y N R' X E hK hO K) (cellHostE_adj Y N R' X E hK hO K)
    (fun b => by rw [hpass b]; exact cellHostWirePass_supp Y N R' X E hK hO K Pp b)
    (fun b => by rw [hpass b]; exact cellHostWirePass_unitary Y N R' X E hK hO K Pp b)
    (fun b => by rw [hpass b]; exact cellHostWirePass_unitary' Y N R' X E hK hO K Pp b) hpiv

include hNe hsn hp hpass in
/-- **The realized host of the cell passes the cap of the letter `W`**: the snake partner of the cup it passes. -/
theorem letterCable_wireDual_cap
    (hpiv : RecordDatum.oadj (RLaws) (RecordDatum.ocup (RLaws) (cw false)) = RecordDatum.ocap (RLaws) (cw true)) :
    RecordDatum.ocomp (RLaws) (RecordDatum.otensor (RLaws) (RecordDatum.ocap (RLaws) (cw false))
        (RecordDatum.oid (RLaws) (cellHostWord Y N R' X E U)))
      (RecordDatum.letterCable (RLaws) (cellHostE Y N R' X E hK hO K) pass [(Rn).dual (cw false), cw false]) =
    RecordDatum.ocast (Rn) rfl (List.append_nil _)
      (RecordDatum.otensor (RLaws) (cellHostE Y N R' X E hK hO K) (RecordDatum.ocap (RLaws) (cw false))) :=
  letterCable_wireDual_cap_of Y N R' X E hK hO Pp hsn pass hp (CellWordCode.he K) (CellWordCode.e_idem K) hpass (obimod_cellHostE Y N R' X E hK hO K hNe)
    (cellHostE_idem Y N R' X E hK hO K) (cellHostE_adj Y N R' X E hK hO K)
    (fun b => by rw [hpass b]; exact cellHostWirePass_supp Y N R' X E hK hO K Pp b)
    (fun b => by rw [hpass b]; exact cellHostWirePass_unitary Y N R' X E hK hO K Pp b)
    (fun b => by rw [hpass b]; exact cellHostWirePass_unitary' Y N R' X E hK hO K Pp b) hpiv

/-- **The host word of the cell's host code**: the record word of the native host `W Wᵛ W Wᵛ W Wᵛ W Wᵛ`, four pairs
`[V^∨, V]` of the datum with the wire. -/
theorem cellHostWord_eq :
    cellHostWord Y N R' X E (HostY).obj = (List.replicate 4 [RecordDatum.wireDual, RecordDatum.wire]).flatten := by
  rfl

end RNatCell

end SymPlGH.Evaluation.Odd.Record
