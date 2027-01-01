module

public import SymPlGH.Paper.Section15BundlesHostStrings
public import SymPlGH.Paper.Section15StepsLiftsRealUnitPassed
public import SymPlGH.Paper.Section15BundlesFirstUnitPassed
public import SymPlGH.Paper.Section15BundlesPairLegsAnchored
public import SymPlGH.Paper.Section15StepsBundlesEqualRealisable
public import SymPlGH.Paper.Section15BundlesPartCFamily
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.HostUnitCut
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleLetters
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCapTransport
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostUnitRecord

/-!
# Section 15.11: the unit of the host of the cell passes the lifts of the bundles (Lemmas 15.17 and 15.68)

The realized unscaled unit of the host of the cell is the product `κ` of the scales of the realized units of the two
probes times the uncut nested cups of the two blocks `Wᵛ W Wᵛ W`, followed by the cuts of their letters `W` by the
positions of the probes (`realize_hostUnit₀`). Read at the cell, the uncut nested cups keep the points of the pair
(`cellRd_hostUncut`) and, after the insertion `𝒪 → 𝒪 ⊗ ∅`, are the insertion of two cups inside cups
(`hostUncutS_ins`); the cut is an actual idempotent of the word of the wire (`hostCutA`). So the map of strings of the
unit is `κ` times the cut after the insertion of the nested cups (`cellHost_stringMap_unit_eq`), and the same holds
for the unit beside the unit, with `κ²`, the two cuts and four nested cups (`cellHost_stringMap_unitPair_eq`).

Padded to `𝒪 ⊗ 𝒪'`, the cut is a realisable idempotent commuting with the two actions (`wire_pad_proj`), which the
lift of a bundle at the first numbers carries by (L4), and the nested cups are the products of the realised units of
the unit of `𝒪 ⊗ 𝒪'`, which it passes unchanged:

* `cellHost_hu_passed`: the lift passes the anchor of the unit of the host;
* `cellHost_huu_passed`: the lift passes the anchor of the product, the unit beside the unit.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces
  SymPlGH.Evaluation.Odd.Chains SymPlGH.OrderedCoordinateMatrix
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section GenericScale

universe u v

variable {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞]
  [MonoidalPreadditive 𝒞] [MonoidalLinear ℂ 𝒞] {d : MonoidalDagger 𝒞} {act : ActualClass d} {Dc : ChainData d act}
  {Pk : Type} {Sd : Pk → Dc.ProbeSide} [Dc.FamilyLaws Sd] (U : ∀ b, Dc.UnitRealization (Sd b))

/-- The tensor product of two multiples of maps is the multiple of the tensor product by the product of scales. -/
theorem smul_tensorHom_smul_scales {A B A' B' : 𝒞} (a b : ℂ) (f : A ⟶ B) (g : A' ⟶ B') :
    (a • f) ⊗ₘ (b • g) = (a * b) • (f ⊗ₘ g) := by
  rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul]

variable (ru : ∀ b, (Sd b).probe.obj ⟶ 𝟙_ 𝒞) {side : Bool → Pk} (Xl : ∀ x, Detectors.TotalZeroLift (Sd (side x)))
  (hru : ∀ b, (Sd b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (Sd (side x)).unitPow (Xl x).n ≫ (Xl x).proj = (Sd (side x)).unitPow (Xl x).n)
  (hut : ∀ a b, (Dc.probeWordPassage (Sd a) ((U b).toReal).word).Transparent
    ((Sd b).probe.unit ≫ ((U b).toReal).incl))
  (law : ∀ x, Detectors.Alpha.AnchorLaw (Xl x).wordPassage) (V : ∀ x, Detectors.Alpha.LiftVacuum Xl x)
  (symm : Detectors.Alpha.LiftSymm (fun k => (U k).toReal) Xl)

/-- **The realized unscaled unit of the host is the product of the scales of the realized units times the tensor of
the uncut nested cups followed by the cut of the letters** (Lemma 15.17), when the uncut powers are the scales times
given states. -/
theorem realize_liftHostUnit₀_scales
    {Vt : 𝟙_ 𝒞 ⟶ Dc.wordObj (Detectors.Alpha.pw (U (side true)).toReal.word (Xl true).n)}
    {Vf : 𝟙_ 𝒞 ⟶ Dc.wordObj (Detectors.Alpha.pw (U (side false)).toReal.word (Xl false).n)}
    (ht : Detectors.Alpha.unitPowCut U (side true) (Xl true).n = (U (side true)).κ • Vt)
    (hf : Detectors.Alpha.unitPowCut U (side false) (Xl false).n = (U (side false)).κ • Vf) :
    (Detectors.Alpha.liftAlphabet (fun k => (U k).toReal) ru Xl hru fix).realize
        (Detectors.Alpha.liftHostUnit₀ (fun k => (U k).toReal) ru Xl hru fix hut law V symm).hom =
      ((U (side true)).κ * (U (side false)).κ) •
        (((λ_ (𝟙_ 𝒞)).inv ≫ (Vt ⊗ₘ Vf) ≫ (Dc.appendIso _ _).inv) ≫
          ((Dc.appendIso _ _).hom ≫ (Detectors.Alpha.powCut U (side true) (Xl true).n ⊗ₘ
            Detectors.Alpha.powCut U (side false) (Xl false).n) ≫ (Dc.appendIso _ _).inv)) := by
  rw [Detectors.Alpha.realize_liftHostUnit₀ U ru Xl hru fix hut law V symm, ht, hf, smul_tensorHom_smul_scales]
  simp only [Linear.smul_comp, Linear.comp_smul]

end GenericScale

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped RNatCell.Notation.YB RNatCell.Notation.LObjY RNatCell.Notation.AlphY RNatCell.Notation.EActY
  RNatCell.Notation.CTY RNatCell.Notation.CBaseY RNatCell.Notation.CRY RNatCell.Notation.HostY

open scoped RNatCell.Notation.ExtCY_2 RNatCell.Notation.EWY RNatCell.Notation.UReal RNatCell.Notation.LiftsY_2
  RNatCell.Notation.FixY_2 RNatCell.Notation.HutY_2 RNatCell.Notation.VacY RNatCell.Notation.Unit₀Y
  RNatCell.Notation.TUPY RNatCell.Notation.BWY RNatCell.Notation.WTY

/-- The reading at the cell of a map of the words of the wire. -/
abbrev cellRd {u w : EWY} (g : u ⟶ w) :=
  cellRead Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw g

/-- The uncut unscaled unit of the host: the tensor of the two uncut unscaled units of the probes. -/
abbrev cellHostUncut : (ExtCY).wordObj [] ⟶
    (ExtCY).wordObj (([true, false, true, false] ++ []) ++ ([true, false, true, false] ++ [])) :=
  ((ExtCY).appendIso [] []).hom ≫ (RNatCell.cellBlockUnit Y ⊗ₘ RNatCell.cellBlockUnit Y) ≫
    ((ExtCY).appendIso ([true, false, true, false] ++ []) ([true, false, true, false] ++ [])).inv

/-- The cut of the unit of the host: the tensor of the cuts of the two probes. -/
abbrev cellHostCut : (ExtCY).wordObj (([true, false, true, false] ++ []) ++ ([true, false, true, false] ++ [])) ⟶
    (ExtCY).wordObj (([true, false, true, false] ++ []) ++ ([true, false, true, false] ++ [])) :=
  ((ExtCY).appendIso ([true, false, true, false] ++ []) ([true, false, true, false] ++ [])).hom ≫
    (RNatCell.cellBlockCut Y true ⊗ₘ RNatCell.cellBlockCut Y false) ≫
      ((ExtCY).appendIso ([true, false, true, false] ++ []) ([true, false, true, false] ++ [])).inv

/-- **The realized unscaled unit of the host** (Lemma 15.17): the product of the scales of the realized units of the
two probes times the tensor of the uncut nested cups followed by the cut of the letters `W` by the positions. -/
theorem realize_hostUnit₀ :
    (AlphY).realize (Unit₀Y).hom = (((UReal) true).κ * ((UReal) false).κ) • (cellHostUncut Y ≫ cellHostCut Y) :=
  realize_liftHostUnit₀_scales (UReal) (fun k => ((UReal) k).retract) (LiftsY) (fun k => ((UReal) k).unit_retract)
    (FixY) (HutY) Y.vacLaw (VacY) Y.symm (unitPowCut_one (UReal) true) (unitPowCut_one (UReal) false)

/-- The uncut unscaled unit of the host is actual. -/
theorem cellHostUncut_actual : cellHostUncut Y ∈ (EActY).actual :=
  RNatCell.appendConj_actual Y (RNatCell.cellBlockUnit_actual Y) (RNatCell.cellBlockUnit_actual Y)

/-- The cut of the unit of the host is actual. -/
theorem cellHostCut_actual : cellHostCut Y ∈ (EActY).actual :=
  RNatCell.appendConj_actual Y (RNatCell.cellBlockCut_actual Y true) (RNatCell.cellBlockCut_actual Y false)


open scoped RNatCell.Notation.CRcomp RNatCell.Notation.CRwl RNatCell.Notation.CLcoiso RNatCell.Notation.CWcoiso
  RNatCell.Notation.CRadj RNatCell.Notation.CRtens_CRid_etc RNatCell.Notation.JCY_2 RNatCell.Notation.EDagY
  RNatCell.Notation.FRY RNatCell.Notation.PBY RNatCell.Notation.RngY

/-! ### Readings at the cell that do not move the points of the pair -/

section Kron

variable {A A' B B' Z : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype B] [DecidableEq B]
  [Fintype B'] [DecidableEq B'] [Fintype Z] [DecidableEq Z] {X : Type} [Fintype X] [DecidableEq X]

theorem one_kron_mul_one_kron_cell {A'' : Type} [Fintype A''] (a : Matrix A' A ℂ) (b : Matrix A'' A' ℂ) :
    ((1 : Matrix X X ℂ) ⊗ₖ b) * ((1 : Matrix X X ℂ) ⊗ₖ a) = (1 : Matrix X X ℂ) ⊗ₖ (b * a) := by
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

theorem rtensorMat_one_kron (a : Matrix A' A ℂ) :
    rtensorMat ((1 : Matrix X X ℂ) ⊗ₖ a) Z = (1 : Matrix X X ℂ) ⊗ₖ (a ⊗ₖ (1 : Matrix Z Z ℂ)) := by
  ext ⟨x, y, z⟩ ⟨x', y', z'⟩
  simp only [rtensorMat, Matrix.of_apply, Matrix.kroneckerMap_apply]
  ring

end Kron

/-- The reading takes composites of actual maps to products. -/
theorem cellRd_comp {u v w : EWY} {g : u ⟶ v} {h : v ⟶ w} (hg : g ∈ (EActY).actual) (hh : h ∈ (EActY).actual) :
    cellRd Y (g ≫ h) = cellRd Y h * cellRd Y g :=
  (CRcomp) hg hh

/-- The reading of a tensor product of actual maps: the left tensor rule after the right tensor rule. -/
theorem cellRd_tensorHom {u v u' v' : EWY} {g : u ⟶ v} {h : u' ⟶ v'} (hg : g ∈ (EActY).actual)
    (hh : h ∈ (EActY).actual) :
    cellRd Y (g ⊗ₘ h) = ltensorMat (FRY v) (cellRd Y h) * rtensorMat (cellRd Y g) (WTY u') :=
  (CRtens) hg hh

/-- The inverse comparison of words reads as the bijection. -/
theorem cellRd_appendIso_hom (T T' : List Bool) :
    cellRd Y ((ExtCY).appendIso T T').hom =
      (1 : Matrix TUPY TUPY ℂ) ⊗ₖ ofEquiv (wireAppendEquiv (ExtCY) (YB)
        (Sum.elim (fun a => ((RngY) a).base) ReadWords.ProjLetter.base) T T') :=
  cellRead_appendIso_hom Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv T T'

/-- The comparison of words reads as the inverse bijection. -/
theorem cellRd_appendIso_inv (T T' : List Bool) :
    cellRd Y ((ExtCY).appendIso T T').inv =
      (1 : Matrix TUPY TUPY ℂ) ⊗ₖ ofEquiv (wireAppendEquiv (ExtCY) (YB)
        (Sum.elim (fun a => ((RngY) a).base) ReadWords.ProjLetter.base) T T').symm :=
  cellRead_appendIso_inv Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv T T'

/-- **A compared tensor product of maps that keep the points reads as the compared Kronecker product.** -/
theorem cellRd_appendConj {l m l' m' : List Bool} {f : (ExtCY).wordObj l ⟶ (ExtCY).wordObj l'}
    {g : (ExtCY).wordObj m ⟶ (ExtCY).wordObj m'} (hf : f ∈ (EActY).actual) (hg : g ∈ (EActY).actual)
    {a : Matrix (WTY ((ExtCY).wordObj l')) (WTY ((ExtCY).wordObj l)) ℂ}
    {b : Matrix (WTY ((ExtCY).wordObj m')) (WTY ((ExtCY).wordObj m)) ℂ}
    (ha : cellRd Y f = (1 : Matrix TUPY TUPY ℂ) ⊗ₖ a) (hb : cellRd Y g = (1 : Matrix TUPY TUPY ℂ) ⊗ₖ b) :
    cellRd Y (((ExtCY).appendIso l m).hom ≫ (f ⊗ₘ g) ≫ ((ExtCY).appendIso l' m').inv) =
      (1 : Matrix TUPY TUPY ℂ) ⊗ₖ (ofEquiv (wireAppendEquiv (ExtCY) (YB)
        (Sum.elim (fun a => ((RngY) a).base) ReadWords.ProjLetter.base) l' m').symm * (a ⊗ₖ b) *
        ofEquiv (wireAppendEquiv (ExtCY) (YB) (Sum.elim (fun a => ((RngY) a).base) ReadWords.ProjLetter.base) l m)) := by
  have hfg := actual_tensorHom_mem (EActY) hf hg
  rw [cellRd_comp Y ((ExtCY).appendIso_hom_actual l m) ((EActY).comp_mem hfg ((ExtCY).appendIso_inv_actual l' m')),
    cellRd_comp Y hfg ((ExtCY).appendIso_inv_actual l' m'), cellRd_tensorHom Y hf hg, ha, hb,
    Evaluation.Frames.ltensorMat_one_kron _ (RNatCell.cellFrame_unitary Y _).2, rtensorMat_one_kron,
    one_kron_mul_one_kron_cell,
    cellRd_appendIso_hom, cellRd_appendIso_inv, one_kron_mul_one_kron_cell, one_kron_mul_one_kron_cell,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]


/-- **The cup of the wire reads as the coordinate copairing beside the points.** -/
theorem cellRd_cupWire : cellRd Y (RNatCell.cupWire Y) =
    (1 : Matrix TUPY TUPY ℂ) ⊗ₖ
      (((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (CodeFamily.Carrier.rightUnitorMat (Fin q))ᴴ) *
        (CodeFamily.Carrier.onesRow (Fin q) * (coordinateCopy (C := Fin q))ᴴ)ᴴ) :=
  (congrArg (cellRd Y) (RNatCell.realize_cellCupW Y)).symm.trans (RNatCell.cellLastRead_cellCupW Y)

/-- **The adjoint cap of the wire reads as the adjoint of the reading of the cap.** -/
theorem cellRd_capAdjWire : cellRd Y (RNatCell.capAdjWire Y) =
    ((1 : Matrix TUPY TUPY ℂ) ⊗ₖ
      ((coordinateCopy (C := Fin q) * (CodeFamily.Carrier.onesRow (Fin q))ᴴ)ᴴ *
        ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ CodeFamily.Carrier.rightUnitorMat (Fin q))))ᴴ := by
  refine (congrArg (cellRd Y) (RNatCell.realize_cellCapW_adj Y)).symm.trans ?_
  refine (cellLastRead_adjoint Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv (g := RNatCell.cellCapW Y) (ExtCY).cap_actual).trans ?_
  exact congrArg Matrix.conjTranspose (RNatCell.cellLastRead_cellCapW Y)


/-- The bijection of the coordinates of a concatenation of words of the wire. -/
abbrev wA (T T' : List Bool) :=
  wireAppendEquiv (ExtCY) (YB) (Sum.elim (fun a => ((RngY) a).base) ReadWords.ProjLetter.base) T T'

/-- The identity of a word of the wire reads as the identity. -/
theorem cellRd_id (l : List Bool) :
    cellRd Y (𝟙 ((ExtCY).wordObj l)) =
      (1 : Matrix TUPY TUPY ℂ) ⊗ₖ (1 : Matrix (WTY ((ExtCY).wordObj l)) (WTY ((ExtCY).wordObj l)) ℂ) :=
  ((CRid) ((CWcoiso) l)).trans Matrix.one_kronecker_one.symm

/-- The matrix of the adjoint cap of the wire on the coordinates. -/
abbrev capAdjM : Matrix (WTY ((ExtCY).wordObj [false, true])) (WTY ((ExtCY).wordObj [])) ℂ :=
  ((coordinateCopy (C := Fin q) * (CodeFamily.Carrier.onesRow (Fin q))ᴴ)ᴴ *
    ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ CodeFamily.Carrier.rightUnitorMat (Fin q)))ᴴ

/-- The matrix of the cup of the wire on the coordinates. -/
abbrev cellCupM : Matrix (WTY ((ExtCY).wordObj [true, false])) (WTY ((ExtCY).wordObj [])) ℂ :=
  ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (CodeFamily.Carrier.rightUnitorMat (Fin q))ᴴ) *
    (CodeFamily.Carrier.onesRow (Fin q) * (coordinateCopy (C := Fin q))ᴴ)ᴴ

/-- The matrix of the adjoint cap of the wire beside the letter `W`. -/
abbrev capBesideM : Matrix (WTY ((ExtCY).wordObj [false, true, false])) (WTY ((ExtCY).wordObj [false])) ℂ :=
  ofEquiv (wA Y [false, true] [false]).symm *
    ((capAdjM Y) ⊗ₖ (1 : Matrix (WTY ((ExtCY).wordObj [false])) (WTY ((ExtCY).wordObj [false])) ℂ)) *
    ofEquiv (wA Y [] [false])

/-- The matrix of the insertion of the adjoint cap between the letters of `Wᵛ W`. -/
abbrev capInsM : Matrix (WTY ((ExtCY).wordObj [true, false, true, false])) (WTY ((ExtCY).wordObj [true, false])) ℂ :=
  ofEquiv (wA Y [true] [false, true, false]).symm *
    ((1 : Matrix (WTY ((ExtCY).wordObj [true])) (WTY ((ExtCY).wordObj [true])) ℂ) ⊗ₖ capBesideM Y) *
    ofEquiv (wA Y [true] [false])

theorem cellRd_capInsert : cellRd Y (RNatCell.capInsert Y) = (1 : Matrix TUPY TUPY ℂ) ⊗ₖ capInsM Y := by
  have hX := cellRd_appendConj Y (l := []) (m := [false]) (l' := [false, true]) (m' := [false])
    (RNatCell.capAdjWire_actual Y) ((EActY).id_mem _)
    ((cellRd_capAdjWire Y).trans (by rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]))
    (cellRd_id Y [false])
  exact cellRd_appendConj Y (l := [true]) (m := [false]) (l' := [true]) (m' := [false, true, false])
    ((EActY).id_mem _) (RNatCell.appendConj_actual Y (RNatCell.capAdjWire_actual Y) ((EActY).id_mem _))
    (cellRd_id Y [true]) hX

/-- The matrix of the uncut nested cup of the wire. -/
abbrev nestM : Matrix (WTY ((ExtCY).wordObj [true, false, true, false])) (WTY ((ExtCY).wordObj [])) ℂ :=
  capInsM Y * cellCupM Y

theorem cellRd_nestedCup : cellRd Y ((ExtCY).nestedCup (𝟙 _)) = (1 : Matrix TUPY TUPY ℂ) ⊗ₖ nestM Y := by
  rw [RNatCell.nestedCup_one_eq_cupWire, cellRd_comp Y (RNatCell.cupWire_actual Y) (RNatCell.capInsert_actual Y),
    cellRd_capInsert, cellRd_cupWire, one_kron_mul_one_kron_cell]

/-- The matrix of the uncut unscaled unit of a probe. -/
abbrev blockM : Matrix (WTY ((ExtCY).wordObj ([true, false, true, false] ++ []))) (WTY ((ExtCY).wordObj [])) ℂ :=
  ofEquiv (wA Y [true, false, true, false] []).symm *
  (nestM Y ⊗ₖ (1 : Matrix (WTY ((ExtCY).wordObj [])) (WTY ((ExtCY).wordObj [])) ℂ)) * ofEquiv (wA Y [] [])

theorem cellRd_blockUnit : cellRd Y (RNatCell.cellBlockUnit Y) = (1 : Matrix TUPY TUPY ℂ) ⊗ₖ blockM Y :=
  cellRd_appendConj Y (RNatCell.nestedCup_one_actual Y) ((EActY).id_mem _) (cellRd_nestedCup Y) (cellRd_id Y [])

/-- The matrix of the uncut unscaled unit of the host. -/
abbrev uncutM : Matrix (WTY ((ExtCY).wordObj (([true, false, true, false] ++ []) ++ ([true, false, true, false] ++ []))))
    (WTY ((ExtCY).wordObj [])) ℂ :=
  ofEquiv (wA Y ([true, false, true, false] ++ []) ([true, false, true, false] ++ [])).symm *
  (blockM Y ⊗ₖ blockM Y) * ofEquiv (wA Y [] [])

/-- **The uncut unscaled unit of the host keeps the points**: it reads as the identity of the points beside the
nested cups of the two blocks. -/
theorem cellRd_hostUncut : cellRd Y (cellHostUncut Y) = (1 : Matrix TUPY TUPY ℂ) ⊗ₖ uncutM Y :=
  cellRd_appendConj Y (RNatCell.cellBlockUnit_actual Y) (RNatCell.cellBlockUnit_actual Y) (cellRd_blockUnit Y)
    (cellRd_blockUnit Y)


/-- The list of the letters of the host. -/
abbrev cellHostList : List Bool := ([true, false, true, false] ++ []) ++ ([true, false, true, false] ++ [])

section OfEquiv

variable {X X' Z W : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] [Fintype Z] [Fintype W]

theorem ofEquiv_mul' (e : X ≃ X') (B : Matrix X Z ℂ) : ofEquiv e * B = B.submatrix e.symm id := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_equiv e _ (fun y => if i = y then B (e.symm y) j else 0)
    (fun x => by simp [ofEquiv])]
  simp

theorem mul_ofEquiv' (A : Matrix W X' ℂ) (e : X ≃ X') : A * ofEquiv e = A.submatrix id e := by
  ext i j
  simp [Matrix.mul_apply, ofEquiv]

end OfEquiv

theorem card_eq_both {n : ℕ} (a b : Fin n) :
    (({x | a = x ∧ b = x} : Finset (Fin n)).card : ℂ) = if a = b then 1 else 0 := by
  by_cases h : a = b
  · subst h
    have : ({x | a = x ∧ a = x} : Finset (Fin n)) = {a} := by
      ext x; simp [eq_comm]
    rw [this, if_pos rfl, Finset.card_singleton, Nat.cast_one]
  · have : ({x | a = x ∧ b = x} : Finset (Fin n)) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨rfl, rfl⟩; exact h rfl
    rw [this, if_neg h, Finset.card_empty, Nat.cast_zero]

theorem cellCupM_apply (a b : Fin q) :
    cellCupM Y (show WTY ((ExtCY).wordObj [true, false]) from (a, b, ())) () = if a = b then 1 else 0 := by
  show (((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (CodeFamily.Carrier.rightUnitorMat (Fin q))ᴴ) *
    (CodeFamily.Carrier.onesRow (Fin q) * (coordinateCopy (C := Fin q))ᴴ)ᴴ) (a, b, ()) () = _
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    CodeFamily.Carrier.rightUnitorMat, CodeFamily.Carrier.onesRow, coordinateCopy, Matrix.conjTranspose_apply]
  exact card_eq_both a b

theorem capAdjM_apply (a b : Fin q) :
    capAdjM Y (show WTY ((ExtCY).wordObj [false, true]) from (a, b, ())) () = if a = b then 1 else 0 := by
  show (((coordinateCopy (C := Fin q) * (CodeFamily.Carrier.onesRow (Fin q))ᴴ)ᴴ *
    ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ CodeFamily.Carrier.rightUnitorMat (Fin q)))ᴴ) (a, b, ()) () = _
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    CodeFamily.Carrier.rightUnitorMat, CodeFamily.Carrier.onesRow, coordinateCopy, Matrix.conjTranspose_apply]
  exact card_eq_both a b


theorem one_wt_true (a c : Fin q) :
    (1 : Matrix (WTY ((ExtCY).wordObj [true])) (WTY ((ExtCY).wordObj [true])) ℂ)
      (show WTY ((ExtCY).wordObj [true]) from (a, ())) (show WTY ((ExtCY).wordObj [true]) from (c, ())) =
      if a = c then 1 else 0 := by
  rw [Matrix.one_apply]
  exact if_congr ⟨fun h => congrArg Prod.fst h, fun h => by subst h; rfl⟩ rfl rfl

theorem one_wt_false (a c : Fin q) :
    (1 : Matrix (WTY ((ExtCY).wordObj [false])) (WTY ((ExtCY).wordObj [false])) ℂ)
      (show WTY ((ExtCY).wordObj [false]) from (a, ())) (show WTY ((ExtCY).wordObj [false]) from (c, ())) =
      if a = c then 1 else 0 := by
  rw [Matrix.one_apply]
  exact if_congr ⟨fun h => congrArg Prod.fst h, fun h => by subst h; rfl⟩ rfl rfl

theorem capBesideM_apply (a b c d : Fin q) :
    capBesideM Y (show WTY ((ExtCY).wordObj [false, true, false]) from (a, b, c, ()))
        (show WTY ((ExtCY).wordObj [false]) from (d, ())) =
      (if a = b then 1 else 0) * (if c = d then 1 else 0) := by
  have e1 : wA Y [false, true] [false] (show WTY ((ExtCY).wordObj [false, true, false]) from (a, b, c, ())) =
      (show WTY ((ExtCY).wordObj [false, true]) from (a, b, ()), show WTY ((ExtCY).wordObj [false]) from (c, ())) :=
    rfl
  have e2 : wA Y [] [false] (show WTY ((ExtCY).wordObj [false]) from (d, ())) =
      (show WTY ((ExtCY).wordObj []) from (), show WTY ((ExtCY).wordObj [false]) from (d, ())) := rfl
  unfold capBesideM
  rw [ofEquiv_mul', mul_ofEquiv', Matrix.submatrix_apply, Matrix.submatrix_apply, Equiv.symm_symm]
  simp only [id]
  rw [e1, e2, Matrix.kroneckerMap_apply, capAdjM_apply, one_wt_false]

theorem capInsM_apply (a b c d e f : Fin q) :
    capInsM Y (show WTY ((ExtCY).wordObj [true, false, true, false]) from (a, b, c, d, ()))
        (show WTY ((ExtCY).wordObj [true, false]) from (e, f, ())) =
      (if a = e then 1 else 0) * ((if b = c then 1 else 0) * (if d = f then 1 else 0)) := by
  have e1 : wA Y [true] [false, true, false]
      (show WTY ((ExtCY).wordObj [true, false, true, false]) from (a, b, c, d, ())) =
      (show WTY ((ExtCY).wordObj [true]) from (a, ()),
        show WTY ((ExtCY).wordObj [false, true, false]) from (b, c, d, ())) := rfl
  have e2 : wA Y [true] [false] (show WTY ((ExtCY).wordObj [true, false]) from (e, f, ())) =
      (show WTY ((ExtCY).wordObj [true]) from (e, ()), show WTY ((ExtCY).wordObj [false]) from (f, ())) := rfl
  unfold capInsM
  rw [ofEquiv_mul', mul_ofEquiv', Matrix.submatrix_apply, Matrix.submatrix_apply, Equiv.symm_symm]
  simp only [id]
  rw [e1, e2, Matrix.kroneckerMap_apply, capBesideM_apply, one_wt_true]


theorem nestM_apply (a b c d : Fin q) :
    nestM Y (show WTY ((ExtCY).wordObj [true, false, true, false]) from (a, b, c, d, ())) () =
      (if a = d then 1 else 0) * (if b = c then 1 else 0) := by
  rw [nestM, Matrix.mul_apply]
  change (∑ x : Fin q × Fin q × Unit, capInsM Y (show WTY ((ExtCY).wordObj [true, false, true, false]) from
    (a, b, c, d, ())) x * cellCupM Y x ()) = _
  have h : ∀ x : Fin q × Fin q × Unit,
      capInsM Y (show WTY ((ExtCY).wordObj [true, false, true, false]) from (a, b, c, d, ())) x * cellCupM Y x () =
      (if a = x.1 then 1 else 0) * ((if b = c then 1 else 0) * (if d = x.2.1 then 1 else 0)) *
        (if x.1 = x.2.1 then 1 else 0) := by
    rintro ⟨e, f, ⟨⟩⟩
    rw [capInsM_apply, cellCupM_apply]
  rw [Finset.sum_congr rfl (fun x _ => h x), Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fintype.sum_unique]
  by_cases hbc : b = c <;> by_cases had : a = d <;> simp [hbc, had, eq_comm]


theorem blockM_apply (a b c d : Fin q) :
    blockM Y (show WTY ((ExtCY).wordObj ([true, false, true, false] ++ [])) from (a, b, c, d, ())) () =
      (if a = d then 1 else 0) * (if b = c then 1 else 0) := by
  have e1 : wA Y [true, false, true, false] []
      (show WTY ((ExtCY).wordObj ([true, false, true, false] ++ [])) from (a, b, c, d, ())) =
      (show WTY ((ExtCY).wordObj [true, false, true, false]) from (a, b, c, d, ()),
        show WTY ((ExtCY).wordObj []) from ()) := rfl
  have e2 : wA Y [] [] (show WTY ((ExtCY).wordObj ([] ++ [])) from ()) =
      (show WTY ((ExtCY).wordObj []) from (), show WTY ((ExtCY).wordObj []) from ()) := rfl
  unfold blockM
  rw [ofEquiv_mul', mul_ofEquiv', Matrix.submatrix_apply, Matrix.submatrix_apply, Equiv.symm_symm]
  simp only [id]
  rw [e1, e2, Matrix.kroneckerMap_apply, nestM_apply]
  simp

/-- **The entries of the uncut unscaled unit of the host**: the two nested cups. -/
theorem uncutM_apply (a b c d e f g h : Fin q) :
    uncutM Y (show WTY ((ExtCY).wordObj cellHostList) from (a, b, c, d, e, f, g, h, ())) () =
      ((if a = d then 1 else 0) * (if b = c then 1 else 0)) *
        ((if e = h then 1 else 0) * (if f = g then 1 else 0)) := by
  have e1 : wA Y ([true, false, true, false] ++ []) ([true, false, true, false] ++ [])
      (show WTY ((ExtCY).wordObj cellHostList) from (a, b, c, d, e, f, g, h, ())) =
      (show WTY ((ExtCY).wordObj ([true, false, true, false] ++ [])) from (a, b, c, d, ()),
        show WTY ((ExtCY).wordObj ([true, false, true, false] ++ [])) from (e, f, g, h, ())) := rfl
  have e2 : wA Y [] [] (show WTY ((ExtCY).wordObj ([] ++ [])) from ()) =
      (show WTY ((ExtCY).wordObj []) from (), show WTY ((ExtCY).wordObj []) from ()) := rfl
  unfold uncutM
  rw [ofEquiv_mul', mul_ofEquiv', Matrix.submatrix_apply, Matrix.submatrix_apply, Equiv.symm_symm]
  simp only [id]
  rw [e1, e2, Matrix.kroneckerMap_apply, blockM_apply, blockM_apply]



/-- **The cut of the unit of the host as a map of the word of the wire** over the alphabet of the cell. -/
abbrev hostCutA : wire (LObjY) cellHostList ⟶ wire (LObjY) cellHostList := InducedCategory.homMk (cellHostCut Y)


/-- The cut of the unit of the host on the word of the wire realizes as the cut. -/
theorem realize_hostCutA : (AlphY).realize (hostCutA Y).hom = cellHostCut Y := by
  change (EDagY).adjoint ((AlphY).rincl (wire (LObjY) cellHostList)) ≫ cellHostCut Y ≫
    (AlphY).rincl (wire (LObjY) cellHostList) = cellHostCut Y
  rw [RNatCell.rincl_wire, eqToHom_refl]
  erw [(EDagY).adjoint_id, Category.id_comp, Category.comp_id]

/-- The cut of the unit of the host on the word of the wire is actual. -/
theorem hostCutA_actual : (hostCutA Y).hom ∈ (EActY).actual := cellHostCut_actual Y

/-- **The cut of the unit of the host is idempotent.** -/
theorem cellHostCut_idem : cellHostCut Y ≫ cellHostCut Y = cellHostCut Y :=
  Detectors.Alpha.conj_tensor₂_idem ((ExtCY).appendIso _ _)
    (Detectors.Alpha.powCut_idem (UReal) (fun b => (RNatCell.cellUnitReal_pos Y b).2) true 1)
    (Detectors.Alpha.powCut_idem (UReal) (fun b => (RNatCell.cellUnitReal_pos Y b).2) false 1)

theorem hostCutA_idem : hostCutA Y ≫ hostCutA Y = hostCutA Y :=
  InducedCategory.hom_ext (cellHostCut_idem Y)

/-- The reading of an actual multiple of an actual map is the multiple of the reading. -/
theorem cellRd_smul {u w : EWY} {g : u ⟶ w} (hg : g ∈ (EActY).actual) {c : ℂ} (hcg : c • g ∈ (EActY).actual) :
    cellRd Y (c • g) = c • cellRd Y g :=
  cellRead_smul_of_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv hg hcg

/-- The scale of the unscaled unit of the host: the product of the scales of the realized units of the probes. -/
abbrev hostUnitScale : ℂ := ((UReal) true).κ * ((UReal) false).κ

/-- The map of strings of the cut of the unit of the host, on the legs of the host. -/
abbrev hostCutS : Matrix ((shoreFamily Y.M).Tup bundleSort × strType q (cellLegs ((AlphY).rword (HostY).obj)))
    ((shoreFamily Y.M).Tup bundleSort × strType q (cellLegs ((AlphY).rword (HostY).obj))) ℂ :=
  cellHost_stringMap Y (U := wire (LObjY) cellHostList) (W := wire (LObjY) cellHostList) (hostCutA Y)

/-- The map of strings of the uncut unscaled unit of the host. -/
abbrev hostUncutS : Matrix ((shoreFamily Y.M).Tup bundleSort × strType q (cellLegs ((AlphY).rword (HostY).obj)))
    ((shoreFamily Y.M).Tup bundleSort × strType q (cellLegs ((AlphY).rword (𝟙_ (Detectors.Alpha.AWords (LObjY))))))
    ℂ :=
  (cellRd Y (cellHostUncut Y)).submatrix (cellStringEquiv Y (HostY).obj)
    (cellStringEquiv Y (𝟙_ (Detectors.Alpha.AWords (LObjY))))

/-- **The map of strings of the unit of the host is the cut after the uncut nested cups**, times the scale. -/
theorem cellHost_stringMap_unit_eq :
    cellHost_stringMap Y (RNatCell.CellWordCode.uOf (RNatCell.wholeHostCode Y)) =
      hostUnitScale Y • (hostCutS Y * hostUncutS Y) := by
  have hU := (RNatCell.wholeHostCode Y).hu
  have hA : hostUnitScale Y • (cellHostUncut Y ≫ cellHostCut Y) ∈ (EActY).actual :=
    (realize_hostUnit₀ Y) ▸ Detectors.Alpha.DetectorFamily.realize_actual (A := AlphY) hU
  have hZ := (EActY).comp_mem (cellHostUncut_actual Y) (cellHostCut_actual Y)
  have e1 : cellHost_stringMap Y (RNatCell.CellWordCode.uOf (RNatCell.wholeHostCode Y)) =
      (cellRd Y (hostUnitScale Y • (cellHostUncut Y ≫ cellHostCut Y))).submatrix (cellStringEquiv Y (HostY).obj)
        (cellStringEquiv Y (𝟙_ (Detectors.Alpha.AWords (LObjY)))) :=
    congrArg (fun φ => (cellRd Y φ).submatrix (cellStringEquiv Y (HostY).obj)
      (cellStringEquiv Y (𝟙_ (Detectors.Alpha.AWords (LObjY))))) (realize_hostUnit₀ Y)
  have e2 : hostCutS Y = (cellRd Y (cellHostCut Y)).submatrix (cellStringEquiv Y (HostY).obj)
      (cellStringEquiv Y (HostY).obj) :=
    congrArg (fun φ => (cellRd Y φ).submatrix (cellStringEquiv Y (HostY).obj) (cellStringEquiv Y (HostY).obj))
      (realize_hostCutA Y)
  rw [e1, e2, cellRd_smul Y hZ hA, cellRd_comp Y (cellHostUncut_actual Y) (cellHostCut_actual Y)]
  ext i j
  rw [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.mul_apply]
  congr 1
  exact (Fintype.sum_equiv (cellStringEquiv Y (HostY).obj) _ _ (fun y => rfl)).symm


theorem powNestedVec_two_apply (a b c d e f g h : Fin q) :
    powNestedVec 2 (show strType q (realPow 2) from (a, b, c, d, e, f, g, h, ())) =
      ((if a = d then 1 else 0) * (if b = c then 1 else 0)) *
        ((if e = h then 1 else 0) * (if f = g then 1 else 0)) := by
  change nestedCupVec (show strType q realString from (a, b, c, d, ())) *
      (nestedCupVec (show strType q realString from (e, f, g, h, ())) * 1) = _
  simp only [nestedCupVec, mul_one]
  by_cases h1 : a = d <;> by_cases h2 : b = c <;> by_cases h3 : e = h <;> by_cases h4 : f = g <;>
    simp [h1, h2, h3, h4]

/-- A map after the insertion `𝒪 → 𝒪 ⊗ ∅` is read at the empty string. -/
theorem mul_emptyIns_apply {Z : Type} [Fintype Z] [DecidableEq Z]
    (A : Matrix Z ((shoreFamily Y.M).Tup bundleSort × strType q []) ℂ) (z : Z) (τ : (shoreFamily Y.M).Tup bundleSort) :
    (A * emptyIns (M := Y.M) (sort := bundleSort) (q := q)) z τ = A z (τ, ()) := by
  rw [Matrix.mul_apply]
  change ∑ x : (shoreFamily Y.M).Tup bundleSort × Unit, A z x * (if x.1 = τ then 1 else 0) = _
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single τ (fun x hx => by simp [hx])]
  simp

/-- **The uncut nested cups after the insertion of `𝒪 → 𝒪 ⊗ ∅`** are the insertion of the two nested cups: the
product of two realised units at the unit of the list algebra. -/
theorem hostUncutS_ins : hostUncutS Y * cellUnitIns Y =
    (insertVec (shoreFamily Y.M) bundleSort (powNestedVec (q := q) 2) :
      Matrix ((shoreFamily Y.M).Tup bundleSort × strType q (cellLegs ((AlphY).rword (HostY).obj)))
        ((shoreFamily Y.M).Tup bundleSort) ℂ) := by
  ext ⟨τ', t⟩ τ
  rw [mul_emptyIns_apply]
  change strType q (realPow 2) at t
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, ⟨⟩⟩ := t
  have e := congrFun (congrFun (cellRd_hostUncut Y)
    (cellStringEquiv Y (HostY).obj (τ', (a1, a2, a3, a4, a5, a6, a7, a8, ()))))
    (cellStringEquiv Y (𝟙_ (Detectors.Alpha.AWords (LObjY))) (τ, ()))
  rw [Matrix.kroneckerMap_apply] at e
  refine e.trans ?_
  change (1 : Matrix TUPY TUPY ℂ) (cellTupEquiv Y τ') (cellTupEquiv Y τ) *
      uncutM Y (show WTY ((ExtCY).wordObj cellHostList) from (a1, a2, a3, a4, a5, a6, a7, a8, ())) () = _
  rw [uncutM_apply, Matrix.one_apply]
  simp only [insertVec, Matrix.of_apply]
  rw [powNestedVec_two_apply]
  by_cases hτ : τ' = τ
  · subst hτ
    simp
  · have hne : cellTupEquiv Y τ' ≠ cellTupEquiv Y τ := (cellTupEquiv Y).injective.ne hτ
    simp [hτ, hne]


/-! ### The padding to the two places of `𝒪 ⊗ 𝒪'` -/

section Pad

variable {F : CodeFamily Bool} {n : ℕ} {σ : Fin n → Bool} {Yt Yt' : Type} [Fintype Yt] [DecidableEq Yt] [Fintype Yt']
  [DecidableEq Yt']

theorem pairHat_smul' (c : ℂ) (f : Matrix (F.Tup σ × Yt') (F.Tup σ × Yt) ℂ) :
    pairHat σ (c • f) = c • pairHat σ f := by
  ext p p'
  simp only [pairHat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

end Pad

/-- **The padding of a map that inserts a vector after the insertion of `𝒪 → 𝒪 ⊗ ∅`** inserts the vector into
`(𝒪 ⊗ 𝒪') ⊗ T`. -/
theorem pairHat_mul_emptyIns_of {T : List Bool} {M : pair.ShoreMatrices C finite S.charts}
    {f : Matrix ((shoreFamily M).Tup bundleSort × strType q T) ((shoreFamily M).Tup bundleSort × strType q []) ℂ}
    {v : strType q T → ℂ}
    (hf : f * emptyIns (M := M) (sort := bundleSort) (q := q) = insertVec (shoreFamily M) bundleSort v) :
    pairHat bundleSort f * emptyIns (M := M) (sort := bundleSort4) (q := q) =
      insertVec (shoreFamily M) bundleSort4 v := by
  ext ⟨p, t⟩ η
  have e1 : ∀ (A : Matrix ((shoreFamily M).Tup bundleSort4 × strType q T)
      ((shoreFamily M).Tup bundleSort4 × strType q []) ℂ) z,
      (A * emptyIns (M := M) (sort := bundleSort4) (q := q)) z η = A z (η, ()) := by
    intro A z
    rw [Matrix.mul_apply]
    change ∑ x : (shoreFamily M).Tup bundleSort4 × Unit, A z x * (if x.1 = η then 1 else 0) = _
    rw [Fintype.sum_prod_type, Fintype.sum_eq_single η (fun x hx => by simp [hx])]
    simp
  have e2 : ∀ z τ, f z (τ, ()) = insertVec (shoreFamily M) bundleSort v z τ := by
    intro z τ
    rw [← hf, Matrix.mul_apply]
    change _ = ∑ x : (shoreFamily M).Tup bundleSort × Unit, f z x * (if x.1 = τ then 1 else 0)
    rw [Fintype.sum_prod_type, Fintype.sum_eq_single τ (fun x hx => by simp [hx])]
    simp
  rw [e1]
  simp only [pairHat, Matrix.of_apply]
  rw [e2]
  simp only [insertVec, Matrix.of_apply]
  have hinj : ∀ a b : (shoreFamily M).Tup bundleSort4,
      a = b ↔ ((shoreFamily M).tupSplit bundleSort bundleSort a).1 = ((shoreFamily M).tupSplit bundleSort bundleSort b).1 ∧
        ((shoreFamily M).tupSplit bundleSort bundleSort a).2 = ((shoreFamily M).tupSplit bundleSort bundleSort b).2 := by
    intro a b
    rw [← Prod.ext_iff]
    exact ⟨fun h => h ▸ rfl, fun h => ((shoreFamily M).tupJoinEquiv bundleSort bundleSort).symm.injective h⟩
  by_cases h1 : ((shoreFamily M).tupSplit bundleSort bundleSort p).1 = ((shoreFamily M).tupSplit bundleSort bundleSort η).1
  · by_cases h2 : ((shoreFamily M).tupSplit bundleSort bundleSort p).2 =
        ((shoreFamily M).tupSplit bundleSort bundleSort η).2
    · simp [h1, h2, (hinj p η).2 ⟨h1, h2⟩]
    · have hne : p ≠ η := fun h => h2 ((hinj p η).1 h).2
      simp [h1, h2, hne]
  · have hne : p ≠ η := fun h => h1 ((hinj p η).1 h).1
    simp [h1, hne]


/-! ### The unit beside the unit -/

/-- The list of the letters of the host beside the host. -/
abbrev cellHostList2 : List Bool := cellHostList ++ cellHostList

/-- The cut of the unit beside the unit: the cuts of the two copies. -/
abbrev cellHostCut2 : (ExtCY).wordObj cellHostList2 ⟶ (ExtCY).wordObj cellHostList2 :=
  ((ExtCY).appendIso cellHostList cellHostList).hom ≫ (cellHostCut Y ⊗ₘ cellHostCut Y) ≫
    ((ExtCY).appendIso cellHostList cellHostList).inv

/-- The uncut unit beside the uncut unit. -/
abbrev cellHostUncut2 : (ExtCY).wordObj [] ⟶ (ExtCY).wordObj cellHostList2 :=
  ((ExtCY).appendIso [] []).hom ≫ (cellHostUncut Y ⊗ₘ cellHostUncut Y) ≫ ((ExtCY).appendIso cellHostList cellHostList).inv

/-- **The unit beside the unit is the product state of the two units.** -/
theorem hostUnitPair_eq : hostUnitPair Y = (λ_ (𝟙_ (Detectors.Alpha.AWords (LObjY)))).inv ≫
    (RNatCell.CellWordCode.uOf (RNatCell.wholeHostCode Y) ⊗ₘ RNatCell.CellWordCode.uOf (RNatCell.wholeHostCode Y)) := by
  rw [MonoidalCategory.tensorHom_def', ← Category.assoc, ← leftUnitor_inv_naturality, Category.assoc]

/-- **The realized unit beside the unit**: the square of the scale times the uncut nested cups of the four blocks
followed by the cuts of their letters `W`. -/
theorem realize_hostUnitPair : (AlphY).realize (hostUnitPair Y).hom =
    (hostUnitScale Y * hostUnitScale Y) • (cellHostUncut2 Y ≫ cellHostCut2 Y) := by
  rw [hostUnitPair_eq]
  have h := RNatCell.realize_tensor_states (AlphY) (RNatCell.CellWordCode.uOf (RNatCell.wholeHostCode Y)).hom
    (RNatCell.CellWordCode.uOf (RNatCell.wholeHostCode Y)).hom
  refine h.trans ?_
  rw [show (AlphY).realize (RNatCell.CellWordCode.uOf (RNatCell.wholeHostCode Y)).hom =
      hostUnitScale Y • (cellHostUncut Y ≫ cellHostCut Y) from realize_hostUnit₀ Y, smul_tensorHom_smul_scales,
    Linear.smul_comp, Linear.comp_smul, Detectors.Alpha.tensor_states_cut]
  rfl

/-- The uncut unit beside the uncut unit is actual. -/
theorem cellHostUncut2_actual : cellHostUncut2 Y ∈ (EActY).actual :=
  RNatCell.appendConj_actual Y (cellHostUncut_actual Y) (cellHostUncut_actual Y)

/-- The cut of the unit beside the unit is actual. -/
theorem cellHostCut2_actual : cellHostCut2 Y ∈ (EActY).actual :=
  RNatCell.appendConj_actual Y (cellHostCut_actual Y) (cellHostCut_actual Y)

/-- The cut of the unit beside the unit is idempotent. -/
theorem cellHostCut2_idem : cellHostCut2 Y ≫ cellHostCut2 Y = cellHostCut2 Y :=
  Detectors.Alpha.conj_tensor₂_idem ((ExtCY).appendIso _ _) (cellHostCut_idem Y) (cellHostCut_idem Y)

/-- **The cut of the unit beside the unit as a map of the word of the wire.** -/
abbrev hostCut2A : wire (LObjY) cellHostList2 ⟶ wire (LObjY) cellHostList2 := InducedCategory.homMk (cellHostCut2 Y)

theorem realize_hostCut2A : (AlphY).realize (hostCut2A Y).hom = cellHostCut2 Y := by
  change (EDagY).adjoint ((AlphY).rincl (wire (LObjY) cellHostList2)) ≫ cellHostCut2 Y ≫
    (AlphY).rincl (wire (LObjY) cellHostList2) = cellHostCut2 Y
  rw [RNatCell.rincl_wire, eqToHom_refl]
  erw [(EDagY).adjoint_id, Category.id_comp, Category.comp_id]

theorem hostCut2A_actual : (hostCut2A Y).hom ∈ (EActY).actual := cellHostCut2_actual Y

theorem hostCut2A_idem : hostCut2A Y ≫ hostCut2A Y = hostCut2A Y :=
  InducedCategory.hom_ext (cellHostCut2_idem Y)


/-- The matrix of the uncut unit beside the uncut unit. -/
abbrev uncut2M : Matrix (WTY ((ExtCY).wordObj cellHostList2)) (WTY ((ExtCY).wordObj [])) ℂ :=
  ofEquiv (wA Y cellHostList cellHostList).symm * (uncutM Y ⊗ₖ uncutM Y) * ofEquiv (wA Y [] [])

theorem cellRd_hostUncut2 : cellRd Y (cellHostUncut2 Y) = (1 : Matrix TUPY TUPY ℂ) ⊗ₖ uncut2M Y :=
  cellRd_appendConj Y (cellHostUncut_actual Y) (cellHostUncut_actual Y) (cellRd_hostUncut Y) (cellRd_hostUncut Y)

theorem uncut2M_apply (a b c d e f g h a' b' c' d' e' f' g' h' : Fin q) :
    uncut2M Y (show WTY ((ExtCY).wordObj cellHostList2) from
        (a, b, c, d, e, f, g, h, a', b', c', d', e', f', g', h', ())) () =
      (((if a = d then 1 else 0) * (if b = c then 1 else 0)) *
        ((if e = h then 1 else 0) * (if f = g then 1 else 0))) *
      (((if a' = d' then 1 else 0) * (if b' = c' then 1 else 0)) *
        ((if e' = h' then 1 else 0) * (if f' = g' then 1 else 0))) := by
  have e1 : wA Y cellHostList cellHostList (show WTY ((ExtCY).wordObj cellHostList2) from
      (a, b, c, d, e, f, g, h, a', b', c', d', e', f', g', h', ())) =
      (show WTY ((ExtCY).wordObj cellHostList) from (a, b, c, d, e, f, g, h, ()),
        show WTY ((ExtCY).wordObj cellHostList) from (a', b', c', d', e', f', g', h', ())) := rfl
  have e2 : wA Y [] [] (show WTY ((ExtCY).wordObj ([] ++ [])) from ()) =
      (show WTY ((ExtCY).wordObj []) from (), show WTY ((ExtCY).wordObj []) from ()) := rfl
  unfold uncut2M
  rw [ofEquiv_mul', mul_ofEquiv', Matrix.submatrix_apply, Matrix.submatrix_apply, Equiv.symm_symm]
  simp only [id]
  rw [e1, e2, Matrix.kroneckerMap_apply, uncutM_apply, uncutM_apply]

theorem powNestedVec_four_apply (a b c d e f g h a' b' c' d' e' f' g' h' : Fin q) :
    powNestedVec 4 (show strType q (realPow 4) from (a, b, c, d, e, f, g, h, a', b', c', d', e', f', g', h', ())) =
      (((if a = d then 1 else 0) * (if b = c then 1 else 0)) *
        ((if e = h then 1 else 0) * (if f = g then 1 else 0))) *
      (((if a' = d' then 1 else 0) * (if b' = c' then 1 else 0)) *
        ((if e' = h' then 1 else 0) * (if f' = g' then 1 else 0))) := by
  change nestedCupVec (show strType q realString from (a, b, c, d, ())) *
      (nestedCupVec (show strType q realString from (e, f, g, h, ())) *
      (nestedCupVec (show strType q realString from (a', b', c', d', ())) *
      (nestedCupVec (show strType q realString from (e', f', g', h', ())) * 1))) = _
  have hn : ∀ x y z w : Fin q, nestedCupVec (show strType q realString from (x, y, z, w, ())) =
      (if x = w then 1 else 0) * (if y = z then 1 else 0) := by
    intro x y z w
    simp only [nestedCupVec]
    by_cases h1 : x = w <;> by_cases h2 : y = z <;> simp [h1, h2]
  rw [hn, hn, hn, hn]
  ring

/-- The map of strings of the uncut unit beside the uncut unit. -/
abbrev hostUncut2S : Matrix ((shoreFamily Y.M).Tup bundleSort ×
      strType q (cellLegs ((AlphY).rword ((HostY).obj ⊗ (HostY).obj))))
    ((shoreFamily Y.M).Tup bundleSort × strType q (cellLegs ((AlphY).rword (𝟙_ (Detectors.Alpha.AWords (LObjY))))))
    ℂ :=
  (cellRd Y (cellHostUncut2 Y)).submatrix (cellStringEquiv Y ((HostY).obj ⊗ (HostY).obj))
    (cellStringEquiv Y (𝟙_ (Detectors.Alpha.AWords (LObjY))))

/-- **The uncut units beside each other after the insertion of `𝒪 → 𝒪 ⊗ ∅`** are the insertion of four nested
cups. -/
theorem hostUncut2S_ins : hostUncut2S Y * cellUnitIns Y =
    (insertVec (shoreFamily Y.M) bundleSort (powNestedVec (q := q) 4) :
      Matrix ((shoreFamily Y.M).Tup bundleSort × strType q (cellLegs ((AlphY).rword ((HostY).obj ⊗ (HostY).obj))))
        ((shoreFamily Y.M).Tup bundleSort) ℂ) := by
  ext ⟨τ', t⟩ τ
  rw [mul_emptyIns_apply]
  change strType q (realPow 4) at t
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, b1, b2, b3, b4, b5, b6, b7, b8, ⟨⟩⟩ := t
  have e := congrFun (congrFun (cellRd_hostUncut2 Y)
    (cellStringEquiv Y ((HostY).obj ⊗ (HostY).obj)
      (τ', (a1, a2, a3, a4, a5, a6, a7, a8, b1, b2, b3, b4, b5, b6, b7, b8, ()))))
    (cellStringEquiv Y (𝟙_ (Detectors.Alpha.AWords (LObjY))) (τ, ()))
  rw [Matrix.kroneckerMap_apply] at e
  refine e.trans ?_
  change (1 : Matrix TUPY TUPY ℂ) (cellTupEquiv Y τ') (cellTupEquiv Y τ) *
      uncut2M Y (show WTY ((ExtCY).wordObj cellHostList2) from
        (a1, a2, a3, a4, a5, a6, a7, a8, b1, b2, b3, b4, b5, b6, b7, b8, ())) () = _
  rw [uncut2M_apply, Matrix.one_apply]
  simp only [insertVec, Matrix.of_apply]
  rw [powNestedVec_four_apply]
  by_cases hτ : τ' = τ
  · subst hτ
    simp
  · have hne : cellTupEquiv Y τ' ≠ cellTupEquiv Y τ := (cellTupEquiv Y).injective.ne hτ
    simp [hτ, hne]

/-- The map of strings of the cut of the unit beside the unit, on the legs of the host beside the host. -/
abbrev hostCut2S : Matrix ((shoreFamily Y.M).Tup bundleSort ×
      strType q (cellLegs ((AlphY).rword ((HostY).obj ⊗ (HostY).obj))))
    ((shoreFamily Y.M).Tup bundleSort × strType q (cellLegs ((AlphY).rword ((HostY).obj ⊗ (HostY).obj)))) ℂ :=
  cellHost_stringMap Y (U := wire (LObjY) cellHostList2) (W := wire (LObjY) cellHostList2) (hostCut2A Y)

/-- **The map of strings of the unit beside the unit is the cut after the uncut nested cups**, times the square of
the scale. -/
theorem cellHost_stringMap_unitPair_eq :
    cellHost_stringMap Y (hostUnitPair Y) =
      (hostUnitScale Y * hostUnitScale Y) • (hostCut2S Y * hostUncut2S Y) := by
  have hA : (hostUnitScale Y * hostUnitScale Y) • (cellHostUncut2 Y ≫ cellHostCut2 Y) ∈ (EActY).actual :=
    (realize_hostUnitPair Y) ▸ Detectors.Alpha.DetectorFamily.realize_actual (A := AlphY) (hostUnitPair_actual Y)
  have hZ := (EActY).comp_mem (cellHostUncut2_actual Y) (cellHostCut2_actual Y)
  have e1 : cellHost_stringMap Y (hostUnitPair Y) =
      (cellRd Y ((hostUnitScale Y * hostUnitScale Y) • (cellHostUncut2 Y ≫ cellHostCut2 Y))).submatrix
        (cellStringEquiv Y ((HostY).obj ⊗ (HostY).obj)) (cellStringEquiv Y (𝟙_ (Detectors.Alpha.AWords (LObjY)))) :=
    congrArg (fun φ => (cellRd Y φ).submatrix (cellStringEquiv Y ((HostY).obj ⊗ (HostY).obj))
      (cellStringEquiv Y (𝟙_ (Detectors.Alpha.AWords (LObjY))))) (realize_hostUnitPair Y)
  have e2 : hostCut2S Y = (cellRd Y (cellHostCut2 Y)).submatrix (cellStringEquiv Y ((HostY).obj ⊗ (HostY).obj))
      (cellStringEquiv Y ((HostY).obj ⊗ (HostY).obj)) :=
    congrArg (fun φ => (cellRd Y φ).submatrix (cellStringEquiv Y ((HostY).obj ⊗ (HostY).obj))
      (cellStringEquiv Y ((HostY).obj ⊗ (HostY).obj))) (realize_hostCut2A Y)
  rw [e1, e2, cellRd_smul Y hZ hA, cellRd_comp Y (cellHostUncut2_actual Y) (cellHostCut2_actual Y)]
  ext i j
  rw [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.mul_apply]
  congr 1
  exact (Fintype.sum_equiv (cellStringEquiv Y ((HostY).obj ⊗ (HostY).obj)) _ _ (fun y => rfl)).symm

/-- The map of strings of the cut of the unit beside the unit is idempotent. -/
theorem hostCut2S_idem : hostCut2S Y * hostCut2S Y = hostCut2S Y := by
  change cellHost_stringMap Y (hostCut2A Y) * cellHost_stringMap Y (hostCut2A Y) = cellHost_stringMap Y (hostCut2A Y)
  rw [← cellHost_stringMap_comp Y (hostCut2A_actual Y) (hostCut2A_actual Y), hostCut2A_idem]


/-! ### The anchors of the unit and of the product pass the lifts of the bundles -/

/-- **The padding of the map of strings of an actual idempotent of a word of the wire** is a realisable idempotent
commuting with the actions of `𝒪 ⊗ 𝒪'`. -/
theorem wire_pad_proj {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ Y.M.X.palette.leftOrder}
    {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ Y.M.X.palette.rightOrder}
    (xfer : FineToLocal D period Y.M.X hl hr) (positive : 0 < q) {l : List Bool}
    {e : wire (LObjY) l ⟶ wire (LObjY) l} (he : e.hom ∈ (EActY).actual) (hee : e ≫ e = e) :
    (shoreKindCharts Y.M).Realisable bundleSort4 (cellLegs ((AlphY).rword (wire (LObjY) l)))
        (cellLegs ((AlphY).rword (wire (LObjY) l))) (pairHat bundleSort (cellHost_stringMap Y e)) ∧
      pairHat bundleSort (cellHost_stringMap Y e) * pairHat bundleSort (cellHost_stringMap Y e) =
        pairHat bundleSort (cellHost_stringMap Y e) ∧
      ActsCommute Y.M bundleSort4 (cellLegs ((AlphY).rword (wire (LObjY) l)))
        (cellLegs ((AlphY).rword (wire (LObjY) l))) (pairHat bundleSort (cellHost_stringMap Y e)) :=
  ⟨pairHat_realisable xfer positive (cellHost_stringMap_realisable Y he),
    by rw [pairHat_mul, ← cellHost_stringMap_comp Y he he, hee],
    pairHat_actsCommute (shoreFamily_mixedLiteral Y.M) (cellHost_stringMap_acts Y he) (cellHost_stringMap_hom Y he)⟩

section Bundles

variable {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ Y.M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ Y.M.X.palette.rightOrder}
  (xfer : FineToLocal D period Y.M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData Y.M.X S.charts.right S.charts.left)
  {pc : (shoreFamily Y.M).Tup bundleSort → ℂ} (hpc : IsPlace Y.M bundleSort pc)
  (lxfer : LocalToFine D period Y.M.X hl hr)

include lxfer in
/-- **The lift of a bundle at the first numbers passes the anchor of the unit of the host** (Lemmas 15.17 and 15.68):
the padding of the unit of the host after `𝒪 → 𝒪 ⊗ ∅` is the scale times the padded cut by the positions of the
probes, a realisable idempotent commuting with the actions (L4), after two nested cups, the product of two realised
units of the unit of `𝒪 ⊗ 𝒪'`. -/
theorem cellHost_hu_passed_of
    (B : BundleData (M := Y.M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) :
    LiftPassesUnchanged (BundleData.first Y.M xfer roots conj keep positive d B) (cellLegs ((AlphY).rword (HostY).obj))
      (pairHat bundleSort (cellHost_stringMap Y (RNatCell.CellWordCode.uOf (RNatCell.wholeHostCode Y))) *
        (show Matrix ((shoreFamily Y.M).Tup bundleSort4 ×
            strType q (cellLegs ((AlphY).rword (𝟙_ (Detectors.Alpha.AWords (LObjY))))))
          ((shoreFamily Y.M).Tup bundleSort4) ℂ from emptyIns (M := Y.M) (sort := bundleSort4) (q := q))) := by
  obtain ⟨hR, hI, hA⟩ := wire_pad_proj Y xfer positive (hostCutA_actual Y) (hostCutA_idem Y)
  have hE := bundleFirst_rule_L4 lxfer hpc B _ _ hR hI hA
  have hg : LiftPassesUnchanged (BundleData.first Y.M xfer roots conj keep positive d B)
      (cellLegs ((AlphY).rword (HostY).obj)) (insertVec (shoreFamily Y.M) bundleSort4 (powNestedVec (q := q) 2)) := by
    have h := bundleFirst_uncut_passed lxfer hpc B 2
    rw [realUnitPow_frameUnit_eq] at h
    exact h
  rw [cellHost_stringMap_unit_eq, pairHat_smul', ← pairHat_mul, Matrix.smul_mul, Matrix.mul_assoc]
  have hpad := pairHat_mul_emptyIns_of (hostUncutS_ins Y)
  erw [hpad]
  exact passes_smul _ (passes_of_relRule _ hE hg) _

include lxfer in
/-- **The lift of a bundle at the first numbers passes the anchor of the product of the host**, the unit beside the
unit (Lemmas 15.17 and 15.68): the square of the scale times the padded cuts of the two copies, a realisable
idempotent commuting with the actions (L4), after four nested cups, the product of four realised units of the unit of
`𝒪 ⊗ 𝒪'`. -/
theorem cellHost_huu_passed_of
    (B : BundleData (M := Y.M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) :
    LiftPassesUnchanged (BundleData.first Y.M xfer roots conj keep positive d B)
      (cellLegs ((AlphY).rword ((HostY).obj ⊗ (HostY).obj)))
      (pairHat bundleSort (cellHost_stringMap Y (hostUnitPair Y)) *
        (show Matrix ((shoreFamily Y.M).Tup bundleSort4 ×
            strType q (cellLegs ((AlphY).rword (𝟙_ (Detectors.Alpha.AWords (LObjY))))))
          ((shoreFamily Y.M).Tup bundleSort4) ℂ from emptyIns (M := Y.M) (sort := bundleSort4) (q := q))) := by
  obtain ⟨hR, hI, hA⟩ := wire_pad_proj Y xfer positive (hostCut2A_actual Y) (hostCut2A_idem Y)
  have hE := bundleFirst_rule_L4 lxfer hpc B _ _ hR hI hA
  have hg : LiftPassesUnchanged (BundleData.first Y.M xfer roots conj keep positive d B)
      (cellLegs ((AlphY).rword ((HostY).obj ⊗ (HostY).obj)))
      (insertVec (shoreFamily Y.M) bundleSort4 (powNestedVec (q := q) 4)) := by
    have h := bundleFirst_uncut_passed lxfer hpc B 4
    rw [realUnitPow_frameUnit_eq] at h
    exact h
  rw [cellHost_stringMap_unitPair_eq, pairHat_smul', ← pairHat_mul, Matrix.smul_mul, Matrix.mul_assoc]
  have hpad := pairHat_mul_emptyIns_of (hostUncut2S_ins Y)
  erw [hpad]
  exact passes_smul _ (passes_of_relRule _ hE hg) _

include lxfer in
/-- **The lifts of the bundles of Lemma 15.67(a) at the first numbers pass the anchor of the unit of the host.** -/
theorem cellHost_hu_passed (t : PartCIndex) :
    LiftPassesUnchanged (BundleData.first Y.M xfer roots conj keep positive d
        (partCFamily Y.M xfer roots conj keep positive d hpc t).B) (cellLegs ((AlphY).rword (HostY).obj))
      (pairHat bundleSort (cellHost_stringMap Y (RNatCell.CellWordCode.uOf (RNatCell.wholeHostCode Y))) *
        (show Matrix ((shoreFamily Y.M).Tup bundleSort4 ×
            strType q (cellLegs ((AlphY).rword (𝟙_ (Detectors.Alpha.AWords (LObjY))))))
          ((shoreFamily Y.M).Tup bundleSort4) ℂ from emptyIns (M := Y.M) (sort := bundleSort4) (q := q))) :=
  cellHost_hu_passed_of Y xfer roots conj keep positive d hpc lxfer _

include lxfer in
/-- **The lifts of the bundles of Lemma 15.67(a) at the first numbers pass the anchor of the product of the host.** -/
theorem cellHost_huu_passed (t : PartCIndex) :
    LiftPassesUnchanged (BundleData.first Y.M xfer roots conj keep positive d
        (partCFamily Y.M xfer roots conj keep positive d hpc t).B)
      (cellLegs ((AlphY).rword ((HostY).obj ⊗ (HostY).obj)))
      (pairHat bundleSort (cellHost_stringMap Y (hostUnitPair Y)) *
        (show Matrix ((shoreFamily Y.M).Tup bundleSort4 ×
            strType q (cellLegs ((AlphY).rword (𝟙_ (Detectors.Alpha.AWords (LObjY))))))
          ((shoreFamily Y.M).Tup bundleSort4) ℂ from emptyIns (M := Y.M) (sort := bundleSort4) (q := q))) :=
  cellHost_huu_passed_of Y xfer roots conj keep positive d hpc lxfer _

end Bundles

end SymPlGH.Paper.Section15Steps
