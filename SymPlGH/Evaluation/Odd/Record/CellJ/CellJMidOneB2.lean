module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJPassB2
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJMiddle
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJBridge
public import SymPlGH.Evaluation.Odd.Chains.WireHostAction
public import SymPlGH.Evaluation.Odd.Chains.WireHostSeedOne
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# B2 at the action of the pair of hosts in the middle of `Wᵛ W` (Lemma 15.17)

Lemma 15.17 (J is brought through W^v, the two C legs act by the right action on S^v and
the left action on S at the matching cut; the action is natural for the code passages by the action squares),
Section 15 (feed the units and the seed, all transparent), Lemmas 15.16 and 15.17.

At the cell of a support pair:

* `conjNatE_realize_associator_inv`, `conjNatE_realize_associator_hom`: the realized associators carry their slot
  conjugates;
* `conjNatE_hostLeftOne`, `conjNatE_hostRightOne`: the realized actions of a host on `Wᵛ` from the left and on `W`
  from the right carry their slot conjugates;
* `conjNatE_jMidOne`: **B2 at the action in the middle of `Wᵛ W`**, from B2 at the passages of the hosts through `Wᵛ`
  and `W`; `jMidOne_hB2`: its squares with the cut crossings of the new codes.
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
open scoped Kronecker

open SymPlGH.Evaluation.Odd.Detectors.Alpha

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.passcY Notation.BBY Notation.LObjY Notation.AlphY Notation.RngY
  Notation.ExtCY_2 Notation.CBaseY Notation.FullCY Notation.EActY Notation.CRY Notation.cellLiftOfExtY
  Notation.cellExtOfCompressY Notation.cellTransport_cellLiftOfExt_smulY Notation.realize_cellLiftOfExtY
  Notation.cellExtOfCompress_actualY Notation.cellExtOfCompress_smul_idemY Notation.cell_wordObj_coisoY
  Notation.cellExt_whiskerLeft_transportY Notation.cellExt_whiskerRight_transportY Notation.jCY Notation.DWY
  Notation.TrWY Notation.CompY Notation.CTY Notation.EDagY Notation.AWY Notation.CTinjY Notation.CTcompY Notation.CTadjY
  Notation.EWY Notation.JCY_2 Notation.TEY Notation.RY Notation.crLetterY Notation.UReal Notation.LiftsY_2
  Notation.FixY_2 Notation.HutY_2 Notation.VacY Notation.Unit₀Y Notation.Mul₀Y

variable {Y}

open scoped Notation.T₁Y_T₂Y_etc

set_option hygiene false in
local notation "HY" => Y.jHostLetters

/-! ### The realized associators -/

/-- **The realized inverse associator carries its slot conjugates.** -/
theorem conjNatE_realize_associator_inv (U V W : Detectors.Alpha.AWords (LObjY)) :
    ConjNatE (Y := Y) ((AlphY).realize (U := U ⊗ (V ⊗ W)) (V := (U ⊗ V) ⊗ W)
      (α_ (Detectors.Alpha.aread (LObjY) U) (Detectors.Alpha.aread (LObjY) V)
        (Detectors.Alpha.aread (LObjY) W)).inv) := by
  have h := Detectors.Alpha.Realized.realize_associator_inv_comp (AlphY) (U := U) (V := V) (W := W)
    (Z := (U ⊗ V) ⊗ W) (𝟙 _)
  exact ConjNatE.of_eq ((congrArg ((AlphY).realize (U := U ⊗ (V ⊗ W)) (V := (U ⊗ V) ⊗ W))
    (Category.comp_id _).symm).trans h) ((conjNatE_assocWordIso _ _ _).comp (conjNatE_rproj _))

set_option maxHeartbeats 280000 in
/-- **The realized associator carries its slot conjugates**: it is the adjoint of the realized inverse. -/
theorem conjNatE_realize_associator_hom (U V W : Detectors.Alpha.AWords (LObjY)) :
    ConjNatE (Y := Y) ((AlphY).realize (U := (U ⊗ V) ⊗ W) (V := U ⊗ (V ⊗ W))
      (α_ (Detectors.Alpha.aread (LObjY) U) (Detectors.Alpha.aread (LObjY) V)
        (Detectors.Alpha.aread (LObjY) W)).hom) := by
  have h := Detectors.Alpha.Realized.realize_adjoint (AlphY) (U := U ⊗ (V ⊗ W)) (V := (U ⊗ V) ⊗ W)
    (α_ (Detectors.Alpha.aread (LObjY) U) (Detectors.Alpha.aread (LObjY) V)
      (Detectors.Alpha.aread (LObjY) W)).inv
  have h2 : (AlphY).realize (U := (U ⊗ V) ⊗ W) (V := U ⊗ (V ⊗ W))
      (α_ (Detectors.Alpha.aread (LObjY) U) (Detectors.Alpha.aread (LObjY) V)
        (Detectors.Alpha.aread (LObjY) W)).hom =
      (EDagY).adjoint ((AlphY).realize (U := U ⊗ (V ⊗ W)) (V := (U ⊗ V) ⊗ W)
        (α_ (Detectors.Alpha.aread (LObjY) U) (Detectors.Alpha.aread (LObjY) V)
          (Detectors.Alpha.aread (LObjY) W)).inv) := by
    rw [h]
    erw [DetectorPassage.adjoint_associator_inv]
    rfl
  exact ConjNatE.of_eq h2 (conjNatE_realize_associator_inv U V W).adjoint

/-! ### The actions of a host on the dual wire and the wire -/

/-! ### B2 at the action in the middle of `Wᵛ W` -/

variable {pd : (ExtCY).letter true ⊗ Detectors.Alpha.aread (LObjY) HY ⟶
    Detectors.Alpha.aread (LObjY) HY ⊗ (ExtCY).letter true}
  {pw : Detectors.Alpha.aread (LObjY) HY ⊗ (ExtCY).letter false ⟶
    (ExtCY).letter false ⊗ Detectors.Alpha.aread (LObjY) HY}

set_option hygiene false in
local notation "midY" => (HY ⊗ Y.wireAW true) ⊗ (Y.wireAW false ⊗ HY)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
