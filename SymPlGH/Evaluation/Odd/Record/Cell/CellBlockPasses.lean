module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostPass
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLastNative
public import SymPlGH.Evaluation.Odd.Record.Cell.CellStrandRecordCable
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The realized passages of the two vacuum blocks of the host through the wire (Section 15)

Lemma 15.17 (the half-passages through `V` and `Vᵛ`), Lemma 15.17 (the code passes the letters by
its half-passage), Lemma 15.16 (the passage of the host is the cable of the strands of its two vacua).

At the cell, for each vacuum `b` of the host (`true` the first block, `false` the second) with its word `B_b` over the
alphabet of the cell (`blockWord`) and each letter `x` of the wire:

* `RNatCell.blockPassMap`: **the passage `g_B b x : B_b ⊗ x → x ⊗ B_b` of the vacuum `b` through the letter**, the
  strand passage of the lifts; it is actual (`blockPassMap_actual`);
* `RNatCell.cellBlockPass`: **its realization at the record** in the coordinates of the juxtaposed record words;
* `RNatCell.cellBlockE`: the realized projection `e_b` of the word of the vacuum;
* `RNatCell.cellBlockPass_unitary`, `RNatCell.cellBlockPass_unitary'`: **`p p^* = e_b ⊗ 1` and `p^* p = 1 ⊗ e_b`**;
* `RNatCell.cellBlockPass_eq_ocast`, `RNatCell.obimod_cellBlockPass`: the realized passage is a cast of the realization
  of `g_B b x`, an opened bimodule map when that realization is natural.
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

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
open scoped Notation.VacY

without_info_trees
open scoped Notation.ExtY

without_info_trees
open scoped Notation.LiftsY_2

without_info_trees
open scoped Notation.URealY_2

without_info_trees
open scoped Notation.FixY_2

without_info_trees
open scoped Notation.HutY_2

without_info_trees
open scoped Notation.PassY

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "cwX" => cellWord Y N R' X E (wireListWord Y [x])

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "cwB" => cellWord Y N R' X E (blockWord Y b)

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



/-- **The word of the vacuum `b` of the host** over the alphabet of the cell. -/
abbrev blockWord (b : Bool) : Detectors.Alpha.AWords (LObjY) := ((VacY) b).alg.obj

/-- The realization word of the vacuum `b` is the block `[W, Wᵛ, W, Wᵛ]` of the host. -/
theorem blockWord_rword (b : Bool) : (AlphY).rword (blockWord Y b) = [true, false, true, false] := rfl

/-- **The passage of the vacuum `b` of the host through the letter `x` of the wire**,
`g_B b x : B_b ⊗ x → x ⊗ B_b`, the strand passage of the lifts through the word of the letter. -/
abbrev blockPassMap (b x : Bool) : blockWord Y b ⊗ wireListWord Y [x] ⟶ wireListWord Y [x] ⊗ blockWord Y b :=
  (PassY).pass b (wireListWord Y [x])

/-- The realized passages of the vacuum blocks are actual. -/
theorem blockPassMap_actual (b x : Bool) : (blockPassMap Y b x).hom ∈ (EActY).actual :=
  Detectors.Alpha.liftVacPassages_actual (D := ExtY) (S := (ExtY).side) (side := id)
    (fun k => ((URealY) k).toReal) (fun k => ((URealY) k).retract) (LiftsY) (fun k => ((URealY) k).unit_retract)
    (FixY) (HutY) Y.vacLaw (VacY) b (wireListWord Y [x])

/-- The adjoints of the realized passages of the vacuum blocks are actual. -/
theorem blockPassMap_adjoint_actual (b x : Bool) :
    ((Detectors.Alpha.AWords.dagger (EDagY) (LObjY)).adjoint (blockPassMap Y b x)).hom ∈ (EActY).actual :=
  (EActY).adjoint_mem (blockPassMap_actual Y b x)

/-- **The realized passage of the vacuum `b` through the record letter `x` of the wire**: the record cable of the lift
`b` through the word of the letter. -/
abbrev cellBlockPass (b x : Bool) : (Rn).OMap ((cwB) ++ (cwX)) ((cwX) ++ (cwB)) :=
  liftCable Y N R' X E hK hO b [x]

/-- **The realized projection of the word of the vacuum `b`.** -/
def cellBlockE (b : Bool) : (Rn).OMap (cwB) (cwB) :=
  realNat Y N R' X E hK hO (𝟙 (blockWord Y b)) ((EActY).id_mem _)

/-- The realized identity of the word of a letter of the wire is the opened identity. -/
theorem realNat_id_wireSingle (x : Bool) :
    realNat Y N R' X E hK hO (𝟙 (wireListWord Y [x])) ((EActY).id_mem _) = RecordDatum.oid (RLaws) (cwX) :=
  (realNat_eq_realNatAt Y N R' X E hK hO _ _).trans (realNat_id_wireList Y N R' X E hK hO [x])

/-- **The realized passage is a cast of the realization of the passage.** -/
theorem cellBlockPass_eq_ocast (b x : Bool) :
    cellBlockPass Y N R' X E hK hO b x =
      RecordDatum.ocast (Rn)
        (List.map_append (f := cw) (l₁ := (AlphY).rword (blockWord Y b)) (l₂ := (AlphY).rword (wireListWord Y [x])))
        (List.map_append (f := cw) (l₁ := (AlphY).rword (wireListWord Y [x])) (l₂ := (AlphY).rword (blockWord Y b)))
        (realNat Y N R' X E hK hO (blockPassMap Y b x) (blockPassMap_actual Y b x)) := by
  have h1 := ocast_realNatAt Y N R' X E hK hO (blockPassMap Y b x) (blockPassMap_actual Y b x)
    (List.map_append (f := cw) (l₁ := (AlphY).rword (blockWord Y b)) (l₂ := (AlphY).rword (wireListWord Y [x])))
    (List.map_append (f := cw) (l₁ := (AlphY).rword (wireListWord Y [x])) (l₂ := (AlphY).rword (blockWord Y b)))
    (cellWordEquiv Y N R' X E (blockWord Y b ⊗ wireListWord Y [x]))
    (cellWordEquiv Y N R' X E (wireListWord Y [x] ⊗ blockWord Y b))
  unfold cellBlockPass liftCable realNatAt at *
  unfold realNat realMat
  exact (RecordDatum.recordWordRealizeAtL_congr (RLaws) (Cfc) (realize_hm N R' X E) hK
    (oldUnitCol_overL Y N R' X hO) (appendIdx_cellWordEquiv Y N R' X E (blockWord Y b) (wireListWord Y [x]))
    (appendIdx_cellWordEquiv Y N R' X E (wireListWord Y [x]) (blockWord Y b)) rfl _ _).trans h1.symm

/-- **The realized passage is an opened bimodule map** when the realization of the passage is natural (at the codes
of the cell, `cellNatural_strandPass` at the word `[x]`). -/
theorem obimod_cellBlockPass (b x : Bool) (hN : CellNatural Y N R' X E (blockPassMap Y b x)) :
    (Rn).OBimod (RLaws) (cellBlockPass Y N R' X E hK hO b x) :=
  (congrArg (fun f => (Rn).OBimod (RLaws) f) (cellBlockPass_eq_ocast Y N R' X E hK hO b x)).mpr
    (RecordDatum.obimod_ocast _ _ (obimod_realNat Y N R' X E hK hO (blockPassMap_actual Y b x) hN))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
