module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellWordCableCut
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCoherence
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostPassMul
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostBimod
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

/-!
# The reading of realizations as maps of opened words (Lemma 15.17 of the base change; Section 15)

Lemma 15.17 (the realization at the record), Section 15.

`cellWordRead f`: the reading, in the category of opened words, of the realization at the record of an actual map
over the alphabet of the cell. On maps whose realizations are bimodule maps it takes composites to composites
(`cellWordRead_comp`), tensor products to tensor products along the identification of the record words
(`cellWordRead_tensor`), and an associator followed by a map to the map (`cellWordRead_assoc_comp`).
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
open scoped Kronecker

namespace RecordDatum

without_info_trees
variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- A map cast along a source equality to a map is that map cast back. -/
theorem eq_ocast_of_ocast {u u' v v' : List (Fin R.letters)} (h : u = u') (hv : v = v') {f : R.OMap u v}
    {F : R.OMap u' v'} (e : ocast R h hv f = F) : f = ocast R h.symm hv.symm F := by
  subst h hv
  exact e

/-- The reading of a map cast along its source is the coherence followed by the reading. -/
theorem wordRd_ocast_src (laws : R.Laws) {u u' v : List (Fin R.letters)} (hu : u = u') (f : R.OMap u v) :
    wordRd laws (ocast R hu rfl f) = eqToHom (congrArg (WordCat.mk (laws := laws)) hu.symm) ≫ wordRd laws f := by
  subst hu
  exact (Category.id_comp _).symm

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


/-- **The coordinates of a record word equal to the record word of a word**, as those of its base word. -/
abbrev cwOf {U : Detectors.Alpha.AWords (LObjY)} {x : List (Fin (Rn).letters)} (hx : x = cellWord Y N R' X E U) :
    WordIdx (Rn).letterDim x ≃ Fine.wordTy (YB) ((CBaseY) U) :=
  (Equiv.cast (congrArg (WordIdx (Rn).letterDim) hx)).trans (cellWordEquiv Y N R' X E U)

/-- **The realization in the coordinates of a record word equal to the record word** is the realization cast along
the equality. -/
theorem realNatAt_cwOf {U W : Detectors.Alpha.AWords (LObjY)} (g : U ⟶ W) (hg : g.hom ∈ (EActY).actual)
    {x y : List (Fin (Rn).letters)} (hx : x = cellWord Y N R' X E U) (hy : y = cellWord Y N R' X E W) :
    realNatAt Y N R' X E hK hO g hg (cwOf Y N R' X E hx) (cwOf Y N R' X E hy) =
      RecordDatum.ocast (Rn) hx.symm hy.symm (realNat Y N R' X E hK hO g hg) := by
  subst hx hy
  rfl

/-- The record word of a tensor product is the juxtaposition of the record words. -/
theorem cellWord_tensor (U V : Detectors.Alpha.AWords (LObjY)) :
    cellWord Y N R' X E U ++ cellWord Y N R' X E V = cellWord Y N R' X E (U ⊗ V) :=
  (List.map_append (f := cw) (l₁ := (AlphY).rword U) (l₂ := (AlphY).rword V)).symm

/-- **The realization of a tensor product is the opened tensor product of the realizations**, along the
identification of the record words. -/
theorem realNat_tensorHom {U U' W W' : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W} {h : U' ⟶ W'}
    (hg : g.hom ∈ (EActY).actual) (hh : h.hom ∈ (EActY).actual) :
    realNat Y N R' X E hK hO (g ⊗ₘ h) (actual_tensorHom_cell Y hg hh) =
      RecordDatum.ocast (Rn) (cellWord_tensor Y N R' X E U U') (cellWord_tensor Y N R' X E W W')
        (RecordDatum.otensor (RLaws) (realNat Y N R' X E hK hO g hg) (realNat Y N R' X E hK hO h hh)) := by
  have e1 := otensor_realNat_eq_realNatAt Y N R' X E hK hO hg hh
  have e2 := e1.trans ((congrArg₂ (realNatAt Y N R' X E hK hO (g ⊗ₘ h) (actual_tensorHom_cell Y hg hh))
    (appendIdx_cellWordEquiv Y N R' X E U U') (appendIdx_cellWordEquiv Y N R' X E W W')).trans
    (realNatAt_cwOf Y N R' X E hK hO (g ⊗ₘ h) (actual_tensorHom_cell Y hg hh) (cellWord_tensor Y N R' X E U U')
      (cellWord_tensor Y N R' X E W W')))
  rw [e2, RecordDatum.ocast_ocast]
  rfl

/-- Juxtaposed coordinates of record words equal to record words are the coordinates of the tensor product. -/
theorem appendIdx_cwOf {U V : Detectors.Alpha.AWords (LObjY)} {x y : List (Fin (Rn).letters)}
    (hx : x = cellWord Y N R' X E U) (hy : y = cellWord Y N R' X E V) :
    (RecordDatum.appendIdx (cwOf Y N R' X E hx) (cwOf Y N R' X E hy)).trans
        ((WAY) ((AlphY).rword U) ((AlphY).rword V)).symm =
      cwOf Y N R' X E ((congrArg₂ (· ++ ·) hx hy).trans (cellWord_tensor Y N R' X E U V)) := by
  subst hx hy
  exact appendIdx_cellWordEquiv Y N R' X E U V

/-- The record words of the two bracketings of three words. -/
theorem cellWord_assoc (U V W : Detectors.Alpha.AWords (LObjY)) :
    cellWord Y N R' X E ((U ⊗ V) ⊗ W) = cellWord Y N R' X E (U ⊗ (V ⊗ W)) :=
  (congrArg (List.map (cw)) (List.append_assoc _ _ _))

set_option maxHeartbeats 400000 in
/-- **The realization of a map after the associator** is the realization of the map cast along the record words. -/
theorem realNat_assoc_comp {U V W Z : Detectors.Alpha.AWords (LObjY)} {G : U ⊗ (V ⊗ W) ⟶ Z}
    (hG : G.hom ∈ (EActY).actual) (hαG : ((α_ U V W).hom ≫ G).hom ∈ (EActY).actual) :
    realNat Y N R' X E hK hO ((α_ U V W).hom ≫ G) hαG =
      RecordDatum.ocast (Rn) (cellWord_assoc Y N R' X E U V W).symm rfl (realNat Y N R' X E hK hO G hG) := by
  have a := realNatAt_associator_hom Y N R' X E hK hO hG hαG (cellWordEquiv Y N R' X E Z)
  have c1 := (congrArg (fun t => (RecordDatum.appendIdx t (cellWordEquiv Y N R' X E W)).trans
      ((WAY) ((AlphY).rword U ++ (AlphY).rword V) ((AlphY).rword W)).symm)
      (appendIdx_cwOf Y N R' X E (U := U) (V := V) rfl rfl)).trans
      (appendIdx_cwOf Y N R' X E (U := U ⊗ V) (V := W) _ rfl)
  have c2 := (congrArg (fun t => (RecordDatum.appendIdx (cellWordEquiv Y N R' X E U) t).trans
      ((WAY) ((AlphY).rword U) ((AlphY).rword V ++ (AlphY).rword W)).symm)
      (appendIdx_cwOf Y N R' X E (U := V) (V := W) rfl rfl)).trans
      (appendIdx_cwOf Y N R' X E (U := U) (V := V ⊗ W) rfl _)
  have a1 := ((congrArg (fun t => realNatAt Y N R' X E hK hO ((α_ U V W).hom ≫ G) hαG t
      (cellWordEquiv Y N R' X E Z)) c1).symm.trans a).trans (congrArg (RecordDatum.ocast (Rn) _ rfl)
      (congrArg (fun t => realNatAt Y N R' X E hK hO G hG t (cellWordEquiv Y N R' X E Z)) c2))
  have a2 := ((realNatAt_cwOf Y N R' X E hK hO ((α_ U V W).hom ≫ G) hαG _ rfl).symm.trans a1).trans
    (congrArg (RecordDatum.ocast (Rn) _ rfl) (realNatAt_cwOf Y N R' X E hK hO G hG _ rfl))
  refine (RecordDatum.eq_ocast_of_ocast _ _ a2).trans ?_
  rw [RecordDatum.ocast_ocast, RecordDatum.ocast_ocast]

/-- **The reading of the realization of an actual map** as a map of opened words. -/
def cellWordRead {U W : Detectors.Alpha.AWords (LObjY)} (g : U ⟶ W) (hg : g.hom ∈ (EActY).actual) :
    (⟨cellWord Y N R' X E U⟩ : RecordDatum.WordCat (RLaws)) ⟶ ⟨cellWord Y N R' X E W⟩ :=
  RecordDatum.wordRd (RLaws) (realNat Y N R' X E hK hO g hg)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
