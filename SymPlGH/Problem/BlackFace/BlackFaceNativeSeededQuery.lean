module

public import SymPlGH.Problem.BlackFace.BlackFaceNumberedSiteCurrent
public import SymPlGH.Problem.BlackFace.BlackFaceSignedRailTemplate
public import SymPlGH.Problem.BlackFace.BlackFaceNativeWireTemplate
public import SymPlGH.Problem.BlackFace.BlackFaceNativeExchangedPlacement
public import SymPlGH.Problem.BlackFace.BlackFaceNativeGradeMatching
public import SymPlGH.Problem.BlackFace.BlackFacePreparedNativeQuery

/-!
# A deterministic native checkerboard query from the seeded graph

The site, signed and face writers supply the three parts of the
actual marked roster. The exchanged contour certifies the drawing.
The stated local operator grades certify the currents on that
same graph and the prepared query keeps the original mark words.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Complexity.Structured SymPlGH.TwoSorted
open SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.TwoSorted.NativeOrderedRailPiece SymPlGH.TwoSorted.NativeRailPiece
open scoped Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

abbrev BlackFaceNativeSeededQuery.graph (source : SeededCheckerboardInput P) := source.source.graph
open BlackFaceNativeSeededQuery

/-- A legally marked seeded graph whose original sites all have even degree. -/
def HasEvenCheckerboardLaw (R : ResiduePalette P) (source : SeededCheckerboardInput P) : Prop :=
  R.Law source.source ∧ ∀ v : PublicExteriorSite (graph source),
    Even (v.elim (graph source).val.leftDegree (graph source).val.rightDegree)

/-- Seeded inputs satisfying the even checkerboard law. -/
abbrev EvenCheckerboardInput (R : ResiduePalette P) :=
  {source : SeededCheckerboardInput P // HasEvenCheckerboardLaw R source}

/-- The bit encoding of `EvenCheckerboardInput R`. -/
abbrev evenCheckerboardInputBits (R : ResiduePalette P) : BitEncoding (EvenCheckerboardInput R) :=
  BitEncoding.restrict (seededCheckerboardInputBits P) (HasEvenCheckerboardLaw R)

variable {left_grade right_grade leaf edgeIn edgeOut : R.PortCurrent}
    (left : CheckerboardSiteCouponMenu R false false left_grade leaf)
    (right : CheckerboardSiteCouponMenu R true false right_grade leaf)
    (edge : MarkedRectangularOperator R (fun _ : Fin 1 => true) (fun _ : Fin 1 => false)
      (fun _ => edgeIn) (fun _ => edgeOut))
    (cap : ResidueBoundaryGadget R (fun _ : Fin 2 => false))

/-- Write all literal native coupon templates from the original
seeded graph, before assigning the private address ranges. -/
def checkerboardNativeSeededBandsProgram :
    Program (SeededCheckerboardInput P) (CheckerboardNativeTemplateBands P)
      (seededCheckerboardInputBits P) (checkerboardNativeTemplateBandsBits P) :=
  (seededCheckerboardNativeSiteBandsProgram left right).fanout
    ((seededCheckerboardNativeSignedBandProgram edge).fanout (checkerboardNativeWireFaceBandsProgram cap))

variable (perLeft : shoreComponent R false left_grade = -2)
    (perRight : shoreComponent R true right_grade = -2)
    (compensated : ∀ j : Fin 2, R.CurrentNeutral false
      (cap.portCurrent j + (if j = 0 then leaf else -leaf)))
    (source : SeededCheckerboardInput P)
    (well : (publicBlockFaceMap (graph source)).WellFormed)
    (legal : R.Law source.source)
    (even : ∀ v : PublicExteriorSite (graph source),
      Even (v.elim (graph source).val.leftDegree (graph source).val.rightDegree))

abbrev BlackFaceNativeSeededQuery.Coupon := CheckerboardNativeCoupon (graph source) source.success source.seed
abbrev Socket_blackFaceNativeSeededQuery := CheckerboardNativeSocket (graph source) source.success source.seed
abbrev BlackFaceNativeSeededQuery.Wire := CheckerboardNativeWire (graph source) source.success
abbrev BlackFaceNativeSeededQuery.Face := CheckerboardNativeFace (graph source) source.seed
abbrev BlackFaceNativeSeededQuery.width (f : Face source) := checkerboardNativeFaceWidth (graph source) source.seed f
abbrev BlackFaceNativeSeededQuery.trace (f : Face source) := nativeFaceWireTrace cap leaf compensated (width source f)
abbrev BlackFaceNativeSeededQuery.currents (f : Face source) := nativeFaceWireCurrent leaf (width source f)

/-- The actual ordered pieces printed by the four bands. -/
def checkerboardNativeSeededPieces : CheckerboardNativePieces (graph source) source.success source.seed R
  | .inl v => checkerboardNumberedExchangedSiteFamily left right source well legal even perLeft perRight v
  | .inr (.inl e) => checkerboardNativeSignedPiece (graph source) source.success source.seed e edgeIn edgeOut edge
  | .inr (.inr f) => checkerboardNativeFacePiece (graph source) source.success source.seed f
      (currents source f) (trace cap compensated source f)

local notation "Pieces" =>
  checkerboardNativeSeededPieces left right edge cap perLeft perRight compensated source well legal even

/-- Logical socket words for the same literal prepared roster. -/
def checkerboardNativeSeededLogical : ∀ c : Coupon source, Fin (Pieces c).width ≃ Socket_blackFaceNativeSeededQuery source c
  | .inl v => (Pieces (.inl v)).order
  | .inr (.inl _) => finTwoEquiv
  | .inr (.inr _) => finProdFinEquiv.symm

local notation "Logical" =>
  checkerboardNativeSeededLogical left right edge cap perLeft perRight compensated source well legal even

/-- The seeded native bands program returns the native bands built from the pieces of the source. -/
theorem checkerboardNativeSeededBandsProgram_exact :
    (checkerboardNativeSeededBandsProgram left right edge cap).run source =
      checkerboardNativeBandsFromPieces R source Pieces Logical := by
  simp only [checkerboardNativeSeededBandsProgram,Program.fanout_run]
  rw [seededCheckerboardNativeSiteBandsProgram_exact left right source well legal even perLeft perRight,
    seededCheckerboardNativeSignedBandProgram_exact edge source,
    checkerboardNativeWireFaceBandsProgram_exact cap leaf compensated source]
  rfl

/-- The literal numbered pieces fit the common plane ribbon map. -/
theorem checkerboardNativeSeededPieces_compatible :
    Nonempty (checkerboardNativeSeamGraph (graph source) source.success source.seed R Pieces).CompatibleDrawings := by
  apply checkerboardNativeCompatibleDrawings_of_exchanged_rotations
  intro c
  rcases c with v | (e | f)
  · exact checkerboardNumberedExchangedSiteFamily_order_next left right source well legal even perLeft perRight v
  · exact checkerboardNativeSignedPiece_order_next_after_exchange (graph source) source.success source.seed e edge
  · exact checkerboardNativeFacePiece_order_next_after_exchange (graph source) source.success source.seed f
      (currents source f) (trace cap compensated source f)

private def socketGrade : (c : Coupon source) → Socket_blackFaceNativeSeededQuery source c → R.PortCurrent
  | .inl v,p => checkerboardNativeSiteSocketGrade (if shoreSide v then right_grade else left_grade) leaf p
  | .inr (.inl _),dir => if dir then edgeOut else -edgeIn
  | .inr (.inr f),(j,k) => -currents (leaf := leaf) source f (finProdFinEquiv (j,k))

private theorem socketGrade_read (c : Coupon source) (p : Socket_blackFaceNativeSeededQuery source c) :
    R.CurrentNeutral (checkerboardNativeWireShore (graph source) source.success
      (checkerboardNativeSocketWire (graph source) source.success source.seed c p))
      ((Pieces c).socketCurrent p - socketGrade (left_grade := left_grade) (right_grade := right_grade)
        (leaf := leaf) (edgeIn := edgeIn) (edgeOut := edgeOut) source c p) := by
  rcases c with (v | v) | (e | f)
  · simpa only [checkerboardNativeSeededPieces,checkerboardNumberedExchangedSiteFamily,socketGrade,shoreSide,Sum.elim_inl,
      Bool.false_eq_true,ite_false] using
      checkerboardNumberedExchangedSite_socketGrade source well (.inl v) left perLeft legal (even (.inl v)) p
  · simpa only [checkerboardNativeSeededPieces,checkerboardNumberedExchangedSiteFamily,socketGrade,shoreSide,Sum.elim_inr,
      ite_true] using
      checkerboardNumberedExchangedSite_socketGrade source well (.inr v) right perRight legal (even (.inr v)) p
  · exact checkerboardNativeSignedPiece_socketGrade (graph source) source.success source.seed e edge p
  · rcases p with ⟨j,k⟩
    change R.CurrentNeutral false (((Pieces (.inr (.inr f))).socketCurrent (j,k)) -
      -currents (leaf := leaf) source f (finProdFinEquiv (j,k)))
    rw [sub_neg_eq_add]
    exact checkerboardNativeFacePiece_socketGrade (graph source) source.success source.seed f
      (currents source f) (trace cap compensated source f) j k

variable (signedLeft : R.CurrentNeutral false (left_grade + edgeOut))
    (signedRight : R.CurrentNeutral true (right_grade - edgeIn))

include signedLeft signedRight in
/-- Matching the two signed endpoint grades and the compensated
face cap gives exact neutrality at every shared socket. -/
theorem checkerboardNativeSeededPieces_currentBalance :
    ∀ w : Wire source, R.CurrentNeutral (checkerboardNativeWireShore (graph source) source.success w)
      (checkerboardNativeEndCurrent R (graph source) source.success source.seed Pieces w false +
        checkerboardNativeEndCurrent R (graph source) source.success source.seed Pieces w true) := by
  let grade := socketGrade (left_grade := left_grade) (right_grade := right_grade)
    (leaf := leaf) (edgeIn := edgeIn) (edgeOut := edgeOut) source
  apply checkerboardNativePortBalance_of_socketGrades R (graph source) source.success source.seed Pieces grade
    (socketGrade_read left right edge cap perLeft perRight compensated source well legal even)
  · intro e dir
    have side := checkerboardSignedArmWires_shore (graph source) source.success e dir
    cases dir
    · simpa only [grade,socketGrade,checkerboardNativeSiteSocketGrade,side,Bool.not_false,ite_true,
        Bool.false_eq_true,ite_false,sub_eq_add_neg] using signedRight
    · simpa only [grade,socketGrade,checkerboardNativeSiteSocketGrade,side,Bool.not_true,
        Bool.false_eq_true,ite_false,ite_true] using signedLeft
  · intro f j rail
    simp only [grade,socketGrade,checkerboardNativeSiteSocketGrade,nativeFaceWireCurrent,Equiv.symm_apply_apply,
      add_neg_cancel]
    rfl

private theorem source_well (source : SeededCheckerboardInput P) :
    (publicBlockFaceMap (graph source)).WellFormed := by
  let original := (graph source).toOrdinaryInput
  exact (original.val.computedMap_isPlanar (Classical.choose original.property)
    (Classical.choose_spec original.property)).1

include perLeft perRight compensated signedLeft signedRight in
/-- The seeded bands program produces a prepared checkerboard placement. -/
theorem checkerboardNativeSeededBands_placement (input : EvenCheckerboardInput R) :
    HasPreparedCheckerboardPlacement R
      (input.val,(checkerboardNativeSeededBandsProgram left right edge cap).run input.val) := by
  obtain ⟨actual,legal,even⟩ := input
  let well := source_well actual
  refine ⟨checkerboardNativeSeededPieces left right edge cap perLeft perRight compensated actual well legal even,
    checkerboardNativeSeededLogical left right edge cap perLeft perRight compensated actual well legal even, ?_, ?_, ?_⟩
  · exact checkerboardNativeSeededBandsProgram_exact left right edge cap perLeft perRight compensated actual well legal even
  · exact checkerboardNativeSeededPieces_compatible left right edge cap perLeft perRight compensated actual well legal even
  · exact checkerboardNativeSeededPieces_currentBalance left right edge cap perLeft perRight compensated actual well legal even
      signedLeft signedRight

include signedLeft signedRight in
/-- Compile the full legal native query in polynomial time from
the original seeded input and fixed native operators. -/
def checkerboardNativeSeededQueryProgram :
    Program (EvenCheckerboardInput R) (ResidueInput R) (evenCheckerboardInputBits R) (residueInputBits R) :=
  let old := (Program.identity (seededCheckerboardInputBits P)).restrictInput
    (predicate := HasEvenCheckerboardLaw R)
  let bands := (checkerboardNativeSeededBandsProgram left right edge cap).comp old
  let prepared := (old.fanout bands).certifyOutput
    (checkerboardNativeSeededBands_placement left right edge cap perLeft perRight compensated signedLeft signedRight)
  (preparedCheckerboardQueryProgram R).comp prepared

private abbrev query :=
  checkerboardNativeSeededQueryProgram left right edge cap perLeft perRight compensated signedLeft signedRight

private abbrev layout (input : EvenCheckerboardInput R) :=
  (checkerboardPreparedNativeRosterProgram P).run
    (input.val,(checkerboardNativeSeededBandsProgram left right edge cap).run input.val)

end SymPlGH.Record
