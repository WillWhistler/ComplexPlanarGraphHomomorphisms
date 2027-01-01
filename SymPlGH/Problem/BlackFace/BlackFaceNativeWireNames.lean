module

public import SymPlGH.Problem.BlackFace.BlackFacePlacedSitePorts
public import SymPlGH.Problem.BlackFace.BlackFacePhysicalContourCoverage

/-!
# The original signed and matrix rails of a checkerboard

A negative edge gives one signed rail at each end. A black visit
gives two independent matrix rails, identified by its original
dart. The left numbering puts signed rails first, then the matrix
rails; the right numbering contains just the signed rails.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.TwoSorted
open scoped Classical

variable (input : PlaneInput)
abbrev BlackFaceNativeWireNames.map := publicBlockFaceMap input
open BlackFaceNativeWireNames
abbrev BlackFaceNativeWireNames.bit := computedCheckerboardBit (map input)
variable (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (map input))).1 = true)

theorem occurrence_heq {A B : Type} {predicate : A → B → Prop} {a b : A}
    (index : a = b) {x : Subtype (predicate a)} {y : Subtype (predicate b)}
    (value : x.val = y.val) : HEq x y := by
  subst b
  exact heq_of_eq (Subtype.ext value)

theorem shore_of_old_dart (e : Fin input.val.edges.length) (direction : Bool) :
    shoreSide (publicBlockFaceHost input (publicBlockEdgeDart input e direction)) = !direction := by
  rw [publicBlockEdgeDart_host]
  cases direction <;> rfl

include success in
theorem armOfNegative_iff (e : Fin input.val.edges.length) (direction : Bool) :
    computedPublicNegativeEdge input success e = true ↔
      bit input (publicBlockEdgeDart input e direction) = !direction := by
  rw [computedPublicNegativeEdge_eq_bit]
  cases direction
  · rfl
  · have pair := (computedCheckerboardBit_sound (map input) success).2 (publicBlockEdgeDart input e false)
    rw [publicBlockEdgeDart_pairing] at pair
    have read : bit input (publicBlockEdgeDart input e true) = !bit input (publicBlockEdgeDart input e false) :=
      Bool.eq_not_of_ne pair
    rw [read]
    have flip (b : Bool) : b = true ↔ (!b) = (!true) := by cases b <;> decide
    exact flip _

def signedArm (e : PublicNegativeEdge input success) (direction : Bool) :
    (v : PublicExteriorSite input) × CheckerboardPrintedArms input v := by
  let dart := publicBlockEdgeDart input e.val direction
  let host := publicBlockFaceHost input dart
  refine ⟨host,⟨dart,(mem_checkerboardOriginalSiteRow input host dart).mpr rfl,?_⟩⟩
  exact ((armOfNegative_iff input success e.val direction).mp e.property).trans
    (shore_of_old_dart input e.val direction).symm

private theorem signedArm_dart (e : PublicNegativeEdge input success) (direction : Bool) :
    (signedArm input success e direction).2.val = publicBlockEdgeDart input e.val direction := rfl

private theorem signedArm_host (e : PublicNegativeEdge input success) (direction : Bool) :
    (signedArm input success e direction).1 = publicBlockFaceHost input (publicBlockEdgeDart input e.val direction) := rfl

/-- Exact correspondence between the old signed site occurrences
and the two endpoint roles of all negative edges. -/
def checkerboardSignedArmWires :
    (PublicNegativeEdge input success × Bool) ≃ ((v : PublicExteriorSite input) × CheckerboardPrintedArms input v) := by
  apply Equiv.ofBijective (fun p => signedArm input success p.1 p.2)
  constructor
  · intro e f same
    have dart : publicOldDartChart input (e.1.val,e.2) = publicOldDartChart input (f.1.val,f.2) :=
      congrArg (fun p : (v : PublicExteriorSite input) × CheckerboardPrintedArms input v => p.2.val) same
    have key := (publicOldDartChart input).injective dart
    exact Prod.ext (Subtype.ext (congrArg Prod.fst key)) (congrArg (fun p : Fin input.val.edges.length × Bool => p.2) key)
  · rintro ⟨v,arm⟩
    let key := (publicOldDartChart input).symm arm.val
    have dart : publicBlockEdgeDart input key.1 key.2 = arm.val :=
      (publicOldDartChart input).apply_symm_apply _
    have owner : publicBlockFaceHost input arm.val = v :=
      (mem_checkerboardOriginalSiteRow input v arm.val).mp arm.property.1
    have shore := shore_of_old_dart input key.1 key.2
    rw [dart,owner] at shore
    have negative : computedPublicNegativeEdge input success key.1 = true :=
      (armOfNegative_iff input success key.1 key.2).mpr ((congrArg (bit input) dart).trans (arm.property.2.trans shore))
    refine ⟨(⟨key.1,negative⟩,key.2),?_⟩
    have orig : (signedArm input success ⟨key.1,negative⟩ key.2).2.val = arm.val := dart
    have oldHost : (signedArm input success ⟨key.1,negative⟩ key.2).1 = v :=
      (congrArg (publicBlockFaceHost input) dart).trans owner
    have keeps := occurrence_heq
      (predicate := fun h d => d ∈ checkerboardOriginalSiteRow input h ∧ bit input d = shoreSide h)
      (x := (signedArm input success ⟨key.1,negative⟩ key.2).2) (y := arm) oldHost orig
    exact Sigma.ext oldHost keeps

/-- The signed arm wire of a negative edge in direction `direction` ends at the public block edge
    dart of that edge in that direction. -/
theorem checkerboardSignedArmWires_at (e : PublicNegativeEdge input success) (direction : Bool) :
    (checkerboardSignedArmWires input success (e,direction)).2.val = publicBlockEdgeDart input e.val direction :=
  signedArm_dart input success e direction

/-- The first signed arm wire of `(e, direction)` lies on shore side `!direction`. -/
theorem checkerboardSignedArmWires_shore (e : PublicNegativeEdge input success) (direction : Bool) :
    shoreSide (checkerboardSignedArmWires input success (e,direction)).1 = !direction :=
  (congrArg shoreSide (signedArm_host input success e direction)).trans (shore_of_old_dart input e.val direction)

/-- A black dart names one unique matrix leaf on the site side. -/
def checkerboardSiteLeafDarts :
    ((v : PublicExteriorSite input) × CheckerboardPrintedLeaves input v) ≃ PublicBlackDart input where
  toFun p := ⟨p.2.val,p.2.property.2⟩
  invFun d := ⟨publicBlockFaceHost input d.val,
    ⟨d.val,(mem_checkerboardOriginalSiteRow input _ _).mpr rfl,d.property⟩⟩
  left_inv p := by
    rcases p with ⟨v,slot⟩
    have read : publicBlockFaceHost input slot.val = v :=
      (mem_checkerboardOriginalSiteRow input v slot.val).mp slot.property.1
    let atHost : CheckerboardPrintedLeaves input (publicBlockFaceHost input slot.val) :=
      ⟨slot.val,(mem_checkerboardOriginalSiteRow input _ _).mpr rfl,slot.property.2⟩
    have keeps := occurrence_heq
      (predicate := fun h d => d ∈ checkerboardOriginalSiteRow input h ∧ bit input d = true)
      (x := atHost) (y := slot) read rfl
    exact Sigma.ext read keeps
  right_inv _ := rfl

/-- Shared ports on the two signed shores and at all black visits. -/
abbrev CheckerboardNativeWire :=
  (PublicNegativeEdge input success × Bool) ⊕ (PublicBlackDart input × Fin 2)

/-- The shore of a wire. -/
def checkerboardNativeWireShore : CheckerboardNativeWire input success → Bool
  | .inl (_,direction) => !direction
  | .inr _ => false

/-- The explicit site endpoint of a native wire. -/
def checkerboardSiteSlotWire (v : PublicExteriorSite input) :
    CheckerboardSiteRailSlot input v → CheckerboardNativeWire input success
  | .inl arm => .inl ((checkerboardSignedArmWires input success).symm ⟨v,arm⟩)
  | .inr (leaf,bit) => .inr (checkerboardSiteLeafDarts input ⟨v,leaf⟩,bit)

/-- The wire at an arm slot of a site lies on the shore of the site. -/
theorem checkerboardSiteSlotWire_arm_shore (v : PublicExteriorSite input) (arm : CheckerboardPrintedArms input v) :
    checkerboardNativeWireShore input success (checkerboardSiteSlotWire input success v (.inl arm)) = shoreSide v := by
  obtain ⟨⟨e,dir⟩,same⟩ := (checkerboardSignedArmWires input success).surjective ⟨v,arm⟩
  have key : (checkerboardSignedArmWires input success).symm ⟨v,arm⟩ = (e,dir) :=
    (congrArg (checkerboardSignedArmWires input success).symm same).symm.trans
      ((checkerboardSignedArmWires input success).symm_apply_apply _)
  change (!((checkerboardSignedArmWires input success).symm ⟨v,arm⟩).2) = _
  rw [key]
  exact (checkerboardSignedArmWires_shore input success e dir).symm.trans
    (congrArg (fun p : (v : PublicExteriorSite input) × CheckerboardPrintedArms input v => shoreSide p.1) same)

/-- The wire at a trace slot. -/
def checkerboardTraceSlotWire (seed : PublicBlackDart input) (slot : PublicCheckerboardContourSlot input seed)
    (rail : Fin 2) : CheckerboardNativeWire input success :=
  .inr (publicCheckerboardContourSlots input success seed slot,rail)

def splitSignedShore :
    CheckerboardNativeWire input success ≃
      (PublicNegativeEdge input success ⊕ (PublicBlackDart input × Fin 2)) ⊕ PublicNegativeEdge input success where
  toFun
    | .inl (e,true) => .inl (.inl e)
    | .inl (e,false) => .inr e
    | .inr rail => .inl (.inr rail)
  invFun
    | .inl (.inl e) => .inl (e,true)
    | .inl (.inr rail) => .inr rail
    | .inr e => .inl (e,false)
  left_inv := by rintro (⟨e,(_|_)⟩ | rail) <;> rfl
  right_inv := by rintro ((e|rail)|e) <;> rfl

/-- The number of left rails. -/
abbrev checkerboardLeftRailCount := (publicNegativeRoster input).length + input.val.edges.length*2
/-- The number of right rails. -/
abbrev checkerboardRightRailCount := (publicNegativeRoster input).length

/-- The actual shared prefix numbers of the two shores. -/
def checkerboardNativeWireNumber :
    CheckerboardNativeWire input success ≃ Fin (checkerboardLeftRailCount input) ⊕ Fin (checkerboardRightRailCount input) :=
  (splitSignedShore input success).trans
    (((publicNegativeEdgeRank input success).sumCongr
      (((publicBlackDartEquiv input success).prodCongr (Equiv.refl (Fin 2))).trans finProdFinEquiv)).trans
        finSumFinEquiv |>.sumCongr (publicNegativeEdgeRank input success))

/-- The shore side of a native wire's number is the shore of that wire. -/
theorem checkerboardNativeWireNumber_shore (w : CheckerboardNativeWire input success) :
    shoreSide (checkerboardNativeWireNumber input success w) = checkerboardNativeWireShore input success w := by
  rcases w with ⟨e,(_|_)⟩ | rail <;> rfl

end SymPlGH.Record
