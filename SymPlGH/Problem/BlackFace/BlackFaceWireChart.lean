module

public import SymPlGH.Problem.BlackFace.BlackFaceSignedEdgeRank

/-!
# The two ends of each physical checkerboard wire

An arm is identified by its original negative edge and its shore.
A spoke uses the black dart over its original edge. In both cases
the endpoint bit is false at the old site and true at the coupon,
the retained face centre, or the exposed boundary.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Source.Permutation SymPlGH.TwoSorted

variable (input : PlaneInput)
abbrev BlackFaceWireChart.map := publicBlockFaceMap input
open BlackFaceWireChart
abbrev BlackFaceWireChart.colour := computedCheckerboardBit (map input)
variable (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (map input))).1 = true)

/-- The wires of the public checkerboard. -/
abbrev PublicCheckerboardWire :=
  (PublicNegativeEdge input success × Bool) ⊕ Fin input.val.edges.length

abbrev BlackFaceWireChart.retained := PublicRetainedSpokeDart input success
abbrev BlackFaceWireChart.sign := publicRetainedSignedDart input success

/-- The retained site flag of an original signed edge. -/
def publicRetainedArm (e : PublicNegativeEdge input success) (shore : Bool) :
    SelectedDart (sign input success) :=
  ⟨⟨.inl (publicBlockEdgeDart input e.val shore),
      (mem_faceSpokeRetained_old (colour input) (publicSpokeNegative input success) _).mpr
        (by rw [publicSpokeNegative,publicBlockFaceEdge_edgeDart]; exact e.property)⟩,rfl⟩

/-- A retained spoke keeps its black corner and its literal
site-versus-centre bit. -/
def publicRetainedSpokeFlag (d : PublicBlackDart input) (outer : Bool) : retained input success :=
  ⟨.inr (d,outer),mem_faceSpokeRetained_spoke (colour input) (publicSpokeNegative input success) d outer⟩

def flagAtWire :
    PublicCheckerboardWire input success × Bool → PublicCheckerboardDart input success
  | (.inl (e,shore),false) => .inl (publicRetainedArm input success e shore).val
  | (.inl (e,shore),true) => .inr (publicRetainedArm input success e shore)
  | (.inr e,outer) => .inl (publicRetainedSpokeFlag input success ((publicBlackDartEquiv input success).symm e) outer)

def oldSignedWire (d : Fin (map input).dartCount)
    (hd : Sum.inl d ∈ faceSpokeRetained (colour input) (publicSpokeNegative input success)) :
    PublicNegativeEdge input success × Bool :=
  let parts := (publicOldDartChart input).symm d
  (⟨parts.1,(mem_faceSpokeRetained_old (colour input) (publicSpokeNegative input success) d).mp hd⟩,parts.2)

@[simp] theorem oldSignedWire_arm (e : PublicNegativeEdge input success) (shore : Bool) :
    oldSignedWire input success (publicBlockEdgeDart input e.val shore)
      (publicRetainedArm input success e shore).val.property = (e,shore) := by
  have read := (publicOldDartChart input).symm_apply_apply (e.val,shore)
  change (publicOldDartChart input).symm (publicBlockEdgeDart input e.val shore) = _ at read
  apply Prod.ext
  · exact Subtype.ext (congrArg Prod.fst read)
  · change ((publicOldDartChart input).symm (publicBlockEdgeDart input e.val shore)).2 = shore
    exact congrArg Prod.snd read

theorem arm_oldSignedWire (d : Fin (map input).dartCount)
    (hd : Sum.inl d ∈ faceSpokeRetained (colour input) (publicSpokeNegative input success)) :
    (publicRetainedArm input success (oldSignedWire input success d hd).1
      (oldSignedWire input success d hd).2).val = ⟨.inl d,hd⟩ := by
  apply Subtype.ext
  apply congrArg Sum.inl
  exact (publicOldDartChart input).apply_symm_apply d

def wireAtFlag :
    PublicCheckerboardDart input success → PublicCheckerboardWire input success × Bool
  | .inl ⟨.inl d,hd⟩ => (.inl (oldSignedWire input success d hd),false)
  | .inl ⟨.inr (d,outer),_⟩ => (.inr (publicBlackDartEquiv input success d),outer)
  | .inr ⟨⟨.inl d,hd⟩,_⟩ => (.inl (oldSignedWire input success d hd),true)
  | .inr ⟨⟨.inr _,_⟩,impossible⟩ => False.elim (Bool.false_ne_true impossible)

/-- The actual open or capped skeleton flags are the two ends
of its signed arm wires and face spoke wires. -/
def publicCheckerboardWireChart :
    PublicCheckerboardWire input success × Bool ≃ PublicCheckerboardDart input success where
  toFun := flagAtWire input success
  invFun := wireAtFlag input success
  left_inv := by
    rintro ⟨(⟨e,shore⟩ | e),side⟩
    · cases side
      · change (Sum.inl (oldSignedWire input success _ _),false) = _
        rw [oldSignedWire_arm]
      · change (Sum.inl (oldSignedWire input success _ _),true) = _
        rw [oldSignedWire_arm]
    · change (Sum.inr (publicBlackDartEquiv input success ((publicBlackDartEquiv input success).symm e)),side) = _
      rw [Equiv.apply_symm_apply]
  right_inv := by
    rintro (⟨(d | ⟨d,outer⟩),hd⟩ | ⟨⟨(d | spoke),hd⟩,signed⟩)
    · exact congrArg Sum.inl (arm_oldSignedWire input success d hd)
    · change Sum.inl (publicRetainedSpokeFlag input success
        ((publicBlackDartEquiv input success).symm (publicBlackDartEquiv input success d)) outer) = _
      rw [Equiv.symm_apply_apply]
      rfl
    · exact congrArg Sum.inr (Subtype.ext (arm_oldSignedWire input success d hd))
    · exact (Bool.false_ne_true signed).elim

/-- The wire chart sends the `false` end of the arm `(e, shore)` to the retained arm of `e` on
    `shore`. -/
@[simp] theorem publicCheckerboardWireChart_arm (e : PublicNegativeEdge input success) (shore : Bool) :
    publicCheckerboardWireChart input success (.inl (e,shore),false) =
      .inl (publicRetainedArm input success e shore).val := rfl

/-- The wire chart sends the coupon end of the arm of a negative edge on a shore to the retained
    arm of the edge on that shore. -/
@[simp] theorem publicCheckerboardWireChart_coupon (e : PublicNegativeEdge input success) (shore : Bool) :
    publicCheckerboardWireChart input success (.inl (e,shore),true) =
      .inr (publicRetainedArm input success e shore) := rfl

/-- The wire chart sends the end `outer` of the spoke of a black dart to the retained spoke flag of
    that dart at `outer`. -/
@[simp] theorem publicCheckerboardWireChart_spoke (d : PublicBlackDart input) (outer : Bool) :
    publicCheckerboardWireChart input success (.inr (publicBlackDartEquiv input success d),outer) =
      .inl (publicRetainedSpokeFlag input success d outer) := by
  change Sum.inl (publicRetainedSpokeFlag input success ((publicBlackDartEquiv input success).symm
    (publicBlackDartEquiv input success d)) outer) = _
  rw [Equiv.symm_apply_apply]

/-- The old rotations at an inserted degree-two coupon are the
two opposite original shore flags. -/
theorem publicCheckerboardRotation_coupon (e : PublicNegativeEdge input success) (shore : Bool) :
    publicCheckerboardRotation input success (.inr (publicRetainedArm input success e shore)) =
      .inr (publicRetainedArm input success e (!shore)) := by
  apply congrArg Sum.inr
  apply Subtype.ext
  apply Subtype.ext
  change Sum.inl ((map input).pairing (publicBlockEdgeDart input e.val shore)) =
    Sum.inl (publicBlockEdgeDart input e.val (!shore))
  rw [publicBlockEdgeDart_pairing]

/-- Pairing flips just the endpoint bit of the same physical wire. -/
theorem publicCheckerboardPair_wire (wire : PublicCheckerboardWire input success) (outer : Bool) :
    publicCheckerboardPair input success (publicCheckerboardWireChart input success (wire,outer)) =
      publicCheckerboardWireChart input success (wire,!outer) := by
  rcases wire with ⟨edge,shore⟩ | edge
  · cases outer
    · rw [publicCheckerboardWireChart_arm,show (!false) = true from rfl,publicCheckerboardWireChart_coupon]
      exact selectedSubdivisionMate_old _ _ _ _ _ |>.trans
        (dite_eq_left (publicRetainedArm input success edge shore).property)
    · rw [publicCheckerboardWireChart_coupon,show (!true) = false from rfl,publicCheckerboardWireChart_arm]
      rfl
  · let d := (publicBlackDartEquiv input success).symm edge
    rw [← (publicBlackDartEquiv input success).apply_symm_apply edge]
    rw [publicCheckerboardWireChart_spoke,publicCheckerboardWireChart_spoke]
    cases outer <;> rfl

end SymPlGH.Record
