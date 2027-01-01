module

public import SymPlGH.Problem.BlackFace.BlackFaceNativeDartTransport
public import SymPlGH.Problem.BlackFace.BlackFacePhysicalShapePlane
public import SymPlGH.Source.CanonicalRotationOrbitClass

/-!
# The original rotation row of each native socket

Both lanes of an expanded matrix wire have the original
black-corner dart as their base flag. The same site, signed
coupon or face owns both occurrences.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Diagram SymPlGH.TwoSorted
open scoped Classical

variable (input : PlaneInput)
    (success : (numberedCheckerboardProgram.run
      (numericCheckerboardTables (publicBlockFaceMap input))).1 = true)
    (seed : PublicBlackDart input)

abbrev BlackFaceNativeBaseVertices.Coupon := CheckerboardNativeCoupon input success seed
open BlackFaceNativeBaseVertices
abbrev BlackFaceNativeBaseVertices.Socket := CheckerboardNativeSocket input success seed
abbrev BlackFaceNativeBaseVertices.old := PublicCheckerboardWire input success
abbrev BlackFaceNativeBaseVertices.Shape := publicCheckerboardShape input success seed
abbrev BlackFaceNativeBaseVertices.well := publicCheckerboardShape_wellFormed input success seed
abbrev BlackFaceNativeBaseVertices.flag := PublicCheckerboardDart input success
abbrev BlackFaceNativeBaseVertices.number := publicCheckerboardRawFlag input success seed
abbrev BlackFaceNativeBaseVertices.chart := publicCheckerboardWireChart input success

attribute [local irreducible] publicExteriorRawShapeProgram publicCheckerboardSiteDarts MapCode.orbitPortList
attribute [local irreducible] publicCheckerboardRawFlag publicCheckerboardRotation

/-- Erasing a lane keeps the literal base wire occurrence. -/
def checkerboardForgetRailLane : CheckerboardNativeWire input success → old input success
  | .inl w => .inl w
  | .inr (dart,_) => .inr (publicBlackDartEquiv input success dart)

/-- The original flag of a socket of a coupon. -/
def checkerboardNativeBaseFlag (c : Coupon input success seed) (p : Socket input success seed c) :
    flag input success :=
  let name := checkerboardNativeSocketEnds input success seed ⟨c,p⟩
  chart input success (checkerboardForgetRailLane input success name.1,name.2)

def vertexOfInternal : PublicCheckerboardVertex input success seed → Coupon input success seed
  | .inl v => .inl v
  | .inr (.inl e) => .inr (.inl e)
  | .inr (.inr f) => .inr (.inr (some f))

private theorem vertexOfInternal_injective : Function.Injective (vertexOfInternal input success seed) := by
  rintro (v | (e | f)) (w | (g | h)) same <;> cases same <;> rfl

/-- The coupon of a flag slot. -/
def checkerboardBaseSlotCoupon (s : FlagSlot (Shape input success seed)) : Coupon input success seed :=
  match s with
  | .inl v => vertexOfInternal input success seed ((publicCheckerboardVertexIndex input success seed).symm v.1)
  | .inr _ => .inr (.inr none)

/-- Two base slots have the same coupon exactly when they belong to the same vertex. -/
theorem checkerboardBaseSlotCoupon_eq_iff (a b : FlagSlot (Shape input success seed)) :
    checkerboardBaseSlotCoupon input success seed a = checkerboardBaseSlotCoupon input success seed b ↔
      SameVertexSlot (Shape input success seed) a b := by
  rcases a with ⟨v,i⟩ | i
  · rcases b with ⟨w,j⟩ | j
    · exact ((vertexOfInternal_injective input success seed).comp
        (publicCheckerboardVertexIndex input success seed).symm.injective).eq_iff
    · change vertexOfInternal input success seed
        ((publicCheckerboardVertexIndex input success seed).symm v) = .inr (.inr none) ↔ False
      cases (publicCheckerboardVertexIndex input success seed).symm v with
      | inl h => simp [vertexOfInternal]
      | inr h => cases h <;> simp [vertexOfInternal]
  · rcases b with ⟨w,j⟩ | j
    · change Sum.inr (Sum.inr none) = vertexOfInternal input success seed
        ((publicCheckerboardVertexIndex input success seed).symm w) ↔ False
      cases (publicCheckerboardVertexIndex input success seed).symm w with
      | inl h => simp [vertexOfInternal]
      | inr h => cases h <;> simp [vertexOfInternal]
    · exact iff_true_intro rfl

/-- Locate the labelled coupon of an original checkerboard flag
through the shape's literal numbered rows. -/
def checkerboardBaseFlagCoupon (d : flag input success) : Coupon input success seed :=
  checkerboardBaseSlotCoupon input success seed
    ((flagSlotEquiv (Shape input success seed) (well input success seed)).symm
      (number input success seed d))

private theorem internalFlag_coupon (v : PublicCheckerboardVertex input success seed) (d : flag input success)
    (listed : d ∈ publicCheckerboardPhysicalPortRow input success seed v) :
    checkerboardBaseFlagCoupon input success seed d = vertexOfInternal input success seed v := by
  let index := publicCheckerboardVertexIndex input success seed
  let row := publicCheckerboardNumberedPortRow input success seed (index v)
  have numbered : number input success seed d ∈ row := by
    change number input success seed d ∈
      (publicCheckerboardPhysicalPortRow input success seed (index.symm (index v))).map (number input success seed)
    rw [index.symm_apply_apply]
    exact List.mem_map.mpr ⟨d,listed,rfl⟩
  obtain ⟨j,read⟩ := List.mem_iff_get.mp numbered
  let slots := flagSlotEquiv (Shape input success seed) (well input success seed)
  let address : FlagSlot (Shape input success seed) := .inl ⟨index v,j⟩
  have located : slots.symm (number input success seed d) = address := slots.symm_apply_eq.mpr read.symm
  calc
    _ = checkerboardBaseSlotCoupon input success seed address :=
      congrArg (checkerboardBaseSlotCoupon input success seed) located
    _ = _ := congrArg (vertexOfInternal input success seed) (index.symm_apply_apply v)

private theorem selectedFlag_coupon (d : flag input success)
    (listed : d ∈ publicCheckerboardCentreWord input success seed) :
    checkerboardBaseFlagCoupon input success seed d = .inr (.inr none) := by
  have numbered : number input success seed d ∈ publicCheckerboardNumberedBoundaryRow input success seed :=
    List.mem_map.mpr ⟨d,listed,rfl⟩
  obtain ⟨j,read⟩ := List.mem_iff_get.mp numbered
  let slots := flagSlotEquiv (Shape input success seed) (well input success seed)
  let address : FlagSlot (Shape input success seed) := .inr j
  have located : slots.symm (number input success seed d) = address := slots.symm_apply_eq.mpr read.symm
  exact congrArg (checkerboardBaseSlotCoupon input success seed) located

private theorem siteFlag_listed (v : PublicExteriorSite input) (p : CheckerboardSiteRailSlot input v) :
    checkerboardNativeBaseFlag input success seed (.inl v) p ∈ publicCheckerboardSiteDarts input success v := by
  apply (mem_publicCheckerboardSiteDarts input success v _).mpr
  rcases p with arm | ⟨leaf,rail⟩
  · let arms := checkerboardSignedArmWires input success
    let hit := arms.symm ⟨v,arm⟩
    change isPublicCheckerboardSiteFlag input success (chart input success (.inl hit,false)) = true ∧
      publicBlockFaceHost input (publicCheckerboardDartOrigin input success (chart input success (.inl hit,false))) = v
    have named : chart input success (.inl hit,false) =
        .inl (publicRetainedArm input success hit.1 hit.2).val :=
      publicCheckerboardWireChart_arm input success hit.1 hit.2
    rw [named]
    refine ⟨rfl,?_⟩
    have restored := congrArg (fun p : (s : PublicExteriorSite input) × CheckerboardPrintedArms input s => p.2.val)
      (arms.apply_symm_apply ⟨v,arm⟩)
    have occurrence : publicBlockEdgeDart input hit.1.val hit.2 = arm.val :=
      (checkerboardSignedArmWires_at input success hit.1 hit.2).symm.trans restored
    change publicBlockFaceHost input (publicBlockEdgeDart input hit.1.val hit.2) = v
    rw [occurrence]
    exact (mem_checkerboardOriginalSiteRow input v _).mp arm.property.1
  · let dart := checkerboardSiteLeafDarts input ⟨v,leaf⟩
    change isPublicCheckerboardSiteFlag input success
        (chart input success (.inr (publicBlackDartEquiv input success dart),false)) = true ∧
      publicBlockFaceHost input (publicCheckerboardDartOrigin input success
        (chart input success (.inr (publicBlackDartEquiv input success dart),false))) = v
    rw [publicCheckerboardWireChart_spoke]
    exact ⟨rfl,(mem_checkerboardOriginalSiteRow input v _).mp leaf.property.1⟩

/-- Taking the shape's actual owner at the base flag recovers
the labelled original coupon, including the selected closing face. -/
theorem checkerboardNativeBaseFlag_coupon (c : Coupon input success seed) (p : Socket input success seed c) :
    checkerboardBaseFlagCoupon input success seed (checkerboardNativeBaseFlag input success seed c p) = c := by
  rcases c with v | (e | face)
  · exact internalFlag_coupon input success seed (.inl v) _
      (siteFlag_listed input success seed v p)
  · apply internalFlag_coupon input success seed (.inr (.inl e))
    change chart input success (.inl (e,p),true) ∈
      [.inr (publicRetainedArm input success e true),.inr (publicRetainedArm input success e false)]
    rw [publicCheckerboardWireChart_coupon]
    cases p <;> simp
  · rcases p with ⟨j,rail⟩
    let corner := publicCheckerboardContourSlots input success seed (checkerboardNativeFaceSlot input seed face j)
    have read : checkerboardNativeBaseFlag input success seed (.inr (.inr face)) (j,rail) =
        publicCheckerboardCentreFlag input success corner := by
      change chart input success (.inr (publicBlackDartEquiv input success corner),true) = _
      exact publicCheckerboardWireChart_spoke input success corner true
    rw [read]
    cases face
    · apply selectedFlag_coupon
      exact List.mem_ofFn.mpr ⟨j,rfl⟩
    · rename_i face
      apply internalFlag_coupon input success seed (.inr (.inr face))
      exact List.mem_ofFn.mpr ⟨j,rfl⟩

end SymPlGH.Record
