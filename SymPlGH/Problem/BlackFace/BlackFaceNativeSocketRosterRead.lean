module

public import SymPlGH.Problem.BlackFace.BlackFaceNativeSocketRoster
public import SymPlGH.Problem.BlackFace.BlackFaceNativeSeamGraph

/-!
# Read printed native socket rows as the actual named coupons

The signed row reads the right input and left output of its old
edge. Every printed face visit reads both sockets of the original
contour slot. Rows compare as ordered lists of occurrences.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.TwoSorted
open scoped Classical

variable (input : PlaneInput)
    (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (publicBlockFaceMap input))).1 = true)
    (seed : PublicBlackDart input)

private abbrev map := publicBlockFaceMap input
private theorem well : (map input).WellFormed := by
  let original := input.toOrdinaryInput
  exact (original.val.computedMap_isPlanar (Classical.choose original.property)
    (Classical.choose_spec original.property)).1

attribute [local irreducible] MapCode.orbitPortList otherBlackFaceRoots

/-- The endpoint row of the actual named signed coupon. -/
def checkerboardNativeSignedSocketPair (e : PublicNegativeEdge input success) : CheckerboardSocketPair :=
  (e.val.val,(checkerboardNativeSharedAddress input success
      (checkerboardNativeSocketWire input success seed (.inr (.inl e)) false),
    checkerboardNativeSharedAddress input success
      (checkerboardNativeSocketWire input success seed (.inr (.inl e)) true)))

/-- One named black visit printed at its two logical input sockets. -/
def checkerboardNativeFaceSocketRow (f : CheckerboardNativeFace input seed) : List CheckerboardSocketPair :=
  List.ofFn fun j : Fin (checkerboardNativeFaceWidth input seed f) =>
    let label := publicCheckerboardContourSlots input success seed (checkerboardNativeFaceSlot input seed f j)
    (label.val.val,(checkerboardNativeSharedAddress input success
      (checkerboardNativeSocketWire input success seed (.inr (.inr f)) (j,0)),
      checkerboardNativeSharedAddress input success
      (checkerboardNativeSocketWire input success seed (.inr (.inr f)) (j,1))))

/-- The printed arm at an original site and its matched signed
coupon use exactly the same shared address. -/
theorem checkerboard_native_site_arm_sockets (v : PublicExteriorSite input)
    (arm : CheckerboardPrintedArms input v) :
    checkerboardSiteFlagSockets (publicNegativeRoster input) (checkerboardArmAt input arm.val) =
      [checkerboardNativeSharedAddress input success
        (checkerboardNativeSocketWire input success seed (.inl v) (.inl arm))] := by
  let chart := checkerboardSignedArmWires input success
  let key := chart.symm ⟨v,arm⟩
  have tagged := congrArg (fun atSite : (v : PublicExteriorSite input) × CheckerboardPrintedArms input v =>
    atSite.2.val) (chart.apply_symm_apply ⟨v,arm⟩)
  have origin : arm.val = publicBlockEdgeDart input key.1.val key.2 :=
    tagged.symm.trans (checkerboardSignedArmWires_at input success key.1 key.2)
  rw [origin]
  exact checkerboardSiteFlagSockets_arm input success key.1 key.2

/-- The printed leaf at an original site addresses both rails
of its original black dart, in row and column order. -/
theorem checkerboard_native_site_leaf_sockets (v : PublicExteriorSite input)
    (leaf : CheckerboardPrintedLeaves input v) :
    checkerboardSiteFlagSockets (publicNegativeRoster input) (checkerboardLeafAt input leaf.val) =
      [checkerboardNativeSharedAddress input success
        (checkerboardNativeSocketWire input success seed (.inl v) (.inr (leaf,0))),
        checkerboardNativeSharedAddress input success
        (checkerboardNativeSocketWire input success seed (.inl v) (.inr (leaf,1)))] :=
  checkerboardSiteFlagSockets_leaf input success (checkerboardSiteLeafDarts input ⟨v,leaf⟩)

private theorem signedRoster_eq :
    (publicNegativeRoster input).mapIdx (fun i e => (e,((true,i),(false,i)))) =
      List.ofFn (fun i : Fin (publicNegativeRoster input).length =>
        checkerboardNativeSignedSocketPair input success seed ((publicNegativeEdgeRank input success).symm i)) := by
  rw [List.mapIdx_eq_ofFn]
  apply congrArg List.ofFn
  funext i
  let e := (publicNegativeEdgeRank input success).symm i
  have rank : publicNegativeEdgeRank input success e = i :=
    (publicNegativeEdgeRank input success).apply_symm_apply i
  have tag : (publicNegativeRoster input).get (publicNegativeEdgeRank input success e) = e.val.val :=
    List.idxOf_get _
  rw [rank] at tag
  change ((publicNegativeRoster input).get i,((true,i.val),(false,i.val))) =
    checkerboardNativeSignedSocketPair input success seed e
  unfold checkerboardNativeSignedSocketPair
  change ((publicNegativeRoster input).get i,((true,i.val),(false,i.val))) =
    (e.val.val,(checkerboardNativeSharedAddress input success (.inl (e,false)),
      checkerboardNativeSharedAddress input success (.inl (e,true))))
  rw [checkerboardNativeSharedAddress_signed,checkerboardNativeSharedAddress_signed,rank,tag]
  rfl

private def root : CheckerboardNativeFace input seed → PublicBlackDart input
  | none => seed
  | some f => publicCheckerboardUnopenedSeed input seed f

private theorem faceRoster_eq (f : CheckerboardNativeFace input seed) :
    (MapCode.orbitPortList ((map input).facePermutation (well input)) (root input seed f).val).map
      (fun dart => checkerboardBlackSocketPair (publicNegativeRoster input).length dart.val) =
      checkerboardNativeFaceSocketRow input success seed f := by
  rw [← List.ofFn_getElem_eq_map]
  cases f <;> rfl

variable {l r : ℕ} (P : Presentation l r) (source : SeededCheckerboardInput P)

abbrev BlackFaceNativeSocketRosterRead.graph := source.source.graph
open BlackFaceNativeSocketRosterRead
abbrev rank_blackFaceNativeSocketRosterRead := publicNegativeEdgeRank (graph P source) source.success
abbrev BlackFaceNativeSocketRosterRead.printed := (seededCheckerboardSocketRosterProgram P).run source

/-- The signed rows match the actual named coupons in increasing
order of their compact edge rank. -/
theorem seededCheckerboardSocketRoster_signed :
    (printed P source).2.1 = List.ofFn fun i : Fin (publicNegativeRoster (graph P source)).length =>
      checkerboardNativeSignedSocketPair (graph P source) source.success source.seed ((rank_blackFaceNativeSocketRosterRead P source).symm i) := by
  change ((seededCheckerboardSocketRosterProgram P).run source).2.1 = _
  rw [seededCheckerboardSocketRosterProgram_exact P source (well (graph P source))]
  exact signedRoster_eq (graph P source) source.success source.seed

/-- The selected face and all other original faces keep their
exact typed logical slot words, in the original rooted order. -/
theorem seededCheckerboardSocketRoster_faces :
    (printed P source).2.2 = (checkerboardNativeFaceSocketRow (graph P source) source.success source.seed none,
      List.ofFn fun f : PublicCheckerboardTrace (graph P source) source.seed =>
        checkerboardNativeFaceSocketRow (graph P source) source.success source.seed (some f)) := by
  change ((seededCheckerboardSocketRosterProgram P).run source).2.2 = _
  rw [seededCheckerboardSocketRosterProgram_exact P source (well (graph P source))]
  apply Prod.ext
  · exact faceRoster_eq (graph P source) source.success source.seed none
  · let old := map (graph P source)
    let W := well (graph P source)
    change (otherBlackFaceRoots old W source.seed.val).map (fun root =>
      (MapCode.orbitPortList (old.facePermutation W) root).map
        (fun dart => checkerboardBlackSocketPair (publicNegativeRoster (graph P source)).length dart.val)) = _
    rw [← List.ofFn_getElem_eq_map]
    apply congrArg List.ofFn
    funext f
    exact faceRoster_eq (graph P source) source.success source.seed (some f)

end SymPlGH.Record
