module

public import SymPlGH.Problem.BlackFace.BlackFaceAllPhysicalSlots
public import SymPlGH.Problem.BlackFace.BlackFaceNumberedPlane
public import SymPlGH.Source.ShapeOrderedFlagRows

/-!
# The checkerboard half-edge shape from its physical rows

Original sites, signed coupons, and unopened contours are the
three consecutive bands of vertices. The selected contour is
the one ordered exposed row.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Diagram SymPlGH.Source SymPlGH.Source.Permutation SymPlGH.TwoSorted
open scoped Classical

variable (input : PlaneInput)
abbrev BlackFacePhysicalShapeRows.map := publicBlockFaceMap input
open BlackFacePhysicalShapeRows
variable (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (map input))).1 = true)
variable (seed : PublicBlackDart input)

theorem BlackFacePhysicalShapeRows.oldPlane : (map input).IsPlanar :=
  let graph := input.toOrdinaryInput
  graph.val.computedMap_isPlanar (Classical.choose graph.property) (Classical.choose_spec graph.property)

abbrev BlackFacePhysicalShapeRows.well := (oldPlane input).1
private abbrev face := (map input).facePermutation (well input)
private abbrev orbit (d : PublicBlackDart input) := MapCode.orbitPortList (face input) d.val
abbrev traceRows := (otherBlackFaceRoots (map input) (well input) seed.val).length
abbrev BlackFacePhysicalShapeRows.trace := publicCheckerboardUnopenedSeed input seed

abbrev BlackFacePhysicalShapeRows.raw := publicExteriorRawShapeProgram.run (input.toOrdinaryInput,seed.val.val)
abbrev BlackFacePhysicalShapeRows.flag := PublicCheckerboardDart input success
abbrev BlackFacePhysicalShapeRows.number := publicCheckerboardRawFlag input success seed

private abbrev faceLength (d : PublicBlackDart input) := (orbit input d).length
private abbrev contourSlot := Fin (faceLength input seed)
private abbrev traceSlot := Σ r : Fin (traceRows input seed), Fin (faceLength input (trace input seed r))

/-- The sites, signed coupons, and unopened black centres. -/
abbrev PublicCheckerboardVertex :=
  PublicExteriorSite input ⊕ (PublicNegativeEdge input success ⊕ Fin (traceRows input seed))

/-- A physical black contour, with its original arithmetic start. -/
@[reducible]
def publicCheckerboardCentreWord (d : PublicBlackDart input) : List (flag input success) :=
  List.ofFn (publicCheckerboardCentreFlag input success ∘ publicCheckerboardContourAt input success d)

abbrev centreWord := publicCheckerboardCentreWord input success

/-- The internal row of each physical vertex, in its certified
ordered local placement. -/
@[reducible]
def publicCheckerboardPhysicalPortRow :
    PublicCheckerboardVertex input success seed → List (flag input success)
  | .inl v => publicCheckerboardSiteDarts input success v
  | .inr (.inl e) => [.inr (publicRetainedArm input success e true),.inr (publicRetainedArm input success e false)]
  | .inr (.inr r) => centreWord input success (trace input seed r)

abbrev eachRow := publicCheckerboardPhysicalPortRow input success seed
abbrev proofVertexCount :=
  input.toOrdinaryInput.val.vertices + ((publicNegativeRoster input).length + traceRows input seed)

/-- The original public vertex address, signed rank, and unopened
root position give the three consecutive internal vertex bands. -/
def publicCheckerboardVertexIndex : PublicCheckerboardVertex input success seed ≃ Fin (proofVertexCount input seed) :=
  (Equiv.sumCongr finSumFinEquiv
    ((Equiv.sumCongr (publicNegativeEdgeRank input success) (Equiv.refl _)).trans finSumFinEquiv)).trans
      finSumFinEquiv

abbrev BlackFacePhysicalShapeRows.vertexNumber := publicCheckerboardVertexIndex input success seed

/-- The exterior site `v` is numbered by its index under `finSumFinEquiv`. -/
theorem publicCheckerboardVertexIndex_site (v : PublicExteriorSite input) :
    (vertexNumber input success seed (.inl v)).val = (finSumFinEquiv v).val := rfl

/-- The coupon of the negative edge `e` is numbered after the original vertices, at offset the rank
    of `e`. -/
theorem publicCheckerboardVertexIndex_coupon (e : PublicNegativeEdge input success) :
    (vertexNumber input success seed (.inr (.inl e))).val =
      input.toOrdinaryInput.val.vertices + (publicNegativeEdgeRank input success e).val := rfl

/-- The trace vertex `r` is numbered after the original vertices and the coupons of the negative
    roster, at offset `r`. -/
theorem publicCheckerboardVertexIndex_trace (r : Fin (traceRows input seed)) :
    (vertexNumber input success seed (.inr (.inr r))).val =
      input.toOrdinaryInput.val.vertices + (publicNegativeRoster input).length + r.val := by
  change input.toOrdinaryInput.val.vertices + ((publicNegativeRoster input).length + r.val) = _
  omega

/-- The literal physical rows numbered by the emitted flag and
internal vertex address charts. -/
@[reducible]
def publicCheckerboardNumberedPortRow (v : Fin (proofVertexCount input seed)) : List (Fin (raw input seed).flag_count) :=
  (eachRow input success seed ((vertexNumber input success seed).symm v)).map (number input success seed)

/-- The selected contour's numbered boundary flag list. -/
@[reducible]
def publicCheckerboardNumberedBoundaryRow : List (Fin (raw input seed).flag_count) :=
  (centreWord input success seed).map (number input success seed)

abbrev BlackFacePhysicalShapeRows.inner := publicCheckerboardNumberedPortRow input success seed
abbrev BlackFacePhysicalShapeRows.outer := publicCheckerboardNumberedBoundaryRow input success seed

private def pairSide : Fin 2 ≃ Bool :=
  finTwoEquiv.trans (Equiv.swap false true)

private def couponSlotEdge :
    (Σ e : PublicNegativeEdge input success, Fin (eachRow input success seed (.inr (.inl e))).length) ≃
      PublicNegativeEdge input success × Bool :=
  (Equiv.sigmaEquivProd _ _).trans (Equiv.prodCongr (Equiv.refl _) pairSide)

private def traceReads :
    (Σ r : Fin (traceRows input seed), Fin (eachRow input success seed (.inr (.inr r))).length) ≃ traceSlot input seed :=
  Equiv.sigmaCongrRight (fun _ => finCongr (List.length_ofFn))

private def physicalRowSlotNames :
    ((Σ v : PublicCheckerboardVertex input success seed, Fin (eachRow input success seed v).length) ⊕
      contourSlot input seed) ≃ PublicCheckerboardOrderedSlots input success seed :=
  let splits := (Equiv.sumSigmaDistrib (fun v => Fin (eachRow input success seed v).length)).trans
    (Equiv.sumCongr (Equiv.refl _)
      ((Equiv.sumSigmaDistrib (fun v => Fin (eachRow input success seed (.inr v)).length)).trans
        (Equiv.sumCongr (couponSlotEdge input success seed) (traceReads input success seed))))
  (Equiv.sumCongr splits (Equiv.refl _)).trans <|
    (Equiv.sumAssoc _ _ _).trans <|
      Equiv.sumCongr (Equiv.refl _) <|
        (Equiv.sumAssoc _ _ _).trans <|
          Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)

private def numberedRowSlotNames : ShapeCode.OrderedRowSlot (inner input success seed) (outer input success seed) ≃
    PublicCheckerboardOrderedSlots input success seed :=
  (Equiv.sumCongr
    (Equiv.sigmaCongr (vertexNumber input success seed).symm (fun _ => finCongr (List.length_map _)))
    (finCongr ((List.length_map _).trans List.length_ofFn))).trans (physicalRowSlotNames input success seed)

private def readPhysicalSlot :
    ((Σ v : PublicCheckerboardVertex input success seed, Fin (eachRow input success seed v).length) ⊕
      contourSlot input seed) → flag input success
  | .inl ⟨v,i⟩ => (eachRow input success seed v).get i
  | .inr i => publicCheckerboardCentreFlag input success (publicCheckerboardContourAt input success seed i)

attribute [local irreducible] publicCheckerboardSiteDarts checkerboardOriginalSiteRow MapCode.orbitPortList
attribute [local irreducible] publicExteriorRawShapeProgram

private theorem ofFn_at {A : Type} {n : ℕ} (f : Fin n → A) (i : Fin (List.ofFn f).length) :
    (List.ofFn f).get i = f (finCongr List.length_ofFn i) := by
  rw [List.get_eq_getElem,List.getElem_ofFn]
  rfl

private theorem map_at {A B : Type} (f : A → B) (w : List A) (i : Fin (w.map f).length) :
    (w.map f).get i = f (w.get (finCongr (List.length_map f) i)) := by
  rw [List.get_eq_getElem,List.getElem_map,List.get_eq_getElem]
  rfl

private theorem physicalSlot_read (s :
    ((Σ v : PublicCheckerboardVertex input success seed, Fin (eachRow input success seed v).length) ⊕
      contourSlot input seed)) :
    publicCheckerboardOrderedSlotsEquiv input success seed (physicalRowSlotNames input success seed s) =
      readPhysicalSlot input success seed s := by
  rcases s with ⟨(v | e | r),i⟩ | i
  · exact publicCheckerboardOrderedSlotsEquiv_site input success seed v i
  · change Fin 2 at i
    have piece : physicalRowSlotNames input success seed (.inl ⟨.inr (.inl e),i⟩) =
        .inr (.inl (e,pairSide i)) := rfl
    rw [piece,publicCheckerboardOrderedSlotsEquiv_coupon]
    fin_cases i <;> rfl
  · let j : Fin (faceLength input (trace input seed r)) := finCongr List.length_ofFn i
    have piece : physicalRowSlotNames input success seed (.inl ⟨.inr (.inr r),i⟩) =
        .inr (.inr (.inr ⟨r,j⟩)) := rfl
    rw [piece,publicCheckerboardOrderedSlotsEquiv_centre]
    change publicCheckerboardCentreFlag input success
        (publicCheckerboardContourAt input success (trace input seed r) j) =
      (centreWord input success (trace input seed r)).get i
    exact (ofFn_at _ i).symm
  · exact publicCheckerboardOrderedSlotsEquiv_centre input success seed (.inl i)

theorem numberedSlot_coverage :
    Function.Bijective (ShapeCode.orderedRowFlag (inner input success seed) (outer input success seed)) := by
  let chart := (numberedRowSlotNames input success seed).trans
    ((publicCheckerboardOrderedSlotsEquiv input success seed).trans (number input success seed))
  have same (s : ShapeCode.OrderedRowSlot (inner input success seed) (outer input success seed)) :
      chart s = ShapeCode.orderedRowFlag (inner input success seed) (outer input success seed) s := by
    rcases s with ⟨v,i⟩ | i
    · let vertex := (vertexNumber input success seed).symm v
      let port : Fin (eachRow input success seed vertex).length := finCongr (List.length_map _) i
      have read := congrArg (number input success seed)
        (physicalSlot_read input success seed (.inl ⟨vertex,port⟩))
      change _ = ((eachRow input success seed vertex).map (number input success seed)).get i
      exact read.trans (map_at (number input success seed) (eachRow input success seed vertex) i).symm
    · let port : contourSlot input seed := finCongr ((List.length_map _).trans List.length_ofFn) i
      have read := congrArg (number input success seed) (physicalSlot_read input success seed (.inr port))
      change _ = ((centreWord input success seed).map (number input success seed)).get i
      let localPort : Fin (centreWord input success seed).length := finCongr (List.length_map _) i
      have wordRead := ofFn_at (publicCheckerboardCentreFlag input success ∘ publicCheckerboardContourAt input success seed) localPort
      exact read.trans ((congrArg (number input success seed) wordRead.symm).trans
        (map_at (number input success seed) (centreWord input success seed) i).symm)
  exact (funext same) ▸ chart.bijective

abbrev planeMap := publicCheckerboardNumberedMap input success seed
abbrev planeWell := publicCheckerboardNumberedMap_wellFormed input success seed

/-- A well-formed dependent open shape with the physical site,
coupon and contour rows on the writer's exact flag carrier. -/
@[reducible]
def publicCheckerboardShape : ShapeCode :=
  @ShapeCode.ofOrderedRows (raw input seed).flag_count (proofVertexCount input seed)
    (inner input success seed) (outer input success seed)
    (numberedSlot_coverage input success seed) ((planeMap input success seed).pairingPermutation (planeWell input success seed))

/-- The physical checkerboard shape is well formed. -/
theorem publicCheckerboardShape_wellFormed : (publicCheckerboardShape input success seed).WellFormed :=
  ShapeCode.ofOrderedRows_wellFormed _ _ _ _ (planeWell input success seed).2.1 (planeWell input success seed).2.2

end SymPlGH.Record
