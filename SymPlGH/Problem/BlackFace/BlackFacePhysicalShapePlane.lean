module

public import SymPlGH.Problem.BlackFace.BlackFacePhysicalShapeEncoding

/-!
# The emitted open checkerboard shape is outer-plane

Its canonical rotation is the certified rotation of the closed
skeleton with the selected face centre as outer vertex. The raw
output and the encoded dependent shape are identical.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Diagram SymPlGH.Source SymPlGH.Source.Permutation SymPlGH.TwoSorted
open scoped Classical

variable (input : PlaneInput)
abbrev BlackFacePhysicalShapePlane.map := publicBlockFaceMap input
open BlackFacePhysicalShapePlane
variable (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (map input))).1 = true)
variable (seed : PublicBlackDart input)

abbrev BlackFacePhysicalShapePlane.shape := publicCheckerboardShape input success seed
abbrev BlackFacePhysicalShapePlane.valid := publicCheckerboardShape_wellFormed input success seed
abbrev geom := publicCheckerboardNumberedMap input success seed
private abbrev mapValid := publicCheckerboardNumberedMap_wellFormed input success seed
private abbrev number := publicCheckerboardRawFlag input success seed
private abbrev turn := publicCheckerboardRotation input success
private abbrev inner := publicCheckerboardNumberedPortRow input success seed
private abbrev outer := publicCheckerboardNumberedBoundaryRow input success seed

private theorem oldPlane : (map input).IsPlanar :=
  let graph := input.toOrdinaryInput
  graph.val.computedMap_isPlanar (Classical.choose graph.property) (Classical.choose_spec graph.property)

private abbrev oldWell := (oldPlane input).1
private abbrev oldFace := (map input).facePermutation (oldWell input)
private abbrev faceLength (s : PublicBlackDart input) := (MapCode.orbitPortList (oldFace input) s.val).length

attribute [local irreducible] publicExteriorRawShapeProgram publicCheckerboardSiteDarts MapCode.orbitPortList
attribute [local irreducible] publicCheckerboardRawFlag publicCheckerboardRotation

private theorem numbered_row_successor (word : List (PublicCheckerboardDart input success))
    (d : PublicCheckerboardDart input success) (member : d ∈ word) (unique : word.Nodup)
    (step : word.formPerm d = (turn input success).symm d) :
    ((geom input success seed).rotationPermutation (mapValid input success seed)).symm (number input success seed d) =
      (word.map (number input success seed)).formPerm (number input success seed d) := by
  have note := formPerm_map_apply_of_mem word (number input success seed)
    (unique.map (number input success seed).injective) d member
  exact (publicCheckerboardNumberedMap_inverse input success seed d).trans
    ((congrArg (number input success seed) step.symm).trans note.symm)

private theorem contourWord_nodup (s : PublicBlackDart input) :
    (publicCheckerboardCentreWord input success s).Nodup :=
  List.nodup_ofFn.mpr (publicCheckerboardContourAt_flag_injective input success s)

private theorem contour_successor (s : PublicBlackDart input) (i : Fin (faceLength input s)) :
    let word := publicCheckerboardCentreWord input success s
    let actual := publicCheckerboardCentreFlag input success (publicCheckerboardContourAt input success s i)
    word.formPerm actual = (turn input success).symm actual := by
  intro word actual
  let rawSource := publicExteriorRawShapeProgram.run (input.toOrdinaryInput,s.val.val)
  let origin := publicCheckerboardCentreFlag input success s
  let visited := (((turn input success).symm)^[i.val]) origin
  have typed := publicCheckerboardRawContourAt_number input success s i
  have byTour := publicExteriorRaw_boundaryFlag_at input success s i
  have flagRead : actual = visited := by
    apply (publicCheckerboardRawFlag input success s).injective
    apply Fin.ext
    exact Option.some.inj (typed.symm.trans byTour)
  have printed := publicExteriorRaw_boundaryRotation_at input success s i
  have value : rawSource.boundaryFlag =
      word.map (fun d => (number input success s d).val) := publicExteriorRaw_contourAgreement input success s s
  have planar :
      rawSource.boundaryFlag.formPerm (number input success s actual).val =
        (number input success s ((turn input success).symm actual)).val :=
    (congrArg (fun d => rawSource.boundaryFlag.formPerm (number input success s d).val) flagRead).trans
      (printed.trans (congrArg (fun d => (number input success s ((turn input success).symm d)).val) flagRead.symm))
  let count := number input success s
  let label (d : PublicCheckerboardDart input success) := (count d).val
  have unique := (contourWord_nodup input success s).map (Fin.val_injective.comp count.injective)
  have member : actual ∈ word := List.mem_ofFn.mpr ⟨i,rfl⟩
  have eq := formPerm_map_apply_of_mem word label unique actual member
  have names := (congrArg (fun row : List ℕ => row.formPerm (label actual)) value).symm.trans planar
  exact (Fin.val_injective.comp count.injective) (eq.symm.trans names)

private theorem get_mappedEntry {A B : Type} (f : A → B) (w : List A) (i : Fin (w.map f).length) :
    (w.map f).get i = f (w.get (finCongr (List.length_map f) i)) := by
  rw [List.get_eq_getElem,List.getElem_map,List.get_eq_getElem]
  rfl

private theorem get_mappedPosition {A B : Type} {n : ℕ} (f : A → B) (w : Fin n → A)
    (i : Fin ((List.ofFn w).map f).length) :
    ((List.ofFn w).map f).get i = f (w (finCongr ((List.length_map f).trans List.length_ofFn) i)) := by
  rw [get_mappedEntry,List.get_ofFn]
  rfl

private theorem transport_check {A : Type} [DecidableEq A]
    (rotate : A → A) (word : List A) (d e : A) (same : d = e)
    (succ : rotate e = word.formPerm e) : rotate d = word.formPerm d :=
  (congrArg rotate same).trans (succ.trans (congrArg word.formPerm same.symm))

private def ReadsRowSuccessor {A : Type} [DecidableEq A] (rotate : A → A) (word : List A) : Prop :=
  ∀ i : Fin word.length, rotate (word.get i) = word.formPerm (word.get i)

private theorem contourRow_inverse (s : PublicBlackDart input) :
    ReadsRowSuccessor ((geom input success seed).rotationPermutation (mapValid input success seed)).symm
      ((publicCheckerboardCentreWord input success s).map (number input success seed)) := by
  intro i
  let word := (publicCheckerboardCentreWord input success s).map (number input success seed)
  have len : word.length = faceLength input s :=
    (List.length_map _).trans List.length_ofFn
  let j : Fin (faceLength input s) := finCongr len i
  let read := publicCheckerboardCentreFlag input success (publicCheckerboardContourAt input success s j)
  have same : word.get i = number input success seed read :=
    get_mappedPosition (number input success seed)
      (publicCheckerboardCentreFlag input success ∘ publicCheckerboardContourAt input success s) i
  have listed : read ∈ publicCheckerboardCentreWord input success s := List.mem_ofFn.mpr ⟨j,rfl⟩
  have successor := numbered_row_successor input success seed _ read listed (contourWord_nodup input success s)
    (contour_successor input success s j)
  exact transport_check ((geom input success seed).rotationPermutation (mapValid input success seed)).symm
    word _ _ same successor

private theorem siteRow_inverse (site : PublicExteriorSite input) :
    ReadsRowSuccessor ((geom input success seed).rotationPermutation (mapValid input success seed)).symm
      ((publicCheckerboardSiteDarts input success site).map (number input success seed)) := by
  intro i
  let localWord := publicCheckerboardSiteDarts input success site
  let word := localWord.map (number input success seed)
  let j : Fin localWord.length := finCongr (List.length_map _) i
  let d := localWord.get j
  have printed : word.get i = number input success seed d :=
    get_mappedEntry (number input success seed) localWord i
  have successor := numbered_row_successor input success seed localWord d (List.get_mem _ j)
    (publicCheckerboardSiteDarts_nodup input success site)
    (public_checkerboard_site_inverse input success site d (List.get_mem _ j)).symm
  exact transport_check ((geom input success seed).rotationPermutation (mapValid input success seed)).symm
    word _ _ printed successor

private theorem reads_twoRow {A : Type} [DecidableEq A] (rotate : A → A) (a b : A)
    (first : rotate a = b) (second : rotate b = a) : ReadsRowSuccessor rotate [a,b] := by
  intro i
  change Fin 2 at i
  fin_cases i
  · exact first.trans (Equiv.swap_apply_left a b).symm
  · exact second.trans (Equiv.swap_apply_right a b).symm

private theorem couponRow_inverse (edge : PublicNegativeEdge input success) :
    ReadsRowSuccessor ((geom input success seed).rotationPermutation (mapValid input success seed)).symm
      ([.inr (publicRetainedArm input success edge true),.inr (publicRetainedArm input success edge false)].map
        (number input success seed)) := by
  have atEdge (left : Bool) :
      (turn input success).symm (.inr (publicRetainedArm input success edge left)) =
        .inr (publicRetainedArm input success edge (!left)) := by
    apply (Equiv.symm_apply_eq (turn input success)).mpr
    rw [publicCheckerboardRotation_coupon,Bool.not_not]
  let first := number input success seed (.inr (publicRetainedArm input success edge true))
  let second := number input success seed (.inr (publicRetainedArm input success edge false))
  have firstTurn := (publicCheckerboardNumberedMap_inverse input success seed
    (.inr (publicRetainedArm input success edge true))).trans (congrArg (number input success seed) (atEdge true))
  have secondTurn := (publicCheckerboardNumberedMap_inverse input success seed
    (.inr (publicRetainedArm input success edge false))).trans (congrArg (number input success seed) (atEdge false))
  exact reads_twoRow ((geom input success seed).rotationPermutation (mapValid input success seed)).symm
    first second firstTurn secondTurn

private theorem rowProperty_fromBands {S E F A : Type} (word : S ⊕ (E ⊕ F) → List A)
    (property : List A → Prop)
    (sites : ∀ v, property (word (.inl v)))
    (coupons : ∀ e, property (word (.inr (.inl e))))
    (contours : ∀ r, property (word (.inr (.inr r))))
    (v : S ⊕ (E ⊕ F)) : property (word v) := by
  rcases v with site | edge | row
  · exact sites site
  · exact coupons edge
  · exact contours row

private theorem physicalPortRow_inverse (v : PublicCheckerboardVertex input success seed) :
    ReadsRowSuccessor ((geom input success seed).rotationPermutation (mapValid input success seed)).symm
      ((publicCheckerboardPhysicalPortRow input success seed v).map (number input success seed)) := by
  let property (word : List (PublicCheckerboardDart input success)) :=
    ReadsRowSuccessor ((geom input success seed).rotationPermutation (mapValid input success seed)).symm
      (word.map (number input success seed))
  exact rowProperty_fromBands (publicCheckerboardPhysicalPortRow input success seed) property
    (siteRow_inverse input success seed) (couponRow_inverse input success seed)
    (fun i => contourRow_inverse input success seed (publicCheckerboardUnopenedSeed input seed i)) v

/-- The canonical boundary-closed map of the assembled dependent
shape is exactly the numbered plane skeleton. -/
theorem publicCheckerboardShape_canonicalMap :
    canonicalMap (shape input success seed) (valid input success seed) = geom input success seed := by
  have rotate : canonicalRotation (shape input success seed) (valid input success seed) =
      (geom input success seed).rotationPermutation (mapValid input success seed) := by
    apply ShapeCode.ofOrderedRows_canonicalRotation
    · intro v i
      exact physicalPortRow_inverse input success seed ((publicCheckerboardVertexIndex input success seed).symm v) i
    · exact contourRow_inverse input success seed seed
  unfold canonicalMap canonicalEmbeddedShapeCode EmbeddedShapeCode.toMapCode
  rw [rotate]
  rfl

end SymPlGH.Record
