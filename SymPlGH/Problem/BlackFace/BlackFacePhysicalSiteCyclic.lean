module

public import SymPlGH.Problem.BlackFace.BlackFaceRawPhysicalReads
public import SymPlGH.Problem.BlackFace.BlackFacePublicSitePermutation
public import SymPlGH.Source.Map.MapFaceSpokeSiteWord
public import SymPlGH.Source.Permutation.PermutationSelectedCyclicRow
public import SymPlGH.Source.Permutation.PermutationFormPermMappedWord

/-!
# The printed site order is the geometric rotation

The old inverse site row gets a spoke-side flag immediately
after each black corner. Filtering its positive original flags
reads the exact first-return cycle. Subdivision keeps that cycle,
and the printed row numbers the very same flags.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.TwoSorted SymPlGH.Diagram
open scoped Classical

variable (input : PlaneInput)
abbrev BlackFacePhysicalSiteCyclic.map := publicBlockFaceMap input
open BlackFacePhysicalSiteCyclic
private abbrev colour := computedCheckerboardBit (map input)
variable (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (map input))).1 = true)

private abbrev signed := publicSpokeNegative input success
private abbrev keep := faceSpokeRetained (colour input) (signed input success)
private abbrev old := PublicRetainedSpokeDart input success
abbrev BlackFacePhysicalSiteCyclic.final := PublicCheckerboardDart input success
abbrev BlackFacePhysicalSiteCyclic.rows := publicCheckerboardSiteDarts input success

private def forgetCoupon : final input success → old input success
  | .inl d => d
  | .inr d => d.val

private def expandedLabel (d : final input success) : FaceSpokeDart (colour input) :=
  (forgetCoupon input success d).val

private theorem retained_site_block (d : Fin (map input).dartCount) :
    (publicCheckerboardSiteAt input success d).map (expandedLabel input success) =
      (faceSpokeSiteBlock (colour input) d).filter
        (fun f => decide (f ∈ keep input success)) := by
  have arm : (Sum.inl d : FaceSpokeDart (colour input)) ∈ keep input success ↔ signed input success d = true :=
    mem_faceSpokeRetained_old (colour input) _ d
  by_cases negative : signed input success d = true
  · have keepArm := arm.mpr negative
    by_cases black : colour input d = true
    · have keepSpoke := mem_faceSpokeRetained_spoke (colour input)
        (signed input success) ⟨d,black⟩ false
      simp only [publicCheckerboardSiteAt,dite_eq_left negative,dite_eq_left black,faceSpokeSiteBlock,
        List.singleton_append,List.filter_cons,keepArm,keepSpoke,decide_true,ite_true,List.filter_nil]
      rfl
    · simp only [publicCheckerboardSiteAt,dite_eq_left negative,dite_eq_right black,faceSpokeSiteBlock,
        List.append_nil,List.filter_cons,keepArm,decide_true,ite_true,List.filter_nil]
      rfl
  · have eraseArm : (decide ((Sum.inl d : FaceSpokeDart (colour input)) ∈ keep input success) = true) = False :=
      propext ⟨fun chosen => negative (arm.mp (decide_eq_true_eq.mp chosen)),False.elim⟩
    by_cases black : colour input d = true
    · have keepSpoke := mem_faceSpokeRetained_spoke (colour input)
        (signed input success) ⟨d,black⟩ false
      simp only [publicCheckerboardSiteAt,dite_eq_right negative,dite_eq_left black,faceSpokeSiteBlock,
        List.nil_append,List.filter_cons,eraseArm,keepSpoke,decide_true,ite_false,ite_true,List.filter_nil]
      rfl
    · simp only [publicCheckerboardSiteAt,dite_eq_right negative,dite_eq_right black,faceSpokeSiteBlock,
        List.nil_append,List.filter_cons,eraseArm,ite_false,List.filter_nil]
      rfl

private theorem expanded_site_row (v : PublicExteriorSite input) :
    (rows input success v).map (expandedLabel input success) =
      ((checkerboardOriginalSiteRow input v).flatMap (faceSpokeSiteBlock (colour input))).filter
        (fun f => decide (f ∈ keep input success)) := by
  change ((checkerboardOriginalSiteRow input v).flatMap (publicCheckerboardSiteAt input success)).map
    (expandedLabel input success) = _
  rw [List.map_flatMap,List.filter_flatMap]
  exact List.flatMap_congr (fun d _ => retained_site_block input success d)

private theorem ofSiteRow_isOld (v : PublicExteriorSite input) (d : final input success)
    (listed : d ∈ rows input success v) : ∃ f, d = .inl f := by
  obtain ⟨corner,_,localMem⟩ := List.mem_flatMap.mp listed
  unfold publicCheckerboardSiteAt at localMem
  rcases List.mem_append.mp localMem with arm | spoke
  · split at arm
    · obtain rfl := List.mem_singleton.mp arm
      exact ⟨_,rfl⟩
    · cases arm
  · split at spoke
    · obtain rfl := List.mem_singleton.mp spoke
      exact ⟨_,rfl⟩
    · cases spoke

private theorem oldPlane : (map input).IsPlanar :=
  let graph := input.toOrdinaryInput
  graph.val.computedMap_isPlanar (Classical.choose graph.property) (Classical.choose_spec graph.property)

private abbrev well := (oldPlane input).1
private abbrev face := (map input).facePermutation (well input)
private abbrev pair := (map input).pairingPermutation (well input)
private abbrev rotate := (map input).rotationPermutation (well input)

private theorem constant_face (m : MapCode) (wf : m.WellFormed)
    (ok : (numberedCheckerboardProgram.run (numericCheckerboardTables m)).1 = true) :
    ∀ d : Fin m.dartCount, computedCheckerboardBit m (m.facePermutation wf d) = computedCheckerboardBit m d :=
  (computedCheckerboardBit_sound m ok).1

private abbrev expandedRotation := faceSpokeRotation (colour input) (face input)
  (constant_face (map input) (well input) success) (pair input)

attribute [local irreducible] publicSiteDartRow checkerboardOriginalSiteRow

private theorem expandedSiteRow_ordered (v : PublicExteriorSite input)
    (f : FaceSpokeDart (colour input))
    (listed : f ∈ (checkerboardOriginalSiteRow input v).flatMap (faceSpokeSiteBlock (colour input))) :
    (expandedRotation input success).symm f =
      ((checkerboardOriginalSiteRow input v).flatMap (faceSpokeSiteBlock (colour input))).formPerm f := by
  let row := checkerboardOriginalSiteRow input v
  have order (d : Fin (map input).dartCount) (hd : d ∈ row) : (rotate input).symm d = row.formPerm d := by
    dsimp only [row]
    unfold row checkerboardOriginalSiteRow at hd
    unfold checkerboardOriginalSiteRow
    exact (publicSiteDartRow_formPerm input.toOrdinaryInput (finSumFinEquiv v) (well input) d
      ((mem_publicSiteDartRow input.toOrdinaryInput (finSumFinEquiv v) d).mp hd)).symm
  have distinct : row.Nodup := checkerboardOriginalSiteRow_nodup input v
  have involutive : Function.Involutive (pair input) := (well input).2.1
  have compose : face input = (pair input).trans (rotate input) := rfl
  exact @faceSpokeSiteWord_symm (Fin (map input).dartCount) _
    (colour input) (face input) (constant_face (map input) (well input) success)
    (pair input) (rotate input) involutive compose row distinct order f listed

/-- Following the actual printed left or right row is one step
of the inverse planar rotation at every retained site flag. -/
theorem public_checkerboard_site_inverse (v : PublicExteriorSite input) (d : final input success)
    (listed : d ∈ rows input success v) :
    (publicCheckerboardRotation input success).symm d = (rows input success v).formPerm d := by
  obtain ⟨first,rfl⟩ := ofSiteRow_isOld input success v d listed
  let word := rows input success v
  let before := (checkerboardOriginalSiteRow input v).flatMap (faceSpokeSiteBlock (colour input))
  let after := before.filter (fun f => decide (f ∈ keep input success))
  have projected : word.map (expandedLabel input success) = after := expanded_site_row input success v
  have unique : before.Nodup := faceSpokeSiteWord_nodup (colour input) _
    (checkerboardOriginalSiteRow_nodup input v)
  have survives : first.val ∈ after := by
    rw [← projected]
    exact List.mem_map.mpr ⟨Sum.inl first,listed,rfl⟩
  have rotates := selectedReturn_symm_fromWord (expandedRotation input success) (· ∈ keep input success)
    before unique (expandedSiteRow_ordered input success v) first (List.mem_filter.mp survives).1
  have distinctMapped : (word.map (expandedLabel input success)).Nodup :=
    (congrArg List.Nodup projected).mpr (unique.filter _)
  have read := formPerm_map_apply_of_mem word (expandedLabel input success)
    distinctMapped (.inl first) listed
  have readAfter := (congrArg (fun x : List (FaceSpokeDart (colour input)) => x.formPerm first.val)
    projected).symm.trans read
  have successor : word.formPerm (.inl first) ∈ word := List.formPerm_apply_mem_of_mem listed
  obtain ⟨next,atNext⟩ := ofSiteRow_isOld input success v _ successor
  change (Sum.inl ((publicRetainedSpokeRotation input success).symm first) : final input success) = _
  rw [atNext]
  apply congrArg Sum.inl
  apply Subtype.ext
  change ((selectedReturn (expandedRotation input success) (· ∈ keep input success)).symm first).val = next.val
  exact rotates.trans (readAfter.trans (congrArg (expandedLabel input success) atNext))

end SymPlGH.Record
