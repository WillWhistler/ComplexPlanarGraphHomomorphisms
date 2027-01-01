module

public import SymPlGH.Problem.BlackFace.BlackFaceRawContourRotation
public import SymPlGH.Problem.BlackFace.BlackFacePhysicalSiteOwner

/-!
# Coverage of the emitted boundary and trace flags

Every physical centre flag has one old black corner. The selected
contour and the unopened rows account for those corners using the
original face orbit partition.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Source.Permutation SymPlGH.Diagram
open SymPlGH.TwoSorted SymPlGH.Algorithm.Pfaffian
open scoped Classical

variable (input : PlaneInput)
abbrev map_blackFacePhysicalContourCoverage := publicBlockFaceMap input
variable (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (map_blackFacePhysicalContourCoverage input))).1 = true)

theorem BlackFacePhysicalContourCoverage.oldPlane : (map_blackFacePhysicalContourCoverage input).IsPlanar :=
  let graph := input.toOrdinaryInput
  graph.val.computedMap_isPlanar (Classical.choose graph.property) (Classical.choose_spec graph.property)
open BlackFacePhysicalContourCoverage

abbrev BlackFacePhysicalContourCoverage.well := (oldPlane input).1
abbrev BlackFacePhysicalContourCoverage.face := (map_blackFacePhysicalContourCoverage input).facePermutation (well input)
abbrev originalTour (seed : PublicBlackDart input) := MapCode.orbitPortList (face input) seed.val
abbrev otherRoots (seed : PublicBlackDart input) := otherBlackFaceRoots (map_blackFacePhysicalContourCoverage input) (well input) seed.val

attribute [local irreducible] MapCode.orbitPortList

include success in
theorem contourAt_isBlack (seed : PublicBlackDart input) (i : Fin (originalTour input seed).length) :
    computedCheckerboardBit (map_blackFacePhysicalContourCoverage input) ((originalTour input seed).get i) = true := by
  let d := (originalTour input seed).get i
  have onFace := (MapCode.mem_orbitPortList_iff_sameCycle (face input) seed.val d).mp (List.get_mem _ i)
  exact (computedCheckerboardBit_of_sameFace (map_blackFacePhysicalContourCoverage input) (well input) success onFace).symm.trans seed.property

/-- The old black corner in a literal numbered contour position. -/
def publicCheckerboardContourAt (seed : PublicBlackDart input) (i : Fin (originalTour input seed).length) :
    PublicBlackDart input :=
  ⟨(originalTour input seed).get i,contourAt_isBlack input success seed i⟩

theorem contourAt_injective (seed : PublicBlackDart input) :
    Function.Injective (publicCheckerboardContourAt input success seed) := by
  intro a b same
  have read : (originalTour input seed).get a = (originalTour input seed).get b := congrArg Subtype.val same
  exact (MapCode.orbitPortList_nodup (face input) seed.val).get_inj_iff.mp read

private theorem contourAt_exists (seed : PublicBlackDart input) (d : PublicBlackDart input)
    (member : d.val ∈ originalTour input seed) :
    ∃ i, publicCheckerboardContourAt input success seed i = d := by
  obtain ⟨i,inside,read⟩ := List.mem_iff_getElem.mp member
  exact ⟨⟨i,inside⟩,Subtype.ext read⟩

/-- Each original black dart occurs on the selected contour or
on one of the other original contours. -/
theorem publicCheckerboardContourAt_covers (seed d : PublicBlackDart input) :
    (∃ i, publicCheckerboardContourAt input success seed i = d) ∨
      ∃ row : Fin (otherRoots input seed).length, ∃ i,
        publicCheckerboardContourAt input success (publicCheckerboardUnopenedSeed input seed row) i = d := by
  have covered := (mem_exteriorContourDarts (map_blackFacePhysicalContourCoverage input) (well input) seed.val success seed.property d.val).mpr d.property
  change d.val ∈ originalTour input seed ++ ((otherRoots input seed).flatMap (MapCode.orbitPortList (face input))) at covered
  rcases List.mem_append.mp covered with chosen | unopened
  · exact Or.inl (contourAt_exists input success seed d chosen)
  · obtain ⟨root,listed,path⟩ := List.mem_flatMap.mp unopened
    obtain ⟨i,inside,exactRoot⟩ := List.mem_iff_getElem.mp listed
    let row : Fin (otherRoots input seed).length := ⟨i,inside⟩
    have on_row : d.val ∈ originalTour input (publicCheckerboardUnopenedSeed input seed row) := by
      change d.val ∈ MapCode.orbitPortList (face input) ((otherRoots input seed).get row)
      have equal : (otherRoots input seed).get row = root := exactRoot
      rw [equal]
      exact path
    obtain ⟨port,arrives⟩ := contourAt_exists input success (publicCheckerboardUnopenedSeed input seed row) d on_row
    exact Or.inr ⟨row,port,arrives⟩

/-- Positions inside one contour name distinct physical centre
flags, including when the contour revisits an old site. -/
theorem publicCheckerboardContourAt_flag_injective (seed : PublicBlackDart input) :
    Function.Injective (publicCheckerboardCentreFlag input success ∘ publicCheckerboardContourAt input success seed) := by
  intro a b same
  apply contourAt_injective input success seed
  have label := congrArg (publicCheckerboardDartOrigin input success) same
  exact Subtype.ext label

theorem contour_face (seed : PublicBlackDart input) (i : Fin (originalTour input seed).length) :
    (face input).SameCycle seed.val (publicCheckerboardContourAt input success seed i).val :=
  (MapCode.mem_orbitPortList_iff_sameCycle (face input) seed.val _).mp (List.get_mem _ i)

theorem root_facts (seed : PublicBlackDart input) (r : Fin (otherRoots input seed).length) :
    let d := (publicCheckerboardUnopenedSeed input seed r).val
    d = permutationOrbitId (face input) d ∧ d ≠ permutationOrbitId (face input) seed.val := by
  intro d
  have listed : d ∈ otherRoots input seed := List.get_mem _ r
  change d ∈ otherBlackFaceRoots (map_blackFacePhysicalContourCoverage input) (well input) seed.val at listed
  simp only [otherBlackFaceRoots,List.mem_filter,mem_canonicalOrbitSeeds,Bool.and_eq_true,
    decide_eq_true_eq] at listed
  exact ⟨listed.1,listed.2.2⟩

/-- Ordered flag positions of the selected contour and all
unopened trace rows. -/
abbrev PublicCheckerboardContourSlot (seed : PublicBlackDart input) :=
  Fin (originalTour input seed).length ⊕
    Σ r : Fin (otherRoots input seed).length,
      Fin (originalTour input (publicCheckerboardUnopenedSeed input seed r)).length

def contourSlotDart (seed : PublicBlackDart input) :
    PublicCheckerboardContourSlot input seed → PublicBlackDart input
  | .inl i => publicCheckerboardContourAt input success seed i
  | .inr ⟨r,i⟩ => publicCheckerboardContourAt input success (publicCheckerboardUnopenedSeed input seed r) i

theorem selectedUnopened_disjoint (seed : PublicBlackDart input) (i : Fin (originalTour input seed).length)
    (r : Fin (otherRoots input seed).length) (j : Fin (originalTour input (publicCheckerboardUnopenedSeed input seed r)).length) :
    publicCheckerboardContourAt input success seed i ≠
      publicCheckerboardContourAt input success (publicCheckerboardUnopenedSeed input seed r) j := by
  intro equal
  let d := (publicCheckerboardUnopenedSeed input seed r).val
  have first := contour_face input success seed i
  have second := contour_face input success (publicCheckerboardUnopenedSeed input seed r) j
  rw [equal] at first
  have keys := (permutationOrbitId_eq_iff_sameCycle (face input) _ _).mpr (second.trans first.symm)
  exact (root_facts input seed r).2 ((root_facts input seed r).1.trans keys)

/-- Every centre corner appears in exactly one physical port
slot across the entire selected and unopened contour family. -/
def publicCheckerboardContourSlots (seed : PublicBlackDart input) :
    PublicCheckerboardContourSlot input seed ≃ PublicBlackDart input := by
  apply Equiv.ofBijective (contourSlotDart input success seed)
  constructor
  · rintro (i | ⟨r,i⟩) (j | ⟨s,j⟩) equal
    · exact congrArg Sum.inl (contourAt_injective input success seed equal)
    · exact (selectedUnopened_disjoint input success seed i s j equal).elim
    · exact (selectedUnopened_disjoint input success seed j r i equal.symm).elim
    · let a := publicCheckerboardUnopenedSeed input seed r
      let b := publicCheckerboardUnopenedSeed input seed s
      change publicCheckerboardContourAt input success a i = publicCheckerboardContourAt input success b j at equal
      have first := contour_face input success a i
      have second := contour_face input success b j
      rw [equal] at first
      have keys := (permutationOrbitId_eq_iff_sameCycle (face input) a.val b.val).mpr (first.trans second.symm)
      have roots : a.val = b.val :=
        (root_facts input seed r).1.trans (keys.trans (root_facts input seed s).1.symm)
      have differentRoots : (otherRoots input seed).Nodup :=
        (canonicalOrbitSeeds_nodup _).filter _
      have same : r = s := differentRoots.get_inj_iff.mp roots
      subst s
      exact congrArg (fun p => Sum.inr (⟨r,p⟩ : (Σ r : Fin (otherRoots input seed).length,
        Fin (originalTour input (publicCheckerboardUnopenedSeed input seed r)).length)))
        (contourAt_injective input success a equal)
  · intro d
    rcases publicCheckerboardContourAt_covers input success seed d with ⟨i,read⟩ | ⟨r,i,read⟩
    · exact ⟨.inl i,read⟩
    · exact ⟨.inr ⟨r,i⟩,read⟩

abbrev BlackFacePhysicalContourCoverage.raw (seed : PublicBlackDart input) :=
  publicExteriorRawShapeProgram.run (input.toOrdinaryInput,seed.val.val)

attribute [local irreducible] publicExteriorRawShapeProgram

/-- A retained black corner's actual chosen or unopened slot has
the number of its centre flag. -/
theorem publicCheckerboardRawContourAt_number (seed : PublicBlackDart input)
    (i : Fin (originalTour input seed).length) :
    (raw input seed).boundaryFlag[i.val]? =
      some (publicCheckerboardRawFlag input success seed
        (publicCheckerboardCentreFlag input success (publicCheckerboardContourAt input success seed i))).val := by
  have written := congrArg (fun row : List ℕ => row[i.val]?) (publicExteriorRaw_contourFlagRow input seed.val)
  have read := publicCheckerboardCentreFlag_number input success (publicCheckerboardContourAt input success seed i)
  refine written.trans ?_
  rw [List.getElem?_map,List.getElem?_eq_getElem i.isLt,Option.map_some]
  exact congrArg some read.symm

end SymPlGH.Record
