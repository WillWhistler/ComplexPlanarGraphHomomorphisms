module

public import SymPlGH.Problem.BlackFace.BlackFaceExteriorContours
public import SymPlGH.Problem.BlackFace.BlackFaceBlackDarts

/-!
# Coverage of the original black face walks

The selected walk and the unopened contours partition the black
darts. In a public bipartite input this gives exactly one face
leaf per original edge occurrence.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Algorithm.Pfaffian SymPlGH.TwoSorted

variable (map : MapCode) (well : map.WellFormed)
variable (start : Fin map.dartCount)
variable (success : (numberedCheckerboardProgram.run (numericCheckerboardTables map)).1 = true)

abbrev BlackFaceExteriorContourCoverage.face := map.facePermutation well
open BlackFaceExteriorContourCoverage
private abbrev root := permutationOrbitId (face map well)

/-- One black occurrence word starts at the selected dart, then
continues with every remaining black face in canonical root order. -/
def exteriorContourDarts : List (Fin map.dartCount) :=
  MapCode.orbitPortList (face map well) start ++
    (otherBlackFaceRoots map well start).flatMap (MapCode.orbitPortList (face map well))

private theorem mem_otherBlackFaceRoots (d : Fin map.dartCount) :
    d ∈ otherBlackFaceRoots map well start ↔
      d = root map well d ∧ (computedCheckerboardBit map d = true ∧ d ≠ root map well start) := by
  simp only [otherBlackFaceRoots,List.mem_filter,mem_canonicalOrbitSeeds,Bool.and_eq_true,decide_eq_true_eq]

include success in
/-- Exactly the physical black dart addresses occur in the
concatenated word. -/
theorem mem_exteriorContourDarts (startBlack : computedCheckerboardBit map start = true)
    (d : Fin map.dartCount) :
    d ∈ exteriorContourDarts map well start ↔ computedCheckerboardBit map d = true := by
  simp only [exteriorContourDarts,List.mem_append,List.mem_flatMap,MapCode.mem_orbitPortList_iff_sameCycle]
  constructor
  · rintro (same | ⟨f,hf,same⟩)
    · exact (computedCheckerboardBit_of_sameFace map well success same).symm.trans startBlack
    · have black := ((mem_otherBlackFaceRoots map well start f).mp hf).2.1
      exact (computedCheckerboardBit_of_sameFace map well success same).symm.trans black
  · intro black
    by_cases same : (face map well).SameCycle start d
    · exact Or.inl same
    · let r := root map well d
      have orbit : (face map well).SameCycle r d := (permutationOrbitId_sameCycle _ d).symm
      have distinct : r ≠ root map well start := by
        intro sameRoot
        exact same ((permutationOrbitId_eq_iff_sameCycle _ start d).mp sameRoot.symm)
      have keep : r ∈ otherBlackFaceRoots map well start :=
        (mem_otherBlackFaceRoots map well start r).mpr
          ⟨(permutationOrbitId_idempotent _ d).symm,
            (computedCheckerboardBit_of_sameFace map well success orbit).trans black,distinct⟩
      exact Or.inr ⟨r,keep,orbit⟩

/-- Separate physical faces give disjoint dart words. Thus each
original black dart has exactly one occurrence address. -/
theorem exteriorContourDarts_nodup : (exteriorContourDarts map well start).Nodup := by
  let walk := MapCode.orbitPortList (face map well)
  let others := otherBlackFaceRoots map well start
  have disjoint (d e : Fin map.dartCount) (sep : ¬ (face map well).SameCycle d e) :
      List.Disjoint (walk d) (walk e) := by
    apply List.disjoint_left.mpr
    intro x hd he
    exact sep (((MapCode.mem_orbitPortList_iff_sameCycle _ _ _).mp hd).trans
      ((MapCode.mem_orbitPortList_iff_sameCycle _ _ _).mp he).symm)
  change (walk start ++ others.flatMap walk).Nodup
  apply List.nodup_append.mpr
  refine ⟨MapCode.orbitPortList_nodup _ _,?_,?_⟩
  · apply List.nodup_flatMap.mpr
    refine ⟨fun _ _ => MapCode.orbitPortList_nodup _ _,?_⟩
    have distinct : others.Pairwise (· ≠ ·) :=
      (canonicalOrbitSeeds_nodup _).filter _
    apply distinct.imp_of_mem
    intro d e hd he different
    apply disjoint d e
    intro same
    have keys := (permutationOrbitId_eq_iff_sameCycle _ d e).mpr same
    exact different (((mem_otherBlackFaceRoots map well start d).mp hd).1.trans
      (keys.trans ((mem_otherBlackFaceRoots map well start e).mp he).1.symm))
  · intro d hd e he eq
    subst e
    obtain ⟨other,hother,member⟩ := List.mem_flatMap.mp he
    refine List.disjoint_left.mp (disjoint start other ?_) hd member
    intro same
    have key := (permutationOrbitId_eq_iff_sameCycle _ start other).mpr same
    obtain ⟨fixed,_,different⟩ := (mem_otherBlackFaceRoots map well start other).mp hother
    exact different (fixed.trans key.symm)

/-- Positions of the physical contour word are exactly the
black darts, before any comparison with a public edge code. -/
def exteriorContourPositions (startBlack : computedCheckerboardBit map start = true) :
    Fin (exteriorContourDarts map well start).length ≃
      {d : Fin map.dartCount // computedCheckerboardBit map d = true} := by
  let word := exteriorContourDarts map well start
  let atPosition : Fin word.length → {d : Fin map.dartCount // computedCheckerboardBit map d = true} :=
    fun i => ⟨word.get i,(mem_exteriorContourDarts map well start success startBlack _).mp (List.get_mem word i)⟩
  exact Equiv.ofBijective atPosition ⟨by
    intro i j equal
    exact (exteriorContourDarts_nodup map well start).get_inj_iff.mp (congrArg Subtype.val equal),by
    intro d
    have h := (mem_exteriorContourDarts map well start success startBlack _).mpr d.property
    obtain ⟨i,inside,equal⟩ := List.mem_iff_getElem.mp h
    exact ⟨⟨i,inside⟩,Subtype.ext equal⟩⟩

/-- One emitted physical face-leaf wire per original bipartite
edge occurrence, including parallel edges. -/
theorem publicExteriorContourDarts_length (input : PlaneInput)
    (well : (publicBlockFaceMap input).WellFormed)
    (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (publicBlockFaceMap input))).1 = true)
    (start : Fin (publicBlockFaceMap input).dartCount)
    (black : computedCheckerboardBit (publicBlockFaceMap input) start = true) :
    (exteriorContourDarts (publicBlockFaceMap input) well start).length = input.val.edges.length := by
  let map := publicBlockFaceMap input
  let positions := exteriorContourPositions map well start success black
  let edges := publicBlackDartEquiv input success
  have card := Fintype.card_congr (positions.trans edges)
  simpa only [Fintype.card_fin] using card

end SymPlGH.Record
