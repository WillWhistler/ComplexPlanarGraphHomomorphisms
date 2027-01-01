module

public import SymPlGH.Problem.BlackFace.BlackFaceCheckerboardDartRows
public import SymPlGH.Source.Numeric.NumericMapVertexRepresentativesProgram
public import SymPlGH.Source.Map.MapCanonicalOrbitRows
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.Finite

/-!
# The chosen contour and the other black face walks

The chosen walk keeps its stated first dart. Every other black walk
starts at its least original dart. The machine reads all these walks
from the original face successor table, with no quotient of
parallel edges or repeated vertex visits.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Algorithm.Pfaffian SymPlGH.Complexity.Structured

abbrev N_blackFaceExteriorContours := natBitEncoding
abbrev B_blackFaceExteriorContours := boolBitEncoding
abbrev Row_blackFaceExteriorContours := listBitEncoding N_blackFaceExteriorContours
abbrev Rows_blackFaceExteriorContours := listBitEncoding Row_blackFaceExteriorContours
abbrev BlackFaceExteriorContours.Bits := listBitEncoding B_blackFaceExteriorContours
open BlackFaceExteriorContours
abbrev BlackFaceExteriorContours.Source := prodBitEncoding checkerboardMapBits N_blackFaceExteriorContours

private def retainedBlackRoot (bits : List Bool) (selected root : ℕ) : List ℕ :=
  if bits[root]?.getD false && decide (root ≠ selected) then [root] else []

def retainedBlackRootProgram :
    Program ((List Bool × ℕ) × ℕ) (List ℕ) (prodBitEncoding (prodBitEncoding Bits N_blackFaceExteriorContours) N_blackFaceExteriorContours) Row_blackFaceExteriorContours := by
  let I := prodBitEncoding (prodBitEncoding Bits N_blackFaceExteriorContours) N_blackFaceExteriorContours
  let data := projectFirst (prodBitEncoding Bits N_blackFaceExteriorContours) N_blackFaceExteriorContours
  let root := projectSecond (prodBitEncoding Bits N_blackFaceExteriorContours) N_blackFaceExteriorContours
  let bits := (projectFirst Bits N_blackFaceExteriorContours).comp data
  let chosen := (projectSecond Bits N_blackFaceExteriorContours).comp data
  let black := (selectFramedListGetD B_blackFaceExteriorContours false).comp (root.fanout bits)
  let different := (ofFiniteDomain B_blackFaceExteriorContours B_blackFaceExteriorContours Bool.not).comp (equal.comp (root.fanout chosen))
  let both := (ofFiniteDomain _ B_blackFaceExteriorContours (fun p : Bool × Bool => p.1 && p.2)).comp (black.fanout different)
  exact (selectByBool Row_blackFaceExteriorContours).comp (both.fanout (((singletonFramedList N_blackFaceExteriorContours).comp root).fanout (constant I Row_blackFaceExteriorContours [])))

private theorem retainedBlackRootProgram_run (bits : List Bool) (selected root : ℕ) :
    retainedBlackRootProgram.run ((bits,selected),root) = retainedBlackRoot bits selected root := by
  simp only [retainedBlackRootProgram,retainedBlackRoot,Program.comp_run,Program.fanout_run,projectFirst_run,
    projectSecond_run,selectFramedListGetD_run,selectByBool_run,equal_run,ofFiniteDomain_run,constant_run,
    singletonFramedList_run,decide_not]

def blackContoursExceptProgram : Program ((List ℕ × List ℕ) × ℕ) (List (List ℕ)) Source Rows_blackFaceExteriorContours := by
  let tables := projectFirst checkerboardMapBits N_blackFaceExteriorContours
  let excluded := projectSecond checkerboardMapBits N_blackFaceExteriorContours
  let face := faceSuccessorTableProgram.comp tables
  let roots := numericVertexRepresentatives.comp face
  let dense := (projectSecond B_blackFaceExteriorContours checkerboardDartRowBits).comp (numberedCheckerboardDartRowsProgram.comp tables)
  let bits := (mapFramedList (projectSecond N_blackFaceExteriorContours B_blackFaceExteriorContours)).comp dense
  let retained := (flattenFramedList N_blackFaceExteriorContours).comp
    ((retainedWordRow retainedBlackRootProgram).comp ((bits.fanout excluded).fanout roots))
  exact (retainedWordRow numericOrbitTourProgram).comp (face.fanout retained)

private def blackRootsExcept (map : MapCode) (well : map.WellFormed) (excluded : ℕ) : List (Fin map.dartCount) :=
  (canonicalOrbitSeeds (map.facePermutation well)).filter
    (fun d => computedCheckerboardBit map d && decide (d.val ≠ excluded))

private theorem blackContoursExceptProgram_exact (map : MapCode) (well : map.WellFormed) (excluded : ℕ) :
    blackContoursExceptProgram.run (numericCheckerboardTables map,excluded) =
      (blackRootsExcept map well excluded).map (fun root => (MapCode.orbitPortList (map.facePermutation well) root).map Fin.val) := by
  let face := map.facePermutation well
  let faceRow := numericSuccessorTable face
  let faceCode : MapCode := {map with rotation := face}
  have hface : faceSuccessorTableProgram.run (numericCheckerboardTables map) = faceRow :=
    faceSuccessorTableProgram_mapCode map
  have roots : numericVertexRepresentatives.run faceRow = (canonicalOrbitSeeds face).map Fin.val := by
    rw [show faceRow = numericSuccessorTable faceCode.rotation from rfl,numericVertexRepresentatives_mapCode]
    simp only [faceCode,canonicalOrbitSeeds,Fin.ext_iff]
  simp only [blackContoursExceptProgram,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    retainedWordRow_run,flattenFramedList_run,retainedBlackRootProgram_run,numericOrbitTourProgram_run,
    numberedCheckerboardDartRowsProgram_exact,mapFramedList_run,List.map_ofFn]
  rw [hface, roots]
  change ((((canonicalOrbitSeeds face).map Fin.val).map
    (fun root => retainedBlackRoot (List.ofFn (computedCheckerboardBit map)) excluded root)).flatten).map
      (numericOrbitTour faceRow) = _
  rw [← List.flatMap_def,List.flatMap_map]
  have hretained : (canonicalOrbitSeeds face).flatMap
      (fun root => retainedBlackRoot (List.ofFn (computedCheckerboardBit map)) excluded root.val) =
      (blackRootsExcept map well excluded).map Fin.val := by
    have event (d : Fin map.dartCount) :
        retainedBlackRoot (List.ofFn (computedCheckerboardBit map)) excluded d.val =
          if computedCheckerboardBit map d && decide (d.val ≠ excluded) then [d.val] else [] := by
      unfold retainedBlackRoot
      rw [List.getElem?_ofFn,dite_eq_left d.isLt,Option.getD_some]
    simp_rw [event]
    change (canonicalOrbitSeeds face).flatMap _ =
      ((canonicalOrbitSeeds face).filter
        (fun d => computedCheckerboardBit map d && decide (d.val ≠ excluded))).map Fin.val
    induction canonicalOrbitSeeds face with
    | nil => rfl
    | cons d tail ih =>
      simp only [List.flatMap_cons,List.filter_cons]
      cases keep : computedCheckerboardBit map d && decide (d.val ≠ excluded)
      · simp only [Bool.false_eq_true,ite_false,List.nil_append,ih]
      · simp only [↓reduceIte,List.singleton_append,List.map_cons,ih]
  rw [hretained,List.map_map]
  apply List.map_congr_left
  intro root _
  exact numericOrbitTour_permutation_orbitPortList face root

/-- Read the selected contour and the black contours of the other faces. -/
def numberedExteriorContoursProgram :
    Program ((List ℕ × List ℕ) × ℕ) (List ℕ × List (List ℕ)) Source (prodBitEncoding Row_blackFaceExteriorContours Rows_blackFaceExteriorContours) :=
  let tables := projectFirst checkerboardMapBits N_blackFaceExteriorContours
  let seed := projectSecond checkerboardMapBits N_blackFaceExteriorContours
  let face := faceSuccessorTableProgram.comp tables
  let chosen := numericOrbitIdentifierProgram.comp (face.fanout seed)
  (numericOrbitTourProgram.comp (face.fanout seed)).fanout
    (blackContoursExceptProgram.comp (tables.fanout chosen))

/-- Other black face roots, in their original numeric order. -/
def otherBlackFaceRoots (map : MapCode) (well : map.WellFormed)
    (start : Fin map.dartCount) : List (Fin map.dartCount) :=
  (canonicalOrbitSeeds (map.facePermutation well)).filter
    (fun d => computedCheckerboardBit map d && decide (d ≠ permutationOrbitId (map.facePermutation well) start))

/-- The output order is the genuine face walk at every one of the
retained original starts. -/
theorem numberedExteriorContoursProgram_exact (map : MapCode) (well : map.WellFormed)
    (start : Fin map.dartCount) :
    numberedExteriorContoursProgram.run (numericCheckerboardTables map,start.val) =
      ((MapCode.orbitPortList (map.facePermutation well) start).map Fin.val,
        (otherBlackFaceRoots map well start).map
          (fun root => (MapCode.orbitPortList (map.facePermutation well) root).map Fin.val)) := by
  have hface : faceSuccessorTableProgram.run (numericCheckerboardTables map) =
      numericSuccessorTable (map.facePermutation well) := faceSuccessorTableProgram_mapCode map
  simp only [numberedExteriorContoursProgram, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, hface, numericOrbitIdentifierProgram_permutation,
    numericOrbitTourProgram_run]
  rw [numericOrbitTour_permutation_orbitPortList, blackContoursExceptProgram_exact map well]
  apply congrArg (fun roots : List (Fin map.dartCount) =>
    ((MapCode.orbitPortList (map.facePermutation well) start).map Fin.val,
      roots.map (fun root => (MapCode.orbitPortList (map.facePermutation well) root).map Fin.val)))
  unfold blackRootsExcept otherBlackFaceRoots
  apply List.filter_congr
  intro dart _
  by_cases same : dart = permutationOrbitId (map.facePermutation well) start
  · simp [same]
  · have values : dart.val ≠ (permutationOrbitId (map.facePermutation well) start).val :=
      fun equal => same (Fin.ext equal)
    simp [same, values]

/-- The canonical black root of every face with a nonempty contour. -/
def blackFaceRoots (map : MapCode) (well : map.WellFormed) : List (Fin map.dartCount) :=
  (canonicalOrbitSeeds (map.facePermutation well)).filter (computedCheckerboardBit map)

/-- Print the complete black contour roster. The excluded number is
above all dart indices and is compared directly with the root indices. -/
def numberedBlackContoursProgram : Program (List ℕ × List ℕ) (List (List ℕ)) checkerboardMapBits Rows_blackFaceExteriorContours :=
  let sentinel := (lengthFramedList N_blackFaceExteriorContours).comp (projectFirst Row_blackFaceExteriorContours Row_blackFaceExteriorContours)
  blackContoursExceptProgram.comp ((Program.identity checkerboardMapBits).fanout sentinel)

/-- The contours program computes the numbered black face contours of a map. -/
theorem numberedBlackContoursProgram_exact (map : MapCode) (well : map.WellFormed) :
    numberedBlackContoursProgram.run (numericCheckerboardTables map) =
      (blackFaceRoots map well).map (fun root => (MapCode.orbitPortList (map.facePermutation well) root).map Fin.val) := by
  simp only [numberedBlackContoursProgram, Program.comp_run, Program.fanout_run, Program.identity_run,
    lengthFramedList_run, projectFirst_run, numericCheckerboardTables, numericSuccessorTable_length]
  rw [← show numericCheckerboardTables map = (numericSuccessorTable map.rotation, numericSuccessorTable map.pairing) from rfl,
    blackContoursExceptProgram_exact map well]
  apply congrArg (fun roots : List (Fin map.dartCount) =>
    roots.map (fun root => (MapCode.orbitPortList (map.facePermutation well) root).map Fin.val))
  unfold blackRootsExcept blackFaceRoots
  apply List.filter_congr
  intro dart _
  simp [dart.isLt.ne]

/-- The parity assignment is constant along the entire physical
face orbit. -/
theorem computedCheckerboardBit_of_sameFace (map : MapCode) (well : map.WellFormed)
    (success : (numberedCheckerboardProgram.run (numericCheckerboardTables map)).1 = true)
    {d e : Fin map.dartCount} (same : (map.facePermutation well).SameCycle d e) :
    computedCheckerboardBit map d = computedCheckerboardBit map e := by
  obtain ⟨i,eq⟩ := same.exists_nat_pow_eq
  subst e
  clear same
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,MapCode.facePermutation_apply]
    exact ih.trans ((computedCheckerboardBit_sound map success).1 _).symm

end SymPlGH.Record
