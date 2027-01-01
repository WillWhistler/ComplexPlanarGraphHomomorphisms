module

public import SymPlGH.Problem.Reverse.ReverseFaceSelectedRows

/-!
# The black contours of a checkerboard centred at a dart

The face checkerboard computed from the tables of a map is recoloured by adding the bit of a
given root dart, so that the root lies on a white face. A program prints the contour of every
black face of the recoloured checkerboard, starting at its least dart, and then the rows read by the
reverse-face emitter: for each visit the edge, the arrival endpoint and the sign of the next edge.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace SymPlGH.Paper.Witnesses

open SymPlGH SymPlGH.Source SymPlGH.Algorithm.Pfaffian SymPlGH.Complexity.Structured
open SymPlGH.Record SymPlGH.ProjectingSpider

abbrev N_ordinaryEulerRowsCentral := natBitEncoding
abbrev U_ordinaryEulerRowsCentral := unaryNatBitEncoding
abbrev B_ordinaryEulerRowsCentral := boolBitEncoding
abbrev Row_ordinaryEulerRowsCentral := listBitEncoding N_ordinaryEulerRowsCentral
abbrev Rows_ordinaryEulerRowsCentral := listBitEncoding Row_ordinaryEulerRowsCentral
abbrev Bits_ordinaryEulerRowsCentral := listBitEncoding B_ordinaryEulerRowsCentral
abbrev Source_ordinaryEulerRowsCentral := prodBitEncoding checkerboardMapBits N_ordinaryEulerRowsCentral

/-! ### The centred black contours -/

/-- The roots of the black faces of the checkerboard recoloured by `flip`: the least dart of
every face whose computed bit differs from `flip`. -/
def centralRoots (map : MapCode) (well : map.WellFormed) (flip : Bool) : List (Fin map.dartCount) :=
  (canonicalOrbitSeeds (map.facePermutation well)).filter
      (fun d => computedCheckerboardBit map d ^^ flip)

private def flippedRoot (bits : List Bool) (flip : Bool) (root : ℕ) : List ℕ :=
  if bits[root]?.getD false ^^ flip then [root] else []

def flippedRootProgram :
    Program ((List Bool × Bool) × ℕ) (List ℕ) (prodBitEncoding (prodBitEncoding Bits_ordinaryEulerRowsCentral B_ordinaryEulerRowsCentral) N_ordinaryEulerRowsCentral) Row_ordinaryEulerRowsCentral := by
  let I := prodBitEncoding (prodBitEncoding Bits_ordinaryEulerRowsCentral B_ordinaryEulerRowsCentral) N_ordinaryEulerRowsCentral
  let data := projectFirst (prodBitEncoding Bits_ordinaryEulerRowsCentral B_ordinaryEulerRowsCentral) N_ordinaryEulerRowsCentral
  let root := projectSecond (prodBitEncoding Bits_ordinaryEulerRowsCentral B_ordinaryEulerRowsCentral) N_ordinaryEulerRowsCentral
  let bits := (projectFirst Bits_ordinaryEulerRowsCentral B_ordinaryEulerRowsCentral).comp data
  let flip := (projectSecond Bits_ordinaryEulerRowsCentral B_ordinaryEulerRowsCentral).comp data
  let black := (selectFramedListGetD B_ordinaryEulerRowsCentral false).comp (root.fanout bits)
  let keep := (ofFiniteDomain _ B_ordinaryEulerRowsCentral (fun p : Bool × Bool => p.1 ^^ p.2)).comp (black.fanout flip)
  exact (selectByBool Row_ordinaryEulerRowsCentral).comp (keep.fanout
      (((singletonFramedList N_ordinaryEulerRowsCentral).comp root).fanout (constant I Row_ordinaryEulerRowsCentral [])))

private theorem flippedRootProgram_run (bits : List Bool) (flip : Bool) (root : ℕ) :
    flippedRootProgram.run ((bits, flip), root) = flippedRoot bits flip root := by
  simp only [flippedRootProgram, flippedRoot, Program.comp_run, Program.fanout_run,
      projectFirst_run,
    projectSecond_run, selectFramedListGetD_run, selectByBool_run, ofFiniteDomain_run, constant_run,
    singletonFramedList_run]

/-- Print the contour of every black face of the checkerboard centred at the given dart. -/
def centralContoursProgram : Program ((List ℕ × List ℕ) × ℕ) (List (List ℕ)) Source_ordinaryEulerRowsCentral Rows_ordinaryEulerRowsCentral := by
  let tables := projectFirst checkerboardMapBits N_ordinaryEulerRowsCentral
  let rootNumber := projectSecond checkerboardMapBits N_ordinaryEulerRowsCentral
  let face := faceSuccessorTableProgram.comp tables
  let roots := numericVertexRepresentatives.comp face
  let dense := (projectSecond B_ordinaryEulerRowsCentral checkerboardDartRowBits).comp
      (numberedCheckerboardDartRowsProgram.comp tables)
  let bits := (mapFramedList (projectSecond N_ordinaryEulerRowsCentral B_ordinaryEulerRowsCentral)).comp dense
  let flip := (selectFramedListGetD B_ordinaryEulerRowsCentral false).comp (rootNumber.fanout bits)
  let retained := (flattenFramedList N_ordinaryEulerRowsCentral).comp
    ((retainedWordRow flippedRootProgram).comp ((bits.fanout flip).fanout roots))
  exact (retainedWordRow numericOrbitTourProgram).comp (face.fanout retained)

/-- **The centred contours**: the face walk from the root of every black face of the
checkerboard centred at `root`. -/
theorem centralContoursProgram_exact (map : MapCode) (well : map.WellFormed)
    (root : Fin map.dartCount) :
    centralContoursProgram.run (numericCheckerboardTables map, root.val) =
      (centralRoots map well (computedCheckerboardBit map root)).map
        (fun r => (MapCode.orbitPortList (map.facePermutation well) r).map Fin.val) := by
  let face := map.facePermutation well
  let faceRow := numericSuccessorTable face
  let faceCode : MapCode := {map with rotation := face}
  have hface : faceSuccessorTableProgram.run (numericCheckerboardTables map) = faceRow :=
    faceSuccessorTableProgram_mapCode map
  have roots : numericVertexRepresentatives.run faceRow =
      (canonicalOrbitSeeds face).map Fin.val := by
    rw [show faceRow = numericSuccessorTable faceCode.rotation from rfl,
        numericVertexRepresentatives_mapCode]
    simp only [faceCode, canonicalOrbitSeeds, Fin.ext_iff]
  have rootBit : (List.ofFn (computedCheckerboardBit map))[root.val]?.getD false =
      computedCheckerboardBit map root := by
    rw [List.getElem?_ofFn, dite_eq_left root.isLt, Option.getD_some]
  simp only [centralContoursProgram, Program.comp_run, Program.fanout_run, projectFirst_run,
      projectSecond_run,
    retainedWordRow_run, flattenFramedList_run, flippedRootProgram_run, numericOrbitTourProgram_run,
    numberedCheckerboardDartRowsProgram_exact, mapFramedList_run, List.map_ofFn,
        selectFramedListGetD_run]
  rw [hface, roots]
  change ((((canonicalOrbitSeeds face).map Fin.val).map
    (fun d => flippedRoot (List.ofFn (computedCheckerboardBit map))
      ((List.ofFn (computedCheckerboardBit map))[root.val]?.getD false) d)).flatten).map
        (numericOrbitTour faceRow) = _
  rw [rootBit, ← List.flatMap_def, List.flatMap_map]
  have hretained : (canonicalOrbitSeeds face).flatMap
      (fun d => flippedRoot (List.ofFn (computedCheckerboardBit map))
          (computedCheckerboardBit map root) d.val) =
      (centralRoots map well (computedCheckerboardBit map root)).map Fin.val := by
    have event (d : Fin map.dartCount) :
        flippedRoot (List.ofFn (computedCheckerboardBit map))
            (computedCheckerboardBit map root) d.val =
          if computedCheckerboardBit map d ^^ computedCheckerboardBit map root then [d.val] else
              [] := by
      unfold flippedRoot
      rw [List.getElem?_ofFn, dite_eq_left d.isLt, Option.getD_some]
    simp_rw [event]
    change (canonicalOrbitSeeds face).flatMap _ =
      ((canonicalOrbitSeeds face).filter
        (fun d => computedCheckerboardBit map d ^^ computedCheckerboardBit map root)).map Fin.val
    induction canonicalOrbitSeeds face with
    | nil => rfl
    | cons d tail ih =>
      simp only [List.flatMap_cons, List.filter_cons]
      cases keep : computedCheckerboardBit map d ^^ computedCheckerboardBit map root
      · simp only [Bool.false_eq_true, ite_false, List.nil_append, ih]
      · simp only [↓reduceIte, List.singleton_append, List.map_cons, ih]
  rw [hretained, List.map_map]
  apply List.map_congr_left
  intro r _
  exact numericOrbitTour_permutation_orbitPortList face r

/-! ### The rows of the centred contours -/

abbrev Signs_ordinaryEulerRowsCentral := listBitEncoding B_ordinaryEulerRowsCentral
abbrev Edge_ordinaryEulerRowsCentral := prodBitEncoding N_ordinaryEulerRowsCentral N_ordinaryEulerRowsCentral
abbrev Edges_ordinaryEulerRowsCentral := listBitEncoding Edge_ordinaryEulerRowsCentral
abbrev Visit_ordinaryEulerRowsCentral := prodBitEncoding N_ordinaryEulerRowsCentral (prodBitEncoding N_ordinaryEulerRowsCentral B_ordinaryEulerRowsCentral)
abbrev Context_ordinaryEulerRowsCentral := prodBitEncoding (prodBitEncoding Edges_ordinaryEulerRowsCentral Signs_ordinaryEulerRowsCentral) Row_ordinaryEulerRowsCentral

def OrdinaryEulerRowsCentral.lookupAt {A : Type} (code : BitEncoding A) (fallback : A) :
    Program (List A × ℕ) A (prodBitEncoding (listBitEncoding code) N_ordinaryEulerRowsCentral) code :=
  (selectFramedListGetD code fallback).comp (swapProduct (listBitEncoding code) N_ordinaryEulerRowsCentral)
open OrdinaryEulerRowsCentral

@[simp] theorem lookupAt_run {A : Type} (code : BitEncoding A) (fallback : A) (row : List A)
    (d : ℕ) :
    (lookupAt code fallback).run (row, d) = row[d]?.getD fallback := by simp [lookupAt]

def visitAtProgram_ordinaryEulerRowsCentral : Program (((List (ℕ × ℕ) × List Bool) × List ℕ) × ℕ)
    ReverseFaceVisitRow (prodBitEncoding Context_ordinaryEulerRowsCentral N_ordinaryEulerRowsCentral) Visit_ordinaryEulerRowsCentral := by
  let context := projectFirst Context_ordinaryEulerRowsCentral N_ordinaryEulerRowsCentral
  let dart := projectSecond Context_ordinaryEulerRowsCentral N_ordinaryEulerRowsCentral
  let sources := (projectFirst (prodBitEncoding Edges_ordinaryEulerRowsCentral Signs_ordinaryEulerRowsCentral) Row_ordinaryEulerRowsCentral).comp context
  let edges := (projectFirst Edges_ordinaryEulerRowsCentral Signs_ordinaryEulerRowsCentral).comp sources
  let signs := (projectSecond Edges_ordinaryEulerRowsCentral Signs_ordinaryEulerRowsCentral).comp sources
  let step := (lookupAt N_ordinaryEulerRowsCentral 0).comp (((projectSecond (prodBitEncoding Edges_ordinaryEulerRowsCentral Signs_ordinaryEulerRowsCentral) Row_ordinaryEulerRowsCentral).comp
      context).fanout dart)
  let edge := divTwo.comp dart
  let endpoints := (lookupAt Edge_ordinaryEulerRowsCentral (0,0)).comp (edges.fanout edge)
  let ends := ((projectSecond N_ordinaryEulerRowsCentral N_ordinaryEulerRowsCentral).comp endpoints).fanout ((projectFirst N_ordinaryEulerRowsCentral N_ordinaryEulerRowsCentral).comp endpoints)
  let arrival := (selectByBool N_ordinaryEulerRowsCentral).comp ((parity.comp dart).fanout ends)
  let signed := (lookupAt B_ordinaryEulerRowsCentral false).comp (signs.fanout (divTwo.comp step))
  exact edge.fanout (arrival.fanout signed)

@[simp] theorem visitAtProgram_run_ordinaryEulerRowsCentral (edges : List (ℕ × ℕ)) (signs : List Bool)
    (successors : List ℕ) (d : ℕ) :
    visitAtProgram_ordinaryEulerRowsCentral.run (((edges, signs), successors), d) =
        reverseFaceVisitAt edges signs successors d := by
  simp [visitAtProgram_ordinaryEulerRowsCentral, reverseFaceVisitAt]

/-- The input encoding of the centred rows program: the unary vertex count, the edges, their
signs, the two map tables, and the number of the root dart. -/
abbrev centralRowsInputBits :=
  prodBitEncoding U_ordinaryEulerRowsCentral (prodBitEncoding (prodBitEncoding
      (prodBitEncoding Edges_ordinaryEulerRowsCentral Signs_ordinaryEulerRowsCentral) checkerboardMapBits) N_ordinaryEulerRowsCentral)

/-- **The centred rows program**: the header and, for every black face of the checkerboard
centred at the root dart, the visits of its contour, read as by the reverse-face emitter. -/
def centralRowsProgram : Program (ℕ × (((List (ℕ × ℕ) × List Bool) × (List ℕ × List ℕ)) × ℕ))
    ReverseFaceEmitterInput centralRowsInputBits reverseFaceEmitterInputBits := by
  let S := prodBitEncoding Edges_ordinaryEulerRowsCentral Signs_ordinaryEulerRowsCentral
  let pair := prodBitEncoding S checkerboardMapBits
  let rest := prodBitEncoding pair N_ordinaryEulerRowsCentral
  let n := projectFirst U_ordinaryEulerRowsCentral rest
  let data := (projectFirst pair N_ordinaryEulerRowsCentral).comp (projectSecond U_ordinaryEulerRowsCentral rest)
  let rootNumber := (projectSecond pair N_ordinaryEulerRowsCentral).comp (projectSecond U_ordinaryEulerRowsCentral rest)
  let old := (projectFirst S checkerboardMapBits).comp data
  let tables := (projectSecond S checkerboardMapBits).comp data
  let m := (framedListLengthUnary Edge_ordinaryEulerRowsCentral).comp ((projectFirst Edges_ordinaryEulerRowsCentral Signs_ordinaryEulerRowsCentral).comp old)
  let context := old.fanout (faceSuccessorTableProgram.comp tables)
  let rows := (retainedWordRow (retainedWordRow visitAtProgram_ordinaryEulerRowsCentral)).comp
    (context.fanout (centralContoursProgram.comp (tables.fanout rootNumber)))
  exact (n.fanout m).fanout rows

/-- The rows printed for the checkerboard centred at `root`, with original edge addresses,
arrival endpoints and the sign read from the next edge. -/
theorem centralRowsProgram_atMap (n : ℕ) (edges : List (ℕ × ℕ)) (signs : List Bool)
    (map : MapCode) (well : map.WellFormed) (root : Fin map.dartCount) :
    centralRowsProgram.run (n, ((edges, signs), numericCheckerboardTables map), root.val) =
      ((n, edges.length), (centralRoots map well (computedCheckerboardBit map root)).map fun r =>
        (MapCode.orbitPortList (map.facePermutation well) r).map
          (reverseFaceVisitAt edges signs (numericSuccessorTable map.faceRotation) ∘ Fin.val)) := by
  simp only [centralRowsProgram, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, framedListLengthUnary_run,
        centralContoursProgram_exact map well root,
    faceSuccessorTableProgram_mapCode, retainedWordRow_run, List.map_map, Function.comp_def,
        visitAtProgram_run_ordinaryEulerRowsCentral]

end SymPlGH.Paper.Witnesses

end
