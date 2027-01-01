module

public import SymPlGH.Problem.ComputedRotationTableProgram
public import SymPlGH.Problem.ComputedRotationComponents
public import SymPlGH.Source.NoncrossingChordWord
public import SymPlGH.Encoding.Subtype
public import SymPlGH.Complexity.Structured.ProofErasedSubtype

/-!
# The contour of a spanning forest and its cap order, as a program

See Section 17.

This file states the plane step shared by the record compilers: from a plane mixed code, a
program prints a spanning forest of the computed rotation map, the contour word of each
component, and an innermost-first cap order of the off-tree edges.

**Darts and the contour walk.** The computed map `M = computedRotationMap g` has darts
`Fin (2 m)`, its rotation and its pairing (`MapCode`). For a set of tree darts closed under
the pairing, the contour walk from a dart `a` steps to `rotation (pairing a)` when `a` is a
tree dart (crossing the tree edge and continuing at the far end) and to `rotation a`
otherwise (passing an off-tree half-edge, which is recorded) (`contourStep`). The contour word
of a component is the list of off-tree darts met by the walk from its root dart
(`contourWord`).

**Output.** `ContourCode`: a tree flag for every dart; for every component its root dart, the
length of its walk, its cap order, a list of off-tree darts, one per off-tree edge, in
the order in which their pairs are removed, and its tree cap order, a list of tree darts, one
per tree edge, removing the pairs of the tree word (`treeWord`, the tree darts of the walk).

**Correctness** (`ContourCorrect`):
* the tree flags are closed under the pairing;
* the tree flags form a spanning forest: the map cut along the off-tree edges (`treeMap`, the
  tree edges kept and every off-tree dart fixed by its pairing) has the components of the map,
  and the number of tree edges is the number of vertices minus the number of components;
* there is one walk per component;
* the tree cap order removes adjacent pairs of the tree word down to the empty word;
* the walks of the components from their roots return to their roots after their lengths
  and together visit every dart exactly once (so, on a plane map, the tree edges of each
  component form a spanning tree of it, by the Euler formula with one tree face);
* the contour word of each component is noncrossing for the pairing
  (`Source.ChordWordNoncrossing`);
* the cap order removes adjacent pairs: deleting, in order, the dart and its mate of each
  listed dart from the contour word deletes two adjacent entries each time and ends with the
  empty word.

**Programs.** `MapContourProgram`: a program of the embedded language from the rotation and
pairing tables of a well-formed planar map (`PlanarTables`, read by `mapOfTables`) to a
correct contour code of that map; its polynomial running time is part of `Program`. For plane
mixed codes, `ContourProgram` is the composite with the table program
`arithmeticTablesProgram` (`contourProgramOfMapContourProgram`), since the tables it prints
read back as the computed rotation map (`mapOfTables_rawPottsTables`).

Related results: the rotation and pairing tables are printed by
`SymPlGH.Medial.arithmeticTablesProgram` (`arithmeticTablesProgram_run_map`); the computed map
is planar (`computedRotationMap_isPlanar`); a DFS contour with nonalternating root ports exists
(`SymPlGH.exists_noncrossing_numbered_contour`, through `dfsGraph` and
`planar_exists_nonalternating_rows`); a plane rotation system of every planar multigraph
(`SymPlGH.exists_planeRows`); noncrossing words with each label twice have an adjacent pair
whose removal keeps them noncrossing (`Source.Rows.innermost`); the label form converts to the
chord form (`Source.Rows.chordsOfLabels`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Geometry

open SymPlGH.Source SymPlGH.Complexity.Structured
open PlanarHom.Complexity (MixedCode)

/-- One step of the contour walk: across a tree edge, or past an off-tree half-edge. -/
def contourStep (M : MapCode) (tree : Fin M.dartCount → Bool) (a : Fin M.dartCount) :
    Fin M.dartCount :=
  if tree a then M.rotation (M.pairing a) else M.rotation a

/-- The first `k` darts of the contour walk from `a`. -/
def contourWalk (M : MapCode) (tree : Fin M.dartCount → Bool) (a : Fin M.dartCount) :
    ℕ → List (Fin M.dartCount)
  | 0 => []
  | k + 1 => a :: contourWalk M tree (contourStep M tree a) k

/-- The contour word: the off-tree darts of the walk, in order. -/
def contourWord (M : MapCode) (tree : Fin M.dartCount → Bool) (a : Fin M.dartCount) (k : ℕ) :
    List (Fin M.dartCount) :=
  (contourWalk M tree a k).filter fun d => !tree d

/-- The tree word: the tree darts of the walk, in order. -/
def treeWord (M : MapCode) (tree : Fin M.dartCount → Bool) (a : Fin M.dartCount) (k : ℕ) :
    List (Fin M.dartCount) :=
  (contourWalk M tree a k).filter fun d => tree d

/-- Remove a dart and its mate from a word. -/
def removePair (M : MapCode) (word : List (Fin M.dartCount)) (a : Fin M.dartCount) :
    List (Fin M.dartCount) :=
  word.filter fun d => d ≠ a ∧ d ≠ M.pairing a

/-- A dart and its mate are adjacent in a word. -/
def AdjacentPair (M : MapCode) (word : List (Fin M.dartCount)) (a : Fin M.dartCount) : Prop :=
  ∃ l r, word = l ++ [a, M.pairing a] ++ r ∨ word = l ++ [M.pairing a, a] ++ r

/-- A cap order of a word: each listed dart and its mate are adjacent when they are removed,
and the word ends empty. -/
def IsCapOrder (M : MapCode) : List (Fin M.dartCount) → List (Fin M.dartCount) → Prop
  | word, [] => word = []
  | word, a :: rest => AdjacentPair M word a ∧ IsCapOrder M (removePair M word a) rest

/-- The map cut along the off-tree edges: the same darts and rotation, the pairing kept on
tree darts and every off-tree dart fixed. -/
def treeMap (M : MapCode) (tree : Fin M.dartCount → Bool) : MapCode where
  dartCount := M.dartCount
  rotation := M.rotation
  pairing d := if tree d then M.pairing d else d

/-- The number of tree darts, twice the number of tree edges. -/
def treeDartCount (M : MapCode) (tree : Fin M.dartCount → Bool) : ℕ :=
  (Finset.univ.filter fun d => tree d = true).card

/-- The printed contour code: tree flags, and per component its root dart, its walk length
and its cap order. -/
abbrev ContourCode := List Bool × List (ℕ × ℕ × List ℕ × List ℕ)

/-- **Correctness of a contour code** for the map `M`. -/
structure ContourCorrect (M : MapCode) (code : ContourCode) : Prop where
  flags_length : code.1.length = M.dartCount
  roots_valid : ∀ c ∈ code.2, c.1 < M.dartCount
  caps_valid : ∀ c ∈ code.2, ∀ a ∈ c.2.2.1, a < M.dartCount
  treeCaps_valid : ∀ c ∈ code.2, ∀ a ∈ c.2.2.2, a < M.dartCount
  /-- The tree flags are closed under the pairing. -/
  tree_pairing : ∀ a : Fin M.dartCount, code.1[a.val]?.getD false =
    code.1[(M.pairing a).val]?.getD false
  /-- The tree edges connect every component of the map. -/
  tree_connects : (treeMap M fun d => code.1[d.val]?.getD false).componentCount =
    M.componentCount
  /-- The tree edges form a forest: their number is the number of vertices minus the number of
  components. -/
  tree_acyclic : M.vertexCount =
    treeDartCount M (fun d => code.1[d.val]?.getD false) / 2 + M.componentCount
  /-- One walk per component. -/
  one_walk : code.2.length = M.componentCount
  /-- Every walk returns to its root. -/
  closes : ∀ c ∈ code.2, ∀ (h : c.1 < M.dartCount),
    (contourStep M (fun d => code.1[d.val]?.getD false))^[c.2.1] ⟨c.1, h⟩ = ⟨c.1, h⟩
  /-- The walks of the components visit every dart exactly once. -/
  covers : (code.2.attach.flatMap fun c =>
      contourWalk M (fun d => code.1[d.val]?.getD false)
        ⟨c.1.1, roots_valid c.1 c.2⟩ c.1.2.1).Perm (List.finRange M.dartCount)
  /-- The contour word of every component is noncrossing. -/
  noncrossing : ∀ c ∈ code.2, ∀ (h : c.1 < M.dartCount),
    ChordWordNoncrossing M.pairing
      (contourWord M (fun d => code.1[d.val]?.getD false) ⟨c.1, h⟩ c.2.1)
  /-- The cap order removes adjacent pairs down to the empty word. -/
  caps : ∀ c ∈ code.2, ∀ (h : c.1 < M.dartCount) (hc : ∀ a ∈ c.2.2.1, a < M.dartCount),
    IsCapOrder M (contourWord M (fun d => code.1[d.val]?.getD false) ⟨c.1, h⟩ c.2.1)
      (c.2.2.1.attach.map fun a => ⟨a.1, hc a.1 a.2⟩)
  /-- The tree cap order removes adjacent pairs of the tree word down to the empty word. -/
  tree_caps : ∀ c ∈ code.2, ∀ (h : c.1 < M.dartCount) (hc : ∀ a ∈ c.2.2.2, a < M.dartCount),
    IsCapOrder M (treeWord M (fun d => code.1[d.val]?.getD false) ⟨c.1, h⟩ c.2.1)
      (c.2.2.2.attach.map fun a => ⟨a.1, hc a.1 a.2⟩)

/-- The encoding of contour codes. -/
def contourCodeBits : BitEncoding ContourCode :=
  prodBitEncoding (listBitEncoding boolBitEncoding)
    (listBitEncoding (prodBitEncoding natBitEncoding
      (prodBitEncoding natBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding)
        (listBitEncoding natBitEncoding)))))

/-- The map whose rotation and pairing are read from two tables (an out-of-range entry
fixes the dart). -/
def mapOfTables (t : List ℕ × List ℕ) : MapCode where
  dartCount := t.1.length
  rotation d := if h : t.1[d.val]?.getD 0 < t.1.length then ⟨_, h⟩ else d
  pairing d := if h : t.2[d.val]?.getD 0 < t.1.length then ⟨_, h⟩ else d

/-- The tables of a map read back as the map. -/
theorem mapOfTables_rawPottsTables (M : MapCode) :
    mapOfTables (SymPlGH.Problem.Potts.rawPottsTables M) = M := by
  obtain ⟨n, rot, pair⟩ := M
  have hl : (List.ofFn fun dart : Fin n => (rot dart).val).length = n := List.length_ofFn
  simp only [mapOfTables, SymPlGH.Problem.Potts.rawPottsTables, MapCode.mk.injEq]
  refine ⟨hl, ?_, ?_⟩
  · apply Function.hfunext (by rw [hl])
    intro a b hab
    have hv : a.val = b.val := by
      rcases b with ⟨b, hb⟩; rcases a with ⟨a, ha⟩
      simp only at hab ⊢
      exact (Fin.heq_ext_iff (by simp)).mp hab
    rw [Fin.heq_ext_iff (by simp)]
    simp [hv]
  · apply Function.hfunext (by rw [hl])
    intro a b hab
    have hv : a.val = b.val := by
      rcases b with ⟨b, hb⟩; rcases a with ⟨a, ha⟩
      simp only at hab ⊢
      exact (Fin.heq_ext_iff (by simp)).mp hab
    rw [Fin.heq_ext_iff (by simp)]
    simp [hv]

/-- Tables of a well-formed planar map. -/
def PlanarTables (t : List ℕ × List ℕ) : Prop :=
  t.2.length = t.1.length ∧ (mapOfTables t).WellFormed ∧ (mapOfTables t).IsPlanar

/-- The encoding of tables. -/
abbrev tablesBits : BitEncoding (List ℕ × List ℕ) :=
  prodBitEncoding (listBitEncoding natBitEncoding) (listBitEncoding natBitEncoding)

/-- **The contour program of a planar map** (for Lemma 17.22): from the
tables of a well-formed planar map, a correct contour code of the map. -/
structure MapContourProgram where
  program : Program {t // PlanarTables t} ContourCode
    (SymPlGH.BitEncoding.restrict tablesBits PlanarTables) contourCodeBits
  correct : ∀ t : {t // PlanarTables t}, ContourCorrect (mapOfTables t.val) (program.run t)

/-- The plane mixed codes with `bt` binary and `ut` unary label types. -/
abbrev PlaneMixedCode (bt ut : ℕ) := {g : MixedCode // g.PlanarValid bt ut}

/-- **The contour program** (for Lemma 17.22): from a plane mixed code,
a correct contour code of its computed rotation map. -/
structure ContourProgram (bt ut : ℕ) where
  program : Program (PlaneMixedCode bt ut) ContourCode
    (SymPlGH.BitEncoding.restrict MixedCode.encoding.toFinEncoding (fun g => g.PlanarValid bt ut))
    contourCodeBits
  correct : ∀ g : PlaneMixedCode bt ut,
    ContourCorrect (SymPlGH.Medial.computedRotationMap g.val g.property.1) (program.run g)

/-- The tables printed for a plane mixed code are the tables of a well-formed planar map. -/
theorem planarTables_of_plane {bt ut : ℕ} (g : PlaneMixedCode bt ut) :
    PlanarTables (SymPlGH.Medial.arithmeticTablesProgram.run g.val) := by
  rw [SymPlGH.Medial.arithmeticTablesProgram_run_map g.val g.property.1]
  refine ⟨?_, ?_, ?_⟩
  · simp [SymPlGH.Problem.Potts.rawPottsTables]
  · rw [mapOfTables_rawPottsTables]
    exact SymPlGH.Medial.computedRotationMap_wellFormed g.val g.property.1
  · rw [mapOfTables_rawPottsTables]
    exact SymPlGH.Medial.computedRotationMap_isPlanar g.val g.property

/-- **The contour program of plane mixed codes** is the contour program of planar maps after the
table program. -/
def contourProgramOfMapContourProgram (bt ut : ℕ) (C : MapContourProgram) :
    ContourProgram bt ut where
  program :=
    let tables : Program (PlaneMixedCode bt ut) (List ℕ × List ℕ)
        (SymPlGH.BitEncoding.restrict MixedCode.encoding.toFinEncoding (fun g => g.PlanarValid bt ut))
        tablesBits :=
      SymPlGH.Medial.arithmeticTablesProgram.restrictInput
    C.program.comp (tables.certifyOutput (predicate := PlanarTables)
      (fun g => planarTables_of_plane g))
  correct g := by
    have h := C.correct ⟨SymPlGH.Medial.arithmeticTablesProgram.run g.val, planarTables_of_plane g⟩
    have e : mapOfTables (SymPlGH.Medial.arithmeticTablesProgram.run g.val) =
        SymPlGH.Medial.computedRotationMap g.val g.property.1 := by
      rw [SymPlGH.Medial.arithmeticTablesProgram_run_map g.val g.property.1,
        mapOfTables_rawPottsTables]
    rw [← e]
    exact h

end SymPlGH.Geometry
