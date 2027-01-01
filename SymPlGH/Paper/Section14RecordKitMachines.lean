module

public import SymPlGH.Paper.Section14RecordKitKeys
public import SymPlGH.Paper.Section14RecordPlusDatumCatalogue
public import SymPlGH.Paper.Section14RecordEntrance
public import SymPlGH.Even.Direct.Seed.SeedSelector
public import SymPlGH.Complexity.Structured.FixedFiniteValueTable

/-!
# The codes of the kit at the entrance, and their machines

The entrance of the record (Lemma 14.21) names the boxes and the wires of the kit at the matrix of the datum by codes
(`EntranceCodes`). The weight of a vertex is the index of its key `(shore, classes of the marks, grade)` in the fixed
list of keys (`routeWeight`); a key names the vertex state chosen at it (`routeKeyState`), whose readout is the listed
readout `2 n` on the wire type of its string `Z_f` (`routeCodes`). The class wire crossing the leg of the corner `j`
has the grade of `j`. The boxes `w_f`, `split_j` and `ed` and their completed maps are named by the labels of the catalogue
(`entVBoxTag`, `entSplitTag`, `entEdgeTag` and the map tags).

Every code is computed in polynomial time: a fixed finite table over the keys or over the shores and the grades, after
the key of a vertex or the grade of a corner (`routeReadoutP`, `routeReadoutWireP`, `routeClassWireP`, `routeWboxP`,
`routeWboxMapP`, `routeSplitP`, `routeSplitMapP`, `routeVscalarP`, `routeWeightP`).

Lemma 14.21 and the proof of Lemma 14.23.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14RecordKit

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Paper.WireSystemRoute SymPlGH.Decision.Even.Exist SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14Record SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct.SeedKit
open scoped Classical

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q}
  {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
      D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
    {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)]
    [DecidableEq (ClassVariant D DL DR C)]
  (r : ℕ)

/-- The fixed list of the keys of the entrance. -/
abbrev routeKeys : List (Bool × List ℕ × ℕ) := vertexKeys (framedFieldsOf D) r (routeEnt X).N

/-- The key of index `i`. -/
def keyAt (i : ℕ) : Bool × List ℕ × ℕ := (routeKeys X r).getD i (false, [], 0)

/-- The vertex state chosen at the key of index `i`. -/
def keyStateIdx (i : ℕ) : ℕ := (routeKeyState X r (keyAt X r i)).1

/-- A fixed table over the key indices. -/
def keyTableP (f : ℕ → ℕ) : Program ℕ ℕ natBitEncoding natBitEncoding :=
  fixedFiniteValueTableProgram natBitEncoding natBitEncoding (List.range (routeKeys X r).length) f 0

theorem keyTableP_run (f : ℕ → ℕ) {i : ℕ} (hi : i < (routeKeys X r).length) : (keyTableP X r f).run i = f i :=
  fixedFiniteValueTableProgram_mem _ _ _ _ _ _ (List.mem_range.2 hi)

/-- **The listed readout of the key of index `i`**: the readout `2 n` of the vertex state `n` chosen at it. -/
def routeReadoutP : Program ℕ ℕ natBitEncoding natBitEncoding := keyTableP X r fun i => 2 * keyStateIdx X r i

/-- **The wire type of the string of the readout of the key of index `i`.** -/
def routeReadoutWireP : Program ℕ ℕ natBitEncoding natBitEncoding :=
  keyTableP X r fun i => zBlock (keyAt X r i).1 (keyStateIdx X r i)

/-- **The box `w_f` of the key of index `i`**: the label of the box `B_f` of the vertex state chosen at it. -/
def routeWboxP : Program ℕ ℕ natBitEncoding natBitEncoding :=
  keyTableP X r fun i => entVBoxTag X (keyAt X r i).1 (keyStateIdx X r i)

/-- **The completed map of the box `w_f` of the key of index `i`.** -/
def routeWboxMapP : Program ℕ ℕ natBitEncoding natBitEncoding :=
  keyTableP X r fun i => entVBoxMapTag X (keyAt X r i).1 (keyStateIdx X r i)

/-- **The scalar of the key of index `i`.** -/
def routeVscalarP : Program ℕ ℕ natBitEncoding natBitEncoding := keyTableP X r keyScalarIdx

/-- The shores and the grades `0, …, N`. -/
def shoreGrades : List (Bool × ℕ) :=
  [false, true].flatMap fun s => (List.range ((routeEnt X).N + 1)).map fun g => (s, g)

theorem mem_shoreGrades (s : Bool) {g : ℕ} (hg : g ≤ (routeEnt X).N) : (s, g) ∈ shoreGrades X := by
  simp only [shoreGrades, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨s, by cases s <;> simp, g, by omega, rfl⟩

/-- A fixed table over the shores and the grades. -/
def gradeTableP (f : Bool × ℕ → ℕ) :
    Program (Bool × ℕ) ℕ (prodBitEncoding boolBitEncoding natBitEncoding) natBitEncoding :=
  fixedFiniteValueTableProgram (prodBitEncoding boolBitEncoding natBitEncoding) natBitEncoding (shoreGrades X) f 0

/-- The shore and the grade of a corner: from `(s, j)` to `(s, j mod N)`. -/
def shoreGradeP : Program (Bool × ℕ) (Bool × ℕ) (prodBitEncoding boolBitEncoding natBitEncoding)
    (prodBitEncoding boolBitEncoding natBitEncoding) :=
  (projectFirst boolBitEncoding natBitEncoding).fanout
    (gradeProgram (routeEnt X).N (projectSecond boolBitEncoding natBitEncoding))

/-- **The split box of the corner `j` of a vertex of the shore `s`**: the box `split_g` of the class wire `W_{s,g}`,
`g` the grade of `j`. -/
def routeSplitP : Program (Bool × ℕ) ℕ (prodBitEncoding boolBitEncoding natBitEncoding) natBitEncoding :=
  (gradeTableP X fun p => entSplitTag X p.1 p.2).comp (shoreGradeP X)

/-- **The completed map of the split box of the corner `j`.** -/
def routeSplitMapP : Program (Bool × ℕ) ℕ (prodBitEncoding boolBitEncoding natBitEncoding) natBitEncoding :=
  (gradeTableP X fun p => entSplitMapTag X p.1 p.2).comp (shoreGradeP X)

/-- **The class wire that crosses the leg of the corner `j` of a vertex of the shore `s` and half-degree `m`**: the
wire type of the class wire `W_{s,g}`, `g` the grade of `j`. -/
def routeClassWireP :
    Program (Bool × ℕ × ℕ) ℕ (prodBitEncoding boolBitEncoding (prodBitEncoding natBitEncoding natBitEncoding))
      natBitEncoding :=
  let shore := projectFirst boolBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)
  let corner := (projectSecond natBitEncoding natBitEncoding).comp
    (projectSecond boolBitEncoding (prodBitEncoding natBitEncoding natBitEncoding))
  (gradeTableP X fun p => strBlock p.1 p.2).comp (shore.fanout (gradeProgram (routeEnt X).N corner))

/-- **The weight of a vertex** of the shore `s` with the marks `mk` and half-degree `m`: the index of its key. -/
def routeWeightP :
    Program (Bool × List ℕ × ℕ) ℕ
      (prodBitEncoding boolBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding) natBitEncoding))
      natBitEncoding :=
  (fixedFiniteValueTableProgram _ natBitEncoding (routeKeys X r) (fun k => (routeKeys X r).idxOf k)
    (routeKeys X r).length).comp (vertexKeyProgram (framedFieldsOf D) r (routeEnt X).N)

/-- **The codes of the kit at the entrance.** -/
def routeCodes : EntranceCodes where
  readout := (routeReadoutP X r).run
  readoutWire := (routeReadoutWireP X r).run
  classWire s m j := (routeClassWireP X).run (s, m, j)
  wbox := (routeWboxP X r).run
  split s j := (routeSplitP X).run (s, j)
  edgeBox := entEdgeTag X
  vscalar := (routeVscalarP X r).run
  escalar := edgeScalar

/-- The weight code of a vertex. -/
def routeWeight (s : Bool) (mk : List ℕ) (m : ℕ) : ℕ := (routeWeightP X r).run (s, mk, m)

/-! ## What the codes name -/

theorem routeCodes_readout {i : ℕ} (hi : i < (routeKeys X r).length) :
    (routeCodes X r).readout i = 2 * keyStateIdx X r i := keyTableP_run X r _ hi

theorem routeCodes_readoutWire {i : ℕ} (hi : i < (routeKeys X r).length) :
    (routeCodes X r).readoutWire i = zBlock (keyAt X r i).1 (keyStateIdx X r i) := keyTableP_run X r _ hi

theorem routeCodes_wbox {i : ℕ} (hi : i < (routeKeys X r).length) :
    (routeCodes X r).wbox i = entVBoxTag X (keyAt X r i).1 (keyStateIdx X r i) := keyTableP_run X r _ hi

theorem routeWboxMapP_run {i : ℕ} (hi : i < (routeKeys X r).length) :
    (routeWboxMapP X r).run i = entVBoxMapTag X (keyAt X r i).1 (keyStateIdx X r i) := keyTableP_run X r _ hi

theorem routeCodes_vscalar {i : ℕ} (hi : i < (routeKeys X r).length) :
    (routeCodes X r).vscalar i = keyScalarIdx i := keyTableP_run X r _ hi

theorem gradeOf_le_N (j : ℕ) : gradeOf (routeEnt X).N j ≤ (routeEnt X).N := by
  unfold gradeOf
  have := Nat.mod_lt (j - 1) (routeEnt X).N_pos
  omega

theorem shoreGradeP_run (s : Bool) (j : ℕ) : (shoreGradeP X).run (s, j) = (s, gradeOf (routeEnt X).N j) := by
  simp only [shoreGradeP, Program.fanout_run, projectFirst_run, projectSecond_run, gradeProgram_run]
  rfl

/-- **The split box of the corner `j`** is the box `split_g` of the grade `g` of `j`. -/
theorem routeCodes_split (s : Bool) (j : ℕ) :
    (routeCodes X r).split s j = entSplitTag X s (gradeOf (routeEnt X).N j) := by
  show ((gradeTableP X fun p => entSplitTag X p.1 p.2).comp (shoreGradeP X)).run (s, j) = _
  rw [Program.comp_run, shoreGradeP_run]
  exact fixedFiniteValueTableProgram_mem _ _ _ _ _ _ (mem_shoreGrades X s (gradeOf_le_N X j))

theorem routeSplitMapP_run (s : Bool) (j : ℕ) :
    (routeSplitMapP X).run (s, j) = entSplitMapTag X s (gradeOf (routeEnt X).N j) := by
  show ((gradeTableP X fun p => entSplitMapTag X p.1 p.2).comp (shoreGradeP X)).run (s, j) = _
  rw [Program.comp_run, shoreGradeP_run]
  exact fixedFiniteValueTableProgram_mem _ _ _ _ _ _ (mem_shoreGrades X s (gradeOf_le_N X j))

theorem routeCodes_classWire (s : Bool) (m j : ℕ) :
    (routeCodes X r).classWire s m j = strBlock s (gradeOf (routeEnt X).N j) := by
  have hg : gradeOf (routeEnt X).N j ≤ (routeEnt X).N := by
    unfold gradeOf
    have := Nat.mod_lt (j - 1) (routeEnt X).N_pos
    omega
  show (routeClassWireP X).run (s, m, j) = _
  simp only [routeClassWireP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    gradeProgram_run]
  exact fixedFiniteValueTableProgram_mem _ _ _ _ _ _ (mem_shoreGrades X s hg)

/-- **The class wire at the first corner does not depend on the half-degree.** -/
theorem routeCodes_classWire_one (s : Bool) (m : ℕ) :
    (routeCodes X r).classWire s m 1 = (routeCodes X r).classWire s 1 1 := by
  rw [routeCodes_classWire, routeCodes_classWire]

theorem routeWeight_eq (hr : 0 < r) (s : Bool) (mk : List ℕ) (m : ℕ) :
    routeWeight X r s mk m =
      (routeKeys X r).idxOf (vertexKey (framedFieldsOf D) r (routeEnt X).N s mk m) := by
  unfold routeWeight routeWeightP
  rw [Program.comp_run, vertexKeyProgram_run]
  exact fixedFiniteValueTableProgram_mem _ _ _ _ _ _
    (vertexKey_mem (framedFieldsOf D) r (routeEnt X).N hr (routeEnt X).N_pos s mk m)

theorem routeWeight_lt (hr : 0 < r) (s : Bool) (mk : List ℕ) (m : ℕ) :
    routeWeight X r s mk m < (routeKeys X r).length := by
  rw [routeWeight_eq X r hr]
  exact List.idxOf_lt_length_of_mem (vertexKey_mem (framedFieldsOf D) r (routeEnt X).N hr (routeEnt X).N_pos s mk m)

end Route

end SymPlGH.Paper.Section14RecordKit
