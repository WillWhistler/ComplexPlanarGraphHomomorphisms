module

public import SymPlGH.Even.Direct.Seed.SeedEntrance
public import SymPlGH.Even.Direct.Seed.SeedStateKey
public import SymPlGH.Even.Direct.Seed.SeedProgramKit

/-!
# The normalized vertex state of a site as a program

Lemmas 14.3 and 14.13: a site of the
shore `s` with the field marks `marks` and `m` black darts carries the normalized state `n` whose
field is the product of the marks up to the recorded scalar `λ`, at the grade of `m`
(`EntranceCoupons.VertexStates`). When every field value is `0` or a root of unity of order
dividing `T`, the product depends only on the key `(s, markKey T L marks, gradeOf N m)`
(`prod_marks_eq_of_markKey`), so the state and the factor `c_v λ_v⁻¹` of the seed value are read
from one table fixed with the datum after one pass over the marks.

* `vertexKey`, `vertexKeyProgram`: the key of a site and its program;
* `keyState`: the state and the scalar chosen at a key;
* `keyState_spec`: the chosen state is the normalized state of every legal site with that key;
* `stateProgram`, `constProgram`: the two table programs.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured SymPlGH.Record.Direct.SeedKit

noncomputable section

/-! ### All class vectors -/

/-- The vectors of length `L` with entries in `{0, …, T}`. -/
def classVectors (T : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | L + 1 => (List.range (T + 1)).flatMap fun c => (classVectors T L).map (c :: ·)

/-- Every vector of length `L` with entries at most `T` is a class vector. -/
theorem mem_classVectors (T : ℕ) : ∀ (L : ℕ) (v : List ℕ), v.length = L → (∀ c ∈ v, c ≤ T) → v ∈ classVectors T L
  | 0, v, h, _ => by simp [classVectors,List.length_eq_zero_iff.mp h]
  | L + 1, v, h, hv => by
      obtain ⟨c,w,rfl⟩ := List.exists_cons_of_length_eq_add_one h
      simp only [classVectors,List.mem_flatMap,List.mem_range,List.mem_map]
      exact ⟨c,Nat.lt_succ_of_le (hv c List.mem_cons_self),w,
        mem_classVectors T L w (by simpa using h) (fun c' hc' => hv c' (List.mem_cons_of_mem _ hc')),rfl⟩

/-- The mark key is a class vector. -/
theorem markKey_mem (T L : ℕ) (hT : 0 < T) (marks : List ℕ) : markKey T L marks ∈ classVectors T L :=
  mem_classVectors T L _ (by simp [markKey]) fun c hc => by
    simp only [markKey,List.mem_map] at hc
    obtain ⟨k,_,rfl⟩ := hc
    exact markClass_le T _ hT

/-! ### The key of a site -/

section Key

variable {Fld : Type} (fieldsOf : Bool → List (ℕ → Fld)) (T N : ℕ)

/-- The key of a site: its shore, the classes of its marks, and the grade of its number of black
darts. -/
def vertexKey (s : Bool) (marks : List ℕ) (m : ℕ) : Bool × List ℕ × ℕ :=
  (s,markKey T (fieldsOf s).length marks,gradeOf N m)

/-- All keys. -/
def vertexKeys : List (Bool × List ℕ × ℕ) :=
  [false,true].flatMap fun s => (classVectors T (fieldsOf s).length).flatMap fun v =>
    (List.range N).map fun g => (s,v,g + 1)

/-- The vertex key is a vertex key of the table. -/
theorem vertexKey_mem (hT : 0 < T) (hN : 0 < N) (s : Bool) (marks : List ℕ) (m : ℕ) :
    vertexKey fieldsOf T N s marks m ∈ vertexKeys fieldsOf T N := by
  simp only [vertexKeys,List.mem_flatMap,List.mem_map,List.mem_range]
  refine ⟨s,by cases s <;> simp,_,markKey_mem T _ hT marks,gradeOf N m - 1,?_,?_⟩
  · unfold gradeOf
    have := Nat.mod_lt (m - 1) hN
    omega
  · simp only [vertexKey,gradeOf]
    congr 2

/-- The number of occurrences of a natural in a list. -/
def countProgram : Program (ℕ × List ℕ) ℕ (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))
    natBitEncoding :=
  (lengthFramedList natBitEncoding).comp
    ((mapFramedList (projectFirst natBitEncoding natBitEncoding)).comp
      ((filterFramedList equal).comp
        ((attachRetainedToFramedList natBitEncoding natBitEncoding).comp
          (swapProduct natBitEncoding (listBitEncoding natBitEncoding)))))

/-- Running the program `countProgram` on `(k,l)` returns `l.count k`. -/
theorem countProgram_run (k : ℕ) (l : List ℕ) : countProgram.run (k,l) = l.count k := by
  simp only [countProgram,Program.comp_run,swapProduct_run,attachRetainedToFramedList_run,filterFramedList_run,
    mapFramedList_run,lengthFramedList_run,List.length_map]
  rw [List.count_eq_length_filter,List.filter_map,List.length_map]
  congr 1

/-- The class of a count. -/
def classProgram {I : Type} {eI : BitEncoding I} (arg : Program I ℕ eI natBitEncoding) :
    Program I ℕ eI natBitEncoding :=
  (selectByBool natBitEncoding).comp
    ((equal.comp (arg.fanout (constant eI natBitEncoding 0))).fanout
      ((constant eI natBitEncoding 0).fanout (gradeProgram T arg)))

/-- Running the program `classProgram T arg` on `i` returns `markClass T (arg.run i)`. -/
theorem classProgram_run {I : Type} {eI : BitEncoding I} (arg : Program I ℕ eI natBitEncoding) (i : I) :
    (classProgram T arg).run i = markClass T (arg.run i) := by
  simp only [classProgram,Program.comp_run,Program.fanout_run,selectByBool_run,equal_run,constant_run,
    gradeProgram_run,markClass]
  by_cases h : arg.run i = 0 <;> simp [h]

abbrev SeedSelector.KB := prodBitEncoding boolBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding) natBitEncoding)
open SeedSelector

/-- The program of the key of a site. -/
def vertexKeyProgram : Program (Bool × List ℕ × ℕ) (Bool × List ℕ × ℕ) KB KB :=
  let shore := projectFirst boolBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding) natBitEncoding)
  let rest := projectSecond boolBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding) natBitEncoding)
  let marks := (projectFirst (listBitEncoding natBitEncoding) natBitEncoding).comp rest
  let blacks := (projectSecond (listBitEncoding natBitEncoding) natBitEncoding).comp rest
  let range := (selectByBool (listBitEncoding natBitEncoding)).comp
    (shore.fanout ((constant KB (listBitEncoding natBitEncoding) (List.range (fieldsOf true).length)).fanout
      (constant KB (listBitEncoding natBitEncoding) (List.range (fieldsOf false).length))))
  let classes := mapWith (classProgram T countProgram)
  shore.fanout ((classes.comp (range.fanout marks)).fanout (gradeProgram N blacks))

/-- Running the program `vertexKeyProgram fieldsOf T N` on `(s,marks,m)` returns `vertexKey fieldsOf
T N s marks m`. -/
theorem vertexKeyProgram_run (s : Bool) (marks : List ℕ) (m : ℕ) :
    (vertexKeyProgram fieldsOf T N).run (s,marks,m) = vertexKey fieldsOf T N s marks m := by
  simp only [vertexKeyProgram,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    selectByBool_run,constant_run,mapWith_run,classProgram_run,countProgram_run,gradeProgram_run,vertexKey,
    markKey,gradeOf]
  cases s <;> rfl

end Key

/-! ### The state chosen at a key -/

section Choice

variable {K' : Type} [Field K'] [StarRing K'] {T : ReplayTable K'} {Fld : Type} [Field Fld] {ι : Fld →+* K'}
  {block : ℕ → ℕ → Fld} {field : Bool → ℕ → ℕ → Fld} (E : EntranceCoupons T ι block field)
  (fieldsOf : Bool → List (ℕ → Fld)) (legal : Bool → List ℕ → ℕ → Prop) (rootOrder : ℕ)

/-- A legal site of the shore `s` with all marks among the fields of its shore, with the classes `v`
and the grade `g`. -/
def KeyWitnessAt (s : Bool) (v : List ℕ) (g : ℕ) : Prop :=
  ∃ marks m, legal s marks m ∧ (∀ j ∈ marks, j < (fieldsOf s).length) ∧
    markKey rootOrder (fieldsOf s).length marks = v ∧ gradeOf E.N m = g

open Classical in
/-- The normalized state and the recorded scalar chosen at a key (`(0, 1)` at a key of no legal
site). -/
def keyStateAt (hVS : E.VertexStates fieldsOf legal) (s : Bool) (v : List ℕ) (g : ℕ) : ℕ × Fld :=
  if h : KeyWitnessAt E fieldsOf legal rootOrder s v g then
    let w := Classical.choose_spec (Classical.choose_spec h)
    let st := hVS s _ _ w.1
    (Classical.choose st,Classical.choose (Classical.choose_spec st).2.2)
  else (0,1)

/-- The state and scalar chosen at a key. -/
def keyState (hVS : E.VertexStates fieldsOf legal) (k : Bool × List ℕ × ℕ) : ℕ × Fld :=
  keyStateAt E fieldsOf legal rootOrder hVS k.1 k.2.1 k.2.2

/-- The key state gives the triple of the vertex state. -/
theorem keyState_triple (hVS : E.VertexStates fieldsOf legal)
    (roots : ∀ s, ∀ j < (fieldsOf s).length, ∀ a, a < T.q →
      ((fieldsOf s).getD j fun _ => 0) a = 0 ∨ ((fieldsOf s).getD j fun _ => 0) a ^ rootOrder = 1)
    (s : Bool) (v : List ℕ) (g : ℕ) (h : KeyWitnessAt E fieldsOf legal rootOrder s v g) (marks : List ℕ)
    (bound : ∀ j ∈ marks, j < (fieldsOf s).length) (hv : markKey rootOrder (fieldsOf s).length marks = v) :
    (keyState E fieldsOf legal rootOrder hVS (s,v,g)).1 < E.fieldCount s ∧
      E.grade s (keyState E fieldsOf legal rootOrder hVS (s,v,g)).1 = g ∧
      (keyState E fieldsOf legal rootOrder hVS (s,v,g)).2 ≠ 0 ∧
      ∀ a, a < T.q → (marks.map fun k => ((fieldsOf s).getD k fun _ => 0) a).prod =
        (keyState E fieldsOf legal rootOrder hVS (s,v,g)).2 * field s (keyState E fieldsOf legal rootOrder hVS (s,v,g)).1 a := by
  unfold keyState keyStateAt
  simp only [h,↓reduceDIte]
  have w := Classical.choose_spec (Classical.choose_spec h)
  have key := w.2.2
  have spec := Classical.choose_spec (hVS s _ _ w.1)
  have lamSpec := Classical.choose_spec spec.2.2
  refine ⟨spec.1,spec.2.1.trans key.2,lamSpec.1,fun a ha => ?_⟩
  rw [← lamSpec.2 a ha]
  exact prod_marks_eq_of_markKey rootOrder (fieldsOf s).length _ (fun j hj => roots s j hj a ha) marks _
    bound w.2.1 (hv.trans key.1.symm)

/-- **The chosen state is the normalized state of every legal site with that key**: it lies in
the list, has the grade of the site, and the product of the marks is the chosen scalar times its
field. -/
theorem keyState_spec (hVS : E.VertexStates fieldsOf legal)
    (roots : ∀ s, ∀ j < (fieldsOf s).length, ∀ a, a < T.q →
      ((fieldsOf s).getD j fun _ => 0) a = 0 ∨ ((fieldsOf s).getD j fun _ => 0) a ^ rootOrder = 1)
    (s : Bool) (marks : List ℕ) (m : ℕ) (hl : legal s marks m) (bound : ∀ j ∈ marks, j < (fieldsOf s).length) :
    (keyState E fieldsOf legal rootOrder hVS (vertexKey fieldsOf rootOrder E.N s marks m)).1 < E.fieldCount s ∧
      E.grade s (keyState E fieldsOf legal rootOrder hVS (vertexKey fieldsOf rootOrder E.N s marks m)).1 = gradeOf E.N m ∧
      (keyState E fieldsOf legal rootOrder hVS (vertexKey fieldsOf rootOrder E.N s marks m)).2 ≠ 0 ∧
      ∀ a, a < T.q → (marks.map fun k => ((fieldsOf s).getD k fun _ => 0) a).prod =
        (keyState E fieldsOf legal rootOrder hVS (vertexKey fieldsOf rootOrder E.N s marks m)).2 *
          field s (keyState E fieldsOf legal rootOrder hVS (vertexKey fieldsOf rootOrder E.N s marks m)).1 a :=
  keyState_triple E fieldsOf legal rootOrder hVS roots s _ _ ⟨marks,m,hl,bound,rfl,rfl⟩ marks bound rfl

/-- The table of the chosen states. -/
def stateProgram (hVS : E.VertexStates fieldsOf legal) : Program (Bool × List ℕ × ℕ) ℕ SeedSelector.KB natBitEncoding :=
  (fixedFiniteValueTableProgram SeedSelector.KB natBitEncoding (vertexKeys fieldsOf rootOrder E.N)
    (fun k => (keyState E fieldsOf legal rootOrder hVS k).1) 0).comp (vertexKeyProgram fieldsOf rootOrder E.N)

/-- Running the state program returns the key state of the marks. -/
theorem stateProgram_run (hVS : E.VertexStates fieldsOf legal) (hT : 0 < rootOrder) (s : Bool) (marks : List ℕ)
    (m : ℕ) : (stateProgram E fieldsOf legal rootOrder hVS).run (s,marks,m) =
      (keyState E fieldsOf legal rootOrder hVS (vertexKey fieldsOf rootOrder E.N s marks m)).1 := by
  simp only [stateProgram,Program.comp_run,vertexKeyProgram_run]
  exact fixedFiniteValueTableProgram_mem _ _ _ _ _ _ (vertexKey_mem fieldsOf rootOrder E.N hT E.N_pos s marks m)

/-- The table of the vertex factors `c_v λ_v⁻¹` of the seed value. -/
def constProgram (hVS : E.VertexStates fieldsOf legal) (valueBits : BitEncoding Fld) :
    Program (Bool × List ℕ × ℕ) Fld SeedSelector.KB valueBits :=
  (fixedFiniteValueTableProgram SeedSelector.KB valueBits (vertexKeys fieldsOf rootOrder E.N)
    (fun k => E.vconst k.1 (keyState E fieldsOf legal rootOrder hVS k).1 *
      ((keyState E fieldsOf legal rootOrder hVS k).2)⁻¹) 0).comp (vertexKeyProgram fieldsOf rootOrder E.N)

/-- Under `hVS` and `hT`, running the program `constProgram E fieldsOf legal rootOrder hVS
valueBits` on `(s,marks,m)` returns the value of `E.vconst` given in the statement. -/
theorem constProgram_run (hVS : E.VertexStates fieldsOf legal) (valueBits : BitEncoding Fld) (hT : 0 < rootOrder)
    (s : Bool) (marks : List ℕ) (m : ℕ) : (constProgram E fieldsOf legal rootOrder hVS valueBits).run (s,marks,m) =
      E.vconst s (keyState E fieldsOf legal rootOrder hVS (vertexKey fieldsOf rootOrder E.N s marks m)).1 *
        ((keyState E fieldsOf legal rootOrder hVS (vertexKey fieldsOf rootOrder E.N s marks m)).2)⁻¹ := by
  simp only [constProgram,Program.comp_run,vertexKeyProgram_run]
  exact fixedFiniteValueTableProgram_mem _ _ _ _ _ _ (vertexKey_mem fieldsOf rootOrder E.N hT E.N_pos s marks m)

end Choice

end

end SymPlGH.Record.Direct
