module

public import SymPlGH.Even.Direct.Core.CoreTag0

/-!
# The vertex of a dart and the COPY legs at a vertex, as programs

Lemma 14.8: the move of tag 0 splits on the number of COPY legs at the vertices of
the two neighbours of the degree-two vertex. The vertex of a dart is the least dart of its orbit under the rotation,
read along at most `count + 1` steps (`LiveMap.vertex`); the program computes it by a bounded fold along the orbit
(`orbitMinP`), and the legs at a vertex are read at its black dart (`legsAtP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct.CoreProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Record SymPlGH.Record.Direct
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run leP leP_run boundedFold boundedFold_run)

/-! ## The least dart of an orbit -/

/-- The state of the orbit fold: the table, the current dart and the least dart met. -/
abbrev orbB : BitEncoding (List ℕ × (ℕ × ℕ)) := prodBitEncoding (listBitEncoding NB) (prodBitEncoding NB NB)

/-- The smaller of two numbers. -/
def minP {I : Type} {eI : BitEncoding I} (x y : Program I ℕ eI NB) : Program I ℕ eI NB := ifProgram (leP x y) x y

/-- Running the program `minP x y` on `i` returns `min (x.run i) (y.run i)`. -/
@[simp] theorem minP_run {I : Type} {eI : BitEncoding I} (x y : Program I ℕ eI NB) (i : I) :
    (minP x y).run i = min (x.run i) (y.run i) := by
  simp only [minP, ifProgram_run, leP_run, decide_eq_true_eq]
  split_ifs with h
  · exact (min_eq_left h).symm
  · exact (min_eq_right (by omega)).symm

/-- One step along the orbit: the least dart takes the current dart, the current dart its successor. -/
def orbitStep (t : List ℕ) (w : ℕ × ℕ) : ℕ × ℕ := (t.getD w.1 0, min w.2 w.1)

/-- The client of the orbit fold. -/
def orbitClientProgram : Program ((List ℕ × (ℕ × ℕ)) × ℕ) (List ℕ × (ℕ × ℕ)) (prodBitEncoding orbB NB) orbB :=
  let st : Program ((List ℕ × (ℕ × ℕ)) × ℕ) (List ℕ × (ℕ × ℕ)) (prodBitEncoding orbB NB) orbB := projectFirst orbB NB
  let t := (projectFirst (listBitEncoding NB) _).comp st
  let c := (projectFirst NB NB).comp ((projectSecond (listBitEncoding NB) _).comp st)
  let mn := (projectSecond NB NB).comp ((projectSecond (listBitEncoding NB) _).comp st)
  t.fanout ((getDP c t 0).fanout (minP mn c))

/-- Folding the orbit client iterates the orbit step. -/
theorem orbitClient_foldl (t : List ℕ) : ∀ (es : List ℕ) (w : ℕ × ℕ),
    es.foldl (fun s x => orbitClientProgram.run (s,x)) (t,w) = (t, (orbitStep t)^[es.length] w)
  | [], _ => rfl
  | e :: es, w => by
      rw [List.foldl_cons, List.length_cons, Function.iterate_succ_apply]
      have : orbitClientProgram.run ((t,w),e) = (t, orbitStep t w) := by
        simp [orbitClientProgram, orbitStep, getDP_run]
      rw [this]
      exact orbitClient_foldl t es _

/-- Iterating the orbit step from `(i, i)` gives the iterate and the minimum along the orbit. -/
theorem orbitStep_iterate (t : List ℕ) (i : ℕ) : ∀ k, (orbitStep t)^[k] (i,i) =
    ((fun j => t.getD j 0)^[k] i, ((List.range k).map fun j => (fun j => t.getD j 0)^[j] i).foldl min i)
  | 0 => by simp
  | k + 1 => by
      rw [Function.iterate_succ_apply', orbitStep_iterate t i k, orbitStep, List.range_succ, List.map_append,
        List.foldl_append, Function.iterate_succ_apply']
      simp

/-- The constant of the cap of the orbit fold. -/
def orbitCapC : ℕ := 8

/-- **The least dart of the orbit of a dart** under a rotation table, along `count + 1` steps. -/
def orbitMinP : Program (List ℕ × ℕ) ℕ (prodBitEncoding (listBitEncoding NB) NB) NB :=
  let t : Program (List ℕ × ℕ) (List ℕ) (prodBitEncoding (listBitEncoding NB) NB) (listBitEncoding NB) :=
    projectFirst _ NB
  let i : Program (List ℕ × ℕ) ℕ (prodBitEncoding (listBitEncoding NB) NB) NB := projectSecond _ NB
  let fuel : Program (List ℕ × ℕ) (List ℕ) (prodBitEncoding (listBitEncoding NB) NB) (listBitEncoding NB) :=
    (consFramedList NB).comp ((constant _ NB 0).fanout t)
  (projectSecond NB NB).comp ((projectSecond (listBitEncoding NB) _).comp
    ((boundedFold orbB NB orbitClientProgram ([], (0, 0)) orbitCapC 1).comp ((t.fanout (i.fanout i)).fanout fuel)))

/-- The size of an entry of a table is at most the size of the table. -/
theorem natSize_getD_le (t : List ℕ) (j : ℕ) : Nat.size (t.getD j 0) ≤ (listBitEncoding NB).size t := by
  rw [List.getD_eq_getElem?_getD]
  cases hj : t[j]? with
  | none => simp
  | some v =>
      have := elementSize_le_listBitEncodingSize NB (List.mem_of_getElem? hj)
      rw [natBitEncoding_size_eq_natSize] at this
      simpa using this

/-- Running the orbit minimum program returns the minimum of the iterates of `i`. -/
theorem orbitMinP_run (t : List ℕ) (i : ℕ) :
    orbitMinP.run (t,i) = ((List.range (t.length + 1)).map fun j => (fun j => t.getD j 0)^[j] i).foldl min i := by
  simp only [orbitMinP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, constant_run,
    consFramedList_run]
  rw [boundedFold_run, orbitClient_foldl, List.length_cons, orbitStep_iterate]
  intro consumed remaining hsplit
  rw [stateAfter, orbitClient_foldl, orbitStep_iterate]
  set n := (prodBitEncoding orbB (listBitEncoding NB)).size ((t, (i, i)), 0 :: t) with hn
  have e1 : n = 2 * orbB.size (t, (i, i)) + 1 + (listBitEncoding NB).size (0 :: t) := prodBitEncoding_size _ _ _
  have e2 : orbB.size (t, (i, i)) = 2 * (listBitEncoding NB).size t + 1 + (2 * Nat.size i + 1 + Nat.size i) := by
    simp only [orbB, prodBitEncoding_size, natBitEncoding_size_eq_natSize]
  -- every number of the orbit has at most as many bits as the table or the start
  have hit : ∀ k, Nat.size ((fun j => t.getD j 0)^[k] i) ≤ (listBitEncoding NB).size t + Nat.size i := by
    intro k
    cases k with
    | zero => simp
    | succ k =>
        rw [Function.iterate_succ_apply']
        have := natSize_getD_le t ((fun j => t.getD j 0)^[k] i)
        omega
  have hmin : ∀ L : List ℕ, (∀ x ∈ L, Nat.size x ≤ (listBitEncoding NB).size t + Nat.size i) →
      Nat.size (L.foldl min i) ≤ (listBitEncoding NB).size t + Nat.size i := by
    intro L hL
    rcases (foldl_min_mem L i) with h | h
    · rw [h]; omega
    · exact hL _ h
  have hm := hmin ((List.range consumed.length).map fun j => (fun j => t.getD j 0)^[j] i) (by
    intro x hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
    exact hit j)
  have hc := hit consumed.length
  show orbB.size (t, _) ≤ orbitCapC * (n + 1) ^ 1
  simp only [orbB, prodBitEncoding_size, natBitEncoding_size_eq_natSize, orbitCapC, pow_one]
  omega

/-- The orbit minimum on the rotation of a row is the vertex of the dart. -/
theorem orbitMin_eq_vertex (C : CoreLabels) (vs : List MacroVertex) (step : FieldedCheckerboardStep) (i : ℕ) :
    orbitMinP.run (stepRot step, i) = (readMap C vs step).vertex i := by
  rw [orbitMinP_run]
  rfl

/-! ## The legs at a vertex at a state and a row -/

section Core

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

/-- **The vertex of a dart at the row.** -/
def cVertex (x : Program (CoreI G k) ℕ (coreIB G k) NB) : Program (CoreI G k) ℕ (coreIB G k) NB :=
  orbitMinP.comp (cRot.fanout x)

/-- Running the program `cVertex x` on `(s,step)` returns `(readMap C s.1.1.2.2 step).vertex (x.run
(s,step))`. -/
theorem cVertex_run (C : CoreLabels) (x : Program (CoreI G k) ℕ (coreIB G k) NB) (s : DirectState MacroState G k)
    (step : FieldedCheckerboardStep) :
    (cVertex x).run (s,step) = (readMap C s.1.1.2.2 step).vertex (x.run (s,step)) := by
  rw [cVertex, Program.comp_run, Program.fanout_run, cRot_run, orbitMin_eq_vertex C s.1.1.2.2]

/-- **The COPY legs at a vertex**, read at its black dart. -/
def cLegsAt (C : CoreLabels) (x : Program (CoreI G k) ℕ (coreIB G k) NB) :
    Program (CoreI G k) (List ℕ) (coreIB G k) (listBitEncoding NB) :=
  cRead (readLegsProgram C) (ifProgram (cRead (readBlackProgram C) x) x (getDP x cRot 0))

/-- Running the program `cLegsAt C x` on `(s,step)` returns `legsAt C s.1.1.2.2 step (x.run
(s,step))`. -/
theorem cLegsAt_run (C : CoreLabels) (x : Program (CoreI G k) ℕ (coreIB G k) NB) (s : DirectState MacroState G k)
    (step : FieldedCheckerboardStep) :
    (cLegsAt C x).run (s,step) = legsAt C s.1.1.2.2 step (x.run (s,step)) := by
  simp only [cLegsAt, cRead_run, readLegsProgram_run, ifProgram_run, readBlackProgram_run, getDP_run, cRot_run, legsAt, readMap]
  by_cases h : readBlack C s.1.1.2.2 ((stepName step).getD (x.run (s,step)) 0) = true
  · simp only [h, ↓reduceIte]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]

end Core

end SymPlGH.Record.Direct.CoreProg
