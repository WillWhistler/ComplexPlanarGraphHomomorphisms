module

public import SymPlGH.Paper.Section14RecordProgramShadedParts
public import SymPlGH.Paper.Section14RecordMoveWBDarts
public import SymPlGH.Paper.Section14RecordProgramOpsM2Code

/-!
# The dart code after a bigon by a machine (proof of Lemma 14.23)

The dart code after a bigon at `d` (`ubCode`) keeps all darts but `d`, `F d` and their mates, renumbered by rank, with
the rotation continued to the first surviving dart (`firstKept`). The first surviving dart is the first surviving
entry among the next darts of the rotation, the last one by default (`firstKept_eq_find`); on a record of the shape
of the run these are read by the orbit of the rotation. So `ubCodeP` computes the dart code after a bigon on records
of the shape of the run (`ubCodeP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run memP memP_run eqP eqP_run mapWithProgram
  mapWithProgram_run entProgram entProgram_run inProgram inProgram_run flatMapWithProgram flatMapWithProgram_run takeP takeP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run singleProgram singleProgram_run addP addP_run isNatProgram isNatProgram_run)

/-- **The first surviving dart is the first survivor among the next darts**, the last one by default. -/
theorem firstKept_eq_find (keep : ℕ → Bool) (L : ℕ → ℕ) : ∀ (fuel i : ℕ),
    firstKept keep L fuel i = (((List.range fuel).map fun k => L^[k + 1] i).find? keep).getD (L^[fuel + 1] i)
  | 0, i => by simp [firstKept]
  | fuel + 1, i => by
    rw [firstKept, firstKept_eq_find keep L fuel (L i), List.range_succ_eq_map, List.map_cons, List.map_map]
    cases h : keep (L i) <;> simp [h, Function.comp_def, Function.iterate_succ_apply, List.find?_cons]

theorem ubKeep_eq_keep4 (c : DartCode) (d : ℕ) : ubKeep c d = keep4 d (c.F d) (c.R d) (c.R (c.F d)) := rfl

theorem find?_getD_eq' {l : List ℕ} {p : ℕ → Bool} {d : ℕ} :
    (l.find? p).getD d = if (l.filter p).length = 0 then d else (l.filter p).getD 0 0 := by
  rw [← List.head?_filter]
  rcases l.filter p with _ | ⟨a, l'⟩ <;> rfl

section Code

variable {I : Type} {eI : BitEncoding I} (r : Program I Record eI recordData) (d : Program I ℕ eI NB)

/-- The four darts that the bigon removes. -/
def ubGoneP : Program I (List ℕ) eI LNB :=
  numsP [d, FP (graphP r) d, RP (graphP r) d, RP (graphP r) (FP (graphP r) d)]

/-- The survival test of a dart after the bigon. -/
def ubKeepP (i : Program I ℕ eI NB) : Program I Bool eI BB :=
  ifProgram (memP i (ubGoneP r d)) (constant _ BB false) (constant _ BB true)

@[simp] theorem ubKeepP_run (i : Program I ℕ eI NB) (j : I) :
    (ubKeepP r d i).run j = ubKeep (r.run j).graph (d.run j) (i.run j) := by
  simp only [ubKeepP, ifProgram_run, memP_run, ubGoneP, numsP_run, FP_run, RP_run, graphP_run, List.map_cons,
    List.map_nil, constant_run, ubKeep_eq_keep4, keep4_eq]
  by_cases h : i.run j ∈ [d.run j, (r.run j).graph.F (d.run j), (r.run j).graph.R (d.run j),
    (r.run j).graph.R ((r.run j).graph.F (d.run j))] <;> simp [h]

/-- The rank of a dart among the survivors. -/
def ubRankP (i : Program I ℕ eI NB) : Program I ℕ eI NB :=
  rankP d (FP (graphP r) d) (RP (graphP r) d) (RP (graphP r) (FP (graphP r) d)) i

@[simp] theorem ubRankP_run (i : Program I ℕ eI NB) (j : I) :
    (ubRankP r d i).run j = rankBelow (ubKeep (r.run j).graph (d.run j)) (i.run j) := by
  simp [ubRankP, rankP_run, ubKeep_eq_keep4]

/-- **The first surviving dart after a dart** in the rotation, read by the orbit of the rotation. -/
def ubFirstKeptP (i : Program I ℕ eI NB) : Program I ℕ eI NB :=
  let orb := orbitLP (graphP r) (LP (graphP r) i)
  let cand := takeP (countP (graphP r)) orb
  let kept := flatMapWithProgram cand (ifProgram (ubKeepP (inProgram r) (inProgram d) (entProgram NB)) (singleProgram (entProgram NB)) (constant _ LNB []))
  ifProgram (isNatProgram (lengthProgram kept) 0) (getDP (countP (graphP r)) orb 0) (getDP (natProgram 0) kept 0)

theorem ubFirstKeptP_run (i : Program I ℕ eI NB) (j : I)
    (hs : (r.run j).graph.count ≤ (r.run j).graph.left.length + 1) :
    (ubFirstKeptP r d i).run j =
      firstKept (ubKeep (r.run j).graph (d.run j)) (r.run j).graph.L (r.run j).graph.count (i.run j) := by
  have hm : min ((r.run j).graph.count + 1) ((r.run j).graph.left.length + 2) = (r.run j).graph.count + 1 := by
    omega
  have horb : (orbitLP (graphP r) (LP (graphP r) i)).run j =
      (List.range ((r.run j).graph.count + 1)).map fun k => (r.run j).graph.L^[k + 1] (i.run j) := by
    simp only [orbitLP_run, LP_run, graphP_run, DartCode.orbit]
    rw [hm]
    apply List.map_congr_left
    intro k _
    rw [Function.iterate_succ_apply]
  have htake : ((List.range ((r.run j).graph.count + 1)).map fun k => (r.run j).graph.L^[k + 1] (i.run j)).take
      (r.run j).graph.count = (List.range (r.run j).graph.count).map fun k => (r.run j).graph.L^[k + 1] (i.run j) := by
    rw [List.range_succ, List.map_append, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  have hlast : ((List.range ((r.run j).graph.count + 1)).map fun k => (r.run j).graph.L^[k + 1] (i.run j)).getD
      (r.run j).graph.count 0 = (r.run j).graph.L^[(r.run j).graph.count + 1] (i.run j) := by
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]
  rw [firstKept_eq_find, find?_getD_eq']
  simp only [ubFirstKeptP, ifProgram_run, isNatProgram_run, lengthProgram_run, flatMapWithProgram_run, takeP_run, countP_run, graphP_run,
    horb, ubKeepP_run, inProgram_run, entProgram_run, singleProgram_run, constant_run, getDP_run, natProgram_run, htake, hlast,
    decide_eq_true_eq]
  rw [M2Close.flatMap_ite_eq_filter_gen]

/-- **The dart code after a bigon, by a machine.** -/
def ubCodeP : Program I DartCode eI dartBits :=
  let kept := flatMapWithProgram (shapeDartsP r) (ifProgram (ubKeepP (inProgram r) (inProgram d) (entProgram NB)) (singleProgram (entProgram NB))
    (constant _ LNB []))
  let i : Program (ℕ × I) ℕ (prodBitEncoding NB eI) NB := entProgram NB
  dartP (lengthProgram kept)
    (mapWithProgram kept (ubRankP (inProgram r) (inProgram d) (ubFirstKeptP (inProgram r) (inProgram d) i)))
    (mapWithProgram kept (ubRankP (inProgram r) (inProgram d) (RP (graphP (inProgram r)) i)))
    (mapWithProgram kept (shoreAtP (inProgram r) i))
    (mapWithProgram kept (shadedAtP (graphP (inProgram r)) i))
    (mapWithProgram kept (getDP i (cornerNamesListP (inProgram r)) 0))

theorem ubCodeP_run (j : I) (hs : (r.run j).graph.count ≤ (r.run j).graph.left.length + 1) :
    (ubCodeP r d).run j = ubCode (r.run j).graph (d.run j) := by
  have hm : min (r.run j).graph.count ((r.run j).graph.left.length + 1) = (r.run j).graph.count := Nat.min_eq_left hs
  have hk : (flatMapWithProgram (shapeDartsP r) (ifProgram (ubKeepP (inProgram r) (inProgram d) (entProgram NB)) (singleProgram (entProgram NB))
      (constant _ LNB []))).run j = (List.range (r.run j).graph.count).filter (ubKeep (r.run j).graph (d.run j)) := by
    simp only [flatMapWithProgram_run, shapeDartsP_run, hm, ifProgram_run, ubKeepP_run, inProgram_run, entProgram_run, singleProgram_run,
      constant_run]
    exact M2Close.flatMap_ite_eq_filter_gen _ _
  simp only [ubCodeP, dartP_run, lengthProgram_run, mapWithProgram_run, hk, ubCode, DartCode.restrict]
  congr 1
  · apply List.map_congr_left
    intro i _
    simp only [ubRankP_run, inProgram_run, entProgram_run]
    rw [ubFirstKeptP_run (inProgram r) (inProgram d) (entProgram NB) (i, j) hs]
    rfl
  all_goals (apply List.map_congr_left; intro i _; simp [DartCode.R, DartCode.shadedAt])

end Code

end SymPlGH.Paper.Section14Record
