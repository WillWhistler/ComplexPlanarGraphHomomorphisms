module

public import SymPlGH.Algorithm.Bands.RunPairs
public import SymPlGH.Even.Direct.Cut.CutPortRuns
public import SymPlGH.Even.Direct.JoinFoldProgram

/-!
# Slices of runs as programs

Lemma 14.23 (the positions are never expanded: a list of runs is cut on numbers). The runs after the
first `m` coordinates and the runs of the first `m` coordinates of a list of runs are read run by run off the numbers
of coordinates of the earlier runs (`dropRunsC`, `takeRunsC`, `dropRuns_eq`, `takeRuns_eq`), so they are maps over
the enumerated runs, and so are the slices (`dropRunsProgram`, `takeRunsProgram`, `sliceRunsProgram`), the shifted runs and the runs
read backwards (`shiftRunsProgram`, `revRunsProgram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

/-- The number of coordinates of the first `j` runs. -/
def runPre (rs : List Run) (j : ℕ) : ℕ := ((rs.take j).map fun a => a.2.1).sum

/-- **The runs after the first `m` coordinates, run by run.** -/
def dropRunsC (m : ℕ) (rs : List Run) : List Run :=
  (rs.mapIdx fun j a => (j, a)).flatMap fun ja =>
    if runPre rs (ja.1 + 1) ≤ m then [] else if runPre rs ja.1 ≤ m then [dropRun ja.2 (m - runPre rs ja.1)]
    else [ja.2]

/-- **The runs of the first `m` coordinates, run by run.** -/
def takeRunsC (m : ℕ) (rs : List Run) : List Run :=
  (rs.mapIdx fun j a => (j, a)).flatMap fun ja =>
    if runPre rs (ja.1 + 1) < m then [ja.2] else if runPre rs ja.1 < m then [takeRun ja.2 (m - runPre rs ja.1)]
    else []

/-- The run prefix at zero is zero. -/
theorem runPre_zero (rs : List Run) : runPre rs 0 = 0 := by simp [runPre]

/-- The run prefix after a run adds its length. -/
theorem runPre_cons_succ (a : Run) (rs : List Run) (j : ℕ) : runPre (a :: rs) (j + 1) = a.2.1 + runPre rs j := by
  simp [runPre]

/-- A flat map over the indexed list headed by `a` starts with its value at `(0, a)`. -/
theorem flatMap_mapIdx_cons {β : Type} (a : Run) (rs : List Run) (F : ℕ × Run → List β) :
    ((a :: rs).mapIdx fun j b => (j, b)).flatMap F =
      F (0, a) ++ (rs.mapIdx fun j b => (j, b)).flatMap fun jb => F (jb.1 + 1, jb.2) := by
  rw [List.mapIdx_cons, List.flatMap_cons]
  congr 1
  have h : (rs.mapIdx fun j b => (j + 1, b)) = (rs.mapIdx fun j b => (j, b)).map fun jb => (jb.1 + 1, jb.2) :=
    List.ext_getElem (by simp) fun i h1 h2 => by simp
  rw [h, List.flatMap_map]

/-- Flattening the singleton second components of the indexed list gives the list. -/
theorem flatMap_mapIdx_single (rs : List Run) : ((rs.mapIdx fun j b => (j, b)).flatMap fun jb => [jb.2]) = rs := by
  induction rs with
  | nil => rfl
  | cons a rs ih =>
      rw [flatMap_mapIdx_cons]
      simpa using ih

/-- **The runs after the first `m` coordinates in closed form.** -/
theorem dropRuns_eq : ∀ (rs : List Run) (m : ℕ), dropRuns m rs = dropRunsC m rs
  | [], _ => rfl
  | a :: rs, m => by
      unfold dropRunsC
      rw [flatMap_mapIdx_cons]
      simp only [runPre_zero, runPre_cons_succ, Nat.add_zero, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
      unfold dropRuns
      by_cases h : m < a.2.1
      · rw [ite_eq_left h, ite_eq_right (show ¬ a.2.1 ≤ m by omega), List.singleton_append]
        congr 1
        conv_lhs => rw [← flatMap_mapIdx_single rs]
        refine List.flatMap_congr fun jb _ => ?_
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      · rw [ite_eq_right h, ite_eq_left (show a.2.1 ≤ m by omega), List.nil_append, dropRuns_eq rs (m - a.2.1)]
        unfold dropRunsC
        refine List.flatMap_congr fun jb _ => ?_
        split_ifs <;> first | rfl | omega | (simp only [List.cons.injEq, and_true]; congr 1; omega)

/-- **The runs of the first `m` coordinates in closed form.** -/
theorem takeRuns_eq : ∀ (rs : List Run) (m : ℕ), takeRuns m rs = takeRunsC m rs
  | [], _ => rfl
  | a :: rs, m => by
      unfold takeRunsC
      rw [flatMap_mapIdx_cons]
      simp only [runPre_zero, runPre_cons_succ, Nat.add_zero, Nat.sub_zero]
      unfold takeRuns
      by_cases h : m ≤ a.2.1
      · rw [ite_eq_left h, ite_eq_right (show ¬ a.2.1 < m by omega)]
        have ht : ((rs.mapIdx fun j b => (j, b)).flatMap fun jb =>
            if a.2.1 + runPre rs (jb.1 + 1) < m then [jb.2] else
              if a.2.1 + runPre rs jb.1 < m then [takeRun jb.2 (m - (a.2.1 + runPre rs jb.1))] else []) = [] := by
          rw [List.flatMap_eq_nil_iff]
          intro jb _
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        rw [ht, List.append_nil]
      · rw [ite_eq_right h, ite_eq_left (show a.2.1 < m by omega), takeRuns_eq rs (m - a.2.1), List.singleton_append]
        congr 1
        unfold takeRunsC
        refine List.flatMap_congr fun jb _ => ?_
        split_ifs <;> first | rfl | omega | (simp only [List.cons.injEq, and_true]; congr 1; omega)

end SymPlGH.Algorithm.Bands

namespace SymPlGH.Record.Direct.CutGraph

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Algorithm.Bands
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.JoinProg (runB runSt runSt_run runLen runLen_run runRev runRev_run dropRunProgram
  dropRunProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run takeP takeP_run
  flatMapWithProgram flatMapWithProgram_run enumProgram enumProgram_run revProgram revProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (addP addP_run subP subP_run ltP ltP_run leP leP_run singleProgram singleProgram_run
  notP notP_run)

section Runs

variable {I : Type} {eI : BitEncoding I}

/-- The encoding of a list of runs. -/
abbrev runsB : BitEncoding (List Run) := listBitEncoding runB

/-- A run from its three entries. -/
def mkRunProgram (s l : Program I ℕ eI NB) (rv : Program I Bool eI BB) : Program I Run eI runB := s.fanout (l.fanout rv)

/-- Running the program `mkRunProgram s l rv` on `i` returns `(s.run i, l.run i, rv.run i)`. -/
@[simp] theorem mkRunProgram_run (s l : Program I ℕ eI NB) (rv : Program I Bool eI BB) (i : I) :
    (mkRunProgram s l rv).run i = (s.run i, l.run i, rv.run i) := rfl

/-- The number of coordinates of the first `j` runs (`runPre`). -/
def runPreProgram (rs : Program I (List Run) eI runsB) (j : Program I ℕ eI NB) : Program I ℕ eI NB :=
  naturalListSum.comp (mapWithProgram (takeP j rs) (runLen (entProgram runB)))

/-- Running the program `runPreProgram rs j` on `i` returns `runPre (rs.run i) (j.run i)`. -/
@[simp] theorem runPreProgram_run (rs : Program I (List Run) eI runsB) (j : Program I ℕ eI NB) (i : I) :
    (runPreProgram rs j).run i = runPre (rs.run i) (j.run i) := by
  simp [runPreProgram, runPre]

/-- The first `l` coordinates of a run (`takeRun`). -/
def takeRunProgram (a : Program I Run eI runB) (l : Program I ℕ eI NB) : Program I Run eI runB :=
  mkRunProgram (ifProgram (runRev a) (subP (addP (runSt a) (runLen a)) l) (runSt a)) l (runRev a)

/-- Running the program `takeRunProgram a l` on `i` returns `takeRun (a.run i) (l.run i)`. -/
@[simp] theorem takeRunProgram_run (a : Program I Run eI runB) (l : Program I ℕ eI NB) (i : I) :
    (takeRunProgram a l).run i = takeRun (a.run i) (l.run i) := by
  simp only [takeRunProgram, mkRunProgram_run, ifProgram_run, subP_run, addP_run, runSt_run, runLen_run, runRev_run]
  unfold takeRun
  generalize a.run i = x
  obtain ⟨s, n, r⟩ := x
  cases r <;> rfl

/-- A run placed after `off` coordinates (`shiftRun`). -/
def shiftRunProgram (off : Program I ℕ eI NB) (a : Program I Run eI runB) : Program I Run eI runB :=
  mkRunProgram (addP (runSt a) off) (runLen a) (runRev a)

/-- Running the program `shiftRunProgram off a` on `i` returns `shiftRun (off.run i) (a.run i)`. -/
@[simp] theorem shiftRunProgram_run (off : Program I ℕ eI NB) (a : Program I Run eI runB) (i : I) :
    (shiftRunProgram off a).run i = shiftRun (off.run i) (a.run i) := by
  simp only [shiftRunProgram, mkRunProgram_run, addP_run, runSt_run, runLen_run, runRev_run, shiftRun]

/-- A list of runs placed after `off` coordinates. -/
def shiftRunsProgram (off : Program I ℕ eI NB) (rs : Program I (List Run) eI runsB) : Program I (List Run) eI runsB :=
  mapWithProgram rs (shiftRunProgram (inProgram off) (entProgram runB))

/-- Running the program `shiftRunsProgram off rs` on `i` returns `(rs.run i).map (shiftRun (off.run i))`. -/
@[simp] theorem shiftRunsProgram_run (off : Program I ℕ eI NB) (rs : Program I (List Run) eI runsB) (i : I) :
    (shiftRunsProgram off rs).run i = (rs.run i).map (shiftRun (off.run i)) := by
  simp [shiftRunsProgram]

/-- **A list of runs read backwards** (`revRuns`). -/
def revRunsProgram (rs : Program I (List Run) eI runsB) : Program I (List Run) eI runsB :=
  revProgram (mapWithProgram rs (mkRunProgram (runSt (entProgram runB)) (runLen (entProgram runB)) (notP (runRev (entProgram runB)))))

/-- Running the program `revRunsProgram rs` on `i` returns `revRuns (rs.run i)`. -/
@[simp] theorem revRunsProgram_run (rs : Program I (List Run) eI runsB) (i : I) :
    (revRunsProgram rs).run i = revRuns (rs.run i) := by
  simp only [revRunsProgram, revProgram_run, mapWithProgram_run, mkRunProgram_run, runSt_run, runLen_run, runRev_run, notP_run, entProgram_run,
    revRuns]
  rfl

end Runs

/-! ## The cuts of a list of runs -/

/-- The encoding of a number and a list of runs. -/
abbrev nRB : BitEncoding (ℕ × List Run) := prodBitEncoding NB runsB

/-- **The runs after the first `m` coordinates as a program**, input `(m, runs)` (`dropRuns`). -/
def dropRunsProgram : Program (ℕ × List Run) (List Run) nRB runsB :=
  let m : Program _ ℕ nRB NB := projectFirst _ _
  let rs : Program _ (List Run) nRB runsB := projectSecond _ _
  let eB := prodBitEncoding (prodBitEncoding NB runB) nRB
  let j : Program (_ × _) ℕ eB NB := (projectFirst _ _).comp (entProgram _)
  let a : Program (_ × _) Run eB runB := (projectSecond _ _).comp (entProgram _)
  flatMapWithProgram (enumProgram rs)
    (ifProgram (leP (runPreProgram (inProgram rs) (addP j (natProgram 1))) (inProgram m)) (constant _ runsB [])
      (ifProgram (leP (runPreProgram (inProgram rs) j) (inProgram m)) (singleProgram (dropRunProgram a (subP (inProgram m) (runPreProgram (inProgram rs) j))))
        (singleProgram a)))

/-- Running the program `dropRunsProgram` on `(m, rs)` returns `dropRuns m rs`. -/
@[simp] theorem dropRunsProgram_run (m : ℕ) (rs : List Run) : dropRunsProgram.run (m, rs) = dropRuns m rs := by
  rw [dropRuns_eq]
  simp only [dropRunsProgram, flatMapWithProgram_run, enumProgram_run, ifProgram_run, leP_run, runPreProgram_run, inProgram_run, addP_run, natProgram_run,
    Program.comp_run, projectFirst_run, projectSecond_run, entProgram_run, constant_run, singleProgram_run, dropRunProgram_run,
    subP_run, dropRunsC]
  refine List.flatMap_congr fun ja _ => ?_
  by_cases h1 : runPre rs (ja.1 + 1) ≤ m
  · simp [h1]
  · by_cases h2 : runPre rs ja.1 ≤ m <;> simp [h1, h2]

/-- **The runs of the first `m` coordinates as a program**, input `(m, runs)` (`takeRuns`). -/
def takeRunsProgram : Program (ℕ × List Run) (List Run) nRB runsB :=
  let m : Program _ ℕ nRB NB := projectFirst _ _
  let rs : Program _ (List Run) nRB runsB := projectSecond _ _
  let eB := prodBitEncoding (prodBitEncoding NB runB) nRB
  let j : Program (_ × _) ℕ eB NB := (projectFirst _ _).comp (entProgram _)
  let a : Program (_ × _) Run eB runB := (projectSecond _ _).comp (entProgram _)
  flatMapWithProgram (enumProgram rs)
    (ifProgram (ltP (runPreProgram (inProgram rs) (addP j (natProgram 1))) (inProgram m)) (singleProgram a)
      (ifProgram (ltP (runPreProgram (inProgram rs) j) (inProgram m)) (singleProgram (takeRunProgram a (subP (inProgram m) (runPreProgram (inProgram rs) j))))
        (constant _ runsB [])))

/-- Running the program `takeRunsProgram` on `(m, rs)` returns `takeRuns m rs`. -/
@[simp] theorem takeRunsProgram_run (m : ℕ) (rs : List Run) : takeRunsProgram.run (m, rs) = takeRuns m rs := by
  rw [takeRuns_eq]
  simp only [takeRunsProgram, flatMapWithProgram_run, enumProgram_run, ifProgram_run, ltP_run, runPreProgram_run, inProgram_run, addP_run, natProgram_run,
    Program.comp_run, projectFirst_run, projectSecond_run, entProgram_run, constant_run, singleProgram_run, takeRunProgram_run,
    subP_run, takeRunsC]
  refine List.flatMap_congr fun ja _ => ?_
  by_cases h1 : runPre rs (ja.1 + 1) < m
  · simp [h1]
  · by_cases h2 : runPre rs ja.1 < m <;> simp [h1, h2]

/-- The encoding of the input of a slice. -/
abbrev SlB : BitEncoding ((ℕ × ℕ) × List Run) := prodBitEncoding (prodBitEncoding NB NB) runsB

/-- **A slice of a list of runs as a program**, input `((s, l), runs)` (`sliceRuns`). -/
def sliceRunsProgram : Program ((ℕ × ℕ) × List Run) (List Run) SlB runsB :=
  takeRunsProgram.comp (((projectSecond NB NB).comp (projectFirst _ _)).fanout
    (dropRunsProgram.comp (((projectFirst NB NB).comp (projectFirst _ _)).fanout (projectSecond _ _))))

/-- Running the program `sliceRunsProgram` on `((s, l), rs)` returns `sliceRuns s l rs`. -/
@[simp] theorem sliceRunsProgram_run (s l : ℕ) (rs : List Run) : sliceRunsProgram.run ((s, l), rs) = sliceRuns s l rs := by
  simp [sliceRunsProgram, sliceRuns]

end SymPlGH.Record.Direct.CutGraph
