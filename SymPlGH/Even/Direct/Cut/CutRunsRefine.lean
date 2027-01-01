module

public import SymPlGH.Even.Direct.Cut.CutRunPrograms
public import SymPlGH.Even.Direct.PieceFoldPrograms
public import SymPlGH.Even.Direct.Cut.CutPortReads

/-!
# Runs cut at points as a program

Lemma 14.23 (the interval calculation from numbers). The runs of a list cut at points are the runs cut
one at a time (`refineRuns_eq_flatMap`); the parts of one run cut at points are disjoint runs inside it, at most one
more per point (`RunParts`, `foldl_splitRun_parts`), so the fold of the cuts from one run stays below a cap quadratic in
its input (`runFoldState_size_le`) and the capped fold is exact (`refineRunsProgram`, `refineRunsProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

/-- **The parts of a run**: runs of its direction inside it, pairwise disjoint, at most `1 + j` of them. -/
def RunParts (a : Run) (j : ℕ) (rs : List Run) : Prop :=
  (∀ r ∈ rs, r.2.2 = a.2.2 ∧ a.1 ≤ r.1 ∧ r.1 + r.2.1 ≤ a.1 + a.2.1) ∧
    rs.Pairwise (fun r r' => r.1 + r.2.1 ≤ r'.1 ∨ r'.1 + r'.2.1 ≤ r.1) ∧ rs.length ≤ 1 + j

/-- Refining runs is refining each run separately. -/
theorem refineRuns_eq_flatMap (zs : List ℕ) (rs : List Run) :
    refineRuns zs rs = rs.flatMap fun a => refineRuns zs [a] := by
  unfold refineRuns
  exact foldl_flatMap_eq splitRun zs rs

/-- Splitting a run gives ordered disjoint subruns of the same kind inside it. -/
theorem splitRun_parts (z : ℕ) (r : Run) :
    (∀ r' ∈ splitRun z r, r'.2.2 = r.2.2 ∧ r.1 ≤ r'.1 ∧ r'.1 + r'.2.1 ≤ r.1 + r.2.1) ∧
      (splitRun z r).Pairwise (fun r r' => r.1 + r.2.1 ≤ r'.1 ∨ r'.1 + r'.2.1 ≤ r.1) ∧
      (splitRun z r).length ≤ 2 ∧ ((splitRun z r).length = 2 → r.1 < z ∧ z < r.1 + r.2.1) := by
  obtain ⟨s, l, rv⟩ := r
  unfold splitRun
  by_cases h : s < z ∧ z < s + l
  · rw [ite_eq_left h]
    cases rv
    · rw [ite_eq_right Bool.false_ne_true]
      refine ⟨fun r' hr' => ?_, ?_, by simp, fun _ => h⟩
      · rcases List.mem_cons.mp hr' with rfl | hr'
        · exact ⟨rfl, le_rfl, by simp only; omega⟩
        · rcases List.mem_cons.mp hr' with rfl | hr'
          · exact ⟨rfl, by simp only; omega, by simp only; omega⟩
          · exact absurd hr' List.not_mem_nil
      · refine List.Pairwise.cons ?_ (List.pairwise_singleton _ _)
        intro r' hr'
        rcases List.mem_cons.mp hr' with rfl | hr'
        · left; simp only; omega
        · exact absurd hr' List.not_mem_nil
    · rw [ite_eq_left rfl]
      refine ⟨fun r' hr' => ?_, ?_, by simp, fun _ => h⟩
      · rcases List.mem_cons.mp hr' with rfl | hr'
        · exact ⟨rfl, by simp only; omega, by simp only; omega⟩
        · rcases List.mem_cons.mp hr' with rfl | hr'
          · exact ⟨rfl, le_rfl, by simp only; omega⟩
          · exact absurd hr' List.not_mem_nil
      · refine List.Pairwise.cons ?_ (List.pairwise_singleton _ _)
        intro r' hr'
        rcases List.mem_cons.mp hr' with rfl | hr'
        · right; simp only; omega
        · exact absurd hr' List.not_mem_nil
  · rw [ite_eq_right h]
    refine ⟨fun r' hr' => ?_, List.pairwise_singleton _ _, by simp, fun h2 => by simp at h2⟩
    rcases List.mem_cons.mp hr' with rfl | hr'
    · exact ⟨rfl, le_rfl, le_rfl⟩
    · exact absurd hr' List.not_mem_nil

/-- The point cuts at most one of disjoint runs. -/
theorem length_flatMap_splitRun {rs : List Run}
    (hdisj : rs.Pairwise (fun r r' => r.1 + r.2.1 ≤ r'.1 ∨ r'.1 + r'.2.1 ≤ r.1)) (z : ℕ) :
    (rs.flatMap (splitRun z)).length ≤ rs.length + 1 := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
      rw [List.pairwise_cons] at hdisj
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      have ih' := ih hdisj.2
      obtain ⟨-, -, h2, h3⟩ := splitRun_parts z r
      by_cases hz : r.1 < z ∧ z < r.1 + r.2.1
      · -- no later run contains the point
        have hnone : (rs.flatMap (splitRun z)).length = rs.length := by
          have : ∀ r' ∈ rs, splitRun z r' = [r'] := by
            intro r' hr'
            have := hdisj.1 r' hr'
            unfold splitRun
            rw [ite_eq_right (by omega)]
          rw [List.flatMap_congr this]
          simp
        omega
      · have : (splitRun z r).length = 1 := by
          unfold splitRun
          rw [ite_eq_right hz]
          rfl
        omega

/-- **The parts of a run cut at points.** -/
theorem foldl_splitRun_parts (a : Run) : ∀ (zs : List ℕ) (rs : List Run) (j : ℕ), RunParts a j rs →
    RunParts a (j + zs.length) (zs.foldl (fun acc z => acc.flatMap (splitRun z)) rs)
  | [], rs, j, h => by simpa using h
  | z :: zs, rs, j, h => by
      rw [List.foldl_cons, List.length_cons, show j + (zs.length + 1) = (j + 1) + zs.length by omega]
      refine foldl_splitRun_parts a zs _ (j + 1) ⟨?_, ?_, ?_⟩
      · intro r hr
        obtain ⟨r0, hr0, hr⟩ := List.mem_flatMap.mp hr
        obtain ⟨h1, h2, h3⟩ := h.1 r0 hr0
        obtain ⟨k1, k2, k3⟩ := (splitRun_parts z r0).1 r hr
        exact ⟨k1.trans h1, by omega, by omega⟩
      · refine List.pairwise_flatMap.mpr ⟨fun r0 _ => (splitRun_parts z r0).2.1, ?_⟩
        refine h.2.1.imp fun {r0 r1} hd x hx y hy => ?_
        obtain ⟨-, a1, a2⟩ := (splitRun_parts z r0).1 x hx
        obtain ⟨-, b1, b2⟩ := (splitRun_parts z r1).1 y hy
        rcases hd with hd | hd
        · left; omega
        · right; omega
      · have := length_flatMap_splitRun h.2.1 z
        have := h.2.2
        omega

end SymPlGH.Algorithm.Bands

namespace SymPlGH.Record.Direct.CutGraph

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Algorithm.Bands
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run andP andP_run)
open SymPlGH.Record.Direct.JoinProg (runB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (addP addP_run subP subP_run ltP ltP_run singleProgram singleProgram_run consP
  consP_run)

/-- **A run cut at a point**, input `(run, point)` (`splitRun`). -/
def splitRunClient : Program (Run × ℕ) (List Run) (prodBitEncoding runB NB) runsB :=
  let I := prodBitEncoding runB NB
  let a : Program _ Run I runB := projectFirst _ _
  let z : Program _ ℕ I NB := projectSecond _ _
  let s := JoinProg.runSt a
  let l := JoinProg.runLen a
  let e := addP s l
  ifProgram (andP (ltP s z) (ltP z e))
    (ifProgram (JoinProg.runRev a)
      (consP (mkRunProgram z (subP e z) (constant _ BB true)) (singleProgram (mkRunProgram s (subP z s) (constant _ BB true))))
      (consP (mkRunProgram s (subP z s) (constant _ BB false)) (singleProgram (mkRunProgram z (subP e z) (constant _ BB false)))))
    (singleProgram a)

/-- Running the program `splitRunClient` on `(a, z)` returns `splitRun z a`. -/
theorem splitRunClient_run (a : Run) (z : ℕ) : splitRunClient.run (a, z) = splitRun z a := by
  obtain ⟨s, l, rv⟩ := a
  unfold splitRun
  simp only [splitRunClient, ifProgram_run, andP_run, ltP_run, JoinProg.runSt_run, JoinProg.runLen_run,
    JoinProg.runRev_run, addP_run, subP_run, consP_run, singleProgram_run, mkRunProgram_run, constant_run, projectFirst_run,
    projectSecond_run, Bool.and_eq_true, decide_eq_true_eq]

/-- One step of the cuts on a list of runs. -/
def runStepProgram : Program (List Run × ℕ) (List Run) (prodBitEncoding runsB NB) runsB :=
  (flattenFramedList runB).comp ((mapFramedList splitRunClient).comp (attachRetainedToFramedList runB NB))

/-- Running the program `runStepProgram` on `(acc, z)` returns `acc.flatMap (splitRun z)`. -/
theorem runStepProgram_run (acc : List Run) (z : ℕ) : runStepProgram.run (acc, z) = acc.flatMap (splitRun z) := by
  simp only [runStepProgram, Program.comp_run, attachRetainedToFramedList_run, mapFramedList_run, flattenFramedList_run,
    List.map_map, List.flatMap_def]
  congr 1
  exact List.map_congr_left fun a _ => splitRunClient_run a z

/-- The input of the cuts of one run: the cap `100 (n + 1)²`, the run alone and the points. -/
def runFoldInput : Program (Run × List ℕ) ((ℕ × List Run) × List ℕ) (prodBitEncoding runB (listBitEncoding NB))
    (TM2ThreadedListFold.inputEncoding (cappedThreadStateEncoding runsB) NB) :=
  let I := prodBitEncoding runB (listBitEncoding NB)
  let cap : Program _ ℕ I unaryNatBitEncoding := physicalMonomialBudget I 100 2
  let init : Program _ (List Run) I runsB := (singletonFramedList runB).comp (projectFirst _ _)
  (cap.fanout init).fanout (projectSecond _ _)

/-- Running the run fold input program returns the fuel bound, the run and the points. -/
theorem runFoldInput_run (a : Run) (zs : List ℕ) :
    runFoldInput.run (a, zs) =
      ((100 * ((prodBitEncoding runB (listBitEncoding NB)).size (a, zs) + 1) ^ 2, [a]), zs) := by
  simp only [runFoldInput, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    singletonFramedList_run, physicalMonomialBudget_run]

/-- The state of a capped fold of runs without its cap. -/
def runCapStateProgram : Program (ℕ × List Run) (List Run) (cappedThreadStateEncoding runsB) runsB :=
  projectSecond unaryNatBitEncoding runsB

/-- Running the program `runCapStateProgram` on `x` returns `x.2`. -/
@[simp] theorem runCapStateProgram_run (x : ℕ × List Run) : runCapStateProgram.run x = x.2 := rfl

/-- **The cuts of one run at points**: a capped fold of the step. -/
def runFoldProgram : Program (Run × List ℕ) (List Run) (prodBitEncoding runB (listBitEncoding NB)) runsB :=
  runCapStateProgram.comp ((cappedThreadFold runsB NB runStepProgram []).comp runFoldInput)

/-- Folding the run step program is folding the split. -/
theorem foldl_runStep : ∀ (zs : List ℕ) (acc : List Run),
    zs.foldl (fun s e => runStepProgram.run (s, e)) acc = zs.foldl (fun acc z => acc.flatMap (splitRun z)) acc
  | [], _ => rfl
  | z :: zs, acc => by
      rw [List.foldl_cons, List.foldl_cons, runStepProgram_run]
      exact foldl_runStep zs _

/-- The bit size of a run is the sum of the sizes of its fields with framing bits. -/
alias runB_size_eq := SymPlGH.Record.Direct.JoinProg.runB_size

/-- **The bound of the states of the cuts of one run.** -/
theorem runFoldState_size_le {a : Run} {rs : List Run} {n j : ℕ} (ha : runB.size a ≤ n) (hj : j ≤ n)
    (hp : RunParts a j rs) : runsB.size rs ≤ 100 * (n + 1) ^ 2 := by
  have h1 := listBitEncoding_size_le runB rs (20 * n + 17) fun r hr => by
    obtain ⟨-, d1, d2⟩ := hp.1 r hr
    have e1 := runB_size_eq r
    have e2 := runB_size_eq a
    have s1 := natBitEncoding_size_mono (show r.1 ≤ a.1 + a.2.1 by omega)
    have s2 := natBitEncoding_size_mono (show r.2.1 ≤ a.2.1 by omega)
    have a1 := natBitEncoding_size_add_le a.1 a.2.1
    omega
  have h2 : rs.length * (20 * n + 17 + 1) ≤ (1 + n) * (20 * n + 18) := Nat.mul_le_mul (by have := hp.2.2; omega) le_rfl
  have h3 : 2 * ((1 + n) * (20 * n + 18) + 1) ≤ 100 * (n + 1) ^ 2 := by nlinarith
  show (listBitEncoding runB).size rs ≤ _
  omega

/-- Running the program `runFoldProgram` on `(a, zs)` returns `refineRuns zs [a]`. -/
theorem runFoldProgram_run (a : Run) (zs : List ℕ) : runFoldProgram.run (a, zs) = refineRuns zs [a] := by
  have hin : (prodBitEncoding runB (listBitEncoding NB)).size (a, zs) =
      2 * runB.size a + 1 + (listBitEncoding NB).size zs := prodBitEncoding_size _ _ _
  simp only [runFoldProgram, Program.comp_run, runFoldInput_run]
  rw [cappedThreadFold_run_of_prefixBound runsB NB runStepProgram [] [a] _ zs (fun consumed remaining hc => by
    show runsB.size (consumed.foldl (fun s e => runStepProgram.run (s, e)) [a]) ≤ _
    rw [foldl_runStep]
    have hc' : consumed.length ≤ (listBitEncoding NB).size zs := by
      have := length_le_listBitEncodingSize NB zs
      have : consumed.length ≤ zs.length := by rw [hc]; simp
      omega
    have hp := foldl_splitRun_parts a consumed [a] 0 ⟨by simp, by simp, by simp⟩
    rw [Nat.zero_add] at hp
    exact runFoldState_size_le (n := (prodBitEncoding runB (listBitEncoding NB)).size (a, zs)) (by omega)
      (by omega) hp)]
  simp only [runCapStateProgram_run]
  show List.foldl (fun s e => runStepProgram.run (s, e)) [a] zs = _
  rw [foldl_runStep]
  rfl

/-- **Runs cut at points**, input `(runs, points)` (`refineRuns`). -/
def refineRunsProgram : Program (List Run × List ℕ) (List Run) (prodBitEncoding runsB (listBitEncoding NB)) runsB :=
  (flattenFramedList runB).comp ((mapFramedList runFoldProgram).comp (attachRetainedToFramedList runB (listBitEncoding NB)))

/-- Running the program `refineRunsProgram` on `(rs, zs)` returns `refineRuns zs rs`. -/
theorem refineRunsProgram_run (rs : List Run) (zs : List ℕ) : refineRunsProgram.run (rs, zs) = refineRuns zs rs := by
  simp only [refineRunsProgram, Program.comp_run, attachRetainedToFramedList_run, mapFramedList_run, flattenFramedList_run,
    List.map_map]
  rw [refineRuns_eq_flatMap, List.flatMap_def]
  congr 1
  exact List.map_congr_left fun a _ => runFoldProgram_run a zs

end SymPlGH.Record.Direct.CutGraph
