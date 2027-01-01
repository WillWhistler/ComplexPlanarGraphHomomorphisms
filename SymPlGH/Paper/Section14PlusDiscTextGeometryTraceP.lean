module

public import SymPlGH.Paper.Section14PlusDiscTextGeometryTrace
public import SymPlGH.Paper.Section14PlusDiscFamilyProgram
public import SymPlGH.Paper.Section14RecordPlusDecoProgramLinFold
public import SymPlGH.Even.Direct.Core.CoreListOps
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkParams
public import SymPlGH.Complexity.Structured.FramedListEqual

/-!
# The keys after the cups of the blocks, as a program (Lemma 14.36)

After the cups of the blocks of a string are placed, the keys of the entries (`insCupsK`) are the keys of the new bends
and the old keys, each position moved by the later insertions (`insCupsC`, `insCupsK_eq_insCupsC`). A position is moved
by one insertion with the program `traceApplyP`, and by the insertions of a list of traces with a fold whose states
grow by a bounded amount at each step (`applyTsP`); the keys after the cups are computed from the traces, the keys of
the blocks and the old keys (`insCupsCP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct
open SymPlGH.Paper.Section14Record (stepBits stepsBits wrapKeyBits linFold linFold_run)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (takeP takeP_run dropP dropP_run lengthProgram lengthProgram_run
  mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run enumProgram enumProgram_run
  zipP zipP_run revProgram revProgram_run natProgram natProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run isNatProgram isNatProgram_run addP addP_run andBP andBP_run)

/-! ## The closed form -/

/-- A position moved by the insertions with the traces `ts`, in order. -/
def applyTs (ts : List (List Step × ℕ)) (q : List Step) : List Step := ts.foldl (fun q t => traceApply t q) q

/-- **The keys after the insertions, in closed form**: the new bends, the last first, each moved by the later
insertions, then the old keys moved by all of them. -/
def insCupsC {κ : Type} (ts : List (List Step × ℕ)) (kl : List κ) (ks : List (List Step × κ)) :
    List (List Step × κ) :=
  (((ts.zip kl).mapIdx fun j p => (j, p)).reverse.map fun e => (applyTs (ts.drop (e.1 + 1)) (traceNew e.2.1), e.2.2)) ++
    ks.map fun y => (applyTs ts y.1, y.2)

theorem insCupsK_eq_insCupsC {κ : Type} (d : κ) : ∀ (ts : List (List Step × ℕ)) (kl : List κ)
    (ks : List (List Step × κ)), ts.length ≤ kl.length →
      insCupsK ts (fun j => kl.getD j d) ks = insCupsC ts kl ks
  | [], kl, ks, _ => by simp [insCupsK, insCupsC, applyTs]
  | t :: ts, [], ks, h => by simp at h
  | t :: ts, k :: kl, ks, h => by
      rw [insCupsK]
      have ih := insCupsK_eq_insCupsC d ts kl ((traceNew t, (k :: kl).getD 0 d) :: ks.map fun y =>
        (traceApply t y.1, y.2)) (by simpa using h)
      have hf : (fun j => (k :: kl).getD (j + 1) d) = (fun j => kl.getD j d) := by
        funext j; simp
      rw [hf, ih]
      simp only [insCupsC, List.zip_cons_cons, List.mapIdx_cons, List.reverse_cons, List.map_append, List.map_cons,
        List.map_nil, List.append_assoc, List.cons_append, List.nil_append, List.map_map, List.map_reverse,
        List.getD_cons_zero]
      congr 1
      · congr 1
        rw [List.mapIdx_eq_zipIdx_map, List.mapIdx_eq_zipIdx_map]
        simp only [List.map_map]
        apply List.map_congr_left
        intro e _
        simp [List.drop_succ_cons]

/-! ## Moving a position -/

theorem actPos_eq (c : ℕ) (r : List Step) :
    actPos c r = if c = 0 then [Step.tens_r, Step.tens_l] ++ r else if c = 1 then Step.tens_l :: r
      else if c = 3 ∧ r.take 1 = [Step.tens_r] then [Step.tens_r, Step.tens_r] ++ r else r := by
  rcases c with _ | _ | _ | _ | c
  · rfl
  · rfl
  · simp [actPos]
  · rcases r with _ | ⟨s, r⟩
    · simp [actPos]
    · cases s <;> simp [actPos]
  · simp [actPos]

variable {I : Type} {eI : BitEncoding I}

/-- **A position moved below the place of an insertion**, as a program. -/
def actPosP (c : Program I ℕ eI NB) (r : Program I (List Step) eI stepsBits) : Program I (List Step) eI stepsBits :=
  ifProgram (isNatProgram c 0) (appP (constant _ stepsBits [Step.tens_r, Step.tens_l]) r)
    (ifProgram (isNatProgram c 1) (SymPlGH.Evaluation.Odd.Record.EvenProg.consP (constant _ stepBits Step.tens_l) r)
      (ifProgram (andBP (isNatProgram c 3) ((equalFramedLists stepBits).comp
          ((takeP (natProgram 1) r).fanout (constant _ stepsBits [Step.tens_r]))))
        (appP (constant _ stepsBits [Step.tens_r, Step.tens_r]) r) r))

theorem actPosP_run (c : Program I ℕ eI NB) (r : Program I (List Step) eI stepsBits) (x : I) :
    (actPosP c r).run x = actPos (c.run x) (r.run x) := by
  rw [actPos_eq]
  simp only [actPosP, ifProgram_run, isNatProgram_run, appP_run, SymPlGH.Evaluation.Odd.Record.EvenProg.consP_run, constant_run, andBP_run,
    Program.comp_run, Program.fanout_run, equalFramedLists_run, takeP_run, natProgram_run, beq_iff_eq,
    Bool.and_eq_true, decide_eq_true_eq]

/-- The encoding of a trace. -/
abbrev traceBits : BitEncoding (List Step × ℕ) := prodBitEncoding stepsBits NB

/-- **A position moved by one insertion**, as a program. -/
def traceApplyP : Program ((List Step × ℕ) × List Step) (List Step) (prodBitEncoding traceBits stepsBits) stepsBits :=
  let t1 := (projectFirst stepsBits NB).comp (projectFirst traceBits stepsBits)
  let c := (projectSecond stepsBits NB).comp (projectFirst traceBits stepsBits)
  let q := projectSecond traceBits stepsBits
  ifProgram ((equalFramedLists stepBits).comp ((takeP (lengthProgram t1) q).fanout t1))
    (appP t1 (actPosP c (dropP (lengthProgram t1) q))) q

theorem traceApplyP_run (t : List Step × ℕ) (q : List Step) : traceApplyP.run (t, q) = traceApply t q := by
  simp only [traceApplyP, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    equalFramedLists_run, takeP_run, lengthProgram_run, appP_run, actPosP_run, dropP_run, traceApply, beq_iff_eq]
  by_cases h : t.1 <+: q
  · rw [if_pos h, if_pos (List.prefix_iff_eq_take.mp h).symm]
  · rw [if_neg h, if_neg (fun h' => h (List.prefix_iff_eq_take.mpr h'.symm))]

/-! ## Moving a position by a list of insertions -/

/-- The bound on the growth of a position by one insertion. -/
def actBound : ℕ := (listBitEncoding stepBits).size [Step.tens_r, Step.tens_l] + (listBitEncoding stepBits).size [Step.tens_r, Step.tens_r] +
  (listBitEncoding stepBits).size [Step.tens_l]

theorem size_app_le (x r : List Step) : (listBitEncoding stepBits).size (x ++ r) ≤ (listBitEncoding stepBits).size x + (listBitEncoding stepBits).size r := by
  have := listBitEncoding_size_append stepBits x r
  omega

theorem size_actPos_le (c : ℕ) (r : List Step) : (listBitEncoding stepBits).size (actPos c r) ≤ (listBitEncoding stepBits).size r + actBound := by
  rw [actPos_eq]
  unfold actBound
  split_ifs
  · have := size_app_le [Step.tens_r, Step.tens_l] r; omega
  · have := size_app_le [Step.tens_l] r; simp only [List.singleton_append] at this; omega
  · have := size_app_le [Step.tens_r, Step.tens_r] r; omega
  · omega

theorem size_traceApply_le (t : List Step × ℕ) (q : List Step) :
    (listBitEncoding stepBits).size (traceApply t q) ≤ (listBitEncoding stepBits).size q + actBound := by
  unfold traceApply
  split_ifs with h
  · obtain ⟨r, rfl⟩ := h
    rw [List.drop_left]
    have h1 := listBitEncoding_size_append stepBits t.1 (actPos t.2 r)
    have h2 := listBitEncoding_size_append stepBits t.1 r
    have h3 := size_actPos_le t.2 r
    omega
  · omega

/-- **A position moved by a list of insertions**, as a fold. -/
def applyTsP : Program (List Step × List (List Step × ℕ)) (List Step)
    (prodBitEncoding stepsBits (listBitEncoding traceBits)) stepsBits :=
  linFold stepsBits traceBits
    (traceApplyP.comp ((projectSecond stepsBits traceBits).fanout (projectFirst stepsBits traceBits))) 0 actBound
    (by
      intro s x
      simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, traceApplyP_run,
        zero_mul, Nat.add_zero]
      exact size_traceApply_le x s)

theorem applyTsP_run (q : List Step) (ts : List (List Step × ℕ)) : applyTsP.run (q, ts) = applyTs ts q := by
  simp only [applyTsP, linFold_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    traceApplyP_run, applyTs]

/-- The position of the new bend below the place of an insertion, as a program. -/
def actNewP (c : Program I ℕ eI NB) : Program I (List Step) eI stepsBits :=
  ifProgram (isNatProgram c 0) (constant _ stepsBits [Step.tens_l])
    (ifProgram (isNatProgram c 1) (constant _ stepsBits [Step.tens_r, Step.tens_l])
      (ifProgram (isNatProgram c 2) (constant _ stepsBits wrapStepsT)
        (ifProgram (isNatProgram c 3) (constant _ stepsBits [Step.tens_r, Step.tens_l])
          (constant _ stepsBits [Step.tens_l]))))

theorem actNewP_run (c : Program I ℕ eI NB) (x : I) : (actNewP c).run x = actNew (c.run x) := by
  simp only [actNewP, ifProgram_run, isNatProgram_run, constant_run]
  rcases c.run x with _ | _ | _ | _ | k <;> simp [actNew]

/-- **The position of the new bend of an insertion**, as a program. -/
def traceNewP (t : Program I (List Step × ℕ) eI traceBits) : Program I (List Step) eI stepsBits :=
  appP ((projectFirst stepsBits NB).comp t) (actNewP ((projectSecond stepsBits NB).comp t))

theorem traceNewP_run (t : Program I (List Step × ℕ) eI traceBits) (x : I) :
    (traceNewP t).run x = traceNew (t.run x) := by
  simp only [traceNewP, appP_run, Program.comp_run, projectFirst_run, projectSecond_run, actNewP_run, traceNew]

/-! ## The keys after the cups, as a program -/

/-- The encoding of the keys. -/
abbrev keysBits : BitEncoding (List (List Step × OccKey)) := listBitEncoding (prodBitEncoding stepsBits wrapKeyBits)

/-- The input: the traces, the keys of the blocks, the old keys. -/
abbrev insInB : BitEncoding (List (List Step × ℕ) × List OccKey × List (List Step × OccKey)) :=
  prodBitEncoding (listBitEncoding traceBits) (prodBitEncoding (listBitEncoding wrapKeyBits) keysBits)

/-- **The keys after the cups of the blocks**, from the traces, the keys of the blocks and the old keys. -/
def insCupsCP : Program (List (List Step × ℕ) × List OccKey × List (List Step × OccKey)) (List (List Step × OccKey))
    insInB keysBits :=
  let ts := projectFirst (listBitEncoding traceBits) (prodBitEncoding (listBitEncoding wrapKeyBits) keysBits)
  let kl := (projectFirst (listBitEncoding wrapKeyBits) keysBits).comp
    (projectSecond (listBitEncoding traceBits) (prodBitEncoding (listBitEncoding wrapKeyBits) keysBits))
  let ks := (projectSecond (listBitEncoding wrapKeyBits) keysBits).comp
    (projectSecond (listBitEncoding traceBits) (prodBitEncoding (listBitEncoding wrapKeyBits) keysBits))
  let entB := prodBitEncoding NB (prodBitEncoding traceBits wrapKeyBits)
  let e := entProgram (eI := insInB) entB
  let j := (projectFirst NB _).comp e
  let t := (projectFirst traceBits wrapKeyBits).comp ((projectSecond NB _).comp e)
  let k := (projectSecond traceBits wrapKeyBits).comp ((projectSecond NB _).comp e)
  let blocks := mapWithProgram (revProgram (enumProgram (zipP (0, [], 0) ts kl)))
    ((applyTsP.comp ((traceNewP t).fanout (dropP (addP j (natProgram 1)) (inProgram ts)))).fanout k)
  let ye := entProgram (eI := insInB) (prodBitEncoding stepsBits wrapKeyBits)
  let old := mapWithProgram ks
    ((applyTsP.comp (((projectFirst stepsBits wrapKeyBits).comp ye).fanout (inProgram ts))).fanout
      ((projectSecond stepsBits wrapKeyBits).comp ye))
  appP blocks old

theorem insCupsCP_run (ts : List (List Step × ℕ)) (kl : List OccKey) (ks : List (List Step × OccKey)) :
    insCupsCP.run (ts, kl, ks) = insCupsC ts kl ks := by
  simp only [insCupsCP, insCupsC, appP_run, mapWithProgram_run, revProgram_run, enumProgram_run, zipP_run,
    Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, entProgram_run, inProgram_run,
    applyTsP_run, traceNewP_run, dropP_run, addP_run, natProgram_run]

end SymPlGH.Paper.Section14Composite
