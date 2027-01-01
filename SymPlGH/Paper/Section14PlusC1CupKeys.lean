module

public import SymPlGH.Paper.Section14PlusC1CupShift
public import SymPlGH.Paper.Section14PlusC1CupData
public import SymPlGH.Paper.Section14PlusDiscTextGeometryTraceP
public import SymPlGH.Complexity.Structured.NaturalDivision

/-!
# The rows of the cups as keys (Lemma 14.36)

A row is written as a key of the key printer (`cupEncR`): its path, and the occurrence key carrying a tag (twice the
number of steps inside the local tensor for a row of a disc or a construction (C1), one more than twice the length of
its path for a row of a local tensor in its port), the kind of the entry, and the pair of its leaf in `D⁺` and its
first leaf in the written-out local tensor. The
rows of a node are the pair of key lists `cupKK`: those of its disc, and those of its construction (C1) followed by those
of its local tensor in its port. The operations on rows are operations on keys, and programs: the rows moved in `D⁺`
(`shiftK`), under a prefix (`prefK`), their first leaves moved (`keyLoff`, `keyLoffP`), the rows of a local tensor as
rows of a disc (`keyLam`, `keyLamP`), the rows moved by traces (`keyTr`, `keyTrP`), the keys of a tag (`keyTag`,
`keyTagP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run natProgram natProgram_run natPairP natPairP_run lengthProgram
  lengthProgram_run)

open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run addP addP_run isNatProgram
  isNatProgram_run)
open SymPlGH.Record.Direct.CoreProg (dropP dropP_run)

/-- The kind of a row of a cup, as a pair: the number of letters and the first letter of a cup of a string. -/
def cupPartPair : LetterPart → ℕ × ℕ
  | .cup len st => (len, st)
  | _ => (0, 0)

/-- **A row as a key** with the tag `t`. -/
def cupEncR (t : ℕ) (c : CupRow) : List Step × OccKey :=
  (c.1, (if t = 1 then 2 * c.1.length + 1 else 2 * c.2.1, [cupPartPair c.2.2.2.2], Nat.pair c.2.2.1 c.2.2.2.1))

/-- **The rows of a node as keys**: those of its disc; those of its construction (C1), then those of its local tensor
in its port. -/
def cupKK (R : List CupRow × List CupRow × List CupRow) : KK :=
  (R.1.map (cupEncR 0), R.2.1.map (cupEncR 0) ++ R.2.2.map (cupEncR 1))

/-- The keys of the tag of the parity `t`. -/
def keyTag (t : ℕ) (ks : KeyList) : KeyList := ks.filter fun e => decide (e.2.1 % 2 = t)

/-- Keys whose first leaf in the written-out local tensor moves by `v`. -/
def keyLoff (v : ℕ) (ks : KeyList) : KeyList :=
  ks.map fun e => (e.1, (e.2.1, e.2.2.1, Nat.pair (Nat.unpair e.2.2.2).1 (v + (Nat.unpair e.2.2.2).2)))

/-- The keys of a local tensor in its port as keys of the disc whose local tensor it is. -/
def keyLam (ks : KeyList) : KeyList :=
  ks.map fun e => (Step.compL :: e.1, (e.2.1 - 1, e.2.2.1, e.2.2.2))

/-- Keys of a local tensor in its port under a prefix of steps. -/
def keyPrefPort (pre : List Step) (ks : KeyList) : KeyList :=
  ks.map fun e => (pre ++ e.1, (2 * pre.length + e.2.1, e.2.2.1, e.2.2.2))

/-- Keys whose paths move by the traces `ts`. -/
def keyTr (ts : List (List Step × ℕ)) (ks : KeyList) : KeyList := ks.map fun e => (applyTs ts e.1, e.2)

theorem keyTag_enc (t t' : ℕ) (ht : t' ≤ 1) (htt : t ≤ 1) (cs : List CupRow) :
    keyTag t (cs.map (cupEncR t')) = if t' = t then cs.map (cupEncR t') else [] := by
  split_ifs with h
  · subst h
    simp only [keyTag, List.filter_map, Function.comp_def, cupEncR]
    rw [List.filter_eq_self.mpr]
    intro c _
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl <;> simp <;> omega
  · simp only [keyTag, List.filter_map, Function.comp_def, cupEncR]
    rw [List.filter_eq_nil_iff.mpr, List.map_nil]
    intro c _
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp htt with rfl | rfl <;> simp_all <;> omega

theorem keyTag_cupKK_port (R : List CupRow × List CupRow × List CupRow) :
    keyTag 1 (cupKK R).2 = R.2.2.map (cupEncR 1) := by
  simp only [cupKK, keyTag, List.filter_append]
  rw [← keyTag, ← keyTag, keyTag_enc _ _ (by omega) (by omega), keyTag_enc _ _ (by omega) (by omega)]; simp

theorem keyTag_cupKK_body (R : List CupRow × List CupRow × List CupRow) :
    keyTag 0 (cupKK R).2 = R.2.1.map (cupEncR 0) := by
  simp only [cupKK, keyTag, List.filter_append]
  rw [← keyTag, ← keyTag, keyTag_enc _ _ (by omega) (by omega), keyTag_enc _ _ (by omega) (by omega)]; simp

theorem shiftK_enc (u t : ℕ) (cs : List CupRow) :
    shiftK u (cs.map (cupEncR t)) = (cupShiftR u cs).map (cupEncR t) := by
  simp [shiftK, cupShiftR, cupEncR, shiftWrapKey]

theorem prefK_enc (pre : List Step) (cs : List CupRow) :
    prefK pre (cs.map (cupEncR 0)) = (cupPrefR pre cs).map (cupEncR 0) := by
  simp [prefK, cupPrefR, cupEncR]

theorem keyPrefPort_enc (pre : List Step) (cs : List CupRow) :
    keyPrefPort pre (cs.map (cupEncR 1)) = (cupPrefR pre cs).map (cupEncR 1) := by
  simp only [keyPrefPort, cupPrefR, List.map_map]
  apply List.map_congr_left
  intro c _
  simp only [Function.comp_apply, cupEncR, if_true, List.length_append, Prod.mk.injEq, and_true, true_and]
  omega

theorem keyLoff_enc (v t : ℕ) (cs : List CupRow) :
    keyLoff v (cs.map (cupEncR t)) = (cupLoffR v cs).map (cupEncR t) := by
  simp [keyLoff, cupLoffR, cupEncR]

theorem keyLam_enc (cs : List CupRow) : keyLam (cs.map (cupEncR 1)) = (cupLamR cs).map (cupEncR 0) := by
  simp [keyLam, cupLamR, cupEncR]

theorem keyTr_enc (ts : List (List Step × ℕ)) (cs : List CupRow) :
    keyTr ts (cs.map (cupEncR 0)) = (cs.map fun c => (applyTs ts c.1, c.2)).map (cupEncR 0) := by
  simp [keyTr, cupEncR]

section Programs

variable {J : Type} {eJ : BitEncoding J}

abbrev keyB : BitEncoding (List Step × OccKey) := prodBitEncoding stepsBits wrapKeyBits

/-- The keys of the tag `t`, as a program. -/
def keyTagP (t : ℕ) (ks : Program J KeyList eJ geomKeysBits) : Program J KeyList eJ geomKeysBits :=
  CoreProg.filterWithProgram ks (isNatProgram ((projectSecond NB NB).comp (naturalDivMod.comp
    (((projectFirst NB _).comp ((projectSecond stepsBits wrapKeyBits).comp (entProgram keyB))).fanout
      (constant _ NB 2)))) t)

theorem keyTagP_run (t : ℕ) (ks : Program J KeyList eJ geomKeysBits) (x : J) :
    (keyTagP t ks).run x = keyTag t (ks.run x) := by
  rw [keyTagP, CoreProg.filterWithProgram_run, keyTag]
  congr 1

/-- Keys whose first leaf moves by `v`, as a program. -/
def keyLoffP (v : Program J ℕ eJ NB) (ks : Program J KeyList eJ geomKeysBits) : Program J KeyList eJ geomKeysBits :=
  let e := entProgram (eI := eJ) keyB
  let k := (projectSecond stepsBits wrapKeyBits).comp e
  let pr := unpairProgram.comp ((projectSecond _ NB).comp ((projectSecond NB _).comp k))
  mapWithProgram ks (((projectFirst stepsBits wrapKeyBits).comp e).fanout (((projectFirst NB _).comp k).fanout
    (((projectFirst _ NB).comp ((projectSecond NB _).comp k)).fanout
      (natPairP ((projectFirst NB NB).comp pr) (addP (inProgram v) ((projectSecond NB NB).comp pr))))))

theorem keyLoffP_run (v : Program J ℕ eJ NB) (ks : Program J KeyList eJ geomKeysBits) (x : J) :
    (keyLoffP v ks).run x = keyLoff (v.run x) (ks.run x) := by
  simp only [keyLoffP, keyLoff, mapWithProgram_run, Program.fanout_run, Program.comp_run, entProgram_run,
    projectFirst_run, projectSecond_run, unpairProgram_run, natPairP_run, addP_run, inProgram_run]

/-- The keys of a local tensor in its port as keys of a disc, as a program. -/
def keyLamP (ks : Program J KeyList eJ geomKeysBits) : Program J KeyList eJ geomKeysBits :=
  let e := entProgram (eI := eJ) keyB
  let path := (projectFirst stepsBits wrapKeyBits).comp e
  let k := (projectSecond stepsBits wrapKeyBits).comp e
  mapWithProgram ks ((SymPlGH.Evaluation.Odd.Record.EvenProg.consP (constant _ stepBits Step.compL) path).fanout
    ((SymPlGH.Evaluation.Odd.Record.EvenProg.subP ((projectFirst NB _).comp k) (natProgram 1)).fanout
      ((projectSecond NB _).comp k)))

theorem keyLamP_run (ks : Program J KeyList eJ geomKeysBits) (x : J) :
    (keyLamP ks).run x = keyLam (ks.run x) := by
  simp only [keyLamP, keyLam, mapWithProgram_run, Program.fanout_run, Program.comp_run, entProgram_run,
    projectFirst_run, projectSecond_run, SymPlGH.Evaluation.Odd.Record.EvenProg.consP_run, constant_run,
    natProgram_run, SymPlGH.Evaluation.Odd.Record.EvenProg.subP_run]

/-- Keys of a local tensor in its port under a prefix, as a program. -/
def keyPrefPortP (pre : List Step) (ks : Program J KeyList eJ geomKeysBits) : Program J KeyList eJ geomKeysBits :=
  let e := entProgram (eI := eJ) keyB
  let path := (projectFirst stepsBits wrapKeyBits).comp e
  let k := (projectSecond stepsBits wrapKeyBits).comp e
  mapWithProgram ks ((appP (constant _ stepsBits pre) path).fanout
    ((addP (natProgram (2 * pre.length)) ((projectFirst NB _).comp k)).fanout ((projectSecond NB _).comp k)))

theorem keyPrefPortP_run (pre : List Step) (ks : Program J KeyList eJ geomKeysBits) (x : J) :
    (keyPrefPortP pre ks).run x = keyPrefPort pre (ks.run x) := by
  simp only [keyPrefPortP, keyPrefPort, mapWithProgram_run, Program.fanout_run, Program.comp_run, entProgram_run,
    projectFirst_run, projectSecond_run, constant_run, natProgram_run, appP_run, addP_run]

/-- Keys whose paths move by traces, as a program. -/
def keyTrP (ts : Program J (List (List Step × ℕ)) eJ (listBitEncoding traceBits))
    (ks : Program J KeyList eJ geomKeysBits) : Program J KeyList eJ geomKeysBits :=
  let e := entProgram (eI := eJ) keyB
  mapWithProgram ks ((applyTsP.comp (((projectFirst stepsBits wrapKeyBits).comp e).fanout (inProgram ts))).fanout
    ((projectSecond stepsBits wrapKeyBits).comp e))

theorem keyTrP_run (ts : Program J (List (List Step × ℕ)) eJ (listBitEncoding traceBits))
    (ks : Program J KeyList eJ geomKeysBits) (x : J) : (keyTrP ts ks).run x = keyTr (ts.run x) (ks.run x) := by
  simp only [keyTrP, keyTr, mapWithProgram_run, Program.fanout_run, Program.comp_run, entProgram_run,
    projectFirst_run, projectSecond_run, inProgram_run, applyTsP_run]

end Programs

end SymPlGH.Paper.Section14Composite
