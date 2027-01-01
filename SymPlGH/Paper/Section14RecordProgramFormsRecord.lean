module

public import SymPlGH.Paper.Section14RecordProgramFormsTrace

/-!
# The record of `D₀` with forms in polynomial time (Lemma 14.21, proof of Lemma 14.23)

The bank wires of the entrance are computed from the tables (`tBanksP`, `tBanksP_seed`); with them the program with
its bank leaves and the faces, expressions and forms (`tEntranceFormsP`). Read through the tables of the input, this
is the record of `D₀` with the base-vector forms of its contents (`entranceFormsProgram`,
`entranceFormsProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Decision.Even.Open
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run lengthProgram lengthProgram_run flatMapWithProgram flatMapWithProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run)

section Machine

variable {C : EntranceCodes} {w : Bool → List ℕ → ℕ → ℕ} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} {ops : KitFormOps K Kt letters bank Gen} {B : EntranceBoxData}
  (M : EntranceFormMachines C w K ops B)

/-- The bank wires of the content of the face of a dart. -/
def faceTraceP : Program DartIn (List ℕ) dartInBits LNB :=
  juxtsTraceP M facePairsP (0, 0) (facePairPFT M) (emptyFacePFT C)

theorem faceTraceP_run (wd : ℕ → Word) (d : ℕ) (b : BoardIn)
    (hw : ∀ p ∈ facePairsP.run (d, b), (pairPFT M).WordsAt wd (p, b)) :
    (faceTraceP M).run (d, b) = (tFaceF C B w b d).trace ops wd := by
  rw [faceTraceP, juxtsTraceP_run M _ _ _ _ wd]
  · rw [tFaceF, tPairsFs_eq, facePairsP_run, List.map_map]
    simp only [Function.comp_def, facePairPFT, PFTree.eval_comap, pairPFT_eval, Program.fanout_run,
      projectFirst_run, Program.comp_run, projectSecond_run, emptyFacePFT, PFTree.eval, constant_run,
      SymPlGH.Record.Direct.CoreProg.natProgram_run]
  · intro p hp
    rw [facePairPFT, PFTree.wordsAt_comap]
    exact hw p hp
  · trivial

/-- **The bank wires of the entrance from the tables.** -/
def tBanksP : Program BoardIn (List ℕ) boardInBits LNB :=
  flatMapWithProgram (indicesP startsP) ((faceTraceP M).comp (startAtP.fanout posB))

theorem tBanksP_run (wd : ℕ → Word) (b : BoardIn) (hW : FacesWordsAt M wd b) :
    (tBanksP M).run b = ((tStarts b).map fun d => (tFaceF C B w b d).trace ops wd).flatten := by
  simp only [tBanksP, flatMapWithProgram_run, indicesP_run, startsP_run, List.flatMap_def, Program.comp_run,
    Function.comp_apply, Program.fanout_run, startAtP_run, projectSecond_run]
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [faceTraceP_run M wd _ b (hW i (by simpa using h1))]
  congr 2
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h1)]
  rfl

/-- A letter of the program with its orientation read by a machine. -/
def letterOfProgram {J : Type} {eJ : BitEncoding J} (a : Program J (ℕ × Bool) eJ (prodBitEncoding NB BB)) :
    Program J (WordNode ℕ ℕ) eJ wordNodeBits :=
  ifProgram ((projectSecond NB BB).comp a) (letterP ((projectFirst NB BB).comp a) true)
    (letterP ((projectFirst NB BB).comp a) false)

@[simp] theorem letterOfProgram_run {J : Type} {eJ : BitEncoding J} (a : Program J (ℕ × Bool) eJ (prodBitEncoding NB BB))
    (j : J) : (letterOfProgram a).run j = .letter (a.run j).1 (a.run j).2 := by
  simp only [letterOfProgram, ifProgram_run]
  split
  · next h => change (a.run j).2 = true at h; rw [letterP_run, h]; rfl
  · next h =>
      change ¬ (a.run j).2 = true at h
      rw [letterP_run, Bool.eq_false_iff.2 h]; rfl

/-- The program of the entrance with the leaves of the bank wires. -/
def tFormsProgramP : Program BoardIn WordProgram boardInBits programBits :=
  appP (tProgramP M.toEntranceMachines) (mapWithProgram (tBanksP M) (letterOfProgram (M.wire.comp (projectFirst NB boardInBits))))

/-- The first node of the bank leaves. -/
def tBankBaseP : Program BoardIn ℕ boardInBits NB := lengthProgram (tProgramP M.toEntranceMachines)

/-- **The machine of the record with forms from the tables.** -/
def tEntranceFormsP : Program BoardIn Record boardInBits recordData :=
  recordP tGraphP (tTreesP M.toEntranceMachines) (constant _ _ []) (tFormsFacesP M (tBanksP M) (tBankBaseP M))
    (tFormsProgramP M) (tFormsExprsP M (tBanksP M) (tBankBaseP M)) (tFormsFormsP M (tBanksP M) (tBankBaseP M)) tQP

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}

/-- **The machine of the entrance with forms** (Lemma 14.21): the record with forms of the tables of the input. -/
def entranceFormsProgram : Program (Input D) Record (InputBits D) recordData :=
  (tEntranceFormsP M).comp seedInputProgram

end Machine

section Run

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
variable {C : EntranceCodes} {w : Bool → List ℕ → ℕ → ℕ} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} {ops : KitFormOps K Kt letters bank Gen} {B : EntranceBoxData}
  (M : EntranceFormMachines C w K ops B) (x : Input D)

/-- **The bank wires of the tables of an instance are those of the entrance.** -/
theorem tBanksP_seed : (tBanksP M).run (seedTables x) = entranceBanks C x (siteWeight x w) ops B := by
  rw [tBanksP_run M (atWd x (C := C) (w := w)) _ (facesWordsAt_seed M x (siteWords_at x)), entranceBanks_eq,
    tStarts_seed, List.map_map]
  congr 1
  exact List.map_congr_left fun d _ => by
    simp only [Function.comp_apply, tFaceF_seed]

/-- **The machine of the entrance with forms writes the record of `D₀` with forms** (Lemma 14.21), with the bank
wires of the entrance. -/
theorem entranceFormsProgram_run :
    (entranceFormsProgram M).run x =
      entranceWithForms C x (siteWeight x w) ops B (entranceBanks C x (siteWeight x w) ops B) := by
  set banks := entranceBanks C x (siteWeight x w) ops B
  have hE := tEntrance_seed C x w
  have hg : (tEntrance C w (seedTables x)).graph = (entranceAt C x (siteWeight x w)).graph := congrArg Record.graph hE
  have hv : (tEntrance C w (seedTables x)).vertexTrees = (entranceAt C x (siteWeight x w)).vertexTrees :=
    congrArg Record.vertexTrees hE
  have hp : (tEntrance C w (seedTables x)).program = (entranceAt C x (siteWeight x w)).program :=
    congrArg Record.program hE
  have hq : (tEntrance C w (seedTables x)).q = (entranceAt C x (siteWeight x w)).q := congrArg Record.q hE
  have hb := tBanksP_seed M x
  have hW := facesWordsAt_seed M x (siteWords_base x banks (C := C) (w := w) (K := K))
  have hbase : (tBankBaseP M).run (seedTables x) = bankBase C x (siteWeight x w) := by
    simp only [tBankBaseP, lengthProgram_run, tProgramP_run, bankBase]
    exact congrArg List.length hp
  rw [entranceFormsProgram, Program.comp_run, seedInputProgram_run_tables, entranceWithForms_tables]
  simp only [tEntranceFormsP, recordP_run, tGraphP_run, tTreesP_run, constant_run, tQP_run]
  rw [tFormsFacesP_run (tBanksP M) (tBankBaseP M) hW, tFormsExprsP_run (tBanksP M) (tBankBaseP M) hW,
    tFormsFormsP_run (tBanksP M) (tBankBaseP M) hW, hb, hbase]
  have hprog : (tFormsProgramP M).run (seedTables x) = (entranceBase C x (siteWeight x w) K banks).program := by
    simp only [tFormsProgramP, appP_run, mapWithProgram_run, letterOfProgram_run, Program.comp_run, Function.comp_apply,
      projectFirst_run, M.wire_run, tProgramP_run, hb]
    exact congrArg (· ++ _) hp
  rw [hprog]
  simp only [tEntrance] at hg hv hq
  rw [hg, hv, hq]
  rfl

end Run

end SymPlGH.Paper.Section14Record
