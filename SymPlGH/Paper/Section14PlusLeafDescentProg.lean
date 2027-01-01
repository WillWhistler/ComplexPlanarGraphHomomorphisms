module

public import SymPlGH.Paper.Section14PlusLeafDescent
public import SymPlGH.Paper.Section14RecordPlusDecoProgramLinFold
public import SymPlGH.Paper.Section14RecordProgramBits
public import SymPlGH.Even.Direct.Compile.CompileProgramWindowsFold
public import SymPlGH.Even.Direct.Core.CoreListOps
public import SymPlGH.Even.Direct.Core.CoreNesting
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProgramBasics
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.FramedListCons
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.Constant

/-!
# The descent to the leaf of a letter, as a program (Lemma 14.47)

The descent `leafDescOf` from a node and a position of a word program with the lengths of its words is a fold over
the entries of the nodes from the last one down (`descEntriesP`), one step at each entry (`descStepP`). A step grows
the encoded state by a bounded multiple of the size of its entry, so the fold is a program (`linFold`), and so is the
descent (`leafDescP`, `leafDescP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Decorations

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.NativeOwner
  SymPlGH.Paper.Section14Record
open SymPlGH.Record.Direct.CompileProg (CodeB wordNodeCodeProgram wordNodeCodeProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run idxsProgram idxsProgram_run entProgram
  entProgram_run inProgram inProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run)

/-- The encoding of a state of the descent. -/
abbrev descStateB : BitEncoding DescState :=
  prodBitEncoding NB (prodBitEncoding NB (listBitEncoding (prodBitEncoding NB NB)))

/-- The encoding of an entry of the descent. -/
abbrev descEntryB : BitEncoding DescEntry := prodBitEncoding NB (prodBitEncoding CodeB NB)

/-! ## One step -/

section Step

variable {I : Type} {eI : BitEncoding I}

/-- The choice between two states by a test. -/
def descSel (c : Program I Bool eI boolBitEncoding) (a b : Program I DescState eI descStateB) :
    Program I DescState eI descStateB :=
  (selectByBool descStateB).comp (c.fanout (a.fanout b))

theorem descSel_run (c : Program I Bool eI boolBitEncoding) (a b : Program I DescState eI descStateB) (i : I) :
    (descSel c a b).run i = if c.run i then a.run i else b.run i := by
  simp [descSel]

/-- The state at the node `n` and the position `q` with the slot `(k, c)` prepended to the slots `acc`. -/
def descMk (n q k : Program I ℕ eI NB) (acc : Program I (List (ℕ × ℕ)) eI (listBitEncoding (prodBitEncoding NB NB)))
    (c : ℕ) : Program I DescState eI descStateB :=
  n.fanout (q.fanout ((consFramedList (prodBitEncoding NB NB)).comp ((k.fanout (constant eI NB c)).fanout acc)))

theorem descMk_run (n q k : Program I ℕ eI NB)
    (acc : Program I (List (ℕ × ℕ)) eI (listBitEncoding (prodBitEncoding NB NB))) (c : ℕ) (i : I) :
    (descMk n q k acc c).run i = (n.run i, q.run i, (k.run i, c) :: acc.run i) := by
  simp [descMk]

end Step

/-- The encoding of a state with an entry. -/
local notation "𝐒𝐄" => prodBitEncoding descStateB descEntryB

/-- **One step of the descent, as a program.** -/
def descStepP : Program (DescState × DescEntry) DescState 𝐒𝐄 descStateB :=
  let s := projectFirst descStateB descEntryB
  let e := projectSecond descStateB descEntryB
  let i := (projectFirst NB _).comp s
  let p := (projectFirst NB _).comp ((projectSecond NB _).comp s)
  let acc := (projectSecond NB _).comp ((projectSecond NB _).comp s)
  let k := (projectFirst NB _).comp e
  let cd := (projectFirst CodeB NB).comp ((projectSecond NB _).comp e)
  let t := (projectFirst NB _).comp cd
  let x := (projectFirst NB NB).comp ((projectSecond NB _).comp cd)
  let y := (projectSecond NB NB).comp ((projectSecond NB _).comp cd)
  let lx := (projectSecond CodeB NB).comp ((projectSecond NB _).comp e)
  descSel (equal.comp (i.fanout k))
    (descSel (equal.comp (t.fanout (constant 𝐒𝐄 NB 3)))
      (descSel (lessThan.comp (x.fanout k))
        (descSel (lessThan.comp (p.fanout lx)) (descMk x p k acc 0)
          (descMk y (subtract.comp (p.fanout lx)) k acc 1))
        (descMk y p k acc 1))
      (descSel (equal.comp (t.fanout (constant 𝐒𝐄 NB 4)))
        (descMk x (subtract.comp ((subtract.comp (lx.fanout (constant 𝐒𝐄 NB 1))).fanout p)) k acc 0) s))
    s

theorem descStepP_run (s : DescState) (e : DescEntry) : descStepP.run (s, e) = descStep s e := by
  obtain ⟨i, p, acc⟩ := s
  obtain ⟨k, ⟨t, x, y⟩, lx⟩ := e
  simp only [descStepP, descSel_run, descMk_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, equal_run, lessThan_run, subtract_run, constant_run, decide_eq_true_eq]
  rfl

/-- **A step grows the state by at most six times the size of its entry and ten.** -/
theorem descStep_size (s : DescState) (e : DescEntry) :
    descStateB.size (descStep s e) ≤ descStateB.size s + 6 * descEntryB.size e + 10 := by
  obtain ⟨i, p, acc⟩ := s
  obtain ⟨k, ⟨t, x, y⟩, lx⟩ := e
  have h0 : natBitEncoding.size 0 ≤ 1 := by rw [natBitEncoding_size_eq_natSize]; simp
  have h1 : natBitEncoding.size 1 ≤ 1 := by rw [natBitEncoding_size_eq_natSize]; simp
  have hs1 : natBitEncoding.size (p - lx) ≤ natBitEncoding.size p := natBitEncoding_size_mono (Nat.sub_le _ _)
  have hs2 : natBitEncoding.size (lx - 1 - p) ≤ natBitEncoding.size lx :=
    natBitEncoding_size_mono (by omega)
  unfold descStep
  simp only [prodBitEncoding_size]
  split_ifs <;> simp only [prodBitEncoding_size, listBitEncoding_size_cons', SymPlGH.Paper.Section14Record.NB,
    SymPlGH.Record.Direct.CompileProg.NB] at * <;> omega

/-! ## The entries and the fold -/

/-- The encoding of a word program with the lengths of its words. -/
local notation "𝐖𝐋" => prodBitEncoding programBits (listBitEncoding NB)

/-- **The entries of the descent, as a program**: the entries of the nodes from the last one down. -/
def descEntriesP : Program (WordProgram × List ℕ) (List DescEntry) 𝐖𝐋 (listBitEncoding descEntryB) :=
  let wsP := projectFirst programBits (listBitEncoding NB)
  let lensP := projectSecond programBits (listBitEncoding NB)
  let L : Program (ℕ × (WordProgram × List ℕ)) ℕ (prodBitEncoding NB 𝐖𝐋) NB :=
    (lengthFramedList wordNodeBits).comp (inProgram wsP)
  let k := subtract.comp ((subtract.comp (L.fanout (constant _ NB 1))).fanout (entProgram NB))
  let code := wordNodeCodeProgram.comp (getDP k (inProgram wsP) .empty)
  mapWithProgram ((idxsProgram wordNodeBits).comp wsP)
    (k.fanout (code.fanout (getDP ((projectFirst NB NB).comp ((projectSecond NB _).comp code)) (inProgram lensP) 0)))

theorem map_range_sub_one {α : Type} (f : ℕ → α) (n : ℕ) :
    (List.range n).map (fun j => f (n - 1 - j)) = (List.range n).reverse.map f := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.getElem_map, List.getElem_range, List.getElem_reverse, List.length_range]

theorem descEntriesP_run (ws : WordProgram) (lens : List ℕ) :
    descEntriesP.run (ws, lens) = (List.range ws.length).reverse.map (descEntry ws lens) := by
  simp only [descEntriesP, mapWithProgram_run, Program.comp_run, Program.fanout_run, idxsProgram_run,
    projectFirst_run, projectSecond_run, inProgram_run, entProgram_run, lengthFramedList_run, subtract_run,
    constant_run, getDP_run, wordNodeCodeProgram_run]
  rw [← map_range_sub_one]
  rfl

/-- The encoding of the input of the descent: a word program with the lengths of its words, a node and a
position. -/
local notation "𝐃𝐈" => prodBitEncoding 𝐖𝐋 (prodBitEncoding NB NB)

/-- **The descent to the leaf of a letter, as a program** (Lemma 14.47). -/
def leafDescP : Program ((WordProgram × List ℕ) × (ℕ × ℕ)) DescState 𝐃𝐈 descStateB :=
  (linFold descStateB descEntryB descStepP 6 10 (fun s e => by rw [descStepP_run]; exact descStep_size s e)).comp
    ((((projectFirst NB NB).comp (projectSecond 𝐖𝐋 _)).fanout
        (((projectSecond NB NB).comp (projectSecond 𝐖𝐋 _)).fanout (constant 𝐃𝐈 _ []))).fanout
      (descEntriesP.comp (projectFirst 𝐖𝐋 _)))

theorem leafDescP_run (ws : WordProgram) (lens : List ℕ) (w p : ℕ) :
    leafDescP.run ((ws, lens), (w, p)) = leafDescOf ws lens w p := by
  simp only [leafDescP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, constant_run,
    descEntriesP_run, linFold_run, descStepP_run]
  rfl

end SymPlGH.Paper.Decorations
