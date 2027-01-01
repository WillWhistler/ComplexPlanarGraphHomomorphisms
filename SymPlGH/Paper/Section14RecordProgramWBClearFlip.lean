module

public import SymPlGH.Paper.Section14RecordProgramWBClearWrapPass

/-!
# The crossing on a stem read by the passage, by a machine (proof of Theorem 14.10, `Clearing`)

The tree of the vertex at a root (`wbTreeAtP`); the crossing on its stem, when it is by the inverse passage, read off
the first tokens of the tree (`stemInv_eq_code`, `stemInvP`); the crossing re-read on a new node for the dual of its
string (`flipCrossingP`, from `flipKeyP`); and `flipStemP`, which computes `Record.flipStem` on every input
(`flipStemP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run eqP eqP_run mapWithProgram mapWithProgram_run entProgram
  entProgram_run inProgram inProgram_run flatMapWithProgram flatMapWithProgram_run bandProgram bandProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run isNatProgram isNatProgram_run)

/-! ## The crossing on the stem, from the tokens -/

/-- The key and the node of a crossing by the inverse passage on the stem, read off the first tokens of a tree. -/
def stemOfCode (c : List ℕ) : Option (ℕ × ℕ) :=
  if c.getD 0 9 = 0 then
    (if c.getD 1 9 = 0 then none
      else if c.getD 2 9 = 1 ∧ c.getD 5 9 = 1 then some (c.getD 3 9, c.getD 4 9) else none)
  else if c.getD 0 9 = 1 ∧ c.getD 3 9 = 1 then some (c.getD 1 9, c.getD 2 9) else none

theorem stemInv_eq_code (r : Record) (j : ℕ) : r.stemInv j = stemOfCode (r.wbTreeAt j).code := by
  unfold Record.stemInv Record.stemAt
  rcases r.wbTreeAt j with ⟨_ | ⟨T, rest⟩⟩ | ⟨κ, p, inv, c⟩ | ⟨a, b, c, d⟩ | c
  · simp [stemOfCode, RTree.code, RForest.length]
  · rcases T with ⟨cs⟩ | ⟨κ, p, inv, c⟩ | ⟨a, b, c, d⟩ | c
    · simp [stemOfCode, RTree.code, RForest.code, RForest.length]
    · cases inv <;> simp [stemOfCode, RTree.code, RForest.code, RForest.length]
    · simp [stemOfCode, RTree.code, RForest.code, RForest.length]
    · simp [stemOfCode, RTree.code, RForest.code, RForest.length]
  · cases inv <;> simp [stemOfCode, RTree.code]
  · simp [stemOfCode, RTree.code]
  · simp [stemOfCode, RTree.code]

section Gen

variable {J : Type} {eJ : BitEncoding J} (r : Program J Record eJ recordData)

/-- **The vertex tree of the root `root`** (`Record.wbTreeAt`). -/
def wbTreeAtP (root : Program J ℕ eJ NB) : Program J RTree eJ rtreeBits :=
  let l := flatMapWithProgram (vertexTreesP r) (ifProgram (eqP ((projectFirst NB rtreeBits).comp (entProgram vtreeBits)) (inProgram root))
    (singleProgram ((projectSecond NB rtreeBits).comp (entProgram vtreeBits))) (constant _ (listBitEncoding rtreeBits) []))
  ifProgram (isNatProgram (lengthProgram l) 0) (constant _ rtreeBits (.corner 0)) (getDP (natProgram 0) l (.corner 0))

theorem flatMap_ite_map_eq {α β : Type} (p : α → Bool) (f : α → β) : ∀ l : List α,
    (l.flatMap fun a => if p a then [f a] else []) = (l.filter p).map f
  | [] => rfl
  | a :: l => by
      rw [List.flatMap_cons, List.filter_cons, flatMap_ite_map_eq p f l]
      cases p a <;> rfl

@[simp] theorem wbTreeAtP_run (root : Program J ℕ eJ NB) (y : J) :
    (wbTreeAtP r root).run y = (r.run y).wbTreeAt (root.run y) := by
  have hl : (flatMapWithProgram (vertexTreesP r) (ifProgram (eqP ((projectFirst NB rtreeBits).comp (entProgram vtreeBits)) (inProgram root))
      (singleProgram ((projectSecond NB rtreeBits).comp (entProgram vtreeBits)))
      (constant _ (listBitEncoding rtreeBits) []))).run y =
      ((r.run y).vertexTrees.filter fun w => decide (w.1 = root.run y)).map Prod.snd := by
    simp only [flatMapWithProgram_run, vertexTreesP_run, ifProgram_run, eqP_run, Program.comp_run, Function.comp_apply,
      projectFirst_run, entProgram_run, inProgram_run, singleProgram_run, projectSecond_run, constant_run]
    exact flatMap_ite_map_eq _ _ _
  unfold Record.wbTreeAt
  rw [← List.head?_filter]
  simp only [wbTreeAtP, ifProgram_run, isNatProgram_run, lengthProgram_run, hl, constant_run, getDP_run, natProgram_run]
  generalize (r.run y).vertexTrees.filter (fun w => decide (w.1 = root.run y)) = L
  cases L <;> simp

/-- **The crossing by the inverse passage on the stem at the root `j`** (`Record.stemInv`). -/
def stemInvP (root : Program J ℕ eJ NB) : Program J (Option (ℕ × ℕ)) eJ (optionBitEncoding (prodBitEncoding NB NB)) :=
  let c := rtreeCodeP (wbTreeAtP r root)
  let g : ℕ → Program J ℕ eJ NB := fun n => getDP (natProgram n) c 9
  let none' : Program J (Option (ℕ × ℕ)) eJ (optionBitEncoding (prodBitEncoding NB NB)) := constant _ _ none
  ifProgram (isNatProgram (g 0) 0)
    (ifProgram (isNatProgram (g 1) 0) none'
      (ifProgram (bandProgram (isNatProgram (g 2) 1) (isNatProgram (g 5) 1)) ((optionSome _).comp ((g 3).fanout (g 4))) none'))
    (ifProgram (bandProgram (isNatProgram (g 0) 1) (isNatProgram (g 3) 1)) ((optionSome _).comp ((g 1).fanout (g 2))) none')

@[simp] theorem stemInvP_run (root : Program J ℕ eJ NB) (y : J) :
    (stemInvP r root).run y = (r.run y).stemInv (root.run y) := by
  rw [stemInv_eq_code]
  simp only [stemInvP, ifProgram_run, isNatProgram_run, getDP_run, natProgram_run, rtreeCodeP_run, wbTreeAtP_run, constant_run,
    bandProgram_run, Program.comp_run, Function.comp_apply, optionSome_run, Program.fanout_run, stemOfCode]
  split_ifs <;> simp_all

/-- An item of a side of the crossing `κ` names the node `p'` (`renameItem`). -/
def renameItemP {I : Type} {eI : BitEncoding I} (it : Program I RItem eI ritemBits) (κ p' : Program I ℕ eI NB) :
    Program I RItem eI ritemBits :=
  ifProgram (bandProgram (eqP (itKeyP it) κ) ((optionIsSome BB).comp (itSideP it))) (ritemP (itKeyP it) (itSideP it) p') it

@[simp] theorem renameItemP_run {I : Type} {eI : BitEncoding I} (it : Program I RItem eI ritemBits)
    (κ p' : Program I ℕ eI NB) (y : I) :
    (renameItemP it κ p').run y = renameItem (κ.run y) (p'.run y) (it.run y) := by
  unfold renameItem
  by_cases h1 : (it.run y).key = κ.run y <;> cases h2 : (it.run y).side.isSome <;>
    simp [renameItemP, h1, h2]

variable (κ p : Program J ℕ eJ NB)

/-- **The crossing `κ` on the node `p` read by the passage** on a new node for the dual (`Record.flipCrossing`). -/
def flipCrossingP : Program J Record eJ recordData :=
  let n := lengthProgram (programP r)
  let vt := entProgram (eI := eJ) vtreeBits
  let st := entProgram (eI := eJ) stretchBits
  let ht := entProgram (eI := prodBitEncoding stretchBits eJ) (prodBitEncoding BB rtreeBits)
  let fc := entProgram (eI := eJ) faceBits
  let es := entProgram (eI := prodBitEncoding faceBits eJ) (listBitEncoding ritemBits)
  let it := entProgram (eI := prodBitEncoding (listBitEncoding ritemBits) (prodBitEncoding faceBits eJ)) ritemBits
  recordP (graphP r)
    (mapWithProgram (vertexTreesP r) (((projectFirst NB rtreeBits).comp vt).fanout
      (flipKeyP ((projectSecond NB rtreeBits).comp vt) (inProgram κ) (inProgram n))))
    (mapWithProgram (stretchesP r) (((projectFirst NB _).comp st).fanout
      (mapWithProgram ((projectSecond NB _).comp st) (((projectFirst BB rtreeBits).comp ht).fanout
        (flipKeyP ((projectSecond BB rtreeBits).comp ht) (inProgram (inProgram κ)) (inProgram (inProgram n)))))))
    (mapWithProgram (facesP r) ((faceDartsP fc).fanout ((mapWithProgram (faceEntriesP fc)
      (mapWithProgram es (renameItemP it (inProgram (inProgram (inProgram κ))) (inProgram (inProgram (inProgram n)))))).fanout (faceContentP fc))))
    (appP (programP r) (singleProgram (dualNodeP p))) (exprsP r) (formsP r) (qP r)

@[simp] theorem flipCrossingP_run (y : J) :
    (flipCrossingP r κ p).run y = (r.run y).flipCrossing (κ.run y) (p.run y) := by
  simp only [flipCrossingP, recordP_run, graphP_run, mapWithProgram_run, vertexTreesP_run, Program.fanout_run,
    Program.comp_run, Function.comp_apply, projectFirst_run, projectSecond_run, entProgram_run, flipKeyP_run, inProgram_run,
    lengthProgram_run, programP_run, stretchesP_run, facesP_run, faceDartsP_run, faceEntriesP_run, renameItemP_run,
    faceContentP_run, appP_run, singleProgram_run, dualNodeP_run, exprsP_run, formsP_run, qProgram_run]
  rfl

variable (root : Program J ℕ eJ NB)

/-- **The crossing on the stem at the root read by the passage** (`Record.flipStem`), by a machine. -/
def flipStemP : Program J Record eJ recordData :=
  let o := stemInvP r root
  let x := (optionGetD (prodBitEncoding NB NB) (0, 0)).comp o
  ifProgram ((optionIsSome _).comp o) (flipCrossingP r ((projectFirst NB NB).comp x) ((projectSecond NB NB).comp x)) r

@[simp] theorem flipStemP_run (y : J) : (flipStemP r root).run y = (r.run y).flipStem (root.run y) := by
  unfold Record.flipStem
  rcases h : (r.run y).stemInv (root.run y) with _ | ⟨a, b⟩
  · simp [flipStemP, h]
  · simp [flipStemP, h]

end Gen

end SymPlGH.Paper.Section14Record
