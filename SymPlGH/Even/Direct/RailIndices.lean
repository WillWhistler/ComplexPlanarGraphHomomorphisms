module

public import SymPlGH.Even.Direct.RetainedAtProgram

/-!
# The letters off the rails of a node by their numbers

Lemmas 14.34 and 14.37. The compact values read the words
of the nodes off the rails, and a reader of them puts the rail letters back at their places. Labelling every letter of
a decorated program by its off-rail bit (`railLabelled`) keeps its words letter by letter (`word_railLabelled`), so
the pass of counts gives at every node the length of its word and the number of its letters off the rails
(`railCountsOf`, `railCountsOf_getD`, `railCountsP`), and the descent over the powers of two finds the place of the
`m`-th letter off the rails of a node read in either orientation (`origIndexAt`, `origIndexAt_eq`, `origIndexAtP`):
the place at the number `m` among the places of the letters off the rails (`placesOf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.JoinProg (selOff foldl_descStep descStep)

/-! ## The places of the letters passing a test -/

section Places

variable {α : Type} (q : α → Bool)

end Places

/-! ## The descent finds the places -/

/-! ## The off-rail bits as labels -/

section Labels

variable (rail : Letter → Bool)

/-- A node of a decorated program with the off-rail bit of its letter as its label. -/
def railLabel : DecoNode → DecoNode
  | .empty => .empty
  | .letter p => .letter (p.1, (offBit rail p.1, 0))
  | .cat l r => .cat l r
  | .dual i => .dual i
  | .deco h i => .deco h i

/-- **A decorated program with the off-rail bits of its letters as labels.** -/
def railLabelled (P : DecoProgram) : DecoProgram := P.map (railLabel rail)

/-- A decorated letter with the off-rail bit of its letter as its label. -/
def offLabel (t : DecoLetter) : DecoLetter := (t.1, (offBit rail t.1, 0), t.2.2)

variable {rail}

/-- Reading a rail-labelled node on rail-labelled words gives the rail-labelled read word. -/
theorem read_railLabel (hrail : ∀ a, rail (dualLetter a) = rail a) (w : ℕ → DecoWord) :
    ∀ n : DecoNode, (railLabel rail n).read (fun j => (w j).map (offLabel rail)) = (n.read w).map (offLabel rail)
  | .empty => rfl
  | .letter _ => rfl
  | .cat l r => by simp [railLabel, DecoNode.read]
  | .dual i => by
      simp only [railLabel, DecoNode.read, List.map_reverse, List.map_map]
      congr 1
      refine List.map_congr_left fun t _ => ?_
      have h := hrail t.1
      simp only [dualLetter] at h
      simp only [Function.comp_apply, offLabel, DecoLetter.dual, offBit, h]
  | .deco h i => by
      simp only [railLabel, DecoNode.read, List.map_map]
      rfl

/-- **A program labelled by the off-rail bits reads its words letter by letter, each labelled by its off-rail bit.** -/
theorem word_railLabelled (hrail : ∀ a, rail (dualLetter a) = rail a) (P : DecoProgram) (i : ℕ) :
    (railLabelled rail P).word i = (P.word i).map (offLabel rail) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
      have hnode : DecoProgram.node (railLabelled rail P) i = railLabel rail (P.node i) := by
        unfold DecoProgram.node railLabelled
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases P[i]? <;> rfl
      rw [DecoProgram.word_eq_node, DecoProgram.word_eq_node P i, hnode]
      have hw : (fun j => if j < i then (railLabelled rail P).word j else []) =
          fun j => (if j < i then P.word j else []).map (offLabel rail) := by
        funext j
        split_ifs with hj
        · exact ih j hj
        · rfl
      rw [hw]
      exact read_railLabel hrail _ _

/-- The off count of the off-rail labels is the count of the off-rail letters. -/
theorem offCount_offLabel (w : DecoWord) : offCount (w.map (offLabel rail)) = w.countP fun t => !rail t.1 := by
  unfold offCount
  rw [List.countP_map]
  refine List.countP_congr fun t _ => ?_
  simp only [Function.comp_apply, offLabel, offBit]
  by_cases h : rail t.1 = true <;> simp [h]

end Labels

/-! ## The counts of the nodes -/

section Counts

variable (rail : Letter → Bool)

variable {rail}

end Counts

/-! ## The place of a letter off the rails -/

section Index

variable (rail : Letter → Bool)

variable {rail}

end Index

/-! ## The programs -/

section Programs

open SymPlGH.Record.Direct.CompileProg (NB BB dCB ifProgram ifProgram_run eqP eqP_run decoCodeProgram decoCodeProgram_run
  countsProgram countsProgram_run)
open SymPlGH.Record.Direct.CoreProg (zipP zipP_run)
open SymPlGH.Record.Direct.JoinProg (selOffProgram selOffProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run subP subP_run)

variable (railP : Program (ℕ × Bool) Bool (prodBitEncoding NB BB) BB)

/-- **A node labelled by the off-rail bit of its letter as a program** (`railLabel`), the bit read by `railP`. -/
def railLabelNodeProgram : Program DecoNode DecoNode decoNodeBits decoNodeBits :=
  let I := decoNodeBits
  let code : Program _ (ℕ × ℕ × ℕ × ℕ × Bool) I dCB := decoCodeProgram
  let t : Program _ ℕ I NB := (projectFirst NB _).comp code
  let x : Program _ ℕ I NB := (projectFirst NB _).comp ((projectSecond NB _).comp code)
  let o : Program _ Bool I BB := (projectSecond NB BB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp
    ((projectSecond NB _).comp code)))
  let ob : Program _ ℕ I NB := ifProgram (railP.comp (x.fanout o)) (constant I NB 0) (constant I NB 1)
  let codeD : Program _ (ℕ × ℕ × ℕ × ℕ × Bool) I dCB :=
    ifProgram (eqP t (constant I NB 1)) ((constant I NB 1).fanout (x.fanout (ob.fanout ((constant I NB 0).fanout o)))) code
  Structured.Program.ofEncodedWord decoNodeBits ((encodeAsBits dCB).comp codeD) (railLabel railP.run) fun n => by
    simp only [Program.comp_run, encodeAsBits_run]
    change dCB.encode (codeD.run n) = dCB.encode (decoNodeCode (railLabel railP.run n))
    congr 1
    simp only [codeD, ob, ifProgram_run, eqP_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
      constant_run, decoCodeProgram_run, code, t, x, o]
    rcases n with _ | ⟨⟨a, b⟩, ⟨y, z⟩⟩ | ⟨l, r⟩ | i | ⟨h, i⟩
    · simp [decoNodeCode, railLabel]
    · simp [decoNodeCode, railLabel, offBit]
      rfl
    · simp [decoNodeCode, railLabel]
    · simp [decoNodeCode, railLabel]
    · simp [decoNodeCode, railLabel]

/-- Running the program `railLabelNodeProgram railP` on `n` returns `railLabel railP.run n`. -/
@[simp] theorem railLabelNodeProgram_run (n : DecoNode) : (railLabelNodeProgram railP).run n = railLabel railP.run n := rfl

/-- **A decorated program labelled by the off-rail bits as a program** (`railLabelled`). -/
def railLabelledProgram : Program DecoProgram DecoProgram decoProgramBits decoProgramBits :=
  mapFramedList (railLabelNodeProgram railP)

/-- Running the program `railLabelledProgram railP` on `P` returns `railLabelled railP.run P`. -/
@[simp] theorem railLabelledProgram_run (P : DecoProgram) : (railLabelledProgram railP).run P = railLabelled railP.run P := by
  simp only [railLabelledProgram, mapFramedList_run, railLabelled]
  rfl

end Programs

end SymPlGH.Record.Direct
