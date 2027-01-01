module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenTermOps
public import SymPlGH.Complexity.Structured.NaturalListSum
public import SymPlGH.Complexity.Structured.FramedListDropLast
public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.FramedListLength

/-!
# The operations on the tokens of a selected word as programs

Lemma 14.37. The fields of a token, the kind of a token for the scan of a postfix
term (`decoKindProgram`), the length of a term (`termLenProgram`) and the move of a term (`termMoveProgram`). On the tokens of a term
they give `DecoSel.len` (`termLen_tokens`) and the tokens of `DecoSel.move` (`tokens_move`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Record.Direct (DecoProgram DecoNode Letter decoNodeBits decoProgramBits)
open SymPlGH.Record.Direct.CompileProg (NB BB LNB ifProgram ifProgram_run lensOf lensOf_getD)

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L}

/-! ## Fields of a token -/

section Tokens

variable {I : Type} {eI : BitEncoding I}

/-- The fields of a token as programs. -/
def tokTag (t : Program I (Tok R) eI (tokBits R)) : Program I ℕ eI NB := (projectFirst NB _).comp t
/-- The selected word of a token. -/
def tokSel (t : Program I (Tok R) eI (tokBits R)) : Program I (SelWord R) eI (listBitEncoding slotBits) :=
  (projectFirst selWordBits _).comp ((projectSecond NB _).comp t)
/-- The node index of a token. -/
def tokNode (t : Program I (Tok R) eI (tokBits R)) : Program I ℕ eI NB :=
  (projectFirst NB _).comp ((projectSecond selWordBits _).comp ((projectSecond NB _).comp t))
/-- The member label of a token. -/
def tokMember (t : Program I (Tok R) eI (tokBits R)) : Program I R.Perms eI permsBits :=
  (projectFirst permsBits BB).comp ((projectSecond NB _).comp ((projectSecond selWordBits _).comp
    ((projectSecond NB _).comp t)))
/-- The orientation of a token. -/
def tokOrient (t : Program I (Tok R) eI (tokBits R)) : Program I Bool eI BB :=
  (projectSecond (permsBits (R := R)) BB).comp ((projectSecond NB _).comp ((projectSecond selWordBits _).comp
    ((projectSecond NB _).comp t)))

/-- The tag program returns the tag of the token. -/
@[simp] theorem tokTag_run (t : Program I (Tok R) eI (tokBits R)) (i : I) : (tokTag t).run i = (t.run i).1 := rfl
/-- The selected word program returns the selected word of the token. -/
@[simp] theorem tokSel_run (t : Program I (Tok R) eI (tokBits R)) (i : I) : (tokSel t).run i = (t.run i).2.1 := rfl
/-- The node program returns the node index of the token. -/
@[simp] theorem tokNode_run (t : Program I (Tok R) eI (tokBits R)) (i : I) : (tokNode t).run i = (t.run i).2.2.1 := rfl
/-- The member program returns the member label of the token. -/
@[simp] theorem tokMember_run (t : Program I (Tok R) eI (tokBits R)) (i : I) :
    (tokMember t).run i = (t.run i).2.2.2.1 := rfl
/-- The orientation program returns the orientation of the token. -/
@[simp] theorem tokOrient_run (t : Program I (Tok R) eI (tokBits R)) (i : I) :
    (tokOrient t).run i = (t.run i).2.2.2.2 := rfl

/-- A token from its fields. -/
def mkTok (tag : Program I ℕ eI NB) (s : Program I (SelWord R) eI (listBitEncoding slotBits)) (i : Program I ℕ eI NB)
    (g : Program I R.Perms eI permsBits) (b : Program I Bool eI BB) : Program I (Tok R) eI (tokBits R) :=
  tag.fanout (s.fanout (i.fanout (g.fanout b)))

/-- The token built from field programs is the tuple of their values. -/
@[simp] theorem mkTok_run (tag : Program I ℕ eI NB) (s : Program I (SelWord R) eI (listBitEncoding slotBits))
    (i : Program I ℕ eI NB) (g : Program I R.Perms eI permsBits) (b : Program I Bool eI BB) (x : I) :
    (mkTok tag s i g b).run x = (tag.run x, s.run x, i.run x, g.run x, b.run x) := rfl

end Tokens

/-- The kind of a token as a program. -/
def decoKindProgram : Program (Tok R) ℕ (tokBits R) NB :=
  ifProgram (isNatProgram (tokTag (Program.identity _)) 2) (constant _ NB 1) (constant _ NB 0)

/-- The kind program returns the kind of the token. -/
@[simp] theorem decoKindProgram_run (t : Tok R) : (decoKindProgram (R := R)).run t = decoKind t := by
  simp only [decoKindProgram, ifProgram_run, isNatProgram_run, tokTag_run, Program.identity_run, constant_run, decoKind]
  by_cases h : t.1 = 2 <;> simp [h]

/-! ## The length and the move -/

/-- The length of the leaf of a token, with the lengths of the nodes. -/
def tokLenP : Program (List ℕ × Tok R) ℕ (prodBitEncoding LNB (tokBits R)) NB :=
  let lens : Program (List ℕ × Tok R) (List ℕ) _ LNB := projectFirst _ _
  let t : Program (List ℕ × Tok R) (Tok R) _ (tokBits R) := projectSecond _ _
  let li : Program (List ℕ × Tok R) ℕ _ NB := getDP (tokNode t) lens 0
  ifProgram (isNatProgram (tokTag t) 0) ((lengthFramedList slotBits).comp (tokSel t))
    (ifProgram (isNatProgram (tokTag t) 1) li (ifProgram (isNatProgram (tokTag t) 3) (addP li li) (constant _ NB 0)))

/-- The length program of a token returns its number of letters. -/
@[simp] theorem tokLenP_run (lens : List ℕ) (t : Tok R) : (tokLenP (R := R)).run (lens, t) = tokLen lens t := by
  simp only [tokLenP, ifProgram_run, isNatProgram_run, tokTag_run, projectSecond_run, lengthFramedList_run, tokSel_run,
    getDP_run, tokNode_run, projectFirst_run, addP_run, constant_run, tokLen, Program.comp_run]
  by_cases h0 : t.1 = 0
  · simp [h0]
  · by_cases h1 : t.1 = 1
    · simp [h1]
    · by_cases h3 : t.1 = 3
      · simp [h3]; omega
      · simp [h0, h1, h3]

/-- **The length of a term** from its tokens. -/
def termLenProgram : Program (List ℕ × List (Tok R)) ℕ (prodBitEncoding LNB (termBits R)) NB :=
  naturalListSum.comp (retainedWordRow tokLenP)

/-- The length program of a term returns its number of letters. -/
@[simp] theorem termLenProgram_run (lens : List ℕ) (ts : List (Tok R)) :
    (termLenProgram (R := R)).run (lens, ts) = termLen lens ts := by
  simp [termLenProgram, termLen]

/-- A selected letter moved by a slot permutation, as a program. -/
def moveSlotProgram : Program (R.Perms × (Σ a : Fin R.letters, Fin (R.readerCount a))) (Σ a : Fin R.letters, Fin (R.readerCount a))
    (prodBitEncoding permsBits slotBits) slotBits :=
  ofFiniteDomain _ _ fun p => DecoSel.moveSlot p.1 p.2

/-- A token moved by a slot permutation, as a program. -/
def moveTokProgram : Program (R.Perms × Tok R) (Tok R) (prodBitEncoding permsBits (tokBits R)) (tokBits R) :=
  let I := prodBitEncoding (permsBits (R := R)) (tokBits R)
  let h : Program (R.Perms × Tok R) R.Perms I permsBits := projectFirst _ _
  let t : Program (R.Perms × Tok R) (Tok R) I (tokBits R) := projectSecond _ _
  let moved : Program (R.Perms × Tok R) (SelWord R) I (listBitEncoding slotBits) :=
    (retainedWordRow moveSlotProgram).comp (h.fanout (tokSel t))
  let m03 : Program (R.Perms × Tok R) Bool I BB := orBoolProgram.comp ((isNatProgram (tokTag t) 0).fanout (isNatProgram (tokTag t) 3))
  let m13 : Program (R.Perms × Tok R) Bool I BB := orBoolProgram.comp ((isNatProgram (tokTag t) 1).fanout (isNatProgram (tokTag t) 3))
  let mul : Program (R.Perms × Tok R) R.Perms I permsBits :=
    (ofFiniteDomain (prodBitEncoding permsBits permsBits) permsBits fun p : R.Perms × R.Perms => p.1 * p.2).comp
      (h.fanout (tokMember t))
  mkTok (tokTag t) (ifProgram m03 moved (tokSel t)) (tokNode t) (ifProgram m13 mul (tokMember t)) (tokOrient t)

/-- Moving a selected word moves each of its slots. -/
theorem selWord_move_eq (h : R.Perms) (s : SelWord R) : SelWord.move h s = s.map (DecoSel.moveSlot h) := by
  induction s with
  | nil => rfl
  | cons a s ih => simp [SelWord.move, ih, DecoSel.moveSlot]

/-- The move program of a token returns the moved token. -/
@[simp] theorem moveTokProgram_run (h : R.Perms) (t : Tok R) : (moveTokProgram (R := R)).run (h, t) = moveTok h t := by
  simp only [moveTokProgram, mkTok_run, tokTag_run, projectSecond_run, ifProgram_run, Program.comp_run, Program.fanout_run,
    orBoolProgram_run, isNatProgram_run, tokNode_run, tokMember_run, tokOrient_run, moveTok, retainedWordRow_run,
    tokSel_run, projectFirst_run]
  simp only [moveSlotProgram, ofFiniteDomain_run, selWord_move_eq]
  by_cases h0 : t.1 = 0 <;> by_cases h1 : t.1 = 1 <;> by_cases h3 : t.1 = 3 <;> simp [h0, h1, h3]

/-- **A term moved by a slot permutation**, token by token. -/
def termMoveProgram : Program (R.Perms × List (Tok R)) (List (Tok R)) (prodBitEncoding permsBits (termBits R)) (termBits R) :=
  retainedWordRow moveTokProgram

/-- The move program of a term moves each of its tokens. -/
@[simp] theorem termMoveProgram_run (h : R.Perms) (ts : List (Tok R)) :
    (termMoveProgram (R := R)).run (h, ts) = ts.map (moveTok h) := by
  simp [termMoveProgram]

end SymPlGH.Evaluation.Odd.Record.EvenProg
