module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkParams

/-!
# The records of the subterms as a program

Lemma 14.37: the walk reads at the root token of every subterm its first
token, its number of variables, the length of its input word and its top label. One pass over the postfix tokens with
a stack of records computes them (`attrStep`). Here the step is a program (`attrStepProgram`, `attrStepProgram_run`)
and the pass a bounded fold (`recsProgram`): the fields of the records are below `2 ^ k` times a bound of the lengths after
`k` tokens, so every state of the pass fits a quadratic cap and the fold is the pass (`recsProgram_run`), whose records are
those of the subterms (`recsProgram_recsOf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CToken ctokenBits DecoProgram)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

section Step

variable {d : ℕ} (code : R.Perms ↪ Fin d)

variable (R d) in
/-- The state of the pass: the lengths of the nodes and the tuple of variables, the stack, the records, the next
position and the next variable. -/
abbrev AState := (List ℕ × List (Fin d)) × (List (ARec R.Perms) × List (ARec R.Perms) × ℕ × ℕ)

variable (R d) in
/-- The encoding of a state of the pass. -/
abbrev astateBits : BitEncoding (AState R d) :=
  prodBitEncoding (prodBitEncoding (listBitEncoding NB) (listBitEncoding (finBitEncoding d)))
    (prodBitEncoding (listBitEncoding (arecBits R)) (prodBitEncoding (listBitEncoding (arecBits R))
      (prodBitEncoding NB NB)))

variable (R d) in
/-- The input of a step: a state and a token. -/
abbrev AIn := AState R d × CToken

local notation "AB" => prodBitEncoding (astateBits R d) ctokenBits

/-- The lengths of the nodes. -/
def aLens : Program (AIn R d) (List ℕ) AB (listBitEncoding NB) :=
  (projectFirst _ _).comp ((projectFirst _ _).comp (projectFirst _ _))
/-- The tuple of variables. -/
def aY : Program (AIn R d) (List (Fin d)) AB (listBitEncoding (finBitEncoding d)) :=
  (projectSecond _ _).comp ((projectFirst _ _).comp (projectFirst _ _))
/-- The stack. -/
def aStk : Program (AIn R d) (List (ARec R.Perms)) AB (listBitEncoding (arecBits R)) :=
  (projectFirst _ _).comp ((projectSecond _ _).comp (projectFirst _ _))
/-- The records. -/
def aOut : Program (AIn R d) (List (ARec R.Perms)) AB (listBitEncoding (arecBits R)) :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp (projectFirst _ _)))
/-- The position. -/
def aPos : Program (AIn R d) ℕ AB NB :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    (projectFirst _ _))))
/-- The next variable. -/
def aV : Program (AIn R d) ℕ AB NB :=
  (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    (projectFirst _ _))))
/-- The tag of the token. -/
def aTag : Program (AIn R d) ℕ AB NB := (projectFirst _ _).comp (projectSecond _ _)
/-- The number of the token. -/
def aNum : Program (AIn R d) ℕ AB NB := (projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _))
/-- The node of the first port of the token. -/
def aNode : Program (AIn R d) ℕ AB NB :=
  (projectFirst _ _).comp ((projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    (projectSecond _ _))))

/-- The lengths program returns the node lengths of the pass input. -/
@[simp] theorem aLens_run (x : AIn R d) : (aLens (R := R) (d := d)).run x = x.1.1.1 := rfl
/-- The tuple program returns the tuple of the pass input. -/
@[simp] theorem aY_run (x : AIn R d) : (aY (R := R) (d := d)).run x = x.1.1.2 := rfl
/-- The stack program returns the stack of records. -/
@[simp] theorem aStk_run (x : AIn R d) : (aStk (R := R) (d := d)).run x = x.1.2.1 := rfl
/-- The output program returns the records given so far. -/
@[simp] theorem aOut_run (x : AIn R d) : (aOut (R := R) (d := d)).run x = x.1.2.2.1 := rfl
/-- The position program returns the current position. -/
@[simp] theorem aPos_run (x : AIn R d) : (aPos (R := R) (d := d)).run x = x.1.2.2.2.1 := rfl
/-- The variable program returns the current variable offset. -/
@[simp] theorem aV_run (x : AIn R d) : (aV (R := R) (d := d)).run x = x.1.2.2.2.2 := rfl
/-- The tag program returns the tag of the current token. -/
@[simp] theorem aTag_run (x : AIn R d) : (aTag (R := R) (d := d)).run x = x.2.1 := rfl
/-- The number program returns the number of the current token. -/
@[simp] theorem aNum_run (x : AIn R d) : (aNum (R := R) (d := d)).run x = x.2.2.1 := rfl
/-- The node program returns the node of the current token. -/
@[simp] theorem aNode_run (x : AIn R d) : (aNode (R := R) (d := d)).run x = x.2.2.2.1.1 := rfl

/-- The top label read at a variable, as a program. -/
def topYP : Program (AIn R d) R.Perms AB permsBits :=
  optCaseE ((selectOptionalFramedList (finBitEncoding d)).comp (aV.fanout aY))
    ((ofFiniteDomain (finBitEncoding d) permsBits fun t => (Expr.decodePerm code t).getD 1).comp
      (projectFirst _ _))
    (constant _ permsBits 1)

/-- The top program returns the top label at the tuple and the variable offset. -/
theorem topYP_run (x : AIn R d) : (topYP code).run x = topY code x.1.1.2 x.1.2.2.2.2 := by
  unfold topYP topY
  rw [optCaseE_run]
  simp only [Program.comp_run, Program.fanout_run, selectOptionalFramedList_run, aV_run, aY_run]
  cases x.1.1.2[x.1.2.2.2.2]? <;> simp

/-- A record from its fields. -/
def mkRecProgram {I : Type} {eI : BitEncoding I} (s n i : Program I ℕ eI NB) (g : Program I R.Perms eI permsBits) :
    Program I (ARec R.Perms) eI (arecBits R) :=
  s.fanout (n.fanout (i.fanout g))

/-- The record built from field programs is the tuple of their values. -/
@[simp] theorem mkRecProgram_run {I : Type} {eI : BitEncoding I} (s n i : Program I ℕ eI NB)
    (g : Program I R.Perms eI permsBits) (x : I) :
    (mkRecProgram s n i g).run x = (s.run x, n.run x, i.run x, g.run x) := rfl

/-- The length of the node of the first port of the token. -/
def aLenProgram : Program (AIn R d) ℕ AB NB := getDP aNode aLens 0

/-- The length program returns the length of the node of the current token, or `0`. -/
@[simp] theorem aLenProgram_run (x : AIn R d) : (aLenProgram (R := R) (d := d)).run x = x.1.1.1.getD x.2.2.2.1.1 0 := by
  simp [aLenProgram]

/-- **The record of a leaf token**, as a program. -/
def leafRecProgram : Program (AIn R d) (ARec R.Perms) AB (arecBits R) :=
  let tg := aTag (R := R) (d := d)
  let ps := aPos (R := R) (d := d)
  let ln := aLenProgram (R := R) (d := d)
  ifProgram (isNatProgram tg 0) (mkRecProgram ps (constant _ NB 1) ((inKP (R := R)).comp (aNum (R := R) (d := d))) (topYP code))
    (ifProgram (isNatProgram tg 1) (mkRecProgram ps (constant _ NB 1) (constant _ NB 1) (constant _ permsBits 1))
      (ifProgram (orBP (isNatProgram tg 2) (isNatProgram tg 3)) (mkRecProgram ps (constant _ NB 0) ln (constant _ permsBits 1))
        (ifProgram (isNatProgram tg 5) (mkRecProgram ps (constant _ NB 0) (addP ln ln) (constant _ permsBits 1))
          (mkRecProgram ps (constant _ NB 0) (constant _ NB 0) (constant _ permsBits 1)))))

/-- The leaf record program returns the record of a leaf token. -/
theorem leafRecProgram_run (x : AIn R d) :
    (leafRecProgram code).run x =
      leafRec (inK (R := R)) (fun j => x.1.1.1.getD j 0) (topY code x.1.1.2) x.2 x.1.2.2.2.1 x.1.2.2.2.2 := by
  unfold leafRecProgram leafRec
  by_cases h0 : x.2.1 = 0
  · simp [h0, topYP_run]
  by_cases h1 : x.2.1 = 1
  · simp [h1]
  by_cases h23 : x.2.1 = 2 ∨ x.2.1 = 3
  · rcases h23 with h | h <;> simp [h]
  have h2 : x.2.1 ≠ 2 := fun h => h23 (Or.inl h)
  have h3 : x.2.1 ≠ 3 := fun h => h23 (Or.inr h)
  by_cases h5 : x.2.1 = 5
  · simp [h5]
  · simp [h0, h1, h2, h3, h5]

/-- The default record at the position. -/
def dfltRecProgram : Program (AIn R d) (ARec R.Perms) AB (arecBits R) :=
  mkRecProgram aPos (constant _ NB 0) (constant _ NB 0) (constant _ permsBits 1)

/-- The first record of the stack. -/
def stk0Program : Program (AIn R d) (ARec R.Perms) AB (arecBits R) := getDP (constant _ NB 0) aStk (0, 0, 0, 1)
/-- The second record of the stack. -/
def stk1Program : Program (AIn R d) (ARec R.Perms) AB (arecBits R) := getDP (constant _ NB 1) aStk (0, 0, 0, 1)

/-- The fields of a record. -/
def rS {I : Type} {eI : BitEncoding I} (r : Program I (ARec R.Perms) eI (arecBits R)) : Program I ℕ eI NB :=
  (projectFirst _ _).comp r
/-- The number of variables of a record. -/
def rN {I : Type} {eI : BitEncoding I} (r : Program I (ARec R.Perms) eI (arecBits R)) : Program I ℕ eI NB :=
  (projectFirst _ _).comp ((projectSecond _ _).comp r)
/-- The input length of a record. -/
def rI {I : Type} {eI : BitEncoding I} (r : Program I (ARec R.Perms) eI (arecBits R)) : Program I ℕ eI NB :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp r))
/-- The top label of a record. -/
def rG {I : Type} {eI : BitEncoding I} (r : Program I (ARec R.Perms) eI (arecBits R)) :
    Program I R.Perms eI permsBits :=
  (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp r))

/-- The start program returns the start of the record. -/
@[simp] theorem rS_run {I : Type} {eI : BitEncoding I} (r : Program I (ARec R.Perms) eI (arecBits R)) (x : I) :
    (rS r).run x = (r.run x).1 := rfl
/-- The program of the number of variables returns it from the record. -/
@[simp] theorem rN_run {I : Type} {eI : BitEncoding I} (r : Program I (ARec R.Perms) eI (arecBits R)) (x : I) :
    (rN r).run x = (r.run x).2.1 := rfl
/-- The program of the input length returns it from the record. -/
@[simp] theorem rI_run {I : Type} {eI : BitEncoding I} (r : Program I (ARec R.Perms) eI (arecBits R)) (x : I) :
    (rI r).run x = (r.run x).2.2.1 := rfl
/-- The program of the top label returns it from the record. -/
@[simp] theorem rG_run {I : Type} {eI : BitEncoding I} (r : Program I (ARec R.Perms) eI (arecBits R)) (x : I) :
    (rG r).run x = (r.run x).2.2.2 := rfl

/-- The product of two members. -/
def gMulProgram {I : Type} {eI : BitEncoding I} (a b : Program I R.Perms eI permsBits) : Program I R.Perms eI permsBits :=
  (ofFiniteDomain (prodBitEncoding permsBits permsBits) permsBits fun p => p.1 * p.2).comp (a.fanout b)

/-- The product program returns the product of the labels. -/
@[simp] theorem gMulProgram_run {I : Type} {eI : BitEncoding I} (a b : Program I R.Perms eI permsBits) (x : I) :
    (gMulProgram a b).run x = a.run x * b.run x := by
  simp [gMulProgram]

/-- **The stack after a token**, as a program. -/
def stackProgram : Program (AIn R d) (List (ARec R.Perms)) AB (listBitEncoding (arecBits R)) :=
  ifProgram (isNatProgram aTag 7)
    (ifProgram (leP (constant _ NB 1) ((lengthFramedList _).comp aStk))
      (consP (mkRecProgram (rS stk0Program) (addP (rN stk0Program) (constant _ NB 1)) (addP (rI stk0Program) (constant _ NB 1)) (rG stk0Program))
        ((dropFirstFramedList _).comp aStk))
      (singleProgram dfltRecProgram))
    (ifProgram (isNatProgram aTag 8)
      (ifProgram (leP (constant _ NB 2) ((lengthFramedList _).comp aStk))
        (consP (mkRecProgram (rS stk1Program) (addP (rN stk1Program) (rN stk0Program)) (rI stk1Program) (gMulProgram (rG stk0Program) (rG stk1Program)))
          ((dropPrefixFramedList _ 2).comp aStk))
        (singleProgram dfltRecProgram))
      (ifProgram (isNatProgram aTag 9)
        (ifProgram (leP (constant _ NB 2) ((lengthFramedList _).comp aStk))
          (consP (mkRecProgram (rS stk1Program) (addP (rN stk1Program) (rN stk0Program)) (addP (rI stk1Program) (rI stk0Program))
            (gMulProgram (rG stk1Program) (rG stk0Program)))
            ((dropPrefixFramedList _ 2).comp aStk))
          (singleProgram dfltRecProgram))
        (consP (leafRecProgram code) aStk)))

/-- The stack program returns the stack after the attribute step at the current token. -/
theorem stackProgram_run (x : AIn R d) :
    (stackProgram code).run x = attrStack (inK (R := R)) (fun j => x.1.1.1.getD j 0) (topY code x.1.1.2) x.1.2.1 x.2
      x.1.2.2.2.1 x.1.2.2.2.2 := by
  obtain ⟨⟨⟨lens, y⟩, stk, out, pos, v⟩, t⟩ := x
  unfold stackProgram attrStack
  by_cases h7 : t.1 = 7
  · rcases stk with _ | ⟨⟨s, k, i, g⟩, rest⟩
    · simp [h7, dfltRecProgram]
    · simp [h7, stk0Program]
  by_cases h8 : t.1 = 8
  · rcases stk with _ | ⟨⟨s, k, i, g⟩, _ | ⟨⟨s', k', i', g'⟩, rest⟩⟩
    · simp [h8, dfltRecProgram]
    · simp [h8, dfltRecProgram]
    · simp [h8, stk0Program, stk1Program]
  by_cases h9 : t.1 = 9
  · rcases stk with _ | ⟨⟨s, k, i, g⟩, _ | ⟨⟨s', k', i', g'⟩, rest⟩⟩
    · simp [h9, dfltRecProgram]
    · simp [h9, dfltRecProgram]
    · simp [h9, stk0Program, stk1Program]
  · simp [h7, h8, h9, leafRecProgram_run]

/-- Whether a token reads a variable. -/
def varProgram : Program (AIn R d) ℕ AB NB :=
  ifProgram (orBP (orBP (isNatProgram aTag 0) (isNatProgram aTag 1)) (isNatProgram aTag 7)) (constant _ NB 1) (constant _ NB 0)

/-- The variable program returns the number of variables of the token. -/
theorem varProgram_run (x : AIn R d) : (varProgram (R := R) (d := d)).run x = varCount x.2 := by
  unfold varProgram varCount
  by_cases h : x.2.1 = 0 ∨ x.2.1 = 1 ∨ x.2.1 = 7
  · rcases h with h | h | h <;> simp [h]
  · simp only [not_or] at h
    obtain ⟨h0, h1, h7⟩ := h
    simp [h0, h1, h7]

/-- **One step of the pass of the records**, as a program. -/
def attrStepProgram : Program (AIn R d) (AState R d) AB (astateBits R d) :=
  ((projectFirst _ _).comp (projectFirst _ _)).fanout ((stackProgram code).fanout
    ((appP aOut (singleProgram (optCaseE ((selectOptionalFramedList _).comp ((constant _ NB 0).fanout (stackProgram code)))
      (projectFirst _ _) dfltRecProgram))).fanout
      ((addP aPos (constant _ NB 1)).fanout (addP aV varProgram))))

/-- **The step program is the step of the pass** with the lengths and variables of the state. -/
theorem attrStepProgram_run (ctx : List ℕ × List (Fin d)) (st : List (ARec R.Perms) × List (ARec R.Perms) × ℕ × ℕ)
    (t : CToken) :
    (attrStepProgram code).run ((ctx, st), t) =
      (ctx, attrStep (inK (R := R)) (fun j => ctx.1.getD j 0) (topY code ctx.2) st t) := by
  obtain ⟨stk, out, pos, v⟩ := st
  simp only [attrStepProgram, attrStep, Program.fanout_run, Program.comp_run, projectFirst_run, appP_run, singleProgram_run,
    constant_run, addP_run, aOut_run, aPos_run, aV_run, varProgram_run]
  rw [optCaseE_run]
  simp only [Program.comp_run, Program.fanout_run, constant_run, selectOptionalFramedList_run, stackProgram_run]
  rcases hs : attrStack (inK (R := R)) (fun j => ctx.1.getD j 0) (topY code ctx.2) stk t pos v with _ | ⟨r, rest⟩
  · simp [dfltRecProgram]
  · simp

end Step

/-! ## The fields of the records stay small -/

section Bounds

variable {G : Type} [Mul G] [One G] (inK' lenP : ℕ → ℕ) (topY' : ℕ → G)

/-- **The invariant of the pass after `k` tokens**: the position is `k`, at most `k` variables, records on the stack
and `k` records, all starting at most at `k` with numbers of variables and input lengths at most `2 ^ k Y`. -/
def AOK (k Y : ℕ) (st : List (ARec G) × List (ARec G) × ℕ × ℕ) : Prop :=
  st.2.2.1 = k ∧ st.2.2.2 ≤ k ∧ st.1.length ≤ k ∧ st.2.1.length = k ∧
    ∀ r ∈ st.1 ++ st.2.1, r.1 ≤ k ∧ r.2.1 ≤ 2 ^ k * Y ∧ r.2.2.1 ≤ 2 ^ k * Y

/-- The fields of a record within a bound. -/
def ARecOK (k W : ℕ) (r : ARec G) : Prop := r.1 ≤ k ∧ r.2.1 ≤ W ∧ r.2.2.1 ≤ W

omit [Mul G] [One G] in
/-- The bounds of a record are monotone in the bounds. -/
theorem arecOK_mono {k k' W W' : ℕ} {r : ARec G} (h : ARecOK k W r) (hk : k ≤ k') (hW : W ≤ W') : ARecOK k' W' r :=
  ⟨h.1.trans hk, h.2.1.trans hW, h.2.2.trans hW⟩

/-- **The stack after a token has small records** when the stack before has, with twice the bound. -/
theorem attrStack_ok {M : ℕ} (hK : ∀ k, inK' k ≤ M) (hL : ∀ j, lenP j ≤ M) {k W : ℕ} (hW : 2 * M + 2 ≤ W)
    (stk : List (ARec G)) (hr : ∀ r ∈ stk, ARecOK k W r) (t : CToken) (v : ℕ) :
    (attrStack inK' lenP topY' stk t k v).length ≤ stk.length + 1 ∧
      ∀ r ∈ attrStack inK' lenP topY' stk t k v, ARecOK k (2 * W) r := by
  have hr' : ∀ r ∈ stk, ARecOK k (2 * W) r := fun r h => arecOK_mono (hr r h) le_rfl (by omega)
  unfold attrStack
  by_cases h7 : t.1 = 7
  · simp only [h7, ↓reduceIte]
    rcases stk with _ | ⟨⟨s, n, i, g⟩, rest⟩
    · refine ⟨by simp, ?_⟩
      intro r hr0
      simp only [List.mem_singleton] at hr0
      subst hr0
      exact ⟨le_rfl, Nat.zero_le _, Nat.zero_le _⟩
    · obtain ⟨h0a, h0b, h0c⟩ := hr (s, n, i, g) List.mem_cons_self
      dsimp only at h0a h0b h0c
      refine ⟨by simp, ?_⟩
      intro r hr0
      rcases List.mem_cons.mp hr0 with rfl | hr0
      · exact ⟨h0a, by dsimp only; omega, by dsimp only; omega⟩
      · exact hr' r (List.mem_cons_of_mem _ hr0)
  by_cases h8 : t.1 = 8
  · simp only [h8, ↓reduceIte, show (8 : ℕ) ≠ 7 by decide]
    rcases stk with _ | ⟨⟨s, n, i, g⟩, _ | ⟨⟨s', n', i', g'⟩, rest⟩⟩
    · refine ⟨by simp, ?_⟩
      intro r hr0
      simp only [List.mem_singleton] at hr0
      subst hr0
      exact ⟨le_rfl, Nat.zero_le _, Nat.zero_le _⟩
    · refine ⟨by simp, ?_⟩
      intro r hr0
      simp only [List.mem_singleton] at hr0
      subst hr0
      exact ⟨le_rfl, Nat.zero_le _, Nat.zero_le _⟩
    · obtain ⟨h0a, h0b, h0c⟩ := hr (s, n, i, g) List.mem_cons_self
      obtain ⟨h1a, h1b, h1c⟩ := hr (s', n', i', g') (List.mem_cons_of_mem _ List.mem_cons_self)
      dsimp only at h0a h0b h0c h1a h1b h1c
      refine ⟨by simp, ?_⟩
      intro r hr0
      rcases List.mem_cons.mp hr0 with rfl | hr0
      · exact ⟨h1a, by dsimp only; omega, by dsimp only; omega⟩
      · exact hr' r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr0))
  by_cases h9 : t.1 = 9
  · simp only [h9, ↓reduceIte, show (9 : ℕ) ≠ 7 by decide, show (9 : ℕ) ≠ 8 by decide]
    rcases stk with _ | ⟨⟨s, n, i, g⟩, _ | ⟨⟨s', n', i', g'⟩, rest⟩⟩
    · refine ⟨by simp, ?_⟩
      intro r hr0
      simp only [List.mem_singleton] at hr0
      subst hr0
      exact ⟨le_rfl, Nat.zero_le _, Nat.zero_le _⟩
    · refine ⟨by simp, ?_⟩
      intro r hr0
      simp only [List.mem_singleton] at hr0
      subst hr0
      exact ⟨le_rfl, Nat.zero_le _, Nat.zero_le _⟩
    · obtain ⟨h0a, h0b, h0c⟩ := hr (s, n, i, g) List.mem_cons_self
      obtain ⟨h1a, h1b, h1c⟩ := hr (s', n', i', g') (List.mem_cons_of_mem _ List.mem_cons_self)
      dsimp only at h0a h0b h0c h1a h1b h1c
      refine ⟨by simp, ?_⟩
      intro r hr0
      rcases List.mem_cons.mp hr0 with rfl | hr0
      · exact ⟨h1a, by dsimp only; omega, by dsimp only; omega⟩
      · exact hr' r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr0))
  · simp only [h7, h8, h9, ↓reduceIte]
    refine ⟨by simp, ?_⟩
    intro r hr0
    rcases List.mem_cons.mp hr0 with rfl | hr0
    · have h1 := hK t.2.1
      have h2 := hL t.2.2.1.1
      unfold leafRec
      split_ifs <;> exact ⟨le_rfl, by dsimp only; omega, by dsimp only; omega⟩
    · exact hr' r hr0

/-- **The step keeps the invariant**, with the bound doubled. -/
theorem aok_step {M : ℕ} (hK : ∀ k, inK' k ≤ M) (hL : ∀ j, lenP j ≤ M) {k Y : ℕ} (hY : 2 * M + 2 ≤ Y)
    {st : List (ARec G) × List (ARec G) × ℕ × ℕ} (h : AOK k Y st) (t : CToken) :
    AOK (k + 1) Y (attrStep inK' lenP topY' st t) := by
  obtain ⟨stk, out, pos, v⟩ := st
  obtain ⟨hp, hv, hs, ho, hr⟩ := h
  dsimp only at hp hv hs ho hr
  subst k
  have hpow : 1 ≤ 2 ^ pos := Nat.one_le_two_pow
  have hW : 2 * M + 2 ≤ 2 ^ pos * Y := le_trans hY (Nat.le_mul_of_pos_left _ hpow)
  have hstk : ∀ r ∈ stk, ARecOK pos (2 ^ pos * Y) r := fun r h' => hr r (List.mem_append_left _ h')
  have hout : ∀ r ∈ out, ARecOK pos (2 ^ pos * Y) r := fun r h' => hr r (List.mem_append_right _ h')
  obtain ⟨hl, hok⟩ := attrStack_ok inK' lenP topY' hK hL hW stk hstk t v
  have e2 : 2 * (2 ^ pos * Y) = 2 ^ (pos + 1) * Y := by rw [pow_succ]; ring
  rw [e2] at hok
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · simp only [attrStep, varCount]
    split_ifs <;> omega
  · simp only [attrStep]
    omega
  · simp only [attrStep, List.length_append, List.length_singleton]
    omega
  · intro r hr0
    simp only [attrStep, List.mem_append, List.mem_singleton] at hr0
    have hk1 : ARecOK (pos + 1) (2 ^ (pos + 1) * Y) (pos, 0, 0, 1) := ⟨by simp, Nat.zero_le _, Nat.zero_le _⟩
    rcases hr0 with hr0 | hr0 | hr0
    · exact arecOK_mono (hok r hr0) (by omega) le_rfl
    · exact arecOK_mono (hout r hr0) (by omega) (by rw [← e2]; omega)
    · subst hr0
      rcases hst : attrStack inK' lenP topY' stk t pos v with _ | ⟨r0, rest⟩
      · exact hk1
      · have := hok r0 (by rw [hst]; exact List.mem_cons_self)
        exact arecOK_mono this (by omega) le_rfl

/-- **The pass keeps the invariant** along any tokens. -/
theorem aok_foldl {M : ℕ} (hK : ∀ k, inK' k ≤ M) (hL : ∀ j, lenP j ≤ M) {Y : ℕ} (hY : 2 * M + 2 ≤ Y) :
    ∀ (ts : List CToken) (k : ℕ) (st : List (ARec G) × List (ARec G) × ℕ × ℕ), AOK k Y st →
      AOK (k + ts.length) Y (ts.foldl (attrStep inK' lenP topY') st)
  | [], k, st, h => by simpa using h
  | t :: ts, k, st, h => by
      rw [List.foldl_cons, List.length_cons, show k + (ts.length + 1) = k + 1 + ts.length by omega]
      exact aok_foldl hK hL hY ts (k + 1) _ (aok_step inK' lenP topY' hK hL hY h t)

end Bounds

/-! ## The pass as a bounded fold -/

section Fold

variable {d : ℕ} (code : R.Perms ↪ Fin d)

/-- A bound of the lengths of the input words of the coupons. -/
def inKMax : ℕ := ∑ k : Fin R.signature.coupons, (R.signature.input k).length

/-- The input length of every coupon is at most `inKMax`. -/
theorem inK_le_max (k : ℕ) : inK (R := R) k ≤ inKMax (R := R) := by
  unfold inK
  split_ifs with h
  · exact Finset.single_le_sum (f := fun k : Fin R.signature.coupons => (R.signature.input k).length)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨k, h⟩ : Fin R.signature.coupons))
  · exact Nat.zero_le _

/-- The size of a record whose fields are within the bounds. -/
theorem arec_size_le {k a : ℕ} {r : ARec R.Perms} (h1 : r.1 ≤ k) (h2 : r.2.1 < 2 ^ a) (h3 : r.2.2.1 < 2 ^ a) :
    (arecBits R).size r ≤ 2 * k + 1 + (2 * a + 1 + (2 * a + 1 + permsSize R)) := by
  obtain ⟨s, n, i, g⟩ := r
  dsimp only at h1 h2 h3
  have e1 : Nat.size s ≤ k := (natSize_le_self s).trans h1
  have e2 : Nat.size n ≤ a := Nat.size_le.mpr h2
  have e3 : Nat.size i ≤ a := Nat.size_le.mpr h3
  have e4 := permsBits_size_le (R := R) g
  simp only [arecBits, NB, prodBitEncoding_size, natBitEncoding_size_eq_natSize]
  omega

variable (R) in
/-- The constant of the cap of the pass. -/
def recsCapC : ℕ := 64 * (Nat.size (inKMax (R := R) + 2) + permsSize R + 8)

/-- The pass of the records as a bounded fold. -/
def recsFoldProgram : Program (AState R d × List CToken) (AState R d) (prodBitEncoding (astateBits R d)
    (listBitEncoding ctokenBits)) (astateBits R d) :=
  boundedFold (astateBits R d) ctokenBits (attrStepProgram code) (([], []), ([], [], 0, 0)) (recsCapC R) 2

/-- Folding the step program of the records keeps the context and folds the attribute step. -/
theorem attrStepProgram_foldl (ctx : List ℕ × List (Fin d)) :
    ∀ (ts : List CToken) (st : List (ARec R.Perms) × List (ARec R.Perms) × ℕ × ℕ),
      ts.foldl (fun s t => (attrStepProgram code).run (s, t)) (ctx, st) =
        (ctx, ts.foldl (attrStep (inK (R := R)) (fun j => ctx.1.getD j 0) (topY code ctx.2)) st)
  | [], _ => rfl
  | t :: ts, st => by
      rw [List.foldl_cons, List.foldl_cons, attrStepProgram_run]
      exact attrStepProgram_foldl ctx ts _

/-- **The cap arithmetic of the pass.** -/
theorem recsCap_arith {n k c a pS sc ctxS stkS outS ps vs : ℕ} (hk : k ≤ n) (hc : ctxS ≤ n)
    (ha : a ≤ k + n + 1 + sc) (hrec : c ≤ 2 * k + 1 + (2 * a + 1 + (2 * a + 1 + pS)))
    (hS : stkS ≤ 2 * (k * (c + 1) + 1)) (hO : outS ≤ 2 * (k * (c + 1) + 1)) (hp : ps ≤ k) (hv : vs ≤ k) :
    2 * ctxS + 1 + (2 * stkS + 1 + (2 * outS + 1 + (2 * ps + 1 + vs))) ≤ 64 * (sc + pS + 8) * (n + 1) ^ 2 := by
  have hc' : c + 1 ≤ 10 * n + 4 * sc + pS + 8 := by omega
  have h1 : k * (c + 1) ≤ n * (10 * n + 4 * sc + pS + 8) := Nat.mul_le_mul hk hc'
  have e1 : n * (10 * n + 4 * sc + pS + 8) = 10 * (n * n) + 4 * (n * sc) + n * pS + 8 * n := by ring
  have e2 : 64 * (sc + pS + 8) * (n + 1) ^ 2 = 64 * (n * n * sc) + 64 * (n * n * pS) + 512 * (n * n) +
      128 * (n * sc) + 128 * (n * pS) + 1024 * n + 64 * sc + 64 * pS + 512 := by ring
  rw [e2]
  omega

/-- **The bounded fold is the pass of the records** on every input of the lengths and the variables. -/
theorem recsFoldProgram_run (lens : List ℕ) (y : List (Fin d)) (toks : List CToken) :
    (recsFoldProgram code).run (((lens, y), ([], [], 0, 0)), toks) =
      ((lens, y), toks.foldl (attrStep (inK (R := R)) (fun j => lens.getD j 0) (topY code y)) ([], [], 0, 0)) := by
  unfold recsFoldProgram
  rw [boundedFold_run]
  · exact attrStepProgram_foldl code (lens, y) toks _
  intro consumed remaining hsplit
  set n := (prodBitEncoding (astateBits R d) (listBitEncoding ctokenBits)).size
    (((lens, y), ([], [], 0, 0)), toks) with hn
  have hst : stateAfter (attrStepProgram code).run ((lens, y), ([], [], 0, 0)) consumed =
      ((lens, y), consumed.foldl (attrStep (inK (R := R)) (fun j => lens.getD j 0) (topY code y)) ([], [], 0, 0)) :=
    attrStepProgram_foldl code (lens, y) consumed _
  rw [hst]
  -- the sizes of the parts of the input
  have hctx : (prodBitEncoding (listBitEncoding NB) (listBitEncoding (finBitEncoding d))).size (lens, y) ≤ n := by
    rw [hn]
    simp only [astateBits, prodBitEncoding_size]
    omega
  have hlens : (listBitEncoding NB).size lens ≤ n := by
    have := prodBitEncoding_size (listBitEncoding NB) (listBitEncoding (finBitEncoding d)) (lens, y)
    dsimp only at this
    omega
  have hcons : consumed.length ≤ n := by
    have h1 := congrArg List.length hsplit
    simp only [List.length_append] at h1
    have h2 := length_le_listBitEncodingSize ctokenBits toks
    have h3 : (listBitEncoding ctokenBits).size toks ≤ n := by
      rw [hn]
      simp only [prodBitEncoding_size]
      omega
    omega
  -- the bound of the lengths read
  set Mb := 2 ^ n + inKMax (R := R) with hMb
  have hK : ∀ k, inK (R := R) k ≤ Mb := fun k => (inK_le_max k).trans (Nat.le_add_left _ _)
  have hL : ∀ j, lens.getD j 0 ≤ Mb := by
    intro j
    rw [List.getD_eq_getElem?_getD]
    cases hj : lens[j]? with
    | none => simp
    | some x =>
        have hx := List.mem_of_getElem? hj
        have e1 := elementSize_le_listBitEncodingSize NB hx
        have e2 : x < 2 ^ n := SymPlGH.Record.Direct.CompileProg.lt_two_pow_of_size (by exact le_trans e1 hlens)
        simp only [Option.getD_some]
        omega
  set sc := Nat.size (inKMax (R := R) + 2) with hsc
  set Y := 2 ^ (n + 1) * (inKMax (R := R) + 2) with hY
  have hY2 : 2 * Mb + 2 ≤ Y := by
    have h1 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
    have h2 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [hY, hMb, h1]
    nlinarith
  have hok := aok_foldl (inK (R := R)) (fun j => lens.getD j 0) (topY code y) hK hL hY2 consumed 0 ([], [], 0, 0)
    (show AOK 0 Y (([] : List (ARec R.Perms)), ([] : List (ARec R.Perms)), 0, 0) from
      ⟨rfl, le_rfl, le_rfl, rfl, by simp⟩)
  simp only [Nat.zero_add] at hok
  generalize consumed.foldl (attrStep (inK (R := R)) (fun j => lens.getD j 0) (topY code y)) ([], [], 0, 0) = st
    at hok ⊢
  obtain ⟨stk, out, pos, v⟩ := st
  obtain ⟨hp, hv, hs, ho, hr⟩ := hok
  dsimp only at hp hv hs ho hr
  -- the fields of the records are below `2 ^ a`
  have hlt : inKMax (R := R) + 2 < 2 ^ sc := Nat.lt_size_self _
  have hfield : ∀ x : ℕ, x ≤ 2 ^ consumed.length * Y → x < 2 ^ (consumed.length + (n + 1) + sc) := by
    intro x hx
    have e : 2 ^ (consumed.length + (n + 1) + sc) = 2 ^ consumed.length * 2 ^ (n + 1) * 2 ^ sc := by
      rw [pow_add, pow_add]
    rw [e]
    have : 2 ^ consumed.length * Y < 2 ^ consumed.length * 2 ^ (n + 1) * 2 ^ sc := by
      rw [hY, Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hlt (Nat.two_pow_pos _)) (Nat.two_pow_pos _)
    omega
  have hrec : ∀ r ∈ stk ++ out, (arecBits R).size r ≤ 2 * consumed.length + 1 +
      (2 * (consumed.length + (n + 1) + sc) + 1 + (2 * (consumed.length + (n + 1) + sc) + 1 + permsSize R)) :=
    fun r hr0 => arec_size_le (hr r hr0).1 (hfield _ (hr r hr0).2.1) (hfield _ (hr r hr0).2.2)
  have hS := listBitEncoding_size_le (arecBits R) stk _ fun r hr0 => hrec r (List.mem_append_left _ hr0)
  have hO := listBitEncoding_size_le (arecBits R) out _ fun r hr0 => hrec r (List.mem_append_right _ hr0)
  have hS' : stk.length * (2 * consumed.length + 1 + (2 * (consumed.length + (n + 1) + sc) + 1 +
      (2 * (consumed.length + (n + 1) + sc) + 1 + permsSize R)) + 1) ≤
      consumed.length * (2 * consumed.length + 1 + (2 * (consumed.length + (n + 1) + sc) + 1 +
      (2 * (consumed.length + (n + 1) + sc) + 1 + permsSize R)) + 1) := Nat.mul_le_mul_right _ hs
  have hpos : Nat.size pos ≤ consumed.length := (natSize_le_self pos).trans (by omega)
  have hvv : Nat.size v ≤ consumed.length := (natSize_le_self v).trans hv
  have hsz : (astateBits R d).size ((lens, y), (stk, out, pos, v)) =
      2 * (prodBitEncoding (listBitEncoding NB) (listBitEncoding (finBitEncoding d))).size (lens, y) + 1 +
        (2 * (listBitEncoding (arecBits R)).size stk + 1 + (2 * (listBitEncoding (arecBits R)).size out + 1 +
          (2 * Nat.size pos + 1 + Nat.size v))) := by
    simp only [astateBits, prodBitEncoding_size, NB, natBitEncoding_size_eq_natSize]
  rw [ho] at hO
  rw [hsz]
  unfold recsCapC
  rw [← hsc]
  exact recsCap_arith (k := consumed.length) (a := consumed.length + (n + 1) + sc) hcons hctx (by omega) le_rfl
    (by omega) hO hpos hvv

/-- **The records of the tokens**, as a program on the lengths of the nodes, the tuple of variables and the tokens. -/
def recsProgram : Program ((List ℕ × List (Fin d)) × List CToken) (List (ARec R.Perms))
    (prodBitEncoding (prodBitEncoding (listBitEncoding NB) (listBitEncoding (finBitEncoding d)))
      (listBitEncoding ctokenBits)) (listBitEncoding (arecBits R)) :=
  ((projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _))).comp ((recsFoldProgram code).comp
    (((projectFirst _ _).fanout (constant _ (prodBitEncoding (listBitEncoding (arecBits R))
      (prodBitEncoding (listBitEncoding (arecBits R)) (prodBitEncoding NB NB))) ([], [], 0, 0))).fanout
        (projectSecond _ _)))

/-- The program of the records returns the records given by the fold of the attribute step over the tokens. -/
theorem recsProgram_run (lens : List ℕ) (y : List (Fin d)) (toks : List CToken) :
    (recsProgram code).run ((lens, y), toks) =
      (toks.foldl (attrStep (inK (R := R)) (fun j => lens.getD j 0) (topY code y)) ([], [], 0, 0)).2.1 := by
  simp only [recsProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, constant_run]
  rw [recsFoldProgram_run]

/-- **The program gives the records of the subterms** on the lengths of the nodes of the program. -/
theorem recsProgram_recsOf (P : DecoProgram) (y : List (Fin d)) (c : CExpr R.signature) :
    (recsProgram code).run ((SymPlGH.Record.Direct.CompileProg.lensOf P, y), c.tokens) =
      recsOf code (SymPlGH.Record.Direct.eraseDecorated P) y c 0 0 := by
  rw [recsProgram_run]
  have hlen : ∀ i b, (SymPlGH.Record.Direct.portWordAt (SymPlGH.Record.Direct.eraseDecorated P) (i, b)).length =
      (fun j => (SymPlGH.Record.Direct.CompileProg.lensOf P).getD j 0) i := fun i b =>
    (length_pw_erase (P := P) i b).trans (SymPlGH.Record.Direct.CompileProg.lensOf_getD P i).symm
  have h := attr_fold code (SymPlGH.Record.Direct.eraseDecorated P) y hlen c [] [] [] 0 0
  rw [List.append_nil] at h
  rw [h]
  simp

end Fold

end SymPlGH.Evaluation.Odd.Record.EvenProg
