module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkPass
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeIsland

/-!
# The tests of the island cores and of the blocks of the probe walk on the tokens

Lemma 14.37. The walk recognises
an island core, and the probe walk a composite read as one block, on the tokens of the subterm. The records of its own
tokens give the roots of the arms (the second arm ends just before the root, the first just before the first token of
the second), and the tag of the root token of a subterm is the tag of its constructor. So an island core is a
composite whose first arm is a table entry with the label of a closure (`islandTokProgram`, `islandTokProgram_tokens`), and the
probe walk reads a composite as a block when its first arm is neither a table entry of a local map nor the gate of a
word subdivision followed by the identities of the outer words (`blkTokProgram`, `blkTokProgram_tokens`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CToken ctokenBits eraseDecorated)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run lensOf)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## The tests on tokens and records -/

section Tests

variable (closeL localL stripL : ℕ → Bool)

/-- The first token of the subterm whose root token is at `p`. -/
abbrev startAt (recs : List (ARec R.Perms)) (p : ℕ) : ℕ := (recAt recs p).1

/-- **The island test on the tokens and records of a subterm**: a composite whose first arm is a table entry with the
label of a closure. -/
def islandTest (ts : List CToken) (recs : List (ARec R.Perms)) : Bool :=
  let p := ts.length - 1
  let fr := startAt recs (p - 1) - 1
  ((tokAt ts p).1 == 8) && ((tokAt ts fr).1 == 2) && closeL (tokAt ts fr).2.1

/-- **The block test of the probe walk on the tokens and records of a subterm**: a composite whose first arm is
neither a table entry of a closure or local map nor the gate of a word subdivision followed by the identities of the
outer words around its child. -/
def blkTest (ts : List CToken) (recs : List (ARec R.Perms)) : Bool :=
  let p := ts.length - 1
  let pg := p - 1
  let fr := startAt recs pg - 1
  let pT := pg - 1
  let pi := pT - 1
  let p1 := startAt recs pT - 1
  let loc := ((tokAt ts fr).1 == 2) && (closeL (tokAt ts fr).2.1 || localL (tokAt ts fr).2.1)
  let strip := ((tokAt ts fr).1 == 2) && stripL (tokAt ts fr).2.1 && ((tokAt ts pg).1 == 9) &&
    ((tokAt ts pT).1 == 9) && ((tokAt ts pi).1 == 3) && ((tokAt ts p1).1 == 3)
  ((tokAt ts p).1 == 8) && !(loc || strip)

end Tests

/-! ## The tests read the constructors -/

section Correct

variable {d : ℕ} (code : R.Perms ↪ Fin d) (closeL localL stripL : ℕ → Bool)

local notation "RC" => recsOf code (eraseDecorated []) ([] : List (Fin d))

/-- The tag at the root of a subterm of `c`. -/
theorem tag_sub {c s : CExpr R.signature} {q v : ℕ} (hs : SubAt c 0 0 s q v) :
    (tokAt c.tokens (rootAt q s)).1 = rootTag s := tag_root c hs

/-- The label at the root of a table entry of `c`. -/
theorem num_sub_table {c : CExpr R.signature} {l : ℕ} {a b : ℕ × Bool} {q v : ℕ}
    (hs : SubAt c 0 0 (CExpr.table (S := R.signature) l a b) q v) :
    (tokAt c.tokens (rootAt q (CExpr.table (S := R.signature) l a b))).2.1 = l := by
  rw [tokAt_root_eq hs]
  rfl

/-- **The island test reads the island cores.** -/
theorem islandTest_tokens (s : CExpr R.signature) :
    islandTest closeL s.tokens (RC s 0 0) = isIslandC closeL s := by
  have hroot : s.tokens.length - 1 = rootAt 0 s := by simp [rootAt]
  have htag := tag_sub (c := s) (SubAt.refl (c := s) (q := 0) (v := 0))
  unfold islandTest
  dsimp only
  rw [hroot, htag]
  cases s with
  | comp f g =>
      have hf := SubAt.compL (SubAt.refl (c := CExpr.comp f g) (q := 0) (v := 0))
      have hg := SubAt.compR (SubAt.refl (c := CExpr.comp f g) (q := 0) (v := 0))
      have e1 : rootAt 0 (CExpr.comp f g) - 1 = rootAt (0 + f.tokens.length) g := (rootAt_comp_g 0 f g).symm
      have e2 : startAt (RC (CExpr.comp f g) 0 0) (rootAt (0 + f.tokens.length) g) - 1 = rootAt 0 f := by
        unfold startAt
        rw [recAt_root code (eraseDecorated []) [] (CExpr.comp f g) hg]
        simp [recOf, rootAt]
      rw [e1, e2, tag_sub hf]
      cases f with
      | table l a b =>
          rw [num_sub_table hf]
          simp [rootTag, isIslandC]
      | select ls => cases ls <;> simp [rootTag, isIslandC]
      | _ => simp [rootTag, isIslandC]
  | select ls => cases ls <;> simp [rootTag, isIslandC]
  | _ => simp [rootTag, isIslandC]

/-- **The block test reads the composites read as blocks by the probe walk.** -/
theorem blkTest_tokens (s : CExpr R.signature) :
    blkTest closeL localL stripL s.tokens (RC s 0 0) =
      probeBlk (isLocalC closeL localL) (isStripC stripL) s := by
  have hroot : s.tokens.length - 1 = rootAt 0 s := by simp [rootAt]
  unfold blkTest
  dsimp only
  rw [hroot, tag_sub (c := s) (SubAt.refl (c := s) (q := 0) (v := 0))]
  cases s with
  | comp f g =>
      have hf := SubAt.compL (SubAt.refl (c := CExpr.comp f g) (q := 0) (v := 0))
      have hg := SubAt.compR (SubAt.refl (c := CExpr.comp f g) (q := 0) (v := 0))
      have e2 : startAt (RC (CExpr.comp f g) 0 0) (rootAt (0 + f.tokens.length) g) - 1 = rootAt 0 f := by
        unfold startAt
        rw [recAt_root code (eraseDecorated []) [] (CExpr.comp f g) hg]
        simp [recOf, rootAt]
      rw [(rootAt_comp_g 0 f g).symm, e2, tag_sub hf, tag_sub hg]
      cases f with
      | table l a b =>
          rw [num_sub_table hf]
          cases g with
          | tensor g₁ g₂ =>
              have hg₁ := SubAt.tens_l hg
              have hg₂ := SubAt.tens_r hg
              rw [(rootAt_tensor_g _ g₁ g₂).symm, tag_sub hg₂]
              cases g₂ with
              | tensor C i₂ =>
                  have hi₂ := SubAt.tens_r hg₂
                  have e5 : startAt (RC (CExpr.comp (CExpr.table l a b) (CExpr.tensor g₁ (CExpr.tensor C i₂))) 0 0)
                      (rootAt (0 + (CExpr.table (S := R.signature) l a b).tokens.length + g₁.tokens.length)
                        (CExpr.tensor C i₂)) - 1 =
                      rootAt (0 + (CExpr.table (S := R.signature) l a b).tokens.length) g₁ := by
                    unfold startAt
                    rw [recAt_root code (eraseDecorated []) [] _ hg₂]
                    simp only [recOf, rootAt]
                  rw [(rootAt_tensor_g _ C i₂).symm, e5, tag_sub hi₂, tag_sub hg₁]
                  cases g₁ with
                  | select ls => cases ls <;> cases i₂ <;> simp [rootTag, isLocalC, isStripC, probeBlk]
                  | _ =>
                      cases i₂ with
                      | select ls => cases ls <;> simp [rootTag, isLocalC, isStripC, probeBlk]
                      | _ => simp [rootTag, isLocalC, isStripC, probeBlk]
              | select ls => cases ls <;> simp [rootTag, isLocalC, isStripC, probeBlk]
              | _ => simp [rootTag, isLocalC, isStripC, probeBlk]
          | select ls => cases ls <;> simp [rootTag, isLocalC, isStripC, probeBlk]
          | _ => simp [rootTag, isLocalC, isStripC, probeBlk]
      | select ls => cases ls <;> simp [rootTag, isLocalC, isStripC, probeBlk]
      | _ => simp [rootTag, isLocalC, isStripC, probeBlk]
  | select ls => cases ls <;> simp [rootTag, probeBlk]
  | _ => simp [rootTag, probeBlk]

end Correct

/-! ## The tests as programs -/

section Programs

variable {d : ℕ} (code : R.Perms ↪ Fin d) (closeLP locLP stripLP : Program ℕ Bool NB BB)

local notation "TB" => listBitEncoding ctokenBits

/-- The records of a list of tokens, the lengths of the nodes and the tuple of variables empty. -/
def tokRecsProgram : Program (List CToken) (List (ARec R.Perms)) TB (listBitEncoding (arecBits R)) :=
  (recsProgram code).comp ((constant TB (prodBitEncoding (listBitEncoding NB) (listBitEncoding (finBitEncoding d)))
    (lensOf [], [])).fanout (Program.identity TB))

/-- The record program on the tokens of a node returns the records of the node. -/
theorem tokRecsProgram_tokens (c : CExpr R.signature) :
    (tokRecsProgram code).run c.tokens = recsOf code (eraseDecorated []) ([] : List (Fin d)) c 0 0 :=
  recsProgram_recsOf code [] [] c

/-- The token at a position of a list of tokens. -/
def tTokAt (p : Program (List CToken) ℕ TB NB) : Program (List CToken) CToken TB ctokenBits :=
  getDP p (Program.identity TB) (10, 0, (0, false), (0, false))

/-- The first token of the subterm at a position, read off the records of the list. -/
def tStartAt (p : Program (List CToken) ℕ TB NB) : Program (List CToken) ℕ TB NB :=
  (projectFirst _ _).comp (getDP p (tokRecsProgram code) (0, 0, 0, 1))

/-- The tag of a token. -/
def tTagOf (t : Program (List CToken) CToken TB ctokenBits) : Program (List CToken) ℕ TB NB := (projectFirst _ _).comp t

/-- The number of a token. -/
def tNumOf (t : Program (List CToken) CToken TB ctokenBits) : Program (List CToken) ℕ TB NB :=
  (projectFirst _ _).comp ((projectSecond _ _).comp t)

/-- The token program returns the token at the computed position. -/
@[simp] theorem tTokAt_run (p : Program (List CToken) ℕ TB NB) (ts : List CToken) :
    (tTokAt p).run ts = tokAt ts (p.run ts) := by
  simp [tTokAt, tokAt]

/-- The start program returns the start of the record at the computed position. -/
@[simp] theorem tStartAt_run (p : Program (List CToken) ℕ TB NB) (ts : List CToken) :
    (tStartAt code p).run ts = startAt ((tokRecsProgram code).run ts) (p.run ts) := by
  simp [tStartAt, startAt, recAt]

/-- The tag program returns the tag of the token. -/
@[simp] theorem tTagOf_run (t : Program (List CToken) CToken TB ctokenBits) (ts : List CToken) :
    (tTagOf t).run ts = (t.run ts).1 := rfl

/-- The number program returns the number of the token. -/
@[simp] theorem tNumOf_run (t : Program (List CToken) CToken TB ctokenBits) (ts : List CToken) :
    (tNumOf t).run ts = (t.run ts).2.1 := rfl

/-- The root token of a list of tokens. -/
def tRootProgram : Program (List CToken) ℕ TB NB := subP (lengthFramedList _) (constant _ NB 1)

/-- The root program returns the last position of the tokens. -/
@[simp] theorem tRootProgram_run (ts : List CToken) : tRootProgram.run ts = ts.length - 1 := by
  simp [tRootProgram]

/-- The equality of a number with a fixed number, as a test. -/
theorem isNatProgram_beq {I : Type} {eI : BitEncoding I} (x : Program I ℕ eI NB) (k : ℕ) (i : I) :
    (isNatProgram x k).run i = (x.run i == k) := by
  rw [isNatProgram_run]
  cases h : x.run i == k
  · simp only [beq_eq_false_iff_ne] at h
    simp [h]
  · simp only [beq_iff_eq] at h
    simp [h]

/-- **The island test as a program** on the tokens of a subterm. -/
def islandTokProgram : Program (List CToken) Bool TB BB :=
  let p := tRootProgram
  let fr := subP (tStartAt code (subP p (constant _ NB 1))) (constant _ NB 1)
  andBP (andBP (isNatProgram (tTagOf (tTokAt p)) 8) (isNatProgram (tTagOf (tTokAt fr)) 2)) (closeLP.comp (tNumOf (tTokAt fr)))

/-- The island test program returns the island test on the tokens and their records. -/
theorem islandTokProgram_run (ts : List CToken) :
    (islandTokProgram code closeLP).run ts = islandTest (fun l => closeLP.run l) ts ((tokRecsProgram code).run ts) := by
  simp only [islandTokProgram, andBP_run, isNatProgram_beq, Program.comp_run, tTagOf_run, tNumOf_run, tTokAt_run, tStartAt_run,
    subP_run, tRootProgram_run, constant_run, islandTest]

/-- **The island test program reads the island cores**, the closures being read by `closeLP`. -/
theorem islandTokProgram_tokens {closeL : ℕ → Bool} (hcl : ∀ l, closeLP.run l = closeL l) (s : CExpr R.signature) :
    (islandTokProgram code closeLP).run s.tokens = isIslandC closeL s := by
  rw [islandTokProgram_run, tokRecsProgram_tokens]
  have e : (fun l => closeLP.run l) = closeL := funext hcl
  rw [e]
  exact islandTest_tokens code closeL s

/-- **The block test of the probe walk as a program** on the tokens of a subterm. -/
def blkTokProgram : Program (List CToken) Bool TB BB :=
  let p := tRootProgram
  let pg := subP p (constant _ NB 1)
  let fr := subP (tStartAt code pg) (constant _ NB 1)
  let pT := subP pg (constant _ NB 1)
  let pi := subP pT (constant _ NB 1)
  let p1 := subP (tStartAt code pT) (constant _ NB 1)
  let tagAt (q : Program (List CToken) ℕ TB NB) := tTagOf (tTokAt q)
  let loc := andBP (isNatProgram (tagAt fr) 2) (locLP.comp (tNumOf (tTokAt fr)))
  let strip := andBP (andBP (andBP (andBP (andBP (isNatProgram (tagAt fr) 2) (stripLP.comp (tNumOf (tTokAt fr))))
    (isNatProgram (tagAt pg) 9)) (isNatProgram (tagAt pT) 9)) (isNatProgram (tagAt pi) 3)) (isNatProgram (tagAt p1) 3)
  andBP (isNatProgram (tagAt p) 8) (notP (orBP loc strip))

/-- The block test program returns the block test on the tokens and their records. -/
theorem blkTokProgram_run {closeL localL stripL : ℕ → Bool} (hlocL : ∀ l, locLP.run l = (closeL l || localL l))
    (hstripL : ∀ l, stripLP.run l = stripL l) (ts : List CToken) :
    (blkTokProgram code locLP stripLP).run ts = blkTest closeL localL stripL ts ((tokRecsProgram code).run ts) := by
  simp only [blkTokProgram, andBP_run, orBP_run, notP_run, isNatProgram_beq, Program.comp_run, tTagOf_run, tNumOf_run,
    tTokAt_run, tStartAt_run, subP_run, tRootProgram_run, constant_run, blkTest, hlocL, hstripL]

/-- **The block test program reads the composites read as blocks by the probe walk**, the labels being read by
`locLP` and `stripLP`. -/
theorem blkTokProgram_tokens {closeL localL stripL : ℕ → Bool} (hlocL : ∀ l, locLP.run l = (closeL l || localL l))
    (hstripL : ∀ l, stripLP.run l = stripL l) (s : CExpr R.signature) :
    (blkTokProgram code locLP stripLP).run s.tokens = probeBlk (isLocalC closeL localL) (isStripC stripL) s := by
  rw [blkTokProgram_run code locLP stripLP hlocL hstripL, tokRecsProgram_tokens]
  exact blkTest_tokens code closeL localL stripL s

end Programs

end SymPlGH.Evaluation.Odd.Record.EvenProg
