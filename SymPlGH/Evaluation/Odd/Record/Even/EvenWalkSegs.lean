module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkKeys
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkStepProgram
public import SymPlGH.Evaluation.Odd.Record.Even.EvenTermDescent
public import SymPlGH.Complexity.Structured.FramedList
public import SymPlGH.Complexity.Structured.FramedListAttachRetained
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.FramedListPrefixRange
public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.NaturalListSum

/-!
# The read cups and read caps of segment lists in the walk

See Section 12. A read cup or a read
cap of the walk is read at the keys of the segments of its oracle value, one key per segment (`readCupsM`,
`readCapsM`). As a program this is a loop over the keys from the last to the first (`cupsProgram`, `capsProgram`): the last key
gives the column of its key; every other key the split step of the column of its key around the column of the keys
after it, with the identities along the parts of the slots of its segments, computed on the tokens of the slots
(`cupLeafP`, `capLeafProgram`). The loop is a capped fold whose states are columns; a step adds at most six to the largest
weight of the columns it is given (`segFold_run`), so the cap is never reached. On the context of the program with its
tables, the loop is the read cup and the read cap of the segments read at their keys (`cupsP_run`, `capsP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CompressedExpansion DecoProgram DecoNode Letter Word OExpr Forced dualLetter
  eraseDecorated)
open SymPlGH.Record.Direct.CompileProg (NB BB LNB ifProgram ifProgram_run)

/-! ## Output bounds of programs -/

section Out

variable {I O : Type} {eI : BitEncoding I} {eO : BitEncoding O}

/-- The constant of the polynomial bound of the output of a program. -/
def progOutC (p : Program I O eI eO) : ℕ := Classical.choose p.outputSize

/-- The exponent of the polynomial bound of the output of a program. -/
def progOutE (p : Program I O eI eO) : ℕ := Classical.choose (Classical.choose_spec p.outputSize)

/-- **The output of a program is polynomially bounded in its input.** -/
theorem prog_out_le (p : Program I O eI eO) (x : I) :
    eO.size (p.run x) ≤ progOutC p * (eI.size x + 1) ^ progOutE p :=
  Classical.choose_spec (Classical.choose_spec p.outputSize) x

end Out

/-! ## The slots of segment lists on tokens -/

section Tokens

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- The references of the slots of the read cup of a list of segments: the segments in the other orientation, then
the segments in the reverse order. -/
def cupRefs (ks : List (ℕ × Bool × R.Perms)) : List (ℕ × R.Perms × Bool) :=
  (ks.map fun k => (k.1, k.2.2, !k.2.1)) ++ (ks.reverse.map fun k => (k.1, k.2.2, k.2.1))

/-- The references of the slots of the read cap of a list of segments: the segments in the reverse order, then the
segments in the other orientation. -/
def capRefs (ks : List (ℕ × Bool × R.Perms)) : List (ℕ × R.Perms × Bool) :=
  (ks.reverse.map fun k => (k.1, k.2.2, k.2.1)) ++ (ks.map fun k => (k.1, k.2.2, !k.2.1))

/-- The read cups of a list of segments are the concatenation of the references of their cup keys. -/
theorem cupSegs_refs (ks : List (ℕ × Bool × R.Perms)) :
    cupSegs (R := R) ks = DecoSel.catAll ((cupRefs ks).map fun r => .ref r.1 r.2.1 r.2.2) := by
  simp only [cupSegs, cupRefs, List.map_append, List.map_map, Function.comp_def]

/-- The read caps of a list of segments are the concatenation of the references of their cap keys. -/
theorem capSegs_refs (ks : List (ℕ × Bool × R.Perms)) :
    capSegs (R := R) ks = DecoSel.catAll ((capRefs ks).map fun r => .ref r.1 r.2.1 r.2.2) := by
  simp only [capSegs, capRefs, List.map_append, List.map_map, Function.comp_def]

/-- **The tokens of a concatenation of references closed by the empty word.** -/
def catAllToks (rs : List (ℕ × R.Perms × Bool)) : List (Tok R) :=
  rs.map (fun r => refTok r.1 r.2.1 r.2.2) ++ [litTok []] ++ rs.map fun _ => catTok

/-- The tokens of the concatenation of references are `catAllToks` of the references. -/
theorem tokens_catAll_refs : ∀ rs : List (ℕ × R.Perms × Bool),
    (DecoSel.catAll (R := R) (rs.map fun r => DecoSel.ref r.1 r.2.1 r.2.2)).tokens = catAllToks rs
  | [] => rfl
  | r :: rs => by
      rw [List.map_cons, DecoSel.catAll, tokens_cat, tokens_catAll_refs rs]
      have e : List.replicate rs.length (catTok : Tok R) ++ [catTok] = catTok :: List.replicate rs.length catTok :=
        (List.replicate_succ' ..).symm.trans (List.replicate_succ ..)
      simp only [catAllToks, List.map_cons, List.map_const', List.cons_append, List.nil_append, List.append_assoc, e]
      rfl

/-- The concatenation of references has no duplicated references. -/
theorem noDupRef_catAll_refs : ∀ rs : List (ℕ × R.Perms × Bool),
    NoDupRef (DecoSel.catAll (R := R) (rs.map fun r => DecoSel.ref r.1 r.2.1 r.2.2))
  | [] => trivial
  | _ :: rs => ⟨trivial, noDupRef_catAll_refs rs⟩

/-- The tokens of the read cups of segments are `catAllToks` of their cup references. -/
theorem tokens_cupSegs (ks : List (ℕ × Bool × R.Perms)) : (cupSegs (R := R) ks).tokens = catAllToks (cupRefs ks) := by
  rw [cupSegs_refs, tokens_catAll_refs]

/-- The tokens of the read caps of segments are `catAllToks` of their cap references. -/
theorem tokens_capSegs (ks : List (ℕ × Bool × R.Perms)) : (capSegs (R := R) ks).tokens = catAllToks (capRefs ks) := by
  rw [capSegs_refs, tokens_catAll_refs]

/-- The read cups of segments have no duplicated references. -/
theorem noDupRef_cupSegs (ks : List (ℕ × Bool × R.Perms)) : NoDupRef (cupSegs (R := R) ks) := by
  rw [cupSegs_refs]
  exact noDupRef_catAll_refs _

/-- The read caps of segments have no duplicated references. -/
theorem noDupRef_capSegs (ks : List (ℕ × Bool × R.Perms)) : NoDupRef (capSegs (R := R) ks) := by
  rw [capSegs_refs]
  exact noDupRef_catAll_refs _

end Tokens

/-! ## The key lists and the slots as programs -/

section KeyPrograms

variable {L : ExactFieldPresentation} {R : RecordDatum L}

variable (R) in
/-- The encoding of a reference of a term: its node, member and orientation. -/
abbrev refBits : BitEncoding (ℕ × R.Perms × Bool) := prodBitEncoding NB (prodBitEncoding permsBits BB)

variable (R) in
/-- The encoding of the key of a segment: its node, orientation and member. -/
abbrev segKeyBits : BitEncoding (ℕ × Bool × R.Perms) := prodBitEncoding NB (prodBitEncoding BB permsBits)

/-- The references of a term on its tokens, as a program. -/
def refsTP : Program (List (Tok R)) (List (ℕ × R.Perms × Bool)) (termBits R) (listBitEncoding (refBits R)) :=
  (mapFramedList ((tokNode (Program.identity (tokBits R))).fanout ((tokMember (Program.identity (tokBits R))).fanout
    (tokOrient (Program.identity (tokBits R)))))).comp
    (filterFramedList (isNatProgram (tokTag (Program.identity (tokBits R))) 1))

/-- The program of the references of a term returns `refsT`. -/
@[simp] theorem refsTP_run (ts : List (Tok R)) : (refsTP (R := R)).run ts = refsT ts := by
  simp only [refsTP, refsT, Program.comp_run, mapFramedList_run, filterFramedList_run]
  congr 1

/-- The key of the segment of a reference: the other orientation. -/
def keyOfRefProgram : Program (ℕ × R.Perms × Bool) (ℕ × Bool × R.Perms) (refBits R) (segKeyBits R) :=
  (projectFirst _ _).fanout ((notP ((projectSecond _ _).comp (projectSecond _ _))).fanout
    ((projectFirst _ _).comp (projectSecond _ _)))

/-- The program of the key of a reference returns its node, the negated orientation and its member. -/
@[simp] theorem keyOfRefProgram_run : (keyOfRefProgram (R := R)).run = fun r => (r.1, !r.2.2, r.2.1) := by
  funext r
  simp [keyOfRefProgram]

/-- **The keys of the segments of a read cup on the tokens of its oracle value**, as a program. -/
def cupKeysTP : Program (List (Tok R)) (List (ℕ × Bool × R.Perms)) (termBits R) (listBitEncoding (segKeyBits R)) :=
  (mapFramedList keyOfRefProgram).comp ((takeFramedList (refBits R)).comp
    ((divTwo.comp ((lengthFramedList _).comp refsTP)).fanout refsTP))

/-- **The keys of the segments of a read cap on the tokens of its oracle value**, as a program. -/
def capKeysTP : Program (List (Tok R)) (List (ℕ × Bool × R.Perms)) (termBits R) (listBitEncoding (segKeyBits R)) :=
  (mapFramedList keyOfRefProgram).comp ((dropVariableFramedList (refBits R)).comp
    ((divTwo.comp ((lengthFramedList _).comp refsTP)).fanout refsTP))

/-- The program of the cup keys of a term returns `cupKeysT`. -/
@[simp] theorem cupKeysTP_run (ts : List (Tok R)) : (cupKeysTP (R := R)).run ts = cupKeysT ts := by
  simp [cupKeysTP, cupKeysT]

/-- The program of the cap keys of a term returns `capKeysT`. -/
@[simp] theorem capKeysTP_run (ts : List (Tok R)) : (capKeysTP (R := R)).run ts = capKeysT ts := by
  simp [capKeysTP, capKeysT]

/-- The reference of a key in the other orientation. -/
def refFlipProgram : Program (ℕ × Bool × R.Perms) (ℕ × R.Perms × Bool) (segKeyBits R) (refBits R) :=
  (projectFirst _ _).fanout (((projectSecond _ _).comp (projectSecond _ _)).fanout
    (notP ((projectFirst _ _).comp (projectSecond _ _))))

/-- The reference of a key in its own orientation. -/
def refKeepProgram : Program (ℕ × Bool × R.Perms) (ℕ × R.Perms × Bool) (segKeyBits R) (refBits R) :=
  (projectFirst _ _).fanout (((projectSecond _ _).comp (projectSecond _ _)).fanout
    ((projectFirst _ _).comp (projectSecond _ _)))

/-- The program of the flipped reference of a key returns its node, member and negated orientation. -/
@[simp] theorem refFlipProgram_run : (refFlipProgram (R := R)).run = fun k => (k.1, k.2.2, !k.2.1) := by
  funext k
  simp [refFlipProgram]

/-- The program of the reference of a key returns its node, member and orientation. -/
@[simp] theorem refKeepProgram_run : (refKeepProgram (R := R)).run = fun k => (k.1, k.2.2, k.2.1) := by
  funext k
  simp [refKeepProgram]

/-- The references of the slots of the read cup of a list of segments, as a program. -/
def cupRefsProgram : Program (List (ℕ × Bool × R.Perms)) (List (ℕ × R.Perms × Bool)) (listBitEncoding (segKeyBits R))
    (listBitEncoding (refBits R)) :=
  appP (mapFramedList refFlipProgram) ((mapFramedList refKeepProgram).comp (reverseFramedList _))

/-- The references of the slots of the read cap of a list of segments, as a program. -/
def capRefsProgram : Program (List (ℕ × Bool × R.Perms)) (List (ℕ × R.Perms × Bool)) (listBitEncoding (segKeyBits R))
    (listBitEncoding (refBits R)) :=
  appP ((mapFramedList refKeepProgram).comp (reverseFramedList _)) (mapFramedList refFlipProgram)

/-- The program of the cup references returns `cupRefs`. -/
@[simp] theorem cupRefsProgram_run (ks : List (ℕ × Bool × R.Perms)) : (cupRefsProgram (R := R)).run ks = cupRefs ks := by
  simp [cupRefsProgram, cupRefs]

/-- The program of the cap references returns `capRefs`. -/
@[simp] theorem capRefsProgram_run (ks : List (ℕ × Bool × R.Perms)) : (capRefsProgram (R := R)).run ks = capRefs ks := by
  simp [capRefsProgram, capRefs]

/-- The token of a reference given by its node, member and orientation, as a program. -/
def refTokOfProgram : Program (ℕ × R.Perms × Bool) (Tok R) (refBits R) (tokBits R) :=
  mkTok (constant _ NB 1) (constant _ _ []) (projectFirst _ _) ((projectFirst _ _).comp (projectSecond _ _))
    ((projectSecond _ _).comp (projectSecond _ _))

/-- **The tokens of a concatenation of references closed by the empty word**, as a program. -/
def catAllToksProgram : Program (List (ℕ × R.Perms × Bool)) (List (Tok R)) (listBitEncoding (refBits R)) (termBits R) :=
  appP (appP (mapFramedList refTokOfProgram) (singleProgram (constant _ (tokBits R) (litTok []))))
    (mapFramedList (constant _ (tokBits R) catTok))

/-- The program of the tokens of a concatenation of references returns `catAllToks`. -/
@[simp] theorem catAllToksProgram_run (rs : List (ℕ × R.Perms × Bool)) : (catAllToksProgram (R := R)).run rs = catAllToks rs := by
  have e1 : (refTokOfProgram (R := R)).run = fun r => refTok r.1 r.2.1 r.2.2 := by
    funext r
    rfl
  have e2 : (constant (refBits R) (tokBits R) catTok).run = fun _ => catTok := by
    funext r
    rfl
  simp only [catAllToksProgram, catAllToks, appP_run, singleProgram_run, constant_run, mapFramedList_run, e1, e2]

end KeyPrograms

/-! ## The data of a step of the loop -/

section Data

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ)

/-- **The data of a step of the loop over the keys**: the key and its twist, the keys after it, and the context of the
program with its tables. -/
abbrev SegE := ((ℕ × Bool × R.Perms) × R.Perms) × (List (ℕ × Bool × R.Perms) × RIn T Gl)

/-- The encoding of the data of a step. -/
abbrev segEBits : BitEncoding (SegE T Gl) :=
  prodBitEncoding (prodBitEncoding (segKeyBits R) permsBits)
    (prodBitEncoding (listBitEncoding (segKeyBits R)) (rinBits T LB Gl))

/-- The encoding of three columns. -/
abbrev col3Bits : BitEncoding ((Fin M.blocks → T.Entry) × (Fin M.blocks → T.Entry) × (Fin M.blocks → T.Entry)) :=
  prodBitEncoding (colBits T LB) (prodBitEncoding (colBits T LB) (colBits T LB))

/-- The key of the step. -/
def sgK : Program (SegE T Gl) (ℕ × Bool × R.Perms) (segEBits T LB Gl) (segKeyBits R) :=
  (projectFirst _ _).comp (projectFirst _ _)
/-- The twist of the step. -/
def sgH : Program (SegE T Gl) R.Perms (segEBits T LB Gl) permsBits := (projectSecond _ _).comp (projectFirst _ _)
/-- The keys after the key of the step. -/
def sgSfx : Program (SegE T Gl) (List (ℕ × Bool × R.Perms)) (segEBits T LB Gl) (listBitEncoding (segKeyBits R)) :=
  (projectFirst _ _).comp (projectSecond _ _)
/-- The context of the step. -/
def sgRI : Program (SegE T Gl) (RIn T Gl) (segEBits T LB Gl) (rinBits T LB Gl) :=
  (projectSecond _ _).comp (projectSecond _ _)
/-- The node of the key of the step. -/
def sgJ : Program (SegE T Gl) ℕ (segEBits T LB Gl) NB := (projectFirst _ _).comp (sgK T LB Gl)
/-- The orientation of the key of the step. -/
def sgB : Program (SegE T Gl) Bool (segEBits T LB Gl) BB :=
  (projectFirst _ _).comp ((projectSecond _ _).comp (sgK T LB Gl))
/-- The member of the key of the step. -/
def sgG : Program (SegE T Gl) R.Perms (segEBits T LB Gl) permsBits :=
  (projectSecond _ _).comp ((projectSecond _ _).comp (sgK T LB Gl))
/-- The decorated program with its lengths and values. -/
def sgC : Program (SegE T Gl) (DCtx R) (segEBits T LB Gl) (dctxBits R) := (xC T LB Gl).comp (sgRI T LB Gl)
/-- The tables of the identities. -/
def sgId : Program (SegE T Gl) (List (IdTab T)) (segEBits T LB Gl) (listBitEncoding (tabBits T LB (idKeyCard R))) :=
  (xId T LB Gl).comp (sgRI T LB Gl)
/-- The tables of the other line keys. -/
def sgRt : Program (SegE T Gl) (List (RestTab T Gl)) (segEBits T LB Gl)
    (listBitEncoding (tabBits T LB (restKeyCard R Gl.length))) :=
  (xRt T LB Gl).comp (sgRI T LB Gl)
/-- The lengths of the nodes. -/
def sgLens : Program (SegE T Gl) (List ℕ) (segEBits T LB Gl) LNB :=
  (projectFirst _ _).comp ((projectSecond _ _).comp (sgC T LB Gl))

/-- The key program returns the key of the step. -/
@[simp] theorem sgK_run (x : SegE T Gl) : (sgK T LB Gl).run x = x.1.1 := rfl
/-- The twist program returns the twist of the step. -/
@[simp] theorem sgH_run (x : SegE T Gl) : (sgH T LB Gl).run x = x.1.2 := rfl
/-- The suffix program returns the keys after the key of the step. -/
@[simp] theorem sgSfx_run (x : SegE T Gl) : (sgSfx T LB Gl).run x = x.2.1 := rfl
/-- The context program returns the context of the step. -/
@[simp] theorem sgRI_run (x : SegE T Gl) : (sgRI T LB Gl).run x = x.2.2 := rfl
/-- The node program returns the node of the key. -/
@[simp] theorem sgJ_run (x : SegE T Gl) : (sgJ T LB Gl).run x = x.1.1.1 := rfl
/-- The orientation program returns the orientation of the key. -/
@[simp] theorem sgB_run (x : SegE T Gl) : (sgB T LB Gl).run x = x.1.1.2.1 := rfl
/-- The member program returns the member of the key. -/
@[simp] theorem sgG_run (x : SegE T Gl) : (sgG T LB Gl).run x = x.1.1.2.2 := rfl
/-- The program of the decorated program context returns it. -/
@[simp] theorem sgC_run (x : SegE T Gl) : (sgC T LB Gl).run x = x.2.2.1.1.1 := rfl
/-- The program of the identity tables returns them. -/
@[simp] theorem sgId_run (x : SegE T Gl) : (sgId T LB Gl).run x = x.2.2.1.1.2.2.2 := rfl
/-- The program of the tables of the other line keys returns them. -/
@[simp] theorem sgRt_run (x : SegE T Gl) : (sgRt T LB Gl).run x = x.2.2.1.2 := rfl
/-- The program of the node lengths returns them. -/
@[simp] theorem sgLens_run (x : SegE T Gl) : (sgLens T LB Gl).run x = x.2.2.1.1.1.2.1 := rfl

/-- The length of the node of a key, from the lengths of the nodes. -/
def keyLenProgram : Program ((ℕ × Bool × R.Perms) × List ℕ) ℕ (prodBitEncoding (segKeyBits R) LNB) NB :=
  getDP ((projectFirst _ _).comp (projectFirst _ _)) (projectSecond _ _) 0

/-- The program of the length of a key returns the length of its node. -/
@[simp] theorem keyLenProgram_run (k : ℕ × Bool × R.Perms) (lens : List ℕ) :
    (keyLenProgram (R := R)).run (k, lens) = lens.getD k.1 0 := by
  simp [keyLenProgram]

/-- The number of letters of the word of the key of the step. -/
def sgNxProgram : Program (SegE T Gl) ℕ (segEBits T LB Gl) NB := getDP (sgJ T LB Gl) (sgLens T LB Gl) 0

/-- The number of letters of the words of the keys after the key of the step. -/
def sgNyProgram : Program (SegE T Gl) ℕ (segEBits T LB Gl) NB :=
  naturalListSum.comp ((mapFramedList keyLenProgram).comp
    ((attachRetainedToFramedList _ _).comp ((sgSfx T LB Gl).fanout (sgLens T LB Gl))))

/-- The program of the length of the key of the step returns the length of its node. -/
@[simp] theorem sgNxProgram_run (x : SegE T Gl) : (sgNxProgram T LB Gl).run x = x.2.2.1.1.1.2.1.getD x.1.1.1 0 := by
  simp [sgNxProgram]

/-- The program of the length of the suffix returns the summed lengths of the nodes of the keys after the step. -/
@[simp] theorem sgNyProgram_run (x : SegE T Gl) :
    (sgNyProgram T LB Gl).run x = (x.2.1.map fun k => x.2.2.1.1.1.2.1.getD k.1 0).sum := by
  simp [sgNyProgram, Function.comp_def]

end Data

/-! ## The columns of the keys -/

section Looks

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ) {J : Type} {eJ : BitEncoding J}

/-- **The column of a key of the last letter in the tables of a node**, as a program on any input. -/
def restColG (rt : Program J (List (RestTab T Gl)) eJ (listBitEncoding (tabBits T LB (restKeyCard R Gl.length))))
    (j : Program J ℕ eJ NB) (key : Program J (Fin 3 × (Bool × R.Perms × R.Perms)) eJ keyLBits) :
    Program J (Fin M.blocks → T.Entry) eJ (colBits T LB) :=
  let tab : Program J (RestTab T Gl) eJ (tabBits T LB (restKeyCard R Gl.length)) := getDP j rt fun _ => noneCol T
  let idx : Program J (Fin (restKeyCard R Gl.length)) eJ (finBitEncoding _) :=
    (ofFiniteDomain keyLBits (finBitEncoding (restKeyCard R Gl.length))
      (fun k => restKeyEquiv Gl.length (.inl k))).comp key
  (selectFiniteProgram (finBitEncoding (restKeyCard R Gl.length)) (tabBits T LB (restKeyCard R Gl.length))
    (colBits T LB) (fun k => finitePiGet (fun _ => colBits T LB) k) (noneCol T)).comp (idx.fanout tab)

/-- The program of a column of the tables of the other line keys returns the column at the node and key. -/
@[simp] theorem restColG_run
    (rt : Program J (List (RestTab T Gl)) eJ (listBitEncoding (tabBits T LB (restKeyCard R Gl.length))))
    (j : Program J ℕ eJ NB) (key : Program J (Fin 3 × (Bool × R.Perms × R.Perms)) eJ keyLBits) (x : J) :
    (restColG T LB Gl rt j key).run x = restAt T Gl (rt.run x) (j.run x) (.inl (key.run x)) := by
  funext col
  simp [restColG, restAt]

variable (cupFbP : Program (Word × R.Perms × SelWord R × Fin M.blocks) T.Entry
      (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (finBitEncoding M.blocks)))) (eBits T LB))
  (capFbP : Program (Word × R.Perms × SelWord R × SelWord R × Fin M.blocks) T.Entry
      (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (prodBitEncoding swBits (finBitEncoding M.blocks))))) (eBits T LB))

/-- The column of the expansion of the read cup of the empty word at a twist. -/
def cupFbColG (h : Program J R.Perms eJ permsBits) : Program J (Fin M.blocks → T.Entry) eJ (colBits T LB) :=
  colTableProgram T LB fun c => cupFbP.comp ((constant _ (listBitEncoding letterBits) []).fanout
    (h.fanout ((constant _ swBits []).fanout (constant _ (finBitEncoding M.blocks) c))))

/-- The column of the expansion of the read cap of the empty word at a twist. -/
def capFbColG (h : Program J R.Perms eJ permsBits) : Program J (Fin M.blocks → T.Entry) eJ (colBits T LB) :=
  colTableProgram T LB fun c => capFbP.comp ((constant _ (listBitEncoding letterBits) []).fanout
    (h.fanout ((constant _ swBits []).fanout ((constant _ swBits []).fanout
      (constant _ (finBitEncoding M.blocks) c)))))

/-- The program of the cup fallback column returns the fallback at the empty word and the twist. -/
@[simp] theorem cupFbColG_run (h : Program J R.Perms eJ permsBits) (x : J) :
    (cupFbColG T LB cupFbP h).run x = fun col => cupFbP.run ([], h.run x, [], col) := by
  funext col
  simp [cupFbColG]

/-- The program of the cap fallback column returns the fallback at the empty words and the twist. -/
@[simp] theorem capFbColG_run (h : Program J R.Perms eJ permsBits) (x : J) :
    (capFbColG T LB capFbP h).run x = fun col => capFbP.run ([], h.run x, [], [], col) := by
  funext col
  simp [capFbColG]

/-- **The column of a read cup key**, as a program on any input. -/
def cupLookG (rt : Program J (List (RestTab T Gl)) eJ (listBitEncoding (tabBits T LB (restKeyCard R Gl.length))))
    (j : Program J ℕ eJ NB) (b : Program J Bool eJ BB) (g h : Program J R.Perms eJ permsBits) :
    Program J (Fin M.blocks → T.Entry) eJ (colBits T LB) :=
  ifProgram (ltP j ((lengthFramedList _).comp rt))
    (restColG T LB Gl rt j ((constant _ (finBitEncoding 3) 0).fanout (b.fanout (g.fanout h))))
    (cupFbColG T LB cupFbP h)

/-- **The column of a read cap key**, as a program on any input. -/
def capLookG (rt : Program J (List (RestTab T Gl)) eJ (listBitEncoding (tabBits T LB (restKeyCard R Gl.length))))
    (j : Program J ℕ eJ NB) (b : Program J Bool eJ BB) (g h : Program J R.Perms eJ permsBits) :
    Program J (Fin M.blocks → T.Entry) eJ (colBits T LB) :=
  ifProgram (ltP j ((lengthFramedList _).comp rt))
    (restColG T LB Gl rt j ((constant _ (finBitEncoding 3) 1).fanout (b.fanout (g.fanout h))))
    (capFbColG T LB capFbP h)

/-- The program of the cup lookup returns the cup column of the tables at the node, orientation and labels. -/
@[simp] theorem cupLookG_run
    (rt : Program J (List (RestTab T Gl)) eJ (listBitEncoding (tabBits T LB (restKeyCard R Gl.length))))
    (j : Program J ℕ eJ NB) (b : Program J Bool eJ BB) (g h : Program J R.Perms eJ permsBits) (x : J) :
    (cupLookG T LB Gl cupFbP rt j b g h).run x =
      fun col => cupLook T LB Gl cupFbP (rt.run x) (rt.run x).length (j.run x) (b.run x) (g.run x) (h.run x) col := by
  funext col
  simp only [cupLookG, ifProgram_run, ltP_run, lengthFramedList_run, Program.comp_run, restColG_run, Program.fanout_run,
    constant_run, cupFbColG_run, cupLook]
  by_cases hj : j.run x < (rt.run x).length <;> simp [hj]

/-- The program of the cap lookup returns the cap column of the tables at the node, orientation and labels. -/
@[simp] theorem capLookG_run
    (rt : Program J (List (RestTab T Gl)) eJ (listBitEncoding (tabBits T LB (restKeyCard R Gl.length))))
    (j : Program J ℕ eJ NB) (b : Program J Bool eJ BB) (g h : Program J R.Perms eJ permsBits) (x : J) :
    (capLookG T LB Gl capFbP rt j b g h).run x =
      fun col => capLook T LB Gl capFbP (rt.run x) (rt.run x).length (j.run x) (b.run x) (g.run x) (h.run x) col := by
  funext col
  simp only [capLookG, ifProgram_run, ltP_run, lengthFramedList_run, Program.comp_run, restColG_run, Program.fanout_run,
    constant_run, capFbColG_run, capLook]
  by_cases hj : j.run x < (rt.run x).length <;> simp [hj]

end Looks

/-! ## The steps of the loop -/

section Steps

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ)
  (cupFbP : Program (Word × R.Perms × SelWord R × Fin M.blocks) T.Entry
      (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (finBitEncoding M.blocks)))) (eBits T LB))
  (capFbP : Program (Word × R.Perms × SelWord R × SelWord R × Fin M.blocks) T.Entry
      (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (prodBitEncoding swBits (finBitEncoding M.blocks))))) (eBits T LB))
  (leafP : Program (R.Perms × SelWord R) (Fin M.blocks → T.Entry) (prodBitEncoding permsBits swBits)
    (colBits T LB)) (LK : ℕ)

/-- The identity along a term at a twist, read in the tables of the identities of the step. -/
def sgIdProgram (h : Program (SegE T Gl) R.Perms (segEBits T LB Gl) permsBits)
    (ts : Program (SegE T Gl) (List (Tok R)) (segEBits T LB Gl) (termBits R)) :
    Program (SegE T Gl) (Fin M.blocks → T.Entry) (segEBits T LB Gl) (colBits T LB) :=
  (idFoldProgram T LB leafP LK).comp (((sgId T LB Gl).fanout h).fanout ts)

/-- The tokens of the slots of the read cup of the key of the step and the keys after it. -/
def cupTauProgram : Program (SegE T Gl) (List (Tok R)) (segEBits T LB Gl) (termBits R) :=
  catAllToksProgram.comp (cupRefsProgram.comp (consP (sgK T LB Gl) (sgSfx T LB Gl)))

/-- The tokens of the slots of the read cap of the key of the step and the keys after it. -/
def capTauProgram : Program (SegE T Gl) (List (Tok R)) (segEBits T LB Gl) (termBits R) :=
  catAllToksProgram.comp (capRefsProgram.comp (consP (sgK T LB Gl) (sgSfx T LB Gl)))

/-- The program of the cup term of a step returns the tokens of the cup references of the key and its suffix. -/
@[simp] theorem cupTauProgram_run (x : SegE T Gl) : (cupTauProgram T LB Gl).run x = catAllToks (cupRefs (x.1.1 :: x.2.1)) := by
  simp [cupTauProgram]

/-- The program of the cap term of a step returns the tokens of the cap references of the key and its suffix. -/
@[simp] theorem capTauProgram_run (x : SegE T Gl) : (capTauProgram T LB Gl).run x = catAllToks (capRefs (x.1.1 :: x.2.1)) := by
  simp [capTauProgram]

/-- The tokens of the slots of the read cup of the step with the slots of the keys after it cut out: the slots of its
key and those of its dual. -/
def cupMidProgram : Program (SegE T Gl) (List (Tok R)) (segEBits T LB Gl) (termBits R) :=
  appP (appP ((termTakeProgram R).comp ((sgC T LB Gl).fanout ((cupTauProgram T LB Gl).fanout (sgNxProgram T LB Gl))))
      ((termDropProgram R).comp ((sgC T LB Gl).fanout ((cupTauProgram T LB Gl).fanout
        (addP (sgNxProgram T LB Gl) (addP (sgNyProgram T LB Gl) (sgNyProgram T LB Gl)))))))
    (singleProgram (constant _ (tokBits R) catTok))

/-- The tokens of the input of the read cap of the step: its slots moved back by the twist. -/
def capSigProgram : Program (SegE T Gl) (List (Tok R)) (segEBits T LB Gl) (termBits R) :=
  termMoveProgram.comp (((ofFiniteDomain permsBits permsBits fun g : R.Perms => g⁻¹).comp (sgH T LB Gl)).fanout
    (capTauProgram T LB Gl))

/-- The number of letters of the slots of the keys after the key of the step and of the key and its dual. -/
def capN2Program : Program (SegE T Gl) ℕ (segEBits T LB Gl) NB :=
  addP (sgNyProgram T LB Gl) (addP (sgNxProgram T LB Gl) (sgNxProgram T LB Gl))

/-- **The columns of a step of the read cup of a list of segments**: the column of its key at its twist, and the
identities at the twist `1` along the two parts of the slots of its key beside the slots of its dual (Section 14). -/
def cupLeafP : Program (SegE T Gl) ((Fin M.blocks → T.Entry) × (Fin M.blocks → T.Entry) × (Fin M.blocks → T.Entry))
    (segEBits T LB Gl) (col3Bits T LB) :=
  (cupLookG T LB Gl cupFbP (sgRt T LB Gl) (sgJ T LB Gl) (sgB T LB Gl) (sgG T LB Gl) (sgH T LB Gl)).fanout
    ((sgIdProgram T LB Gl leafP LK (constant _ _ 1)
        ((termTakeProgram R).comp ((sgC T LB Gl).fanout ((cupMidProgram T LB Gl).fanout (sgNxProgram T LB Gl))))).fanout
      (sgIdProgram T LB Gl leafP LK (constant _ _ 1)
        ((termDropProgram R).comp ((sgC T LB Gl).fanout ((cupMidProgram T LB Gl).fanout (sgNxProgram T LB Gl))))))

/-- **The columns of a step of the read cap of a list of segments**: the column of its key at its twist, and the
identities at its twist along the two parts of its input, the slots of the keys after it and those after its key and
its dual. -/
def capLeafProgram : Program (SegE T Gl) ((Fin M.blocks → T.Entry) × (Fin M.blocks → T.Entry) × (Fin M.blocks → T.Entry))
    (segEBits T LB Gl) (col3Bits T LB) :=
  (capLookG T LB Gl capFbP (sgRt T LB Gl) (sgJ T LB Gl) (sgB T LB Gl) (sgG T LB Gl) (sgH T LB Gl)).fanout
    ((sgIdProgram T LB Gl leafP LK (sgH T LB Gl)
        ((termTakeProgram R).comp ((sgC T LB Gl).fanout (((termTakeProgram R).comp ((sgC T LB Gl).fanout
          ((capSigProgram T LB Gl).fanout (capN2Program T LB Gl)))).fanout (sgNyProgram T LB Gl))))).fanout
      (sgIdProgram T LB Gl leafP LK (sgH T LB Gl)
        ((termDropProgram R).comp ((sgC T LB Gl).fanout ((capSigProgram T LB Gl).fanout (capN2Program T LB Gl))))))

/-- **A step of the read cup of a list of segments**: at the last key the column of its key, at every other key the
split step of the column of its key around the identity of its slots beside the column of the keys after it. -/
def cupStepF (s : Fin M.blocks → T.Entry) (e : SegE T Gl)
    (lp : (Fin M.blocks → T.Entry) × (Fin M.blocks → T.Entry) × (Fin M.blocks → T.Entry)) : Fin M.blocks → T.Entry :=
  if e.2.1.length = 0 then lp.1 else compCol T lp.1 (tensCol T (tensCol T lp.2.1 s) lp.2.2)

/-- **A step of the read cap of a list of segments**: at the last key the column of its key, at every other key the
split step of the identities beside the column of its key inside the column of the keys after it. -/
def capStepF (s : Fin M.blocks → T.Entry) (e : SegE T Gl)
    (lp : (Fin M.blocks → T.Entry) × (Fin M.blocks → T.Entry) × (Fin M.blocks → T.Entry)) : Fin M.blocks → T.Entry :=
  if e.2.1.length = 0 then lp.1 else compCol T (tensCol T (tensCol T lp.2.1 lp.1) lp.2.2) s

/-- The test of the last key of the loop. -/
def sgLastProgram : Program ((Fin M.blocks → T.Entry) × SegE T Gl) Bool
    (prodBitEncoding (colBits T LB) (segEBits T LB Gl)) BB :=
  isNatProgram ((lengthFramedList _).comp ((sgSfx T LB Gl).comp (projectSecond _ _))) 0

/-- **A step of the read cup of a list of segments**, as a program. -/
def cupStepProgram : Program ((Fin M.blocks → T.Entry) × SegE T Gl) (Fin M.blocks → T.Entry)
    (prodBitEncoding (colBits T LB) (segEBits T LB Gl)) (colBits T LB) :=
  let lp := (cupLeafP T LB Gl cupFbP leafP LK).comp (projectSecond _ _)
  let kc := (projectFirst _ _).comp lp
  let ix := (projectFirst _ _).comp ((projectSecond _ _).comp lp)
  let iv := (projectSecond _ _).comp ((projectSecond _ _).comp lp)
  let s := projectFirst (colBits T LB) (segEBits T LB Gl)
  ifProgram (sgLastProgram T LB Gl) kc
    ((compColProgram T LB).comp (kc.fanout ((tensColProgram T LB).comp (((tensColProgram T LB).comp (ix.fanout s)).fanout iv))))

/-- **A step of the read cap of a list of segments**, as a program. -/
def capStepP : Program ((Fin M.blocks → T.Entry) × SegE T Gl) (Fin M.blocks → T.Entry)
    (prodBitEncoding (colBits T LB) (segEBits T LB Gl)) (colBits T LB) :=
  let lp := (capLeafProgram T LB Gl capFbP leafP LK).comp (projectSecond _ _)
  let kc := (projectFirst _ _).comp lp
  let iy := (projectFirst _ _).comp ((projectSecond _ _).comp lp)
  let iv := (projectSecond _ _).comp ((projectSecond _ _).comp lp)
  let s := projectFirst (colBits T LB) (segEBits T LB Gl)
  ifProgram (sgLastProgram T LB Gl) kc
    ((compColProgram T LB).comp (((tensColProgram T LB).comp (((tensColProgram T LB).comp (iy.fanout kc)).fanout iv)).fanout s))

/-- The cup step program of the loop computes the cup step at the leaf columns of the step. -/
theorem cupStepProgram_run (s : Fin M.blocks → T.Entry) (e : SegE T Gl) :
    (cupStepProgram T LB Gl cupFbP leafP LK).run (s, e) =
      cupStepF T Gl s e ((cupLeafP T LB Gl cupFbP leafP LK).run e) := by
  simp only [cupStepProgram, cupStepF, sgLastProgram, ifProgram_run, isNatProgram_run, lengthFramedList_run, Program.comp_run,
    projectSecond_run, projectFirst_run, sgSfx_run, Program.fanout_run, compColProgram_run, tensColProgram_run]
  by_cases hl : e.2.1.length = 0 <;> simp [hl]

/-- The cap step program of the loop computes the cap step at the leaf columns of the step. -/
theorem capStepP_run (s : Fin M.blocks → T.Entry) (e : SegE T Gl) :
    (capStepP T LB Gl capFbP leafP LK).run (s, e) =
      capStepF T Gl s e ((capLeafProgram T LB Gl capFbP leafP LK).run e) := by
  simp only [capStepP, capStepF, sgLastProgram, ifProgram_run, isNatProgram_run, lengthFramedList_run, Program.comp_run,
    projectSecond_run, projectFirst_run, sgSfx_run, Program.fanout_run, compColProgram_run, tensColProgram_run]
  by_cases hl : e.2.1.length = 0 <;> simp [hl]

/-! ### The weights of the steps -/

/-- The composed column has weight at most the larger of the weights of the columns and the composition weight, plus
`2`. -/
theorem cw_compCol (x y : Fin M.blocks → T.Entry) :
    cw T LB (compCol T x y) ≤ max (cw T LB x) (max (cw T LB y) (compW T LB)) + 2 :=
  cw_le T LB fun c => (ew_compE T LB (x c) y).trans (by have := ew_le_cw T LB x c; omega)

/-- The weights of three columns are at most the encoding size of the triple. -/
theorem cw_col3_le (lp : (Fin M.blocks → T.Entry) × (Fin M.blocks → T.Entry) × (Fin M.blocks → T.Entry)) :
    max (cw T LB lp.1) (max (cw T LB lp.2.1) (cw T LB lp.2.2)) ≤ (col3Bits T LB).size lp := by
  have h1 := cw_le_size T LB lp.1
  have h2 := cw_le_size T LB lp.2.1
  have h3 := cw_le_size T LB lp.2.2
  simp only [col3Bits, prodBitEncoding_size]
  omega

/-- The cup step has weight bounded by the weight of the column, the size of the leaf columns and the table weights.
-/
theorem cw_cupStepF (s : Fin M.blocks → T.Entry) (e : SegE T Gl)
    (lp : (Fin M.blocks → T.Entry) × (Fin M.blocks → T.Entry) × (Fin M.blocks → T.Entry)) :
    cw T LB (cupStepF T Gl s e lp) ≤
      max (cw T LB s) (max ((col3Bits T LB).size lp) (max (compW T LB) (tensW T LB))) + 6 := by
  have hl := cw_col3_le T LB lp
  unfold cupStepF
  split_ifs
  · omega
  · have h1 := cw_tensCol T LB lp.2.1 s
    have h2 := cw_tensCol T LB (tensCol T lp.2.1 s) lp.2.2
    have h3 := cw_compCol T LB lp.1 (tensCol T (tensCol T lp.2.1 s) lp.2.2)
    omega

/-- The cap step has weight bounded by the weight of the column, the size of the leaf columns and the table weights.
-/
theorem cw_capStepF (s : Fin M.blocks → T.Entry) (e : SegE T Gl)
    (lp : (Fin M.blocks → T.Entry) × (Fin M.blocks → T.Entry) × (Fin M.blocks → T.Entry)) :
    cw T LB (capStepF T Gl s e lp) ≤
      max (cw T LB s) (max ((col3Bits T LB).size lp) (max (compW T LB) (tensW T LB))) + 6 := by
  have hl := cw_col3_le T LB lp
  unfold capStepF
  split_ifs
  · omega
  · have h1 := cw_tensCol T LB lp.2.1 lp.1
    have h2 := cw_tensCol T LB (tensCol T lp.2.1 lp.1) lp.2.2
    have h3 := cw_compCol T LB (tensCol T (tensCol T lp.2.1 lp.1) lp.2.2) s
    omega

end Steps

/-! ## The loop as a capped fold -/

section Fold

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ)
  (lp : Program (SegE T Gl) ((Fin M.blocks → T.Entry) × (Fin M.blocks → T.Entry) × (Fin M.blocks → T.Entry))
    (segEBits T LB Gl) (col3Bits T LB))

/-- The bound of the weights of the columns of the steps on data of size at most `n`. -/
def segLW (n : ℕ) : ℕ := progOutC lp * (n + 1) ^ progOutE lp + compW T LB + tensW T LB

/-- The exponent of the cap of the loop. -/
def segCapE : ℕ := progOutE lp + 1

/-- The constant of the cap of the loop. -/
def segCapC : ℕ :=
  4 * (M.blocks * (LB.sizeK * (progOutC lp + compW T LB + tensW T LB + 8))) + 2 * (M.blocks * (finK T + 4)) + 2

/-- The weight bound of the loop is monotone in the size. -/
theorem segLW_mono {n m : ℕ} (h : n ≤ m) : segLW T LB Gl lp n ≤ segLW T LB Gl lp m := by
  unfold segLW
  have := Nat.mul_le_mul_left (progOutC lp) (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) (progOutE lp))
  omega

/-- The weights of the columns of a step are bounded by the size of its data. -/
theorem col3_le_segLW (e : SegE T Gl) :
    max ((col3Bits T LB).size (lp.run e)) (max (compW T LB) (tensW T LB)) ≤
      segLW T LB Gl lp ((segEBits T LB Gl).size e) := by
  have := prog_out_le lp e
  unfold segLW
  omega

/-- The arithmetic of the cap of the loop. -/
theorem segCap_arith {B sK fK C e cW tW N W : ℕ} (hW : W ≤ N + (C * (N + 1) ^ e + cW + tW) + 6 * N) :
    2 * (B * (2 * (sK * (W + 1)) + fK + 4) + 1) ≤
      (4 * (B * (sK * (C + cW + tW + 8))) + 2 * (B * (fK + 4)) + 2) * (N + 1) ^ (e + 1) := by
  have hP1 : 1 ≤ (N + 1) ^ (e + 1) := Nat.one_le_pow _ _ (by omega)
  have hPe : (N + 1) ^ e ≤ (N + 1) ^ (e + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hPN : N + 1 ≤ (N + 1) ^ (e + 1) := by
    calc N + 1 = (N + 1) ^ 1 := (pow_one _).symm
      _ ≤ (N + 1) ^ (e + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  generalize (N + 1) ^ (e + 1) = P at hP1 hPe hPN ⊢
  generalize (N + 1) ^ e = Q at hPe hW
  have hA : W + 1 ≤ (C + cW + tW + 8) * P := by
    have h1 : C * Q ≤ C * P := Nat.mul_le_mul_left _ hPe
    have h2 : cW ≤ cW * P := Nat.le_mul_of_pos_right _ hP1
    have h3 : tW ≤ tW * P := Nat.le_mul_of_pos_right _ hP1
    have e1 : (C + cW + tW + 8) * P = C * P + cW * P + tW * P + 8 * P := by ring
    omega
  have hB : sK * (W + 1) ≤ sK * ((C + cW + tW + 8) * P) := Nat.mul_le_mul_left _ hA
  have hC : B * (2 * (sK * (W + 1)) + fK + 4) ≤ B * (2 * (sK * ((C + cW + tW + 8) * P)) + (fK + 4) * P) :=
    Nat.mul_le_mul_left _ (by have : fK + 4 ≤ (fK + 4) * P := Nat.le_mul_of_pos_right _ hP1; omega)
  have e2 : (4 * (B * (sK * (C + cW + tW + 8))) + 2 * (B * (fK + 4)) + 2) * P =
      2 * (B * (2 * (sK * ((C + cW + tW + 8) * P)) + (fK + 4) * P)) + 2 * P := by ring
  rw [e2]
  omega

/-- **The loop over the keys is the fold of its steps** on every input: a step adds at most six to the largest weight
of the columns it is given, so no state of the fold reaches the cap. -/
theorem segFold_run
    (stepP : Program ((Fin M.blocks → T.Entry) × SegE T Gl) (Fin M.blocks → T.Entry)
      (prodBitEncoding (colBits T LB) (segEBits T LB Gl)) (colBits T LB))
    (hstep : ∀ s e, cw T LB (stepP.run (s, e)) ≤ max (cw T LB s) (segLW T LB Gl lp ((segEBits T LB Gl).size e)) + 6)
    (c0 : Fin M.blocks → T.Entry) (es : List (SegE T Gl)) :
    (boundedFold (colBits T LB) (segEBits T LB Gl) stepP (noneCol T) (segCapC T LB Gl lp) (segCapE T LB Gl lp)).run
        (c0, es) = es.foldl (fun s e => stepP.run (s, e)) c0 := by
  apply boundedFold_run
  intro consumed remaining hsplit
  set N := (prodBitEncoding (colBits T LB) (listBitEncoding (segEBits T LB Gl))).size (c0, es) with hN
  have eN : N = 2 * (colBits T LB).size c0 + 1 + (listBitEncoding (segEBits T LB Gl)).size es := by
    rw [hN, prodBitEncoding_size]
  have hes : ∀ e ∈ consumed, (segEBits T LB Gl).size e ≤ N := fun e he => by
    have hm : e ∈ es := by
      rw [hsplit]
      exact List.mem_append_left _ he
    have := elementSize_le_listBitEncodingSize (segEBits T LB Gl) hm
    omega
  have hlen : consumed.length ≤ N := by
    have h1 := congrArg List.length hsplit
    simp only [List.length_append] at h1
    have h2 := length_le_listBitEncodingSize (segEBits T LB Gl) es
    omega
  have hinv : ∀ (l : List (SegE T Gl)) (s : Fin M.blocks → T.Entry), (∀ e ∈ l, (segEBits T LB Gl).size e ≤ N) →
      cw T LB (l.foldl (fun s e => stepP.run (s, e)) s) ≤ max (cw T LB s) (segLW T LB Gl lp N) + 6 * l.length := by
    intro l
    induction l with
    | nil =>
        intro s _
        simp only [List.foldl_nil, List.length_nil, Nat.mul_zero, Nat.add_zero]
        exact le_max_left _ _
    | cons e l ih =>
        intro s hl
        simp only [List.foldl_cons, List.length_cons]
        have h1 := ih (stepP.run (s, e)) fun e' he' => hl e' (List.mem_cons_of_mem _ he')
        have h2 := hstep s e
        have h3 := segLW_mono T LB Gl lp (hl e List.mem_cons_self)
        omega
  have hw := hinv consumed c0 hes
  have hc0 : cw T LB c0 ≤ N := (cw_le_size T LB c0).trans (by omega)
  have hW : cw T LB (consumed.foldl (fun s e => stepP.run (s, e)) c0) ≤
      N + (progOutC lp * (N + 1) ^ progOutE lp + compW T LB + tensW T LB) + 6 * N := by
    unfold segLW at hw
    omega
  have hs := col_size_le T LB (consumed.foldl (fun s e => stepP.run (s, e)) c0)
  have hcap := segCap_arith (B := M.blocks) (sK := LB.sizeK) (fK := finK T) hW
  show (colBits T LB).size (consumed.foldl (fun s e => stepP.run (s, e)) c0) ≤
    segCapC T LB Gl lp * (N + 1) ^ segCapE T LB Gl lp
  unfold segCapC segCapE
  omega

end Fold

/-! ## The loops as programs -/

section Loops

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ)
  (cupFbP : Program (Word × R.Perms × SelWord R × Fin M.blocks) T.Entry
      (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (finBitEncoding M.blocks)))) (eBits T LB))
  (capFbP : Program (Word × R.Perms × SelWord R × SelWord R × Fin M.blocks) T.Entry
      (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
        (prodBitEncoding swBits (finBitEncoding M.blocks))))) (eBits T LB))
  (leafP : Program (R.Perms × SelWord R) (Fin M.blocks → T.Entry) (prodBitEncoding permsBits swBits)
    (colBits T LB)) (LK : ℕ)

/-- The input of a loop: the keys, the twist and the context of the program with its tables. -/
abbrev SegIn := List (ℕ × Bool × R.Perms) × (R.Perms × RIn T Gl)

/-- The encoding of the input of a loop. -/
abbrev segInBits : BitEncoding (SegIn T Gl) :=
  prodBitEncoding (listBitEncoding (segKeyBits R)) (prodBitEncoding permsBits (rinBits T LB Gl))

/-- The data of the step at the key of index `i`: its twist is the twist of the loop at the first key and `1` after,
the keys after it follow. -/
def segEntry (i : ℕ) (x : SegIn T Gl) : SegE T Gl :=
  ((x.1.getD i default, if i = 0 then x.2.1 else 1), (x.1.drop (i + 1), x.2.2))

/-- **The data of the steps of the loop**, from the last key to the first. -/
def segEntries (x : SegIn T Gl) : List (SegE T Gl) :=
  ((List.range x.1.length).map fun i => segEntry T Gl i x).reverse

/-- The data of the step at the key of an index, as a program. -/
def segEntryProgram : Program (ℕ × SegIn T Gl) (SegE T Gl) (prodBitEncoding NB (segInBits T LB Gl)) (segEBits T LB Gl) :=
  let i : Program (ℕ × SegIn T Gl) ℕ (prodBitEncoding NB (segInBits T LB Gl)) NB := projectFirst _ _
  let ks : Program (ℕ × SegIn T Gl) (List (ℕ × Bool × R.Perms)) (prodBitEncoding NB (segInBits T LB Gl))
      (listBitEncoding (segKeyBits R)) := (projectFirst _ _).comp (projectSecond _ _)
  let h : Program (ℕ × SegIn T Gl) R.Perms (prodBitEncoding NB (segInBits T LB Gl)) permsBits :=
    (projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _))
  let ri : Program (ℕ × SegIn T Gl) (RIn T Gl) (prodBitEncoding NB (segInBits T LB Gl)) (rinBits T LB Gl) :=
    (projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond _ _))
  ((getDP i ks default).fanout (ifProgram (isNatProgram i 0) h (constant _ _ 1))).fanout
    (((dropVariableFramedList _).comp ((addP i (constant _ NB 1)).fanout ks)).fanout ri)

/-- The program of the data of a step returns `segEntry`. -/
@[simp] theorem segEntryProgram_run (i : ℕ) (x : SegIn T Gl) : (segEntryProgram T LB Gl).run (i, x) = segEntry T Gl i x := by
  simp only [segEntryProgram, segEntry, Program.fanout_run, getDP_run, Program.comp_run, projectFirst_run,
    projectSecond_run, ifProgram_run, isNatProgram_run, constant_run, dropVariableFramedList_run, addP_run]
  by_cases hi : i = 0 <;> simp [hi]

/-- The data of the steps of the loop, as a program. -/
def segEntriesProgram : Program (SegIn T Gl) (List (SegE T Gl)) (segInBits T LB Gl) (listBitEncoding (segEBits T LB Gl)) :=
  let ks : Program (SegIn T Gl) (List (ℕ × Bool × R.Perms)) (segInBits T LB Gl) (listBitEncoding (segKeyBits R)) :=
    projectFirst _ _
  let rng : Program (SegIn T Gl) (List ℕ) (segInBits T LB Gl) (listBitEncoding NB) :=
    (framedPrefixRange (segKeyBits R)).comp (((lengthFramedList _).comp ks).fanout ks)
  (reverseFramedList _).comp ((mapFramedList (segEntryProgram T LB Gl)).comp
    ((attachRetainedToFramedList _ _).comp (rng.fanout (Program.identity _))))

/-- The program of the data of the steps returns `segEntries`. -/
@[simp] theorem segEntriesProgram_run (x : SegIn T Gl) : (segEntriesProgram T LB Gl).run x = segEntries T Gl x := by
  simp [segEntriesProgram, segEntries, Program.identity, Function.comp_def]

/-- **The read cup of a list of segments as a loop over its keys**: a capped fold from the last key to the first,
started at the expansion of the read cup of the empty word at the twist. -/
def cupsProgram : Program (SegIn T Gl) (Fin M.blocks → T.Entry) (segInBits T LB Gl) (colBits T LB) :=
  (boundedFold (colBits T LB) (segEBits T LB Gl) (cupStepProgram T LB Gl cupFbP leafP LK) (noneCol T)
    (segCapC T LB Gl (cupLeafP T LB Gl cupFbP leafP LK)) (segCapE T LB Gl (cupLeafP T LB Gl cupFbP leafP LK))).comp
    ((cupFbColG T LB cupFbP ((projectFirst _ _).comp (projectSecond _ _))).fanout (segEntriesProgram T LB Gl))

/-- **The read cap of a list of segments as a loop over its keys**: a capped fold from the last key to the first,
started at the expansion of the read cap of the empty word at the twist. -/
def capsProgram : Program (SegIn T Gl) (Fin M.blocks → T.Entry) (segInBits T LB Gl) (colBits T LB) :=
  (boundedFold (colBits T LB) (segEBits T LB Gl) (capStepP T LB Gl capFbP leafP LK) (noneCol T)
    (segCapC T LB Gl (capLeafProgram T LB Gl capFbP leafP LK)) (segCapE T LB Gl (capLeafProgram T LB Gl capFbP leafP LK))).comp
    ((capFbColG T LB capFbP ((projectFirst _ _).comp (projectSecond _ _))).fanout (segEntriesProgram T LB Gl))

/-- The loop of the read cup is the fold of its steps on every input. -/
theorem cupsProgram_fold (x : SegIn T Gl) :
    (cupsProgram T LB Gl cupFbP leafP LK).run x =
      (segEntries T Gl x).foldl (fun s e => (cupStepProgram T LB Gl cupFbP leafP LK).run (s, e))
        (fun col => cupFbP.run ([], x.2.1, [], col)) := by
  simp only [cupsProgram, Program.comp_run, Program.fanout_run, cupFbColG_run, projectFirst_run, projectSecond_run,
    segEntriesProgram_run]
  refine segFold_run T LB Gl _ _ (fun s e => ?_) _ _
  rw [cupStepProgram_run]
  exact (cw_cupStepF T LB Gl s e _).trans (Nat.add_le_add_right (max_le_max le_rfl (col3_le_segLW T LB Gl _ e)) 6)

/-- The loop of the read cap is the fold of its steps on every input. -/
theorem capsProgram_fold (x : SegIn T Gl) :
    (capsProgram T LB Gl capFbP leafP LK).run x =
      (segEntries T Gl x).foldl (fun s e => (capStepP T LB Gl capFbP leafP LK).run (s, e))
        (fun col => capFbP.run ([], x.2.1, [], [], col)) := by
  simp only [capsProgram, Program.comp_run, Program.fanout_run, capFbColG_run, projectFirst_run, projectSecond_run,
    segEntriesProgram_run]
  refine segFold_run T LB Gl _ _ (fun s e => ?_) _ _
  rw [capStepP_run]
  exact (cw_capStepF T LB Gl s e _).trans (Nat.add_le_add_right (max_le_max le_rfl (col3_le_segLW T LB Gl _ e)) 6)

/-- A loop over no keys has no steps. -/
@[simp] theorem segEntries_nil (x : R.Perms × RIn T Gl) : segEntries T Gl ([], x) = [] := rfl

/-- The step at index `i + 1` of a loop over `k :: ks` is the step at index `i` of the loop over `ks` at the twist
`1`. -/
theorem segEntry_succ (k : ℕ × Bool × R.Perms) (ks : List (ℕ × Bool × R.Perms)) (h : R.Perms) (ri : RIn T Gl)
    (i : ℕ) : segEntry T Gl (i + 1) (k :: ks, (h, ri)) = segEntry T Gl i (ks, (1, ri)) := by
  simp [segEntry]

/-- The step at index `0` of a loop over `k :: ks` is the key `k` at the twist of the loop, followed by `ks`. -/
theorem segEntry_zero (k : ℕ × Bool × R.Perms) (ks : List (ℕ × Bool × R.Perms)) (h : R.Perms) (ri : RIn T Gl) :
    segEntry T Gl 0 (k :: ks, (h, ri)) = ((k, h), (ks, ri)) := by
  simp [segEntry]

/-- The data of the steps from the first key, at the twist of the loop and `1` after. -/
theorem segEntries_cons (k : ℕ × Bool × R.Perms) (ks : List (ℕ × Bool × R.Perms)) (h : R.Perms) (ri : RIn T Gl) :
    segEntries T Gl (k :: ks, (h, ri)) = segEntries T Gl (ks, (1, ri)) ++ [((k, h), (ks, ri))] := by
  simp only [segEntries, List.length_cons, List.range_succ_eq_map, List.map_cons, List.reverse_cons, List.map_map,
    Function.comp_def, Nat.succ_eq_add_one, segEntry_succ, segEntry_zero]

end Loops

end SymPlGH.Evaluation.Odd.Record.EvenProg
