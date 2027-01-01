module

public import SymPlGH.Even.Direct.Cut.CutBuildMembers
public import SymPlGH.Even.Direct.Compile.CompileCutCapTokens

/-!
# The positions with sharing from the cut reads as one program

Lemma 14.23 (there is a decorated word program; it has polynomial size and
is computed in polynomial time, and its words are references to earlier words) and Lemma 14.37
(every group word is evaluated once).

The positions with sharing read off the values of the cut graph (`CutReads.build`) are computed by one structured
program (`cutBuildProgram`, `cutBuildProgram_run`): the normal forms of the functions, the subwords of the root at the
slices of the runs, the value word as decorated nodes, the group words of the terms of the runs and of the members of
the carried positions, and the terms of the segments read at the keys and at the inputs, each written by its postfix
tokens (`segTok`, `joinToks`, `joinSels_tokens`): a literal letter, or one reference to the node of a slice under the
group word of its term.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct.CutGraph

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Algorithm.Bands
open SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run LNB pNB CodeB lensOf lensOf_getD lensProgram
  lensProgram_run xorP xorProgram_run)
open SymPlGH.Record.Direct.AccProg (fstP sndP fstP_run sndP_run gWB gSB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (DecoTok decoTokBits decoSelBits selWordBits slotBits gwBits getDP
  getDP_run isNatProgram isNatProgram_run appP appP_run singleProgram singleProgram_run consP consP_run notP notP_run)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## The terms of the segments as tokens -/

/-- **The context of the terms of the segments**: the slices of the runs, their nodes and the entries of the
translation; the terms of the runs and the addresses of their group words. -/
abbrev SegCtx := ((List (ℕ × ℕ) × List ℕ) × List (ℕ × ℕ × ℕ)) × (List AccTerm × List ℕ)

/-- The encoding of the context of the terms of the segments. -/
abbrev segCtxB : BitEncoding SegCtx :=
  prodBitEncoding (prodBitEncoding (prodBitEncoding (listBitEncoding (prodBitEncoding NB NB)) LNB)
    (listBitEncoding CodeB)) (prodBitEncoding (listBitEncoding accTermBits) LNB)

/-- The entry of the slice of a run, read off the context. -/
def ctxEntry (ctx : SegCtx) (k : ℕ × ℕ) : ℕ × ℕ × ℕ := ctx.1.2.getD (ctx.1.1.2.getD (ctx.1.1.1.idxOf k) 0) (0, 0, 0)

/-- The address of the group word of a term, read off the context. -/
def ctxTerm (ctx : SegCtx) (g : AccTerm) : ℕ := ctx.2.2.getD (ctx.2.1.idxOf g) 0

/-- **The token of the term of a segment**: a literal letter, or a reference to the node of the slice of the run (or
of its duals) under the group word of its term. -/
def segTok (ctx : SegCtx) : ReadSeg R → DecoTok R ℕ
  | .lit s => (0, [s], 0, 0, false)
  | .run st len rev dual g =>
      (1, [], runNode (ctxEntry ctx (st, len)).1 (ctxEntry ctx (st, len)).2.1 rev dual, ctxTerm ctx g, !rev)

/-- The context of the terms of the segments of the data. -/
def CutReads.segCtx (c : CutReads R) : SegCtx := (((c.runKeys, c.sliced.2), c.trans.2), (c.runTerms, c.terms.2))

/-- The tokens of a segment selection are its single segment token. -/
theorem segSel_tokens (c : CutReads R) (sg : ReadSeg R) : (c.segSel sg).tokens = [segTok c.segCtx sg] := by
  cases sg <;> rfl

/-- The token of a concatenation. -/
abbrev joinCatTok : DecoTok R ℕ := (2, [], 0, 0, false)

/-- **The tokens of the term of a list of terms of one token each** (`joinSels`): the empty literal for none,
otherwise the tokens followed by one concatenation for each but the first. -/
def joinToks (ts : List (DecoTok R ℕ)) : List (DecoTok R ℕ) :=
  if ts = [] then [(0, [], 0, 0, false)] else ts ++ ts.tail.map fun _ => joinCatTok

/-- Appending a constant to a constant list prepends it. -/
alias map_const_append := SymPlGH.Record.Direct.CompileProg.map_const_append_singleton

/-- The join tokens of a list headed by two tokens start with the first and close with a join. -/
theorem joinToks_cons_cons (t t' : DecoTok R ℕ) (rs : List (DecoTok R ℕ)) :
    [t] ++ joinToks (t' :: rs) ++ [(2, [], 0, default, false)] = joinToks (t :: t' :: rs) := by
  simp only [joinToks, reduceCtorEq, ↓reduceIte, List.tail_cons, List.map_cons, List.cons_append,
    List.singleton_append, List.append_assoc, List.nil_append]
  show t :: t' :: (rs ++ ((rs.map fun _ => joinCatTok) ++ [joinCatTok])) = _
  rw [map_const_append]

/-- The tokens of joined segment selections are the join tokens of the segments. -/
theorem joinSels_tokens (c : CutReads R) : ∀ sgs : List (ReadSeg R),
    (joinSels (sgs.map c.segSel)).tokens = joinToks (sgs.map (segTok c.segCtx))
  | [] => rfl
  | [sg] => by simp [joinSels, segSel_tokens, joinToks]
  | sg :: sg' :: rest => by
      have ih := joinSels_tokens c (sg' :: rest)
      rw [List.map_cons, List.map_cons, joinSels, DecoSel.tokens, segSel_tokens, ← List.map_cons, ih,
        List.map_cons, joinToks_cons_cons]
      rfl

/-- **The token of the term of a segment** (`segTok`), as a program, input `(sg, ctx)`. -/
def segTokProgram : Program (ReadSeg R × SegCtx) (DecoTok R ℕ) (prodBitEncoding (readSegBits R) segCtxB)
    (decoTokBits (R := R) NB) :=
  let I := prodBitEncoding (readSegBits R) segCtxB
  let code := readSegCodeProgram.comp (projectFirst (readSegBits R) segCtxB)
  let ctx : Program _ SegCtx I segCtxB := projectSecond _ _
  let o := fstP code
  let st : Program _ ℕ I NB := fstP (sndP code)
  let len : Program _ ℕ I NB := fstP (sndP (sndP code))
  let rev : Program _ Bool I BB := fstP (sndP (sndP (sndP code)))
  let dual : Program _ Bool I BB := fstP (sndP (sndP (sndP (sndP code))))
  let g : Program _ AccTerm I accTermBits := sndP (sndP (sndP (sndP (sndP code))))
  let rk : Program _ (List (ℕ × ℕ)) I (listBitEncoding (prodBitEncoding NB NB)) := fstP (fstP (fstP ctx))
  let sl2 : Program _ (List ℕ) I LNB := sndP (fstP (fstP ctx))
  let tr2 : Program _ (List (ℕ × ℕ × ℕ)) I (listBitEncoding CodeB) := sndP (fstP ctx)
  let rt : Program _ (List AccTerm) I (listBitEncoding accTermBits) := fstP (sndP ctx)
  let tm2 : Program _ (List ℕ) I LNB := sndP (sndP ctx)
  let idx : Program _ ℕ I NB := (firstIndexFramedList (prodBitEncoding NB NB)).comp ((st.fanout len).fanout rk)
  let re : Program _ (ℕ × ℕ × ℕ) I CodeB := getDP (getDP idx sl2 0) tr2 (0, 0, 0)
  let node : Program _ ℕ I NB := ifProgram (xorP rev dual) (fstP (sndP re)) (fstP re)
  let tAddr : Program _ ℕ I NB := getDP ((firstIndexFramedList accTermBits).comp (g.fanout rt)) tm2 0
  let sel : Program _ (SelWord R) I selWordBits :=
    (ofFiniteDomain (optionBitEncoding (slotBits (R := R))) selWordBits Option.toList).comp o
  let litTok : Program _ (DecoTok R ℕ) I (decoTokBits NB) := (constant I NB 0).fanout (sel.fanout
    ((constant I NB 0).fanout ((constant I NB 0).fanout (constant I BB false))))
  let runTok : Program _ (DecoTok R ℕ) I (decoTokBits NB) := (constant I NB 1).fanout
    ((constant I selWordBits []).fanout (node.fanout (tAddr.fanout (notP rev))))
  ifProgram ((optionIsSome (slotBits (R := R))).comp o) litTok runTok

/-- Running the program `segTokProgram` on `(sg, ctx)` returns `segTok ctx sg`. -/
theorem segTokProgram_run (sg : ReadSeg R) (ctx : SegCtx) : segTokProgram.run (sg, ctx) = segTok ctx sg := by
  cases sg with
  | lit s => rfl
  | run st len rev dual g =>
      simp only [segTokProgram, ifProgram_run, Program.comp_run, Program.fanout_run, fstP_run, sndP_run, projectFirst_run,
        projectSecond_run, readSegCodeProgram_run, readSegCode, optionIsSome_run, Option.isSome_none,
        Bool.false_eq_true, ↓reduceIte, constant_run, getDP_run, firstIndexFramedList_run, xorProgram_run, notP_run,
        segTok, ctxEntry, ctxTerm, runNode]
      cases rev <;> cases dual <;> rfl

/-- **The tokens of the term at a key** (`joinSels` of the terms of its segments), input `((n, sgs), ctx)`. -/
def keyToksProgram : Program ((ℕ × List (ReadSeg R)) × SegCtx) (ℕ × List (DecoTok R ℕ))
    (prodBitEncoding (prodBitEncoding NB (listBitEncoding (readSegBits R))) segCtxB)
    (prodBitEncoding NB (listBitEncoding (decoTokBits (R := R) NB))) :=
  let I := prodBitEncoding (prodBitEncoding NB (listBitEncoding (readSegBits R))) segCtxB
  let k := projectFirst (prodBitEncoding NB (listBitEncoding (readSegBits R))) segCtxB
  let ctx : Program _ SegCtx I segCtxB := projectSecond _ _
  let toks : Program _ (List (DecoTok R ℕ)) I (listBitEncoding (decoTokBits NB)) :=
    (mapFramedList segTokProgram).comp ((attachRetainedToFramedList (readSegBits R) segCtxB).comp
      ((sndP k).fanout ctx))
  let cats : Program _ (List (DecoTok R ℕ)) I (listBitEncoding (decoTokBits NB)) :=
    (mapFramedList (constant (decoTokBits (R := R) NB) (decoTokBits NB) joinCatTok)).comp
      ((dropVariableFramedList (decoTokBits NB)).comp ((constant I NB 1).fanout toks))
  (fstP k).fanout (ifProgram (isNatProgram ((lengthFramedList (decoTokBits NB)).comp toks) 0)
    (constant I (listBitEncoding (decoTokBits NB)) [(0, [], 0, 0, false)]) (appP toks cats))

/-- Running the program `keyToksProgram` on `((n, sgs), ctx)` returns `(n, joinToks (sgs.map (segTok
ctx)))`. -/
theorem keyToksProgram_run (n : ℕ) (sgs : List (ReadSeg R)) (ctx : SegCtx) :
    keyToksProgram.run ((n, sgs), ctx) = (n, joinToks (sgs.map (segTok ctx))) := by
  simp only [keyToksProgram, Program.fanout_run, Program.comp_run, fstP_run, sndP_run, projectFirst_run,
    projectSecond_run, ifProgram_run, isNatProgram_run, lengthFramedList_run, mapFramedList_run,
    attachRetainedToFramedList_run, constant_run, dropVariableFramedList_run, appP_run, List.map_map,
    Function.comp_def, segTokProgram_run, joinToks, List.length_map]
  congr 1
  by_cases h : sgs = []
  · subst h; simp
  · have h' : sgs.length ≠ 0 := by simpa using h
    simp [h, h', List.drop_one, List.map_tail, Function.comp_def, constant_run]

/-! ## The stages of the build -/

section Stages

/-- The function program of the data. -/
def fpProg : Program (CutReads R) (List (FnNode CutCode)) (cutReadsBits R) (listBitEncoding fNB) :=
  fstP (cutReadsTupleProgram (R := R))
/-- The value word of the data. -/
def wpProg : Program (CutReads R) WProg (cutReadsBits R) wProgBits := fstP (sndP (cutReadsTupleProgram (R := R)))
/-- The root of the data. -/
def rootProg : Program (CutReads R) ℕ (cutReadsBits R) NB := fstP (sndP (sndP (cutReadsTupleProgram (R := R))))
/-- The segments at the keys of the data. -/
def keysProg : Program (CutReads R) (List (ℕ × List (ReadSeg R))) (cutReadsBits R)
    (listBitEncoding (prodBitEncoding NB (listBitEncoding (readSegBits R)))) :=
  fstP (sndP (sndP (sndP (cutReadsTupleProgram (R := R)))))
/-- The segments at the inputs of the data. -/
def inputsProg : Program (CutReads R) (List (ℕ × ReadSeg R)) (cutReadsBits R)
    (listBitEncoding (prodBitEncoding NB (readSegBits R))) :=
  fstP (sndP (sndP (sndP (sndP (cutReadsTupleProgram (R := R))))))
/-- The carried positions of the data. -/
def carriedProg : Program (CutReads R) (List (MemberAt × (ℕ × ℕ × Bool) × ℕ)) (cutReadsBits R)
    (listBitEncoding carriedReadBits) :=
  sndP (sndP (sndP (sndP (sndP (cutReadsTupleProgram (R := R))))))

/-- Running the program `fpProg` on `c` returns `c.fp`. -/
@[simp] theorem fpProg_run (c : CutReads R) : fpProg.run c = c.fp := rfl
/-- Running the program `wpProg` on `c` returns `c.wp`. -/
@[simp] theorem wpProg_run (c : CutReads R) : wpProg.run c = c.wp := rfl
/-- Running the program `rootProg` on `c` returns `c.root`. -/
@[simp] theorem rootProg_run (c : CutReads R) : rootProg.run c = c.root := rfl
/-- Running the program `keysProg` on `c` returns `c.keys`. -/
@[simp] theorem keysProg_run (c : CutReads R) : keysProg.run c = c.keys := rfl
/-- Running the program `inputsProg` on `c` returns `c.inputs`. -/
@[simp] theorem inputsProg_run (c : CutReads R) : inputsProg.run c = c.inputs := rfl
/-- Running the program `carriedProg` on `c` returns `c.carried`. -/
@[simp] theorem carriedProg_run (c : CutReads R) : carriedProg.run c = c.carried := rfl

/-- **The normal forms of the functions** (`CutReads.nf`). -/
def nfProg : Program (CutReads R) (List GroupWordNode × List CutNF) (cutReadsBits R) nFSB :=
  compileFnsProgram.comp fpProg

/-- **The subwords of the root at the slices of the runs** (`CutReads.sliced`, the program as decorated nodes). -/
def slProg : Program (CutReads R) (DecoProgram × List ℕ) (cutReadsBits R) (prodBitEncoding decoProgramBits LNB) :=
  slicesProgram.comp ((wpProg.fanout rootProg).fanout runKeysProgram)

/-- **The value word as decorated nodes** (`CutReads.trans`). -/
def trProg : Program (CutReads R) (DecoProgram × List (ℕ × ℕ × ℕ)) (cutReadsBits R) TSB :=
  translateProgram.comp ((sndP nfProg).fanout (fstP slProg))

/-- **The group words of the terms of the runs** (`CutReads.terms`). -/
def termsProg : Program (CutReads R) (List GroupWordNode × List ℕ) (cutReadsBits R) gSB :=
  compileTermsProgram.comp ((fstP nfProg).fanout runTermsProgram)

/-- **The node of the values in coordinate order** (`CutReads.rootNode`). -/
def rootNodeProg : Program (CutReads R) ℕ (cutReadsBits R) NB := fstP (getDP rootProg (sndP trProg) (0, 0, 0))

/-- **The group words of the members of the carried positions** (`CutReads.members`). -/
def membersProg : Program (CutReads R) (List GroupWordNode × List ℕ) (cutReadsBits R) gSB :=
  memberWordsProgram.comp (((((fstP trProg).fanout (lensProgram.comp (fstP trProg))).fanout rootNodeProg).fanout
    (fstP termsProg)).fanout ((mapFramedList (projectFirst memberAtBits _)).comp carriedProg))

/-- **The context of the terms of the segments** (`CutReads.segCtx`). -/
def segCtxProg : Program (CutReads R) SegCtx (cutReadsBits R) segCtxB :=
  ((runKeysProgram.fanout (sndP slProg)).fanout (sndP trProg)).fanout (runTermsProgram.fanout (sndP termsProg))

/-- Running the program `nfProg` on `c` returns `c.nf`. -/
theorem nfProg_run (c : CutReads R) : nfProg.run c = c.nf := by
  simp only [nfProg, Program.comp_run, fpProg_run, compileFnsProgram_run, CutReads.nf]

/-- Running the program `slProg` on `c` returns `(WProg.toDeco c.sliced.1, c.sliced.2)`. -/
theorem slProg_run (c : CutReads R) : slProg.run c = (WProg.toDeco c.sliced.1, c.sliced.2) := by
  simp only [slProg, Program.comp_run, Program.fanout_run, wpProg_run, rootProg_run, runKeysProgram_run,
    slicesProgram_run, CutReads.sliced]

/-- Running the program `trProg` on `c` returns `c.trans`. -/
theorem trProg_run (c : CutReads R) : trProg.run c = c.trans := by
  simp only [trProg, Program.comp_run, Program.fanout_run, sndP_run, fstP_run, nfProg_run, slProg_run,
    translateProgram_run, CutReads.trans]

/-- Running the program `termsProg` on `c` returns `c.terms`. -/
theorem termsProg_run (c : CutReads R) : termsProg.run c = c.terms := by
  simp only [termsProg, Program.comp_run, Program.fanout_run, fstP_run, nfProg_run, runTermsProgram_run,
    compileTermsProgram_run, CutReads.terms]

/-- Running the program `rootNodeProg` on `c` returns `c.rootNode`. -/
theorem rootNodeProg_run (c : CutReads R) : rootNodeProg.run c = c.rootNode := by
  simp only [rootNodeProg, fstP_run, getDP_run, rootProg_run, sndP_run, trProg_run, CutReads.rootNode]

/-- Running the program `membersProg` on `c` returns `c.members`. -/
theorem membersProg_run (c : CutReads R) : membersProg.run c = c.members := by
  simp only [membersProg, Program.comp_run, Program.fanout_run, fstP_run, trProg_run, lensProgram_run,
    rootNodeProg_run, termsProg_run, mapFramedList_run, projectFirst_run, carriedProg_run, memberWordsProgram_run,
    CutReads.members]
  rfl

/-- Running the program `segCtxProg` on `c` returns `c.segCtx`. -/
theorem segCtxProg_run (c : CutReads R) : segCtxProg.run c = c.segCtx := by
  simp only [segCtxProg, Program.fanout_run, runKeysProgram_run, sndP_run, slProg_run, trProg_run,
    runTermsProgram_run, termsProg_run, CutReads.segCtx]

end Stages

/-! ## The outputs -/

/-- A pair of a number and a term has the bits of the number and the tokens of the term. -/
theorem selPair_encode (p : ℕ × DecoSel R ℕ) :
    (prodBitEncoding NB (listBitEncoding (decoTokBits (R := R) NB))).encode (p.1, p.2.tokens) =
      (prodBitEncoding NB (decoSelBits NB)).encode p := rfl

/-- The tokens of the terms at the keys. -/
def keysToksProgram : Program (CutReads R) (List (ℕ × List (DecoTok R ℕ))) (cutReadsBits R)
    (listBitEncoding (prodBitEncoding NB (listBitEncoding (decoTokBits NB)))) :=
  (mapFramedList keyToksProgram).comp ((attachRetainedToFramedList _ segCtxB).comp (keysProg.fanout segCtxProg))

/-- Running the key token program returns the key and the join tokens of its segments. -/
theorem keyToksProgram_run' (k : ℕ × List (ReadSeg R)) (ctx : SegCtx) :
    keyToksProgram.run (k, ctx) = (k.1, joinToks (k.2.map (segTok ctx))) := by
  obtain ⟨n, sgs⟩ := k
  exact keyToksProgram_run n sgs ctx

/-- Running the program `keysToksProgram` on `c` returns `c.keys.map fun k => (k.1, joinToks
(k.2.map (segTok c.segCtx)))`. -/
theorem keysToksProgram_run (c : CutReads R) :
    keysToksProgram.run c = c.keys.map fun k => (k.1, joinToks (k.2.map (segTok c.segCtx))) := by
  simp only [keysToksProgram, Program.comp_run, mapFramedList_run, attachRetainedToFramedList_run,
    Program.fanout_run, keysProg_run, segCtxProg_run, List.map_map, Function.comp_def, keyToksProgram_run']

/-- The program of the token of the term at an input. -/
def inputTokProgram : Program ((ℕ × ReadSeg R) × SegCtx) (ℕ × List (DecoTok R ℕ))
    (prodBitEncoding (prodBitEncoding NB (readSegBits R)) segCtxB)
    (prodBitEncoding NB (listBitEncoding (decoTokBits (R := R) NB))) :=
  (fstP (projectFirst _ _)).fanout (singleProgram (segTokProgram.comp ((sndP (projectFirst _ _)).fanout
    (projectSecond _ _))))

/-- Running the program `inputTokProgram` on `(k, ctx)` returns `(k.1, [segTok ctx k.2])`. -/
theorem inputTokProgram_run (k : ℕ × ReadSeg R) (ctx : SegCtx) :
    inputTokProgram.run (k, ctx) = (k.1, [segTok ctx k.2]) := by
  simp only [inputTokProgram, Program.fanout_run, Program.comp_run, fstP_run, sndP_run, projectFirst_run,
    projectSecond_run, singleProgram_run, segTokProgram_run]

/-- The tokens of the terms at the inputs. -/
def inputsToksProgram : Program (CutReads R) (List (ℕ × List (DecoTok R ℕ))) (cutReadsBits R)
    (listBitEncoding (prodBitEncoding NB (listBitEncoding (decoTokBits NB)))) :=
  (mapFramedList inputTokProgram).comp ((attachRetainedToFramedList _ segCtxB).comp (inputsProg.fanout segCtxProg))

/-- Running the program `inputsToksProgram` on `c` returns `c.inputs.map fun k => (k.1, [segTok
c.segCtx k.2])`. -/
theorem inputsToksProgram_run (c : CutReads R) :
    inputsToksProgram.run c = c.inputs.map fun k => (k.1, [segTok c.segCtx k.2]) := by
  simp only [inputsToksProgram, Program.comp_run, mapFramedList_run, attachRetainedToFramedList_run,
    Program.fanout_run, inputsProg_run, segCtxProg_run, List.map_map, Function.comp_def, inputTokProgram_run]

/-- **The terms at the keys** (`CutReads.build`, third part), written by their tokens. -/
def keysOutProgram : Program (CutReads R) (List (ℕ × DecoSel R ℕ)) (cutReadsBits R)
    (listBitEncoding (prodBitEncoding NB (decoSelBits NB))) :=
  Structured.Program.ofEncodedWord _ ((encodeAsBits _).comp keysToksProgram)
    (fun c => c.keys.map fun k => (k.1, joinSels (k.2.map c.segSel))) fun c => by
      rw [Program.comp_run, encodeAsBits_run, keysToksProgram_run,
        ← listBitEncoding_encode_map_of_encode_eq (prodBitEncoding NB (decoSelBits NB))
          (prodBitEncoding NB (listBitEncoding (decoTokBits (R := R) NB))) (fun p => (p.1, p.2.tokens))
          selPair_encode]
      simp only [List.map_map, Function.comp_def, joinSels_tokens]

/-- **The terms at the inputs** (`CutReads.build`, fourth part), written by their tokens. -/
def inputsOutProgram : Program (CutReads R) (List (ℕ × DecoSel R ℕ)) (cutReadsBits R)
    (listBitEncoding (prodBitEncoding NB (decoSelBits NB))) :=
  Structured.Program.ofEncodedWord _ ((encodeAsBits _).comp inputsToksProgram)
    (fun c => c.inputs.map fun k => (k.1, c.segSel k.2)) fun c => by
      rw [Program.comp_run, encodeAsBits_run, inputsToksProgram_run,
        ← listBitEncoding_encode_map_of_encode_eq (prodBitEncoding NB (decoSelBits NB))
          (prodBitEncoding NB (listBitEncoding (decoTokBits (R := R) NB))) (fun p => (p.1, p.2.tokens))
          selPair_encode]
      simp only [List.map_map, Function.comp_def, segSel_tokens]

/-- The member words have one address per member. -/
theorem length_memberWords (ext : DecoProgram) (i : ℕ) : ∀ (P : List GroupWordNode) (ms : List MemberAt),
    (memberWords ext i P ms).2.length = ms.length
  | _, [] => rfl
  | P, m :: ms => by simp [memberWords, length_memberWords ext i _ ms]

/-- Mapping after an indexed map is an indexed map. -/
theorem map_mapIdx' {α β γ : Type} (p : β → γ) : ∀ (g : ℕ → α → β) (l : List α),
    (l.mapIdx g).map p = l.mapIdx fun i a => p (g i a)
  | _, [] => rfl
  | g, a :: l => by
      rw [List.mapIdx_cons, List.mapIdx_cons, List.map_cons, map_mapIdx' p (fun i => g (i + 1)) l]

/-- Zipping two lists of the same length is an indexed map. -/
theorem zipWith_eq_mapIdx {α β γ : Type} (f : α → β → γ) (d : β) : ∀ (l₁ : List α) (l₂ : List β),
    l₁.length = l₂.length → List.zipWith f l₁ l₂ = l₁.mapIdx fun i a => f a (l₂[i]?.getD d)
  | [], [], _ => rfl
  | a :: l₁, b :: l₂, h => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      rw [List.zipWith_cons_cons, List.mapIdx_cons, zipWith_eq_mapIdx f d l₁ l₂ h]
      simp
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- **The carried positions with the addresses of the group words of their members** (`CutReads.build`, last
part). -/
def carriedOutProgram : Program (CutReads R) (List (ℕ × (ℕ × ℕ × Bool) × ℕ)) (cutReadsBits R)
    (listBitEncoding (prodBitEncoding NB (prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB BB)) NB))) :=
  let proj : Program (ℕ × (MemberAt × (ℕ × ℕ × Bool) × ℕ)) (ℕ × (ℕ × ℕ × Bool) × ℕ)
      (prodBitEncoding NB carriedReadBits) (prodBitEncoding NB (prodBitEncoding (prodBitEncoding NB
        (prodBitEncoding NB BB)) NB)) :=
    (projectFirst _ _).fanout (sndP (projectSecond _ _))
  (mapFramedList proj).comp ((zipFramedListsWithDefault NB carriedReadBits (.coord 0 .one, (0, 0, false), 0)).comp
    ((sndP membersProg).fanout carriedProg))

/-- Running the program `carriedOutProgram` on `c` returns `List.zipWith (fun a m => (a, m.2))
c.members.2 c.carried`. -/
theorem carriedOutProgram_run (c : CutReads R) :
    carriedOutProgram.run c = List.zipWith (fun a m => (a, m.2)) c.members.2 c.carried := by
  have hlen : c.members.2.length = c.carried.length := by
    rw [CutReads.members, length_memberWords, List.length_map]
  rw [zipWith_eq_mapIdx _ (.coord 0 .one, (0, 0, false), 0) _ _ hlen]
  simp only [carriedOutProgram, Program.comp_run, Program.fanout_run, sndP_run, membersProg_run, carriedProg_run,
    zipFramedListsWithDefault_run, mapFramedList_run]
  rw [map_mapIdx']
  rfl

/-! ## The build -/

/-- **The positions with sharing from the cut reads**, assembled from the stages. -/
def buildProgram0 : Program (CutReads R) (SharedPositions R) (cutReadsBits R) (sharedPositionsBits R) :=
  (fstP trProg).fanout ((fstP membersProg).fanout (keysOutProgram.fanout (inputsOutProgram.fanout carriedOutProgram)))

/-- Running the program `buildProgram0` on `c` returns `c.build`. -/
theorem buildProgram0_run (c : CutReads R) : buildProgram0.run c = c.build := by
  simp only [buildProgram0, Program.fanout_run, fstP_run, trProg_run, membersProg_run, carriedOutProgram_run,
    CutReads.build]
  rfl

variable (R) in
/-- **The positions with sharing as one structured program** (Lemmas 14.34 and 14.37): the input is
the data of the reads of
the cut graph, the output the positions with sharing, computed in polynomial time with output of polynomial size. -/
def cutBuildProgram : Program (CutReads R) (SharedPositions R) (cutReadsBits R) (sharedPositionsBits R) :=
  buildProgram0.transport CutReads.build buildProgram0_run

/-- **The program computes the positions with sharing** (`CutReads.build`). -/
theorem cutBuildProgram_run (c : CutReads R) : (cutBuildProgram R).run c = c.build := rfl

end SymPlGH.Record.Direct.CutGraph
