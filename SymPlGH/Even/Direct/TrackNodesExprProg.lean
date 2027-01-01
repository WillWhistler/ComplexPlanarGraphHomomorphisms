module

public import SymPlGH.Even.Direct.TrackNodesExpr
public import SymPlGH.Even.Direct.Core.CoreListOps
public import SymPlGH.Even.Direct.TrackElimMoves

/-!
# The expression of a node at the tables as a program

Lemma 14.34 (the access to the word program: one forward pass supplies
all bounded local words even when the expanded length is exponential, a polynomial computation without
scanning the expanded list). The expression of a node at the tables (`nodeExprW`) is printed by one
program on the tables and the node (`nodeExprWProgram`): every window, node, spine, cut and end is a lookup in its table
at its address, the coupons of a recipe and their readers of fresh outputs as in the word program, the compiled caps
with the letters of their cuts, and the readers of the strand starts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct.TrackW

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct
open SymPlGH.Record.Direct.CompileProg (WInfo WIB winfo boundedWord flipL tableAddr tableB NB BB PB RB TB LNB oWB
  CodeB StB flagsInB NodeTablePrograms ifProgram ifProgram_run optCase optCase_run andP andP_run notP notP_run consP consP_run
  appP appP_run tokC nilProgram tokOn tokOn_run tokP tokP_run plainPort plainPort_run matePort map_matePort memRow memRow_run
  tableAddrProgram tableAddrProgram_run wordNodeCodeProgram wordNodeCodeProgram_run occTokensProgram
  occTokensProgram_run lastOutProgram lastOutProgram_run decPreProgram decPreProgram_run lastOut occTokens decTokens
  decPre pieceTokens freshTokensT kindProgram exprTokensProgram exprTokensProgram_run layerPortProgram
  layerPortProgram_run readLayerT readPieceT readsT cutLayerT cutCapT transTokC transTok foldl_and_eq_all
  foldl_or_eq_any eq_singleton_iff_getD)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run lengthProgram
  lengthProgram_run takeP takeP_run dropP dropP_run flatMapWithProgram flatMapWithProgram_run zipP zipP_run lookupDP lookupDP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run)
open PlanarCounting.Statement (ExactFieldPresentation)

variable {n : ℕ} {S : CouponSignature n}

/-! ## Token forms -/

/-- The tokens of a fresh piece at windows, in closed form. -/
theorem tokens_freshPieceW (rl : Letter → Fin n) (win : ℕ → WInfo) (f : Bool) (c : ℕ) :
    (freshPieceW (S := S) rl win f c).tokens = pieceTokens (rl (portFirstW (win c) false)).val f c := by
  unfold freshPieceW pieceTokens
  cases f <;> simp [CExpr.tokens]

/-- **The tokens of the readers of flagged pieces at windows.** -/
theorem freshTokensT_readers (rl : Letter → Fin n) (win : ℕ → WInfo) (fl : List Bool) (cs : List ℕ) :
    freshTokensT (fun c => (rl (portFirstW (win c) false)).val) fl cs =
      (if fl.any id then tensorList (S := S) (List.zipWith (freshPieceW rl win) fl cs) else none).map
        CExpr.tokens := by
  unfold freshTokensT
  have hz : List.zipWith (freshPieceW (S := S) rl win) fl cs =
      (List.zip fl cs).map fun p => freshPieceW rl win p.1 p.2 := by
    rw [← List.map_uncurry_zip_eq_zipWith]
    rfl
  by_cases hany : fl.any id = true
  · simp only [hany, ↓reduceIte, true_and, hz]
    by_cases hnil : List.zip fl cs = []
    · simp [hnil, tensorList]
    · simp only [ne_eq, hnil, not_false_eq_true, ↓reduceIte,
        CompileProg.tokens_tensorList _ (fun h => hnil (List.map_eq_nil_iff.mp h))]
      simp only [List.flatMap_map, List.length_map, tokens_freshPieceW]
  · simp [hany]

/-- **The tokens of the readers of the fresh outputs at windows.** -/
theorem freshTokensT_freshReadW (NT : NodeTables S) (win : ℕ → WInfo) (ss ts : List ℕ) (l : ℕ) :
    freshTokensT (fun c => (NT.readLetter (portFirstW (win c) false)).val) (NT.freshFlags l ss.length ts.length) ts =
      (freshReadW NT win ss ts l).map CExpr.tokens :=
  freshTokensT_readers NT.readLetter win _ ts

/-- **The tokens of the readers of the read inputs at windows**: none when the table reads no fresh output, else the
readers of the flagged pieces of the source. -/
def inTokensTW (NT : NodeTables S) (win : ℕ → WInfo) (ss ts : List ℕ) (l : ℕ) : Option (List CToken) :=
  match freshTokensT (fun c => (NT.readLetter (portFirstW (win c) false)).val) (NT.freshFlags l ss.length ts.length)
      ts with
  | none => none
  | some _ => freshTokensT (fun c => (NT.readLetter (portFirstW (win c) false)).val) (inFlagsW NT ss ts l) ss

/-- The token input reads at windows are the tokens of the input reads. -/
theorem inTokensTW_eq (NT : NodeTables S) (win : ℕ → WInfo) (ss ts : List ℕ) (l : ℕ) :
    inTokensTW NT win ss ts l = (inReadW NT win ss ts l).map CExpr.tokens := by
  unfold inTokensTW inReadW
  rw [freshTokensT_freshReadW]
  cases freshReadW NT win ss ts l with
  | none => rfl
  | some _ => exact freshTokensT_readers NT.readLetter win _ ss

/-- The leg of a decoder from the node at its target and the window at the leg, the datum coupon by its value. -/
def decLegTN (NT : NodeTables S) (win : ℕ → WInfo) (nd : ℕ → WordNode ℕ ℕ) (l t k : ℕ) : Option ℕ :=
  if NT.decoder l then
    match nd t, lastOut S k with
    | .cat c r, some x =>
        match portBWW (win r) false with
        | some w => if c < t ∧ r < t ∧ w.map (fun y => (NT.readLetter y).val) = [x] then some r else none
        | none => none
    | _, _ => none
  else none

/-- The numbered decorated leg is the decorated leg. -/
theorem decLegTN_val (NT : NodeTables S) (win : ℕ → WInfo) (nd : ℕ → WordNode ℕ ℕ) (l t : ℕ) (k : Fin S.coupons) :
    decLegTN NT win nd l t k.val = decLegT NT win nd l t k := by
  unfold decLegTN decLegT
  by_cases hd : NT.decoder l = true
  · rw [ite_eq_left hd, ite_eq_left hd]
    have hlast : lastOut S k.val = (S.output k).getLast?.map Fin.val := by
      simp [lastOut, k.isLt]
    rw [hlast]
    cases hx : (S.output k).getLast? with
    | none => cases nd t <;> rfl
    | some x =>
        cases hn : nd t with
        | cat c r =>
            show (match portBWW (win r) false with
              | some w => if c < t ∧ r < t ∧ w.map (fun y => (NT.readLetter y).val) = [x.val] then some r else none
              | none => none) = (match portBWW (win r) false with
              | some w => if c < t ∧ r < t ∧ w.map NT.readLetter = [x] then some r else none
              | none => none)
            cases portBWW (win r) false with
            | none => rfl
            | some w =>
                have hiff : w.map (fun y => (NT.readLetter y).val) = [x.val] ↔ w.map NT.readLetter = [x] := by
                  constructor
                  · intro h
                    apply List.map_injective_iff.mpr Fin.val_injective
                    simpa [List.map_map, Function.comp_def] using h
                  · intro h
                    have := congrArg (List.map Fin.val) h
                    simpa [List.map_map, Function.comp_def] using this
                simp only [hiff]
        | empty => rfl
        | letter _ _ => rfl
        | dual _ => rfl
  · rw [ite_eq_right hd, ite_eq_right hd]

/-- **The tokens of a table with the readers of its fresh outputs at windows.** -/
def tableTokensWN (NT : NodeTables S) (win : ℕ → WInfo) (sp : ℕ → List ℕ) (l s t : ℕ) : List CToken :=
  match freshTokensT (fun c => (NT.readLetter (portFirstW (win c) false)).val)
      (NT.freshFlags l (sp s).length (sp t).length) (sp t) with
  | some rt => (2, l, (s, false), (t, false)) :: (rt ++ [compTok])
  | none => [(2, l, (s, false), (t, false))]

/-- The numbered table tokens are the tokens of the table expression. -/
theorem tableTokensWN_eq (NT : NodeTables S) (win : ℕ → WInfo) (sp : ℕ → List ℕ) (l s t : ℕ) :
    tableTokensWN NT win sp l s t = (tableExprW NT win sp l s t).tokens := by
  unfold tableTokensWN tableExprW
  rw [freshTokensT_freshReadW]
  cases freshReadW NT win (sp s) (sp t) l with
  | none => rfl
  | some r => simp [CExpr.tokens]

/-- **The tokens of a coupon of a recipe at windows**, the datum coupon by its value: at a table of list `1` the tokens
of the readers of its read inputs, then of the table with the readers of its fresh outputs. -/
def couponTokensWN (NT : NodeTables S) (win : ℕ → WInfo) (nd : ℕ → WordNode ℕ ℕ) (sp : ℕ → List ℕ) (l s t : ℕ) :
    List CToken :=
  if NT.listOne l then
    match inTokensTW NT win (sp s) (sp t) l with
    | some it => it ++ (tableTokensWN NT win sp l s t ++ [compTok])
    | none => tableTokensWN NT win sp l s t
  else match (occPairW NT win l s t).map Fin.val with
    | some k => match decLegTN NT win nd l t k with
      | some r => decTokens S k r
      | none => occTokens S k
    | none => [idTok (s, false)]

/-- The numbered coupon tokens are the tokens of the coupon expression. -/
theorem couponTokensWN_eq (NT : NodeTables S) (win : ℕ → WInfo) (nd : ℕ → WordNode ℕ ℕ) (sp : ℕ → List ℕ)
    (l s t : ℕ) : couponTokensWN NT win nd sp l s t = (couponExprW NT win nd sp l s t).tokens := by
  unfold couponTokensWN couponExprW
  rw [inTokensTW_eq, tableTokensWN_eq]
  cases NT.listOne l
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases occPairW NT win l s t with
    | none => rfl
    | some k =>
        simp only [Option.map_some]
        rw [decLegTN_val]
        cases decLegT NT win nd l t k with
        | none => exact CompileProg.occTokens_val k
        | some r => exact CompileProg.decTokens_val k r
  · simp only [↓reduceIte]
    cases inReadW NT win (sp s) (sp t) l with
    | none => rfl
    | some ri => simp [CExpr.tokens]

/-! ## Lookups at the tables -/

section Generic

variable {I : Type} {eI : BitEncoding I}

/-- The window at a computed address of a table of windows. -/
def winAtProgram (b : ℕ) (a : Program I ℕ eI NB) (wt : Program I (List (ℕ × WInfo)) eI wTB) : Program I WInfo eI WIB :=
  lookupDP a wt (constant eI WIB (winfo b []))

/-- Running the program `winAtProgram b a wt` on `i` returns `winAt b (wt.run i) (a.run i)`. -/
@[simp] theorem winAtProgram_run (b : ℕ) (a : Program I ℕ eI NB) (wt : Program I (List (ℕ × WInfo)) eI wTB) (i : I) :
    (winAtProgram b a wt).run i = winAt b (wt.run i) (a.run i) := by
  simp [winAtProgram, winAt, constant_run]

/-- The encoding of a table of nodes. -/
abbrev nTB : BitEncoding (List (ℕ × WordNode ℕ ℕ)) := listBitEncoding (prodBitEncoding NB wordNodeBits)

/-- The encoding of a table of spines. -/
abbrev STB : BitEncoding (List (ℕ × List ℕ)) := listBitEncoding (prodBitEncoding NB LNB)

/-- The encoding of a table of cuts. -/
abbrev CTB : BitEncoding (List (ℕ × List (ℕ × ℕ × ℕ))) := listBitEncoding (prodBitEncoding NB (listBitEncoding CodeB))

/-- The encoding of a table of ends. -/
abbrev eTB : BitEncoding (List (ℕ × Bool)) := listBitEncoding (prodBitEncoding NB BB)

/-- The node at a computed address of a table of nodes. -/
def nodeAtProgram (a : Program I ℕ eI NB) (nt : Program I (List (ℕ × WordNode ℕ ℕ)) eI nTB) :
    Program I (WordNode ℕ ℕ) eI wordNodeBits :=
  lookupDP a nt (constant eI wordNodeBits .empty)

/-- Running the program `nodeAtProgram a nt` on `i` returns `nodeAt (nt.run i) (a.run i)`. -/
@[simp] theorem nodeAtProgram_run (a : Program I ℕ eI NB) (nt : Program I (List (ℕ × WordNode ℕ ℕ)) eI nTB) (i : I) :
    (nodeAtProgram a nt).run i = nodeAt (nt.run i) (a.run i) := by
  simp [nodeAtProgram, nodeAt, constant_run]

/-- The spine at a computed address of a table of spines. -/
def spineAtProgram (a : Program I ℕ eI NB) (st : Program I (List (ℕ × List ℕ)) eI STB) : Program I (List ℕ) eI LNB :=
  lookupDP a st (constant eI LNB [])

/-- Running the program `spineAtProgram a st` on `i` returns `spineAt (st.run i) (a.run i)`. -/
@[simp] theorem spineAtProgram_run (a : Program I ℕ eI NB) (st : Program I (List (ℕ × List ℕ)) eI STB) (i : I) :
    (spineAtProgram a st).run i = spineAt (st.run i) (a.run i) := by
  simp [spineAtProgram, spineAt, constant_run]

/-- The cuts at a computed recipe address of a table of cuts. -/
def cutsAtProgram (a : Program I ℕ eI NB) (ct : Program I (List (ℕ × List (ℕ × ℕ × ℕ))) eI CTB) :
    Program I (List (ℕ × ℕ × ℕ)) eI (listBitEncoding CodeB) :=
  lookupDP a ct (constant eI (listBitEncoding CodeB) [])

/-- Running the program `cutsAtProgram a ct` on `i` returns `cutsAtT (ct.run i) (a.run i)`. -/
@[simp] theorem cutsAtProgram_run (a : Program I ℕ eI NB) (ct : Program I (List (ℕ × List (ℕ × ℕ × ℕ))) eI CTB) (i : I) :
    (cutsAtProgram a ct).run i = cutsAtT (ct.run i) (a.run i) := by
  simp [cutsAtProgram, cutsAtT, constant_run]

/-- The end at a computed address of a table of ends. -/
def endAtP (a : Program I ℕ eI NB) (et : Program I (List (ℕ × Bool)) eI eTB) : Program I Bool eI BB :=
  lookupDP a et (constant eI BB false)

/-- Running the program `endAtP a et` on `i` returns `endAt (et.run i) (a.run i)`. -/
@[simp] theorem endAtP_run (a : Program I ℕ eI NB) (et : Program I (List (ℕ × Bool)) eI eTB) (i : I) :
    (endAtP a et).run i = endAt (et.run i) (a.run i) := by
  simp [endAtP, endAt, constant_run]

/-- The address of a computed ribbon in a computed table. -/
def tableAddrP (x : Program I ℕ eI NB) (tbl : Program I (List (ℕ × ℕ)) eI tableB) : Program I ℕ eI NB :=
  tableAddrProgram.comp (x.fanout tbl)

/-- Running the program `tableAddrP x tbl` on `i` returns `tableAddr (tbl.run i) (x.run i)`. -/
@[simp] theorem tableAddrP_run (x : Program I ℕ eI NB) (tbl : Program I (List (ℕ × ℕ)) eI tableB) (i : I) :
    (tableAddrP x tbl).run i = tableAddr (tbl.run i) (x.run i) := by
  simp [tableAddrP]

/-! ## Words and letters at windows -/

/-- **The word of an oriented port of at most `b` letters from its window** (`portBWW`). -/
def portBWWP (w : Program I WInfo eI WIB) (d : Program I Bool eI BB) : Program I (Option Word) eI oWB :=
  let pre : Program I Word eI RB := (projectFirst RB _).comp w
  let short : Program I Bool eI BB := (projectSecond RB BB).comp ((projectSecond RB _).comp w)
  ifProgram short ((optionSome RB).comp (ifProgram d ((mapFramedList matePort).comp ((reverseFramedList PB).comp pre)) pre))
    (constant eI oWB none)

/-- Running the program `portBWWP w d` on `i` returns `portBWW (w.run i) (d.run i)`. -/
@[simp] theorem portBWWP_run (w : Program I WInfo eI WIB) (d : Program I Bool eI BB) (i : I) :
    (portBWWP w d).run i = portBWW (w.run i) (d.run i) := by
  simp only [portBWWP, ifProgram_run, Program.comp_run, projectFirst_run, projectSecond_run, optionSome_run,
    mapFramedList_run, reverseFramedList_run, constant_run, map_matePort]
  unfold portBWW boundedWord
  cases (w.run i).2.2 <;> cases d.run i <;> rfl

/-- **The first letter of the word of an oriented port from its window** (`portFirstW`). -/
def portFirstWP (w : Program I WInfo eI WIB) (d : Program I Bool eI BB) : Program I (ℕ × Bool) eI PB :=
  ifProgram d (getDP (natProgram 0) ((mapFramedList matePort).comp ((projectFirst RB BB).comp ((projectSecond RB _).comp w)))
      (0, false))
    (getDP (natProgram 0) ((projectFirst RB _).comp w) (0, false))

/-- The entry at zero with default is the head with default. -/
alias getD_zero_eq_headD := SymPlGH.Record.Direct.CutGraph.getD_zero_eq_headD

/-- Running the program `portFirstWP w d` on `i` returns `portFirstW (w.run i) (d.run i)`. -/
@[simp] theorem portFirstWP_run (w : Program I WInfo eI WIB) (d : Program I Bool eI BB) (i : I) :
    (portFirstWP w d).run i = portFirstW (w.run i) (d.run i) := by
  simp only [portFirstWP, ifProgram_run, getDP_run, natProgram_run, Program.comp_run, projectFirst_run, projectSecond_run,
    mapFramedList_run, map_matePort, getD_zero_eq_headD]
  unfold portFirstW
  cases d.run i <;> rfl

/-- **The word of a row of at most `b` letters from the windows at its ports** (`boundedRowW`). -/
def boundedRowWP (b : ℕ) (row : Program I (List (ℕ × Bool)) eI RB) (wt : Program I (List (ℕ × WInfo)) eI wTB)
    (atb : Program I (List (ℕ × ℕ)) eI tableB) : Program I (Option Word) eI oWB :=
  let bws : Program I (List (Option Word)) eI (listBitEncoding oWB) :=
    mapWithProgram row (portBWWP (winAtProgram b (tableAddrP ((projectFirst NB BB).comp (entProgram PB)) (inProgram atb)) (inProgram wt))
      ((projectSecond NB BB).comp (entProgram PB)))
  let allSome : Program I Bool eI BB := allBoolFramedListProgram.comp ((mapFramedList (optionIsSome RB)).comp bws)
  let w : Program I Word eI RB := (flattenFramedList PB).comp ((mapFramedList (optionGetD RB [])).comp bws)
  ifProgram (andP allSome (notP (lessThan.comp ((constant eI NB b).fanout ((lengthFramedList PB).comp w)))))
    ((optionSome RB).comp w) (constant eI oWB none)

/-- Running the program `boundedRowWP b row wt atb` on `i` returns `boundedRowW b (winAt b (wt.run
i)) (tableAddr (atb.run i)) (row.run i)`. -/
theorem boundedRowWP_run (b : ℕ) (row : Program I (List (ℕ × Bool)) eI RB) (wt : Program I (List (ℕ × WInfo)) eI wTB)
    (atb : Program I (List (ℕ × ℕ)) eI tableB) (i : I) :
    (boundedRowWP b row wt atb).run i = boundedRowW b (winAt b (wt.run i)) (tableAddr (atb.run i)) (row.run i) := by
  simp only [boundedRowWP, ifProgram_run, Program.comp_run, Program.fanout_run, andP_run, notP_run, lessThan_run,
    constant_run, lengthFramedList_run, flattenFramedList_run, mapFramedList_run, mapWithProgram_run,
    allBoolFramedListProgram_run, List.map_map, Function.comp_def, optionIsSome_run, optionGetD_run, optionSome_run,
    portBWWP_run, winAtProgram_run, tableAddrP_run, entProgram_run, inProgram_run, projectFirst_run, projectSecond_run,
    foldl_and_eq_all]
  unfold boundedRowW
  have ha : (List.map (fun q => (portBWW (winAt b (wt.run i) (tableAddr (atb.run i) q.1)) q.2).isSome)
      (row.run i)).all id =
        (row.run i).all fun q => (portBWW (winAt b (wt.run i) (tableAddr (atb.run i) q.1)) q.2).isSome := by
    simp [List.all_map]
  rw [ha]
  cases (row.run i).all fun q => (portBWW (winAt b (wt.run i) (tableAddr (atb.run i) q.1)) q.2).isSome
  · simp
  · simp only [Bool.true_and, CompileProg.not_decide_lt, ↓reduceIte]
    by_cases hl : ((List.map (fun q => (portBWW (winAt b (wt.run i) (tableAddr (atb.run i) q.1)) q.2).getD [])
      (row.run i)).flatten).length ≤ b
    · simp only [hl, decide_true, ↓reduceIte]
    · simp only [hl, decide_false, Bool.false_eq_true, ↓reduceIte]

/-! ## The coupons of a recipe -/

variable {NT : NodeTables S} {b : ℕ} (P : NodeTablePrograms NT b) (Q : NodeWindowPrograms NT b)

/-- **The datum coupon of an occurrence from the windows** at its source and its target, by its value. -/
def occPairWP (l s t : Program I ℕ eI NB) (wt : Program I (List (ℕ × WInfo)) eI wTB) :
    Program I (Option ℕ) eI (optionBitEncoding NB) :=
  optCase (portBWWP (winAtProgram b s wt) (constant eI BB false)) []
    (optCase (portBWWP (winAtProgram b (inProgram t) (inProgram wt)) (constant _ BB false)) []
      (P.occOf.comp ((inProgram (inProgram l)).fanout ((inProgram (entProgram RB)).fanout (entProgram RB))))
      (constant _ _ none))
    (constant eI _ none)

/-- Running the program `occPairWP P l s t wt` on `i` returns `(occPairW NT (winAt b (wt.run i))
(l.run i) (s.run i) (t.run i)).map Fin.val`. -/
theorem occPairWP_run (l s t : Program I ℕ eI NB) (wt : Program I (List (ℕ × WInfo)) eI wTB) (i : I) :
    (occPairWP P l s t wt).run i = (occPairW NT (winAt b (wt.run i)) (l.run i) (s.run i) (t.run i)).map Fin.val := by
  simp only [occPairWP]
  rw [optCase_run]
  simp only [portBWWP_run, winAtProgram_run, constant_run]
  unfold occPairW
  cases portBWW (winAt b (wt.run i) (s.run i)) false with
  | none => simp [constant_run]
  | some u =>
      simp only
      rw [optCase_run]
      simp only [portBWWP_run, winAtProgram_run, inProgram_run, constant_run]
      cases portBWW (winAt b (wt.run i) (t.run i)) false with
      | none => simp [constant_run]
      | some v => simp [P.occOf_run, inProgram_run, entProgram_run]

/-- **The leg of a decoder from the node at its target and the window at the leg** (`decLegTN`). -/
def decLegTNP (l t k : Program I ℕ eI NB) (wt : Program I (List (ℕ × WInfo)) eI wTB)
    (nt : Program I (List (ℕ × WordNode ℕ ℕ)) eI nTB) : Program I (Option ℕ) eI (optionBitEncoding NB) :=
  let code : Program I (ℕ × ℕ × ℕ) eI CodeB := wordNodeCodeProgram.comp (nodeAtProgram t nt)
  let c : Program I ℕ eI NB := (projectFirst NB NB).comp ((projectSecond NB _).comp code)
  let r : Program I ℕ eI NB := (projectSecond NB NB).comp ((projectSecond NB _).comp code)
  let isCat : Program I Bool eI BB := equal.comp (((projectFirst NB _).comp code).fanout (constant eI NB 3))
  let E2 := prodBitEncoding RB (prodBitEncoding NB eI)
  let mw : Program (Word × (ℕ × I)) (List ℕ) E2 LNB := (mapFramedList P.readLetter).comp (entProgram RB)
  let ok : Program (Word × (ℕ × I)) Bool E2 BB :=
    andP (lessThan.comp ((inProgram (inProgram c)).fanout (inProgram (inProgram t))))
      (andP (lessThan.comp ((inProgram (inProgram r)).fanout (inProgram (inProgram t))))
        (andP (equal.comp (((lengthFramedList NB).comp mw).fanout (constant E2 NB 1)))
          (equal.comp (((selectFramedListGetD NB 0).comp ((constant E2 NB 0).fanout mw)).fanout
            (inProgram (entProgram NB))))))
  ifProgram (P.decoder.comp l)
    (optCase ((lastOutProgram S).comp k) 0
      (ifProgram (inProgram isCat)
        (optCase (portBWWP (winAtProgram b (inProgram r) (inProgram wt)) (constant _ BB false)) []
          (ifProgram ok ((optionSome NB).comp (inProgram (inProgram r))) (constant _ _ none))
          (constant _ _ none))
        (constant _ _ none))
      (constant eI _ none))
    (constant eI _ none)

/-- Running the program `decLegTNP P l t k wt nt` on `i` returns the value of `decLegTN` given in
the statement. -/
theorem decLegTNP_run (l t k : Program I ℕ eI NB) (wt : Program I (List (ℕ × WInfo)) eI wTB)
    (nt : Program I (List (ℕ × WordNode ℕ ℕ)) eI nTB) (i : I) :
    (decLegTNP P l t k wt nt).run i =
      decLegTN NT (winAt b (wt.run i)) (nodeAt (nt.run i)) (l.run i) (t.run i) (k.run i) := by
  have hrl : P.readLetter.run = fun y => (NT.readLetter y).val := funext P.readLetter_run
  simp only [decLegTNP, ifProgram_run, optCase_run, andP_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, P.decoder_run, lastOutProgram_run, equal_run, lessThan_run, constant_run,
    selectFramedListGetD_run, wordNodeCodeProgram_run, portBWWP_run, winAtProgram_run, nodeAtProgram_run, inProgram_run, entProgram_run,
    lengthFramedList_run, mapFramedList_run, optionSome_run, hrl]
  unfold decLegTN
  cases NT.decoder (l.run i)
  · simp
  · cases lastOut S (k.run i) with
    | none => simp
    | some x =>
      cases nodeAt (nt.run i) (t.run i) with
      | cat c r =>
        simp only [wordNodeCode]
        cases portBWW (winAt b (wt.run i) r) false with
        | none => simp
        | some w =>
          simp only [eq_singleton_iff_getD]
          by_cases h1 : c < t.run i <;> by_cases h2 : r < t.run i <;> simp [h1, h2]
      | empty => simp [wordNodeCode]
      | letter a d => cases d <;> simp [wordNodeCode]
      | dual a => simp [wordNodeCode]

/-- One piece of the readers of the fresh outputs, input `((flag, piece), i)`, the letter from the window. -/
def pieceTokensWP (wt : Program I (List (ℕ × WInfo)) eI wTB) :
    Program ((Bool × ℕ) × I) (List CToken) (prodBitEncoding (prodBitEncoding BB NB) eI) TB :=
  let E := prodBitEncoding (prodBitEncoding BB NB) eI
  let fr : Program _ Bool E BB := (projectFirst BB NB).comp (entProgram _)
  let c : Program _ ℕ E NB := (projectSecond BB NB).comp (entProgram _)
  let letter : Program _ ℕ E NB := P.readLetter.comp (portFirstWP (winAtProgram b c (inProgram wt)) (constant E BB false))
  ifProgram fr (consP (tokOn 3 (plainPort c)) (consP (tokP (constant E NB 1) letter (constant E PB (0, false))
      (constant E PB (0, false))) (consP (tokC compTok) nilProgram)))
    (consP (tokOn 3 (plainPort c)) nilProgram)

/-- Running the program `pieceTokensWP P wt` on `(fc, i)` returns the value of `pieceTokens` given
in the statement. -/
@[simp] theorem pieceTokensWP_run (wt : Program I (List (ℕ × WInfo)) eI wTB) (fc : Bool × ℕ) (i : I) :
    (pieceTokensWP P wt).run (fc, i) =
      pieceTokens (NT.readLetter (portFirstW (winAt b (wt.run i) fc.2) false)).val fc.1 fc.2 := by
  obtain ⟨f, c⟩ := fc
  unfold pieceTokens
  cases f <;>
    simp [pieceTokensWP, ifProgram_run, projectFirst_run, projectSecond_run, constant_run, P.readLetter_run]

/-- **The tokens of the readers of the flagged pieces of the target of a table** from the spines of its source and
its target, the flags by the program `flP` on `(l, (pieces of the source, pieces of the target))`, and the windows at
the pieces of the target. -/
def readersTokensWP (flP : Program (ℕ × (List ℕ × List ℕ)) (List Bool) flagsInB (listBitEncoding BB))
    (l s t : Program I ℕ eI NB) (wt : Program I (List (ℕ × WInfo)) eI wTB)
    (st : Program I (List (ℕ × List ℕ)) eI STB) : Program I (Option (List CToken)) eI (optionBitEncoding TB) :=
  let ss : Program I (List ℕ) eI LNB := spineAtProgram s st
  let ts : Program I (List ℕ) eI LNB := spineAtProgram t st
  let fl : Program I (List Bool) eI (listBitEncoding BB) := flP.comp (l.fanout (ss.fanout ts))
  let pairs : Program I (List (Bool × ℕ)) eI (listBitEncoding (prodBitEncoding BB NB)) := zipP 0 fl ts
  let toks : Program I (List CToken) eI TB := flatMapWithProgram pairs (pieceTokensWP P wt)
  let tens : Program I (List CToken) eI TB := mapWithProgram (dropP (natProgram 1) pairs) (tokC tensTok)
  let any : Program I Bool eI BB := anyBoolFramedListProgram.comp fl
  let some : Program I Bool eI BB := lessThan.comp ((constant eI NB 0).fanout (lengthProgram pairs))
  ifProgram (andP any some) ((optionSome TB).comp (appP toks tens)) (constant eI _ none)

/-- Running the program `readersTokensWP P flP l s t wt st` on `i` returns the value of
`freshTokensT` given in the statement. -/
theorem readersTokensWP_run (flP : Program (ℕ × (List ℕ × List ℕ)) (List Bool) flagsInB (listBitEncoding BB))
    (l s t : Program I ℕ eI NB) (wt : Program I (List (ℕ × WInfo)) eI wTB)
    (st : Program I (List (ℕ × List ℕ)) eI STB) (i : I) :
    (readersTokensWP P flP l s t wt st).run i =
      freshTokensT (fun c => (NT.readLetter (portFirstW (winAt b (wt.run i) c) false)).val)
        (flP.run (l.run i, (spineAt (st.run i) (s.run i), spineAt (st.run i) (t.run i))))
        (spineAt (st.run i) (t.run i)) := by
  simp only [readersTokensWP, ifProgram_run, Program.comp_run, Program.fanout_run, spineAtProgram_run, zipP_run,
    andP_run, anyBoolFramedListProgram_run, foldl_or_eq_any, lessThan_run, constant_run, lengthProgram_run, optionSome_run,
    appP_run, flatMapWithProgram_run, pieceTokensWP_run, mapWithProgram_run, dropP_run, natProgram_run]
  unfold freshTokensT
  by_cases h1 : (flP.run (l.run i, (spineAt (st.run i) (s.run i), spineAt (st.run i) (t.run i)))).any id = true <;>
    by_cases h2 : List.zip (flP.run (l.run i, (spineAt (st.run i) (s.run i), spineAt (st.run i) (t.run i))))
      (spineAt (st.run i) (t.run i)) = [] <;>
    simp [h1, h2, List.flatMap_def, List.length_pos_iff]
  refine ⟨by rw [List.zip_eq_nil_iff, not_or] at h2; exact h2, ?_⟩
  omega

/-- **The tokens of the readers of the fresh outputs of a table** from the spines of its source and its target and
the windows at the pieces of the target. -/
def freshTokensWP (l s t : Program I ℕ eI NB) (wt : Program I (List (ℕ × WInfo)) eI wTB)
    (st : Program I (List (ℕ × List ℕ)) eI STB) : Program I (Option (List CToken)) eI (optionBitEncoding TB) :=
  readersTokensWP P Q.flags l s t wt st

/-- Running the program `freshTokensWP P Q l s t wt st` on `i` returns the value of `freshTokensT`
given in the statement. -/
theorem freshTokensWP_run (l s t : Program I ℕ eI NB) (wt : Program I (List (ℕ × WInfo)) eI wTB)
    (st : Program I (List (ℕ × List ℕ)) eI STB) (i : I) :
    (freshTokensWP P Q l s t wt st).run i =
      freshTokensT (fun c => (NT.readLetter (portFirstW (winAt b (wt.run i) c) false)).val)
        (NT.freshFlags (l.run i) (spineAt (st.run i) (s.run i)).length (spineAt (st.run i) (t.run i)).length)
        (spineAt (st.run i) (t.run i)) := by
  rw [freshTokensWP, readersTokensWP_run, Q.flags_run]

/-- **The tokens of the readers of the read inputs of a table** (`inTokensTW`): none when the table reads no fresh
output, else the readers of the flagged pieces of the source, the readers of the fresh outputs with the source and the
target exchanged over the flags of the inputs. -/
def inTokensWP (l s t : Program I ℕ eI NB) (wt : Program I (List (ℕ × WInfo)) eI wTB)
    (st : Program I (List (ℕ × List ℕ)) eI STB) : Program I (Option (List CToken)) eI (optionBitEncoding TB) :=
  ifProgram ((optionIsSome TB).comp (freshTokensWP P Q l s t wt st)) (readersTokensWP P Q.inFlags l t s wt st)
    (constant eI _ none)

/-- Running the program `inTokensWP P Q l s t wt st` on `i` returns the value of `inTokensTW` given
in the statement. -/
theorem inTokensWP_run (l s t : Program I ℕ eI NB) (wt : Program I (List (ℕ × WInfo)) eI wTB)
    (st : Program I (List (ℕ × List ℕ)) eI STB) (i : I) :
    (inTokensWP P Q l s t wt st).run i =
      inTokensTW NT (winAt b (wt.run i)) (spineAt (st.run i) (s.run i)) (spineAt (st.run i) (t.run i)) (l.run i) := by
  simp only [inTokensWP, ifProgram_run, Program.comp_run, optionIsSome_run, freshTokensWP_run, readersTokensWP_run,
    Q.inFlags_run, constant_run]
  unfold inTokensTW
  cases freshTokensT (fun c => (NT.readLetter (portFirstW (winAt b (wt.run i) c) false)).val)
      (NT.freshFlags (l.run i) (spineAt (st.run i) (s.run i)).length (spineAt (st.run i) (t.run i)).length)
      (spineAt (st.run i) (t.run i)) with
  | none => rfl
  | some _ => rfl

/-- **The tokens of a table with the readers of its fresh outputs at the tables** (`tableTokensWN`). -/
def tableTokensWP (l s t : Program I ℕ eI NB) (wt : Program I (List (ℕ × WInfo)) eI wTB)
    (st : Program I (List (ℕ × List ℕ)) eI STB) : Program I (List CToken) eI TB :=
  let tab : Program I CToken eI ctokenBits := tokP (constant eI NB 2) l (plainPort s) (plainPort t)
  optCase (freshTokensWP P Q l s t wt st) [] (consP (inProgram tab) (appP (entProgram TB) (consP (tokC compTok) nilProgram)))
    (consP tab nilProgram)

/-- Running the program `tableTokensWP P Q l s t wt st` on `i` returns the value of `tableTokensWN`
given in the statement. -/
theorem tableTokensWP_run (l s t : Program I ℕ eI NB) (wt : Program I (List (ℕ × WInfo)) eI wTB)
    (st : Program I (List (ℕ × List ℕ)) eI STB) (i : I) :
    (tableTokensWP P Q l s t wt st).run i =
      tableTokensWN NT (winAt b (wt.run i)) (spineAt (st.run i)) (l.run i) (s.run i) (t.run i) := by
  simp only [tableTokensWP]
  rw [optCase_run, freshTokensWP_run]
  unfold tableTokensWN
  cases freshTokensT (fun c => (NT.readLetter (portFirstW (winAt b (wt.run i) c) false)).val)
      (NT.freshFlags (l.run i) (spineAt (st.run i) (s.run i)).length (spineAt (st.run i) (t.run i)).length)
      (spineAt (st.run i) (t.run i)) with
  | none => simp [constant_run]
  | some rt => simp [constant_run, inProgram_run, entProgram_run]

/-- **The tokens of a coupon of a recipe at the tables** (`couponTokensWN`). -/
def couponTokensWP (l s t : Program I ℕ eI NB) (wt : Program I (List (ℕ × WInfo)) eI wTB)
    (nt : Program I (List (ℕ × WordNode ℕ ℕ)) eI nTB) (st : Program I (List (ℕ × List ℕ)) eI STB) :
    Program I (List CToken) eI TB :=
  let E1 := prodBitEncoding NB eI
  let E2 := prodBitEncoding NB E1
  let dec : Program (ℕ × (ℕ × I)) (List CToken) E2 TB :=
    appP ((decPreProgram S).comp (inProgram (entProgram NB)))
      (consP (tokOn 3 (plainPort (entProgram NB)))
        (consP (tokC tensTok) (consP (tokC compTok) (consP (tokC compTok) nilProgram))))
  ifProgram (P.listOne.comp l)
    (optCase (inTokensWP P Q l s t wt st) []
      (appP (entProgram TB) (appP (inProgram (tableTokensWP P Q l s t wt st)) (consP (tokC compTok) nilProgram)))
      (tableTokensWP P Q l s t wt st))
    (optCase (occPairWP P l s t wt) 0
      (optCase (decLegTNP P (inProgram l) (inProgram t) (entProgram NB) (inProgram wt) (inProgram nt)) 0 dec ((occTokensProgram S).comp (entProgram NB)))
      (consP (tokOn 3 (plainPort s)) nilProgram))

/-- Running the program `couponTokensWP P Q l s t wt nt st` on `i` returns the value of
`couponTokensWN` given in the statement. -/
theorem couponTokensWP_run (l s t : Program I ℕ eI NB) (wt : Program I (List (ℕ × WInfo)) eI wTB)
    (nt : Program I (List (ℕ × WordNode ℕ ℕ)) eI nTB) (st : Program I (List (ℕ × List ℕ)) eI STB) (i : I) :
    (couponTokensWP P Q l s t wt nt st).run i =
      couponTokensWN NT (winAt b (wt.run i)) (nodeAt (nt.run i)) (spineAt (st.run i)) (l.run i) (s.run i)
        (t.run i) := by
  simp only [couponTokensWP, ifProgram_run, Program.comp_run, P.listOne_run]
  unfold couponTokensWN
  cases NT.listOne (l.run i)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [optCase_run, occPairWP_run]
    cases occPairW NT (winAt b (wt.run i)) (l.run i) (s.run i) (t.run i) with
    | none => simp [constant_run]
    | some k =>
      simp only [Option.map_some]
      rw [optCase_run, decLegTNP_run]
      simp only [inProgram_run, entProgram_run]
      cases decLegTN NT (winAt b (wt.run i)) (nodeAt (nt.run i)) (l.run i) (t.run i) k.val with
      | none => simp
      | some r => simp [decTokens, constant_run]
  · simp only [↓reduceIte]
    rw [optCase_run, inTokensWP_run]
    cases inTokensTW NT (winAt b (wt.run i)) (spineAt (st.run i) (s.run i)) (spineAt (st.run i) (t.run i))
        (l.run i) with
    | none => exact tableTokensWP_run P Q l s t wt st i
    | some it => simp [tableTokensWP_run, inProgram_run, entProgram_run, constant_run]

/-! ## The caps and the recipes -/

/-- The tokens of the read layer of a cut, input `(pieces, i)`, the letter from the window at the letter piece. -/
def cutLayerWP (A : Program I ℕ eI NB) (wt : Program I (List (ℕ × WInfo)) eI wTB) :
    Program ((ℕ × ℕ × ℕ) × I) (List CToken) (prodBitEncoding CodeB eI) TB :=
  let E := prodBitEncoding CodeB eI
  let t1 : Program _ ℕ E NB := (projectFirst NB _).comp (entProgram CodeB)
  let t2 : Program _ ℕ E NB := (projectFirst NB NB).comp ((projectSecond NB _).comp (entProgram CodeB))
  let t3 : Program _ ℕ E NB := (projectSecond NB NB).comp ((projectSecond NB _).comp (entProgram CodeB))
  let a : Program _ ℕ E NB := P.readLetter.comp (portFirstWP (winAtProgram b t2 (inProgram wt)) (constant E BB false))
  consP (tokOn 3 ((inProgram A).fanout (constant E BB true)))
    (consP (tokOn 3 (plainPort t1)) (consP (tokOn 3 (plainPort t2))
      (consP (tokP (constant E NB 1) a (constant E PB (0, false)) (constant E PB (0, false)))
        (consP (tokC compTok) (consP (tokOn 3 (plainPort t3))
          (consP (tokC tensTok) (consP (tokC tensTok) (consP (tokC tensTok) nilProgram))))))))

/-- Running the program `cutLayerWP P A wt` on `(t, i)` returns the value of `cutLayerT` given in
the statement. -/
@[simp] theorem cutLayerWP_run (A : Program I ℕ eI NB) (wt : Program I (List (ℕ × WInfo)) eI wTB)
    (t : ℕ × ℕ × ℕ) (i : I) :
    (cutLayerWP P A wt).run (t, i) =
      cutLayerT (NT.readLetter (portFirstW (winAt b (wt.run i) t.2.1) false)).val (A.run i) t := by
  simp [cutLayerWP, cutLayerT, readPieceT, constant_run, P.readLetter_run]

/-- **The tokens of the compiled cap of a word at the tables** (`capW`). -/
def capTokensWP (A : Program I ℕ eI NB) (ts : Program I (List (ℕ × ℕ × ℕ)) eI (listBitEncoding CodeB))
    (wt : Program I (List (ℕ × WInfo)) eI wTB) : Program I (List CToken) eI TB :=
  appP (flatMapWithProgram ts (cutLayerWP P A wt)) (consP (tokOn 5 (plainPort A)) (mapWithProgram ts (tokC compTok)))

/-- Running the program `capTokensWP P A ts wt` on `i` returns `(capW NT (winAt b (wt.run i)) (A.run
i) (ts.run i)).tokens`. -/
theorem capTokensWP_run (A : Program I ℕ eI NB) (ts : Program I (List (ℕ × ℕ × ℕ)) eI (listBitEncoding CodeB))
    (wt : Program I (List (ℕ × WInfo)) eI wTB) (i : I) :
    (capTokensWP P A ts wt).run i =
      (capW NT (winAt b (wt.run i)) (A.run i) (ts.run i)).tokens := by
  rw [capW, CompileProg.tokens_cutCap]
  simp [capTokensWP, cutCapT, List.flatMap_def, constant_run]

/-- **The translation of one token of a recipe at the tables**: a cap by the tokens of its compiled cap. -/
def transTokCWP (tok : Program I Token eI tokenBits) (ra : Program I (List (ℕ × ℕ)) eI tableB)
    (wt : Program I (List (ℕ × WInfo)) eI wTB) (nt : Program I (List (ℕ × WordNode ℕ ℕ)) eI nTB)
    (st : Program I (List (ℕ × List ℕ)) eI STB) (ct : Program I (List (ℕ × List (ℕ × ℕ × ℕ))) eI CTB) :
    Program I (List CToken) eI TB :=
  let tag : Program I ℕ eI NB := (projectFirst NB _).comp tok
  let a : Program I ℕ eI NB := (projectFirst NB _).comp ((projectSecond NB _).comp tok)
  let s : Program I ℕ eI NB := (projectFirst NB NB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp tok))
  let t : Program I ℕ eI NB := (projectSecond NB NB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp tok))
  let isTag (k : ℕ) : Program I Bool eI BB := equal.comp (tag.fanout (constant eI NB k))
  ifProgram (isTag 3) (capTokensWP P (tableAddrP a ra) (cutsAtProgram a ct) wt)
    (ifProgram (isTag 0) (couponTokensWP P Q a (tableAddrP s ra) (tableAddrP t ra) wt nt st)
      (ifProgram (isTag 1) (consP (tokOn 3 (plainPort (tableAddrP a ra))) nilProgram)
        (ifProgram (isTag 2) (consP (tokOn 4 (plainPort (tableAddrP a ra))) nilProgram)
          (ifProgram (isTag 4) (consP (tokC compTok) nilProgram)
            (ifProgram (isTag 5) (consP (tokC tensTok) nilProgram) nilProgram)))))

/-- Running the program `transTokCWP P Q tok ra wt nt st ct` on `i` returns the value of `transTokC`
given in the statement. -/
theorem transTokCWP_run (tok : Program I Token eI tokenBits) (ra : Program I (List (ℕ × ℕ)) eI tableB)
    (wt : Program I (List (ℕ × WInfo)) eI wTB) (nt : Program I (List (ℕ × WordNode ℕ ℕ)) eI nTB)
    (st : Program I (List (ℕ × List ℕ)) eI STB) (ct : Program I (List (ℕ × List (ℕ × ℕ × ℕ))) eI CTB) (i : I) :
    (transTokCWP P Q tok ra wt nt st ct).run i =
      transTokC
        (fun l s t => (couponExprW NT (winAt b (wt.run i)) (nodeAt (nt.run i)) (spineAt (st.run i)) l s t).tokens)
        (tableAddr (ra.run i))
        (fun w => (capW NT (winAt b (wt.run i)) (tableAddr (ra.run i) w) (cutsAtT (ct.run i) w)).tokens)
        (tok.run i) := by
  simp only [transTokCWP, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    equal_run, constant_run, tableAddrP_run, cutsAtProgram_run, capTokensWP_run, couponTokensWP_run, consP_run,
    tokOn_run, plainPort_run, ← couponTokensWN_eq]
  unfold transTokC transTok
  by_cases h3 : (tok.run i).1 = 3
  · simp [h3]
  · by_cases h0 : (tok.run i).1 = 0
    · simp [h0]
    · by_cases h1 : (tok.run i).1 = 1
      · simp [h1]
      · by_cases h2 : (tok.run i).1 = 2
        · simp [h2]
        · by_cases h4 : (tok.run i).1 = 4
          · simp [h4]
          · by_cases h5 : (tok.run i).1 = 5
            · simp [h5]
            · simp [h0, h1, h2, h3, h4, h5]

/-- **The tokens of an owner recipe at the tables**: its tokens translated one by one. -/
def ownerTokensWP (recipe : Program I SymPlGH.Record.Direct.Expr eI exprBits)
    (ra : Program I (List (ℕ × ℕ)) eI tableB) (wt : Program I (List (ℕ × WInfo)) eI wTB)
    (nt : Program I (List (ℕ × WordNode ℕ ℕ)) eI nTB) (st : Program I (List (ℕ × List ℕ)) eI STB)
    (ct : Program I (List (ℕ × List (ℕ × ℕ × ℕ))) eI CTB) : Program I (List CToken) eI TB :=
  flatMapWithProgram (exprTokensProgram.comp recipe)
    (transTokCWP P Q (entProgram tokenBits) (inProgram ra) (inProgram wt) (inProgram nt) (inProgram st) (inProgram ct))

/-- Running the owner tokens program returns the tokens of the translated recipe. -/
theorem ownerTokensWP_run (recipe : Program I SymPlGH.Record.Direct.Expr eI exprBits)
    (ra : Program I (List (ℕ × ℕ)) eI tableB) (wt : Program I (List (ℕ × WInfo)) eI wTB)
    (nt : Program I (List (ℕ × WordNode ℕ ℕ)) eI nTB) (st : Program I (List (ℕ × List ℕ)) eI STB)
    (ct : Program I (List (ℕ × List (ℕ × ℕ × ℕ))) eI CTB) (i : I) :
    (ownerTokensWP P Q recipe ra wt nt st ct).run i =
      (translateRecipeCut (tableAddr (ra.run i))
        (couponExprW NT (winAt b (wt.run i)) (nodeAt (nt.run i)) (spineAt (st.run i)))
        (fun w => capW NT (winAt b (wt.run i)) (tableAddr (ra.run i) w) (cutsAtT (ct.run i) w))
        (recipe.run i)).tokens := by
  rw [CompileProg.tokens_translateRecipeCut]
  simp only [ownerTokensWP, flatMapWithProgram_run, Program.comp_run, exprTokensProgram_run, transTokCWP_run, entProgram_run,
    inProgram_run]

/-- **The tokens of a coupon node at the tables**, as the coupon branch of `nodeExprCW`. -/
def couponNodeWP (l : Program I ℕ eI NB) (row : Program I (List (ℕ × Bool)) eI RB)
    (wt : Program I (List (ℕ × WInfo)) eI wTB) (atb : Program I (List (ℕ × ℕ)) eI tableB) :
    Program I (List CToken) eI TB :=
  ifProgram (P.listOne.comp l) (Q.listOneWP.comp ((wt.fanout atb).fanout (l.fanout row)))
    (optCase (optCase (boundedRowWP b row wt atb) [] (P.occNode.comp ((inProgram l).fanout (entProgram RB))) (constant eI _ none))
      0 ((occTokensProgram S).comp (entProgram NB)) (consP (tokC (idTok (0, false))) nilProgram))

/-- Running the coupon node program returns the tokens of the coupon node. -/
theorem couponNodeWP_run (l : Program I ℕ eI NB) (row : Program I (List (ℕ × Bool)) eI RB)
    (wt : Program I (List (ℕ × WInfo)) eI wTB) (atb : Program I (List (ℕ × ℕ)) eI tableB) (i : I) :
    (couponNodeWP P Q l row wt atb).run i =
      (couponNodeW NT Q (winAt b (wt.run i)) (tableAddr (atb.run i)) (l.run i) (row.run i)).tokens := by
  simp only [couponNodeWP, ifProgram_run, Program.comp_run, Program.fanout_run, P.listOne_run, couponNodeW]
  cases NT.listOne (l.run i)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [optCase_run, optCase_run, boundedRowWP_run]
    cases boundedRowW b (winAt b (wt.run i)) (tableAddr (atb.run i)) (row.run i) with
    | none => simp [constant_run, CExpr.tokens]
    | some w =>
        simp only [Option.bind_some, Program.comp_run, Program.fanout_run, inProgram_run, entProgram_run, P.occNode_run]
        cases NT.occNode (l.run i) w with
        | none => simp [CExpr.tokens]
        | some k => simp [CompileProg.occTokens_val]
  · simp [Q.listOneWP_run]

/-! ## The readers of the strand starts -/

/-- **The tokens appended for one strand start** at the tables: its read layer, the letter from the window at its
letter piece read at the end of the piece. -/
def readEntryWP (bw : ℕ) (letterP : Program (ℕ × Bool) ℕ PB NB) (st : Program I (StrandStart × (ℕ × ℕ × ℕ)) eI StB)
    (row : Program I (List (ℕ × Bool)) eI RB) (e0 : Program I ℕ eI NB) (atb : Program I (List (ℕ × ℕ)) eI tableB)
    (wt : Program I (List (ℕ × WInfo)) eI wTB) (et : Program I (List (ℕ × Bool)) eI eTB) :
    Program I (List CToken) eI TB :=
  let r : Program I ℕ eI NB := (projectFirst NB NB).comp ((projectFirst _ _).comp st)
  let t : Program I (ℕ × ℕ × ℕ) eI CodeB := (projectSecond _ CodeB).comp st
  let t1 : Program I ℕ eI NB := (projectFirst NB _).comp t
  let t2 : Program I ℕ eI NB := (projectFirst NB NB).comp ((projectSecond NB _).comp t)
  let t3 : Program I ℕ eI NB := (projectSecond NB NB).comp ((projectSecond NB _).comp t)
  let c : Program I Bool eI BB := endAtP t2 et
  let q0 : Program I (ℕ × Bool) eI PB := r.fanout c
  let letter : Program I ℕ eI NB := letterP.comp (portFirstWP (winAtProgram bw t2 wt) c)
  let u1 : Program I (ℕ × Bool) eI PB := (ifProgram c t3 t1).fanout c
  let u2 : Program I (ℕ × Bool) eI PB := t2.fanout c
  let u3 : Program I (ℕ × Bool) eI PB := (ifProgram c t1 t3).fanout c
  let pt : Program I (List CToken) eI TB :=
    consP (tokOn 3 u1) (consP (tokOn 3 u2) (consP (tokP (constant eI NB 1) letter
      (constant eI PB (0, false)) (constant eI PB (0, false))) (consP (tokC compTok) (consP (tokOn 3 u3)
        (consP (tokC tensTok) (consP (tokC tensTok) nilProgram))))))
  let ports : Program I (List CToken) eI TB :=
    flatMapWithProgram row (layerPortProgram.comp ((entProgram PB).fanout ((inProgram (q0.fanout pt)).fanout (inProgram atb))))
  ifProgram (memRow.comp (q0.fanout row))
    (appP ports (consP (tokOn 3 (plainPort e0)) (appP (mapWithProgram row (tokC tensTok)) (consP (tokC compTok) nilProgram))))
    nilProgram

/-- Running the read entry program returns the read layer when the port is in the row. -/
theorem readEntryWP_run (bw : ℕ) (letterP : Program (ℕ × Bool) ℕ PB NB)
    (st : Program I (StrandStart × (ℕ × ℕ × ℕ)) eI StB)
    (row : Program I (List (ℕ × Bool)) eI RB) (e0 : Program I ℕ eI NB) (atb : Program I (List (ℕ × ℕ)) eI tableB)
    (wt : Program I (List (ℕ × WInfo)) eI wTB) (et : Program I (List (ℕ × Bool)) eI eTB) (i : I) :
    (readEntryWP bw letterP st row e0 atb wt et).run i =
      if readPort (endAt (et.run i)) (st.run i) ∈ row.run i then
        readLayerT (e0.run i) (tableAddr (atb.run i)) (readPort (endAt (et.run i)) (st.run i))
          (readPieceT (letterP.run (portFirstW (winAt bw (wt.run i) (st.run i).2.2.1)
            (endAt (et.run i) (st.run i).2.2.1)))
            (readPorts (st.run i).2 (endAt (et.run i) (st.run i).2.2.1))) (row.run i) ++ [compTok]
      else [] := by
  simp only [readEntryWP, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    memRow_run, endAtP_run, winAtProgram_run, portFirstWP_run, appP_run, consP_run, tokOn_run, plainPort_run,
    flatMapWithProgram_run, layerPortProgram_run, entProgram_run, inProgram_run, mapWithProgram_run, tokP_run, constant_run]
  generalize st.run i = x
  obtain ⟨⟨r, k⟩, ⟨t1, t2, t3⟩⟩ := x
  simp only [readPort, readPorts]
  by_cases h : (r, endAt (et.run i) t2) ∈ row.run i
  · simp only [h, decide_true, ↓reduceIte]
    unfold readLayerT readPieceT
    cases endAt (et.run i) t2 <;> simp [List.flatMap_def]
  · simp [h]

/-- **The tokens of the readers of the strand starts at the tables** (`readsT` with the letters from the windows at
the letter pieces and the ends from the table of ends). -/
def readsWP (bw : ℕ) (letterP : Program (ℕ × Bool) ℕ PB NB)
    (pieces : Program I (List (StrandStart × (ℕ × ℕ × ℕ))) eI (listBitEncoding StB))
    (row : Program I (List (ℕ × Bool)) eI RB) (e0 : Program I ℕ eI NB) (atb : Program I (List (ℕ × ℕ)) eI tableB)
    (wt : Program I (List (ℕ × WInfo)) eI wTB) (et : Program I (List (ℕ × Bool)) eI eTB) :
    Program I (List CToken) eI TB :=
  flatMapWithProgram pieces (readEntryWP bw letterP (entProgram StB) (inProgram row) (inProgram e0) (inProgram atb) (inProgram wt) (inProgram et))

/-- Running the program `readsWP bw letterP pieces row e0 atb wt et` on `i` returns the value of
`readsT` given in the statement. -/
theorem readsWP_run (bw : ℕ) (letterP : Program (ℕ × Bool) ℕ PB NB)
    (pieces : Program I (List (StrandStart × (ℕ × ℕ × ℕ))) eI (listBitEncoding StB))
    (row : Program I (List (ℕ × Bool)) eI RB) (e0 : Program I ℕ eI NB) (atb : Program I (List (ℕ × ℕ)) eI tableB)
    (wt : Program I (List (ℕ × WInfo)) eI wTB) (et : Program I (List (ℕ × Bool)) eI eTB) (i : I) :
    (readsWP bw letterP pieces row e0 atb wt et).run i =
      readsT (fun q => letterP.run (portFirstW (winAt bw (wt.run i) q.1) q.2)) (endAt (et.run i)) (e0.run i)
        (tableAddr (atb.run i)) (row.run i) (pieces.run i) := by
  simp only [readsWP, flatMapWithProgram_run, readEntryWP_run, entProgram_run, inProgram_run, readsT, List.flatMap_def]
  rfl

end Generic

/-! ## The tables as an input -/

/-- The fields of the tables of the expressions. -/
abbrev ETupleT := ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × WInfo) × List (ℕ × WordNode ℕ ℕ) ×
  List (ℕ × List ℕ) × List (ℕ × List (ℕ × ℕ × ℕ)) × List (StrandStart × (ℕ × ℕ × ℕ)) × List (ℕ × Bool)

/-- The fields of the tables of the expressions in order. -/
def ExprTables.toTuple (et : ExprTables) : ETupleT :=
  (et.e0, et.addr, et.ra, et.wins, et.nodes, et.spines, et.cuts, et.starts, et.ends)

/-- The encoding of the fields of the tables of the expressions. -/
abbrev eTupleBits : BitEncoding ETupleT :=
  prodBitEncoding NB (prodBitEncoding tableB (prodBitEncoding tableB (prodBitEncoding wTB (prodBitEncoding nTB
    (prodBitEncoding STB (prodBitEncoding CTB (prodBitEncoding (listBitEncoding StB) eTB)))))))

/-- **The encoding of the tables of the expressions**: their fields. -/
def exprTablesBits : BitEncoding ExprTables where
  encode et := eTupleBits.encode et.toTuple
  decode bits := (eTupleBits.decode bits).map fun t =>
    ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2⟩
  decode_encode et := by rw [eTupleBits.decode_encode]; rfl

section Fields

variable {I : Type} {eI : BitEncoding I} (t : Program I ExprTables eI exprTablesBits)

/-- The fields of computed tables. -/
def etTupleProgram : Program I ETupleT eI eTupleBits :=
  Program.ofEncodedWord eTupleBits ((encodeAsBits exprTablesBits).comp t) (fun i => (t.run i).toTuple) fun _ => rfl

/-- The address of the empty word. -/
def e0Program : Program I ℕ eI NB := (projectFirst NB _).comp (etTupleProgram t)
/-- The address table of the ribbons. -/
def addrProgram : Program I (List (ℕ × ℕ)) eI tableB := (projectFirst tableB _).comp ((projectSecond NB _).comp (etTupleProgram t))
/-- The address table of the recipe words. -/
def raProgram : Program I (List (ℕ × ℕ)) eI tableB :=
  (projectFirst tableB _).comp ((projectSecond tableB _).comp ((projectSecond NB _).comp (etTupleProgram t)))
/-- The tail of the fields from the windows. -/
def etRest3Program : Program I (List (ℕ × WInfo) × List (ℕ × WordNode ℕ ℕ) × List (ℕ × List ℕ) ×
    List (ℕ × List (ℕ × ℕ × ℕ)) × List (StrandStart × (ℕ × ℕ × ℕ)) × List (ℕ × Bool)) eI
    (prodBitEncoding wTB (prodBitEncoding nTB (prodBitEncoding STB (prodBitEncoding CTB
      (prodBitEncoding (listBitEncoding StB) eTB))))) :=
  (projectSecond tableB _).comp ((projectSecond tableB _).comp ((projectSecond NB _).comp (etTupleProgram t)))
/-- The windows. -/
def winsProgram : Program I (List (ℕ × WInfo)) eI wTB := (projectFirst wTB _).comp (etRest3Program t)
/-- The nodes. -/
def nodesP : Program I (List (ℕ × WordNode ℕ ℕ)) eI nTB :=
  (projectFirst nTB _).comp ((projectSecond wTB _).comp (etRest3Program t))
/-- The spines. -/
def spinesProgram : Program I (List (ℕ × List ℕ)) eI STB :=
  (projectFirst STB _).comp ((projectSecond nTB _).comp ((projectSecond wTB _).comp (etRest3Program t)))
/-- The cuts. -/
def cutsP : Program I (List (ℕ × List (ℕ × ℕ × ℕ))) eI CTB :=
  (projectFirst CTB _).comp ((projectSecond STB _).comp ((projectSecond nTB _).comp ((projectSecond wTB _).comp
    (etRest3Program t))))
/-- The strand starts with their pieces. -/
def startsP : Program I (List (StrandStart × (ℕ × ℕ × ℕ))) eI (listBitEncoding StB) :=
  (projectFirst (listBitEncoding StB) eTB).comp ((projectSecond CTB _).comp ((projectSecond STB _).comp
    ((projectSecond nTB _).comp ((projectSecond wTB _).comp (etRest3Program t)))))
/-- The ends. -/
def endsP : Program I (List (ℕ × Bool)) eI eTB :=
  (projectSecond (listBitEncoding StB) eTB).comp ((projectSecond CTB _).comp ((projectSecond STB _).comp
    ((projectSecond nTB _).comp ((projectSecond wTB _).comp (etRest3Program t)))))

/-- Running the program `e0Program t` on `i` returns `(t.run i).e0`. -/
@[simp] theorem e0Program_run (i : I) : (e0Program t).run i = (t.run i).e0 := rfl
/-- Running the program `addrProgram t` on `i` returns `(t.run i).addr`. -/
@[simp] theorem addrProgram_run (i : I) : (addrProgram t).run i = (t.run i).addr := rfl
/-- Running the program `raProgram t` on `i` returns `(t.run i).ra`. -/
@[simp] theorem raProgram_run (i : I) : (raProgram t).run i = (t.run i).ra := rfl
/-- Running the program `winsProgram t` on `i` returns `(t.run i).wins`. -/
@[simp] theorem winsProgram_run (i : I) : (winsProgram t).run i = (t.run i).wins := rfl
/-- Running the program `nodesP t` on `i` returns `(t.run i).nodes`. -/
@[simp] theorem nodesP_run (i : I) : (nodesP t).run i = (t.run i).nodes := rfl
/-- Running the program `spinesProgram t` on `i` returns `(t.run i).spines`. -/
@[simp] theorem spinesProgram_run (i : I) : (spinesProgram t).run i = (t.run i).spines := rfl
/-- Running the program `cutsP t` on `i` returns `(t.run i).cuts`. -/
@[simp] theorem cutsP_run (i : I) : (cutsP t).run i = (t.run i).cuts := rfl
/-- Running the program `startsP t` on `i` returns `(t.run i).starts`. -/
@[simp] theorem startsP_run (i : I) : (startsP t).run i = (t.run i).starts := rfl
/-- Running the program `endsP t` on `i` returns `(t.run i).ends`. -/
@[simp] theorem endsP_run (i : I) : (endsP t).run i = (t.run i).ends := rfl

end Fields

/-! ## The expression of a node -/

section Node

variable {L : ExactFieldPresentation} {R : RecordDatum L} {NT : NodeTables R.signature} {b : ℕ}
  (P : NodeTablePrograms NT b) (Q : NodeWindowPrograms NT b)

/-- **The tokens of the expression of a node at the tables**, input `(tables, node)`: the coupon branch or the owner
branch, then the readers of the strand starts. -/
def nodeTokensWP (letterP : Program (ℕ × Bool) ℕ PB NB) :
    Program (ExprTables × MacroVertex) (List CToken) (prodBitEncoding exprTablesBits macroVertexBits) TB :=
  let I := prodBitEncoding exprTablesBits macroVertexBits
  let et : Program _ ExprTables I exprTablesBits := projectFirst _ _
  let v : Program _ MacroVertex I macroVertexBits := projectSecond _ _
  let kinds : Program _ (Option ℕ × Option SymPlGH.Record.Direct.Expr) I _ :=
    kindProgram.comp ((projectFirst _ RB).comp v)
  let row : Program _ (List (ℕ × Bool)) I RB := (projectSecond _ RB).comp v
  appP
    (optCase ((projectFirst _ _).comp kinds) 0
      (couponNodeWP P Q (entProgram NB) (inProgram row) (inProgram (winsProgram et)) (inProgram (addrProgram et)))
      (optCase ((projectSecond _ _).comp kinds) (.identity 0)
        (ownerTokensWP P Q (entProgram exprBits) (inProgram (raProgram et)) (inProgram (winsProgram et)) (inProgram (nodesP et)) (inProgram (spinesProgram et))
          (inProgram (cutsP et)))
        nilProgram))
    (readsWP b letterP (startsP et) row (e0Program et) (addrProgram et) (winsProgram et) (endsP et))

/-- Under `hletter`, running the program `nodeTokensWP P Q letterP` on `(et, v)` returns `(nodeExprW
X NT Q et v).tokens`. -/
theorem nodeTokensWP_run (X : CompressedExpansion R.signature) (letterP : Program (ℕ × Bool) ℕ PB NB)
    (hletter : ∀ x, letterP.run x = (X.letterOf x).val) (et : ExprTables) (v : MacroVertex) :
    (nodeTokensWP P Q letterP).run (et, v) = (nodeExprW X NT Q et v).tokens := by
  rw [nodeExprW, CompileProg.tokens_withReads]
  simp only [nodeTokensWP, appP_run, readsWP_run, projectFirst_run, projectSecond_run, e0Program_run, addrProgram_run,
    winsProgram_run, endsP_run, startsP_run, Program.comp_run, hletter]
  congr 1
  obtain ⟨kind, row⟩ := v
  rw [optCase_run]
  cases kind with
  | inl l =>
      simp only [Program.comp_run, projectFirst_run, kindProgram, twoWaySumProgram_run_inl, Program.fanout_run,
        optionSome_run, projectSecond_run, constant_run]
      rw [couponNodeWP_run]
      simp only [entProgram_run, inProgram_run, Program.comp_run, projectSecond_run, winsProgram_run, addrProgram_run, projectFirst_run]
      rfl
  | inr recipe =>
      simp only [Program.comp_run, projectFirst_run, kindProgram, twoWaySumProgram_run_inr, Program.fanout_run,
        optionSome_run, projectSecond_run, constant_run]
      rw [optCase_run]
      simp only [Program.comp_run, projectFirst_run, projectSecond_run, kindProgram, twoWaySumProgram_run_inr,
        Program.fanout_run, optionSome_run, constant_run]
      rw [ownerTokensWP_run]
      simp only [entProgram_run, inProgram_run, Program.comp_run, projectSecond_run, raProgram_run, winsProgram_run, nodesP_run,
        spinesProgram_run, cutsP_run, projectFirst_run]
      rfl

/-- **The expression of a node at the tables as a program** (`nodeExprW`). -/
def nodeExprWProgram (X : CompressedExpansion R.signature) (letterP : Program (ℕ × Bool) ℕ PB NB)
    (hletter : ∀ x, letterP.run x = (X.letterOf x).val) :
    Program (ExprTables × MacroVertex) (CExpr R.signature) (prodBitEncoding exprTablesBits macroVertexBits)
      compressBits :=
  exprOfTokens (nodeTokensWP P Q letterP) (fun i => nodeExprW X NT Q i.1 i.2)
    fun i => nodeTokensWP_run P Q X letterP hletter i.1 i.2

/-- Under `hletter`, running the program `nodeExprWProgram P Q X letterP hletter` on `(et, v)`
returns `nodeExprW X NT Q et v`. -/
@[simp] theorem nodeExprWProgram_run (X : CompressedExpansion R.signature) (letterP : Program (ℕ × Bool) ℕ PB NB)
    (hletter : ∀ x, letterP.run x = (X.letterOf x).val) (et : ExprTables) (v : MacroVertex) :
    (nodeExprWProgram P Q X letterP hletter).run (et, v) = nodeExprW X NT Q et v := by
  simp [nodeExprWProgram]

end Node

end SymPlGH.Record.Direct.TrackW
