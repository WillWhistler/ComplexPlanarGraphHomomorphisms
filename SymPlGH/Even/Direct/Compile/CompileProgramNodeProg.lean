module

public import SymPlGH.Even.Direct.Compile.CompileProgramNodeRun

/-!
# The structured program of the expression of a node

See Section 14. The tokens of a coupon of a recipe
(`couponTokensProgram`), of one token of a recipe (`transTokProgram`), and of the expression of a
node (`nodeTokensProgram`, whose run is `nodeTokensT`, hence the tokens of `nodeExpr` by
`nodeTokensT_eq`), as structured programs over the windows of the word program, the word program (for the readers of
the fresh outputs of the tables), the ribbon address table and the bound of the recipe addresses.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CompileProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct

variable {n : ℕ} {S : CouponSignature n} {NT : NodeTables S} {b : ℕ}

/-- A token from five computed fields. -/
def tokP {I : Type} {eI : BitEncoding I} (tag a : Program I ℕ eI NB) (x y : Program I (ℕ × Bool) eI PB) :
    Program I CToken eI ctokenBits :=
  tag.fanout (a.fanout (x.fanout y))

/-- Running the program `tokP tag a x y` on `i` returns `(tag.run i,a.run i,x.run i,y.run i)`. -/
@[simp] theorem tokP_run {I : Type} {eI : BitEncoding I} (tag a : Program I ℕ eI NB) (x y : Program I (ℕ × Bool) eI PB)
    (i : I) : (tokP tag a x y).run i = (tag.run i,a.run i,x.run i,y.run i) := by
  simp [tokP]

/-- A port `(x, false)` from a computed address. -/
def plainPort {I : Type} {eI : BitEncoding I} (x : Program I ℕ eI NB) : Program I (ℕ × Bool) eI PB :=
  x.fanout (constant eI BB false)

/-- Running the program `plainPort x` on `i` returns `(x.run i,false)`. -/
@[simp] theorem plainPort_run {I : Type} {eI : BitEncoding I} (x : Program I ℕ eI NB) (i : I) :
    (plainPort x).run i = (x.run i,false) := by
  simp [plainPort, constant_run]

/-- The bit encoding of the coupon input. -/
abbrev CIB : BitEncoding ((ℕ × (ℕ × ℕ)) × (List WInfo × WordProgram)) :=
  prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB NB)) (prodBitEncoding wIsB WPB)

/-- The value of the datum coupon of an occurrence from the windows, input `((l, (s, t)), (windows, ws))`. -/
def occOptProgram (P : NodeTablePrograms NT b) : Program ((ℕ × (ℕ × ℕ)) × (List WInfo × WordProgram)) (Option ℕ) CIB
    (optionBitEncoding NB) :=
  let I := CIB
  let l : Program _ ℕ I NB := (projectFirst NB _).comp (projectFirst _ _)
  let s : Program _ ℕ I NB := (projectFirst NB NB).comp ((projectSecond NB _).comp (projectFirst _ _))
  let t : Program _ ℕ I NB := (projectSecond NB NB).comp ((projectSecond NB _).comp (projectFirst _ _))
  let wins : Program _ (List WInfo) I wIsB := (projectFirst wIsB WPB).comp (projectSecond _ _)
  let us : Program _ (Option Word) I oWB := (portBWProgram b).comp ((plainPort s).fanout wins)
  let vs : Program _ (Option Word) I oWB := (portBWProgram b).comp ((plainPort t).fanout wins)
  let I1 := prodBitEncoding RB I
  optCase us [] (optCase (vs.comp (projectSecond RB I)) []
    (P.occOf.comp ((l.comp ((projectSecond RB I).comp (projectSecond RB I1))).fanout
      ((projectFirst RB I).comp (projectSecond RB I1) |>.fanout (projectFirst RB I1))))
    (constant I1 _ none)) (constant I _ none)

/-- Running the program `occOptProgram P` on `((l,(s,t)),(wins,ws))` returns `(occPair NT b wins l s
t).map Fin.val`. -/
theorem occOptProgram_run (P : NodeTablePrograms NT b) (l s t : ℕ) (wins : List WInfo) (ws : WordProgram) :
    (occOptProgram P).run ((l,(s,t)),(wins,ws)) = (occPair NT b wins l s t).map Fin.val := by
  simp only [occOptProgram]
  rw [optCase_run]
  simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, plainPort_run,
    portBWProgram_run]
  unfold occPair
  cases portBW b wins (s,false) with
  | none => simp [constant_run]
  | some u =>
    simp only
    rw [optCase_run]
    simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, plainPort_run,
      portBWProgram_run]
    cases portBW b wins (t,false) with
    | none => simp [constant_run]
    | some v => simp [P.occOf_run]

/-- The bit encoding of the keyed coupon input. -/
abbrev kCIB : BitEncoding (ℕ × ((ℕ × (ℕ × ℕ)) × (List WInfo × WordProgram))) := prodBitEncoding NB CIB

/-- A list is `[x]` exactly when it has length one and its first entry is `x`. -/
theorem eq_singleton_iff_getD (m : List ℕ) (x : ℕ) : m = [x] ↔ m.length = 1 ∧ m[0]?.getD 0 = x := by
  rcases m with _ | ⟨a, _ | ⟨c, m⟩⟩ <;> simp

/-- **The leg of a decoder from the windows** (`decLegW`), input `(k, ((l, (s, t)), (windows, ws)))`: the node at the
target address is read from the word program, the word of the leg from the windows. -/
def decLegProgram (P : NodeTablePrograms NT b) :
    Program (ℕ × ((ℕ × (ℕ × ℕ)) × (List WInfo × WordProgram))) (Option ℕ) kCIB (optionBitEncoding NB) :=
  let I := kCIB
  let k : Program _ ℕ I NB := projectFirst _ _
  let l : Program _ ℕ I NB := (projectFirst NB _).comp ((projectFirst _ _).comp (projectSecond _ _))
  let t : Program _ ℕ I NB :=
    (projectSecond NB NB).comp ((projectSecond NB _).comp ((projectFirst _ _).comp (projectSecond _ _)))
  let wins : Program _ (List WInfo) I wIsB :=
    (projectFirst wIsB WPB).comp ((projectSecond _ _).comp (projectSecond _ _))
  let ws : Program _ WordProgram I WPB := (projectSecond wIsB WPB).comp ((projectSecond _ _).comp (projectSecond _ _))
  let code : Program _ (ℕ × ℕ × ℕ) I CodeB :=
    wordNodeCodeProgram.comp ((selectFramedListGetD wordNodeBits .empty).comp (t.fanout ws))
  let I1 := prodBitEncoding NB I
  let i1 : Program _ _ I1 I := projectSecond NB I
  let c1 : Program _ ℕ I1 NB := (projectFirst NB NB).comp ((projectSecond NB _).comp (code.comp i1))
  let r1 : Program _ ℕ I1 NB := (projectSecond NB NB).comp ((projectSecond NB _).comp (code.comp i1))
  let isCat : Program _ Bool I1 BB :=
    equal.comp (((projectFirst NB _).comp (code.comp i1)).fanout (constant I1 NB 3))
  let bw : Program _ (Option Word) I1 oWB := (portBWProgram b).comp ((plainPort r1).fanout (wins.comp i1))
  let I2 := prodBitEncoding RB I1
  let i2 : Program _ _ I2 I1 := projectSecond RB I1
  let mw : Program _ (List ℕ) I2 LNB := (mapFramedList P.readLetter).comp (projectFirst RB I1)
  let ok : Program _ Bool I2 BB :=
    andP (lessThan.comp ((c1.comp i2).fanout ((t.comp i1).comp i2)))
      (andP (lessThan.comp ((r1.comp i2).fanout ((t.comp i1).comp i2)))
        (andP (equal.comp (((lengthFramedList NB).comp mw).fanout (constant I2 NB 1)))
          (equal.comp (((selectFramedListGetD NB 0).comp ((constant I2 NB 0).fanout mw)).fanout
            ((projectFirst NB I).comp i2)))))
  ifProgram (P.decoder.comp l)
    (optCase ((lastOutProgram S).comp k) 0
      (ifProgram isCat
        (optCase bw [] (ifProgram ok ((optionSome NB).comp (r1.comp i2)) (constant I2 _ none)) (constant I1 _ none))
        (constant I1 _ none))
      (constant I _ none))
    (constant I _ none)

/-- Running the program `decLegProgram P` on `(k,((l,(s,t)),(wins,ws)))` returns `decLegW NT b wins
ws l t k`. -/
theorem decLegProgram_run (P : NodeTablePrograms NT b) (k l s t : ℕ) (wins : List WInfo) (ws : WordProgram) :
    (decLegProgram P).run (k,((l,(s,t)),(wins,ws))) = decLegW NT b wins ws l t k := by
  have hrl : P.readLetter.run = fun y => (NT.readLetter y).val := funext P.readLetter_run
  simp only [decLegProgram, ifProgram_run, optCase_run, andP_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, P.decoder_run, lastOutProgram_run, equal_run, lessThan_run, constant_run,
    selectFramedListGetD_run, wordNodeCodeProgram_run, portBWProgram_run, plainPort_run, lengthFramedList_run,
    mapFramedList_run, optionSome_run, hrl]
  unfold decLegW
  rw [List.getD_eq_getElem?_getD]
  cases NT.decoder l
  · simp
  · cases lastOut S k with
    | none => simp
    | some x =>
      cases ws[t]?.getD WordNode.empty with
      | cat c r =>
        simp only [wordNodeCode]
        cases portBW b wins (r,false) with
        | none => simp
        | some w =>
          simp only [eq_singleton_iff_getD]
          by_cases h1 : c < t <;> by_cases h2 : r < t <;> simp [h1, h2]
      | empty => simp [wordNodeCode]
      | letter a d => cases d <;> simp [wordNodeCode]
      | dual a => simp [wordNodeCode]

/-- **The tokens of a coupon of a recipe**, input `((l, (s, t)), (windows, ws))`. -/
def couponTokensProgram (P : NodeTablePrograms NT b) :
    Program ((ℕ × (ℕ × ℕ)) × (List WInfo × WordProgram)) (List CToken) CIB TB :=
  let I := CIB
  let l : Program _ ℕ I NB := (projectFirst NB _).comp (projectFirst _ _)
  let s : Program _ ℕ I NB := (projectFirst NB NB).comp ((projectSecond NB _).comp (projectFirst _ _))
  let t : Program _ ℕ I NB := (projectSecond NB NB).comp ((projectSecond NB _).comp (projectFirst _ _))
  let ws : Program _ WordProgram I WPB := (projectSecond wIsB WPB).comp (projectSecond _ _)
  let tab : Program _ CToken I ctokenBits := tokP (constant I NB 2) l (plainPort s) (plainPort t)
  let fresh : Program _ (Option (List CToken)) I (optionBitEncoding TB) :=
    P.freshTokens.comp (ws.fanout (l.fanout (s.fanout t)))
  let inp : Program _ (Option (List CToken)) I (optionBitEncoding TB) :=
    P.inTokens.comp (ws.fanout (l.fanout (s.fanout t)))
  let tbl : Program _ (List CToken) I TB :=
    optCase fresh [] (consP (tab.comp (projectSecond TB I))
        (appP (projectFirst TB I) (consP (tokC compTok) nilProgram)))
      (consP tab nilProgram)
  let I1 := prodBitEncoding NB I
  let dec : Program (ℕ × (ℕ × _)) (List CToken) (prodBitEncoding NB I1) TB :=
    appP ((decPreProgram S).comp ((projectFirst NB I).comp (projectSecond NB I1)))
      (consP (tokOn 3 (plainPort (projectFirst NB I1)))
        (consP (tokC tensTok) (consP (tokC compTok) (consP (tokC compTok) nilProgram))))
  ifProgram (P.listOne.comp l)
    (optCase inp [] (appP (projectFirst TB I) (appP (tbl.comp (projectSecond TB I)) (consP (tokC compTok) nilProgram))) tbl)
    (optCase (occOptProgram P) 0 (optCase (decLegProgram P) 0 dec ((occTokensProgram S).comp (projectFirst NB I)))
      (consP (tokOn 3 (plainPort s)) nilProgram))

/-- Running the program `couponTokensProgram P` on `((l,(s,t)),(wins,ws))` returns `couponTokens NT
b wins ws l s t`. -/
theorem couponTokensProgram_run (P : NodeTablePrograms NT b) (l s t : ℕ) (wins : List WInfo) (ws : WordProgram) :
    (couponTokensProgram P).run ((l,(s,t)),(wins,ws)) = couponTokens NT b wins ws l s t := by
  simp only [couponTokensProgram, ifProgram_run, Program.comp_run, projectFirst_run, P.listOne_run]
  unfold couponTokens
  cases NT.listOne l
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [optCase_run, occOptProgram_run]
    cases occPair NT b wins l s t with
    | none => simp [constant_run, projectFirst_run, projectSecond_run]
    | some k =>
      simp only [Option.map_some]
      rw [optCase_run, decLegProgram_run]
      cases decLegW NT b wins ws l t k.val with
      | none => simp [projectFirst_run]
      | some r => simp [decTokens, projectFirst_run, projectSecond_run, tokOn_run, plainPort_run, constant_run]
  · simp only [↓reduceIte]
    rw [optCase_run]
    simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, P.inTokens_run]
    cases (inReadOf NT ws l s t).map CExpr.tokens with
    | none =>
        simp only
        rw [optCase_run]
        simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, P.freshTokens_run]
        cases (freshReadOf NT ws l s t).map CExpr.tokens with
        | none => simp [constant_run, projectFirst_run, projectSecond_run]
        | some rt => simp [constant_run, projectFirst_run, projectSecond_run]
    | some it =>
        simp only [appP_run, Program.comp_run, projectFirst_run, projectSecond_run]
        rw [optCase_run]
        simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, P.freshTokens_run]
        cases (freshReadOf NT ws l s t).map CExpr.tokens with
        | none => simp [constant_run, projectFirst_run, projectSecond_run]
        | some rt => simp [constant_run, projectFirst_run, projectSecond_run]


/-- The smaller of two computed numbers. -/
def minP {I : Type} {eI : BitEncoding I} (x y : Program I ℕ eI NB) : Program I ℕ eI NB :=
  ifProgram (lessThan.comp (x.fanout y)) x y

/-- Running the program `minP x y` on `i` returns `min (x.run i) (y.run i)`. -/
@[simp] theorem minP_run {I : Type} {eI : BitEncoding I} (x y : Program I ℕ eI NB) (i : I) :
    (minP x y).run i = min (x.run i) (y.run i) := by
  simp only [minP, ifProgram_run, Program.comp_run, Program.fanout_run, lessThan_run]
  by_cases h : x.run i < y.run i
  · simp [h, Nat.min_eq_left h.le]
  · simp [h, Nat.min_eq_right (Nat.le_of_not_lt h)]

/-- The bit encoding of the token context. -/
abbrev TCB : BitEncoding (Token × ((List WInfo × WordProgram) × ℕ)) :=
  prodBitEncoding tokenBits (prodBitEncoding (prodBitEncoding wIsB WPB) NB)

/-- **The translation of one token of a recipe**, input `(token, ((windows, ws), bound of the recipe
addresses))`; a recipe address `w` is read at `min w L`. -/
def transTokProgram (P : NodeTablePrograms NT b) :
    Program (Token × ((List WInfo × WordProgram) × ℕ)) (List CToken) TCB TB :=
  let I := TCB
  let tag : Program _ ℕ I NB := (projectFirst NB _).comp (projectFirst _ _)
  let a : Program _ ℕ I NB := (projectFirst NB _).comp ((projectSecond NB _).comp (projectFirst _ _))
  let s : Program _ ℕ I NB :=
    (projectFirst NB NB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp (projectFirst _ _)))
  let t : Program _ ℕ I NB :=
    (projectSecond NB NB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp (projectFirst _ _)))
  let ctx : Program _ (List WInfo × WordProgram) I (prodBitEncoding wIsB WPB) :=
    (projectFirst (prodBitEncoding wIsB WPB) NB).comp (projectSecond _ _)
  let L : Program _ ℕ I NB := (projectSecond (prodBitEncoding wIsB WPB) NB).comp (projectSecond _ _)
  let ra (x : Program _ ℕ I NB) : Program _ ℕ I NB := minP x L
  let isTag (k : ℕ) : Program _ Bool I BB := equal.comp (tag.fanout (constant I NB k))
  ifProgram (isTag 0) ((couponTokensProgram P).comp ((a.fanout ((ra s).fanout (ra t))).fanout ctx))
    (ifProgram (isTag 1) (consP (tokOn 3 (plainPort (ra a))) nilProgram)
      (ifProgram (isTag 2) (consP (tokOn 4 (plainPort (ra a))) nilProgram)
        (ifProgram (isTag 3) (consP (tokOn 5 (plainPort (ra a))) nilProgram)
          (ifProgram (isTag 4) (consP (tokC compTok) nilProgram)
            (ifProgram (isTag 5) (consP (tokC tensTok) nilProgram) nilProgram)))))

/-- Running the program `transTokProgram P` on `(tok,((wins,ws),L))` returns `transTok (couponTokens
NT b wins ws) (fun w => min w L) tok`. -/
theorem transTokProgram_run (P : NodeTablePrograms NT b) (tok : Token) (wins : List WInfo) (ws : WordProgram)
    (L : ℕ) :
    (transTokProgram P).run (tok,((wins,ws),L)) = transTok (couponTokens NT b wins ws) (fun w => min w L) tok := by
  obtain ⟨tg,a,s,t⟩ := tok
  simp only [transTokProgram, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    equal_run, constant_run, minP_run, couponTokensProgram_run, consP_run, tokOn_run, plainPort_run]
  unfold transTok
  by_cases h0 : tg = 0
  · subst h0; simp
  · by_cases h1 : tg = 1
    · subst h1; simp
    · by_cases h2 : tg = 2
      · subst h2; simp
      · by_cases h3 : tg = 3
        · subst h3; simp
        · by_cases h4 : tg = 4
          · subst h4; simp
          · by_cases h5 : tg = 5
            · subst h5; simp
            · simp [h0, h1, h2, h3, h4, h5]

/-- Read a recipe as its postfix tokens (the same bits). -/
def exprTokensProgram : Program SymPlGH.Record.Direct.Expr (List Token) exprBits (listBitEncoding tokenBits) :=
  Structured.Program.ofEncodedWord (listBitEncoding tokenBits) (encodeAsBits exprBits) Expr.serialize fun _ => rfl

/-- Running the program `exprTokensProgram` on `e` returns `e.serialize`. -/
@[simp] theorem exprTokensProgram_run (e : SymPlGH.Record.Direct.Expr) : exprTokensProgram.run e = e.serialize := rfl

/-- Membership of a number in a fixed list. -/
def memConst {I : Type} {eI : BitEncoding I} (x : Program I ℕ eI NB) (L : List ℕ) : Program I Bool eI BB :=
  lessThan.comp (((firstIndexFramedList NB).comp (x.fanout (constant eI LNB L))).fanout (constant eI NB L.length))

/-- Running the program `memConst x L` on `i` returns `decide (x.run i ∈ L)`. -/
@[simp] theorem memConst_run {I : Type} {eI : BitEncoding I} (x : Program I ℕ eI NB) (L : List ℕ) (i : I) :
    (memConst x L).run i = decide (x.run i ∈ L) := by
  simp only [memConst, Program.comp_run, Program.fanout_run, constant_run, firstIndexFramedList_run, lessThan_run]
  exact decide_eq_decide.mpr List.idxOf_lt_length_iff

variable {K : Type} [Field K] [StarRing K]

/-- The context of the node expressions: the word program and its windows, the ribbon address table
and the bound of the recipe addresses. -/
abbrev NCtx := (WordProgram × List WInfo) × (List (ℕ × ℕ) × ℕ)
/-- The bit encoding of the node context. -/
abbrev nCtxB : BitEncoding NCtx := prodBitEncoding (prodBitEncoding WPB wIsB) (prodBitEncoding tableB NB)

section Branches

variable (P : NodeTablePrograms NT b) (T : ReplayTable K)

/-- The branch of a coupon node, input `((l, row), ctx)`. -/
def couponBranch :
    Program ((ℕ × List (ℕ × Bool)) × NCtx) (List CToken) (prodBitEncoding (prodBitEncoding NB RB) nCtxB) TB :=
  let I := prodBitEncoding (prodBitEncoding NB RB) nCtxB
  let l : Program _ ℕ I NB := (projectFirst NB RB).comp (projectFirst _ _)
  let row : Program _ (List (ℕ × Bool)) I RB := (projectSecond NB RB).comp (projectFirst _ _)
  let ws : Program _ WordProgram I WPB := (projectFirst WPB wIsB).comp ((projectFirst _ _).comp (projectSecond _ _))
  let wins : Program _ (List WInfo) I wIsB :=
    (projectSecond WPB wIsB).comp ((projectFirst _ _).comp (projectSecond _ _))
  let atb : Program _ (List (ℕ × ℕ)) I tableB :=
    (projectFirst tableB NB).comp ((projectSecond _ _).comp (projectSecond _ _))
  let bw : Program _ (Option Word) I oWB := (boundedRowProgram b).comp (row.fanout (wins.fanout atb))
  let occ : Program _ (Option ℕ) I (optionBitEncoding NB) :=
    optCase bw [] (P.occNode.comp ((l.comp (projectSecond RB I)).fanout (projectFirst RB I))) (constant I _ none)
  ifProgram (P.listOne.comp l) (P.listOneNode.comp ((ws.fanout atb).fanout (l.fanout row)))
    (optCase occ 0 ((occTokensProgram S).comp (projectFirst NB I))
      (consP (tokC (idTok (0,false))) nilProgram))

/-- The branch of an owner, input `((recipe, row), ctx)`. -/
def ownerBranch : Program ((SymPlGH.Record.Direct.Expr × List (ℕ × Bool)) × NCtx) (List CToken)
    (prodBitEncoding (prodBitEncoding exprBits RB) nCtxB) TB :=
  let I := prodBitEncoding (prodBitEncoding exprBits RB) nCtxB
  let recipe : Program _ SymPlGH.Record.Direct.Expr I exprBits := (projectFirst exprBits RB).comp (projectFirst _ _)
  let ws : Program _ WordProgram I WPB := (projectFirst WPB wIsB).comp ((projectFirst _ _).comp (projectSecond _ _))
  let wins : Program _ (List WInfo) I wIsB :=
    (projectSecond WPB wIsB).comp ((projectFirst _ _).comp (projectSecond _ _))
  let L : Program _ ℕ I NB := (projectSecond tableB NB).comp ((projectSecond _ _).comp (projectSecond _ _))
  let toks : Program _ (List Token) I (listBitEncoding tokenBits) := exprTokensProgram.comp recipe
  (flattenFramedList ctokenBits).comp ((mapFramedList (transTokProgram P)).comp
    ((attachRetainedToFramedList tokenBits (prodBitEncoding (prodBitEncoding wIsB WPB) NB)).comp
      (toks.fanout ((wins.fanout ws).fanout L))))

/-- The two kinds of a node as two options. -/
def kindProgram : Program (ℕ ⊕ SymPlGH.Record.Direct.Expr) (Option ℕ × Option SymPlGH.Record.Direct.Expr)
    (sumBitEncoding NB exprBits) (prodBitEncoding (optionBitEncoding NB) (optionBitEncoding exprBits)) :=
  twoWaySumProgram ((optionSome NB).fanout (constant _ _ none)) ((constant _ _ none).fanout (optionSome exprBits))

/-- **The tokens of the expression of a node**, input `(v, ((ws, windows), (ribbon table, L)))`, `L` the
bound of the recipe addresses. -/
def nodeTokensProgram : Program (MacroVertex × NCtx) (List CToken) (prodBitEncoding macroVertexBits nCtxB) TB :=
  let I := prodBitEncoding macroVertexBits nCtxB
  let kinds : Program _ (Option ℕ × Option SymPlGH.Record.Direct.Expr) I _ :=
    kindProgram.comp ((projectFirst _ RB).comp (projectFirst _ _))
  let row : Program _ (List (ℕ × Bool)) I RB := (projectSecond _ RB).comp (projectFirst _ _)
  let ctx : Program _ NCtx I nCtxB := projectSecond _ _
  optCase ((projectFirst _ _).comp kinds) 0
    ((couponBranch P).comp ((((projectFirst NB I)).fanout (row.comp (projectSecond NB I))).fanout
      (ctx.comp (projectSecond NB I))))
    (optCase ((projectSecond _ _).comp kinds) (.identity 0)
      ((ownerBranch P).comp (((projectFirst exprBits I).fanout (row.comp (projectSecond exprBits I))).fanout
        (ctx.comp (projectSecond exprBits I))))
      nilProgram)

/-- Running the program `nodeTokensProgram P` on `(v,((ws,wins),(atb,L)))` returns `nodeTokensT NT T
b wins ws atb L v`. -/
theorem nodeTokensProgram_run (v : MacroVertex) (ws : WordProgram) (wins : List WInfo) (atb : List (ℕ × ℕ)) (L : ℕ) :
    (nodeTokensProgram P).run (v,((ws,wins),(atb,L))) = nodeTokensT NT T b wins ws atb L v := by
  obtain ⟨kind,row⟩ := v
  simp only [nodeTokensProgram]
  rw [optCase_run]
  cases kind with
  | inl l =>
    simp only [Program.comp_run, projectFirst_run, kindProgram, twoWaySumProgram_run_inl, Program.fanout_run,
      optionSome_run, projectSecond_run, couponBranch]
    rw [ifProgram_run]
    simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, P.listOne_run, nodeTokensT]
    cases NT.listOne l
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [optCase_run, optCase_run]
      simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, boundedRowProgram_run]
      cases boundedRow b wins (tableAddr atb) row with
      | none => simp [constant_run]
      | some w =>
        simp only [Option.bind_some, P.occNode_run]
        cases NT.occNode l w with
        | none => simp
        | some k => simp
    · simp [P.listOneNode_run]
  | inr recipe =>
    simp only [Program.comp_run, projectFirst_run, kindProgram, twoWaySumProgram_run_inr, Program.fanout_run,
      constant_run]
    rw [optCase_run]
    simp only [Program.comp_run, projectSecond_run, twoWaySumProgram_run_inr, Program.fanout_run,
      optionSome_run, ownerBranch, projectFirst_run, mapFramedList_run,
      exprTokensProgram_run, flattenFramedList_run, attachRetainedToFramedList_run, nodeTokensT,
      List.map_map, Function.comp_def, transTokProgram_run]
    simp [List.flatMap_def]

end Branches

end SymPlGH.Record.Direct.CompileProg
