module

public import SymPlGH.Even.Direct.StrandKey
public import SymPlGH.Even.Direct.BandMarkOneProgram
public import SymPlGH.Even.Direct.EndBandsProgram
public import SymPlGH.Even.Direct.RetainedAtProgram
public import SymPlGH.Even.Direct.Cut.CutSysPrograms7

/-!
# The searches of a strand as programs

Lemma 14.34 (the decorated word program has polynomial size and is computed in polynomial time; the
positions are computed without scanning the expanded list). From a state and a letter of the recipe of an owner the
programs compute the node and the recipe of the owner of its word (`addrVertex`, `recipeProgram`, `addrRecipe`), the band
system of its doubled ends with no letter on the rails and the context of its letters (`bandsP`, `ctxP`), the system
marked alone at the first end of the letter followed through it (`marksProgram`), and over blocks of numbers the first place
of the target on its strand (`portIndexProgram`) and the first letter of its strand (`strandRepProgram`), each equal at
every letter of an owner recipe typed for its circles to the searches of the first marked ends
(`portIndexProgram_run_find`, `strandRepProgram_run_find`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Algorithm.Bands

/-! ## The recipe of an address -/

/-- **The node of the owner reading an address**, a coupon without ports when no owner reads it. -/
def addrVertex (p : MacroState) (w : ℕ) : MacroVertex := (p.1.2.2.filter (CutGraph.ownsAddr w)).getD 0 (.inl 0, [])

/-- **The recipe of the owner reading an address**, the identity of the word `0` when no owner reads it. -/
def addrRecipe (p : MacroState) (w : ℕ) : Expr := CutGraph.recipeOf (addrVertex p w)

/-- **The node of the owner reading an address** is the owner whose words include it, when the owners read distinct
addresses. -/
theorem addrVertex_eq {p : MacroState} (hnd : (recipeAddrsOf p.1.2.2).Nodup) {v : MacroVertex} (hv : v ∈ p.1.2.2)
    {r : Expr} (hr : v.1 = .inr r) {a : ℕ} (ha : a ∈ r.addresses) : addrVertex p a = v := by
  have h := addrOwner_eq hnd hv hr ha
  unfold addrOwner at h
  have e : (fun v : MacroVertex => (ownerAddrs v).contains a) = CutGraph.ownsAddr a := by
    funext v'
    unfold ownerAddrs CutGraph.ownsAddr
    cases v'.1 with
    | inl _ => rfl
    | inr r' =>
        apply Bool.eq_iff_iff.mpr
        rw [List.contains_iff_mem, decide_eq_true_iff]
  rw [e, ← List.head?_filter] at h
  unfold addrVertex
  rw [List.getD_eq_getElem?_getD, ← List.head?_eq_getElem?, h, Option.getD_some]

/-- **The recipe of the owner reading an address** is the recipe of the owner whose words include it, when the owners
read distinct addresses. -/
theorem addrRecipe_eq {p : MacroState} (hnd : (recipeAddrsOf p.1.2.2).Nodup) {v : MacroVertex} (hv : v ∈ p.1.2.2)
    {r : Expr} (hr : v.1 = .inr r) {a : ℕ} (ha : a ∈ r.addresses) : addrRecipe p a = r := by
  unfold addrRecipe
  rw [addrVertex_eq hnd hv hr ha]
  unfold CutGraph.recipeOf
  rw [hr]

namespace StrandProg

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB PB WPB sysB SlB vertB tableB ifProgram ifProgram_run eqP ltP leP andP andP_run
  optCase optCase_run markOneProgram markOneProgram_run firstMarkedProgram firstMarkedProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natMulProgram
  natMulProgram_run enumProgram enumProgram_run flatMapWithProgram flatMapWithProgram_run filterWithProgram filterWithProgram_run lengthProgram lengthProgram_run takeP
  takeP_run sumNP sumNP_run)
open SymPlGH.Record.Direct.JoinProg (jCtxB cNret cNret_run cRbProgram cRbProgram_run cLenProgram cLenProgram_run jctxProgram
  jctxProgram_run endBandsProgram endBandsProgram_run PieceB retainedAtCProgram retainedAtCProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run addP addP_run subP subP_run singleProgram singleProgram_run consP
  consP_run optMapProgram optMapProgram_run appP appP_run)

/-! ## The context of the searches -/

/-- **No letter on the rails.** -/
def noRailP : Program (ℕ × Bool) Bool (prodBitEncoding NB BB) BB := constant _ BB false

/-- The input of the searches: a state and a letter. -/
abbrev KIn := MacroState × (ℕ × ℕ)

/-- The bit encoding of a key input. -/
abbrev KInB : BitEncoding KIn := prodBitEncoding macroStateBits (prodBitEncoding NB NB)

/-- The word program of the state. -/
def wsP : Program KIn WordProgram KInB WPB := (projectFirst WPB _).comp ((projectFirst _ _).comp (projectFirst _ _))

/-- The nodes of the state. -/
def vertsP : Program KIn (List MacroVertex) KInB (listBitEncoding vertB) :=
  (projectSecond tableB _).comp ((projectSecond _ _).comp ((projectFirst _ _).comp (projectFirst _ _)))

/-- The address of the letter. -/
def xwProgram : Program KIn ℕ KInB NB := (projectFirst NB NB).comp (projectSecond _ _)

/-- The place of the letter in its word. -/
def xjProgram : Program KIn ℕ KInB NB := (projectSecond NB NB).comp (projectSecond _ _)

/-- Running the program `wsP` on `(p, x)` returns `p.1.1`. -/
@[simp] theorem wsProgram_run (p : MacroState) (x : ℕ × ℕ) : wsP.run (p, x) = p.1.1 := rfl
/-- Running the program `vertsP` on `(p, x)` returns `p.1.2.2`. -/
@[simp] theorem vertsP_run (p : MacroState) (x : ℕ × ℕ) : vertsP.run (p, x) = p.1.2.2 := rfl
/-- Running the program `xwProgram` on `(p, x)` returns `x.1`. -/
@[simp] theorem xwProgram_run (p : MacroState) (x : ℕ × ℕ) : xwProgram.run (p, x) = x.1 := rfl
/-- Running the program `xjProgram` on `(p, x)` returns `x.2`. -/
@[simp] theorem xjProgram_run (p : MacroState) (x : ℕ × ℕ) : xjProgram.run (p, x) = x.2 := rfl

/-- **The recipe of the owner of the word of the letter.** -/
def recipeProgram : Program KIn Expr KInB exprBits :=
  CutGraph.recipeOfProgram (getDP (natProgram 0) (filterWithProgram vertsP (CutGraph.ownsAddrProgram (inProgram xwProgram) (entProgram _))) (.inl 0, []))

/-- Running the program `recipeProgram` on `(p, x)` returns `addrRecipe p x.1`. -/
@[simp] theorem recipeProgram_run (p : MacroState) (x : ℕ × ℕ) : recipeProgram.run (p, x) = addrRecipe p x.1 := by
  simp only [recipeProgram, CutGraph.recipeOfProgram_run, getDP_run, natProgram_run, filterWithProgram_run, CutGraph.ownsAddrProgram_run,
    inProgram_run, entProgram_run, vertsP_run, xwProgram_run]
  rfl

variable (piecesP : Program (ℕ × (ℕ × ℕ)) (List Piece) (prodBitEncoding NB (prodBitEncoding NB NB))
  (listBitEncoding PieceB)) (listOneP : Program ℕ Bool NB BB)

/-- **The band system of the doubled ends of the recipe** with no letter on the rails. -/
def bandsP : Program KIn (System Bool) KInB sysB :=
  (endBandsProgram noRailP piecesP listOneP).comp (wsP.fanout recipeProgram)

/-- **The context of the letters of the recipe** with no letter on the rails. -/
def ctxP : Program KIn JCtx KInB jCtxB := (jctxProgram noRailP).comp (wsP.fanout recipeProgram)

variable {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} (TP : TablePieces listOne tsrc)

/-- Running the bands program returns the end bands of the recipe. -/
theorem bandsP_run (hP : ∀ l n m, piecesP.run (l, (n, m)) = TP.pieces l n m) (hL : ∀ l, listOneP.run l = listOne l)
    (p : MacroState) (x : ℕ × ℕ) :
    (bandsP piecesP listOneP).run (p, x) = Expr.endBands p.1.1 (fun _ => false) TP (addrRecipe p x.1) := by
  simp only [bandsP, Program.comp_run, Program.fanout_run, wsProgram_run, recipeProgram_run]
  rw [endBandsProgram_run noRailP piecesP listOneP TP (fun _ => rfl) hP hL]
  rfl

/-- Running the program `ctxP` on `(p, x)` returns `ctxOf (fun _ => false) p.1.1 (addrRecipe p
x.1)`. -/
@[simp] theorem ctxP_run (p : MacroState) (x : ℕ × ℕ) :
    ctxP.run (p, x) = ctxOf (fun _ => false) p.1.1 (addrRecipe p x.1) := by
  simp only [ctxP, Program.comp_run, Program.fanout_run, wsProgram_run, recipeProgram_run, jctxProgram_run]
  rfl

/-- The retained total without rails is the number of positions. -/
theorem ctx_nret_noRail (ws : WordProgram) (r : Expr) :
    (ctxOf (fun _ => false) ws r).nret = (Expr.positions ws r).length := by
  rw [ctx_nret (ws := ws) r Expr.noRail_dual, Expr.retained_noRail]

/-- The retained count without rails is the count before the position. -/
theorem ctx_rb_noRail (ws : WordProgram) (r : Expr) (w j : ℕ) :
    (ctxOf (fun _ => false) ws r).rb w j = Expr.retBefore ws (fun _ => false) r w j :=
  ctx_rb (ws := ws) r Expr.noRail_dual w j

/-! ## The marked system of a letter -/

/-- **The number of the first end of the letter followed through it.** -/
def startCoordProgram : Program KIn ℕ KInB NB := addP (natMulProgram (natProgram 2) (cNret ctxP)) (cRbProgram ctxP xwProgram xjProgram)

/-- **The system marked alone at the first end of the letter followed through it.** -/
def marksProgram : Program KIn (System Bool) KInB sysB := markOneProgram.comp (startCoordProgram.fanout (bandsP piecesP listOneP))

/-- Twice the retained count plus the retained count before a position is the state coordinate of
    that position with the flags `false` and `true`. -/
theorem startCoord_eq {ws : WordProgram} {r : Expr} {x : ℕ × ℕ} (hx : x ∈ Expr.positions ws r) :
    2 * (ctxOf (fun _ => false) ws r).nret + (ctxOf (fun _ => false) ws r).rb x.1 x.2 =
      Expr.stateCoord ws (fun _ => false) r ((x, false), true) := by
  obtain ⟨w, hw, hxw⟩ := List.mem_flatMap.mp hx
  obtain ⟨rfl, hj⟩ := (Expr.mem_posWord ws).mp hxw
  rw [Expr.stateCoord_noRail_letter hw hj, ctx_nret_noRail, ctx_rb_noRail,
    Expr.retBefore_noRail x.1 x.2 hj.le]
  simp

/-- Running the marks program returns the strand marks of the position. -/
theorem marksProgram_run (hP : ∀ l n m, piecesP.run (l, (n, m)) = TP.pieces l n m) (hL : ∀ l, listOneP.run l = listOne l)
    {p : MacroState} {x : ℕ × ℕ} (hx : x ∈ Expr.positions p.1.1 (addrRecipe p x.1)) :
    (marksProgram piecesP listOneP).run (p, x) = Expr.strandMarks p.1.1 TP (addrRecipe p x.1) x := by
  simp only [marksProgram, Program.comp_run, Program.fanout_run, startCoordProgram, addP_run, natMulProgram_run, natProgram_run, cNret_run,
    cRbProgram_run, ctxP_run, xwProgram_run, xjProgram_run, markOneProgram_run]
  rw [bandsP_run piecesP listOneP TP hP hL, startCoord_eq hx]
  rfl

/-! ## The first place of the target -/

/-- **The blocks of the ends of the target** with the kind of their missing partner. -/
def tcbProgram : Program KIn (List (ℕ × ℕ × Bool)) KInB (listBitEncoding SlB) :=
  let E := prodBitEncoding PB KInB
  let w : Program _ ℕ E NB := (projectFirst NB BB).comp (entProgram PB)
  let rev : Program _ Bool E BB := (projectSecond NB BB).comp (entProgram PB)
  let c : Program _ JCtx E jCtxB := inProgram ctxP
  let rb0 : Program _ ℕ E NB := cRbProgram c w (natProgram 0)
  let len : Program _ ℕ E NB := cLenProgram c w
  mapWithProgram (CutGraph.tgtBlocksProgram.comp recipeProgram)
    (ifProgram rev (rb0.fanout (len.fanout (constant E BB false)))
      ((addP (cNret c) rb0).fanout (len.fanout (constant E BB true))))

/-- Running the program `tcbProgram` on `(p, x)` returns `Expr.tgtCoordBlocks p.1.1 (addrRecipe p x.1)`. -/
@[simp] theorem tcbProgram_run (p : MacroState) (x : ℕ × ℕ) :
    tcbProgram.run (p, x) = Expr.tgtCoordBlocks p.1.1 (addrRecipe p x.1) := by
  simp only [tcbProgram, mapWithProgram_run, Program.comp_run, recipeProgram_run, CutGraph.tgtBlocksProgram_run, ifProgram_run,
    Program.fanout_run, projectFirst_run, projectSecond_run, entProgram_run, inProgram_run, cRbProgram_run, cLenProgram_run, cNret_run,
    addP_run, natProgram_run, constant_run, ctxP_run]
  unfold Expr.tgtCoordBlocks
  refine List.map_congr_left fun wb _ => ?_
  rw [ctx_rb_noRail, ctx_len, ctx_nret_noRail]

/-- **The place of a number among the numbers of blocks**, through the first block containing it. -/
def blockIdxF (bs : List (ℕ × ℕ × Bool)) (c : ℕ) : ℕ :=
  ((bs.take (bs.findIdx fun b => decide (b.1 ≤ c ∧ c < b.1 + b.2.1))).map fun b => b.2.1).sum +
    if bs.findIdx (fun b => decide (b.1 ≤ c ∧ c < b.1 + b.2.1)) < bs.length then
      (if (bs.getD (bs.findIdx fun b => decide (b.1 ≤ c ∧ c < b.1 + b.2.1)) (0, 0, true)).2.2
        then c - (bs.getD (bs.findIdx fun b => decide (b.1 ≤ c ∧ c < b.1 + b.2.1)) (0, 0, true)).1
        else (bs.getD (bs.findIdx fun b => decide (b.1 ≤ c ∧ c < b.1 + b.2.1)) (0, 0, true)).1 +
          (bs.getD (bs.findIdx fun b => decide (b.1 ≤ c ∧ c < b.1 + b.2.1)) (0, 0, true)).2.1 - 1 - c)
    else 0

/-- The fast block index is the block index. -/
theorem blockIdxF_eq : ∀ (bs : List (ℕ × ℕ × Bool)) (c : ℕ), blockIdxF bs c = blockIdx bs c
  | [], c => by simp [blockIdxF, blockIdx]
  | b :: bs, c => by
      have ih := blockIdxF_eq bs c
      unfold blockIdxF at ih ⊢
      rw [List.findIdx_cons, blockIdx]
      by_cases h : b.1 ≤ c ∧ c < b.1 + b.2.1
      · simp [h]
      · rw [decide_eq_false h, ite_eq_right Bool.false_ne_true, ite_eq_right h, List.take_succ_cons, List.map_cons,
          List.sum_cons, List.length_cons, List.getD_cons_succ, ← ih]
        simp only [Nat.add_lt_add_iff_right]
        omega

/-- Indexing from one is indexing from zero shifted. -/
theorem mapIdx_succ_pair {α : Type} (l : List α) :
    (l.mapIdx fun i a => (i + 1, a)) = (l.mapIdx fun i a => (i, a)).map fun ia => (ia.1 + 1, ia.2) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp

/-- The index of the first entry of a list with a property, from the enumerated list. -/
theorem findIdx_eq_filter {α : Type} (p : α → Bool) : ∀ l : List α,
    l.findIdx p = ((((l.mapIdx fun i a => (i, a)).filter fun ia => p ia.2).map Prod.fst) ++ [l.length]).getD 0 0
  | [] => rfl
  | a :: l => by
      have ih := findIdx_eq_filter p l
      simp only [List.findIdx_cons, List.mapIdx_cons, List.filter_cons, List.length_cons]
      cases hp : p a
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ih, mapIdx_succ_pair, List.filter_map, List.map_map]
        simp only [Function.comp_def]
        generalize ((l.mapIdx fun i a => (i, a)).filter fun ia => p ia.2) = L
        cases L <;> simp
      · simp

/-- The input of the block program. -/
abbrev BIn := ℕ × List (ℕ × ℕ × Bool)

/-- The bit encoding of the input of the block program. -/
abbrev bInB : BitEncoding BIn := prodBitEncoding NB (listBitEncoding SlB)

/-- **The place of a number among the numbers of blocks** as a program, input `(c, bs)`. -/
def blockIdxProgram : Program BIn ℕ bInB NB :=
  let I := bInB
  let c : Program _ ℕ I NB := projectFirst _ _
  let bs : Program _ (List (ℕ × ℕ × Bool)) I (listBitEncoding SlB) := projectSecond _ _
  let E := prodBitEncoding (prodBitEncoding NB SlB) I
  let bl : Program _ (ℕ × ℕ × Bool) E SlB := (projectSecond NB SlB).comp (entProgram _)
  let st : Program _ ℕ E NB := (projectFirst NB _).comp bl
  let ln : Program _ ℕ E NB := (projectFirst NB BB).comp ((projectSecond NB _).comp bl)
  let hit : Program _ Bool E BB := andP (leP st (inProgram c)) (ltP (inProgram c) (addP st ln))
  let idx : Program _ ℕ I NB :=
    getDP (natProgram 0) (appP (mapWithProgram (filterWithProgram (enumProgram bs) hit) ((projectFirst NB SlB).comp (entProgram _)))
      (singleProgram (lengthProgram bs))) 0
  let b : Program _ (ℕ × ℕ × Bool) I SlB := getDP idx bs (0, 0, true)
  let bst : Program _ ℕ I NB := (projectFirst NB _).comp b
  let bln : Program _ ℕ I NB := (projectFirst NB BB).comp ((projectSecond NB _).comp b)
  let bfw : Program _ Bool I BB := (projectSecond NB BB).comp ((projectSecond NB _).comp b)
  addP (sumNP (mapWithProgram (takeP idx bs) ((projectFirst NB BB).comp ((projectSecond NB _).comp (entProgram _)))))
    (ifProgram (ltP idx (lengthProgram bs)) (ifProgram bfw (subP c bst) (subP (subP (addP bst bln) (natProgram 1)) c)) (natProgram 0))

/-- Running the program `blockIdxProgram` on `(c, bs)` returns `blockIdx bs c`. -/
@[simp] theorem blockIdxProgram_run (c : ℕ) (bs : List (ℕ × ℕ × Bool)) :
    blockIdxProgram.run (c, bs) = blockIdx bs c := by
  rw [← blockIdxF_eq]
  simp only [blockIdxProgram, addP_run, sumNP_run, mapWithProgram_run, takeP_run, getDP_run, natProgram_run, filterWithProgram_run,
    enumProgram_run, Program.comp_run, projectFirst_run, projectSecond_run, entProgram_run, inProgram_run, lengthProgram_run, ifProgram_run,
    CompileProg.leP_run, CompileProg.ltP_run, andP_run, subP_run, appP_run, singleProgram_run, decide_eq_true_eq]
  unfold blockIdxF
  rw [findIdx_eq_filter]
  simp only [Bool.decide_and]
  rfl

/-! ## The first place of the target on the strand and the first letter of the strand -/

/-- **The first place of the target on the strand of the letter**, as a program. -/
def portIndexProgram : Program KIn (Option ℕ) KInB (optionBitEncoding NB) :=
  optMapProgram (firstMarkedProgram.comp ((marksProgram piecesP listOneP).fanout tcbProgram)) tcbProgram blockIdxProgram 0 0

/-- The strand marks of a position form a well-formed band system. -/
theorem strandMarks_wf {p : MacroState} {x : ℕ × ℕ} (hr : (addrRecipe p x.1).CircleTyped p.1.1 listOne tsrc)
    (hx : x ∈ Expr.positions p.1.1 (addrRecipe p x.1)) : (Expr.strandMarks p.1.1 TP (addrRecipe p x.1) x).WF :=
  (System.markOne_spec (Expr.endBands_noRail TP hr).1
    (Expr.stateCoord_noRail_lt TP hr (s := ((x, false), true)) hx)).1

/-- Running the port index program finds the port index of the strand. -/
theorem portIndexProgram_run_find (hP : ∀ l n m, piecesP.run (l, (n, m)) = TP.pieces l n m)
    (hL : ∀ l, listOneP.run l = listOne l) {p : MacroState} {x : ℕ × ℕ}
    (hr : (addrRecipe p x.1).CircleTyped p.1.1 listOne tsrc) (hx : x ∈ Expr.positions p.1.1 (addrRecipe p x.1)) :
    (portIndexProgram piecesP listOneP).run (p, x) =
      ((Expr.strandMarks p.1.1 TP (addrRecipe p x.1) x).firstHit
        (blockCoords (Expr.tgtCoordBlocks p.1.1 (addrRecipe p x.1)))).map
          (blockIdx (Expr.tgtCoordBlocks p.1.1 (addrRecipe p x.1))) := by
  simp only [portIndexProgram, optMapProgram_run, Program.comp_run, Program.fanout_run, tcbProgram_run, blockIdxProgram_run]
  rw [marksProgram_run piecesP listOneP TP hP hL hx, firstMarkedProgram_run (strandMarks_wf TP hr hx)]
  rfl

/-- **The first of two optional numbers** as a program. -/
def optMinProgram {I : Type} {eI : BitEncoding I} (a b : Program I (Option ℕ) eI (optionBitEncoding NB)) :
    Program I (Option ℕ) eI (optionBitEncoding NB) :=
  let E1 := prodBitEncoding NB eI
  let E2 := prodBitEncoding NB E1
  let inner : Program _ (Option ℕ) E2 (optionBitEncoding NB) :=
    (optionSome NB).comp (ifProgram (leP (entProgram NB) (inProgram (entProgram NB))) (entProgram NB) (inProgram (entProgram NB)))
  optCase a 0 (optCase (inProgram b) 0 (inner) ((optionSome NB).comp (entProgram NB))) b

/-- Running the program `optMinProgram a b` on `i` returns `optMin (a.run i) (b.run i)`. -/
@[simp] theorem optMinProgram_run {I : Type} {eI : BitEncoding I} (a b : Program I (Option ℕ) eI (optionBitEncoding NB))
    (i : I) : (optMinProgram a b).run i = optMin (a.run i) (b.run i) := by
  unfold optMinProgram
  rw [optCase_run]
  cases ha : a.run i with
  | none => rfl
  | some a' =>
      simp only
      rw [optCase_run]
      simp only [inProgram_run]
      cases hb : b.run i with
      | none => simp [optMin, entProgram_run]
      | some b' =>
          simp only [Program.comp_run, optionSome_run, ifProgram_run, CompileProg.leP_run, entProgram_run, inProgram_run]
          simp only [optMin, Option.some.injEq]
          by_cases h : b' ≤ a'
          · simp [h]
          · simp [h, Nat.min_eq_left (by omega : a' ≤ b')]

/-- **The first letter of the strand of the letter**, as a program. -/
def strandRepProgram : Program KIn (ℕ × ℕ) KInB (prodBitEncoding NB NB) :=
  let n : Program KIn ℕ KInB NB := cNret ctxP
  let blk (st : Program KIn ℕ KInB NB) : Program KIn (List (ℕ × ℕ × Bool)) KInB (listBitEncoding SlB) :=
    singleProgram (st.fanout (n.fanout (constant _ BB true)))
  let a := firstMarkedProgram.comp ((marksProgram piecesP listOneP).fanout (blk (natProgram 0)))
  let b := firstMarkedProgram.comp ((marksProgram piecesP listOneP).fanout (blk (natMulProgram (natProgram 2) n)))
  let b' : Program KIn (Option ℕ) KInB (optionBitEncoding NB) :=
    optMapProgram b (natMulProgram (natProgram 2) n) (subP (projectFirst NB NB) (projectSecond NB NB)) 0 0
  let y : Program KIn (Option (ℕ × ℕ)) KInB (optionBitEncoding (prodBitEncoding NB NB)) :=
    optMapProgram (optMinProgram a b') ctxP retainedAtCProgram 0 (0, 0)
  optCase y (0, 0) (entProgram _) (projectSecond _ _)

/-- The coordinates of one forward block are its range. -/
theorem blockCoords_single (s n : ℕ) : blockCoords [(s, n, true)] = List.range' s n := by
  simp [blockCoords]

/-- Running the strand representative program finds the representative of the strand. -/
theorem strandRepProgram_run_find (hP : ∀ l n m, piecesP.run (l, (n, m)) = TP.pieces l n m)
    (hL : ∀ l, listOneP.run l = listOne l) {p : MacroState} {x : ℕ × ℕ}
    (hr : (addrRecipe p x.1).CircleTyped p.1.1 listOne tsrc) (hx : x ∈ Expr.positions p.1.1 (addrRecipe p x.1)) :
    (strandRepProgram piecesP listOneP).run (p, x) =
      ((optMin ((Expr.strandMarks p.1.1 TP (addrRecipe p x.1) x).firstHit
          (List.range' 0 (Expr.positions p.1.1 (addrRecipe p x.1)).length))
        (((Expr.strandMarks p.1.1 TP (addrRecipe p x.1) x).firstHit
          (List.range' (2 * (Expr.positions p.1.1 (addrRecipe p x.1)).length)
            (Expr.positions p.1.1 (addrRecipe p x.1)).length)).map
              (· - 2 * (Expr.positions p.1.1 (addrRecipe p x.1)).length))).map
        (Expr.retainedAt p.1.1 (fun _ => false) (addrRecipe p x.1))).getD x := by
  simp only [strandRepProgram, optCase_run, optMapProgram_run, optMinProgram_run, Program.comp_run, Program.fanout_run,
    singleProgram_run, natProgram_run, natMulProgram_run, cNret_run, ctxP_run, constant_run, subP_run, projectFirst_run,
    projectSecond_run, retainedAtCProgram_run]
  rw [marksProgram_run piecesP listOneP TP hP hL hx, firstMarkedProgram_run (strandMarks_wf TP hr hx),
    firstMarkedProgram_run (strandMarks_wf TP hr hx), blockCoords_single, blockCoords_single, ctx_nret_noRail]
  have e : (fun a => JoinProg.retainedAtC (ctxOf (fun _ => false) p.1.1 (addrRecipe p x.1)) a) =
      Expr.retainedAt p.1.1 (fun _ => false) (addrRecipe p x.1) :=
    funext fun a => JoinProg.retainedAtC_eq (fun _ => rfl) _ a
  rw [e]
  unfold System.firstHit
  split
  · next a ha => rw [ha, entProgram_run]; rfl
  · next ha => rw [ha]; rfl

end StrandProg

end SymPlGH.Record.Direct
