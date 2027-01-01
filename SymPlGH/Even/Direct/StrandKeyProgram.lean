module

public import SymPlGH.Even.Direct.StrandRoute
public import SymPlGH.Even.Direct.StrandNodeKey
public import SymPlGH.Even.Direct.StrandCopyProgram
public import SymPlGH.Even.Direct.OccAtProgram

/-!
# The key of a letter of an owner recipe as a program

Lemma 14.34 (the decorated word program has polynomial size and is computed in polynomial time;
each segment references a ribbon interval forward or in reversed dual order, or starts a fresh letter) and
Lemma 14.37
(no word is expanded). The key of a letter of an owner recipe (`letterKey`) is computed by one program
(`letterKeyProgram`): on a strand meeting the target, the letter node of the first place of the target it meets, the
leaf occurrence at that place on the ribbon of its port in the replay of the starts (`nodeP`, `nodeP_run`), with the
direction of the letter as its orientation; on a strand meeting no place of the target, the copy of the first letter of
the strand, its address and its orientation found by one descent of the word program (`copyP`), read in the orientation
of the letter against that first letter (`letterKeyProgram_run_search`, `letterKeyProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Algorithm.Bands

/-- **The leaf occurrences of a ribbon in the replay of the starts** are as many as its letters, when the replay of
the starts reproduces the ribbons. -/
theorem length_occs_labelTable {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {p : MacroState}
    (hF : SegFacts listOne tsrc p) {e : ℕ} (he : e ∈ p.1.2.1.map Prod.fst) :
    ((labelTable p).1.occs (tableAddr' (labelTable p).2 e)).length = (macroWord p.1 e).length := by
  rw [DecoProgram.length_occs, ← CutGraph.length_replayWord hF he, CutGraph.replayWord_eq_table, List.length_map]

namespace StrandProg

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB PB RB TSB occB ifProgram ifProgram_run optCase optCase_run tableAddrProgram
  tableAddrProgram_run occAtProgram occAtProgram_run)
open SymPlGH.Record.Direct.CoreProg (entProgram entProgram_run inProgram inProgram_run)

section Generic

variable {I : Type} {eI : BitEncoding I}

/-- **The letter node of a place `k` of the target of a node** with ports `ports`, from the context of the starts: the
leaf occurrence at the end of the place on the ribbon of its port in the replay of the starts. -/
def nodeP (sc : Program I CutGraph.SCtx eI CutGraph.sCtxB) (ports : Program I (List (ℕ × Bool)) eI RB)
    (k : Program I ℕ eI NB) : Program I ℕ eI NB :=
  let res : Program I ((ℕ × ℕ) × Bool) eI CutGraph.EndB := portEndP sc ports k
  let e : Program I ℕ eI NB := (projectFirst NB NB).comp ((projectFirst _ BB).comp res)
  let j : Program I ℕ eI NB := (projectSecond NB NB).comp ((projectFirst _ BB).comp res)
  let ts : Program I TableState eI TSB := (projectFirst _ _).comp sc
  (projectFirst NB BB).comp ((optionGetD occB (0, false)).comp (occAtProgram.comp (((projectFirst _ _).comp ts).fanout
    ((tableAddrProgram.comp (e.fanout ((projectSecond _ _).comp ts))).fanout j))))

/-- Running the node program returns the node of the port at the coordinate. -/
theorem nodeP_run (sc : Program I CutGraph.SCtx eI CutGraph.sCtxB) (ports : Program I (List (ℕ × Bool)) eI RB)
    (k : Program I ℕ eI NB) (i : I) {p : MacroState} {v : MacroVertex} (hsc : sc.run i = CutGraph.sCtxOf p)
    (hports : ports.run i = v.2) (hk : k.run i < (v.2.map (CutGraph.portLen p)).sum) :
    (nodeP sc ports k).run i = nodeOf p v (k.run i) := by
  simp only [nodeP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, tableAddrProgram_run,
    optionGetD_run, occAtProgram_run, hsc, CutGraph.sCtxOf]
  rw [portEndP_run sc ports k i hsc hports hk]
  unfold nodeOf
  rw [List.getD_eq_getElem?_getD]
  cases (portPos (CutGraph.portLen p) v.2 (k.run i)).1.2 <;> rfl

/-- **A key from a copy**: its address, its orientation kept when `t` and turned otherwise, and the direction `d`. -/
def keyOfProgram (occ : Program I (ℕ × Bool) eI (prodBitEncoding NB BB)) (t d : Program I Bool eI BB) :
    Program I (ℕ × Bool × Bool) eI (prodBitEncoding NB (prodBitEncoding BB BB)) :=
  ((projectFirst NB BB).comp occ).fanout
    ((ifProgram t ((projectSecond NB BB).comp occ) (CompileProg.notP ((projectSecond NB BB).comp occ))).fanout d)

/-- Running the program `keyOfProgram occ t d` on `i` returns `((occ.run i).1, if t.run i then (occ.run
i).2 else !(occ.run i).2, d.run i)`. -/
@[simp] theorem keyOfProgram_run (occ : Program I (ℕ × Bool) eI (prodBitEncoding NB BB)) (t d : Program I Bool eI BB)
    (i : I) : (keyOfProgram occ t d).run i = ((occ.run i).1, if t.run i then (occ.run i).2 else !(occ.run i).2, d.run i) := by
  simp only [keyOfProgram, Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run, ifProgram_run,
    CompileProg.notP_run]

/-- **The copy of a letter**, its address and its orientation, from a state and the letter. -/
def copyP (st : Program I MacroState eI macroStateBits) (y : Program I (ℕ × ℕ) eI (prodBitEncoding NB NB)) :
    Program I (ℕ × Bool) eI (prodBitEncoding NB BB) :=
  (CutGraph.virtAddrProgram.comp (st.fanout y)).fanout (CutGraph.copyOrientProgram.comp (st.fanout y))

/-- Running the copy program returns the virtual address and copy orientation. -/
@[simp] theorem copyP_run (st : Program I MacroState eI macroStateBits)
    (y : Program I (ℕ × ℕ) eI (prodBitEncoding NB NB)) (i : I) :
    (copyP st y).run i =
      (CutGraph.virtAddrProgram.run (st.run i, y.run i), CutGraph.copyOrientProgram.run (st.run i, y.run i)) := by
  simp only [copyP, Program.fanout_run, Program.comp_run]

end Generic

/-- An orientation kept when two directions agree and turned otherwise. -/
theorem ite_ite_beq (a b o : Bool) : (if (if a then b else !b) = true then o else !o) = if a = b then o else !o := by
  cases a <;> cases b <;> rfl

section Branches

variable (piecesP : Program (ℕ × (ℕ × ℕ)) (List Piece) (prodBitEncoding NB (prodBitEncoding NB NB))
  (listBitEncoding JoinProg.PieceB)) (listOneP : Program ℕ Bool NB BB) (argP : Program ℕ Bool NB BB)

/-- **The key on a strand meeting the target**, input `(c, (p, x))`. -/
def portKeyBr : Program (ℕ × KIn) (ℕ × Bool × Bool) JB (prodBitEncoding NB (prodBitEncoding BB BB)) :=
  (nodeP (inProgram sctxProgram) (inProgram ((projectSecond _ RB).comp vertProgram)) kP).fanout
    ((portDirBr piecesP listOneP).fanout (portDirBr piecesP listOneP))

/-- **The key on a strand meeting no place of the target**, input `(c, (p, x))` with `c` the first marked end
without a partner. -/
def pathKeyBr : Program (ℕ × KIn) (ℕ × Bool × Bool) JB (prodBitEncoding NB (prodBitEncoding BB BB)) :=
  let y : Program (ℕ × KIn) (ℕ × ℕ) JB (prodBitEncoding NB NB) := inProgram (strandRepProgram piecesP listOneP)
  let dx := pathDirBr piecesP listOneP argP
  let dy := pathCrossBr piecesP listOneP argP y
  keyOfProgram (copyP (inProgram (projectFirst _ _)) y) (ifProgram dx dy (CompileProg.notP dy)) dx

/-- **The key on a circle.** -/
def circKeyBr : Program KIn (ℕ × Bool × Bool) KInB (prodBitEncoding NB (prodBitEncoding BB BB)) :=
  keyOfProgram (copyP (projectFirst _ _) (strandRepProgram piecesP listOneP)) (circDirBr piecesP listOneP)
    (circDirBr piecesP listOneP)

end Branches

/-- **The key of a letter of an owner recipe** (Lemma 14.34) as a program, input `(state, letter)`. -/
def letterKeyProgram (listOneP : Program ℕ Bool NB BB)
    (piecesP : Program (ℕ × (ℕ × ℕ)) (List Piece) (prodBitEncoding NB (prodBitEncoding NB NB))
      (listBitEncoding JoinProg.PieceB)) (argP : Program ℕ Bool NB BB) :
    Program (MacroState × (ℕ × ℕ)) (ℕ × Bool × Bool) (prodBitEncoding macroStateBits (prodBitEncoding NB NB))
      (prodBitEncoding NB (prodBitEncoding BB BB)) :=
  optCase (hitProgram piecesP listOneP) 0 (portKeyBr piecesP listOneP)
    (optCase (h1P piecesP listOneP) 0 (pathKeyBr piecesP listOneP argP) (circKeyBr piecesP listOneP))

section Runs

variable (piecesP : Program (ℕ × (ℕ × ℕ)) (List Piece) (prodBitEncoding NB (prodBitEncoding NB NB))
  (listBitEncoding JoinProg.PieceB)) (listOneP : Program ℕ Bool NB BB) (argP : Program ℕ Bool NB BB)
  {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} (TP : TablePieces listOne tsrc)
  (hP : ∀ l n m, piecesP.run (l, (n, m)) = TP.pieces l n m) (hL : ∀ l, listOneP.run l = listOne l)
  {p : MacroState} {x : ℕ × ℕ} (hr : (addrRecipe p x.1).CircleTyped p.1.1 listOne tsrc)
  (hx : x ∈ Expr.positions p.1.1 (addrRecipe p x.1))

include hP hL hr hx

/-- **The key of a letter by the program is the key by the searches.** -/
theorem letterKeyProgram_run_search (hsum : (Expr.tgtEnds p.1.1 (addrRecipe p x.1)).length =
      ((addrVertex p x.1).2.map (CutGraph.portLen p)).sum) :
    (letterKeyProgram listOneP piecesP argP).run (p, x) =
      Expr.searchKey TP p.1.1 (addrRecipe p x.1) (pdOf p (addrVertex p x.1)) (nodeOf p (addrVertex p x.1))
        (fun y => (CutGraph.virtAddrProgram.run (p, y), CutGraph.copyOrientProgram.run (p, y)))
        (Expr.prefB p.1.1 argP.run (addrRecipe p x.1)) x := by
  unfold letterKeyProgram Expr.searchKey
  rw [optCase_run, hitProgram_run piecesP listOneP TP hP hL hr hx]
  cases hk : (Expr.strandMarks p.1.1 TP (addrRecipe p x.1) x).firstHit
      (blockCoords (Expr.tgtCoordBlocks p.1.1 (addrRecipe p x.1))) with
  | some c =>
      simp only [Option.map_some]
      unfold portKeyBr
      rw [Program.fanout_run, Program.fanout_run, portDirBr_run piecesP listOneP TP hP hL hr hx c hsum hk,
        nodeP_run (inProgram sctxProgram) (inProgram ((projectSecond _ RB).comp vertProgram)) kP (c, (p, x)) (p := p) (v := addrVertex p x.1)
          (by simp) (by simp) (by simpa using hit_lt TP hr hx c hsum hk), tgtEndProgram_run, kP_run]
  | none =>
      simp only [Option.map_none]
      rw [optCase_run, h1Program_run piecesP listOneP TP hP hL hr hx]
      cases hh : (Expr.strandMarks p.1.1 TP (addrRecipe p x.1) x).firstHit
          (Expr.freeCoords p.1.1 TP (addrRecipe p x.1)) with
      | none =>
          simp only
          unfold circKeyBr
          rw [keyOfProgram_run, copyP_run, circDirBr_run piecesP listOneP TP hP hL hr hx, projectFirst_run,
            strandRepProgram_run_find piecesP listOneP TP hP hL hr hx]
      | some h1 =>
          simp only
          unfold pathKeyBr
          simp only
          rw [keyOfProgram_run, copyP_run, ifProgram_run, CompileProg.notP_run,
            pathDirBr_run piecesP listOneP argP TP hP hL hr hx h1 hh,
            pathCrossBr_run piecesP listOneP argP TP hP hL hr hx _ h1 hh (by
              rw [inProgram_run, strandRepProgram_run_find piecesP listOneP TP hP hL hr hx]
              exact rep_mem TP hr hx),
            inProgram_run, inProgram_run, projectFirst_run, strandRepProgram_run_find piecesP listOneP TP hP hL hr hx,
            ite_ite_beq]

end Runs

/-- **The key of a letter of an owner recipe** (Lemma 14.34), by the program, the transports read off `argP`. -/
theorem letterKeyProgram_run (listOneP : Program ℕ Bool NB BB)
    (piecesP : Program (ℕ × (ℕ × ℕ)) (List Piece) (prodBitEncoding NB (prodBitEncoding NB NB))
      (listBitEncoding JoinProg.PieceB)) (argP : Program ℕ Bool NB BB) {listOne : ℕ → Bool}
    {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} (TP : TablePieces listOne tsrc) (hL : ∀ l, listOneP.run l = listOne l)
    (hP : ∀ l n m, piecesP.run (l, (n, m)) = TP.pieces l n m)
    (hA : ∀ l, argP.run l = true ↔ listOne l = true ∧ ∀ n m j, tsrc l n m j = if j = 0 then none else some (j - 1))
    {p : MacroState} (hF : SegFacts listOne tsrc p) {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : Expr}
    (hr : v.1 = .inr r) (hct : r.CircleTyped p.1.1 listOne tsrc) {x : ℕ × ℕ}
    (hx : x ∈ r.addresses.flatMap (Expr.posWord p.1.1)) :
    (letterKeyProgram listOneP piecesP argP).run (p, x) = letterKey listOne tsrc p v r x := by
  have hw := (mem_addresses_of_mem hx).1
  have ha := addrRecipe_eq hF.nodup hv hr hw
  have hav := addrVertex_eq hF.nodup hv hr hw
  have hct' : (addrRecipe p x.1).CircleTyped p.1.1 listOne tsrc := by rw [ha]; exact hct
  have hx' : x ∈ Expr.positions p.1.1 (addrRecipe p x.1) := by rw [ha]; exact hx
  have hrib : ∀ q ∈ v.2, q.1 ∈ p.1.2.1.map Prod.fst := fun q hq => hF.wf.ports v hv q hq
  have hocc : ∀ q ∈ v.2,
      ((labelTable p).1.occs (tableAddr' (labelTable p).2 q.1)).length = CutGraph.portLen p q :=
    fun q hq => length_occs_labelTable hF (hrib q hq)
  have hsum := tgtEnds_length_eq hF hv hr
  rw [letterKeyProgram_run_search piecesP listOneP argP TP hP hL hct' hx' (by rw [ha, hav]; exact hsum), ha, hav,
    searchKey_eq TP hF hv hr hct (pd := pdOf p v)
      (fun k hk => pdOf_eq (portLabels_length hF hv) (by rw [length_portLabels_tgt hF hv hr]; exact hk))
      (fun k hk => nodeOf_eq hrib (fun q hq => by rw [occs_ribbon_wrapper p (hrib q hq)]; exact hocc q hq)
        (by rw [← hsum, Expr.tgtEnds, List.length_map]; exact hk))
      (fun y hy => by
        obtain ⟨hyw, hyj⟩ := mem_addresses_of_mem hy
        have hy1 := recipeAddrs_of_owner hv hr hyw
        exact Prod.ext (CutGraph.virtAddrProgram_run p hy1 hyj) (CutGraph.copyOrientProgram_run p hy1 hyj))
      (fun e e' _ _ => Expr.prefB_eq_decide (fun l => hA l) e e') hx]

end StrandProg

end SymPlGH.Record.Direct
