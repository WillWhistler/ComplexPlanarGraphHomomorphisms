module

public import SymPlGH.Even.Direct.OrbitKeysProgExt
public import SymPlGH.Even.Direct.OrbitKeysProgCut

/-!
# The nodes of an owner as one program

See Lemma 14.34.

The nodes, the intervals of copies and the roots an owner writes after `n` nodes and `R` copies (`ownerNodesD`), as
one program of the state, the recipe, the start of its port places, the two numbers and a unary bound of the
identifiers (`ownerDeltaProgram`): the cuts of its circles, the cut band system of the recipe with its target bent back
(read by a given program of the cut band systems), the reduction by run steps, the parities of the codes, the lengths
of the word before the records, the fold of the records, and the roots of the recipe words (`ownerDeltaProgram_run`); with
the program of the cut band systems `ownerCutSysProgram` (`ownerKeysProgram`, `ownerKeysProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.OrbitKeys

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct
open SymPlGH.Algorithm.Bands SymPlGH.Record.Direct.KeyRuns
open SymPlGH.Record.Direct.CompileProg (NB BB LNB WPB cutsB UB sysB crecBits fnNodeBits runRecordsFProgram
  runRecordsFProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run lengthProgram
  lengthProgram_run enumProgram enumProgram_run zipP zipP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (addP addP_run appP appP_run)
open SymPlGH.Record.Direct.JoinProg (PieceB)

/-! ## The roots -/

/-- **The roots of the recipe words written after `n` nodes**, in closed form. -/
theorem foldl_rootStepD_eq (n L root : ℕ) : ∀ (bl : List (ℕ × ℕ × ℕ)) (acc : List KNode × List (ℕ × ℕ)),
    bl.foldl (rootStepD n L root) acc = (acc.1 ++ bl.map (fun b => KNode.sub root (L + b.2.1) b.2.2),
      acc.2 ++ bl.mapIdx (fun t b => (b.1, n + acc.1.length + t)))
  | [], acc => by simp
  | b :: bl, acc => by
      rw [List.foldl_cons, foldl_rootStepD_eq n L root bl]
      simp only [rootStepD, List.length_append, List.length_singleton, List.map_cons, List.append_assoc,
        List.singleton_append, List.mapIdx_cons, Nat.add_zero, Prod.mk.injEq, true_and]
      congr 2
      congr 1
      funext t b'
      congr 1
      omega

/-! ## The program of an owner -/

/-- The encoding of the input of the program of an owner: `((((state, recipe), port start), (n, R)), bound)`. -/
abbrev ownerInB : BitEncoding ((((MacroState × SymPlGH.Record.Direct.Expr) × ℕ) × (ℕ × ℕ)) × List Unit) :=
  prodBitEncoding (prodBitEncoding (prodBitEncoding (prodBitEncoding macroStateBits exprBits) NB) prB) UB

/-- The encoding of the nodes, the intervals of copies and the roots of an owner. -/
abbrev ownerOutB : BitEncoding (List KNode × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ)) :=
  prodBitEncoding kNsB (prodBitEncoding RepsB (listBitEncoding prB))

section Owner

variable {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {I : OrbitIds listOne tsrc noRail}
  (O : OrbitIdPrograms I)
  (cutP : Program ((WordProgram × SymPlGH.Record.Direct.Expr) × List (ℕ × ℕ)) (System Bool)
    (prodBitEncoding wRB cutsB) sysB)

/-- **The nodes of an owner after `n` nodes and `R` copies**, as a program (`ownerNodesD`), from a program of the cut
band systems. -/
def ownerDeltaProgram : Program ((((MacroState × SymPlGH.Record.Direct.Expr) × ℕ) × (ℕ × ℕ)) × List Unit)
    (List KNode × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ)) ownerInB ownerOutB :=
  let I0 := ownerInB
  let prn : Program _ (((MacroState × SymPlGH.Record.Direct.Expr) × ℕ) × (ℕ × ℕ)) I0 _ := projectFirst _ _
  let D : Program _ (List Unit) I0 UB := projectSecond _ _
  let pr : Program _ ((MacroState × SymPlGH.Record.Direct.Expr) × ℕ) I0 _ := (projectFirst _ _).comp prn
  let nR : Program _ (ℕ × ℕ) I0 prB := (projectSecond _ _).comp prn
  let n : Program _ ℕ I0 NB := (projectFirst NB NB).comp nR
  let R : Program _ ℕ I0 NB := (projectSecond NB NB).comp nR
  let pb : Program _ ℕ I0 NB := (projectSecond _ NB).comp pr
  let p : Program _ MacroState I0 macroStateBits := (projectFirst _ _).comp ((projectFirst _ NB).comp pr)
  let r : Program _ SymPlGH.Record.Direct.Expr I0 exprBits := (projectSecond _ _).comp ((projectFirst _ NB).comp pr)
  let ws : Program _ WordProgram I0 WPB := (projectFirst _ _).comp ((projectFirst _ _).comp p)
  let wr : Program _ (WordProgram × SymPlGH.Record.Direct.Expr) I0 wRB := ws.fanout r
  let cuts : Program _ (List (ℕ × ℕ)) I0 cutsB := (ownerCutsP O).comp (wr.fanout D)
  let S : Program _ (System Bool) I0 sysB :=
    cutP.comp (((extWordsProgram.comp wr).fanout (extRecipeProgram.comp wr)).fanout cuts)
  let red := (runRecordsFProgram BB).comp S
  let fp : Program _ (List (FnNode Bool)) I0 (listBitEncoding (fnNodeBits BB)) :=
    (projectSecond _ _).comp ((projectFirst _ _).comp red)
  let rs : Program _ (List (CRecord ℕ)) I0 (listBitEncoding crecBits) := (projectSecond _ _).comp red
  let lens : Program _ (List ℕ) I0 LNB := (projectSecond NB LNB).comp (lensP.comp ((natProgram 0).fanout rs))
  let ents : Program _ (List (CRecord ℕ × ℕ)) I0 (listBitEncoding fEntB) := zipP 0 rs lens
  let blocks : Program _ (List (ℕ × ℕ × ℕ)) I0 RepsB := blocksP.comp wr
  let L : Program _ ℕ I0 NB := tgtLenProgram.comp wr
  let prm : Program _ Prm I0 prmB := ((n.fanout R).fanout (pb.fanout L)).fanout (blocks.fanout (fpBitsProgram.comp fp))
  let e0 := pairEmptyProgram n (constant I0 kNsB [])
  let st0 : Program _ ESt I0 eStB := (nodesP e0).fanout ((constant I0 RepsB []).fanout (pairP e0))
  let fin : Program _ ESt I0 eStB := (projectSecond prmB eStB).comp (recFoldProgram.comp ((prm.fanout st0).fanout ents))
  let d : Program _ (List KNode) I0 kNsB := (projectFirst _ _).comp fin
  let reps : Program _ (List (ℕ × ℕ × ℕ)) I0 RepsB := (projectFirst _ _).comp ((projectSecond _ _).comp fin)
  let q : Program _ (ℕ × ℕ) I0 prB := (projectSecond _ _).comp ((projectSecond _ _).comp fin)
  let E := prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB NB)) I0
  let b21 : Program _ ℕ E NB := (projectFirst NB NB).comp ((projectSecond NB _).comp (entProgram _))
  let b22 : Program _ ℕ E NB := (projectSecond NB NB).comp ((projectSecond NB _).comp (entProgram _))
  let roots : Program _ (List KNode) I0 kNsB := mapWithProgram blocks (subKP (inProgram (fstP q)) (addP (inProgram L) b21) b22)
  let E2 := prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB NB))) I0
  let t : Program _ ℕ E2 NB := (projectFirst NB _).comp (entProgram _)
  let tb1 : Program _ ℕ E2 NB := (projectFirst NB _).comp ((projectSecond NB _).comp (entProgram _))
  let rootPairs : Program _ (List (ℕ × ℕ)) I0 (listBitEncoding prB) :=
    mapWithProgram (enumProgram blocks) (tb1.fanout (addP (addP (inProgram n) (inProgram (lengthProgram d))) t))
  (appP d roots).fanout (reps.fanout rootPairs)

/-- **The program writes the nodes of an owner** (`ownerNodesD`), when the program of the cut band systems reads
them on recipes typed for their circles, the recipe reads words of the program and is typed for its circles, and
the unary bound covers its identifiers. -/
theorem ownerDeltaProgram_run (TP : TablePieces listOne tsrc)
    (hcut : ∀ (W : WordProgram) (R' : SymPlGH.Record.Direct.Expr) (cuts : List (ℕ × ℕ)),
      R'.CircleTyped W listOne tsrc → cuts.Nodup → (∀ c ∈ cuts, c ∈ Expr.positions W R') →
        cutP.run ((W, R'), cuts) = cutSys W TP R' cuts)
    (p : MacroState) (r : SymPlGH.Record.Direct.Expr) (pb n R : ℕ) (D : List Unit) (hA : AddrsIn p.1.1 r)
    (hr : r.CircleTyped p.1.1 listOne tsrc) (hD : I.count p.1.1 r ≤ D.length) :
    (ownerDeltaProgram O cutP).run ((((p, r), pb), (n, R)), D) = ownerNodesD n R listOne tsrc TP p pb r := by
  have hnd := hr.nodup
  have hc := cutsOK_circleCutsOf (ws := p.1.1) (listOne := listOne) (tsrc := tsrc) hnd
  have hcnd : (ownerCuts listOne tsrc p.1.1 r).Nodup := (Expr.nodup_capLetters p.1.1 noRail hnd).filter _
  have hpos : ∀ c ∈ ownerCuts listOne tsrc p.1.1 r, c ∈ Expr.positions (extWords p.1.1 r) (extRecipe p.1.1 r) :=
    fun c hcm => mem_positions_ext hA (hc.pos c hcm)
  have hS : cutP.run ((extWords p.1.1 r, extRecipe p.1.1 r), ownerCuts listOne tsrc p.1.1 r) =
      ownerSys listOne tsrc TP p.1.1 r := hcut _ _ _ (circleTyped_extRecipe hA hr) hcnd hpos
  have hWF : (ownerSys listOne tsrc TP p.1.1 r).WF :=
    (cutSys_spec TP (circleTyped_extRecipe hA hr) _ hcnd hpos).1
  obtain ⟨h1, h2⟩ := runRecordsFProgram_run BB hWF
  have hcuts := ownerCutsP_run O p.1.1 r D hr hD
  unfold ownerNodesD
  simp only [ownerDeltaProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, hcuts,
    extWordsProgram_run, extRecipeProgram_run, hS, h1, h2, lensP_run, zipP_run, natProgram_run, blocksP_run, tgtLenProgram_run,
    recFoldProgram_run, pairEmptyProgram_run, constant_run, nodesP_run, pairP_run, appP_run, mapWithProgram_run, enumProgram_run,
    subKP_run, inProgram_run, fstP_run, addP_run, entProgram_run, lengthProgram_run]
  rw [bitOf_fpBitsP, foldl_recStepD_E, foldl_rootStepD_eq, map_enum_mapIdx]
  simp only [List.nil_append]

end Owner

section OwnerCut

variable (piecesP : Program (ℕ × (ℕ × ℕ)) (List Piece) (prodBitEncoding NB (prodBitEncoding NB NB))
    (listBitEncoding PieceB)) (listOneP : Program ℕ Bool NB BB)
  {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {I : OrbitIds listOne tsrc noRail} (O : OrbitIdPrograms I)

/-- **The nodes of an owner after `n` nodes and `R` copies**, as a program, with the pieces of the tables and the
first letters of the lists read by programs. -/
def ownerKeysProgram : Program ((((MacroState × SymPlGH.Record.Direct.Expr) × ℕ) × (ℕ × ℕ)) × List Unit)
    (List KNode × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ)) ownerInB ownerOutB :=
  ownerDeltaProgram O (ownerCutSysProgram piecesP listOneP)

/-- **The program writes the nodes of an owner** (`ownerNodesD`), when `piecesP` reads the pieces of the tables and
`listOneP` the first letters of the lists, the recipe reads words of the program and is typed for its circles, and the
unary bound covers its identifiers. -/
theorem ownerKeysProgram_run (TP : TablePieces listOne tsrc) (hP : ∀ l n m, piecesP.run (l, (n, m)) = TP.pieces l n m)
    (hL : ∀ l, listOneP.run l = listOne l) (p : MacroState) (r : SymPlGH.Record.Direct.Expr) (pb n R : ℕ)
    (D : List Unit) (hA : AddrsIn p.1.1 r) (hr : r.CircleTyped p.1.1 listOne tsrc) (hD : I.count p.1.1 r ≤ D.length) :
    (ownerKeysProgram piecesP listOneP O).run ((((p, r), pb), (n, R)), D) = ownerNodesD n R listOne tsrc TP p pb r :=
  ownerDeltaProgram_run O (ownerCutSysProgram piecesP listOneP) TP
    (fun _ _ _ hR hnd hpos => ownerCutSysProgram_run piecesP listOneP TP hP hL hR hnd hpos) p r pb n R D hA hr hD

end OwnerCut

end SymPlGH.Record.Direct.OrbitKeys
