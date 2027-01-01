module

public import SymPlGH.Paper.Section14PlusDiscTextGeometryKeyTable
public import SymPlGH.Paper.Section14PlusDiscTextGeometryKeyMarked
public import SymPlGH.Paper.Section14RecordPlusDecoProgramMain
public import SymPlGH.Paper.Section14PlusDiscTextGeometryKKFits

/-!
# The keys of the wraps of the plane, from a record (Lemma 14.36)

The nodes of the record with their marks (below the content of the plane, `keyMark`) are printed by a program
(`keyElemsP`); the table of the keys is the fold over them with the data programs read from the symbolic table and the
legs (`keyData_marked`), the leaves of the children read by `offAtP`, the counters and the leaves of the maps of the
subtrees of a detached tree read by `keyCntP` and `keyLcP`. The keys of the plane are those of its node at the leaf
zero (`keysPlaneP`); at a closed run they are the keys of the wraps of the plane (`keysPlaneP_run`). The table and
the keys read the pieces `legOf` at the legs of the discs; the leaves of the children, the counters and the leaves of
the maps of the subtrees, and the expansion of the plane read the pieces of the run, printed by `legR`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run natProgram natProgram_run enumProgram enumProgram_run wordLens)
open SymPlGH.Record.Direct.CompileProg (PB)

variable {P : PlusData} {Cat : PlusCatalogue P} (CP : Cat.Programs) {K : RecordKit} (KP : K.PlusPrograms)
  (isWire : Program Letter Bool PB BB)
  (legP : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) (CExpr P.R.signature) LegCtxB compressBits)
  (legR : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) (CExpr P.R.signature) LegCtxB compressBits)
  (legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (hleg : ∀ r i j o a, legP.run ((i, (j, (o, a))), r) = legOf r i j o a)
  {I : Type} {eI : BitEncoding I} (recP : Program I Record eI recordData)
  (W : Program I WordProgram eI programBits) (lens gapP : Program I (List ℕ) eI LNB)
  (legsP : Program I (List (Option (List Item × List Item))) eI LAccB)
  (tp : Program SDiscCtx (List (TokParts P)) sctxBits (LTB P))

/-- **The nodes of the record with their marks**, each with the input. -/
def keyElemsP : Program I (List (KElem I)) eI (listBitEncoding (kelemB eI)) :=
  let ent := entProgram (I := I) (eI := eI) (prodBitEncoding NB enodeBits)
  mapWithProgram (enumProgram (exprsP recP))
    (((memP ((projectFirst NB enodeBits).comp ent) (inProgram (rMarks.comp recP))).fanout ent).fanout
      (inProgram (Program.identity eI)))

theorem keyElemsP_run (x : I) :
    (keyElemsP recP).run x = (keyElems (recP.run x) (keyMark (recP.run x))).map fun y => (y, x) := by
  simp only [keyElemsP, mapWithProgram_run, enumProgram_run, exprsP_run, Program.fanout_run, memP_run,
    Program.comp_run, entProgram_run, inProgram_run, rMarks_run, projectFirst_run, Program.identity_run, keyElems,
    keyMark, List.map_map]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

/-- The leaves of the children, read at depth at most five. -/
abbrev keyOffP : Program (I × (ℕ × List Step)) ℕ (prodBitEncoding eI (prodBitEncoding NB stepsBits)) NB :=
  offAtP CP KP (toTokensP legR) recP (K.arity + 1) 5

/-- The programs of the data of the nodes, the counters and the leaves, read from the record. -/
theorem keyPlaneFits_exists :
    ∃ C e : ℕ, ∀ (K' : RecordKit) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (x : I),
    let mk := keyMark (recP.run x)
    RunInv K' (recP.run x) →
    ((recP.run x).below ((recP.run x).exprs.length + 1) (recP.run x).rootNode).Nodup →
    (lens.run x = wordLens (Cat.plusProgram (recP.run x).program)) →
    (gapP.run x = Record.gapPlan Cat K' (recP.run x)) →
    (Backward (recP.run x).program) →
    (∀ i s t c, (keyCntP CP (toTokensP legR) recP).run ((x, (i, s)), (t, c)) = Record.dCnt Cat K' (recP.run x) i s t c) →
    (∀ i s t c, (keyLcP CP (toTokensP legR) recP).run ((x, (i, s)), (t, c)) = Record.dLc Cat K' (recP.run x) i s t c) →
    (∀ j, j < (recP.run x).exprs.length → mk j = true →
      KData Cat K' leg recP (keyOffP CP KP legR recP) (keyBodyAtP (keyTabInputP recP lens gapP legsP tp))
        (keyTracesAtP CP recP W lens gapP legsP (keyTabInputP recP lens gapP legsP tp)) (keyRotItemsP recP legsP)
        (keyChoiceAtP CP recP W lens legsP (keyTabInputP recP lens gapP legsP tp)) (keyDetSrcP CP KP recP)
        (keyRotMapP CP isWire legP legOf hleg recP legsP) j x ((recP.run x).exprs.getD j (.cup 0))) →
    ∀ k ≤ (recP.run x).exprs.length,
      (listBitEncoding kkB).size ((keyTab Cat K' leg (recP.run x) mk).take k) ≤
        C * ((prodBitEncoding (listBitEncoding kkB) (listBitEncoding (kelemB eI))).size
          ([], (keyElems (recP.run x) mk).map fun y => (y, x)) + 1) ^ e :=
  keyFits_exists Cat CP recP lens (keyOffP CP KP legR recP) gapP
    (keyBodyAtP (keyTabInputP recP lens gapP legsP tp))
    (keyTracesAtP CP recP W lens gapP legsP (keyTabInputP recP lens gapP legsP tp))
    (keyRotItemsP recP legsP)
    (keyChoiceAtP CP recP W lens legsP (keyTabInputP recP lens gapP legsP tp))
    (keyDetSrcP CP KP recP) (keyCntP CP (toTokensP legR) recP) (keyLcP CP (toTokensP legR) recP)
    (keyRotMapP CP isWire legP legOf hleg recP legsP)

/-- The cap of the fold over the nodes. -/
def keyPlaneC : ℕ := (keyPlaneFits_exists CP KP isWire legP legR legOf hleg recP W lens gapP legsP tp).choose

def keyPlaneE : ℕ := (keyPlaneFits_exists CP KP isWire legP legR legOf hleg recP W lens gapP legsP tp).choose_spec.choose

/-- **The keys of the wraps of the plane of a record**, as a program. -/
def keysPlaneP : Program I (List (List Step × OccKey)) eI geomKeysBits :=
  keysP Cat CP recP lens (keyOffP CP KP legR recP) gapP
    (keyBodyAtP (keyTabInputP recP lens gapP legsP tp))
    (keyTracesAtP CP recP W lens gapP legsP (keyTabInputP recP lens gapP legsP tp))
    (keyRotItemsP recP legsP)
    (keyChoiceAtP CP recP W lens legsP (keyTabInputP recP lens gapP legsP tp))
    (keyDetSrcP CP KP recP) (keyCntP CP (toTokensP legR) recP) (keyLcP CP (toTokensP legR) recP)
    (keyRotMapP CP isWire legP legOf hleg recP legsP) (natProgram 0) (rRoot.comp recP) (keyElemsP recP)
    (keyPlaneC CP KP isWire legP legR legOf hleg recP W lens gapP legsP tp)
    (keyPlaneE CP KP isWire legP legR legOf hleg recP W lens gapP legsP tp)

open Classical in
/-- **The keys of the wraps of the plane**: at a closed run with the symbolic table right at every node, where every
state of the fold fits the cap, the program prints the keys of the wraps of the plane at its leaf zero. -/
theorem keysPlaneP_run
    (hwire : ∀ a, isWire.run a = decide (∃ w, a = K.wire w))
    {Good : SDiscCtx → ℕ → ENode → Prop} (ht : discTableCorrect Cat K legOf Good tp)
    (x : I) (hi : RunInv K (recP.run x)) (hs : ExprsTgtShape (recP.run x).exprs)
    (hn : ((recP.run x).below ((recP.run x).exprs.length + 1) (recP.run x).rootNode).Nodup)
    (hw : W.run x = Cat.plusProgram (recP.run x).program)
    (hl : lens.run x = wordLens (Cat.plusProgram (recP.run x).program))
    (hg : gapP.run x = Record.gapPlan Cat K (recP.run x))
    (hL : ∀ a, (legsP.run x).getD a none = (recP.run x).exprLegs K a)
    (hgood : ∀ j e, (recP.run x).exprs[j]? = some e → Good ((keyCtxP recP lens gapP legsP).run x) j e)
    (hstd : ∀ i j o a, legR.run ((i, (j, (o, a))), recP.run x) =
      Cat.stdLegS (recP.run x).program (Record.fwdOut Cat K (recP.run x))
        (Record.runStarts Cat K (recP.run x)) i j o a)
    {c : CExpr P.R.signature} (hr : (recP.run x).plusAt Cat (Cat.stdLegS (recP.run x).program
      (Record.fwdOut Cat K (recP.run x)) (Record.runStarts Cat K (recP.run x))) K (recP.run x).rootNode = some c)
    (wl : ℕ → Word) (hf : Cat.flat (recP.run x).program = flatD wl (recP.run x).program)
    (ha : Cat.flatAddr (recP.run x).program = flatAddrD wl (recP.run x).program)
    (htr : Cat.TransColour) (hcov : (recP.run x).Covered Cat K) {root : ℕ} (hc : (recP.run x).IsClosed root)
    (hinv : PlusRunInvW Cat K (recP.run x)) (hflat : Cat.FlatTops (recP.run x).program)
    (hwt : (recP.run x).WellTyped K) (hlin : (recP.run x).ExprsLinear)
    (hroot : (recP.run x).rootNode < (recP.run x).exprs.length)
    {Δ : Disc Letter (Piece P)} (hΔ : Record.discAt Cat (legOf (recP.run x)) K (recP.run x) (recP.run x).rootNode = some Δ) :
    (keysPlaneP CP KP isWire legP legR legOf hleg recP W lens gapP legsP tp).run x =
      Record.wrapKeys Cat K (recP.run x) (legOf (recP.run x)) (recP.run x).rootNode 0 := by
  have hb : Backward (recP.run x).program := hi.backward
  have hlegT := keyLegTokens_run Cat K legR (recP.run x) hstd
  have hnode : WrapNodeAt Cat K (recP.run x) (recP.run x).rootNode 0 :=
    WrapNodeAt.root (c := c) hr
  have hcnt := fun i s t c => keyCntP_run CP (toTokensP legR) recP K x hlegT hb i s t c
  have hlc := fun i s t c => keyLcP_run CP (toTokensP legR) recP K x hlegT hb i s t c
  have hdata := keyData_marked CP KP isWire legP legR legOf hleg recP W lens gapP legsP tp hwire ht x hi hs hn hw hl hg
    hL hgood hstd (by rw [hr]; rfl)
  have hbound := (keyPlaneFits_exists CP KP isWire legP legR legOf hleg recP W lens gapP legsP tp).choose_spec.choose_spec
    K (legOf (recP.run x)) x hi hn hl hg hb hcnt hlc hdata
  exact keysP_run Cat CP K (legOf (recP.run x)) recP lens (keyOffP CP KP legR recP) gapP
    (keyBodyAtP (keyTabInputP recP lens gapP legsP tp))
    (keyTracesAtP CP recP W lens gapP legsP (keyTabInputP recP lens gapP legsP tp))
    (keyRotItemsP recP legsP)
    (keyChoiceAtP CP recP W lens legsP (keyTabInputP recP lens gapP legsP tp))
    (keyDetSrcP CP KP recP) (keyCntP CP (toTokensP legR) recP) (keyLcP CP (toTokensP legR) recP)
    (keyRotMapP CP isWire legP legOf hleg recP legsP) (natProgram 0) (rRoot.comp recP) (keyElemsP recP)
    x (keyMark (recP.run x)) hl hg hb hcnt hlc (keyMark_child (recP.run x) hi) hdata
    wl hf ha htr hcov hc hinv hflat hwt hlin hs _ _ hroot
    (by simp [keyMark, Record.root_marked])
    hnode hΔ (by simp [natProgram_run]) (by simp [rRoot_run]) (keyElemsP_run recP x) hbound

end SymPlGH.Paper.Section14Composite
