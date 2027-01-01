module

public import SymPlGH.Evaluation.Odd.Record.TokenSize

/-!
# The token printer

See Section 15. `printerProgram`: from the edges, the two mark rows and a plane tree code, a costed
program prints the token word of the folds of `TokenMicro.lean`: the operations of the walk
(`walkOpsProgram`), the tree fold, the edge maps of the off-tree legs (`edgeOps`), the edges of the legs, the cap
fold, and the closing tokens.
On a correct plane tree code it is the token word of the expanded diagram (`printer_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted
open SymPlGH.Geometry

namespace TokenTable

variable (tt : TokenTable)

abbrev N_tokenPrinter := natBitEncoding
abbrev B_tokenPrinter := boolBitEncoding
abbrev TokenPrinter.LN := listBitEncoding natBitEncoding
open TokenPrinter
abbrev TokenPrinter.LBL := prodBitEncoding boolBitEncoding natBitEncoding
abbrev LB_tokenPrinter := listBitEncoding LBL
abbrev TokenPrinter.TK := prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)
abbrev LT_tokenPrinter := listBitEncoding TK
abbrev TokenPrinter.BT := prodBitEncoding LB_tokenPrinter LT_tokenPrinter
abbrev ST_tokenPrinter := prodBitEncoding N_tokenPrinter BT
abbrev NN_tokenPrinter := prodBitEncoding N_tokenPrinter N_tokenPrinter
abbrev TokenPrinter.OP := prodBitEncoding N_tokenPrinter NN_tokenPrinter
abbrev LOP := listBitEncoding OP
abbrev LNN_tokenPrinter := listBitEncoding NN_tokenPrinter
abbrev TokenPrinter.ROWS := listBitEncoding LN
abbrev TokenPrinter.CTX := prodBitEncoding LNN_tokenPrinter (prodBitEncoding ROWS ROWS)
abbrev TokenPrinter.CS := prodBitEncoding LN (prodBitEncoding LB_tokenPrinter (prodBitEncoding LT_tokenPrinter LT_tokenPrinter))
abbrev TokenPrinter.PI := prodBitEncoding CTX planeTreeCodeBits

/-- The field operation of one mark on a shore. -/
def fieldOpProgram (s : Bool) : Program ℕ MicroOp N_tokenPrinter OP :=
  ((constant N_tokenPrinter N_tokenPrinter 2).fanout ((constant N_tokenPrinter N_tokenPrinter (shoreNat s)).fanout (Program.identity N_tokenPrinter))).transport
    (fun j => (2, (shoreNat s, j))) (by intro j; simp)

/-- The field operations of a list of marks on a shore. -/
def fieldOpsProgram (s : Bool) : Program (List ℕ) (List MicroOp) LN LOP :=
  (mapFramedList (fieldOpProgram s)).transport (fieldOps s) (by
    intro js; simp only [mapFramedList_run, fieldOps]; rfl)

/-- **The operations of one walk step** as a program. -/
def stepOpsProgram : Program ((List (ℕ × ℕ) × (List (List ℕ) × List (List ℕ))) × WalkStep)
    (List MicroOp) (prodBitEncoding CTX NN_tokenPrinter) LOP := by
  let ctx := projectFirst CTX NN_tokenPrinter
  let w := projectSecond CTX NN_tokenPrinter
  let edges := (projectFirst LNN_tokenPrinter (prodBitEncoding ROWS ROWS)).comp ctx
  let lm := (projectFirst ROWS ROWS).comp ((projectSecond LNN_tokenPrinter (prodBitEncoding ROWS ROWS)).comp ctx)
  let rm := (projectSecond ROWS ROWS).comp ((projectSecond LNN_tokenPrinter (prodBitEncoding ROWS ROWS)).comp ctx)
  let tag := (projectFirst N_tokenPrinter N_tokenPrinter).comp w
  let e := (projectSecond N_tokenPrinter N_tokenPrinter).comp w
  let ab := (selectFramedListGetD NN_tokenPrinter (0, 0)).comp (e.fanout edges)
  let a := (projectFirst N_tokenPrinter N_tokenPrinter).comp ab
  let b := (projectSecond N_tokenPrinter N_tokenPrinter).comp ab
  let rmb := (selectFramedListGetD LN []).comp (b.fanout rm)
  let lma := (selectFramedListGetD LN []).comp (a.fanout lm)
  let I := prodBitEncoding CTX NN_tokenPrinter
  let head := constant I LOP [(0, (0, 0)), (1, (0, 0))]
  let down := (appendFramedList OP).comp (((appendFramedList OP).comp (head.fanout
    ((fieldOpsProgram true).comp rmb))).fanout ((fieldOpsProgram false).comp lma))
  let isTag := fun i : ℕ => equal.comp (tag.fanout (constant I N_tokenPrinter i))
  let sel := selectByBool LOP
  exact (sel.comp ((isTag 0).fanout (down.fanout (sel.comp ((isTag 1).fanout
    ((constant I LOP [(3, (0, 0))]).fanout (sel.comp ((isTag 2).fanout
      ((constant I LOP [(4, (0, 0))]).fanout (constant I LOP [])))))))))).transport
    (fun i => stepOps i.1.1 i.1.2.1 i.1.2.2 i.2) (by
      rintro ⟨⟨edgesv, lmv, rmv⟩, tagv, ev⟩
      simp (config := { zetaDelta := true }) only [Program.comp_run, Program.fanout_run,
        projectFirst_run, projectSecond_run, selectFramedListGetD_run, constant_run,
        appendFramedList_run, equal_run, selectByBool_run]
      rcases tagv with _ | _ | _ | tagv <;> simp [stepOps, fieldOpsProgram])

/-- The operations of the walk. -/
def walkOpsProgram : Program ((List (ℕ × ℕ) × (List (List ℕ) × List (List ℕ))) × List WalkStep)
    (List MicroOp) (prodBitEncoding CTX (listBitEncoding NN_tokenPrinter)) LOP :=
  ((flattenFramedList OP).comp (retainedWordRow stepOpsProgram)).transport
    (fun i => (i.2.map (stepOps i.1.1 i.1.2.1 i.1.2.2)).flatten) (by
      rintro ⟨ctx, walk⟩
      simp [stepOpsProgram])

/-- The tree fold. -/
def treeFoldProgram : Program (MicroState × List MicroOp) MicroState
    (prodBitEncoding ST_tokenPrinter LOP) ST_tokenPrinter :=
  threadedListFold ST_tokenPrinter OP tt.microStepProgram tt.foldConstant 2 tt.microStep_prefixBound

/-- The cap fold. -/
def capFoldProgram : Program (CapState × List ℕ) CapState (prodBitEncoding CS LN) CS :=
  threadedListFold CS N_tokenPrinter tt.capStepProgram (4 * tt.capGrowth + 8 * natBitEncoding.size 4 + 40) 2
    tt.capStep_prefixBound

/-- Running the cap fold program folds the cap micro step. -/
theorem capFoldProgram_run (C : CapState) (caps : List ℕ) :
    (tt.capFoldProgram).run (C, caps) = caps.foldl tt.capMicroStep C := rfl

/-- The printed token word from the edges, the mark rows and a plane tree code. -/
def printedTokens (edges : List (ℕ × ℕ)) (lm rm : List (List ℕ)) (code : PlaneTreeCode) :
    List ExprToken :=
  let T := tt.treeMicro edges lm rm code
  let E := (edgeOpsOf ((code.2.1.filter fun w => w.1 = 2).map Prod.snd)).foldl tt.microStep T
  let C := code.2.2.foldl tt.capMicroStep
    ((code.2.1.filter fun w => w.1 = 2).map Prod.snd, (T.2.1, ([], [])))
  E.2.2 ++ C.2.2.1 ++ [(1, [])] ++ C.2.2.2 ++ [(3, [])]

abbrev LWS := listBitEncoding NN_tokenPrinter

/-- **The token printer.** -/
def printerProgram :
    Program ((List (ℕ × ℕ) × (List (List ℕ) × List (List ℕ))) × PlaneTreeCode) (List ExprToken)
      PI LT_tokenPrinter := by
  let ctx := projectFirst CTX planeTreeCodeBits
  let code := projectSecond CTX planeTreeCodeBits
  let root := (projectFirst (prodBitEncoding B_tokenPrinter N_tokenPrinter) (prodBitEncoding LWS LN)).comp code
  let tail := (projectSecond (prodBitEncoding B_tokenPrinter N_tokenPrinter) (prodBitEncoding LWS LN)).comp code
  let rs := (projectFirst B_tokenPrinter N_tokenPrinter).comp root
  let rv := (projectSecond B_tokenPrinter N_tokenPrinter).comp root
  let walk := (projectFirst LWS LN).comp tail
  let caps := (projectSecond LWS LN).comp tail
  let lm := (projectFirst ROWS ROWS).comp ((projectSecond LNN_tokenPrinter (prodBitEncoding ROWS ROWS)).comp ctx)
  let rm := (projectSecond ROWS ROWS).comp ((projectSecond LNN_tokenPrinter (prodBitEncoding ROWS ROWS)).comp ctx)
  let rootMarks := (selectByBool LN).comp (rs.fanout
    (((selectFramedListGetD LN []).comp (rv.fanout rm)).fanout
      ((selectFramedListGetD LN []).comp (rv.fanout lm))))
  let rootOps := (selectByBool LOP).comp (rs.fanout
    (((fieldOpsProgram true).comp rootMarks).fanout ((fieldOpsProgram false).comp rootMarks)))
  let walkOps := walkOpsProgram.comp (ctx.fanout walk)
  let treeOps := (appendFramedList OP).comp (((appendFramedList OP).comp (rootOps.fanout walkOps)).fanout
    (constant PI LOP [(3, (0, 0))]))
  let unitTok := (constant PI N_tokenPrinter 0).fanout ((singletonFramedList N_tokenPrinter).comp
    ((ofFiniteDomain B_tokenPrinter N_tokenPrinter tt.unitState).comp rs))
  let init := (constant PI N_tokenPrinter 0).fanout (((singletonFramedList LBL).comp (rs.fanout
    (constant PI N_tokenPrinter tt.unitLabel))).fanout ((singletonFramedList TK).comp unitTok))
  let T := tt.treeFoldProgram.comp (init.fanout treeOps)
  let Tbs := (projectFirst LB_tokenPrinter LT_tokenPrinter).comp ((projectSecond N_tokenPrinter BT).comp T)
  let Ttoks := (projectSecond LB_tokenPrinter LT_tokenPrinter).comp ((projectSecond N_tokenPrinter BT).comp T)
  let isLeg := equal.comp ((projectFirst N_tokenPrinter N_tokenPrinter).fanout (constant NN_tokenPrinter N_tokenPrinter 2))
  let legEdges := ((mapFramedList (projectSecond N_tokenPrinter N_tokenPrinter)).comp
    ((filterFramedList isLeg).comp walk)).transport
      (fun i => (i.2.2.1.filter fun w => w.1 = 2).map Prod.snd) (by
        intro i
        simp only [Program.comp_run, mapFramedList_run, filterFramedList_run]
        rfl)
  let edgeOpsP := (consFramedList OP).comp ((constant PI OP (6, (0, 0))).fanout
    ((mapFramedList (constant N_tokenPrinter OP (5, (0, 0)))).comp legEdges))
  let E := tt.treeFoldProgram.comp (T.fanout edgeOpsP)
  let Etoks := (projectSecond LB_tokenPrinter LT_tokenPrinter).comp ((projectSecond N_tokenPrinter BT).comp E)
  let Cinit := legEdges.fanout (Tbs.fanout ((constant PI LT_tokenPrinter []).fanout (constant PI LT_tokenPrinter [])))
  let C := tt.capFoldProgram.comp (Cinit.fanout caps)
  let Ctoks := (projectFirst LT_tokenPrinter LT_tokenPrinter).comp ((projectSecond LB_tokenPrinter (prodBitEncoding LT_tokenPrinter LT_tokenPrinter)).comp
    ((projectSecond LN (prodBitEncoding LB_tokenPrinter (prodBitEncoding LT_tokenPrinter LT_tokenPrinter))).comp C))
  let Ccl := (projectSecond LT_tokenPrinter LT_tokenPrinter).comp ((projectSecond LB_tokenPrinter (prodBitEncoding LT_tokenPrinter LT_tokenPrinter)).comp
    ((projectSecond LN (prodBitEncoding LB_tokenPrinter (prodBitEncoding LT_tokenPrinter LT_tokenPrinter))).comp C))
  let app := appendFramedList TK
  exact (app.comp ((app.comp ((app.comp ((app.comp (Etoks.fanout Ctoks)).fanout
    (constant PI LT_tokenPrinter [(1, [])]))).fanout Ccl)).fanout (constant PI LT_tokenPrinter [(3, [])]))).transport
    (fun i => tt.printedTokens i.1.1 i.1.2.1 i.1.2.2 i.2) (by
      rintro ⟨⟨edgesv, lmv, rmv⟩, ⟨rsv, rvv⟩, walkv, capsv⟩
      cases rsv <;> rfl)

/-- The legs of a walk run are the second components of its leg steps. -/
theorem walkRun_legs (g : GraphCode) : ∀ (walk : List WalkStep) (st st' : WalkState),
    walkRun g st walk = some st' →
    st'.legs.map Prod.fst = st.legs.map Prod.fst ++
      (walk.filter fun w => w.1 = 2).map Prod.snd
  | [], st, st', h => by
    cases h
    simp
  | w :: rest, st, st', h => by
    simp only [walkRun] at h
    cases hs : walkStep g st w with
    | none => rw [hs] at h; cases h
    | some st₁ =>
      rw [hs] at h
      rw [walkRun_legs g rest st₁ st' h]
      obtain ⟨tag, e⟩ := w
      rcases hst : st.stack with _ | ⟨v, tail⟩
      · simp [walkStep, hst] at hs
      rcases tag with _ | _ | _ | tag
      · simp only [walkStep, hst] at hs
        obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp hs
        simp
      · rcases tail with _ | ⟨u, rest'⟩
        · simp [walkStep, hst] at hs
        simp only [walkStep, hst, Option.some.injEq] at hs
        subst hs
        simp
      · simp only [walkStep, hst] at hs
        obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp hs
        simp
      · simp [walkStep, hst] at hs

/-- **The printed token word is the token word of the expanded diagram** on a correct plane tree
code, if the tree fold gives the tree state and the word of the tree state is the word of legs
of the walk. -/
theorem printer_eq {q : ℕ} {Pr' : Presentation q q} (x : FieldedInput Pr')
    (lm rm : List (List ℕ)) (marks : VertexCode → List ℕ) (code : PlaneTreeCode)
    (hc : PlaneTreeCorrect x.graph.val code)
    (htree : (tt.treeMicro x.graph.val.edges lm rm code).2 = tt.tree x.graph.val marks code)
    (hword : ∀ st, walkRun x.graph.val (WalkState.init code.1) code.2.1 = some st →
      (tt.tree x.graph.val marks code).1 = st.legs.map fun y => tt.legLabelN y.2.1) :
    tt.printedTokens x.graph.val.edges lm rm code = tt.compiledTokens x.graph.val marks code := by
  obtain ⟨st, hst⟩ := Option.isSome_iff_exists.mp hc.replays
  have hlegs := walkRun_legs x.graph.val code.2.1 (WalkState.init code.1) st hst
  simp only [WalkState.init, List.map_nil, List.nil_append] at hlegs
  have hcap : ExpansionTable.CapWord x st.legs
      ((List.range x.graph.val.edges.length).filter fun e => e ∉ st.downs) :=
    ⟨hc.legs st hst, List.nodup_range.filter _⟩
  obtain ⟨-, toks, h1, h2⟩ := tt.capsMicro_eq x code.2.2 st.legs _ [] [] hcap (hc.caps st hst)
  have hE : ((edgeOpsOf ((code.2.1.filter fun w => w.1 = 2).map Prod.snd)).foldl tt.microStep
      (tt.treeMicro x.graph.val.edges lm rm code)).2 = tt.edgesAll (tt.tree x.graph.val marks code) := by
    have hn : ((code.2.1.filter fun w => w.1 = 2).map Prod.snd).length =
        (tt.tree x.graph.val marks code).1.length := by
      rw [← hlegs, hword st hst]
      simp
    rw [edgeOpsOf_eq, hn, ← htree]
    exact tt.foldl_edgeOps_edgesAll _
  unfold printedTokens compiledTokens
  simp only [hst, Option.getD_some]
  rw [hE, htree, hword st hst, h2, ← hlegs]
  unfold capsMicroTokens at h1
  simp only [List.nil_append, List.append_nil] at h1
  rw [← h1]
  simp only [List.append_assoc]

end TokenTable

end SymPlGH.Evaluation.Odd.Record
