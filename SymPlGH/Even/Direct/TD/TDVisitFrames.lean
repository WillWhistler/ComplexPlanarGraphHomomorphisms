module

public import SymPlGH.Even.Direct.TD.TDEntry
public import SymPlGH.Evaluation.Odd.Record.WalkVisitFrames
public import SymPlGH.Even.Direct.TD.TDLeafPrograms
public import SymPlGH.Evaluation.Odd.Record.Row.RowLeafLabels

/-!
# The data of a node at a token of the text, at the typed datum

Lemmas 14.36 and 14.37, at the lifts of the letters (Section 12).
On the environment of the walk at the lifts read off an input and a tuple (`envLP`), from the initial state of the walk
at the typed datum (`tdStartProgram`) with the fuel of the expression (`tdFuelProgram`), the first frame of kind `0` at a token on
top of the walk (`visitFrameP`, `tdVisitFrameP`) holds the node reached from the root at that token: its part of the
tuple is read at the token and the offset of its variables (`ysELP`), and its input selection is the word of the frame
moved by its label at the left lift of its input (`liftMvIP`). So the program `tdVisitDataP` returns the part of the
tuple, the offset, the right lift and the input selection of every node reached from the root at the token of its root
(`tdVisitDataP_run_visit`), where the leaf programs compute the leaf functions of the walk, the term operations of the
annotated tokens are those of the typed terms and the traces stay small, as for the program of an entry
(`tdEntryP_run_walk`); the frame of the node is returned there, and the idle frame at a token that is the root of no
node reached from the root (`tdVisitFrameP_frames`), the frame with the flow condition of the walk at the node
(`tdVisitFrameP_frames_fl`). The top label of the root at a tuple and the right lift `1` is read off the records at the
lifts at the last token of the expression (`tdRootTopP`, `tdRootTopProgram_run`). The statements hold for any
representation of the selected words at the lifts with a term of every selection (`A`, `tm`) whose empty word has
the literal term (the `_alg` forms), as the typed terms of the walk (`liftSelTyped`) do.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB ifProgram ifProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL wenvLBits WFrame wgFrBits LiftSt liftStBits colBits
  SmallToks ntok WgSt wgStBits WRes wgRsBits SubAt yseg)

section Visit

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type) [Group H] [Fintype H] [DecidableEq H] (d : ℕ)
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (un : Fin RT.letters → Fin R₀.letters)
  (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)
  (leafRP leafOP : Program (WEnvL Tb Gl R₀ H d × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))))
    (WRes (Fin M.blocks → Tb.Entry) (List (Tok RT × (H × H))))
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H)))
    (wgRsBits (aToksBits RT H) Tb LB))
  (islandColP : Program (WEnvL Tb Gl R₀ H d × (WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))) ×
      List (Tok RT × (H × H)))) (Fin M.blocks → Tb.Entry)
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (prodBitEncoding (wgFrBits (liftStBits RT H) (aToksBits RT H))
      (aToksBits RT H))) (colBits Tb LB))
  (islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB)
  (carriesC : Fin R₀.signature.coupons → Bool)
  {I : Type} (eI : BitEncoding I)
  (envInP : Program (I × List (Fin d)) (((CExpr R₀.signature × DecoProgram) × List (Fin d)) × EvenProg.TDBase Tb Gl)
    (prodBitEncoding eI (listBitEncoding (finBitEncoding d))) (EvenProg.envLInBits Tb LB Gl (R₀ := R₀) (d := d)))
  (X : CompressedExpansion R₀.signature) (letterP : Program (ℕ × Bool) ℕ PB NB)
  (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) (code : RT.Perms ↪ Fin d) {d₀ : ℕ}
  (code₀ : R₀.Perms ↪ Fin d₀)
  (mvProgram : ATokMoveEP T readers hreaders un hun act (wenvLBits Tb LB Gl R₀ H d))

local notation "EL" => WEnvL Tb Gl R₀ H d
local notation "ELB" => wenvLBits Tb LB Gl R₀ H d
/-- The encoding of an input with a tuple and a token. -/
local notation "XT" => prodBitEncoding (prodBitEncoding eI (listBitEncoding (finBitEncoding d))) NB
/-- The encoding of the data of a node: its part of the tuple, its offset, its right lift and its input selection. -/
local notation "VDB" => prodBitEncoding (listBitEncoding (finBitEncoding d)) (prodBitEncoding NB
  (prodBitEncoding (liftBits H) (aToksBits RT H)))

/-- **The frame of the node at a token of the expression of an input, at a tuple** (Lemmas 14.36 and 14.37): on the
environment of the walk at the lifts, from the initial state with the fuel of the expression, the first frame of kind
`0` at the token on top of the walk fold at the lifts at the typed datum. -/
def tdVisitFrameP (Cw ew : ℕ) : Program ((I × List (Fin d)) × ℕ)
    (WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H)))) XT (wgFrBits (liftStBits RT H) (aToksBits RT H)) :=
  let e : Program _ EL XT ELB :=
    ((EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).comp envInP).comp (projectFirst _ _)
  (EvenProg.visitFrameP (aToksBits RT H) Tb LB ELB act (EvenProg.tagELP Tb LB Gl R₀ H d)
    (EvenProg.startELP Tb LB Gl R₀ H d) (EvenProg.nVELP Tb LB Gl R₀ H d) (EvenProg.iLELP Tb LB Gl R₀ H d)
    (EvenProg.islELP Tb LB Gl R₀ H d islandTokProgram) (EvenProg.occELP Tb LB Gl R₀ H d carriesC)
    (EvenProg.liftInPP (EvenProg.elLRecs Tb LB Gl R₀ H d)) (EvenProg.liftOutPP (EvenProg.elLRecs Tb LB Gl R₀ H d))
    (EvenProg.liftTopProgram (EvenProg.elLRecs Tb LB Gl R₀ H d)) mvProgram leafRP leafOP
    islandColP (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termTakeProgram RT))
    (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termDropProgram RT)) (catAP (RT := RT) (H := H)) ((default : EL), ([], [])) Cw
    ew).comp (((e.fanout ((tdStartProgram Tb LB Gl R₀ H d T un).comp e)).fanout ((tdFuelProgram Tb LB Gl R₀ H d).comp e)).fanout
      (projectSecond _ _))

/-- **The data of the node at a token of the expression of an input, at a tuple** (Lemmas 14.36 and 14.37): from
its frame
(`tdVisitFrameP`), its part of the tuple at the token and the offset of its variables, its offset, its right lift and
the word of the frame moved by its label at the left lift of its input. -/
def tdVisitDataP (Cw ew : ℕ) : Program ((I × List (Fin d)) × ℕ)
    (List (Fin d) × ℕ × H × List (Tok RT × (H × H))) XT VDB :=
  let e : Program _ EL XT ELB :=
    ((EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).comp envInP).comp (projectFirst _ _)
  let fr : Program _ (WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H)))) XT
      (wgFrBits (liftStBits RT H) (aToksBits RT H)) :=
    tdVisitFrameP Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC eI envInP X
      letterP letter_run code code₀ mvProgram Cw ew
  let p : Program _ ℕ XT NB := (projectFirst _ _).comp ((projectSecond _ _).comp fr)
  let vb : Program _ ℕ XT NB := (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp fr))
  let off : Program _ ℕ XT NB :=
    (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp fr)))
  let st : Program _ (LiftSt H RT.Perms) XT (liftStBits RT H) :=
    (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
      ((projectSecond _ _).comp fr))))
  let σ : Program _ (List (Tok RT × (H × H))) XT (aToksBits RT H) :=
    (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
      ((projectSecond _ _).comp fr))))
  ((EvenProg.ysELP Tb LB Gl R₀ H d).comp (e.fanout (p.fanout vb))).fanout (off.fanout
    (((projectFirst _ _).comp st).fanout ((EvenProg.liftMvIP ELB (aToksBits RT H)
      (EvenProg.liftInPP (EvenProg.elLRecs Tb LB Gl R₀ H d)) mvProgram).comp
        (e.fanout (p.fanout (st.fanout σ))))))

/-- **The top label of the root of the expression of an input at a tuple, as a program** (Section 12): on the
environment of the walk at the lifts, the record at the lifts at the last token of the expression, at the right lift
`1`. -/
def tdRootTopP : Program (I × List (Fin d)) RT.Perms (prodBitEncoding eI (listBitEncoding (finBitEncoding d)))
    EvenProg.permsBits :=
  let e : Program _ EL (prodBitEncoding eI (listBitEncoding (finBitEncoding d))) ELB :=
    (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).comp envInP
  (EvenProg.liftTopProgram (EvenProg.elLRecs Tb LB Gl R₀ H d)).comp (e.fanout
    ((EvenProg.subP ((lengthFramedList _).comp ((EvenProg.elToks Tb LB Gl R₀ H d).comp e)) (constant _ NB 1)).fanout
      (constant _ (liftBits H) 1)))

/-- **The program of the top label of the root returns the top label of the expression at the tuple and the right lift
`1`** (`topCL`), on an input whose expression, decorated program and base are read off by `envInP`. -/
theorem tdRootTopProgram_run (x : I) (y : List (Fin d)) (c : CExpr R₀.signature) (P₀ : DecoProgram)
    (b : EvenProg.TDBase Tb Gl) (henv : envInP.run (x, y) = (((c, P₀), y), b)) :
    (tdRootTopP Tb LB Gl R₀ H d T act eI envInP X letterP letter_run code code₀).run (x, y) =
      topCL code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀)) c y 1 := by
  simp only [tdRootTopP, Program.comp_run, Program.fanout_run, constant_run, EvenProg.subP_run, lengthFramedList_run,
    EvenProg.liftTopProgram_run, EvenProg.elLRecs_run, EvenProg.elToks_run, henv, EvenProg.envLP_run]
  rw [show c.tokens.length - 1 = EvenProg.rootAt 0 c by simp [EvenProg.rootAt],
    EvenProg.liftRecAt_root T X (eraseDecorated P₀) code act y c (SubAt.refl (c := c))]
  simp [EvenProg.liftRecOf]

section Alg

variable (PT : DecoProgram) {Z : Type} (DZ : Z → DecoReading RT)
  (A : Z → LiftSelAlg R₀.letters readers RT.Perms H (T.moveSel readers hreaders))
  (tm : (z : Z) → (A z).Sel → DecoSel RT RT.Perms)

/-- The selected words at the lifts at the readings of the tuples, with their terms `tm`. -/
local notation "ALZ" => A


/-- **The walk fold of the program of an entry at the lifts from the root of the expression** (Lemmas 14.36 and 14.37):
on the environment `e` of the walk at the lifts of an expression with a tuple of at most its number of variables,
under the hypotheses of the program of an entry at the reading of a tuple `z` (`lv`, `ops`, `so`, the condition of the
walk at the root and the cap), the layout of the walk is read off the environment, the root node is visited at the
offset `0`, the right lift `1`, the tuple and the empty word, the fuel covers the steps of the walk, and the walk fold
at the lifts on the first steps of the fuel is the iterated step of the walk from the initial state. -/
theorem tdWalk_fold_alg (hlit : ∀ z, tm z ((ALZ z).lit []) = DecoSel.lit (retypeSel T readers hreaders []))
    (K0 K1 Cw ew : ℕ) (y : List (Fin d)) (c : CExpr R₀.signature) (P₀ : DecoProgram)
    (b : EvenProg.TDBase Tb Gl) (hy : y.length ≤ nVars c) (e : EL)
    (he : (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e) (z : Z)
    (HoutL : (z : Z) → CExpr R₀.signature → List (Fin d) → ℕ → H → (ALZ z).Sel → (ALZ z).Sel)
    (HL : CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → (ALZ z).Sel → Fin M.blocks → Tb.Entry)
    (isIslandC : CExpr R₀.signature → Bool)
    (hisl : ∀ s : CExpr R₀.signature, islandTokProgram.run s.tokens = isIslandC s)
    (C : CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → (ALZ z).Sel → Prop)
    (C' : CExpr R₀.signature → List (Fin d) → ℕ → H → (ALZ z).Sel → Prop) {LW JB Kn : ℕ}
    (lv : EvenProg.WalkLeavesL code act (EvenProg.inPC T X (eraseDecorated P₀))
      (EvenProg.outPC T X (eraseDecorated P₀)) (eraseDecorated P₀) (ALZ z) (HoutL z) Tb HL carriesC isIslandC
      (fun σ : (ALZ z).Sel => encTyped T un e.2.1.2 (tm z σ)) (fun _ => True) C C' y
      (fun p yv off h σ => leafRP.run (e, (0, p, yv, off, h, σ)))
      (fun p yv off h σ => leafOP.run (e, (5, p, yv, off, h, σ)))
      (fun p yv off h σ sv => islandColP.run (e, ((10, p, yv, off, h, σ), sv))) c)
    (ops : EvenProg.WalkOpsL act (ALZ z) (HoutL z) (fun σ : (ALZ z).Sel => encTyped T un e.2.1.2 (tm z σ))
      (fun _ => True) T.σ (fun σ k => (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termTakeProgram RT)).run (e, (σ, k)))
      (fun σ k => (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termDropProgram RT)).run (e, (σ, k)))
      (fun g l τ => mvProgram.run (e, (g, (l, τ))))
      (fun a b => (catAP (RT := RT) (H := H)).run (a, b)))
    (so : EvenProg.TraceOpsL code act (EvenProg.inPC T X (eraseDecorated P₀))
      (EvenProg.outPC T X (eraseDecorated P₀)) (eraseDecorated P₀) (ALZ z) (HoutL z) carriesC isIslandC (fun _ => True)
      (fun σ : (ALZ z).Sel => SmallToks LW JB (tm z σ)) (fun σ : (ALZ z).Sel => ntok (tm z σ)) Kn C C' T.σ y c)
    (hfl : EvenProg.FlowIL code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
      (eraseDecorated P₀) (ALZ z) (HoutL z) carriesC isIslandC C C' T.σ c y 0 1 1 1 ((ALZ z).lit []))
    (hCw : Cw = walkFoldCL RT Tb LB H K0 (EvenProg.progOutC leafRP) (EvenProg.progOutE leafRP)
      (EvenProg.progOutC islandColP) (EvenProg.progOutE islandColP) * (K1 + 1 + 1) ^ walkFoldEL RT Tb LB H K0
        (EvenProg.progOutC leafRP) (EvenProg.progOutE leafRP) (EvenProg.progOutC islandColP)
        (EvenProg.progOutE islandColP))
    (hew : ew = walkFoldEL RT Tb LB H K0 (EvenProg.progOutC leafRP) (EvenProg.progOutE leafRP)
      (EvenProg.progOutC islandColP) (EvenProg.progOutE islandColP))
    (hLW : LW ≤ 3 * ((wenvLBits Tb LB Gl R₀ H d).size e + K1) + K0)
    (hJB : Nat.size JB ≤ (wenvLBits Tb LB Gl R₀ H d).size e + K1)
    (hKn : Kn ≤ 20 * ((wenvLBits Tb LB Gl R₀ H d).size e + K1) + 6)
    (hmv₀ : ∀ l, (ALZ z).move 1 l ((ALZ z).lit []) = (ALZ z).lit [])
    (hone : EvenProg.CompRelifts code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated
      P₀))
      (eraseDecorated P₀) (ALZ z) (HoutL z) carriesC isIslandC (fun _ => True) C C' T.σ)
    (v₀ : RowVisit R₀.signature H Z (fun z => (ALZ z).Sel) d) (hv₀ : v₀.node = c) (hoff₀ : v₀.off = 0)
    (hρ₀ : v₀.ρ = 1) (hy₀ : v₀.y z = y) (hσ₀ : v₀.σ z = (ALZ z).lit []) :
    (EvenProg.WalkLayoutL code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
      (eraseDecorated P₀) carriesC isIslandC y (fun p => (EvenProg.tagELP Tb LB Gl R₀ H d).run (e, p))
      (fun p => (EvenProg.startELP Tb LB Gl R₀ H d).run (e, p)) (fun p => (EvenProg.nVELP Tb LB Gl R₀ H d).run (e, p))
      (fun p => (EvenProg.iLELP Tb LB Gl R₀ H d).run (e, p))
      (fun p => (EvenProg.liftInPP (EvenProg.elLRecs Tb LB Gl R₀ H d)).run (e, p))
      (fun p => (EvenProg.liftOutPP (EvenProg.elLRecs Tb LB Gl R₀ H d)).run (e, p))
      (fun p ρ => (EvenProg.liftTopProgram (EvenProg.elLRecs Tb LB Gl R₀ H d)).run (e, (p, ρ)))
      (fun p => (EvenProg.islELP Tb LB Gl R₀ H d islandTokProgram).run (e, p))
      (fun p => (EvenProg.occELP Tb LB Gl R₀ H d carriesC).run (e, p)) v₀.node) ∧
    (EvenProg.VisitAt (EvenProg.inPC T X (eraseDecorated P₀)) (ALZ) v₀ z (fun _ => True) y v₀ 0 0
      ((1, 1, 1) : LiftSt H RT.Perms) ((ALZ z).lit [])) ∧
    (EvenProg.FlowIL code act (EvenProg.inPC T X (eraseDecorated P₀))
      (EvenProg.outPC T X (eraseDecorated P₀)) (eraseDecorated P₀) (ALZ z) (HoutL z) carriesC isIslandC C C' T.σ
      v₀.node (yseg y 0 v₀.node) 0 ((1, 1, 1) : LiftSt H RT.Perms).1 ((1, 1, 1) : LiftSt H RT.Perms).2.1
      ((1, 1, 1) : LiftSt H RT.Perms).2.2 ((ALZ z).lit [])) ∧
    (EvenProg.stepsF isIslandC carriesC v₀.node ≤ ((tdFuelProgram Tb LB Gl R₀ H d).run e).length) ∧
    ∀ i, i ≤ ((tdFuelProgram Tb LB Gl R₀ H d).run e).length →
      (EvenProg.walkFoldPL (aToksBits RT H) Tb LB (wenvLBits Tb LB Gl R₀ H d) act (EvenProg.tagELP Tb LB Gl R₀ H d)
        (EvenProg.startELP Tb LB Gl R₀ H d) (EvenProg.nVELP Tb LB Gl R₀ H d) (EvenProg.iLELP Tb LB Gl R₀ H d)
        (EvenProg.islELP Tb LB Gl R₀ H d islandTokProgram) (EvenProg.occELP Tb LB Gl R₀ H d carriesC)
        (EvenProg.liftInPP (EvenProg.elLRecs Tb LB Gl R₀ H d)) (EvenProg.liftOutPP (EvenProg.elLRecs Tb LB Gl R₀ H d))
        (EvenProg.liftTopProgram (EvenProg.elLRecs Tb LB Gl R₀ H d)) mvProgram leafRP leafOP
        islandColP (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termTakeProgram RT))
        (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termDropProgram RT)) (catAP (RT := RT) (H := H)) ((default : EL), ([], []))
        Cw ew).run ((e, ([(0, EvenProg.rootAt 0 v₀.node, 0, v₀.off, ((1, 1, 1) : LiftSt H RT.Perms),
          encTyped T un e.2.1.2 (tm z ((ALZ z).lit [])))], [])), ((tdFuelProgram Tb LB Gl R₀ H d).run e).take i) =
        (e, (EvenProg.wStepLE (aToksBits RT H) Tb LB (wenvLBits Tb LB Gl R₀ H d) act (EvenProg.tagELP Tb LB Gl R₀ H d)
          (EvenProg.startELP Tb LB Gl R₀ H d) (EvenProg.nVELP Tb LB Gl R₀ H d) (EvenProg.iLELP Tb LB Gl R₀ H d)
          (EvenProg.islELP Tb LB Gl R₀ H d islandTokProgram) (EvenProg.occELP Tb LB Gl R₀ H d carriesC)
          (EvenProg.liftInPP (EvenProg.elLRecs Tb LB Gl R₀ H d))
          (EvenProg.liftOutPP (EvenProg.elLRecs Tb LB Gl R₀ H d)) (EvenProg.liftTopProgram (EvenProg.elLRecs Tb LB Gl R₀ H d))
          mvProgram leafRP leafOP islandColP
          (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termTakeProgram RT)) (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termDropProgram RT))
          (catAP (RT := RT) (H := H)) e)^[i] ([(0, EvenProg.rootAt 0 v₀.node, 0, v₀.off,
            ((1, 1, 1) : LiftSt H RT.Perms), encTyped T un e.2.1.2 (tm z ((ALZ z).lit [])))], [])) := by
  subst hv₀
  have hc : e.1.1.1 = v₀.node.tokens := by
    rw [← he, EvenProg.envLP_run]
  have hlay := EvenProg.walkLayoutL_envL (T := Tb) (LB := LB) (Gl := Gl) (TL := T) (X := X) (letterP := letterP)
    (letter_run := letter_run) (code := code) (act := act) (code₀ := code₀) v₀.node P₀ y b carriesC isIslandC
    islandTokProgram hisl
  rw [he] at hlay
  have h₀ : EvenProg.VisitAt (EvenProg.inPC T X (eraseDecorated P₀)) (ALZ) v₀ z (fun _ => True) y v₀ 0 0
      ((1, 1, 1) : LiftSt H RT.Perms) ((ALZ z).lit []) :=
    ⟨SubAt.refl, hρ₀.symm, trivial, by rw [hmv₀, hσ₀], by rw [EvenProg.yseg_all y _ hy, hy₀]⟩
  have hfl₀ : EvenProg.FlowIL code act (EvenProg.inPC T X (eraseDecorated P₀))
      (EvenProg.outPC T X (eraseDecorated P₀)) (eraseDecorated P₀) (ALZ z) (HoutL z) carriesC isIslandC C C' T.σ
      v₀.node (yseg y 0 v₀.node) 0 ((1, 1, 1) : LiftSt H RT.Perms).1 ((1, 1, 1) : LiftSt H RT.Perms).2.1
      ((1, 1, 1) : LiftSt H RT.Perms).2.2 ((ALZ z).lit []) := by
    rw [EvenProg.yseg_all y _ hy]
    exact hfl
  have hus : EvenProg.stepsF isIslandC carriesC v₀.node ≤ ((tdFuelProgram Tb LB Gl R₀ H d).run e).length := by
    rw [tdFuelProgram_length, hc]
    exact EvenProg.stepsF_le isIslandC carriesC v₀.node
  have hq₀ : SmallToks LW JB (tm z ((ALZ z).lit [])) := by
    rw [hlit z, EvenProg.smallToks_lit]
    exact Nat.zero_le _
  have hSt : ∀ σ : (ALZ z).Sel, SmallToks LW JB (tm z σ) →
      (aToksBits RT H).size (encTyped T un e.2.1.2 (tm z σ)) ≤ 2 * (ntok (tm z σ) * (tokBL RT H LW JB + 1) + 1) :=
    fun σ hq => aToksBits_size_le T un e.2.1.2 (tm z σ) hq
  obtain ⟨m, hm⟩ : ∃ m, (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d)
      (wgStBits (liftStBits RT H) (aToksBits RT H) Tb LB)).size
        (e, ([(0, EvenProg.rootAt 0 v₀.node, 0, 0, ((1, 1, 1) : LiftSt H RT.Perms),
          encTyped T un e.2.1.2 (tm z ((ALZ z).lit [])))], [])) = m := ⟨_, rfl⟩
  have hEn : (wenvLBits Tb LB Gl R₀ H d).size e ≤ m := by
    have h := EvenProg.size_fst_le (wenvLBits Tb LB Gl R₀ H d) (wgStBits (liftStBits RT H) (aToksBits RT H) Tb LB)
      (e, ([(0, EvenProg.rootAt 0 v₀.node, 0, 0, ((1, 1, 1) : LiftSt H RT.Perms),
        encTyped T un e.2.1.2 (tm z ((ALZ z).lit [])))], []))
    rw [hm] at h
    exact h
  have hcE : v₀.node.tokens.length ≤ (wenvLBits Tb LB Gl R₀ H d).size e := by
    rw [← hc]
    exact toksL_length_le_env Tb LB Gl R₀ H d e
  have hvc : nVars v₀.node ≤ v₀.node.tokens.length := EvenProg.nVars_le_tokens v₀.node
  have hNm : m + K1 + 1 ≤ (K1 + 1) * (m + 1) := by
    have : (K1 + 1) * (m + 1) = K1 * m + K1 + m + 1 := by ring
    omega
  generalize hNdef : (K1 + 1) * (m + 1) = N at hNm
  have hN : N ≤ (K1 + 1) * ((prodBitEncoding (wenvLBits Tb LB Gl R₀ H d)
      (wgStBits (liftStBits RT H) (aToksBits RT H) Tb LB)).size
        (e, ([(0, EvenProg.rootAt 0 v₀.node, 0, 0, ((1, 1, 1) : LiftSt H RT.Perms),
          encTyped T un e.2.1.2 (tm z ((ALZ z).lit [])))], [])) + 1) := by
    rw [hm, hNdef]
  have hB : ntok (tm z ((ALZ z).lit [])) + Kn * v₀.node.tokens.length ≤ EvenProg.wcB N := by
    have h1 : ntok (tm z ((ALZ z).lit [])) = 1 := by rw [hlit z]; rfl
    have h2 : Kn * v₀.node.tokens.length ≤ (20 * N + 6) * N := Nat.mul_le_mul (by omega) (by omega)
    unfold EvenProg.wcB
    omega
  have htB : tokBL RT H LW JB ≤ wcTokL RT H K0 N := tokBL_le_cap (by omega) (by omega)
  have hfold : ∀ i, i ≤ ((tdFuelProgram Tb LB Gl R₀ H d).run e).length →
      (EvenProg.walkFoldPL (aToksBits RT H) Tb LB (wenvLBits Tb LB Gl R₀ H d) act (EvenProg.tagELP Tb LB Gl R₀ H d)
        (EvenProg.startELP Tb LB Gl R₀ H d) (EvenProg.nVELP Tb LB Gl R₀ H d) (EvenProg.iLELP Tb LB Gl R₀ H d)
        (EvenProg.islELP Tb LB Gl R₀ H d islandTokProgram) (EvenProg.occELP Tb LB Gl R₀ H d carriesC)
        (EvenProg.liftInPP (EvenProg.elLRecs Tb LB Gl R₀ H d)) (EvenProg.liftOutPP (EvenProg.elLRecs Tb LB Gl R₀ H d))
        (EvenProg.liftTopProgram (EvenProg.elLRecs Tb LB Gl R₀ H d)) mvProgram leafRP leafOP
        islandColP (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termTakeProgram RT))
        (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termDropProgram RT)) (catAP (RT := RT) (H := H)) ((default : EL), ([], []))
        Cw ew).run ((e, ([(0, EvenProg.rootAt 0 v₀.node, 0, v₀.off, ((1, 1, 1) : LiftSt H RT.Perms),
          encTyped T un e.2.1.2 (tm z ((ALZ z).lit [])))], [])), ((tdFuelProgram Tb LB Gl R₀ H d).run e).take i) =
        (e, (EvenProg.wStepLE (aToksBits RT H) Tb LB (wenvLBits Tb LB Gl R₀ H d) act (EvenProg.tagELP Tb LB Gl R₀ H d)
          (EvenProg.startELP Tb LB Gl R₀ H d) (EvenProg.nVELP Tb LB Gl R₀ H d) (EvenProg.iLELP Tb LB Gl R₀ H d)
          (EvenProg.islELP Tb LB Gl R₀ H d islandTokProgram) (EvenProg.occELP Tb LB Gl R₀ H d carriesC)
          (EvenProg.liftInPP (EvenProg.elLRecs Tb LB Gl R₀ H d))
          (EvenProg.liftOutPP (EvenProg.elLRecs Tb LB Gl R₀ H d)) (EvenProg.liftTopProgram (EvenProg.elLRecs Tb LB Gl R₀ H d))
          mvProgram leafRP leafOP islandColP
          (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termTakeProgram RT)) (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termDropProgram RT))
          (catAP (RT := RT) (H := H)) e)^[i] ([(0, EvenProg.rootAt 0 v₀.node, 0, v₀.off,
            ((1, 1, 1) : LiftSt H RT.Perms), encTyped T un e.2.1.2 (tm z ((ALZ z).lit [])))], [])) := by
    intro i hi
    subst hCw hew
    rw [hoff₀]
    have h := EvenProg.walkFoldPL_run_walk (aToksBits RT H) Tb LB (wenvLBits Tb LB Gl R₀ H d) act
      (EvenProg.tagELP Tb LB Gl R₀ H d) (EvenProg.startELP Tb LB Gl R₀ H d) (EvenProg.nVELP Tb LB Gl R₀ H d)
      (EvenProg.iLELP Tb LB Gl R₀ H d) (EvenProg.islELP Tb LB Gl R₀ H d islandTokProgram)
      (EvenProg.occELP Tb LB Gl R₀ H d carriesC) (EvenProg.liftInPP (EvenProg.elLRecs Tb LB Gl R₀ H d))
      (EvenProg.liftOutPP (EvenProg.elLRecs Tb LB Gl R₀ H d)) (EvenProg.liftTopProgram (EvenProg.elLRecs Tb LB Gl R₀ H d))
      mvProgram leafRP leafOP islandColP
      (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termTakeProgram RT)) (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termDropProgram RT))
      (catAP (RT := RT) (H := H)) e hlay lv ops hone so hSt (EvenProg.progOutC leafRP) (EvenProg.progOutE leafRP)
      (EvenProg.prog_out_le leafRP) (EvenProg.progOutC islandColP) (EvenProg.progOutE islandColP)
      (EvenProg.prog_out_le islandColP) ((ALZ z).lit []) ((1, 1, 1) : LiftSt H RT.Perms) trivial hq₀ hfl₀
      ((default : EL), ([], [])) (wcTokL RT H K0) _ _ (walkCap_le_foldL Tb LB H K0 _ _ _ _) (K1 + 1) N hN
      (by omega) (by omega) (by omega) hB htB (((tdFuelProgram Tb LB Gl R₀ H d).run e).take i)
    rwa [List.length_take, Nat.min_eq_left hi] at h
  exact ⟨hlay, h₀, hfl₀, hus, hfold⟩

/-- **The program of the frame of a node returns the frame of the node at the token of its root, and the idle frame at
the other tokens** (Lemmas 14.36 and 14.37): on an input whose expression `c`, decorated program `P₀` and base
are read
off by `envInP` with a tuple of at most the number of variables of `c`, under the hypotheses of the program of an entry
at the reading of a tuple `z` (`lv`, `ops`, `so`, the condition of the walk at the root and the cap), at the token of
the root of every node reached from a root node at the expression, the offset `0`, the right lift `1`, the tuple and the
empty word, the program returns the frame of kind `0` of the node (`EvenProg.visitFrameP_run_visit`), and at a token
that is the root of no such node the idle frame (`EvenProg.visitFrameProgram_run_idle`). -/
theorem tdVisitFrameP_frames_fl_alg (hlit : ∀ z, tm z ((ALZ z).lit []) = DecoSel.lit (retypeSel T readers hreaders []))
    (K0 K1 Cw ew : ℕ) (x : I) (y : List (Fin d)) (c : CExpr R₀.signature)
    (P₀ : DecoProgram) (b : EvenProg.TDBase Tb Gl) (henv : envInP.run (x, y) = (((c, P₀), y), b))
    (hy : y.length ≤ nVars c) (e : EL)
    (he : (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e) (z : Z)
    (HoutL : (z : Z) → CExpr R₀.signature → List (Fin d) → ℕ → H → (ALZ z).Sel → (ALZ z).Sel)
    (HL : CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → (ALZ z).Sel → Fin M.blocks → Tb.Entry)
    (isIslandC : CExpr R₀.signature → Bool)
    (hisl : ∀ s : CExpr R₀.signature, islandTokProgram.run s.tokens = isIslandC s)
    (C : CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → (ALZ z).Sel → Prop)
    (C' : CExpr R₀.signature → List (Fin d) → ℕ → H → (ALZ z).Sel → Prop) {LW JB Kn : ℕ}
    (lv : EvenProg.WalkLeavesL code act (EvenProg.inPC T X (eraseDecorated P₀))
      (EvenProg.outPC T X (eraseDecorated P₀)) (eraseDecorated P₀) (ALZ z) (HoutL z) Tb HL carriesC isIslandC
      (fun σ : (ALZ z).Sel => encTyped T un e.2.1.2 (tm z σ)) (fun _ => True) C C' y
      (fun p yv off h σ => leafRP.run (e, (0, p, yv, off, h, σ)))
      (fun p yv off h σ => leafOP.run (e, (5, p, yv, off, h, σ)))
      (fun p yv off h σ sv => islandColP.run (e, ((10, p, yv, off, h, σ), sv))) c)
    (ops : EvenProg.WalkOpsL act (ALZ z) (HoutL z) (fun σ : (ALZ z).Sel => encTyped T un e.2.1.2 (tm z σ))
      (fun _ => True) T.σ (fun σ k => (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termTakeProgram RT)).run (e, (σ, k)))
      (fun σ k => (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termDropProgram RT)).run (e, (σ, k)))
      (fun g l τ => mvProgram.run (e, (g, (l, τ))))
      (fun a b => (catAP (RT := RT) (H := H)).run (a, b)))
    (so : EvenProg.TraceOpsL code act (EvenProg.inPC T X (eraseDecorated P₀))
      (EvenProg.outPC T X (eraseDecorated P₀)) (eraseDecorated P₀) (ALZ z) (HoutL z) carriesC isIslandC (fun _ => True)
      (fun σ : (ALZ z).Sel => SmallToks LW JB (tm z σ)) (fun σ : (ALZ z).Sel => ntok (tm z σ)) Kn C C' T.σ y c)
    (hfl : EvenProg.FlowIL code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
      (eraseDecorated P₀) (ALZ z) (HoutL z) carriesC isIslandC C C' T.σ c y 0 1 1 1 ((ALZ z).lit []))
    (hCw : Cw = walkFoldCL RT Tb LB H K0 (EvenProg.progOutC leafRP) (EvenProg.progOutE leafRP)
      (EvenProg.progOutC islandColP) (EvenProg.progOutE islandColP) * (K1 + 1 + 1) ^ walkFoldEL RT Tb LB H K0
        (EvenProg.progOutC leafRP) (EvenProg.progOutE leafRP) (EvenProg.progOutC islandColP)
        (EvenProg.progOutE islandColP))
    (hew : ew = walkFoldEL RT Tb LB H K0 (EvenProg.progOutC leafRP) (EvenProg.progOutE leafRP)
      (EvenProg.progOutC islandColP) (EvenProg.progOutE islandColP))
    (hLW : LW ≤ 3 * ((wenvLBits Tb LB Gl R₀ H d).size e + K1) + K0)
    (hJB : Nat.size JB ≤ (wenvLBits Tb LB Gl R₀ H d).size e + K1)
    (hKn : Kn ≤ 20 * ((wenvLBits Tb LB Gl R₀ H d).size e + K1) + 6) (hact1 : ∀ t, act t 1 = 1)
    (hact' : ∀ g, act 1 g = g)
    (hmv₀ : ∀ l, (ALZ z).move 1 l ((ALZ z).lit []) = (ALZ z).lit [])
    (hone : EvenProg.CompRelifts code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated
      P₀))
      (eraseDecorated P₀) (ALZ z) (HoutL z) carriesC isIslandC (fun _ => True) C C' T.σ)
    (v₀ : RowVisit R₀.signature H Z (fun z => (ALZ z).Sel) d) (hv₀ : v₀.node = c) (hoff₀ : v₀.off = 0)
    (hρ₀ : v₀.ρ = 1) (hy₀ : v₀.y z = y) (hσ₀ : v₀.σ z = (ALZ z).lit []) :
    (∀ (v : RowVisit R₀.signature H Z (fun z => (ALZ z).Sel) d) (q : ℕ),
      RowVisitsAt code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
        (eraseDecorated P₀) (ALZ) HoutL carriesC isIslandC v₀ v q →
      ∃ (vb : ℕ) (st : LiftSt H RT.Perms) (σ : (ALZ z).Sel),
        (tdVisitFrameP Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC eI
            envInP X letterP letter_run code code₀ mvProgram Cw ew).run ((x, y), EvenProg.rootAt q v.node) =
          (0, EvenProg.rootAt q v.node, vb, v.off, st, encTyped T un e.2.1.2 (tm z σ)) ∧
        EvenProg.VisitAt (EvenProg.inPC T X (eraseDecorated P₀)) (ALZ) v₀ z (fun _ => True) y v q vb st σ ∧
        EvenProg.FlowIL code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
          (eraseDecorated P₀) (ALZ z) (HoutL z) carriesC isIslandC C C' T.σ v.node (EvenProg.yseg y vb v.node) v.off
          st.1 st.2.1 st.2.2 σ) ∧
      ∀ p, (∀ (v : RowVisit R₀.signature H Z (fun z => (ALZ z).Sel) d) (q : ℕ),
        RowVisitsAt code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
          (eraseDecorated P₀) (ALZ) HoutL carriesC isIslandC v₀ v q → EvenProg.rootAt q v.node ≠ p) →
        (tdVisitFrameP Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC eI
            envInP X letterP letter_run code code₀ mvProgram Cw ew).run ((x, y), p) = EvenProg.idleFrame RT H := by
  subst hv₀
  have hc : e.1.1.1 = v₀.node.tokens := by
    rw [← he, EvenProg.envLP_run]
  have hinit : (tdStartProgram Tb LB Gl R₀ H d T un).run e =
      ([(0, EvenProg.rootAt 0 v₀.node, 0, v₀.off, ((1, 1, 1) : LiftSt H RT.Perms),
        encTyped T un e.2.1.2 (tm z ((ALZ z).lit [])))], []) := by
    rw [tdStartProgram_run, hc, hoff₀]
    simp only [EvenProg.rootAt, Nat.zero_add]
    rw [hlit z]
    rfl
  obtain ⟨hlay, h₀, hfl₀, hus, hfold⟩ := tdWalk_fold_alg Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP
    islandColP islandTokProgram carriesC X letterP letter_run code code₀ mvProgram A tm hlit K0 K1 Cw ew y v₀.node P₀ b hy e
    he z HoutL HL isIslandC hisl C C' lv ops so hfl hCw hew hLW hJB hKn hmv₀ hone v₀ rfl hoff₀ hρ₀ hy₀ hσ₀
  have hframe : ∀ p, (tdVisitFrameP Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram
      carriesC eI envInP X letterP letter_run code code₀ mvProgram Cw ew).run ((x, y), p) =
      (EvenProg.visitFrameP (aToksBits RT H) Tb LB (wenvLBits Tb LB Gl R₀ H d) act (EvenProg.tagELP Tb LB Gl R₀ H d)
        (EvenProg.startELP Tb LB Gl R₀ H d) (EvenProg.nVELP Tb LB Gl R₀ H d) (EvenProg.iLELP Tb LB Gl R₀ H d)
        (EvenProg.islELP Tb LB Gl R₀ H d islandTokProgram) (EvenProg.occELP Tb LB Gl R₀ H d carriesC)
        (EvenProg.liftInPP (EvenProg.elLRecs Tb LB Gl R₀ H d)) (EvenProg.liftOutPP (EvenProg.elLRecs Tb LB Gl R₀ H d))
        (EvenProg.liftTopProgram (EvenProg.elLRecs Tb LB Gl R₀ H d)) mvProgram leafRP leafOP
        islandColP (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termTakeProgram RT))
        (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termDropProgram RT)) (catAP (RT := RT) (H := H)) ((default : EL), ([], []))
        Cw ew).run (((e, ([(0, EvenProg.rootAt 0 v₀.node, 0, v₀.off, ((1, 1, 1) : LiftSt H RT.Perms),
          encTyped T un e.2.1.2 (tm z ((ALZ z).lit [])))], [])), (tdFuelProgram Tb LB Gl R₀ H d).run e), p) := by
    intro p
    simp only [tdVisitFrameP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, henv, he,
      hinit]
  refine ⟨fun v q hv => ?_, fun p hp => ?_⟩
  · rw [hframe]
    exact EvenProg.visitFrameP_run_visit_fl (aToksBits RT H) Tb LB (wenvLBits Tb LB Gl R₀ H d)
      act (EvenProg.tagELP Tb LB Gl R₀ H d) (EvenProg.startELP Tb LB Gl R₀ H d) (EvenProg.nVELP Tb LB Gl R₀ H d)
      (EvenProg.iLELP Tb LB Gl R₀ H d) (EvenProg.islELP Tb LB Gl R₀ H d islandTokProgram)
      (EvenProg.occELP Tb LB Gl R₀ H d carriesC) (EvenProg.liftInPP (EvenProg.elLRecs Tb LB Gl R₀ H d))
      (EvenProg.liftOutPP (EvenProg.elLRecs Tb LB Gl R₀ H d)) (EvenProg.liftTopProgram (EvenProg.elLRecs Tb LB Gl R₀ H d))
      mvProgram leafRP leafOP islandColP
      (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termTakeProgram RT)) (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termDropProgram RT))
      (catAP (RT := RT) (H := H)) ((default : EL), ([], [])) Cw ew e hlay lv ops hact1 hact' hone h₀
      (by rw [hoff₀]; exact hfl₀) _ hus hfold hv
  · rw [hframe]
    exact EvenProg.visitFrameProgram_run_idle (aToksBits RT H) Tb LB (wenvLBits Tb LB Gl R₀ H d)
      act (EvenProg.tagELP Tb LB Gl R₀ H d) (EvenProg.startELP Tb LB Gl R₀ H d) (EvenProg.nVELP Tb LB Gl R₀ H d)
      (EvenProg.iLELP Tb LB Gl R₀ H d) (EvenProg.islELP Tb LB Gl R₀ H d islandTokProgram)
      (EvenProg.occELP Tb LB Gl R₀ H d carriesC) (EvenProg.liftInPP (EvenProg.elLRecs Tb LB Gl R₀ H d))
      (EvenProg.liftOutPP (EvenProg.elLRecs Tb LB Gl R₀ H d)) (EvenProg.liftTopProgram (EvenProg.elLRecs Tb LB Gl R₀ H d))
      mvProgram leafRP leafOP islandColP
      (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termTakeProgram RT)) (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termDropProgram RT))
      (catAP (RT := RT) (H := H)) ((default : EL), ([], [])) Cw ew e hlay lv ops hact1 hact' hone h₀
      (by rw [hoff₀]; exact hfl₀) _ hfold p hp

/-- **The program of the frame of a node returns the frame of the node at the token of its root, and the idle frame at
the other tokens** (Lemmas 14.36 and 14.37): on an input whose expression `c`, decorated program `P₀` and base
are read
off by `envInP` with a tuple of at most the number of variables of `c`, under the hypotheses of the program of an entry
at the reading of a tuple `z` (`lv`, `ops`, `so`, the condition of the walk at the root and the cap), at the token of
the root of every node reached from a root node at the expression, the offset `0`, the right lift `1`, the tuple and the
empty word, the program returns the frame of kind `0` of the node (`EvenProg.visitFrameP_run_visit`), and at a token
that is the root of no such node the idle frame (`EvenProg.visitFrameProgram_run_idle`). -/
theorem tdVisitFrameP_frames_alg (hlit : ∀ z, tm z ((ALZ z).lit []) = DecoSel.lit (retypeSel T readers hreaders []))
    (K0 K1 Cw ew : ℕ) (x : I) (y : List (Fin d)) (c : CExpr R₀.signature)
    (P₀ : DecoProgram) (b : EvenProg.TDBase Tb Gl) (henv : envInP.run (x, y) = (((c, P₀), y), b))
    (hy : y.length ≤ nVars c) (e : EL)
    (he : (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e) (z : Z)
    (HoutL : (z : Z) → CExpr R₀.signature → List (Fin d) → ℕ → H → (ALZ z).Sel → (ALZ z).Sel)
    (HL : CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → (ALZ z).Sel → Fin M.blocks → Tb.Entry)
    (isIslandC : CExpr R₀.signature → Bool)
    (hisl : ∀ s : CExpr R₀.signature, islandTokProgram.run s.tokens = isIslandC s)
    (C : CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → (ALZ z).Sel → Prop)
    (C' : CExpr R₀.signature → List (Fin d) → ℕ → H → (ALZ z).Sel → Prop) {LW JB Kn : ℕ}
    (lv : EvenProg.WalkLeavesL code act (EvenProg.inPC T X (eraseDecorated P₀))
      (EvenProg.outPC T X (eraseDecorated P₀)) (eraseDecorated P₀) (ALZ z) (HoutL z) Tb HL carriesC isIslandC
      (fun σ : (ALZ z).Sel => encTyped T un e.2.1.2 (tm z σ)) (fun _ => True) C C' y
      (fun p yv off h σ => leafRP.run (e, (0, p, yv, off, h, σ)))
      (fun p yv off h σ => leafOP.run (e, (5, p, yv, off, h, σ)))
      (fun p yv off h σ sv => islandColP.run (e, ((10, p, yv, off, h, σ), sv))) c)
    (ops : EvenProg.WalkOpsL act (ALZ z) (HoutL z) (fun σ : (ALZ z).Sel => encTyped T un e.2.1.2 (tm z σ))
      (fun _ => True) T.σ (fun σ k => (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termTakeProgram RT)).run (e, (σ, k)))
      (fun σ k => (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termDropProgram RT)).run (e, (σ, k)))
      (fun g l τ => mvProgram.run (e, (g, (l, τ))))
      (fun a b => (catAP (RT := RT) (H := H)).run (a, b)))
    (so : EvenProg.TraceOpsL code act (EvenProg.inPC T X (eraseDecorated P₀))
      (EvenProg.outPC T X (eraseDecorated P₀)) (eraseDecorated P₀) (ALZ z) (HoutL z) carriesC isIslandC (fun _ => True)
      (fun σ : (ALZ z).Sel => SmallToks LW JB (tm z σ)) (fun σ : (ALZ z).Sel => ntok (tm z σ)) Kn C C' T.σ y c)
    (hfl : EvenProg.FlowIL code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
      (eraseDecorated P₀) (ALZ z) (HoutL z) carriesC isIslandC C C' T.σ c y 0 1 1 1 ((ALZ z).lit []))
    (hCw : Cw = walkFoldCL RT Tb LB H K0 (EvenProg.progOutC leafRP) (EvenProg.progOutE leafRP)
      (EvenProg.progOutC islandColP) (EvenProg.progOutE islandColP) * (K1 + 1 + 1) ^ walkFoldEL RT Tb LB H K0
        (EvenProg.progOutC leafRP) (EvenProg.progOutE leafRP) (EvenProg.progOutC islandColP)
        (EvenProg.progOutE islandColP))
    (hew : ew = walkFoldEL RT Tb LB H K0 (EvenProg.progOutC leafRP) (EvenProg.progOutE leafRP)
      (EvenProg.progOutC islandColP) (EvenProg.progOutE islandColP))
    (hLW : LW ≤ 3 * ((wenvLBits Tb LB Gl R₀ H d).size e + K1) + K0)
    (hJB : Nat.size JB ≤ (wenvLBits Tb LB Gl R₀ H d).size e + K1)
    (hKn : Kn ≤ 20 * ((wenvLBits Tb LB Gl R₀ H d).size e + K1) + 6) (hact1 : ∀ t, act t 1 = 1)
    (hact' : ∀ g, act 1 g = g)
    (hmv₀ : ∀ l, (ALZ z).move 1 l ((ALZ z).lit []) = (ALZ z).lit [])
    (hone : EvenProg.CompRelifts code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated
      P₀))
      (eraseDecorated P₀) (ALZ z) (HoutL z) carriesC isIslandC (fun _ => True) C C' T.σ)
    (v₀ : RowVisit R₀.signature H Z (fun z => (ALZ z).Sel) d) (hv₀ : v₀.node = c) (hoff₀ : v₀.off = 0)
    (hρ₀ : v₀.ρ = 1) (hy₀ : v₀.y z = y) (hσ₀ : v₀.σ z = (ALZ z).lit []) :
    (∀ (v : RowVisit R₀.signature H Z (fun z => (ALZ z).Sel) d) (q : ℕ),
      RowVisitsAt code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
        (eraseDecorated P₀) (ALZ) HoutL carriesC isIslandC v₀ v q →
      ∃ (vb : ℕ) (st : LiftSt H RT.Perms) (σ : (ALZ z).Sel),
        (tdVisitFrameP Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC eI
            envInP X letterP letter_run code code₀ mvProgram Cw ew).run ((x, y), EvenProg.rootAt q v.node) =
          (0, EvenProg.rootAt q v.node, vb, v.off, st, encTyped T un e.2.1.2 (tm z σ)) ∧
        EvenProg.VisitAt (EvenProg.inPC T X (eraseDecorated P₀)) (ALZ) v₀ z (fun _ => True) y v q vb st σ) ∧
      ∀ p, (∀ (v : RowVisit R₀.signature H Z (fun z => (ALZ z).Sel) d) (q : ℕ),
        RowVisitsAt code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
          (eraseDecorated P₀) (ALZ) HoutL carriesC isIslandC v₀ v q → EvenProg.rootAt q v.node ≠ p) →
        (tdVisitFrameP Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC eI
            envInP X letterP letter_run code code₀ mvProgram Cw ew).run ((x, y), p) = EvenProg.idleFrame RT H := by
  obtain ⟨h₁, h₂⟩ := tdVisitFrameP_frames_fl_alg Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP
    islandTokProgram carriesC eI envInP X letterP letter_run code code₀ mvProgram A tm hlit K0 K1 Cw ew x y c P₀ b henv hy
    e he z HoutL HL isIslandC hisl C C' lv ops so hfl hCw hew hLW hJB hKn hact1 hact' hmv₀ hone v₀ hv₀ hoff₀ hρ₀ hy₀ hσ₀
  refine ⟨fun v q hv => ?_, h₂⟩
  obtain ⟨vb, st, σ, h₃, h₄, -⟩ := h₁ v q hv
  exact ⟨vb, st, σ, h₃, h₄⟩

/-- **The program of the data of a node returns the data of the node at the token of its root**
(Lemmas 14.36 and 14.37): on an input whose expression `c`, decorated program `P₀` and base are read
off by `envInP` with
a tuple of at most the number of variables of `c`, where on the environment `e` of the walk at the lifts the leaf
programs compute the leaf functions of the walk at the reading of a tuple `z` (`lv`), the term operations of the
annotated tokens are those of the typed terms (`ops`), the traces stay small (`so`), the condition of the walk holds at
the root and the cap is that of the program of an entry, at the token of the root of every node reached from a root
node at the expression, the offset `0`, the right lift `1`, the tuple and the empty word, the program returns the part
of the tuple, the offset, the right lift and the input selection of the node. -/
theorem tdVisitDataP_run_visit_alg (hlit : ∀ z, tm z ((ALZ z).lit []) = DecoSel.lit (retypeSel T readers hreaders []))
    (K0 K1 Cw ew : ℕ) (x : I) (y : List (Fin d)) (c : CExpr R₀.signature)
    (P₀ : DecoProgram) (b : EvenProg.TDBase Tb Gl) (henv : envInP.run (x, y) = (((c, P₀), y), b))
    (hy : y.length ≤ nVars c) (e : EL)
    (he : (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e) (z : Z)
    (HoutL : (z : Z) → CExpr R₀.signature → List (Fin d) → ℕ → H → (ALZ z).Sel → (ALZ z).Sel)
    (HL : CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → (ALZ z).Sel → Fin M.blocks → Tb.Entry)
    (isIslandC : CExpr R₀.signature → Bool)
    (hisl : ∀ s : CExpr R₀.signature, islandTokProgram.run s.tokens = isIslandC s)
    (C : CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → (ALZ z).Sel → Prop)
    (C' : CExpr R₀.signature → List (Fin d) → ℕ → H → (ALZ z).Sel → Prop) {LW JB Kn : ℕ}
    (lv : EvenProg.WalkLeavesL code act (EvenProg.inPC T X (eraseDecorated P₀))
      (EvenProg.outPC T X (eraseDecorated P₀)) (eraseDecorated P₀) (ALZ z) (HoutL z) Tb HL carriesC isIslandC
      (fun σ : (ALZ z).Sel => encTyped T un e.2.1.2 (tm z σ)) (fun _ => True) C C' y
      (fun p yv off h σ => leafRP.run (e, (0, p, yv, off, h, σ)))
      (fun p yv off h σ => leafOP.run (e, (5, p, yv, off, h, σ)))
      (fun p yv off h σ sv => islandColP.run (e, ((10, p, yv, off, h, σ), sv))) c)
    (ops : EvenProg.WalkOpsL act (ALZ z) (HoutL z) (fun σ : (ALZ z).Sel => encTyped T un e.2.1.2 (tm z σ))
      (fun _ => True) T.σ (fun σ k => (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termTakeProgram RT)).run (e, (σ, k)))
      (fun σ k => (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termDropProgram RT)).run (e, (σ, k)))
      (fun g l τ => mvProgram.run (e, (g, (l, τ))))
      (fun a b => (catAP (RT := RT) (H := H)).run (a, b)))
    (so : EvenProg.TraceOpsL code act (EvenProg.inPC T X (eraseDecorated P₀))
      (EvenProg.outPC T X (eraseDecorated P₀)) (eraseDecorated P₀) (ALZ z) (HoutL z) carriesC isIslandC (fun _ => True)
      (fun σ : (ALZ z).Sel => SmallToks LW JB (tm z σ)) (fun σ : (ALZ z).Sel => ntok (tm z σ)) Kn C C' T.σ y c)
    (hfl : EvenProg.FlowIL code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
      (eraseDecorated P₀) (ALZ z) (HoutL z) carriesC isIslandC C C' T.σ c y 0 1 1 1 ((ALZ z).lit []))
    (hCw : Cw = walkFoldCL RT Tb LB H K0 (EvenProg.progOutC leafRP) (EvenProg.progOutE leafRP)
      (EvenProg.progOutC islandColP) (EvenProg.progOutE islandColP) * (K1 + 1 + 1) ^ walkFoldEL RT Tb LB H K0
        (EvenProg.progOutC leafRP) (EvenProg.progOutE leafRP) (EvenProg.progOutC islandColP)
        (EvenProg.progOutE islandColP))
    (hew : ew = walkFoldEL RT Tb LB H K0 (EvenProg.progOutC leafRP) (EvenProg.progOutE leafRP)
      (EvenProg.progOutC islandColP) (EvenProg.progOutE islandColP))
    (hLW : LW ≤ 3 * ((wenvLBits Tb LB Gl R₀ H d).size e + K1) + K0)
    (hJB : Nat.size JB ≤ (wenvLBits Tb LB Gl R₀ H d).size e + K1)
    (hKn : Kn ≤ 20 * ((wenvLBits Tb LB Gl R₀ H d).size e + K1) + 6) (hact1 : ∀ t, act t 1 = 1)
    (hact' : ∀ g, act 1 g = g)
    (hmv₀ : ∀ l, (ALZ z).move 1 l ((ALZ z).lit []) = (ALZ z).lit [])
    (hone : EvenProg.CompRelifts code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated
      P₀))
      (eraseDecorated P₀) (ALZ z) (HoutL z) carriesC isIslandC (fun _ => True) C C' T.σ)
    (v₀ : RowVisit R₀.signature H Z (fun z => (ALZ z).Sel) d) (hv₀ : v₀.node = c) (hoff₀ : v₀.off = 0)
    (hρ₀ : v₀.ρ = 1) (hy₀ : v₀.y z = y) (hσ₀ : v₀.σ z = (ALZ z).lit [])
    {v : RowVisit R₀.signature H Z (fun z => (ALZ z).Sel) d} {q : ℕ}
    (hv : RowVisitsAt code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
      (eraseDecorated P₀) (ALZ) HoutL carriesC isIslandC v₀ v q) :
    (tdVisitDataP Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC eI envInP X
        letterP letter_run code code₀ mvProgram Cw ew).run ((x, y), EvenProg.rootAt q v.node) =
      (v.y z, v.off, v.ρ, encTyped T un e.2.1.2 (tm z (v.σ z))) := by
  obtain ⟨vb, st, σ, hfrP, hvis⟩ := (tdVisitFrameP_frames_alg Tb LB Gl R₀ H d T readers hreaders un hun act leafRP
    leafOP islandColP islandTokProgram carriesC eI envInP X letterP letter_run code code₀ mvProgram A tm hlit K0 K1 Cw ew x y c
    P₀ b henv hy e he z HoutL HL isIslandC hisl C C' lv ops so hfl hCw hew hLW hJB hKn hact1 hact' hmv₀ hone v₀ hv₀
      hoff₀ hρ₀ hy₀
    hσ₀).1 v q hv
  subst hv₀
  have hlay := EvenProg.walkLayoutL_envL (T := Tb) (LB := LB) (Gl := Gl) (TL := T) (X := X) (letterP := letterP)
    (letter_run := letter_run) (code := code) (act := act) (code₀ := code₀) v₀.node P₀ y b carriesC isIslandC
    islandTokProgram hisl
  rw [he] at hlay
  have hys : (EvenProg.ysELP Tb LB Gl R₀ H d).run (e, (EvenProg.rootAt q v.node, vb)) = v.y z := by
    rw [← he, EvenProg.ysELP_root v₀.node P₀ y b hvis.1, hvis.2.2.2.2]
  have hsel := EvenProg.VisitAt.input hlay ops hvis
  have henvP : ((EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).comp envInP).run (x, y) = e := by
    rw [Program.comp_run, henv, he]
  unfold tdVisitDataP
  simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run]
  rw [hfrP]
  simp only [← Program.comp_run, henvP]
  rw [hys, EvenProg.liftMvIP_run, hsel, hvis.2.1]

/-- **The untyped selected word of the first letters of an input at the lifts, as a program**: the first `Kd` letters of
the selected word of the typed term, with no bound on its length (`tdDenLP`). -/
theorem tdDenLP_run_take {K : ℕ} (hK : 1 ≤ K) (DT : DecoReading RT) (lens : List ℕ) (vals : List RT.Perms) (e : EL)
    (hctx : e.2.2.1.1.1 = (PT, lens, vals)) (hC : EvenProg.DCtx.Fits (PT, lens, vals) DT)
    (hsl : ∀ j, e.2.2.1.1.2.1.getD j EvenProg.emptySlots = EvenProg.wordSlots K DT (PT.word j))
    (tab : List (H × H)) (σ : DecoSel RT RT.Perms) (hσ : EvenProg.NoDupRef σ) (Kd : ℕ)
    (eSl : BitEncoding (Σ a : Fin R₀.letters, Fin (readers a))) :
    (tdDenLP Tb LB Gl R₀ d readers un hun eSl Kd).run (e, encTyped T un tab σ) =
      untypeSel readers un hun ((DecoSel.den PT DT σ).take Kd) := by
  simp only [tdDenLP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    EvenProg.elBaseProgram_run, CoreProg.mapWithProgram_run, CoreProg.entProgram_run, constant_run, EvenProg.denPrefixProgram_run,
    mapFramedList_run, hctx]
  rw [show (encTyped T un tab σ).map (fun a => a.1) = σ.tokens from map_fst_encTyped T un tab σ,
    EvenProg.denPrefix_tokens PT DT hK lens vals hC _ hsl σ hσ Kd]
  rfl


/-- **The legs of the node at a token, as a program** (Lemma 14.36: the readings at the local legs of a box): at
the frame
of kind `0` of a node at the token, its code `j` when `j < By` and the slot of the letter `j - By` of the first `Kd`
letters of its input selection otherwise (`legValue`); `dflt` at the idle frame. -/
def tdLegP (Cw ew By Kd rV : ℕ) (hd : d ≤ rV) (hs : Fintype.card (Σ a : Fin R₀.letters, Fin (readers a)) ≤ rV)
    (dflt : Fin rV) (eSl : BitEncoding (Σ a : Fin R₀.letters, Fin (readers a))) :
    Program (((I × List (Fin d)) × ℕ) × ℕ) (Fin rV) (prodBitEncoding XT NB) (finBitEncoding rV) :=
  let J := prodBitEncoding XT NB
  let pp : Program _ ((I × List (Fin d)) × ℕ) J XT := projectFirst _ _
  let j : Program _ ℕ J NB := projectSecond _ _
  let fr : Program _ (WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H)))) J
      (wgFrBits (liftStBits RT H) (aToksBits RT H)) :=
    (tdVisitFrameP Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC eI
      envInP X letterP letter_run code code₀ mvProgram Cw ew).comp pp
  let dat : Program _ (List (Fin d) × ℕ × H × List (Tok RT × (H × H))) J VDB :=
    (tdVisitDataP Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC eI envInP X
      letterP letter_run code code₀ mvProgram Cw ew).comp pp
  let e : Program _ EL J ELB :=
    ((EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).comp envInP).comp ((projectFirst _ _).comp pp)
  let ys : Program _ (List (Fin rV)) J (listBitEncoding (finBitEncoding rV)) :=
    (mapFramedList (ofFiniteDomain (finBitEncoding d) (finBitEncoding rV) (Fin.castLE hd))).comp
      ((projectFirst _ _).comp dat)
  let σs : Program _ (List (Tok RT × (H × H))) J (aToksBits RT H) :=
    (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp dat))
  let sl : Program _ (List (Fin rV)) J (listBitEncoding (finBitEncoding rV)) :=
    (mapFramedList (ofFiniteDomain eSl (finBitEncoding rV) (slotLegCode hs))).comp
      ((tdDenLP Tb LB Gl R₀ d readers un hun eSl Kd).comp (e.fanout σs))
  ifProgram (EvenProg.isNatProgram ((projectFirst _ _).comp fr) 0)
    (ifProgram (EvenProg.ltP j (constant _ NB By)) (EvenProg.getDP j ys dflt)
      (EvenProg.getDP (EvenProg.subP j (constant _ NB By)) sl dflt))
    (constant _ _ dflt)

/-- **The program of the legs returns the legs of the node at the token of its root** (Lemma 14.36),
under the hypotheses
of `tdVisitFrameP_frames_alg`, with the environment carrying the typed program `PT` fitting the reading `DZ z` with its
slot data. -/
theorem tdLegP_run_visit_alg (hlit : ∀ z, tm z ((ALZ z).lit []) = DecoSel.lit (retypeSel T readers hreaders []))
    (hdenT : ∀ z σ, (ALZ z).den σ = untypeSel readers un hun (DecoSel.den PT (DZ z) (tm z σ)))
    (hnd : ∀ z σ, EvenProg.NoDupRef (tm z σ)) {K : ℕ} (hK : 1 ≤ K) (lens : List ℕ) (vals : List RT.Perms)
    (By Kd rV : ℕ) (hd : d ≤ rV) (hs : Fintype.card (Σ a : Fin R₀.letters, Fin (readers a)) ≤ rV) (dflt : Fin rV)
    (eSl : BitEncoding (Σ a : Fin R₀.letters, Fin (readers a))) (K0 K1 Cw ew : ℕ) (x : I) (y : List (Fin d))
    (c : CExpr R₀.signature)
    (P₀ : DecoProgram) (b : EvenProg.TDBase Tb Gl) (henv : envInP.run (x, y) = (((c, P₀), y), b))
    (hy : y.length ≤ nVars c) (e : EL)
    (he : (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e) (z : Z)
    (HoutL : (z : Z) → CExpr R₀.signature → List (Fin d) → ℕ → H → (ALZ z).Sel → (ALZ z).Sel)
    (HL : CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → (ALZ z).Sel → Fin M.blocks → Tb.Entry)
    (isIslandC : CExpr R₀.signature → Bool)
    (hisl : ∀ s : CExpr R₀.signature, islandTokProgram.run s.tokens = isIslandC s)
    (C : CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → (ALZ z).Sel → Prop)
    (C' : CExpr R₀.signature → List (Fin d) → ℕ → H → (ALZ z).Sel → Prop) {LW JB Kn : ℕ}
    (lv : EvenProg.WalkLeavesL code act (EvenProg.inPC T X (eraseDecorated P₀))
      (EvenProg.outPC T X (eraseDecorated P₀)) (eraseDecorated P₀) (ALZ z) (HoutL z) Tb HL carriesC isIslandC
      (fun σ : (ALZ z).Sel => encTyped T un e.2.1.2 (tm z σ)) (fun _ => True) C C' y
      (fun p yv off h σ => leafRP.run (e, (0, p, yv, off, h, σ)))
      (fun p yv off h σ => leafOP.run (e, (5, p, yv, off, h, σ)))
      (fun p yv off h σ sv => islandColP.run (e, ((10, p, yv, off, h, σ), sv))) c)
    (ops : EvenProg.WalkOpsL act (ALZ z) (HoutL z) (fun σ : (ALZ z).Sel => encTyped T un e.2.1.2 (tm z σ))
      (fun _ => True) T.σ (fun σ k => (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termTakeProgram RT)).run (e, (σ, k)))
      (fun σ k => (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termDropProgram RT)).run (e, (σ, k)))
      (fun g l τ => mvProgram.run (e, (g, (l, τ))))
      (fun a b => (catAP (RT := RT) (H := H)).run (a, b)))
    (so : EvenProg.TraceOpsL code act (EvenProg.inPC T X (eraseDecorated P₀))
      (EvenProg.outPC T X (eraseDecorated P₀)) (eraseDecorated P₀) (ALZ z) (HoutL z) carriesC isIslandC (fun _ => True)
      (fun σ : (ALZ z).Sel => SmallToks LW JB (tm z σ)) (fun σ : (ALZ z).Sel => ntok (tm z σ)) Kn C C' T.σ y c)
    (hfl : EvenProg.FlowIL code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
      (eraseDecorated P₀) (ALZ z) (HoutL z) carriesC isIslandC C C' T.σ c y 0 1 1 1 ((ALZ z).lit []))
    (hCw : Cw = walkFoldCL RT Tb LB H K0 (EvenProg.progOutC leafRP) (EvenProg.progOutE leafRP)
      (EvenProg.progOutC islandColP) (EvenProg.progOutE islandColP) * (K1 + 1 + 1) ^ walkFoldEL RT Tb LB H K0
        (EvenProg.progOutC leafRP) (EvenProg.progOutE leafRP) (EvenProg.progOutC islandColP)
        (EvenProg.progOutE islandColP))
    (hew : ew = walkFoldEL RT Tb LB H K0 (EvenProg.progOutC leafRP) (EvenProg.progOutE leafRP)
      (EvenProg.progOutC islandColP) (EvenProg.progOutE islandColP))
    (hLW : LW ≤ 3 * ((wenvLBits Tb LB Gl R₀ H d).size e + K1) + K0)
    (hJB : Nat.size JB ≤ (wenvLBits Tb LB Gl R₀ H d).size e + K1)
    (hKn : Kn ≤ 20 * ((wenvLBits Tb LB Gl R₀ H d).size e + K1) + 6) (hact1 : ∀ t, act t 1 = 1)
    (hact' : ∀ g, act 1 g = g)
    (hmv₀ : ∀ l, (ALZ z).move 1 l ((ALZ z).lit []) = (ALZ z).lit [])
    (hone : EvenProg.CompRelifts code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated
      P₀))
      (eraseDecorated P₀) (ALZ z) (HoutL z) carriesC isIslandC (fun _ => True) C C' T.σ)
    (v₀ : RowVisit R₀.signature H Z (fun z => (ALZ z).Sel) d) (hv₀ : v₀.node = c) (hoff₀ : v₀.off = 0)
    (hρ₀ : v₀.ρ = 1) (hy₀ : v₀.y z = y) (hσ₀ : v₀.σ z = (ALZ z).lit [])
    (hctx : e.2.2.1.1.1 = (PT, lens, vals)) (hC : EvenProg.DCtx.Fits (PT, lens, vals) (DZ z))
    (hsl : ∀ j, e.2.2.1.1.2.1.getD j EvenProg.emptySlots = EvenProg.wordSlots K (DZ z) (PT.word j))
    {v : RowVisit R₀.signature H Z (fun z => (ALZ z).Sel) d} {q : ℕ}
    (hv : RowVisitsAt code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
      (eraseDecorated P₀) (ALZ) HoutL carriesC isIslandC v₀ v q) (j : ℕ) :
    (tdLegP Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC eI envInP X
        letterP letter_run code code₀ mvProgram Cw ew By Kd rV hd hs dflt eSl).run (((x, y), EvenProg.rootAt q v.node), j) =
      legValue By rV hd hs dflt (v.y z) (((ALZ z).den (v.σ z)).take Kd) j := by
  obtain ⟨vb, st, σ, hfr, -⟩ := (tdVisitFrameP_frames_alg Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP
    islandColP islandTokProgram carriesC eI envInP X letterP letter_run code code₀ mvProgram A tm hlit K0 K1 Cw ew x y c
    P₀ b henv hy e he z HoutL HL isIslandC hisl C C' lv ops so hfl hCw hew hLW hJB hKn hact1 hact' hmv₀ hone v₀ hv₀
      hoff₀ hρ₀ hy₀
    hσ₀).1 v q hv
  have hdat := tdVisitDataP_run_visit_alg Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP
    islandTokProgram carriesC eI envInP X letterP letter_run code code₀ mvProgram A tm hlit K0 K1 Cw ew x y c P₀ b henv hy e he z
      HoutL
    HL isIslandC hisl C C' lv ops so hfl hCw hew hLW hJB hKn hact1 hact' hmv₀ hone v₀ hv₀ hoff₀ hρ₀ hy₀ hσ₀ hv
  have henvP : ((EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).comp envInP).run (x, y) = e := by
    rw [Program.comp_run, henv, he]
  have hden := tdDenLP_run_take Tb LB Gl R₀ H d T readers un hun PT hK (DZ z) lens vals e hctx hC hsl e.2.1.2
    (tm z (v.σ z)) (hnd z (v.σ z)) Kd eSl
  have hY : (ofFiniteDomain (finBitEncoding d) (finBitEncoding rV) (Fin.castLE hd)).run = Fin.castLE hd :=
    funext (ofFiniteDomain_run _ _ _)
  have hSl : (ofFiniteDomain eSl (finBitEncoding rV) (slotLegCode hs)).run =
      slotLegCode hs :=
    funext (ofFiniteDomain_run _ _ _)
  unfold tdLegP legValue
  simp only [ifProgram_run, EvenProg.isNatProgram_run, EvenProg.ltP_run, EvenProg.getDP_run, EvenProg.subP_run, Program.comp_run,
    Program.fanout_run, projectFirst_run, projectSecond_run, constant_run, mapFramedList_run, hY, hSl]
  simp only [hfr, hdat, decide_true, ↓reduceIte]
  simp only [← Program.comp_run, henvP, hden]
  rw [hdenT z (v.σ z)]
  by_cases hj : j < By <;> simp [hj, untypeSel, List.map_take]

/-- **At a token that is the root of no node reached from the root, the program of the legs returns `dflt`.** -/
theorem tdLegProgram_run_idle_alg (hlit : ∀ z, tm z ((ALZ z).lit []) = DecoSel.lit (retypeSel T readers hreaders []))
    (By Kd rV : ℕ) (hd : d ≤ rV)
    (hs : Fintype.card (Σ a : Fin R₀.letters, Fin (readers a)) ≤ rV) (dflt : Fin rV)
    (eSl : BitEncoding (Σ a : Fin R₀.letters, Fin (readers a))) (K0 K1 Cw ew : ℕ) (x : I) (y : List (Fin d))
    (c : CExpr R₀.signature)
    (P₀ : DecoProgram) (b : EvenProg.TDBase Tb Gl) (henv : envInP.run (x, y) = (((c, P₀), y), b))
    (hy : y.length ≤ nVars c) (e : EL)
    (he : (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e) (z : Z)
    (HoutL : (z : Z) → CExpr R₀.signature → List (Fin d) → ℕ → H → (ALZ z).Sel → (ALZ z).Sel)
    (HL : CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → (ALZ z).Sel → Fin M.blocks → Tb.Entry)
    (isIslandC : CExpr R₀.signature → Bool)
    (hisl : ∀ s : CExpr R₀.signature, islandTokProgram.run s.tokens = isIslandC s)
    (C : CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → (ALZ z).Sel → Prop)
    (C' : CExpr R₀.signature → List (Fin d) → ℕ → H → (ALZ z).Sel → Prop) {LW JB Kn : ℕ}
    (lv : EvenProg.WalkLeavesL code act (EvenProg.inPC T X (eraseDecorated P₀))
      (EvenProg.outPC T X (eraseDecorated P₀)) (eraseDecorated P₀) (ALZ z) (HoutL z) Tb HL carriesC isIslandC
      (fun σ : (ALZ z).Sel => encTyped T un e.2.1.2 (tm z σ)) (fun _ => True) C C' y
      (fun p yv off h σ => leafRP.run (e, (0, p, yv, off, h, σ)))
      (fun p yv off h σ => leafOP.run (e, (5, p, yv, off, h, σ)))
      (fun p yv off h σ sv => islandColP.run (e, ((10, p, yv, off, h, σ), sv))) c)
    (ops : EvenProg.WalkOpsL act (ALZ z) (HoutL z) (fun σ : (ALZ z).Sel => encTyped T un e.2.1.2 (tm z σ))
      (fun _ => True) T.σ (fun σ k => (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termTakeProgram RT)).run (e, (σ, k)))
      (fun σ k => (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termDropProgram RT)).run (e, (σ, k)))
      (fun g l τ => mvProgram.run (e, (g, (l, τ))))
      (fun a b => (catAP (RT := RT) (H := H)).run (a, b)))
    (so : EvenProg.TraceOpsL code act (EvenProg.inPC T X (eraseDecorated P₀))
      (EvenProg.outPC T X (eraseDecorated P₀)) (eraseDecorated P₀) (ALZ z) (HoutL z) carriesC isIslandC (fun _ => True)
      (fun σ : (ALZ z).Sel => SmallToks LW JB (tm z σ)) (fun σ : (ALZ z).Sel => ntok (tm z σ)) Kn C C' T.σ y c)
    (hfl : EvenProg.FlowIL code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
      (eraseDecorated P₀) (ALZ z) (HoutL z) carriesC isIslandC C C' T.σ c y 0 1 1 1 ((ALZ z).lit []))
    (hCw : Cw = walkFoldCL RT Tb LB H K0 (EvenProg.progOutC leafRP) (EvenProg.progOutE leafRP)
      (EvenProg.progOutC islandColP) (EvenProg.progOutE islandColP) * (K1 + 1 + 1) ^ walkFoldEL RT Tb LB H K0
        (EvenProg.progOutC leafRP) (EvenProg.progOutE leafRP) (EvenProg.progOutC islandColP)
        (EvenProg.progOutE islandColP))
    (hew : ew = walkFoldEL RT Tb LB H K0 (EvenProg.progOutC leafRP) (EvenProg.progOutE leafRP)
      (EvenProg.progOutC islandColP) (EvenProg.progOutE islandColP))
    (hLW : LW ≤ 3 * ((wenvLBits Tb LB Gl R₀ H d).size e + K1) + K0)
    (hJB : Nat.size JB ≤ (wenvLBits Tb LB Gl R₀ H d).size e + K1)
    (hKn : Kn ≤ 20 * ((wenvLBits Tb LB Gl R₀ H d).size e + K1) + 6) (hact1 : ∀ t, act t 1 = 1)
    (hact' : ∀ g, act 1 g = g)
    (hmv₀ : ∀ l, (ALZ z).move 1 l ((ALZ z).lit []) = (ALZ z).lit [])
    (hone : EvenProg.CompRelifts code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated
      P₀))
      (eraseDecorated P₀) (ALZ z) (HoutL z) carriesC isIslandC (fun _ => True) C C' T.σ)
    (v₀ : RowVisit R₀.signature H Z (fun z => (ALZ z).Sel) d) (hv₀ : v₀.node = c) (hoff₀ : v₀.off = 0)
    (hρ₀ : v₀.ρ = 1) (hy₀ : v₀.y z = y) (hσ₀ : v₀.σ z = (ALZ z).lit [])
    (p : ℕ) (hp : ∀ (v : RowVisit R₀.signature H Z (fun z => (ALZ z).Sel) d) (q : ℕ),
      RowVisitsAt code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
        (eraseDecorated P₀) (ALZ) HoutL carriesC isIslandC v₀ v q → EvenProg.rootAt q v.node ≠ p) (j : ℕ) :
    (tdLegP Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC eI envInP X
        letterP letter_run code code₀ mvProgram Cw ew By Kd rV hd hs dflt eSl).run (((x, y), p), j) = dflt := by
  have hfr := (tdVisitFrameP_frames_alg Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP
    islandTokProgram carriesC eI envInP X letterP letter_run code code₀ mvProgram A tm hlit K0 K1 Cw ew x y c P₀ b henv hy e he z
      HoutL
    HL isIslandC hisl C C' lv ops so hfl hCw hew hLW hJB hKn hact1 hact' hmv₀ hone v₀ hv₀ hoff₀ hρ₀ hy₀ hσ₀).2 p hp
  unfold tdLegP
  simp only [ifProgram_run, EvenProg.isNatProgram_run, Program.comp_run, projectFirst_run, constant_run]
  simp [hfr, EvenProg.idleFrame]


end Alg

section Typed

variable (PT : DecoProgram) {Z : Type} (DZ : Z → DecoReading RT) (hunlo : ∀ l a, un (T.lo l a) = a)
  (hS : T.ActsOnSorts readers hreaders act)
  (hconsZ : ∀ z (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den PT (DZ z) (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den PT (DZ z) (.ref a m b))).map un) (refLift T un PT (DZ z) a b))

/-- The selected words at the lifts as typed terms at the readings of the tuples. -/
local notation "ALZ" => fun z => liftSelTyped T readers hreaders un hun act PT (DZ z) hunlo hS (hconsZ z)

end Typed

end Visit

end SymPlGH.Record.Direct
