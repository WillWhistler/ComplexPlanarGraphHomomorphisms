module

public import SymPlGH.Even.Direct.LabelledTextLiftsProgram
public import SymPlGH.Even.Direct.Route.RouteTextFields

/-!
# The kinds of the labelled route with the readers at the cuts, as a program

Lemma 14.34 (the cut writer appends the pieces of the cuts after
the program of the drawing) and Lemma 14.35 in the labelled frame.

The word program of the drawing with the cuts of the circles is computed from the cuts and the state
(`CompileProg.compressWordsProgramC`). At every state with a closed expansion of its compressed expression with the
readers at the cuts, the kinds of the variables of the text of the labelled route with the readers at the cuts are the
kinds of the variables of the text at the lifts from the root lift (`ofFn_labelledKindOfC`), so a program lists them
from the state of a context and the cuts read from the context (`labelledKindProgramCI`,
`labelledKindProgramCI_run`). The expansion is closed
at every terminal state whose cuts are letters of their words and whose nodes are represented by their expressions
(`EvenDatumCore.routeCC_closed`, the first half of `routeCompileC_value`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CompileProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct

/-- **The word program of the drawing with the cuts of the circles**, input `(cuts, p)`: the cut writer at the table of
the addresses of the cuts, then the cut writer of the strand starts on the program with an empty word appended. -/
def compressWordsProgramC : Program (List (ℕ × ℕ) × MacroState) WordProgram circInB WPB :=
  let I := circInB
  let cuts : Program _ (List (ℕ × ℕ)) I (listBitEncoding (prodBitEncoding NB NB)) := projectFirst _ _
  let p : Program _ MacroState I MSB := projectSecond _ _
  let bound : Program _ ℕ I NB := drawingRaBoundProgram.comp p
  let circ : Program _ (DecoProgram × List (ℕ × ℕ × ℕ)) I cutOutB :=
    cutsProgram.comp ((drawingProgProgram.comp p).fanout
      ((cutTableProgram.comp (cuts.fanout bound)).fanout (cuts.fanout bound)))
  let ps : Program _ DecoProgram I decoProgramBits := (projectFirst _ _).comp circ
  let atbP : Program _ (List (ℕ × ℕ)) I tableB := drawingAddrProgram.comp p
  let strands : Program _ (List StrandStart) I (listBitEncoding (prodBitEncoding NB NB)) := labelStartsProgram.comp p
  let z : Program _ ℕ I NB := (lengthFramedList decoNodeBits).comp ps
  let psE : Program _ DecoProgram I decoProgramBits :=
    (appendFramedList decoNodeBits).comp (ps.fanout (constant I decoProgramBits [DecoNode.empty]))
  let cut : Program _ (DecoProgram × List (ℕ × ℕ × ℕ)) I cutOutB :=
    cutsProgram.comp (psE.fanout (atbP.fanout (strands.fanout z)))
  eraseProgram.comp ((projectFirst _ _).comp cut)

/-- **The program computes the word program of the drawing with the given cuts.** -/
theorem compressWordsProgramC_run (cuts : List (ℕ × ℕ)) (p : MacroState) :
    compressWordsProgramC.run (cuts, p) = compressWords (drawingProgCut fun _ => cuts) drawingAddr p := by
  have haddr : tableAddr (drawingAddrTable p) = drawingAddr p :=
    funext fun r => by rw [tableAddr_drawingAddrTable]; rfl
  have hcirc : cutStarts p.1.1.length (tableAddr (cutTable p.1.1.length cuts)) (drawingProg p) cuts =
      cutStarts p.1.1.length (drawingRa p) (drawingProg p) cuts := cutStarts_cutTable p cuts
  simp only [compressWordsProgramC, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    lengthFramedList_run, appendFramedList_run, constant_run, cutsProgram_run, cutTableProgram_run,
    drawingRaBoundProgram_run, drawingAddrProgram_run, labelStartsProgram_run, eraseProgram_run]
  have hdp : drawingProgProgram.run p = drawingProg p := rfl
  rw [hdp, hcirc, haddr]
  unfold compressWords compressDeco drawingProgCut
  rfl

end SymPlGH.Record.Direct.CompileProg

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (nameLetterProgram nameLetterProgram_run)

section Route

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ} (TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)) {L : ExactFieldPresentation}
  [StarRing L.K] {f : ℂ → L.K} {conj : L.K →+* L.K} (s : Letter → Equiv.Perm V)
  (C : EvenDatumCore K' e names dimOf) (T : ReplayTable L.K) (rail : Letter → Bool)
  (table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))
  (NT : NodeTables (C.datum f conj).signature) (cutsOf : MacroState → List (ℕ × ℕ))

/-- **The kinds of the variables of the labelled route with the readers at the cuts are the kinds of the variables of
the text at the lifts from the root lift `1`** (Lemmas 14.34 and 14.35), at every state whose
compressed expression with the readers at the cuts has a closed expansion. -/
theorem ofFn_labelledKindOfC (p : MacroState)
    (closed : ∃ e ps, CExpr.expandVars (C.routeExpansion f conj rail table) (EvenDatumCore.routeWordsC cutsOf p)
      (C.routeCC f conj T rail table NT cutsOf p) = some (⟨[], [], e⟩, ps)) :
    List.ofFn (labelledKindOfC TD s C T rail table NT cutsOf p) =
      (CExpr.liftVarKinds (R := C.datum f conj) (routeLifted TD f conj s) (C.routeExpansion f conj rail table)
        (EvenDatumCore.routeWordsC cutsOf p) (C.routeCC f conj T rail table NT cutsOf p) 1).map
          LabShape.kindIndex := by
  obtain ⟨e', ps, h⟩ := closed
  rw [← ofFn_liftKindAt_textSelect (R := C.datum f conj) (routeLifted TD f conj s) _ _ h 1, List.map_ofFn]
  rfl

/-- **The program of the kinds of the variables of the labelled route with the readers at the cuts, from a program of
the cuts of the context** (Lemmas 14.34 and 14.35): the cuts of the state of a context are read
from the context, as the program of Lemma 14.38 constructs the variables of the record, the starts at the cuts included,
from the input. -/
def labelledKindProgramCI {Context : Type} {contextBits : BitEncoding Context}
    (stP : Program Context MacroState contextBits macroStateBits)
    (cutsP : Program Context (List (ℕ × ℕ)) contextBits
      (listBitEncoding (prodBitEncoding CompileProg.NB CompileProg.NB)))
    {b : ℕ} (P : CompileProg.NodeTablePrograms NT b) :
    Program Context (List (Fin ((TD.datum f conj).letters + 1))) contextBits
      (kindListBits (TD.datum f conj).letters) :=
  (liftKindsProgram (R := C.datum f conj) (routeLifted TD f conj s) (C.routeExpansion f conj rail table)
      (C.routeReplayPrograms f conj rail table).letter (C.routeReplayPrograms f conj rail table).letter_run).comp
    (((CompileProg.compressTokensProgramC P (nameLetterProgram names)).fanout CompileProg.compressWordsProgramC).comp
      (cutsP.fanout stP))

/-- **It lists the kinds of the variables of the labelled route with the readers at the cuts** at every context whose
state has a closed expansion, when the program of the cuts computes the cuts of the state of every context. -/
theorem labelledKindProgramCI_run {Context : Type} {contextBits : BitEncoding Context}
    (stP : Program Context MacroState contextBits macroStateBits)
    (cutsP : Program Context (List (ℕ × ℕ)) contextBits
      (listBitEncoding (prodBitEncoding CompileProg.NB CompileProg.NB)))
    (hcutsP : ∀ x, cutsP.run x = cutsOf (stP.run x)) {b : ℕ} (P : CompileProg.NodeTablePrograms NT b) (hb : 1 ≤ b)
    (x : Context)
    (closed : ∃ e ps, CExpr.expandVars (C.routeExpansion f conj rail table)
      (EvenDatumCore.routeWordsC cutsOf (stP.run x)) (C.routeCC f conj T rail table NT cutsOf (stP.run x)) =
        some (⟨[], [], e⟩, ps)) :
    (labelledKindProgramCI TD s C rail table NT stP cutsP P).run x =
      List.ofFn (labelledKindOfC TD s C T rail table NT cutsOf (stP.run x)) := by
  rw [ofFn_labelledKindOfC TD s C T rail table NT cutsOf (stP.run x) closed]
  simp only [labelledKindProgramCI, Program.comp_run, Program.fanout_run, hcutsP,
    CompileProg.compressTokensProgramC_run P T hb (X := C.routeExpansion f conj rail table)
      (nameLetterProgram names) (fun y => by rw [nameLetterProgram_run]; exact (C.lo_val y).symm),
    CompileProg.compressWordsProgramC_run]
  exact liftKindsProgram_run (R := C.datum f conj) (routeLifted TD f conj s) _ _ _ _ _

end Route

namespace EvenDatumCore

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e names dimOf) {L : ExactFieldPresentation} [StarRing L.K] {f : ℂ → L.K}
  {conj : L.K →+* L.K} (cutsOf : MacroState → List (ℕ × ℕ))

/-- **The compressed expression of the route with the readers at the cuts has a closed expansion** (Lemma 14.34) at
every terminal state whose cuts are letters of their words and whose nodes are represented by their expressions over the
words with the cuts: the first half of `routeCompileC_value`. -/
theorem routeCC_closed (T : ReplayTable L.K) (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (hdimOf : dimOf = T.alphabet.dim) (old : ∀ x ∈ T.oldLetters, x ∈ names) (rail : Letter → Bool)
    (table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))
    (NT : NodeTables (C.datum f conj).signature) (islandScale : WordProgram → SymPlGH.Record.Direct.Expr → L.K)
    {p : MacroState} (terminal : TerminalState T p) (hcuts : ∀ c ∈ cutsOf p, c.2 < (p.1.1.word c.1).length)
    (reps : ∀ v ∈ p.1.2.2, NodeRep (dim := (C.datum f conj).letterDim) (mat := (C.datum f conj).signatureMat)
      (X := C.routeExpansion f conj rail table) (ws := routeWordsC cutsOf p)
      (D := T.alphabet.dim) (addr := drawingAddr p) v.2
      (nodeExpr NT T p.1.1 (routeWordsC cutsOf p) (drawingAddr p) (drawingRa p) v)
      fun col => nodeScale T islandScale p.1.1 v * vertexTensor T.alphabet p.1.1 (macroWord p.1) col v) :
    ∃ e ps, CExpr.expandVars (C.routeExpansion f conj rail table) (routeWordsC cutsOf p)
      (C.routeCC f conj T rail table NT cutsOf p) = some (⟨[], [], e⟩, ps) :=
  let ⟨ps, h, _⟩ := C.routeCompileC_value (fun _ => cutsOf p) T hf hdimOf old rail table NT islandScale terminal hcuts
    reps
  ⟨_, ps, h⟩

end EvenDatumCore

end SymPlGH.Record.Direct
