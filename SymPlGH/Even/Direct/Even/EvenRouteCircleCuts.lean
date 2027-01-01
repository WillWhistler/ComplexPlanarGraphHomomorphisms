module

public import SymPlGH.Even.Direct.Even.EvenRouteCompile
public import SymPlGH.Even.Direct.Compile.CompileCircleReads

/-!
# The compiled expression of a terminal state with the readers at the cuts of the circles

Lemmas 14.34 and 14.37 (a circle has its start at a cut, read directly on the indicated letter; a cut descends one path
of the current program and writes the two pieces at each node of it).

The cuts of the circles inside the owners of a state (letters of cap words, `cutsOf p`) are written by the cut writer
after the program of the drawing: the prefix, the letter and the suffix of the word of the cap at every cut
(`drawingProgCut`, `cutPieces`). The cap of a recipe word is compiled with the read layers of its cuts (`routeCutCap`).
The program with the cuts carries the ribbon words and the recipe words at their addresses (`drawingProgCut_ribbons`,
`compressWords_cut_drawingRa`), and the pieces of every cut cut the word of its cap at its letter
(`readCut_cutPieces`). Over the even record datum of the route, the compiled expression of every terminal state with
these readers is closed and has the value of the state times the product of the node scales (`routeCompileC_value`),
when every cut is a letter of its word and every node is represented by its expression.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable (cutsOf : MacroState → List (ℕ × ℕ))

/-- **The labelled word program of a state with the cuts of the circles** (Lemma 14.34): the program of the drawing with
its empty node, followed by the prefix, the letter and the suffix of the word of the cap at every cut. -/
def drawingProgCut (p : MacroState) : DecoProgram :=
  (cutStarts p.1.1.length (drawingRa p) (drawingProg p) (cutsOf p)).1

/-- The cuts of a state with the addresses of their three pieces. -/
def cutPieces (p : MacroState) : List ((ℕ × ℕ) × (ℕ × ℕ × ℕ)) :=
  (cutsOf p).zip (cutStarts p.1.1.length (drawingRa p) (drawingProg p) (cutsOf p)).2

/-- The pieces of the cuts of the cap word at `w`, in the order of the cuts. -/
def capPiecesAt (p : MacroState) (w : ℕ) : List (ℕ × ℕ × ℕ) :=
  (cutPieces cutsOf p).filterMap fun c => if c.1.1 = w then some c.2 else none

/-- **The compiled cap of a recipe word of the route with the readers of its cuts** (Lemma 14.34). -/
def routeCutCap {n : ℕ} {S : CouponSignature n} (X : CompressedExpansion S) (p : MacroState) (w : ℕ) : CExpr S :=
  cutCap (fun q => X.letterOf ((portWordAt (compressWords (drawingProgCut cutsOf) drawingAddr p) q).headD (0, false)))
    (drawingRa p w) (capPiecesAt cutsOf p w)

/-- The drawing program has one more node than the word program. -/
theorem length_drawingProg (p : MacroState) : (drawingProg p).length = p.1.1.length + 1 := by
  simp [drawingProg, liftWords]

/-- The appended address of the drawing program spells the empty word. -/
theorem drawingProg_empty (p : MacroState) : DecoProgram.word (drawingProg p) p.1.1.length = [] := by
  have h := drawingProg_word_min p p.1.1.length
  rw [min_self, WordProgram.word_of_le _ le_rfl, ← word_eraseDecorated] at h
  exact List.map_eq_nil_iff.mp h

/-- The read address of a word lies inside the drawing program. -/
theorem drawingRa_lt (p : MacroState) (w : ℕ) : drawingRa p w < (drawingProg p).length := by
  rw [length_drawingProg]
  exact Nat.lt_succ_of_le (min_le_right _ _)

/-- **The cuts extend the program of the drawing and give the three pieces of every cut.** -/
theorem drawingProgCut_spec (p : MacroState) :
    (∃ extra, drawingProgCut cutsOf p = drawingProg p ++ extra) ∧
      List.Forall₂ (CutPieces (drawingProg p) (drawingProgCut cutsOf p) (drawingRa p)) (cutsOf p)
        (cutStarts p.1.1.length (drawingRa p) (drawingProg p) (cutsOf p)).2 :=
  cutStarts_spec p.1.1.length (drawingRa p) (cutsOf p) (drawingProg p) (by rw [length_drawingProg]; omega)
    (drawingProg_empty p) fun s _ => drawingRa_lt p s.1

/-- Earlier addresses keep their words in the program with the cuts. -/
theorem drawingProgCut_word (p : MacroState) {a : ℕ} (ha : a < (drawingProg p).length) :
    (eraseDecorated (drawingProgCut cutsOf p)).word a = (eraseDecorated (drawingProg p)).word a := by
  rw [← word_eraseDecorated, ← word_eraseDecorated, word_extends (drawingProgCut_spec cutsOf p).1 ha]

/-- **The program with the cuts carries every ribbon word at its address.** -/
theorem drawingProgCut_ribbons (p : MacroState) (r : ℕ) :
    drawingAddr p r < (drawingProgCut cutsOf p).length ∧
      (eraseDecorated (drawingProgCut cutsOf p)).word (drawingAddr p r) = macroWord p.1 r := by
  obtain ⟨hlt, hw⟩ := drawingProg_spec p r
  have hlt' : drawingAddr p r < (drawingProg p).length := by simpa [drawingProg, liftWords] using hlt
  exact ⟨lt_of_lt_of_le hlt' (length_extends (drawingProgCut_spec cutsOf p).1),
    (drawingProgCut_word cutsOf p hlt').trans hw⟩

/-- Every start address lies inside the drawing program with cuts. -/
theorem starts_drawingProgCut (p : MacroState) :
    ∀ s ∈ labelStarts p, drawingAddr p s.1 < (drawingProgCut cutsOf p).length :=
  fun s _ => (drawingProgCut_ribbons cutsOf p s.1).1

/-- **The recipe words keep their words** in the word program of the compilation with the cuts. -/
theorem compressWords_cut_drawingRa (p : MacroState) (w : ℕ) :
    (compressWords (drawingProgCut cutsOf) drawingAddr p).word (drawingRa p w) = p.1.1.word w := by
  rw [compressWords_word (drawingProgCut cutsOf) drawingAddr p (starts_drawingProgCut cutsOf p)
    (lt_of_lt_of_le (drawingRa_lt p w) (length_extends (drawingProgCut_spec cutsOf p).1)),
    drawingProgCut_word cutsOf p (drawingRa_lt p w), drawingRa, drawingProg_word_min]

variable {n : ℕ} {S : CouponSignature n}

/-- **The pieces of every cut cut the word of its cap at its letter**, read in the word program of the compilation. -/
theorem readCut_cutPieces (X : CompressedExpansion S) (p : MacroState)
    (hcuts : ∀ c ∈ cutsOf p, c.2 < (p.1.1.word c.1).length) {w : ℕ} {t : ℕ × ℕ × ℕ}
    (ht : t ∈ capPiecesAt cutsOf p w) :
    ReadCutAt X (compressWords (drawingProgCut cutsOf) drawingAddr p)
      (X.letterOf ((portWordAt (compressWords (drawingProgCut cutsOf) drawingAddr p) (t.2.1, false)).headD (0, false)))
      ((t.1, false), (t.2.1, false), (t.2.2, false))
      (portWordAt (compressWords (drawingProgCut cutsOf) drawingAddr p) (drawingRa p w, false)) := by
  obtain ⟨c, hc, hct⟩ := List.mem_filterMap.mp ht
  split_ifs at hct with hw
  obtain rfl := Option.some.inj hct
  obtain ⟨l1, l2, l3, w1, w2, w3⟩ := forall₂_zip_mem (drawingProgCut_spec cutsOf p).2 c hc
  have hk : c.1.2 < (p.1.1.word c.1.1).length := hcuts c.1 (List.of_mem_zip hc).1
  have e : ∀ i, i < (drawingProgCut cutsOf p).length →
      (compressWords (drawingProgCut cutsOf) drawingAddr p).word i =
        (DecoProgram.word (drawingProgCut cutsOf p) i).map Prod.fst := fun i hi => by
    rw [compressWords_word _ _ p (starts_drawingProgCut cutsOf p) hi, word_eraseDecorated]
  have base : (DecoProgram.word (drawingProg p) (drawingRa p c.1.1)).map Prod.fst = p.1.1.word c.1.1 := by
    rw [word_eraseDecorated, drawingRa, drawingProg_word_min]
  have hA : (compressWords (drawingProgCut cutsOf) drawingAddr p).word (drawingRa p w) = p.1.1.word c.1.1 := by
    rw [← hw]
    exact compressWords_cut_drawingRa cutsOf p c.1.1
  refine readCutAt_of_cut X _ c.2 (drawingRa p w) (p.1.1.word c.1.1)[c.1.2] ?_ ?_ false
  · rw [e _ l2, w2, List.map_drop, List.map_take, base, drop_take_succ _ hk]
  · rw [e _ l1, e _ l3, w1, w3, List.map_take, List.map_drop, base, hA]
    show (p.1.1.word c.1.1).take c.1.2 ++
        ((p.1.1.word c.1.1)[c.1.2] :: (p.1.1.word c.1.1).drop (c.1.2 + 1)) = p.1.1.word c.1.1
    rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]

/-- **The compiled caps of the route denote the functions of the caps**, when every cut is a letter of its word. -/
theorem sameValue_routeCutCap {dim : Fin n → ℕ} {K : Type} [CommRing K]
    {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) K} (X : CompressedExpansion S)
    (p : MacroState) (hcuts : ∀ c ∈ cutsOf p, c.2 < (p.1.1.word c.1).length) (w : ℕ) :
    CExpr.SameValue dim mat X (compressWords (drawingProgCut cutsOf) drawingAddr p) (.cap (drawingRa p w, false))
      (routeCutCap cutsOf X p w) :=
  sameValue_cutCap _ _ _ fun _ ht => readCut_cutPieces cutsOf X p hcuts ht

namespace EvenDatumCore

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e names dimOf) {L : ExactFieldPresentation} {f : ℂ → L.K} {conj : L.K →+* L.K}

/-- **The value of the compiled expression of a terminal state with the readers at the cuts** (Lemmas 14.34 and 14.37):
over the even datum of the route, at every terminal state whose cuts are letters of their words, the compiled
expression with the readers at the cuts is closed and has the value of the state times the product of the node scales,
when every node is represented by its expression. -/
theorem routeCompileC_value [StarRing L.K] (T : ReplayTable L.K)
    (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (hdimOf : dimOf = T.alphabet.dim) (old : ∀ x ∈ T.oldLetters, x ∈ names) (rail : Letter → Bool)
    (table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))
    (NT : NodeTables (C.datum f conj).signature) (islandScale : WordProgram → SymPlGH.Record.Direct.Expr → L.K)
    {p : MacroState} (terminal : TerminalState T p) (hcuts : ∀ c ∈ cutsOf p, c.2 < (p.1.1.word c.1).length)
    (reps : ∀ v ∈ p.1.2.2, NodeRep (dim := (C.datum f conj).letterDim) (mat := (C.datum f conj).signatureMat)
      (X := C.routeExpansion f conj rail table)
      (ws := compressWords (drawingProgCut cutsOf) drawingAddr p)
      (D := T.alphabet.dim) (addr := drawingAddr p) v.2
      (nodeExpr NT T p.1.1 (compressWords (drawingProgCut cutsOf) drawingAddr p)
        (drawingAddr p) (drawingRa p) v)
      fun col => nodeScale T islandScale p.1.1 v * vertexTensor T.alphabet p.1.1 (macroWord p.1) col v) :
    ∃ ps, CExpr.expandVars (C.routeExpansion f conj rail table)
        (compressWords (drawingProgCut cutsOf) drawingAddr p)
        (compressReplayC (C.routeExpansion f conj rail table) NT T (drawingProgCut cutsOf)
          drawingAddr drawingRa (routeCutCap cutsOf (C.routeExpansion f conj rail table)) p) =
        some (⟨[], [], compileReplayC (C.routeExpansion f conj rail table) NT T (drawingProgCut cutsOf)
          drawingAddr drawingRa (routeCutCap cutsOf (C.routeExpansion f conj rail table)) p⟩, ps) ∧
      SymPlGH.Evaluation.Odd.Record.Expr.value (C.datum f conj).letterDim (C.datum f conj).signatureMat
          (compileReplayC (C.routeExpansion f conj rail table) NT T (drawingProgCut cutsOf)
            drawingAddr drawingRa (routeCutCap cutsOf (C.routeExpansion f conj rail table)) p) () () =
        (p.1.2.2.map (nodeScale T islandScale p.1.1)).prod * stateDenote T.alphabet p := by
  subst hdimOf
  have hprog : ∀ r ∈ p.1.ribbonNames, drawingAddr p r < (drawingProgCut cutsOf p).length ∧
      (eraseDecorated (drawingProgCut cutsOf p)).word (drawingAddr p r) = macroWord p.1 r :=
    fun r _ => drawingProgCut_ribbons cutsOf p r
  have turns := genuineTurns_datumExpansionAt C.lo (C.lo_dual_datum (f := f) (conj := conj)) rail table
    (C.cupsGenuine hf) (C.capsGenuine hf) T.alphabet.dim
  exact expand_compressReplayC T turns NT islandScale (drawingProgCut cutsOf) drawingAddr drawingRa
    (routeCutCap cutsOf (C.routeExpansion f conj rail table)) terminal hprog
    (C.fit_compressWords T old _ _ terminal hprog) reps
    (fun _ _ _ _ w _ => sameValue_routeCutCap cutsOf _ p hcuts w)

end EvenDatumCore

end SymPlGH.Record.Direct
