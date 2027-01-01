module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeKeyedPL
public import SymPlGH.Evaluation.Odd.Record.Even.EvenLeafShapes

/-!
# The table of the leaves at the lifts over their shape keys only

Lemma 14.37, at the lifts of the letters (Lemmas 13.25, 14.24 and 14.37).

A shape key of a leaf holds its tokens and the port words of its word nodes, so its expansion and the coordinates of
its word nodes are those of every expression with that key over every word program (`expandVars_eq_of_shape`,
`wordCoords_eq_of_shape₂`), when the coordinate maps of the word programs agree at word nodes with one shape and port
words. So the expansion and the coordinates at a key are read off the key alone (`expOfKeyW`, `coordsOfKeyW`), and so
is the entry of a leaf at the lifts at its key (`leafKeyValW`), equal at every key of a leaf to the entry over the word
program of the leaf (`leafKeyValW_shapeKey`). The table of the leaves over these entries (`leafTabPW`) and its keyed
handle program (`leafHPKW`) are fixed before any input: at every leaf of an expression whose environment reads the port
words of the leaf, the program is the program `leafHPKL` over the word program of the expression
(`leafHPKW_run_eq_L`), so it reads the keyed handle of the leaf at the lifts (`leafHPKW_run_eq`, `leafHPKW_sub`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CToken ctokenBits CompressedExpansion OExpr WordProgram Word DecoProgram
  portWordAt eraseDecorated expandVars_eq_of_shape)
open SymPlGH.Record.Direct.CompileProg (NB BB RB PB WInfo wIsB ifProgram ifProgram_run portBW windowsOf)

/-! ## The expansion and the coordinates at a shape key -/

section ShapeW

variable {L : ExactFieldPresentation} {R : RecordDatum L} (X : CompressedExpansion R.signature)

open Classical in
/-- **The expansion at a shape key**: the expansion of any expression with that key over any word program. -/
def expOfKeyW (k : List CToken × List (Word × Word)) : Option ((Σ u v, OExpr R.signature u v) × List ℕ) :=
  if h : ∃ p : WordProgram × CExpr R.signature, shapeKey p.1 p.2 = k then CExpr.expandVars X h.choose.1 h.choose.2
  else none

/-- **The expansion at the key of an expression over a word program is its expansion there.** -/
theorem expOfKeyW_shapeKey (ws : WordProgram) (c : CExpr R.signature) :
    expOfKeyW X (shapeKey ws c) = CExpr.expandVars X ws c := by
  have h : ∃ p : WordProgram × CExpr R.signature, shapeKey p.1 p.2 = shapeKey ws c := ⟨(ws, c), rfl⟩
  unfold expOfKeyW
  rw [dite_eq_left h]
  obtain ⟨h1, h2⟩ := shape_of_shapeKey h.choose_spec
  exact expandVars_eq_of_shape X _ _ h1 h2

variable (wpOf : WordProgram → CExpr R.signature → List ℕ)

open Classical in
/-- **The coordinates of the word nodes at a shape key**: those of any expression with that key over any word program,
at its coordinate map. -/
def coordsOfKeyW (k : List CToken × List (Word × Word)) : List ℕ :=
  if h : ∃ p : WordProgram × CExpr R.signature, shapeKey p.1 p.2 = k then
    wordCoords h.choose.1 X (wpOf h.choose.1) h.choose.2
  else []

/-- **The coordinates at the key of an expression over a word program are its coordinates there**, when the coordinate
maps agree at word nodes with one shape and port words over any two word programs. -/
theorem coordsOfKeyW_shapeKey
    (hwp : ∀ (ws₁ ws₂ : WordProgram) (a b : CExpr R.signature), IsWordNode a → CExpr.eraseAddr a = CExpr.eraseAddr b →
      CExpr.portWords ws₁ a = CExpr.portWords ws₂ b → wpOf ws₁ a = wpOf ws₂ b)
    (ws : WordProgram) (c : CExpr R.signature) :
    coordsOfKeyW X wpOf (shapeKey ws c) = wordCoords ws X (wpOf ws) c := by
  have h : ∃ p : WordProgram × CExpr R.signature, shapeKey p.1 p.2 = shapeKey ws c := ⟨(ws, c), rfl⟩
  unfold coordsOfKeyW
  rw [dite_eq_left h]
  obtain ⟨h1, h2⟩ := shape_of_shapeKey h.choose_spec
  exact wordCoords_eq_of_shape₂ X (hwp _ _) _ _ h1 h2

end ShapeW

/-! ## The entry of a leaf at the lifts at its shape key -/

section LeafKeyW

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
variable {R₀ : RecordDatum L} {H : Type} {readers : Fin R₀.letters → ℕ}
variable {d : ℕ} (code : RT.Perms ↪ Fin d) (hrL : ∀ a, readers a ≤ d) (P : ProbeTables M hsize Λ val)
  (X : CompressedExpansion R₀.signature) (wt : Λ → ℕ) (wpOf : WordProgram → CExpr R₀.signature → List ℕ)
  (Cons : H → ∀ {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v), Expr.Labels RT.Perms readers e → Prop)
  (prowL : H → ∀ {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v), Expr.Labels RT.Perms readers e →
    RT.Perms → H → ∀ tv : List (Σ a : Fin R₀.letters, Fin (readers a)), tv.map Sigma.fst = v → Fin M.blocks →
      M.PRow)

/-- **The entry of a leaf at the lifts at its shape key** (Lemmas 13.25, 14.24 and 14.37): `leafKeyValL` with the
expansion and the coordinates read off the key alone. -/
def leafKeyValW (k : List CToken × List (Word × Word)) (y τ : List (Fin d)) (ρ : H) (h : RT.Perms) (s : H)
    (svw : List (Σ a : Fin R₀.letters, Fin (readers a))) (col : Fin M.blocks) : P.Entry :=
  choiceEntryW (P.pew wt) fun x => ∀ (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ),
    expOfKeyW X k = some (E, ps) → ∀ ℓ, Cons ρ E.2.2 ℓ → Agrees code hrL E.2.2 ℓ ps y →
      Agrees code hrL E.2.2 ℓ (coordsOfKeyW X wpOf k) τ →
        ∀ ev : svw.map Sigma.fst = E.2.1, P.Represents x (prowL ρ E.2.2 ℓ h s svw ev col)

/-- **At the key of an expression over a word program the entry at the shape key is the entry over the word
program**, when the coordinate maps agree at word nodes with one shape and port words. -/
theorem leafKeyValW_shapeKey
    (hwp : ∀ (ws₁ ws₂ : WordProgram) (a b : CExpr R₀.signature), IsWordNode a →
      CExpr.eraseAddr a = CExpr.eraseAddr b → CExpr.portWords ws₁ a = CExpr.portWords ws₂ b → wpOf ws₁ a = wpOf ws₂ b)
    (ws : WordProgram) (c : CExpr R₀.signature) (y τ : List (Fin d)) (ρ : H) (h : RT.Perms) (s : H)
    (svw : List (Σ a : Fin R₀.letters, Fin (readers a))) (col : Fin M.blocks) :
    leafKeyValW code hrL P X wt wpOf Cons prowL (shapeKey ws c) y τ ρ h s svw col =
      leafKeyValL code hrL P X ws wt (wpOf ws) Cons prowL (shapeKey ws c) y τ ρ h s svw col := by
  unfold leafKeyValW leafKeyValL
  rw [expOfKeyW_shapeKey, coordsOfKeyW_shapeKey X wpOf hwp, expOfKey_shapeKey,
    coordsOfKey_shapeKey X ws (wpOf ws) (hwp ws ws)]

end LeafKeyW

namespace EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured

/-! ## The table and the keyed handle program of the leaves over the shape keys -/

section LeafW

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
variable (Tb : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type)
  [Group H] [Fintype H] [DecidableEq H] (d : ℕ) (hr : ∀ a, RT.readerCount a ≤ d) (Pt : ProbeTables M hsize Λ val)
  (code : RT.Perms ↪ Fin d) {readers : Fin R₀.letters → ℕ} (hrL : ∀ a, readers a ≤ d)
  (un : Fin RT.letters → Fin R₀.letters) (hun : ∀ x, RT.readerCount x = readers (un x))
  (X : CompressedExpansion R₀.signature) (wt : Λ → ℕ) (wpOf : WordProgram → CExpr R₀.signature → List ℕ)
  (Cons : H → ∀ {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v), Expr.Labels RT.Perms readers e → Prop)
  (prowL : H → ∀ {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v), Expr.Labels RT.Perms readers e →
    RT.Perms → H → ∀ tv : List (Σ a : Fin R₀.letters, Fin (readers a)), tv.map Sigma.fst = v → Fin M.blocks →
      M.PRow)
  (KLF : List (List CToken × List (Word × Word))) (NV NW KT KO KW : ℕ)
  (uW : Program (WEnvL Tb Gl R₀ H d) (List WInfo) (wenvLBits Tb LB Gl R₀ H d) wIsB)

/-- **The table of the leaves at the lifts over their shape keys** (Lemma 14.37): `leafTabPL` with the entries at the
shape keys alone (`leafKeyValW`). -/
def leafTabPW : Program (((List CToken × List (Word × Word)) × List (Fin d) × List (Fin d) × RT.Perms ×
    SelWord RT) × (H × H)) (Fin M.blocks → Pt.Entry) (leafKeyLBits H d) (pcolBits Pt LB) :=
  fixedFiniteValueTableProgram _ _ (leafKeysL H d KLF NV NW KT KO)
    (fun k col => leafKeyValW code hrL Pt X wt wpOf Cons prowL k.1.1 k.1.2.1 k.1.2.2.1 k.2.1 k.1.2.2.2.1 k.2.2
      (SymPlGH.Record.Direct.untypeSel readers un hun k.1.2.2.2.2) col)
    (fun _ => leafNone Pt wt)

/-- **The keyed handle of a leaf at the lifts as a program over the shape keys** (Lemma 14.37):
`leafHPKL` at the table `leafTabPW`, fixed before any input. -/
def leafHPKW : Program (LInL Tb Gl R₀ H d) (Fin M.blocks → Pt.Entry) (linLBits Tb LB Gl R₀ H d) (pcolBits Pt LB) :=
  ifProgram ((shortProgram Tb LB Gl KW).comp (adaptLP Tb LB Gl R₀ H d uW))
    ((leafTabPW LB R₀ H d Pt code hrL un hun X wt wpOf Cons prowL KLF NV NW KT KO).comp
      (((leafKeyP Tb LB Gl hr KT KO KW).comp (adaptLP Tb LB Gl R₀ H d uW)).fanout (liftTwProgram Tb LB Gl R₀ H d)))
    (constant _ (pcolBits Pt LB) fun _ => leafNone Pt wt)

omit [Group H] in
/-- **At every leaf of an expression the program over the shape keys is the program over the word program of the
expression** (Lemma 14.37): the key read at the frame is the shape key of the leaf over that word program
(`leafKeyPL_run_eq`), where the entries agree (`leafKeyValW_shapeKey`). -/
theorem leafHPKW_run_eq_L {c : CExpr R₀.signature} {P₀ : DecoProgram} {d₀ : ℕ} (code₀ : R₀.Perms ↪ Fin d₀)
    {e : WEnvL Tb Gl R₀ H d} (htoks : e.1.1.1 = c.tokens)
    (hrecs : e.1.1.2 = recsOf code₀ (eraseDecorated P₀) [] c 0 0)
    {PT : DecoProgram} {DT : DecoReading RT} {lens : List ℕ} {vals : List RT.Perms} {Ks : ℕ}
    (hB : BaseOK Tb Gl PT DT lens vals Ks e.2.2)
    {O : ℕ → (decoAlg PT DT).Sel} (hturns : ∀ off, otAt e.2.2.2.2.1 off = DecoSel.tokens (O off))
    (hO : ∀ off, NoDupRef (O off))
    (hwp : ∀ (ws₁ ws₂ : WordProgram) (a b : CExpr R₀.signature), IsWordNode a →
      CExpr.eraseAddr a = CExpr.eraseAddr b → CExpr.portWords ws₁ a = CExpr.portWords ws₂ b → wpOf ws₁ a = wpOf ws₂ b)
    {s : CExpr R₀.signature} {q v : ℕ} (hs : SubAt c 0 0 s q v)
    (hag : ∀ t ∈ s.tokens, PortsAgree KW (uW.run e) (windowsOf KW (eraseDecorated P₀)) t)
    (kind off : ℕ) (st : LiftSt H RT.Perms) (σ : List (Tok RT × (H × H))) (τ : DecoSel RT RT.Perms)
    (hτ : NoDupRef τ) (hσ : σ.map Prod.fst = τ.tokens) :
    (leafHPKW Tb LB Gl R₀ H d hr Pt code hrL un hun X wt wpOf Cons prowL KLF NV NW KT KO KW uW).run
        (e, (kind, rootAt q s, v, off, st, σ)) =
      (leafHPKL Tb LB Gl R₀ H d hr Pt code hrL un hun X (eraseDecorated P₀) wt (wpOf (eraseDecorated P₀)) Cons prowL
        KLF NV NW KT KO KW uW).run (e, (kind, rootAt q s, v, off, st, σ)) := by
  have hsh : (shortProgram Tb LB Gl KW).run (adaptEnv Tb LB Gl R₀ H d uW (e, (kind, rootAt q s, v, off, st, σ))) = true ↔
      ∀ p ∈ CExpr.portWords (eraseDecorated P₀) s, p.1.length ≤ KW ∧ p.2.length ≤ KW := by
    rw [shortProgram_run]
    simp only [adaptEnv]
    rw [sliceAt_map_eraseARec, htoks, hrecs, sliceAt_root code₀ _ [] c hs, ← tokShort_iff KW _ s]
    exact forall₂_congr fun t ht => by rw [tokShort_congr (hag t ht)]
  rw [leafHPKW, leafHPKL, ifProgram_run, ifProgram_run, Program.comp_run, adaptLP_run]
  by_cases hKW : ∀ p ∈ CExpr.portWords (eraseDecorated P₀) s, p.1.length ≤ KW ∧ p.2.length ≤ KW
  swap
  · have hneg : ¬ ((shortProgram Tb LB Gl KW).run (adaptEnv Tb LB Gl R₀ H d uW (e, (kind, rootAt q s, v, off, st, σ))) =
        true) := by
      rw [hsh]
      exact hKW
    rw [ite_eq_right hneg, ite_eq_right hneg]
  rw [ite_eq_left (hsh.mpr hKW), ite_eq_left (hsh.mpr hKW)]
  simp only [Program.comp_run, Program.fanout_run, adaptLP_run]
  rw [leafKeyPL_run_eq Tb LB Gl R₀ H d hr KT KO KW uW code₀ htoks hrecs hB hturns hO hs hag hKW kind off st σ τ hτ hσ,
    liftTwProgram_run, leafTabPW, leafTabPL]
  by_cases hmem : ((shapeKey (eraseDecorated P₀) s, yseg e.1.2 v s, oracleTurnsK hr (decoAlg PT DT) O KT s off,
      st.2.1, (DecoSel.den PT DT τ).take (KO + 1)), (st.1, st.2.2)) ∈ leafKeysL H d KLF NV NW KT KO
  · rw [fixedFiniteValueTableProgram_mem _ _ _ _ _ _ hmem, fixedFiniteValueTableProgram_mem _ _ _ _ _ _ hmem]
    funext col
    exact leafKeyValW_shapeKey code hrL Pt X wt wpOf Cons prowL hwp _ s _ _ _ _ _ _ col
  · rw [table_run_of_not_mem _ _ _ _ _ _ hmem, table_run_of_not_mem _ _ _ _ _ _ hmem]

/-- **The program over the shape keys reads the leaf columns at the lifts of the probe walk** (`leafHPKL_sub` through
`leafHPKW_run_eq_L`), when the coordinate maps agree at word nodes with one shape and port words. -/
theorem leafHPKW_sub {c : CExpr R₀.signature} {P₀ : DecoProgram} {d₀ : ℕ} (code₀ : R₀.Perms ↪ Fin d₀)
    {e : WEnvL Tb Gl R₀ H d} (htoks : e.1.1.1 = c.tokens)
    (hrecs : e.1.1.2 = recsOf code₀ (eraseDecorated P₀) [] c 0 0)
    {y : List (Fin d)} (hy : e.1.2 = y)
    {PT : DecoProgram} {DT : DecoReading RT} {lens : List ℕ} {vals : List RT.Perms} {Ks : ℕ}
    (hB : BaseOK Tb Gl PT DT lens vals Ks e.2.2)
    {O : ℕ → (decoAlg PT DT).Sel} (hturns : ∀ off, otAt e.2.2.2.2.1 off = DecoSel.tokens (O off))
    (hO : ∀ off, NoDupRef (O off))
    (hwp : ∀ (ws₁ ws₂ : WordProgram) (a b : CExpr R₀.signature), IsWordNode a →
      CExpr.eraseAddr a = CExpr.eraseAddr b → CExpr.portWords ws₁ a = CExpr.portWords ws₂ b → wpOf ws₁ a = wpOf ws₂ b)
    {leafL : ℕ → Bool}
    (hag : ∀ s q v, SubAt c 0 0 s q v → isLeafC leafL s = true → ∀ t ∈ s.tokens,
      PortsAgree KW (uW.run e) (windowsOf KW (eraseDecorated P₀)) t)
    (hfin : ∀ (s : CExpr R₀.signature) (q v : ℕ), SubAt c 0 0 s q v → isLeafC leafL s = true →
      ∀ (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ),
      CExpr.expandVars X (eraseDecorated P₀) s = some (E, ps) →
      shapeKey (eraseDecorated P₀) s ∈ KLF ∧ (∀ p ∈ CExpr.portWords (eraseDecorated P₀) s, p.1.length ≤ KW ∧
        p.2.length ≤ KW) ∧ nVars s ≤ NV ∧ nWord s ≤ NW ∧ E.2.1.length ≤ KO)
    (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
    (act : H → RT.Perms → RT.Perms) (hunlo : ∀ l a, un (T.lo l a) = a)
    (hS : T.ActsOnSorts readers hreaders act)
    (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den PT DT (.ref a m b)) =
      T.word ((SelWord.letters (DecoSel.den PT DT (.ref a m b))).map un)
        (SymPlGH.Record.Direct.refLift T un PT DT a b))
    (Inv : (SymPlGH.Record.Direct.liftSelTyped T readers hreaders un hun act PT DT hunlo hS hcons).Sel → Prop) :
    ∀ s q v, SubAt c 0 0 s q v → isLeafC leafL s = true → ∀ off (st : LiftSt H RT.Perms) σ, Inv σ →
      (leafHPKW Tb LB Gl R₀ H d hr Pt code hrL un hun X wt wpOf Cons prowL KLF NV NW KT KO KW uW).run
          (e, (0, rootAt q s, v, off, st, SymPlGH.Record.Direct.encTyped T un e.2.1.2 σ.1)) =
        fun col => leafHKL code hr hrL (eraseDecorated P₀) (wpOf (eraseDecorated P₀)) (decoAlg PT DT) Pt X O wt Cons
          (SymPlGH.Record.Direct.liftSelTyped T readers hreaders un hun act PT DT hunlo hS hcons) prowL KT s
          (yseg y v s) off st.1 st.2.1 st.2.2 σ col := by
  intro s q v hs hl off st σ hinv
  rw [leafHPKW_run_eq_L Tb LB Gl R₀ H d hr Pt code hrL un hun X wt wpOf Cons prowL KLF NV NW KT KO KW uW code₀ htoks
    hrecs hB hturns hO hwp hs (hag s q v hs hl) 0 off st _ σ.1 σ.2
    (by simp [SymPlGH.Record.Direct.encTyped, SymPlGH.Record.Direct.annTok, List.map_map, Function.comp_def])]
  exact leafHPKL_sub Tb LB Gl R₀ H d hr Pt code hrL un hun X wt (wpOf (eraseDecorated P₀)) Cons prowL KLF NV NW KT KO
    KW uW code₀ htoks hrecs hy hB hturns hO (hwp _ _) hag hfin T hreaders act hunlo hS hcons Inv s q v hs hl off st σ
    hinv

end LeafW

end EvenProg

end SymPlGH.Evaluation.Odd.Record
