module

public import SymPlGH.Even.Direct.LetterFitEntries
public import SymPlGH.Even.Direct.LetterFitNodes
public import SymPlGH.Even.Direct.StripPositions

/-!
# The letters of the oracle values of the tables, by kind

Lemmas 14.34 and 14.37 (the transports), Lemma 14.37 (the strips and
the leaves of an island core), Theorem 14.1 (COPY of a physical strand).

A table node reads the letters of a value when every entry of the table at its words reads them
(`lettersRead_table_of`). By the kind of the table (the values `routeTabVOf` of the route):
* the first slots of the readers of the entry have its letters (`lettersRead_zeroSel`);
* at a transport, the decorated word of the first segment of the target, a letter node, is the new current, which the
  transport read reads (`lettersRead_transport`);
* at a leaf, the segments of the target, letter nodes, each read by the four slots of its passage, have the letters
  `y yᵛ yᵛ y` of the read cup and read cap of their letter (`lettersRead_leaf`);
* at an island strip, the far word letter by letter and its dual are the far word and its dual that the read gate reads
  (`lettersRead_strip`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## Words of letter nodes -/

section LetterNodes

variable {P : DecoProgram}

/-- **The decorated word of a letter node is one letter**, in either orientation. -/
theorem decoWordAt_letterNode {j : ℕ} {t : Letter × (ℕ × ℕ)} (h : P.node j = .letter t) (b : Bool) :
    decoWordAt P j b = [if b then (t.1, t.2, []) else DecoLetter.dual (t.1, t.2, [])] := by
  have hw : P.word j = [(t.1, t.2, [])] := by
    rw [DecoProgram.word_read P j _ h]
    rfl
  cases b <;> simp [decoWordAt, hw]

/-- The decorated word at a letter node has one letter. -/
theorem length_decoWordAt_letterNode {j : ℕ} {t : Letter × (ℕ × ℕ)} (h : P.node j = .letter t) (b : Bool) :
    (decoWordAt P j b).length = 1 := by
  rw [decoWordAt_letterNode h b]
  rfl

end LetterNodes

/-! ## The kinds of the tables -/

section Kinds

variable {X : CompressedExpansion R.signature} {ws : WordProgram} {P : DecoProgram}

/-- **A table node reads the letters of a value when every entry of the table at its words reads them.** -/
theorem lettersRead_table_of {G : Type} {l a b : ℕ} {σ : DecoSel R G}
    (h : ∀ e, X.table l (portWordAt ws (a, false)) (portWordAt ws (b, false)) = some e →
      decoSelLetters X.letterOf P σ = Expr.readLetters e) :
    LettersRead X ws P (.table l (a, false) (b, false)) σ := by
  intro E ps hE
  simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hE
  obtain ⟨e, he, rfl, -⟩ := hE
  exact h e he

/-- **The first slots of the readers of the entry carry its letters** (the tables onto the summed letters and COPY,
Theorem 14.1). -/
theorem lettersRead_zeroSel (hpos : ∀ a, 0 < R.readerCount a) (l a b : ℕ) :
    LettersRead X ws P (.table l (a, false) (b, false))
      (((X.table l (portWordAt ws (a, false)) (portWordAt ws (b, false))).map fun e =>
        (DecoSel.lit (zeroSel hpos (Expr.readLetters e)) : DecoSel R AccTerm)).getD (.lit [])) := by
  refine lettersRead_table_of fun e he => ?_
  rw [he, Option.map_some, Option.getD_some]
  show (zeroSel hpos (Expr.readLetters e)).map Sigma.fst = _
  exact letters_zeroSel hpos _

/-- Heterogeneously equal expressions read the same letters. -/
theorem readLetters_heq {u u' v v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') {e : OExpr R.signature u v}
    {e' : OExpr R.signature u' v'} (he : HEq e e') : Expr.readLetters e = Expr.readLetters e' := by
  subst hu hv
  cases he
  rfl

variable (hws : ∀ a, (P.word a).map Prod.fst = ws.word a)
include hws

/-- **The value of a transport carries the new current read by the transport read** (Lemma 14.37): the first segment of
the target, a letter node, is the new current. -/
theorem lettersRead_transport {cl : ℕ → Fin R.letters} {tr : Letter → ℕ → ℕ}
    {tp : Letter → ℕ → Fin R.signature.coupons} {tin : ∀ x M, R.signature.input (tp x M) = [X.letterOf x, cl M]}
    {tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), X.letterOf x]} {trLabel : ℕ}
    (htab : TransportTableRead X cl tr tp tin tout trLabel) (hcl : ∀ N, X.letterOf (N, false) = cl N)
    {segs : ℕ → List (ℕ × Bool × Bool × ℕ)} {a b : ℕ} {ν : ℕ × Bool × Bool × ℕ} {Xs : List (ℕ × Bool × Bool × ℕ)}
    (hb : segs b = ν :: Xs) (hwb : segDecoWord P (segs b) = P.word b) {t : Letter × (ℕ × ℕ)}
    (hν : P.node ν.1 = .letter t) (d : ℕ × Bool × Bool × ℕ) {G : Type} (m : G) :
    LettersRead X ws P (.table trLabel (a, false) (b, false)) (segSel [(segs b).headD d] [m]) := by
  refine lettersRead_table_of fun e he => ?_
  obtain ⟨Y, N, hu, hv, hq⟩ := htab _ _ e he
  rw [readLetters_heq (by rw [hu, List.map_append, List.map_singleton, hcl])
    (by rw [hv, List.map_cons, hcl]) hq, readLetters_transportRead]
  have hw1 : decoWordAt P ν.1 ν.2.1 = [if ν.2.1 then (t.1, t.2, []) else DecoLetter.dual (t.1, t.2, [])] :=
    decoWordAt_letterNode hν _
  have hword := congrArg (List.map Prod.fst) hwb
  rw [hws, hb] at hword
  simp only [segDecoWord, List.map_cons, List.flatten_cons, hw1, List.singleton_append] at hword
  have hv' : portWordAt ws (b, false) = ws.word b := rfl
  rw [← hv', hv] at hword
  simp only [List.cons.injEq] at hword
  simp only [hb, List.headD_cons, segSel, List.zipWith_cons_cons, List.zipWith_nil_right, catSels, decoSelLetters,
    hw1, List.map_cons, List.map_nil, List.append_nil]
  rw [hword.1, hcl]

omit hws in
/-- **The segments of a leaf, letter nodes each read four times, have the letters `y yᵛ yᵛ y`** of their letters. -/
theorem letters_leafSegs (lo : Letter → Fin R.letters) : ∀ (l : List (ℕ × Bool × Bool × ℕ)),
    (∀ s ∈ l, ∃ t, P.node s.1 = .letter t) →
    (segDecoWord P (leafSegs l)).map (fun t => lo t.1) =
      ((segDecoWord P l).map Prod.fst).flatMap fun y => [lo y, lo (dualLetter y), lo (dualLetter y), lo y]
  | [], _ => rfl
  | s :: rest, hone => by
      obtain ⟨t, ht⟩ := hone s List.mem_cons_self
      have ih := letters_leafSegs lo rest fun s' hs' => hone s' (List.mem_cons_of_mem _ hs')
      have hseg : segDecoWord P (leafSegs (s :: rest)) = decoWordAt P s.1 s.2.1 ++ decoWordAt P s.1 (!s.2.1) ++
          decoWordAt P s.1 (!s.2.1) ++ decoWordAt P s.1 s.2.1 ++ segDecoWord P (leafSegs rest) := by
        simp [leafSegs, segDecoWord, dualSegs, List.flatMap_cons]
      have hseg2 : segDecoWord P (s :: rest) = decoWordAt P s.1 s.2.1 ++ segDecoWord P rest := by
        simp [segDecoWord]
      rw [hseg, hseg2, decoWordAt_letterNode ht s.2.1, decoWordAt_letterNode ht (!s.2.1)]
      cases s.2.1 <;> simp [ih, DecoLetter.dual, dualLetter]

/-- **The value of a leaf carries the letters read by the leaf** (Lemma 14.37): every segment of the target, a letter
node, is read by the four slots of its passage, at the letters `y yᵛ yᵛ y` of the read cup and read cap of its
letter. -/
theorem lettersRead_leaf {segs : ℕ → List (ℕ × Bool × Bool × ℕ)} {l a b : ℕ}
    (hleaf : ∀ e, X.table l (portWordAt ws (a, false)) (portWordAt ws (b, false)) = some e →
      Expr.readLetters e = (ws.word b).flatMap fun y =>
        [X.letterOf y, X.letterOf (dualLetter y), X.letterOf (dualLetter y), X.letterOf y])
    (hwb : segDecoWord P (segs b) = P.word b) (hone : ∀ s ∈ segs b, ∃ t, P.node s.1 = .letter t)
    {G : Type} (ms : List G) (hms : ms.length = (segs b).length) :
    LettersRead X ws P (.table l (a, false) (b, false)) (leafTableVal (segs b) ms) := by
  refine lettersRead_table_of fun e he => ?_
  rw [hleaf e he, ← hws, ← hwb]
  unfold leafTableVal
  rw [decoSelLetters_segSel X.letterOf P _ _ (by rw [length_leafSegs, length_leafMems, hms])]
  exact letters_leafSegs X.letterOf (segs b) hone

/-- **The value of an island strip carries the far word and its dual read by the read gate** (Lemma 14.37):
the target segments are those of the far word, of the source and of the dual of the far word, and the far word and its
dual, letter by letter, spell the outer parts of the target word, which the entry reads. -/
theorem lettersRead_strip (segsAt : MacroState → ℕ → List (ℕ × Bool × Bool × ℕ)) (p : MacroState) (v : MacroVertex)
    {l a b : ℕ}
    (hstrip : ∀ e, X.table l (portWordAt ws (a, false)) (portWordAt ws (b, false)) = some e →
      ∃ F : Word, ws.word b = F ++ (ws.word a ++ WordNode.dualWord F) ∧
        Expr.readLetters e = (F ++ WordNode.dualWord F).map X.letterOf)
    {σs : List (ℕ × Bool × Bool × ℕ)} (hnode : segsAt p b = σs ++ (segsAt p a ++ dualSegs σs))
    (hwa : segDecoWord P (segsAt p a) = P.word a) (hwb : segDecoWord P (segsAt p b) = P.word b)
    (msIn msOut : List AccTerm) (hms : msOut.length = (segsAt p b).length) :
    LettersRead X ws P (.table l (a, false) (b, false))
      ((stripLetterVal segsAt p v l a b msIn msOut).getD (.lit [])) := by
  refine lettersRead_table_of fun e he => ?_
  obtain ⟨F, hF, hread⟩ := hstrip e he
  rw [hread]
  have hlb : (segsAt p b).length = σs.length + (segsAt p a).length + σs.length := by
    rw [hnode]; simp [dualSegs]; omega
  have hk : ((segsAt p b).length - (segsAt p a).length) / 2 = σs.length := by omega
  have htake : (segsAt p b).take σs.length = σs := by rw [hnode, List.take_left' rfl]
  have hl1 : σs.length = (msOut.take σs.length).length := by rw [List.length_take]; omega
  have hl2 : (dualSegs σs).length = (msOut.drop (σs.length + (segsAt p a).length)).length := by
    rw [List.length_drop]; simp [dualSegs]; omega
  simp only [stripLetterVal, hk, htake, Option.getD_some, decoSelLetters]
  rw [decoSelLetters_segSel X.letterOf P _ _ hl1, decoSelLetters_segSel X.letterOf P _ _ hl2]
  -- the letters of the segments of the far word and its dual
  have hword := congrArg (List.map Prod.fst) hwb
  rw [hws, hnode, segDecoWord_append, segDecoWord_append, List.map_append, List.map_append, hF] at hword
  have hwa' : (segDecoWord P (segsAt p a)).map Prod.fst = ws.word a := by rw [hwa, hws]
  rw [hwa'] at hword
  have hdl : ((segDecoWord P (dualSegs σs)).map Prod.fst).length = ((segDecoWord P σs).map Prod.fst).length := by
    rw [segDecoWord_dualSegs]; simp
  have hlen := congrArg List.length hword
  simp only [List.length_append, length_dualWord] at hlen
  have hF1 : ((segDecoWord P σs).map Prod.fst).length = F.length := by omega
  obtain ⟨h1, h2⟩ := List.append_inj hword hF1
  obtain ⟨-, h3⟩ := List.append_inj h2 rfl
  have e1 : (segDecoWord P σs).map (fun t => X.letterOf t.1) = F.map X.letterOf := by
    rw [← h1, List.map_map]; rfl
  have e2 : (segDecoWord P (dualSegs σs)).map (fun t => X.letterOf t.1) = (WordNode.dualWord F).map X.letterOf := by
    rw [← h3, List.map_map]; rfl
  rw [e1, e2, List.map_append]

end Kinds

end SymPlGH.Record.Direct
