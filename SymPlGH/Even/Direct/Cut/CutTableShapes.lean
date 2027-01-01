module

public import SymPlGH.Even.Direct.Cut.CutWordNodes
public import SymPlGH.Even.Direct.Cut.CutRunLetters
public import SymPlGH.Even.Direct.Cut.CutRunTyping
public import SymPlGH.Even.Direct.Cut.CutGraphRouteStrips
public import SymPlGH.Even.Direct.Cut.CutOwnerTablesRoute
public import SymPlGH.Even.Direct.Route.RouteSlotKinds
public import SymPlGH.Even.Direct.Route.RouteShapesFinal
public import SymPlGH.Even.Direct.DerivedExprTables

/-!
# The references of the values of the tables at the route

Lemmas 14.23 and 14.37 (the stored words and their keys; for a strip the transformation of a row by
its missing-column value is stored, with a key of word address, orientation and gate data), Lemma 14.37
and Lemmas 14.22 and 14.36 (the strip coupon of a word `Y` on the enlarged port, `[Aᵛ, Aᵛ, A] →
Y [Aᵛ, Aᵛ, A] Yᵛ`; the rails are never selected at a block).

The positions with sharing read off the cut graph hold, at the key of every table word node of the compiled
expression of the route, the joined terms of the segments of its origin (`lookup_build_turns`). So:
* at an island strip the value is the pair of the two runs of one node, the run of the far word and the same run
  reversed and dualized, read in the two orientations of one node of the slices (`stripPairs_route`);
* at every other table the references have at most one letter: the transport and the leaves read one letter per
  segment, the other tables of list `1` literal letters (`tableRefsOne_route`); with the strip pairs these are the
  references of the values of the tables (`tableRefShape_route`);
* at a key of a table whose pieces carry a rail every stretch has at most one letter: the transport and the leaves read
  one letter per piece, the other tables literal letters, and the far word of an island strip is a word of old letters,
  off the rails (`tableShort_route`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Algorithm.Bands
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

/-! ## The terms of the segments -/

section Terms

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The join of terms whose references have at most one letter** has references of at most one letter. -/
theorem refsOneLetter_joinSels (P : DecoProgram) : ∀ l : List (DecoSel R ℕ), (∀ x ∈ l, RefsOneLetter P x) →
    RefsOneLetter P (joinSels l)
  | [], _ => trivial
  | [x], h => h x List.mem_cons_self
  | x :: y :: rest, h =>
      ⟨h x List.mem_cons_self, refsOneLetter_joinSels P (y :: rest) fun z hz => h z (List.mem_cons_of_mem _ hz)⟩

/-- **A term placed after a program with its standalone nodes** keeps references of at most one letter. -/
theorem refsOneLetter_shiftRefs (P Q : DecoProgram) : ∀ σ : DecoSel R ℕ, RefsOneLetter Q σ →
    RefsOneLetter (P ++ Q.shiftRefs P.length) (σ.shiftRefs P.length)
  | .lit _, _ => trivial
  | .ref j g b, h => by
      show (decoWordAt (P ++ Q.shiftRefs P.length) (j + P.length) b).length ≤ 1
      rw [decoWordAt_append_shiftRefs]
      exact h
  | .cat x y, h => ⟨refsOneLetter_shiftRefs P Q x h.1, refsOneLetter_shiftRefs P Q y h.2⟩
  | .dupRef _ _ _ _, _ => trivial

/-- **The term of a segment read at a run of at most one value** refers to a node of at most one letter. -/
theorem refsOneLetter_segSel (c : CutReads R) (hroot : c.root < c.wp.length) {sg : ReadSeg R} (hsg : sg ∈ c.segs)
    (h1 : ∀ st n rev d g, sg = .run st n rev d g → n ≤ 1) : RefsOneLetter c.trans.1 (c.segSel sg) := by
  cases sg with
  | lit s => trivial
  | run st n rev d g =>
      show (decoWordAt c.trans.1 (runNode (c.runEntry (st, n)).1 (c.runEntry (st, n)).2.1 rev d) (!rev)).length ≤ 1
      rw [c.decoWordAt_runNode hroot (c.mem_runKeys_of_run hsg) rev d]
      have hn := h1 st n rev d g rfl
      have hle : (c.runDecoWord st n rev d).length ≤ n := by
        unfold CutReads.runDecoWord
        rw [List.length_map]
        cases rev
        · exact List.length_take_le _ _
        · show ((List.take n (List.drop st (c.trans.1.word c.rootNode))).reverse).length ≤ n
          rw [List.length_reverse]
          exact List.length_take_le _ _
      omega

/-- **The two halves of a strip are one node read in its two orientations** (Lemma 14.37): the run of the far word and
the same run reversed and dualized read one node of the slices of the runs, forward and as its dual, under one
member. -/
theorem stripPair_segSel (c : CutReads R) (n st len : ℕ) :
    ∃ (x y : DecoSel R ℕ) (j g g' : ℕ) (b : Bool),
      (joinSels ([ReadSeg.run st len false false .one, ReadSeg.run st len true true .one].map c.segSel)).shiftRefs n =
        .cat x y ∧ x.refs = [(j, g, b)] ∧ y.refs = [(j, g', !b)] ∧
      ∀ (lo : Letter → Fin R.letters) (P : DecoProgram),
        (decoSelLetters lo P x).length = (decoSelLetters lo P y).length :=
  ⟨_, _, (c.runEntry (st, len)).1 + n, c.termAddr .one, c.termAddr .one, true, rfl, rfl, rfl, fun lo P => by
    simp [decoSelLetters, CutReads.segSel, DecoSel.shiftRefs, runNode, joinSels]⟩

/-- **A stretch of a node carries a rail exactly when its letters do.** -/
theorem railIn_letters (P : DecoProgram) (rail : Letter → Bool) (w : ℕ) (b : Bool) (s e : ℕ) :
    railIn P rail w b s e = ((((decoWordAt P w b).map Prod.fst).drop s).take (e - s)).any rail := by
  unfold railIn
  rw [← List.map_drop, ← List.map_take, List.any_map]
  rfl

/-- **The first letters of a word and the last letters of its dual reading avoid a set of letters closed under the
dual** when the first letters do. -/
theorem any_far_false {Y Z : Word} {rail : Letter → Bool} (hY : ∀ y ∈ Y, rail y = false)
    (hd : ∀ a, rail (dualLetter a) = rail a) :
    (((Y ++ Z).drop 0).take Y.length).any rail = false ∧
      ((((Y ++ Z).map dualLetter).reverse.drop Z.length).take Y.length).any rail = false := by
  constructor
  · rw [List.drop_zero, List.take_left' rfl]
    exact List.any_eq_false.mpr fun y hy => by rw [hY y hy]; exact Bool.false_ne_true
  · rw [List.map_append, List.reverse_append, List.drop_left' (by simp), List.take_of_length_le (by simp)]
    refine List.any_eq_false.mpr fun a ha => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ha)
    rw [hd, hY y hy]
    exact Bool.false_ne_true

end Terms

/-! ## The segments and the pieces of the tables of an owner -/

section Owner

variable {L : ExactFieldPresentation} {R : RecordDatum L} {X : CompressedExpansion R.signature}
  {NT : NodeTables R.signature} {Dd : ReplayDeco} {hpos : ∀ a, 0 < R.readerCount a} {transportLabel : ℕ}
  {coreOf : ℕ → Option CoreKind} {rail : Letter → Bool} {p : MacroState}

/-- **The segments of a table coupon other than a strip are one-letter runs and literal letters**: the transport reads
its first target letter, a leaf every target letter at its four slots, another table of list `1` its literal
letters. -/
theorem passReadSegs_coupon_short (vi : ℕ) (r : Recipe) {l s t : ℕ}
    (hst : l = transportLabel ∨ ∀ b, coreOf l ≠ some (.sl b)) :
    ∀ sg ∈ ((passReadSegs X NT Dd hpos transportLabel coreOf rail p vi r (.coupon l s t) 0).lookup
        (inWords NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t))).getD [],
      ∀ st n rev d g, sg = .run st n rev d g → n ≤ 1 := by
  have hls : ∀ x b d sg, sg ∈ letterSegs (R := R) rail p x b d → ∀ st n rev d' g, sg = .run st n rev d' g → n ≤ 1 := by
    intro x b d sg hsg st n rev d' g hsg'
    unfold letterSegs at hsg
    split_ifs at hsg
    · exact absurd hsg List.not_mem_nil
    · rw [List.mem_singleton.mp hsg] at hsg'
      cases hsg'
      exact le_rfl
  intro sg hsg
  simp only [passReadSegs] at hsg
  split_ifs at hsg with hl1 htl
  · simp only [Nat.zero_add, List.lookup, beq_self_eq_true, Option.getD_some] at hsg
    exact hls _ _ _ sg hsg
  · rcases hst with hst | hst
    · exact absurd hst htl
    split at hsg
    · rename_i b hb
      exact absurd hb (hst b)
    · simp only [Nat.zero_add, List.lookup, beq_self_eq_true, Option.getD_some, List.mem_flatMap,
        List.mem_append] at hsg
      obtain ⟨j, -, hj⟩ := hsg
      rcases hj with ((hj | hj) | hj) | hj <;> exact hls _ _ _ sg hj
    · cases hX : X.table l (portWordAt (Dd.words p) (Dd.raOf p s, false))
          (portWordAt (Dd.words p) (Dd.raOf p t, false)) with
      | none =>
          rw [hX] at hsg
          exact absurd hsg (by simp)
      | some e =>
          rw [hX] at hsg
          simp only [Option.map_some, Option.toList_some, Nat.zero_add, List.lookup, beq_self_eq_true,
            Option.getD_some, List.mem_map] at hsg
          obtain ⟨a, -, rfl⟩ := hsg
          intro st n rev d g h
          cases h
  · exact absurd hsg (by simp)

/-- A stretch of a numbered piece is a stretch of a raw piece. -/
theorem mem_numberPieces_inr : ∀ (i : ℕ) (ps : List (RawPiece R)) {w : ℕ} {b : Bool} {s e : ℕ} {x : Option ℕ},
    (.inr (w, b, s, e, x) : KeyPiece R) ∈ numberPieces i ps → ∃ f, (.inr (w, b, s, e, f) : RawPiece R) ∈ ps
  | _, [], _, _, _, _, _, h => absurd h List.not_mem_nil
  | i, .inl s' :: ps, _, _, _, _, _, h => by
      simp only [numberPieces, List.mem_cons, reduceCtorEq, false_or] at h
      obtain ⟨f, hf⟩ := mem_numberPieces_inr i ps h
      exact ⟨f, List.mem_cons_of_mem _ hf⟩
  | i, .inr (w', b', s', e', true) :: ps, w, b, s, e, x, h => by
      simp only [numberPieces, List.mem_cons] at h
      rcases h with h | h
      · simp only [Sum.inr.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl, -⟩ := h
        exact ⟨true, List.mem_cons_self⟩
      · obtain ⟨f, hf⟩ := mem_numberPieces_inr (i + 1) ps h
        exact ⟨f, List.mem_cons_of_mem _ hf⟩
  | i, .inr (w', b', s', e', false) :: ps, w, b, s, e, x, h => by
      simp only [numberPieces, List.mem_cons] at h
      rcases h with h | h
      · simp only [Sum.inr.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl, -⟩ := h
        exact ⟨false, List.mem_cons_self⟩
      · obtain ⟨f, hf⟩ := mem_numberPieces_inr i ps h
        exact ⟨f, List.mem_cons_of_mem _ hf⟩

/-- **The stretches of the pieces of a transport and of a leaf have at most one letter.** -/
theorem passPieces_coupon_short {l s t : ℕ} (hst : l = transportLabel ∨ ∀ b, coreOf l ≠ some (.sl b)) :
    ∀ w b s' e f, (.inr (w, b, s', e, f) : RawPiece R) ∈
      ((passPieces X NT Dd hpos transportLabel coreOf rail p (.coupon l s t) 0).lookup
        (inWords NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t))).getD [] → e - s' ≤ 1 := by
  have hlp : ∀ j d w b s' e f, (.inr (w, b, s', e, f) : RawPiece R) = letterPiece Dd rail p t j d → e - s' ≤ 1 := by
    intro j d w b s' e f h
    unfold letterPiece at h
    split_ifs at h
    · simp only [Sum.inr.injEq, Prod.mk.injEq] at h
      obtain ⟨-, -, rfl, rfl, -⟩ := h
      omega
    · simp only [Sum.inr.injEq, Prod.mk.injEq] at h
      obtain ⟨-, -, rfl, rfl, -⟩ := h
      omega
  intro w b s' e f hx
  simp only [passPieces] at hx
  split_ifs at hx with hl1 htl
  · simp only [Nat.zero_add, List.lookup, beq_self_eq_true, Option.getD_some, List.mem_singleton] at hx
    exact hlp _ _ _ _ _ _ _ hx
  · rcases hst with hst | hst
    · exact absurd hst htl
    split at hx
    · rename_i b' hb
      exact absurd hb (hst b')
    · simp only [Nat.zero_add, List.lookup, beq_self_eq_true, Option.getD_some, List.mem_flatMap,
        List.mem_cons, List.not_mem_nil, or_false] at hx
      obtain ⟨j, -, hj⟩ := hx
      rcases hj with hj | hj | hj | hj <;> exact hlp _ _ _ _ _ _ _ hj
    · cases hX : X.table l (portWordAt (Dd.words p) (Dd.raOf p s, false))
          (portWordAt (Dd.words p) (Dd.raOf p t, false)) with
      | none =>
          rw [hX] at hx
          exact absurd hx (by simp)
      | some e' =>
          rw [hX] at hx
          simp at hx
  · exact absurd hx (by simp)

end Owner

/-! ## The tables of the route -/

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false

local notation "RD" => (routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
local notation "XE" => (routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table
local notation "TT" => routeTable X (routeTyping X)
local notation "TL" => (routeTable X (routeTyping X)).transportLabel
local notation "CO" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
local notation "LO" => (routeTableSide X).NT.listOne
local notation "TS" => letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)

/-- **The compiled expressions of the oracle and of the tracking elimination of the route are one** (`SimAt.expr`), at
the respelled terminal state, under the hypotheses of `routeDeco_laws`. -/
theorem finalExpr_route {p : MacroState} (hT : TerminalState TT p) (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped TT (routeTyping X)) (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p)
    (hpos : ∀ a, 0 < (RD).readerCount a) :
    (decoFinalW XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) (respellState p)).1 =
      (finalKt XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) (respellState p)).1 := by
  have hB := baseFacts_route X hT hprobes typed hlabels hLC
  have hL := routeDeco_laws X hT hprobes typed hlabels hLC
  obtain ⟨_, -, hsim, -⟩ := simAt_final_terminal _ _ TT _ _ _ hpos _ _ _ _ _ _ _
    (fun _ : ℕ => (1 : Multiplicative ℤ)) hB hL.passage
  exact hsim.expr

/-- **The segments read at a key of the tracking elimination of the route** are the values of the reads of the cut
graph there. -/
theorem lookup_keys_cutReadsOf {p : MacroState} (hpos : ∀ a, 0 < (RD).readerCount a) (TP : TablePieces LO TS)
    (ss : List CEnd) (rd : ℕ → ℕ → List (ℕ × ℕ)) (off : ℕ) :
    (cutReadsOf XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) LO TS (respellState p) TP ss
        rd).keys.lookup off =
      ((finalKt XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) (respellState p)).2.2.1.lookup
        off).map (originSegs XE (routeTableSide X).NT (routeDeco X p) hpos TL CO (routeRail X) (respellState p)) :=
  lookup_map_snd _ off _

/-- **At an island strip of the compiled expression of the route the value is the pair of the two runs of one node**
(Lemmas 14.22 and 14.37): two parts of as many letters, each with one reference, to one node of the slices of
the runs in its two orientations, at the positions with sharing read off the cut graph, placed after the program of
the replay. -/
theorem stripPairs_route {p : MacroState} (hT : TerminalState TT p) (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped TT (routeTyping X)) (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p)
    (hpos : ∀ a, 0 < (RD).readerCount a) (TP : TablePieces LO TS) (ss : List CEnd) (rd : ℕ → ℕ → List (ℕ × ℕ)) :
    ∀ off l s t, StripAt (routeStripL X)
        (finalKt XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) (respellState p)).1 off l s t →
      ∃ (x y : DecoSel (RD) ℕ) (j g g' : ℕ) (b : Bool),
        ((compactTurns (cutReadsOf XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) LO TS
            (respellState p) TP ss rd).build ((routeDeco X p).prog (respellState p)).length).lookup off).getD
            (.lit []) = .cat x y ∧
          x.refs = [(j, g, b)] ∧ y.refs = [(j, g', !b)] ∧
          ∀ lo : Letter → Fin (RD).letters,
            (decoSelLetters lo (compactProg (cutReadsOf XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO
              (routeRail X) LO TS (respellState p) TP ss rd).build ((routeDeco X p).prog (respellState p))) x).length =
            (decoSelLetters lo (compactProg (cutReadsOf XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO
              (routeRail X) LO TS (respellState p) TP ss rd).build ((routeDeco X p).prog (respellState p)))
                y).length := by
  intro off l s t hs
  have he := finalExpr_route X hT hprobes typed hlabels hLC hpos
  obtain ⟨v, k, r, hlook, hvr, hstrip, hl1, hne, b, hb⟩ :=
    stripAt_origin_route X hT hprobes typed hlabels hLC hpos (by rw [he]; exact hs)
  obtain ⟨st, len, hseg⟩ := stripAt_passReadSegs (X := XE) (hpos := hpos) (rail := routeRail X) (vi := v) (r := r)
    (routeStripL X) hl1 hne hb r 0 k s t hstrip
  rw [Nat.zero_add] at hseg
  have horig : originSegs XE (routeTableSide X).NT (routeDeco X p) hpos TL CO (routeRail X) (respellState p)
      (.word v k) = [.run st len false false .one, .run st len true true .one] := by
    simp only [originSegs, hvr]
    rw [hseg]
    rfl
  rw [lookup_compactTurns, lookup_build_turns, lookup_keys_cutReadsOf X hpos TP ss rd off, hlook, Option.map_some,
    horig, Option.map_some, Option.map_some, Option.getD_some]
  obtain ⟨x, y, j, g, g', b', hxy, hx, hy, hl⟩ := stripPair_segSel (cutReadsOf XE (routeTableSide X).NT TT
    (routeDeco X p) hpos TL CO (routeRail X) LO TS (respellState p) TP ss rd) ((routeDeco X p).prog
      (respellState p)).length st len
  exact ⟨x, y, j, g, g', b', hxy, hx, hy, fun lo => hl lo _⟩

/-- **At every table of the compiled expression of the route other than an island strip the references have at most one
letter** (Lemmas 14.22 and 14.37): the transport and the leaves read one-letter runs, the other
tables of list `1` literal
letters, at the positions with sharing read off the cut graph, placed after the program of the replay. -/
theorem tableRefsOne_route {p : MacroState} (hpos : ∀ a, 0 < (RD).readerCount a) (TP : TablePieces LO TS)
    (ss : List CEnd) (rd : ℕ → ℕ → List (ℕ × ℕ)) :
    ∀ off J, WordNodeAt (finalKt XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X)
        (respellState p)).1 off J →
      ∀ l s t, J = .table l s t → routeStripL X l = false →
        RefsOneLetter (compactProg (cutReadsOf XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) LO
            TS (respellState p) TP ss rd).build ((routeDeco X p).prog (respellState p)))
          (((compactTurns (cutReadsOf XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) LO TS
            (respellState p) TP ss rd).build ((routeDeco X p).prog (respellState p)).length).lookup off).getD
              (.lit [])) := by
  intro off J hJ l s t hJt hst
  subst hJt
  rw [lookup_compactTurns, lookup_build_turns, lookup_keys_cutReadsOf X hpos TP ss rd off]
  cases hk : (finalKt XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X)
      (respellState p)).2.2.1.lookup off with
  | none => trivial
  | some o =>
      obtain ⟨v, r, s', t', hvr, hc, hl1, rfl, rfl, ⟨k, rfl⟩, -, hsegs⟩ :=
        tableKey_finalKt XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) (respellState p) hJ hk
      simp only [Option.map_some, Option.getD_some]
      refine refsOneLetter_shiftRefs _ _ _ (refsOneLetter_joinSels _ _ fun x hx => ?_)
      obtain ⟨sg, hsg, rfl⟩ := List.mem_map.mp hx
      have hmem : (off, originSegs XE (routeTableSide X).NT (routeDeco X p) hpos TL CO (routeRail X) (respellState p)
          (.word v k)) ∈ (cutReadsOf XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) LO TS
            (respellState p) TP ss rd).keys := by
        refine mem_of_lookup_eq ?_
        rw [lookup_keys_cutReadsOf X hpos TP ss rd off, hk]
        rfl
      have hsg' : sg ∈ (cutReadsOf XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) LO TS
          (respellState p) TP ss rd).segs :=
        List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, hmem, hsg⟩)
      refine refsOneLetter_segSel _ (root_cutReadsOf XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO
        (routeRail X) LO TS (respellState p) TP) hsg' ?_
      rw [hsegs] at hsg
      have hst' : l = TL ∨ ∀ b, CO l ≠ some (.sl b) := by
        right
        intro b hb
        have : routeStripL X l = true := decide_eq_true ⟨b, hb⟩
        rw [this] at hst
        cases hst
      exact passReadSegs_coupon_short v r hst' sg hsg

/-- **The references of the values of the tables of the compiled expression of the route** (Lemmas 14.22 and 14.37): the
pairs of the two runs of one node at the island strips, references of at most one letter at the other tables, read at
every right lift. -/
theorem tableRefShape_route {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hpos : ∀ a, 0 < (RD).readerCount a)
    (TP : TablePieces LO TS) (ss : List CEnd) (rd : ℕ → ℕ → List (ℕ × ℕ)) {RT : RecordDatum (routeLetters X).K}
    {H : Type} [Group H] (TL' : LiftedLetters RT (RD).letters H) (X' : CompressedExpansion (RD).signature)
    (ws : WordProgram) (ρ : H) :
    WordNodesFit TL' X' ws (fun _ J off => TableRefShape
      (compactTurns (cutReadsOf XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) LO TS
        (respellState p) TP ss rd).build ((routeDeco X p).prog (respellState p)).length)
      (compactProg (cutReadsOf XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) LO TS
        (respellState p) TP ss rd).build ((routeDeco X p).prog (respellState p))) (routeStripL X) J off) ρ
      (finalKt XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) (respellState p)).1 0 :=
  wordNodesFit_tableRefShape TL' X' ws _ _ (routeStripL X) _ ρ
    (stripPairs_route X hT hprobes typed hlabels hLC hpos TP ss rd)
    (wordNodesFit_of_wordNodeAt TL' X' ws _ _ ρ 0 fun off J hJ l s t hJt hst => by
      rw [Nat.zero_add]
      exact tableRefsOne_route X hpos TP ss rd off J hJ l s t hJt hst)

/-- **The letters of a word of an owner in the decorated replay of the route are those of the respelled state.** -/
theorem letters_decoWordAt_route {p : MacroState} {v : ℕ} {r : Recipe}
    (hr : (vertexAt (respellState p) v).1 = .inr r) {a : ℕ} (ha : a ∈ r.addresses) :
    (decoWordAt ((routeDeco X p).prog (respellState p)) ((routeDeco X p).raOf (respellState p) a) true).map
      Prod.fst = (respellState p).1.1.word a := by
  have hmem : a ∈ recipeAddrs (respellState p) :=
    TrackW.mem_recipeAddrs_of_vertex (respellState p) (vertexAt_mem (respellState p) (lt_of_vertexAt_inr hr)) hr a ha
  show ((compressDeco (derivedProg fun _ => routeRecipeDatum X p) wrapperAddr (respellState p)).word
    (derivedRa (fun _ => routeRecipeDatum X p) (respellState p) a)).map Prod.fst = _
  rw [word_derivedRa _ _ hmem, List.map_map]
  exact map_fst_recipeLabelled _ _ _

/-- **The words of an island strip of an owner of the respelled terminal state of the route** (Lemma 14.22): the source
is the enlarged port `[Aᵛ, Aᵛ, A]` of the strand of its shore, the target `Y [Aᵛ, Aᵛ, A] Yᵛ` for a word `Y` of old
letters. -/
theorem stripWords_route {p : MacroState} (hT : TerminalState TT p) (typed : p.RouteTyped TT (routeTyping X))
    {v : ℕ} {r : Recipe} (hr : (vertexAt (respellState p) v).1 = .inr r) {l s t : ℕ}
    (hc : Expr.coupon l s t ∈ leavesOf r) {b : Bool} (hk : CO l = some (.sl b)) :
    ∃ (A : ℕ) (Y : Word), (∀ y ∈ Y, y.1 ∈ (TT).oldLetters) ∧ (respellState p).1.1.word s = enlargedLegWord A ∧
      (respellState p).1.1.word t = Y ++ (enlargedLegWord A ++ WordNode.dualWord Y) := by
  have hv := vertexAt_mem (respellState p) (lt_of_vertexAt_inr hr)
  obtain ⟨v₀, hv₀, r₀, hr₀, c, hc₀, e1, e2, e3, -, -⟩ :=
    respell_triple hT.wellFormed.recipes hv hr (triple_of_coupon_mem_leavesOf hc)
  rw [e2.word, e3.word]
  simp only at e1
  rw [e1] at hk
  obtain ⟨-, -, -, hisl, -⟩ := typed.2.2.2 v₀ hv₀ r₀ hr₀ c hc₀
  obtain ⟨s', hs'⟩ := mem_islandLabels_of_routeCoreOf TT hk
  obtain ⟨Y, hY, hYeq⟩ := coreShapeAt_of_coreShapeOf (T := TT)
    (types := routeTypes TT (routeKeyData X (routeTyping X)).couponType (routeKeyData X (routeTyping X)).extraTypes)
    (lab := (TT).islandLabel) (routeCoreNodup X (routeTyping X)) hk (hisl s' hs')
  obtain ⟨hw1, hw2⟩ := Prod.mk.inj hYeq
  exact ⟨(TT).L.strand b, Y, hY, hw1, hw2⟩

/-- **The stretches of the pieces of an island strip of the route carry no rail** (Lemma 14.22): its far word is a word
of old letters, read forward at the start of the target and dualized at the end of its dual reading. -/
theorem stripPieces_railFree_route {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hpos : ∀ a, 0 < (RD).readerCount a)
    {v : ℕ} {r : Recipe} (hr : (vertexAt (respellState p) v).1 = .inr r) {l s t : ℕ}
    (hc : Expr.coupon l s t ∈ leavesOf r) (hl1 : LO l = true) (hne : l ≠ TL) {b : Bool} (hb : CO l = some (.sl b))
    (S : SharedPositions (RD)) (x : ℕ) :
    (numberPieces 0 (((passPieces XE (routeTableSide X).NT (routeDeco X p) hpos TL CO (routeRail X) (respellState p)
        (.coupon l s t) 0).lookup x).getD [])).any
      (pieceHasRail (compactProg S ((routeDeco X p).prog (respellState p))) (routeRail X)) = false := by
  have hB := baseFacts_route X hT hprobes typed hlabels hLC
  have hv := vertexAt_mem (respellState p) (lt_of_vertexAt_inr hr)
  have htr := triple_of_coupon_mem_leavesOf hc
  have hsa : s ∈ r.addresses := (recipeTriples_addresses r _ htr).1
  have hta : t ∈ r.addresses := (recipeTriples_addresses r _ htr).2
  obtain ⟨A, Y, hY, hws, hwt⟩ := stripWords_route X hT typed hr hc hb
  have hlt := letters_decoWordAt_route X hr hta
  have hns : ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) s)).length = 3 := by
    have h : ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) s)).length =
        ((respellState p).1.1.word s).length :=
      segsLen_terminal (NT := (routeTableSide X).NT) (rail := routeRail X) hB.segs hv hr hsa
    rw [h, hws]
    rfl
  have hnt : ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) t)).length =
      Y.length + 3 + Y.length := by
    have h : ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) t)).length =
        ((respellState p).1.1.word t).length :=
      segsLen_terminal (NT := (routeTableSide X).NT) (rail := routeRail X) hB.segs hv hr hta
    rw [h, hwt]
    simp [enlargedLegWord, WordNode.dualWord]
    omega
  have hlen : (decoWordAt ((routeDeco X p).prog (respellState p)) ((routeDeco X p).raOf (respellState p) t)
      true).length = Y.length + 3 + Y.length := by
    rw [← List.length_map Prod.fst, hlt, hwt]
    simp [enlargedLegWord, WordNode.dualWord]
    omega
  have hlenf : (decoWordAt ((routeDeco X p).prog (respellState p)) ((routeDeco X p).raOf (respellState p) t)
      false).length = Y.length + 3 + Y.length := by
    rw [← hlen, length_decoWordAt, length_decoWordAt]
  have hZ : (enlargedLegWord A ++ WordNode.dualWord Y).length = Y.length + 3 := by
    simp [enlargedLegWord, WordNode.dualWord]
  have hYr : ∀ y ∈ Y, routeRail X y = false := fun y hy => routeRail_old X y (hY y hy)
  obtain ⟨h1, h2⟩ := any_far_false (Z := enlargedLegWord A ++ WordNode.dualWord Y) hYr (routeRail_dual X)
  have e1 : pieceHasRail (compactProg S ((routeDeco X p).prog (respellState p))) (routeRail X)
      (.inr ((routeDeco X p).raOf (respellState p) t, true, 0, Y.length, some 0) : KeyPiece (RD)) = false := by
    rw [pieceHasRail_compactProg S _ (routeRail X)
      (q := (.inr ((routeDeco X p).raOf (respellState p) t, true, 0, Y.length, some 0) : KeyPiece (RD)))
      (by show Y.length ≤ _; rw [hlen]; omega)]
    show railIn _ (routeRail X) _ true 0 Y.length = false
    rw [railIn_letters, hlt, hwt, Nat.sub_zero]
    exact h1
  have e2 : pieceHasRail (compactProg S ((routeDeco X p).prog (respellState p))) (routeRail X)
      (.inr ((routeDeco X p).raOf (respellState p) t, false, Y.length + 3, Y.length + 3 + Y.length, some 1) :
        KeyPiece (RD)) = false := by
    rw [pieceHasRail_compactProg S _ (routeRail X)
      (q := (.inr ((routeDeco X p).raOf (respellState p) t, false, Y.length + 3, Y.length + 3 + Y.length, some 1) :
        KeyPiece (RD)))
      (by show _ ≤ _; rw [hlenf])]
    show railIn _ (routeRail X) _ false (Y.length + 3) (Y.length + 3 + Y.length) = false
    rw [railIn_letters, letters_decoWordAt_false,
      show (fun x : DecoLetter => dualLetter x.1) = dualLetter ∘ Prod.fst from rfl, ← List.map_map, hlt, hwt,
      show Y.length + 3 + Y.length - (Y.length + 3) = Y.length by omega, ← hZ]
    exact h2
  have hk : (Y.length + 3 + Y.length - 3) / 2 = Y.length := by omega
  have hk' : Y.length + 3 + Y.length - Y.length = Y.length + 3 := by omega
  simp only [passPieces, hl1, ↓reduceIte, hne, hb, hns, hnt, hk, hk', List.lookup]
  split
  · simp only [Option.getD_some, numberPieces, List.any_cons, List.any_nil, Bool.or_false, e1, e2]
  · rfl

/-- **At a key of a table of the compiled expression of the route whose pieces carry a rail every stretch has at most
one letter** (Lemmas 14.22, 14.36 and 14.37): the transport and the leaves read one letter per
piece, the other tables of
list `1` literal letters, and the pieces of an island strip carry no rail. -/
theorem tableShort_route {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hpos : ∀ a, 0 < (RD).readerCount a)
    (S : SharedPositions (RD)) :
    ∀ off J, WordNodeAt (finalKt XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X)
        (respellState p)).1 off J →
      ((((finalKt XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) (respellState p)).2.2.1.lookup
          off).map (originPieces XE (routeTableSide X).NT (routeDeco X p) hpos TL CO (routeRail X)
            (respellState p))).getD []).any
        (pieceHasRail (compactProg S ((routeDeco X p).prog (respellState p))) (routeRail X)) = true →
      ∀ l s t, J = .table l s t → ∀ w b s' e x, (.inr (w, b, s', e, x) : KeyPiece (RD)) ∈
        (((finalKt XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) (respellState p)).2.2.1.lookup
          off).map (originPieces XE (routeTableSide X).NT (routeDeco X p) hpos TL CO (routeRail X)
            (respellState p))).getD [] →
        (pieceLetters (XE).letterOf (compactProg S ((routeDeco X p).prog (respellState p)))
          (.inr (w, b, s', e, x))).length ≤ 1 := by
  intro off J hJ hany l s t hJt w b s' e x hx
  subst hJt
  cases hk : (finalKt XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X)
      (respellState p)).2.2.1.lookup off with
  | none =>
      rw [hk] at hany
      exact absurd hany (by simp)
  | some o =>
      obtain ⟨v, r, s₁, t₁, hvr, hc, hl1, rfl, rfl, ⟨k, rfl⟩, hpieces, -⟩ :=
        tableKey_finalKt XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) (respellState p) hJ hk
      rw [hk, Option.map_some, Option.getD_some, hpieces] at hany hx
      have hlen : (pieceLetters (XE).letterOf (compactProg S ((routeDeco X p).prog (respellState p)))
          (.inr (w, b, s', e, x))).length ≤ e - s' := by
        simp only [pieceLetters, List.length_take]
        omega
      by_cases hst : l = TL ∨ ∀ b', CO l ≠ some (.sl b')
      · obtain ⟨f, hf⟩ := mem_numberPieces_inr 0 _ hx
        have := passPieces_coupon_short hst w b s' e f hf
        omega
      · exfalso
        have hne : l ≠ TL := fun h => hst (Or.inl h)
        obtain ⟨b', hb'⟩ : ∃ b', CO l = some (.sl b') := by
          by_contra hcon
          exact hst (Or.inr fun b' hb' => hcon ⟨b', hb'⟩)
        rw [stripPieces_railFree_route X hT hprobes typed hlabels hLC hpos hvr hc hl1 hne hb' S] at hany
        exact Bool.false_ne_true hany

/-- **At a key of a table of the compiled expression of the route whose pieces carry a rail every stretch has at most
one letter**, read at every right lift. -/
theorem tableShortFit_route {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hpos : ∀ a, 0 < (RD).readerCount a)
    (S : SharedPositions (RD)) {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H]
    (TL' : LiftedLetters RT (RD).letters H) (X' : CompressedExpansion (RD).signature) (ws : WordProgram) (ρ : H) :
    WordNodesFit TL' X' ws (fun _ J o =>
      ((((finalKt XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) (respellState p)).2.2.1.lookup
          o).map (originPieces XE (routeTableSide X).NT (routeDeco X p) hpos TL CO (routeRail X)
            (respellState p))).getD []).any
        (pieceHasRail (compactProg S ((routeDeco X p).prog (respellState p))) (routeRail X)) = true →
      ∀ l s t, J = .table l s t → ∀ w b s' e x, (.inr (w, b, s', e, x) : KeyPiece (RD)) ∈
        (((finalKt XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) (respellState p)).2.2.1.lookup
          o).map (originPieces XE (routeTableSide X).NT (routeDeco X p) hpos TL CO (routeRail X)
            (respellState p))).getD [] →
        (pieceLetters (XE).letterOf (compactProg S ((routeDeco X p).prog (respellState p)))
          (.inr (w, b, s', e, x))).length ≤ 1)
      ρ (finalKt XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) (respellState p)).1 0 :=
  wordNodesFit_of_wordNodeAt TL' X' ws _ _ ρ 0 fun off J hJ => by
    rw [Nat.zero_add]
    exact tableShort_route X hT hprobes typed hlabels hLC hpos S off J hJ

end Route

end CutGraph

end SymPlGH.Record.Direct
