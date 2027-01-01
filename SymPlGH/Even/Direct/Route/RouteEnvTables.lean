module

public import SymPlGH.Even.Direct.RouteWalk.RouteWalkTurns
public import SymPlGH.Even.Direct.Route.RouteEnvIn
public import SymPlGH.Even.Direct.CompactPhiW

/-!
# The tables and the starts of the environment of an entry of the route

For Lemmas 14.34 and 14.37: the decorated word program has polynomial size and every group word is evaluated once;
the position of a letter is the slot image of its start variable under the product of the decorations on its path;
with the starts of the strands (Lemma 14.34) and the rails as summed letters (Lemma 14.37), read
at the typed datum of Lemma 14.24.

* The compressed program of the route writes no decoration node (`KeyRuns.plain_compactDecoW`): its nodes are letters,
  concatenations, duals, cuts and the empty word. The standalone nodes of the positions with sharing decorate only by
  the group words of their normal forms, which the shared words extend. So the decorations of the decorated program of
  an entry address only shared words (`decos_compactProg_build_lt`), the hypothesis of the reading at the extended
  words of the merged table (`rwDT_eq_oracleWords`); the shared words start with the unit word (`build_words_zero`)
  and the words of the merged table extend them (`extendsW_routeMerged`, `routeMerged_words_zero`).
* The reading of the start marks at a tuple (`marksReading`) starts a label without a mark at the slot `0`
  (`marksReading_start_of_find?_none`), and a label with a mark at the label of its variable wherever the reading of
  the starts does (`marksReading_start_of_startsReading`); so the start facts of the turn slots pass to it
  (`hstart_marks_mapAddr`, from `hstart_mapAddr` at an expression with its ports moved).
* The typed table of the turn slots, its values read off the program of pairs, holds at every word node with the lifts
  of the route the tokens of the typed oracle of the walk at the values of the group words at the stored lists of the
  leaves (`otAt_tdOTabMix_walk`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (startSlot)

/-! ## The compressed program writes no decoration node -/

namespace KeyRuns

/-- An interval of a word of a plain program leaves it plain. -/
theorem plain_slice {ps : DecoProgram} (h : ps.Plain) (a k n : ℕ) : (slice ps a k n).1.Plain :=
  plain_piece _ (plain_piece ps h a (k + n) true) _ k false

/-- The image of a node of a straight-line program of the keys leaves the program plain. -/
theorem plain_transStep (src : ℕ × ℕ × ℕ × ℕ) {st : DecoProgram × List ℕ} (h : st.1.Plain) :
    ∀ n : KNode, (transStep src st n).1.Plain
  | .ports _ => h
  | .reps _ => h
  | .sub _ k n => plain_slice h _ k n
  | .cat _ _ => plain_push h fun _ _ e => DecoNode.noConfusion e
  | .dual _ => plain_push h fun _ _ e => DecoNode.noConfusion e
  | .empty => h

/-- Folding the translation step keeps a program plain. -/
theorem plain_foldl_transStep (src : ℕ × ℕ × ℕ × ℕ) :
    ∀ (ns : List KNode) (st : DecoProgram × List ℕ), st.1.Plain → (ns.foldl (transStep src) st).1.Plain
  | [], _, h => h
  | n :: ns, _, h => plain_foldl_transStep src ns _ (plain_transStep src h n)

/-- The concatenations of the port words leave a plain program plain. -/
theorem plain_portCat (wa : ℕ → ℕ) (z : ℕ) :
    ∀ (ps : DecoProgram) (qs : List (ℕ × Bool)), ps.Plain → (portCat wa z ps qs).1.Plain
  | _, [], h => h
  | ps, q :: qs, h => by
      have ha : (if q.2 then DecoProgram.push ps (.dual (wa q.1)) else (ps, wa q.1)).1.Plain := by
        split
        · exact plain_push h fun _ _ e => DecoNode.noConfusion e
        · exact h
      exact plain_push (plain_portCat wa z _ qs ha) fun _ _ e => DecoNode.noConfusion e

/-- A plain program followed by its pointwise-flipped copy is plain. -/
theorem plain_withFlip {ps : DecoProgram} (h : ps.Plain) : (withFlip ps).Plain := by
  unfold withFlip
  intro n hn g j e
  rcases List.mem_append.mp hn with hn | hn
  · exact h n hn g j e
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hn
    cases m with
    | deco g' j' => exact h _ hm g' j' rfl
    | empty => simp [flipNode] at e
    | letter _ => simp [flipNode] at e
    | cat _ _ => simp [flipNode] at e
    | dual _ => simp [flipNode] at e

/-- Letters written one by one leave a plain program plain. -/
theorem plain_pushLetters (ls : List (Letter × StrandStart)) (ps : DecoProgram) (z : ℕ) (h : ps.Plain) :
    (pushLetters ps z ls).1.Plain := by
  unfold pushLetters
  suffices ∀ (ls : List (Letter × StrandStart)) (st : DecoProgram × ℕ), st.1.Plain →
      (ls.foldl (fun st t => let x := DecoProgram.push st.1 (.letter t); DecoProgram.push x.1 (.cat st.2 x.2))
        st).1.Plain from this ls _ h
  intro ls
  induction ls with
  | nil => exact fun _ h => h
  | cons t ls ih =>
      intro st h
      exact ih _ (plain_push (plain_push h fun _ _ e => DecoNode.noConfusion e) fun _ _ e => DecoNode.noConfusion e)

/-- The four sources of the straight-line program of the keys form a plain program. -/
theorem plain_slpSources (p : MacroState) (reps : List (ℕ × ℕ × ℕ)) : (slpSources p reps).1.Plain := by
  unfold slpSources
  exact plain_pushLetters _ _ _ (plain_pushLetters _ _ _ (plain_portCat _ _ _ _ (plain_portCat _ _ _ _
    (plain_withFlip (plain_ribbonProgram p)))))

/-- The written recipe words of the straight-line program of the keys form a plain program. -/
theorem plain_slpChains (p : MacroState) (S : KeySLP) : (slpChains p S).1.Plain := by
  unfold slpChains transNodes
  exact plain_foldl_transStep _ _ _ (plain_slpSources p _)

/-- **The compressed program of the route writes no decoration node** (Lemma 14.34): its nodes are the letters, the
concatenations and the duals of the sources and of the written recipe words, the cuts of the circles and at the
representative starts, the empty word, and the slice nodes of the pieces. -/
theorem plain_compactDecoW (p : MacroState) (S : KeySLP) (cuts : List (ℕ × ℕ)) :
    (compactDecoW p (slpChains p S) cuts).Plain := by
  have h : (compactDeco p (slpChains p S) cuts).Plain := by
    unfold compactDeco
    exact plain_compressDeco (plain_cutStarts _ _ _ _ (plain_slpChains p S))
  unfold compactDecoW sliceFold sliceRun
  exact plain_foldl_transStep _ _ _ h

end KeyRuns

/-! ## The decorations of the decorated program of an entry -/

section Decos

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- Moving the references of a program keeps its decorations. -/
theorem decos_shiftRefs (n : ℕ) (Q : DecoProgram) : (Q.shiftRefs n).decos = Q.decos := by
  unfold DecoProgram.decos DecoProgram.shiftRefs
  rw [List.filterMap_map]
  congr 1
  funext nd
  cases nd <;> rfl

/-- **The decorations of a compact program** are those of the compressed program and of the standalone nodes. -/
theorem decos_compactProg (S : SharedPositions R) (Pc : DecoProgram) :
    (compactProg S Pc).decos = Pc.decos ++ S.extra.decos := by
  rw [compactProg, decos_append, decos_shiftRefs]

/-- The decorations of a program with its decorations below a bound lie below it. -/
theorem lt_of_mem_decos_of_decosBelow {B : ℕ} {Q : DecoProgram} (h : CutGraph.DecosBelow B Q) :
    ∀ g ∈ Q.decos, g < B := by
  intro g hg
  obtain ⟨nd, hnd, he⟩ := List.mem_filterMap.mp hg
  cases nd with
  | deco g' j =>
      simp only [Option.some.injEq] at he
      subst he
      exact h _ j hnd
  | empty => cases he
  | letter _ => cases he
  | cat _ _ => cases he
  | dual _ => cases he

/-- **The decorations of the decorated program of an entry address only shared words**
(Lemmas 14.34 and 14.37): over a plain
compressed program, the decorations are those of the value word as decorated nodes, the group words of the normal forms
of the functions (`CutReads.trans_decos`), which the shared words extend (`CutReads.members_ext`). -/
theorem decos_compactProg_build_lt (c : CutGraph.CutReads R) {Pc : DecoProgram} (hPc : Pc.Plain) :
    ∀ g ∈ (compactProg c.build Pc).decos, g < c.build.words.length := by
  intro g hg
  rw [decos_compactProg, decos_of_plain hPc, List.nil_append] at hg
  obtain ⟨Q, hQ⟩ := c.members_ext
  have hlt := lt_of_mem_decos_of_decosBelow c.trans_decos g hg
  show g < c.members.1.length
  rw [hQ, List.length_append]
  omega

/-- **The decorations of the program of an entry of the route address only shared words** (Lemmas 14.34 and 14.37): the
compressed program written from a straight-line program of the keys is plain (`KeyRuns.plain_compactDecoW`). -/
theorem routeDecos_lt (c : CutGraph.CutReads R) (p : MacroState) (S : KeyRuns.KeySLP) (cuts : List (ℕ × ℕ)) :
    ∀ g ∈ (compactProg c.build (KeyRuns.compactDecoW p (KeyRuns.slpChains p S) cuts)).decos,
      g < c.build.words.length :=
  decos_compactProg_build_lt c (KeyRuns.plain_compactDecoW p S cuts)

/-- **The shared words of the positions with sharing start with the unit word.** -/
theorem build_words_zero (c : CutGraph.CutReads R) : c.build.words[0]? = some .one := by
  obtain ⟨Q, hQ⟩ := c.members_spec.1
  show c.members.1[0]? = some .one
  rw [hQ, List.getElem?_append_left (List.getElem?_eq_some_iff.mp c.terms_unit).1]
  exact c.terms_unit

/-- **The words of the merged table extend the shared words** (Lemma 14.37): every piece read appends words. -/
theorem extendsW_routeMerged (S : SharedPositions R) (Pc : DecoProgram) (tab : List (ℕ × ℕ)) (rail : Letter → Bool)
    (cv : List (ℕ × DecoSel R ℕ)) (origs : List (ℕ × List (KeyPiece R))) :
    ExtendsW S.words (routeMerged S Pc tab rail cv origs).2 :=
  mergeTurnsW_ext _ _ _ _ _ _ _

/-- **The words of the merged table start with the unit word** when the shared words do. -/
theorem routeMerged_words_zero (S : SharedPositions R) (Pc : DecoProgram) (tab : List (ℕ × ℕ)) (rail : Letter → Bool)
    (cv : List (ℕ × DecoSel R ℕ)) (origs : List (ℕ × List (KeyPiece R))) (h0 : S.words[0]? = some .one) :
    (routeMerged S Pc tab rail cv origs).2[0]? = some .one := by
  obtain ⟨t, ht⟩ := extendsW_routeMerged S Pc tab rail cv origs
  rw [ht, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h0).1]
  exact h0

end Decos

/-! ## The reading of the start marks -/

section Starts

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- The value of a key in a list of pairs is the value of the first pair with that key. -/
theorem lookup_eq_find?_map {β : Type} (lab : ℕ × ℕ) :
    ∀ l : List ((ℕ × ℕ) × β), l.lookup lab = (l.find? fun s => s.1 == lab).map Prod.snd
  | [] => rfl
  | (k, b) :: l => by
      rw [List.lookup_cons, List.find?_cons]
      by_cases h : k = lab
      · subst h
        simp only [beq_self_eq_true, Option.map_some]
      · have h1 : (lab == k) = false := beq_false_of_ne (Ne.symm h)
        have h2 : (k == lab) = false := beq_false_of_ne h
        simp only [h1, h2]
        exact lookup_eq_find?_map lab l

/-- **The reading of the start marks starts a label without a mark at its fixed slot.** -/
theorem marksReading_start_of_find?_none {d : ℕ} (lo : Letter → Fin R.letters)
    (slot0 : (a : Fin R.letters) → Fin (R.readerCount a)) (marks : List ((ℕ × ℕ) × ℕ)) (y : List (Fin d))
    (vals : ℕ → R.Perms) {lab : ℕ × ℕ} (h : marks.find? (fun s => s.1 == lab) = none) (a : Fin R.letters) :
    (marksReading lo slot0 marks y vals).start lab a = slot0 a := by
  simp only [marksReading, lookup_eq_find?_map, h, Option.map_none, Option.bind_none, startSlot]

/-- **The reading of the start marks starts every label without a mark at the slot `0`** when the fixed slot is `0`
(the hypothesis `hzero` of `rwRailSlots`). -/
theorem marksReading_start_zero {d : ℕ} (lo : Letter → Fin R.letters)
    (slot0 : (a : Fin R.letters) → Fin (R.readerCount a)) (hslot0 : ∀ a, (slot0 a : ℕ) = 0)
    (marks : List ((ℕ × ℕ) × ℕ)) (vals : ℕ → R.Perms) :
    ∀ (y : List (Fin d)) (lab : ℕ × ℕ) (a : Fin R.letters), marks.find? (fun s => s.1 == lab) = none →
      (((marksReading lo slot0 marks y vals).start lab a : Fin _) : ℕ) = 0 := fun y lab a h => by
  rw [marksReading_start_of_find?_none lo slot0 marks y vals h a, hslot0]

/-- **The reading of the start marks reads the label of a start where the reading of the starts
does** (Lemma 14.34): at the starts at the variables `marks` and no start at a turn slot, when the
fixed slot is `0`, at the start
variable of a label the two readings start the label at the same slot whenever the tuple reads there the slot of the
reading of the starts. -/
theorem marksReading_start_of_startsReading {d : ℕ} (X : CompressedExpansion R.signature) (ws : WordProgram)
    (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
    (hpos : ∀ a, 0 < R.readerCount a) (slot0 : (a : Fin R.letters) → Fin (R.readerCount a))
    (hslot0 : ∀ a, (slot0 a : ℕ) = 0) (marks : List ((ℕ × ℕ) × ℕ)) (c : CExpr R.signature) (y : List (Fin d))
    (decoVal vals : ℕ → R.Perms) (lab : ℕ × ℕ) (a : Fin R.letters)
    (h : (y[((marks.find? fun s => s.1 == lab).map Prod.snd).getD 0]?).map Fin.val =
      some ((startsReading X ws letterCup hpos (marks, []) c y [] decoVal).start lab a).val) :
    (y[((marks.find? fun s => s.1 == lab).map Prod.snd).getD 0]?).map Fin.val =
      some ((marksReading X.letterOf slot0 marks y vals).start lab a).val := by
  cases hf : marks.find? (fun s => s.1 == lab) with
  | none =>
      rw [hf] at h
      rw [marksReading_start_of_find?_none X.letterOf slot0 marks y vals hf, hslot0]
      rw [startsReading_start_unmarked X ws letterCup hpos (marks, []) c y decoVal lab hf a] at h
      exact h
  | some s =>
      rw [hf] at h
      simp only [Option.map_some, Option.getD_some] at h ⊢
      rw [startsReading_start X ws letterCup hpos (marks, []) c y [] decoVal lab s hf a] at h
      cases hy : y[s.2]? with
      | none =>
          rw [hy] at h
          exact absurd h (by simp)
      | some v =>
          rw [hy] at h
          have hsv : slotVal y s.2 = v.val := by simp [slotVal, hy]
          rw [hsv, Option.map_some, Option.some.injEq] at h
          have hlt : v.val < R.readerCount a := by
            rw [h]
            exact Nat.mod_lt _ (hpos a)
          simp only [Option.map_some, marksReading, lookup_eq_find?_map, hf, Option.bind_some, hy, startSlot,
            hlt, ↓reduceDIte]

end Starts

/-! ## The start facts at the reading of the start marks -/

section Marks

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [R₀.PrincipalReaders] {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) {ws ws' : WordProgram}
  {f : ℕ × Bool → ℕ × Bool}

/-- **The start of every reference slot accepted by `good` is read at its start variable by the reading of the start
marks** at the expression with its ports moved (Lemmas 14.34 and 14.37; the hypothesis `hstart`
of `turnsAtValuesK_route` at the reading `marksReading`): `hstart_mapAddr` with the starts at the variables `marks`,
the reading of the starts and the reading of the start marks starting the labels alike
(`marksReading_start_of_startsReading`). -/
theorem hstart_marks_mapAddr {d : ℕ} {readers : Fin R₀.letters → ℕ}
    (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
    (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (tl : Letter → H → Letter)
    {loT : Letter → Fin RT.letters} (hlo : ∀ x l, loT (tl x l) = T.lo l (X.letterOf x))
    (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
    (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
    (hpos : ∀ a, 0 < R₀.readerCount a) (slot0 : (a : Fin R₀.letters) → Fin (R₀.readerCount a))
    (hslot0 : ∀ a, (slot0 a : ℕ) = 0) (c : CExpr R₀.signature) (marks : List ((ℕ × ℕ) × ℕ))
    (a₀ : ℕ × ℕ → Fin R₀.letters) (κ : ℕ × ℕ → R₀.sorts) {e : OExpr R₀.signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars X ws c = some (⟨[], [], e⟩, ps)) (turns : List (ℕ × DecoSel R₀ ℕ)) (P : DecoProgram)
    (wp wp' : CExpr R₀.signature → List ℕ)
    (hwp : ∀ e : CExpr R₀.signature, e.PortsMoved ws ws' f → wp' (e.mapAddr f) = wp e)
    (hc : c.PortsMoved ws ws' f) (good : ℕ × DecoLetter → Prop)
    (hdata : ∀ (m : ℕ) (dl : ℕ × DecoLetter), (routeTurnData T tl X ws hreaders₀ c turns P wp)[m]? = some (Sum.inl dl) →
      ∃ u : DecoLetter, dl.2.2.1 = u.2.1 ∧ (∃ l : H, dl.2.1 = tl u.1 l) ∧ R₀.letterSort (X.letterOf u.1) = κ u.2.1)
    (hcov : TurnLabelsStarted (routeTurnData T tl X ws hreaders₀ c turns P wp) (marks, []) good)
    (hread : ∀ s ∈ marks, ∃ a, (CExpr.varKinds c)[s.2]? = some (some a)) (hkind : MarksKinds κ c (marks, []))
    {G : Type} [One G] (code : G ↪ Fin d) (natural : Fin R₀.signature.coupons → H → Prop)
    (outP : CExpr R₀.signature → H) (y : List (Fin d)) (hy : RouteDom readers code natural outP (c.mapAddr f) y)
    (vals : ℕ → R₀.Perms) :
    ∀ (m : ℕ) (dl : ℕ × DecoLetter),
      (routeTurnData T tl X ws' hreaders₀ (c.mapAddr f) turns P wp')[m]? = some (Sum.inl dl) → good dl →
      (T.liftKinds 1 e).getD
          (ps.getD (turnStartVar marks (routeTurnData T tl X ws' hreaders₀ (c.mapAddr f) turns P wp') m) 0) .unit =
          .reader (T.lo (routeStart T X ws' (c.mapAddr f) (marks, []) a₀ dl.2.2.1).1
            (routeStart T X ws' (c.mapAddr f) (marks, []) a₀ dl.2.2.1).2) ∧
        (y[turnStartVar marks (routeTurnData T tl X ws' hreaders₀ (c.mapAddr f) turns P wp') m]?).map Fin.val =
          some ((marksReading X.letterOf slot0 marks y vals).start dl.2.2.1 (untyped (loT dl.2.1))).val := by
  intro m dl hdm hg
  obtain ⟨h1, h2⟩ := hstart_mapAddr T X hreaders hreaders₀ tl hlo untyped hcount letterCup hpos c (marks, []) a₀ κ hE
    turns P wp wp' hwp hc good hdata hcov hread hkind code natural outP y hy vals m dl hdm hg
  refine ⟨h1, ?_⟩
  have hsv : turnStartVar marks (routeTurnData T tl X ws' hreaders₀ (c.mapAddr f) turns P wp') m =
      ((marks.find? fun s => s.1 == dl.2.2.1).map Prod.snd).getD 0 := by
    simp only [turnStartVar, hdm]
  rw [hsv] at h2 ⊢
  exact marksReading_start_of_startsReading X ws' letterCup hpos slot0 hslot0 marks (c.mapAddr f) y vals vals
    dl.2.2.1 (untyped (loT dl.2.1)) h2

end Marks

/-! ## The typed table of the turn slots at the oracle of the walk -/

section Tables

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [R₀.PrincipalReaders] {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) {d : ℕ} (code : RT.Perms ↪ Fin d)
  (act : H → RT.Perms → RT.Perms) {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))}
  (hact : ∀ t g, τ t * RT.slotSigma g = RT.slotSigma (act t g) * τ t) (hmul : ∀ t u, τ (t * u) = τ t * τ u)

end Tables

end SymPlGH.Record.Direct
