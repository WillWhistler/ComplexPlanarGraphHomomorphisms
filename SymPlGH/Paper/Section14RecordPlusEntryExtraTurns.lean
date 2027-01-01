module

public import SymPlGH.Paper.Section14RecordPlusEntryValuesAssembly
public import SymPlGH.Paper.Section14RecordPlusEntryValuesStartChains
public import SymPlGH.Paper.Section14RecordPlusRunsChainNormStarts

/-!
# The turn slots at the leaves of their own of `D⁺` (Section 14.10, Lemma 14.47; Lemma 14.37)

A turn datum without decorations, under a member whose value is the value of a chain from the start of a run
(`Record.startVal`), and labelled by the variable of that start, is reached from the reader of the start by a chain of
letters whose transport follows the value of the turn slot (`startTurn_follows`).

The leaves of their own of the word nodes of `D⁺` (the bends on the ports of literal letters, the tables) are labelled
by the start found by the search (`Record.extraWalk`), and carry no decorations; so at every turn slot of such a node,
when the search succeeds and the member of its offset has the value of the chain found, the turn slot is reached along
a chain following its value (`plusExtraTurn_chain`, and `plusExtras_turns` in the form used at the other turn slots by
`plusOracle_eq_flow`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {P : PlusData} (Cat : PlusCatalogue P) (wl : ℕ → Word) (K : RecordKit) (r : Record)

variable {RT : RecordDatum P.L} [RT.PrincipalReaders] {G : Type} [Group G] [Fintype G]
  (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (tl : Letter → G → Letter) (tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ))

/-- **A turn slot labelled by a start and valued by the chain from it** (Lemma 14.47): a turn datum without
decorations, labelled by the variable of the start `x₀` of a chain to `x` (`Record.StartChainOK`), under a member
whose value is the value of that chain (`Record.startVal`), is reached from `x₀` by a chain of letters whose transport
follows the value of the turn slot. -/
theorem startTurn_follows (htr : Cat.TransColour) (hcov : r.Covered Cat K) (hn0 : 0 < Cat.n0 r.program)
    (htyp : LetTyped P.X (Record.tws Cat K r) (Record.plusD Cat K r))
    (hpass : ∀ {X : ℕ}, X < Cat.n0 r.program → ∀ {B B' : OccBlock},
      OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B →
      OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B' → ∀ {o : ℕ},
      CrossStep (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X o B B' →
      ∃ l s t, (o, CExpr.table l s t) ∈ leavesFrom (Record.plusTagged Cat K r).2 0 ∧
        ∀ p < Record.flen Cat K r X, ∃ j, j < (portWordAt (Record.tws Cat K r) t).length ∧
          plusPasses (Record.tws Cat K r) l s t j ∧
          blockLetter (Record.tws Cat K r) X B' p = (o, (portWordAt (Record.tws Cat K r) s).length + j) ∧
          blockLetter (Record.tws Cat K r) X B p =
            (o, tableCont (Record.tws Cat K r) s (portWordAt (Record.tws Cat K r) s).length j))
    (hσ : ∀ x, TL.σ (P.X.letterOf (dualLetter x)) * TL.σ (P.X.letterOf x) = 1)
    (hdualL : ∀ (l : G) (x : Letter),
      TL.lo (TL.σ (P.X.letterOf x) * l) (P.X.letterOf (dualLetter x)) = RT.dual (TL.lo l (P.X.letterOf x)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)
    (hspec : ∀ X C, X < Cat.n0 r.program → 0 < Record.flen Cat K r X → Record.chainOfF Cat K r X = some C →
      Record.ChainSpec Cat K r X C)
    (y : List (Fin d)) (N : ℕ) (leaf : ℕ → RT.Perms × G) (hleaf0 : leaf 0 = (1, 1)) (Pp : DecoProgram)
    (data : List (SymPlGH.Record.Direct.SlotDatum RT)) {m a : ℕ} {t : DecoLetter}
    (hdm : data[m]? = some (.inl (a, t))) (haN : a ≤ N) (hdec : t.2.2.map (decoOfAddr G Pp) = [])
    {x₀ x : ℕ × ℕ} {steps : List StartStep} (hv : (x₀, t.2.1.1) ∈ varLetters (Record.plusD Cat K r) 0 0)
    (hch : Record.StartChainOK Cat K r (Record.plusD Cat K r) (plusPasses (Record.tws Cat K r)) x₀ steps x)
    (hleaf : (⟨(leaf a).1, (leaf a).2⟩ : RT.Perms ⋊[actHom hτ.act hτ.mul] G) =
      Record.startVal Cat K TL hτ code r y steps) :
    ∃ (s : List (FlowStep × Bool)) (a₀ a' : Fin RT.letters),
      LetterChainOK (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) (Record.plusD Cat K r) x₀ s x ∧
      LeafEntry TL (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
        (Record.tws Cat K r) 1 (Record.plusD Cat K r) 0 x₀ a₀ ∧
      Follows (chainTransport TL code act (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
          (Record.tws Cat K r) 1 (Record.plusD Cat K r) y s)
        (turnValue G τ (leafBase N) Pp data leaf m) a₀ a' := by
  have hnil : t.2.2 = [] := List.map_eq_nil_iff.mp hdec
  have hval : turnValue G τ (leafBase N) Pp data leaf m =
      listHom hτ.act hτ.mul (Record.startVal Cat K TL hτ code r y steps) := by
    rw [turnValue_inl hτ.act hτ.mul N leaf hleaf0 Pp data hdm haN (fun h hh => by rw [hnil] at hh; cases hh), hleaf,
      hnil]
    simp
  obtain ⟨s, hs, a₀, a', ha₀, -, -, hf⟩ := pairChainOK_startChain Cat K r TL hτ code htr hcov hn0 htyp hpass hσ
    hdualL hds hspec y steps x₀ x hch (leafEntry_of_varLetters Cat K r TL hv)
  exact ⟨s, a₀, a', hs, ha₀, by rw [hval]; exact hf⟩

/-- **The data of a node of one letter without decorations**: the decorated word of the node in either orientation
has the label and the decorations of its letter. -/
theorem decoWordAt_single {Pp : DecoProgram} {j : ℕ} {w : DecoLetter} (h : Pp.word j = [w]) (b : Bool) :
    ((decoWordAt Pp j b).getD 0 portDflt).2.1 = w.2.1 ∧ ((decoWordAt Pp j b).getD 0 portDflt).2.2 = w.2.2 := by
  cases b <;> simp [decoWordAt, h, DecoLetter.dual]

/-- **The oracle value of a read bend of `D⁺` on a port of a literal letter**: the leaf of its own of the node, in the
orientation of the bend, under the member of its offset. -/
theorem lookup_plusTurnsR_litBend (M : ℕ) {off o : ℕ} {e : CExpr P.R.signature} {q : ℕ × Bool} {bb : Bool}
    (he : (off, o, e) ∈ wordNodesFrom (Record.plusD Cat K r) 0 0)
    (hb : (e = .cup q ∧ bb = q.2) ∨ (e = .cap q ∧ bb = !q.2))
    (hseg : segNode (Cat.plusProgram r.program) (Record.plusDecoProgram Cat wl K r).length off q =
      (Record.plusDecoProgram Cat wl K r).length + off) :
    (((renameMembers (· + M) (Record.plusTurnsR Cat wl K r)).lookup off).getD (.lit [])) =
      cupSegs [((Record.plusDecoProgram Cat wl K r).length + off, bb, off + M)] := by
  unfold renameMembers
  rw [lookup_mapTable, Record.plusTurnsR, lookup_wordTurns _ _ _ _ he]
  rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [Option.getD_some, wordTurnAt, hseg]
    rfl
  · simp only [Option.getD_some, wordTurnAt, hseg]
    rfl

/-- **The oracle value of a transport entry of `D⁺`**: the leaf of its own of the node, under the member of its
offset. -/
theorem lookup_plusTurnsR_table (M : ℕ) {off o : ℕ} {s t : ℕ × Bool}
    (he : (off, o, CExpr.table Cat.transLabel s t) ∈ wordNodesFrom (Record.plusD Cat K r) 0 0) :
    (((renameMembers (· + M) (Record.plusTurnsR Cat wl K r)).lookup off).getD (.lit [])) =
      .ref ((Record.plusDecoProgram Cat wl K r).length + off) (off + M) true := by
  unfold renameMembers
  rw [lookup_mapTable, Record.plusTurnsR, lookup_wordTurns _ _ _ _ he]
  simp only [Option.getD_some, wordTurnAt, ↓reduceIte]
  rfl

omit [RT.PrincipalReaders] in
/-- **The datum at a turn slot of a leaf of its own of `D⁺`**: at the turn slot `i` of a read bend on a port of a
literal letter, or of a transport entry (its only turn slot `0`), carried by the letter `x`, the oracle names the
member of its offset with a typed letter labelled by `Record.wordExtraLab` and without decorations, and `x` is the
letter of the leaf of its own (`Record.extraTarget`). -/
theorem plusExtra_datum (hmate : ∀ x, TL.σ (P.X.letterOf (dualLetter x)) = (TL.σ (P.X.letterOf x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (TL.σ (P.X.letterOf x) * l) = dualLetter (tl x l))
    (hreaders₀ : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a) (M : ℕ) (lifts : List (List G))
    (htabT : ∀ l s t p, p ∈ tabTurns l s t → p = (0, 0))
    {off o : ℕ} {e : CExpr P.R.signature} (he : (off, o, e) ∈ wordNodesFrom (Record.plusD Cat K r) 0 0)
    (htrL : ∀ l s t, e = .table l s t → l = Cat.transLabel)
    (hone : ∀ q, e = .cup q ∨ e = .cap q → isLitNode (Cat.plusProgram r.program) q.1 = true)
    {i : ℕ} {x : ℕ × ℕ} (hx : LeafTurn (R₀ := P.R) (Record.tws Cat K r) tabTurns o e x i) :
    x = Record.extraTarget Cat K r (off, o, e) ∧ ∃ t : DecoLetter,
      (nodeData TL P.X.letterOf tl hreaders₀ (renameMembers (· + M) (Record.plusTurnsR Cat wl K r)) lifts
        (Record.plusP0R Cat wl K r) (off, o, e))[i]? = some (.inl (off + M, t)) ∧
      t.2.1 = Record.wordExtraLab Cat K r (off, o, e) ∧
      t.2.2.map (decoOfAddr G (Record.plusP0R Cat wl K r)) = [] := by
  have hw := word_plusExtra Cat wl K r he
  set Pd := Record.plusDecoProgram Cat wl K r with hPd
  have hlen : (Record.plusP0R Cat wl K r).len (Pd.length + off) = 1 := by
    show ((Record.plusP0R Cat wl K r).word _).length = 1
    rw [hw]; rfl
  have hsingle := decoWordAt_single hw
  rcases hx with ⟨q, rfl, hi, rfl⟩ | ⟨q, rfl, hi, rfl⟩ | ⟨l, s, t, p, rfl, hp, rfl, rfl⟩
  · -- a read cup on a port of a literal letter
    have hlit := hone q (Or.inl rfl)
    obtain ⟨c0, o0, hg⟩ : ∃ c0 o0, (Record.tws Cat K r).getD q.1 .empty = .letter c0 o0 := by
      unfold isLitNode at hlit
      split at hlit
      · rename_i c0 o0 h; exact ⟨c0, o0, h⟩
      · cases hlit
    have hl1 : ((Record.tws Cat K r).word q.1).length = 1 := word_letter_len _ hg
    have hp1 : (portWordAt (Record.tws Cat K r) q).length = 1 := by rw [length_portWordAt]; exact hl1
    have hseg : segNode (Cat.plusProgram r.program) Pd.length off q = Pd.length + off := by
      unfold segNode; exact ite_eq_left_of_eq_true _ _ (eq_true ⟨hlit, hl1⟩)
    obtain ⟨hi2, j, hj, hxj, -⟩ := bend_places Cat K r tabTurns (Or.inl ⟨rfl, rfl⟩) hp1
      (Or.inl ⟨q, rfl, hi, rfl⟩ : LeafTurn (R₀ := P.R) (Record.tws Cat K r) tabTurns o (.cup q) _ i)
    refine ⟨by rw [hxj]; simp [Record.extraTarget]; omega, ?_⟩
    obtain ⟨t, ht, hlab, hdec⟩ := selDataL_cupSegs TL P.X.letterOf tl hreaders₀ hmate hdual (Record.plusP0R Cat wl K r)
      (Pd.length + off) (off + M) q.2 (lifts.getD off []) (i := i) (by rw [hlen]; omega)
    have hidx : (if i < (Record.plusP0R Cat wl K r).len (Pd.length + off) then i
        else i - (Record.plusP0R Cat wl K r).len (Pd.length + off)) = 0 := by
      rw [hlen]; split <;> omega
    rw [hidx] at hlab hdec
    refine ⟨t, ?_, ?_, ?_⟩
    · unfold nodeData
      rw [lookup_plusTurnsR_litBend Cat wl K r M he (Or.inl ⟨rfl, rfl⟩) hseg]
      exact ht
    · rw [hlab, (hsingle _).1]
    · rw [hdec, (hsingle _).2]
  · -- a read cap on a port of a literal letter
    have hlit := hone q (Or.inr rfl)
    obtain ⟨c0, o0, hg⟩ : ∃ c0 o0, (Record.tws Cat K r).getD q.1 .empty = .letter c0 o0 := by
      unfold isLitNode at hlit
      split at hlit
      · rename_i c0 o0 h; exact ⟨c0, o0, h⟩
      · cases hlit
    have hl1 : ((Record.tws Cat K r).word q.1).length = 1 := word_letter_len _ hg
    have hp1 : (portWordAt (Record.tws Cat K r) q).length = 1 := by rw [length_portWordAt]; exact hl1
    have hseg : segNode (Cat.plusProgram r.program) Pd.length off q = Pd.length + off := by
      unfold segNode; exact ite_eq_left_of_eq_true _ _ (eq_true ⟨hlit, hl1⟩)
    obtain ⟨hi2, j, hj, hxj, -⟩ := bend_places Cat K r tabTurns (Or.inr ⟨rfl, rfl⟩) hp1
      (Or.inr (Or.inl ⟨q, rfl, hi, rfl⟩) : LeafTurn (R₀ := P.R) (Record.tws Cat K r) tabTurns o (.cap q) _ i)
    refine ⟨by rw [hxj]; simp [Record.extraTarget]; omega, ?_⟩
    obtain ⟨t, ht, hlab, hdec⟩ := selDataL_cupSegs TL P.X.letterOf tl hreaders₀ hmate hdual (Record.plusP0R Cat wl K r)
      (Pd.length + off) (off + M) (!q.2) (lifts.getD off []) (i := i) (by rw [hlen]; omega)
    have hidx : (if i < (Record.plusP0R Cat wl K r).len (Pd.length + off) then i
        else i - (Record.plusP0R Cat wl K r).len (Pd.length + off)) = 0 := by
      rw [hlen]; split <;> omega
    rw [hidx] at hlab hdec
    refine ⟨t, ?_, ?_, ?_⟩
    · unfold nodeData
      rw [lookup_plusTurnsR_litBend Cat wl K r M he (Or.inr ⟨rfl, rfl⟩) hseg]
      exact ht
    · rw [hlab, (hsingle _).1]
    · rw [hdec, (hsingle _).2]
  · -- a transport entry
    have hl := htrL l s t rfl
    subst hl
    have hp0 := htabT _ s t p hp
    subst hp0
    refine ⟨by simp [Record.extraTarget], ?_⟩
    obtain ⟨t', ht, hlab, hdec⟩ := selDataL_ref_getElem TL P.X.letterOf tl hreaders₀ hmate hdual
      (Record.plusP0R Cat wl K r) (Pd.length + off) (off + M) true (lifts.getD off []) (i := 0) (by rw [hlen]; omega)
    refine ⟨t', ?_, ?_, ?_⟩
    · unfold nodeData
      rw [lookup_plusTurnsR_table Cat wl K r M he]
      exact ht
    · rw [hlab, (hsingle _).1]
    · rw [hdec, (hsingle _).2]

/-- **Lemma 14.47 at a turn slot of a leaf of its own of `D⁺`**: at the turn slot `i` of a read bend on a port
of a literal letter, or of a transport entry, when the search of the start of the leaf succeeds and the member of the
offset of the node has the value of the chain found (`Record.startVal` of `Record.extraSteps`), the oracle names the
member with a typed letter whose label is the variable of a reader `x₀`, joined to the letter carrying the turn slot by a
chain of letters whose transport follows the value of the turn slot. -/
theorem plusExtraTurn_chain (htr : Cat.TransColour) (hcov : r.Covered Cat K) (hn0 : 0 < Cat.n0 r.program)
    (htyp : LetTyped P.X (Record.tws Cat K r) (Record.plusD Cat K r))
    (hpass : ∀ {X : ℕ}, X < Cat.n0 r.program → ∀ {B B' : OccBlock},
      OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B →
      OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B' → ∀ {o : ℕ},
      CrossStep (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X o B B' →
      ∃ l s t, (o, CExpr.table l s t) ∈ leavesFrom (Record.plusTagged Cat K r).2 0 ∧
        ∀ p < Record.flen Cat K r X, ∃ j, j < (portWordAt (Record.tws Cat K r) t).length ∧
          plusPasses (Record.tws Cat K r) l s t j ∧
          blockLetter (Record.tws Cat K r) X B' p = (o, (portWordAt (Record.tws Cat K r) s).length + j) ∧
          blockLetter (Record.tws Cat K r) X B p =
            (o, tableCont (Record.tws Cat K r) s (portWordAt (Record.tws Cat K r) s).length j))
    (hσ : ∀ x, TL.σ (P.X.letterOf (dualLetter x)) * TL.σ (P.X.letterOf x) = 1)
    (hdualL : ∀ (l : G) (x : Letter),
      TL.lo (TL.σ (P.X.letterOf x) * l) (P.X.letterOf (dualLetter x)) = RT.dual (TL.lo l (P.X.letterOf x)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)
    (hspec : ∀ X C, X < Cat.n0 r.program → 0 < Record.flen Cat K r X → Record.chainOfF Cat K r X = some C →
      Record.ChainSpec Cat K r X C)
    (hmate : ∀ x, TL.σ (P.X.letterOf (dualLetter x)) = (TL.σ (P.X.letterOf x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (TL.σ (P.X.letterOf x) * l) = dualLetter (tl x l))
    (hreaders₀ : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a)
    (y : List (Fin d)) (M : ℕ) (lifts : List (List G)) (N : ℕ) (leaf : ℕ → RT.Perms × G) (hleaf0 : leaf 0 = (1, 1))
    (htabT : ∀ l s t p, p ∈ tabTurns l s t → p = (0, 0))
    {off o : ℕ} {e : CExpr P.R.signature} (he : (off, o, e) ∈ wordNodesFrom (Record.plusD Cat K r) 0 0)
    (htrL : ∀ l s t, e = .table l s t → l = Cat.transLabel)
    (hone : ∀ q, e = .cup q ∨ e = .cap q → isLitNode (Cat.plusProgram r.program) q.1 = true)
    (hwalk : (Record.extraWalk Cat K r (off, o, e)).isSome) (hmN : off + M ≤ N)
    (hleafE : (⟨(leaf (off + M)).1, (leaf (off + M)).2⟩ : RT.Perms ⋊[actHom hτ.act hτ.mul] G) =
      Record.startVal Cat K TL hτ code r y (Record.extraSteps Cat K r (off, o, e)))
    {i : ℕ} {x : ℕ × ℕ} (hx : LeafTurn (R₀ := P.R) (Record.tws Cat K r) tabTurns o e x i)
    (data : List (SymPlGH.Record.Direct.SlotDatum RT)) {m : ℕ}
    (hdi : data[m]? = (nodeData TL P.X.letterOf tl hreaders₀ (renameMembers (· + M) (Record.plusTurnsR Cat wl K r))
      lifts (Record.plusP0R Cat wl K r) (off, o, e))[i]?) :
    ∃ (t : DecoLetter) (x₀ : ℕ × ℕ) (s : List (FlowStep × Bool)) (a a' : Fin RT.letters),
      data[m]? = some (.inl (off + M, t)) ∧ (x₀, t.2.1.1) ∈ varLetters (Record.plusD Cat K r) 0 0 ∧
      LetterChainOK (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) (Record.plusD Cat K r) x₀ s x ∧
      LeafEntry TL (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
        (Record.tws Cat K r) 1 (Record.plusD Cat K r) 0 x₀ a ∧
      Follows (chainTransport TL code act (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
          (Record.tws Cat K r) 1 (Record.plusD Cat K r) y s)
        (turnValue G τ (leafBase N) (Record.plusP0R Cat wl K r) data leaf m) a a' := by
  obtain ⟨hxe, t, ht, hlab, hdec⟩ := plusExtra_datum Cat wl K r TL tl tabTurns hmate hdual hreaders₀ M lifts htabT he
    htrL hone hx
  obtain ⟨⟨x₀, steps⟩, hw⟩ := Option.isSome_iff_exists.mp hwalk
  obtain ⟨hv, hch⟩ := Record.extraWalk_sound hw
  have hseed : Record.extraSeed Cat K r (off, o, e) = some x₀ := by simp [Record.extraSeed, hw]
  have hsteps : Record.extraSteps Cat K r (off, o, e) = steps := by simp [Record.extraSteps, hw]
  have hl1 : t.2.1.1 = Record.startLabel Cat K r x₀ := by rw [hlab]; simp [Record.wordExtraLab, hseed]
  have hdm : data[m]? = some (.inl (off + M, t)) := hdi.trans ht
  rw [← hl1] at hv
  rw [← hxe] at hch
  rw [hsteps] at hleafE
  obtain ⟨s, a₀, a', hs, ha, hf⟩ := startTurn_follows Cat K r TL hτ code htr hcov hn0 htyp hpass hσ hdualL hds hspec
    y N leaf hleaf0 (Record.plusP0R Cat wl K r) data hdm hmN hdec hv hch hleafE
  exact ⟨t, x₀, s, a₀, a', hdm, hv, hs, ha, hf⟩

/-- **Lemma 14.47 at the leaves of their own of `D⁺`** (the hypothesis `hextra` of `plusOracle_eq_flow`, at the
crossings passing their letters by `plusPasses` and the decorated program `Record.plusP0R`): when every table entry of
`D⁺` has the label of the transports, every table names its turn slot `0` at the first letter of its target, and at
every word node that is no read bend on a flattened node the search of the start of its leaf succeeds and the member of
its offset has the value of the chain found. -/
theorem plusExtras_turns (htr : Cat.TransColour) (hcov : r.Covered Cat K) (hn0 : 0 < Cat.n0 r.program)
    (htyp : LetTyped P.X (Record.tws Cat K r) (Record.plusD Cat K r))
    (hpass : ∀ {X : ℕ}, X < Cat.n0 r.program → ∀ {B B' : OccBlock},
      OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B →
      OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B' → ∀ {o : ℕ},
      CrossStep (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X o B B' →
      ∃ l s t, (o, CExpr.table l s t) ∈ leavesFrom (Record.plusTagged Cat K r).2 0 ∧
        ∀ p < Record.flen Cat K r X, ∃ j, j < (portWordAt (Record.tws Cat K r) t).length ∧
          plusPasses (Record.tws Cat K r) l s t j ∧
          blockLetter (Record.tws Cat K r) X B' p = (o, (portWordAt (Record.tws Cat K r) s).length + j) ∧
          blockLetter (Record.tws Cat K r) X B p =
            (o, tableCont (Record.tws Cat K r) s (portWordAt (Record.tws Cat K r) s).length j))
    (hσ : ∀ x, TL.σ (P.X.letterOf (dualLetter x)) * TL.σ (P.X.letterOf x) = 1)
    (hdualL : ∀ (l : G) (x : Letter),
      TL.lo (TL.σ (P.X.letterOf x) * l) (P.X.letterOf (dualLetter x)) = RT.dual (TL.lo l (P.X.letterOf x)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)
    (hspec : ∀ X C, X < Cat.n0 r.program → 0 < Record.flen Cat K r X → Record.chainOfF Cat K r X = some C →
      Record.ChainSpec Cat K r X C)
    (hmate : ∀ x, TL.σ (P.X.letterOf (dualLetter x)) = (TL.σ (P.X.letterOf x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (TL.σ (P.X.letterOf x) * l) = dualLetter (tl x l))
    (hreaders₀ : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a)
    (y : List (Fin d)) (M : ℕ) (lifts : List (List G)) (N : ℕ) (leaf : ℕ → RT.Perms × G) (hleaf0 : leaf 0 = (1, 1))
    (htabT : ∀ l s t p, p ∈ tabTurns l s t → p = (0, 0))
    (htrL : ∀ off o l s t, (off, o, CExpr.table l s t) ∈ wordNodesFrom (Record.plusD Cat K r) 0 0 →
      l = Cat.transLabel)
    (hwalk : ∀ off o (e : CExpr P.R.signature), (off, o, e) ∈ wordNodesFrom (Record.plusD Cat K r) 0 0 →
      (∀ q, e = .cup q ∨ e = .cap q → isLitNode (Cat.plusProgram r.program) q.1 = true ∧ Cat.n0 r.program ≤ q.1) →
      (Record.extraWalk Cat K r (off, o, e)).isSome ∧ off + M ≤ N ∧
        (⟨(leaf (off + M)).1, (leaf (off + M)).2⟩ : RT.Perms ⋊[actHom hτ.act hτ.mul] G) =
          Record.startVal Cat K TL hτ code r y (Record.extraSteps Cat K r (off, o, e))) :
    ∀ off o (e : CExpr P.R.signature), (off, o, e) ∈ wordNodesFrom (Record.plusD Cat K r) 0 0 →
      (∀ q, e = .cup q ∨ e = .cap q → isLitNode (Cat.plusProgram r.program) q.1 = true ∧ Cat.n0 r.program ≤ q.1) →
      ∀ i x m,
      LeafTurn (Record.tws Cat K r) tabTurns o e x i →
      (turnDataL TL P.X.letterOf tl hreaders₀ (renameMembers (· + M) (Record.plusTurnsR Cat wl K r)) lifts
        (Record.plusDecoProgram Cat wl K r ++ wordExtras (Cat.plusProgram r.program) (Record.wordExtraLab Cat K r)
          (Record.plusD Cat K r)) (Record.plusD Cat K r) 0)[m]? =
        (nodeData TL P.X.letterOf tl hreaders₀ (renameMembers (· + M) (Record.plusTurnsR Cat wl K r)) lifts
          (Record.plusDecoProgram Cat wl K r ++ wordExtras (Cat.plusProgram r.program) (Record.wordExtraLab Cat K r)
            (Record.plusD Cat K r)) (off, o, e))[i]? →
      ∃ (t : DecoLetter) (x₀ : ℕ × ℕ) (s : List (FlowStep × Bool)) (a a' : Fin RT.letters),
        (turnDataL TL P.X.letterOf tl hreaders₀ (renameMembers (· + M) (Record.plusTurnsR Cat wl K r)) lifts
          (Record.plusDecoProgram Cat wl K r ++ wordExtras (Cat.plusProgram r.program) (Record.wordExtraLab Cat K r)
            (Record.plusD Cat K r)) (Record.plusD Cat K r) 0)[m]? = some (.inl (off + M, t)) ∧
        (x₀, t.2.1.1) ∈ varLetters (Record.plusD Cat K r) 0 0 ∧
        LetterChainOK (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) (Record.plusD Cat K r) x₀ s x ∧
        LeafEntry TL (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
          (Record.tws Cat K r) 1 (Record.plusD Cat K r) 0 x₀ a ∧
        Follows (chainTransport TL code act (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
            (Record.tws Cat K r) 1 (Record.plusD Cat K r) y s)
          (turnValue G τ (leafBase N) (Record.plusDecoProgram Cat wl K r ++
            wordExtras (Cat.plusProgram r.program) (Record.wordExtraLab Cat K r) (Record.plusD Cat K r))
            (turnDataL TL P.X.letterOf tl hreaders₀ (renameMembers (· + M) (Record.plusTurnsR Cat wl K r)) lifts
              (Record.plusDecoProgram Cat wl K r ++ wordExtras (Cat.plusProgram r.program)
                (Record.wordExtraLab Cat K r) (Record.plusD Cat K r)) (Record.plusD Cat K r) 0) leaf m) a a' := by
  intro off o e he hone i x m hx hdi
  obtain ⟨hw, hmN, hleafE⟩ := hwalk off o e he hone
  exact plusExtraTurn_chain Cat wl K r TL hτ code tl tabTurns htr hcov hn0 htyp hpass hσ hdualL hds hspec hmate hdual
    hreaders₀ y M lifts N leaf hleaf0 htabT he (fun l s t h => by subst h; exact htrL off o l s t he)
    (fun q hq => (hone q hq).1) hw hmN hleafE hx _ hdi

end SymPlGH.Paper.Section14Record
