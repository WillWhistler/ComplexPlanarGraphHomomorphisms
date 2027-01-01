module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreReadRouteE
public import SymPlGH.Even.Direct.Cut.CutCapNodes
public import SymPlGH.Even.Direct.Route.RouteBlocksAligned
public import SymPlGH.Even.Direct.RouteStrip.RouteStripKeysOne
public import SymPlGH.Even.Direct.TD.TDOracleMoved
public import SymPlGH.Even.Direct.TrackFinalExpr
public import SymPlGH.Even.Direct.Cut.CutTableShapes

/-!
# The split values of the merged table of an entry of the route are aligned

Lemma 14.37 (decision of the split at the letter midpoint), at the merged
table of an entry of the route.

A term along one path has its midpoint on a reference boundary as soon as the keys of its read cup (of its read cap)
at the midpoint spell half of its letters (`midAligned_of_cupSeg`, `midAligned_of_capSeg`), and trivially when it has no
letters (`midAligned_of_nil`); members and shifted nodes change nothing (`midAligned_map`, `pathTerm_of_map`,
`pathTerm_shiftRefs`). A value with its rails put back is a term along one path when its pieces are stretches
(`pathTerm_mergeKey_stretches`).

At an entry of the route the merged table reads the merged oracle (`map_lookup_routeMerged`). At a read cup or a read
cap of the expression of the entry whose key carries a rail, the pieces are the two whole readings of the port word
(`cupRail_origins`, `capRail_origins`), so the keys at the midpoint spell the port word
(`segWord_cupMidKeys_merged_pair`); without a rail the merged value is the compact value, whose keys at the midpoint
spell the port word (`cupMidSpell`, `capMidSpell_free`, `segWord_cupMidKeys_merged_free`). The letter fit at the merged
table gives as many letters as twice the port word, so the midpoint lies on a reference boundary; the values at the
strips are one node read forward and backward (`routeStripKey_shape_one`). Hence the split condition `hsplit` of
`routeCoreReadPlaces_routeE` (`routeSplit_route`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CutGraph

/-! ## Aligned midpoints -/

section Aligned

variable {L : ExactFieldPresentation} {R : RecordDatum L} {G : Type} (P : DecoProgram)

/-- **The midpoint does not depend on the members.** -/
theorem midAligned_map {G' : Type} (f : G → G') (σ : DecoSel R G) : MidAligned P (σ.map f) ↔ MidAligned P σ := by
  unfold MidAligned
  rw [midRefs_map, refs_map_members, ← List.map_take, List.map_map, List.map_map]
  rfl

/-- A term whose members are read is along one path only if the term is. -/
theorem pathTerm_of_map {G' : Type} (f : G → G') : ∀ σ : DecoSel R G, PathTerm (σ.map f) → PathTerm σ
  | .lit _, h => h
  | .ref _ _ _, _ => trivial
  | .cat x y, h => ⟨pathTerm_of_map f x h.1, pathTerm_of_map f y h.2⟩
  | .dupRef _ _ _ _, h => h

/-- A term along one path with its nodes shifted is along one path. -/
theorem pathTerm_shiftRefs (n : ℕ) : ∀ σ : DecoSel R G, PathTerm σ → PathTerm (σ.shiftRefs n)
  | .lit _, h => h
  | .ref _ _ _, _ => trivial
  | .cat x y, h => ⟨pathTerm_shiftRefs n x h.1, pathTerm_shiftRefs n y h.2⟩
  | .dupRef _ _ _ _, h => h

/-- A concatenation of terms along one path is along one path. -/
theorem pathTerm_catTerms : ∀ l : List (DecoSel R G), (∀ x ∈ l, PathTerm x) → PathTerm (catTerms l)
  | [], _ => (rfl : ([] : SelWord R) = [])
  | x :: l, h => ⟨h x List.mem_cons_self, pathTerm_catTerms l fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

variable {lo : Letter → Fin R.letters} {P}

/-- **A term along one path whose read cup keys at the midpoint spell half of its letters is aligned.** -/
theorem midAligned_of_cupSeg {σ : DecoSel R G} (hσ : PathTerm σ)
    (h : 2 * (segWord P (cupMidKeys P.len σ)).length = (decoSelLetters lo P σ).length) : MidAligned P σ := by
  rw [decoSelLetters_of_pathTerm lo P σ hσ, length_flatten_selRefLetters, cupMidKeys,
    ← sum_len_eq_length_segWord] at h
  exact h

/-- **A term along one path whose read cap keys at the midpoint spell half of its letters is aligned.** -/
theorem midAligned_of_capSeg {σ : DecoSel R G} (hσ : PathTerm σ)
    (h : 2 * (segWord P (capMidKeys P.len σ)).length = (decoSelLetters lo P σ).length) : MidAligned P σ := by
  rw [decoSelLetters_of_pathTerm lo P σ hσ, length_flatten_selRefLetters, capMidKeys,
    ← sum_len_eq_length_segWord] at h
  have hall : (σ.refs.map fun r => P.len r.1).sum = ((σ.refs.take (midRefs P.len σ)).map fun r => P.len r.1).sum +
      ((σ.refs.drop (midRefs P.len σ)).map fun r => P.len r.1).sum := by
    rw [← List.sum_append, ← List.map_append, List.take_append_drop]
  unfold MidAligned
  omega

/-- **A term along one path without letters is aligned.** -/
theorem midAligned_of_nil {σ : DecoSel R G} (hσ : PathTerm σ) (h : decoSelLetters lo P σ = []) : MidAligned P σ := by
  have hl := congrArg List.length h
  rw [decoSelLetters_of_pathTerm lo P σ hσ, length_flatten_selRefLetters, List.length_nil] at hl
  have hall : (σ.refs.map fun r => P.len r.1).sum = ((σ.refs.take (midRefs P.len σ)).map fun r => P.len r.1).sum +
      ((σ.refs.drop (midRefs P.len σ)).map fun r => P.len r.1).sum := by
    rw [← List.sum_append, ← List.map_append, List.take_append_drop]
  unfold MidAligned
  omega

end Aligned

section Stretches

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {G : Type} [Group G] (P : DecoProgram) (dv : ℕ → G)

/-- **A value with its rails put back from stretches is a term along one path.** -/
theorem pathTerm_mergeKey_stretches (rail : Letter → Bool) (τ : DecoSel R₀ ℕ) (pieces : List (KeyPiece R₀))
    (h : ∀ q ∈ pieces, ∃ w b s e p, q = .inr (w, b, s, e, p)) :
    PathTerm (catTerms (pieces.map (pieceTerm P dv rail τ))) := by
  refine pathTerm_catTerms _ fun x hx => ?_
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
  obtain ⟨w, b, s, e, p, rfl⟩ := h q hq
  refine pathTerm_catTerms _ fun y hy => ?_
  obtain ⟨blk, -, rfl⟩ := List.mem_map.mp hy
  obtain ⟨fl, x, n, k⟩ := blk
  cases fl with
  | true => exact pathTerm_refSliceM P dv w 1 b x (x + n)
  | false =>
      simp only [blockTerm]
      split
      · exact pathTerm_refSliceM P dv _ _ _ _ _
      · exact pathTerm_refSliceM P dv w 1 b x (x + n)

end Stretches

/-! ## The letters read by the caps of a word -/

section CapLetters

variable {L : ExactFieldPresentation} {R : RecordDatum L} (lo : Letter → Fin R.letters)
  (hdual : ∀ a, lo (dualLetter a) = R.dual (lo a)) (rail : Letter → Bool)

/-- The genuine cap of a word of rails reads no letter. -/
theorem readLetters_wordCapAt_rail {w : Word} (h : railWord rail w = true) :
    Expr.readLetters (wordCapAt lo (letterCapOf lo hdual) rail w) = [] := by
  unfold wordCapAt
  rw [ite_eq_left h]
  exact readLetters_eq_nil_of_readSlots (readSlots_wordCap_of (readSlots_letterCapOf lo hdual) w)

/-- The read cap of a word that is no word of rails reads its dual and the word. -/
theorem readLetters_wordCapAt_read {w : Word} (h : railWord rail w = false) :
    Expr.readLetters (wordCapAt lo (letterCapOf lo hdual) rail w) = (WordNode.dualWord w ++ w).map lo := by
  unfold wordCapAt
  rw [ite_eq_right (by simp [h])]
  exact readLetters_readCap lo (readSlots_letterCapOf lo hdual) w

end CapLetters

/-! ## The merged table of an entry reads the merged oracle -/

section Merged

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L}

/-- **The merged table of an entry reads the merged oracle**, its members read in the trivial group. -/
theorem map_lookup_routeMerged (S : SharedPositions R₀) (Pc : DecoProgram) (tab : List (ℕ × ℕ)) (rail : Letter → Bool)
    (origs : List (ℕ × List (KeyPiece R₀))) (hbase : S.words[0]? = some .one) (off : ℕ) :
    ((((routeMerged S Pc tab rail S.turns origs).1).lookup off).getD (.lit [])).map
        (groupWordValue (routeMerged S Pc tab rail S.turns origs).2 fun _ => (1 : Unit)) =
      mergedOracle (compactProg S Pc) (groupWordValue S.words fun _ => (1 : Unit)) rail (compactTurns S Pc.length)
        (fun o => ((moveOrigins tab origs).lookup o).getD []) off := by
  have hm := lookup_mergeTurnsW (compactProg S Pc) S.words (fun _ => (1 : Unit)) hbase rail
    (compactTurns S Pc.length) (moveOrigins tab origs) (extendsW_refl _) (extendsW_refl _) off
  rw [lookup_map_sel] at hm
  rw [← hm]
  unfold routeMerged compactTurns
  exact (Option.getD_map _ _ _).symm

end Merged

/-! ## Word nodes with their addresses moved -/

section Moved

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **A word node of an expression with its addresses moved is a word node of the expression moved.** -/
theorem wordNodeAt_mapAddr (f : ℕ × Bool → ℕ × Bool) : ∀ (c : CExpr R.signature) (off : ℕ) (J : CExpr R.signature),
    WordNodeAt (c.mapAddr f) off J → ∃ J₀, WordNodeAt c off J₀ ∧ J = J₀.mapAddr f
  | .table l s t, off, J, h => ⟨.table l s t, ⟨h.1, rfl⟩, h.2⟩
  | .identity q, off, J, h => ⟨.identity q, ⟨h.1, rfl⟩, h.2⟩
  | .cup q, off, J, h => ⟨.cup q, ⟨h.1, rfl⟩, h.2⟩
  | .cap q, off, J, h => ⟨.cap q, ⟨h.1, rfl⟩, h.2⟩
  | .comp g h, off, J, hJ => by
      rcases hJ with hJ | ⟨hle, hJ⟩
      · obtain ⟨J₀, h₀, rfl⟩ := wordNodeAt_mapAddr f g off J hJ
        exact ⟨J₀, Or.inl h₀, rfl⟩
      · rw [wordCount_mapAddr] at hle hJ
        obtain ⟨J₀, h₀, rfl⟩ := wordNodeAt_mapAddr f h _ J hJ
        exact ⟨J₀, Or.inr ⟨hle, h₀⟩, rfl⟩
  | .tensor g h, off, J, hJ => by
      rcases hJ with hJ | ⟨hle, hJ⟩
      · obtain ⟨J₀, h₀, rfl⟩ := wordNodeAt_mapAddr f g off J hJ
        exact ⟨J₀, Or.inl h₀, rfl⟩
      · rw [wordCount_mapAddr] at hle hJ
        obtain ⟨J₀, h₀, rfl⟩ := wordNodeAt_mapAddr f h _ J hJ
        exact ⟨J₀, Or.inr ⟨hle, h₀⟩, rfl⟩
  | .occ _, _, _, h => h.elim
  | .read _, _, _, h => h.elim
  | .select _, _, _, h => h.elim

/-- The addresses of an expression in a set are in it at every word node. -/
theorem addrsIn_of_wordNodeAt {B : ℕ → Prop} : ∀ (c : CExpr R.signature) (off : ℕ) (J : CExpr R.signature),
    c.AddrsIn B →
    WordNodeAt c off J → J.AddrsIn B
  | .table _ _ _, _, _, hc, h => by rw [h.2]; exact hc
  | .identity _, _, _, hc, h => by rw [h.2]; exact hc
  | .cup _, _, _, hc, h => by rw [h.2]; exact hc
  | .cap _, _, _, hc, h => by rw [h.2]; exact hc
  | .comp g h, off, J, hc, hJ => hJ.elim (addrsIn_of_wordNodeAt g off J hc.1)
      fun h' => addrsIn_of_wordNodeAt h _ J hc.2 h'.2
  | .tensor g h, off, J, hc, hJ => hJ.elim (addrsIn_of_wordNodeAt g off J hc.1)
      fun h' => addrsIn_of_wordNodeAt h _ J hc.2 h'.2
  | .occ _, _, _, _, h => h.elim
  | .read _, _, _, _, h => h.elim
  | .select _, _, _, _, h => h.elim

/-- A table node of a strip label is a strip. -/
theorem stripAt_of_wordNodeAt (isStrip : ℕ → Bool) {l : ℕ} {s t : ℕ × Bool} (hl : isStrip l = true) :
    ∀ (c : CExpr R.signature) (off : ℕ), WordNodeAt c off (.table l s t) → StripAt isStrip c off l s t
  | .table _ _ _, _, h => by
      obtain ⟨h0, he⟩ := h
      cases he
      exact ⟨h0, rfl, rfl, rfl, hl⟩
  | .identity _, _, h => by cases h.2
  | .cup _, _, h => by cases h.2
  | .cap _, _, h => by cases h.2
  | .comp g h, off, hJ => hJ.elim (fun h' => Or.inl (stripAt_of_wordNodeAt isStrip hl g off h'))
      fun h' => Or.inr ⟨h'.1, stripAt_of_wordNodeAt isStrip hl h _ h'.2⟩
  | .tensor g h, off, hJ => hJ.elim (fun h' => Or.inl (stripAt_of_wordNodeAt isStrip hl g off h'))
      fun h' => Or.inr ⟨h'.1, stripAt_of_wordNodeAt isStrip hl h _ h'.2⟩
  | .occ _, _, h => h.elim
  | .read _, _, h => h.elim
  | .select _, _, h => h.elim

/-- A word node by place is a word node. -/
theorem isWordNode_of_wordNodeAt : ∀ (c : CExpr R.signature) (off : ℕ) (J : CExpr R.signature),
    WordNodeAt c off J → IsWordNode J
  | .table _ _ _, _, _, h => by rw [h.2]; trivial
  | .identity _, _, _, h => by rw [h.2]; trivial
  | .cup _, _, _, h => by rw [h.2]; trivial
  | .cap _, _, _, h => by rw [h.2]; trivial
  | .comp g h, off, J, hJ => hJ.elim (isWordNode_of_wordNodeAt g off J) fun h' => isWordNode_of_wordNodeAt h _ J h'.2
  | .tensor g h, off, J, hJ => hJ.elim (isWordNode_of_wordNodeAt g off J) fun h' => isWordNode_of_wordNodeAt h _ J h'.2
  | .occ _, _, _, h => h.elim
  | .read _, _, _, h => h.elim
  | .select _, _, _, h => h.elim

/-- A key found in a list lies in the list. -/
theorem mem_of_lookup_key {β : Type} : ∀ {l : List (ℕ × β)} {a : ℕ} {b : β}, l.lookup a = some b → (a, b) ∈ l
  | [], _, _, h => by simp [List.lookup] at h
  | (k, v) :: l, a, b, h => by
      by_cases hk : a = k
      · subst hk
        simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h
        subst h
        exact List.mem_cons_self
      · have hb : (a == k) = false := by simp [hk]
        have h' : l.lookup a = some b := by
          simp only [List.lookup, hb] at h
          exact h
        exact List.mem_cons_of_mem _ (mem_of_lookup_key h')

end Moved

section CompactMoved

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L}

/-- **A node moved to a node with its word keeps its port word over the compact programs.** -/
theorem portWordAt_compact_moved (Sh : SharedPositions R₀) {P₀ Pc : DecoProgram} {i j : ℕ} (hi : i < P₀.length)
    (hj : j < Pc.length) (hw : Pc.word j = P₀.word i) (b : Bool) :
    portWordAt (eraseDecorated (compactProg Sh Pc)) (j, b) = portWordAt (eraseDecorated (compactProg Sh P₀)) (i, b) :=
      by
  have e : (eraseDecorated (compactProg Sh Pc)).word j = (eraseDecorated (compactProg Sh P₀)).word i := by
    rw [← word_eraseDecorated, ← word_eraseDecorated, compactProg, compactProg, DecoProgram.word_append _ _ hj,
      DecoProgram.word_append _ _ hi, hw]
  simp only [portWordAt, e]

/-- A node of a program keeps its port word over the compact program. -/
theorem portWordAt_compactProg_lt (Sh : SharedPositions R₀) {P : DecoProgram} {i : ℕ} (hi : i < P.length) (b : Bool) :
    portWordAt (eraseDecorated (compactProg Sh P)) (i, b) = portWordAt (eraseDecorated P) (i, b) := by
  have e : (eraseDecorated (compactProg Sh P)).word i = (eraseDecorated P).word i := by
    rw [← word_eraseDecorated, ← word_eraseDecorated, compactProg, DecoProgram.word_append _ _ hi]
  simp only [portWordAt, e]

/-- A node moved to a node with its word keeps its length over the compact programs. -/
theorem len_compact_moved (Sh : SharedPositions R₀) {P₀ Pc : DecoProgram} {i j : ℕ} (hi : i < P₀.length)
    (hj : j < Pc.length) (hw : Pc.word j = P₀.word i) : (compactProg Sh Pc).len j = (compactProg Sh P₀).len i := by
  rw [← length_decoWordAt (compactProg Sh Pc) j true, ← length_decoWordAt (compactProg Sh P₀) i true]
  simp only [decoWordAt, ↓reduceIte, compactProg, DecoProgram.word_append _ _ hj, DecoProgram.word_append _ _ hi, hw]

end CompactMoved

/-! ## The keys of the read caps without rails -/

section CapFree

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (carries : Fin R.signature.coupons → Bool) (tableSrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (stripL : ℕ → Bool)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (chartL listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool) (p : MacroState)

/-- **The word of a cap of an owner whose key carries no rail is off the rails** (Lemma 14.37): the pieces of the key
are the dual reading of the word and the word, both whole. -/
theorem capOff_of_free
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (S : SharedPositions R) {v : ℕ} {r : SymPlGH.Record.Direct.Expr} {w : ℕ} (hr : (vertexAt p v).1 = .inr r)
    (hw : Expr.cap w ∈ leavesOf r)
    (hrw : railWord rail (portWordAt ((termDeco NT listOne tsrc rail p).words p)
      ((termDeco NT listOne tsrc rail p).raOf p w, false)) = false) {o : KeyOrigin}
    (hpieces : originPieces X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p o =
      numberPieces 0 (((passPieces X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p (.cap w)
        0).lookup (4 * ((termDeco NT listOne tsrc rail p).cutsAt p w).length)).getD []))
    (hfree : (originPieces X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p o).any
      (pieceHasRail (compactProg S ((termDeco NT listOne tsrc rail p).prog p)) rail) = false) :
    ∀ j < (p.1.1.word w).length, rail (Expr.letterOf p.1.1 (w, j)) = false := by
  have hvi := lt_of_vertexAt_inr hr
  have hwa : w ∈ r.addresses := addresses_of_mem_leavesOf hw w (by simp [Expr.addresses])
  have hword := word_compactProg_owner NT listOne tsrc rail p S hvi hr hwa
  have hlen := len_compactProg_raOf X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p hB hvi
    hr hwa S
  rw [hpieces, capPieces_eq X NT _ hpos transportLabel coreOf rail p hrw] at hfree
  simp only [List.any_cons, List.any_nil, pieceHasRail, Bool.or_false, Bool.or_eq_false_iff] at hfree
  have h0 := hfree.2
  unfold railIn at h0
  rw [List.drop_zero, Nat.sub_zero, ← hlen, List.any_eq_false] at h0
  have hall : ∀ t ∈ (compactProg S ((termDeco NT listOne tsrc rail p).prog p)).word
      ((termDeco NT listOne tsrc rail p).raOf p w), rail t.1 = false := by
    intro t ht
    have h := h0 t (by rw [List.take_of_length_le (length_decoWordAt _ _ _).le]; exact ht)
    simpa using h
  intro j hj
  rw [Expr.letterOf_eq hj]
  have hm : (p.1.1.word w)[j] ∈ ((compactProg S ((termDeco NT listOne tsrc rail p).prog p)).word
      ((termDeco NT listOne tsrc rail p).raOf p w)).map Prod.fst := by
    rw [hword]
    exact List.getElem_mem hj
  obtain ⟨t, ht, he⟩ := List.mem_map.mp hm
  rw [← he]
  exact hall t ht

include T hpos in
/-- **The keys of the read caps whose key carries no rail spell their port words** (Lemma 14.37): at
every cap word node of the compiled expression whose port word is no word of rails and whose key carries no rail,
the keys of the value of the positions with sharing at the letter midpoint of the read cap spell the port word. -/
theorem capMidSpell_free
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hC : CutGraphCorrect X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p)
    (hE : PartnersClosed NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p)
    (hF : PortFacts listOne tsrc p) (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p)
    (hseg : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r → ∀ a ∈ r.addresses,
      ((termDeco NT listOne tsrc rail p).segsAt p ((termDeco NT listOne tsrc rail p).raOf p a)).length =
        (p.1.1.word a).length)
    (TP : TablePieces listOne tsrc) {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p ss)
    (hrd : ReadsList NT (termDeco NT listOne tsrc rail p) p rd) (J : List (DecoSel R ℕ) → DecoSel R ℕ)
    (hJ : ∀ l, (J l).refs = l.flatMap DecoSel.refs)
    (hbuild : (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss
      rd).BuildJoins J)
    (hcoupon : ∀ v ∈ p.1.2.2, ∀ l, v.1 = .inl l → NT.listOne l = false) {off : ℕ} {q : ℕ × Bool}
    (hJn : WordNodeAt (finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).1 off
      (.cap q))
    (hrwq : railWord rail (portWordAt ((termDeco NT listOne tsrc rail p).words p) q) = false)
    (hfree : ((((finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.lookup
        off).map (originPieces X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p)).getD
          []).any (pieceHasRail (compactProg (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel
            coreOf rail listOne tsrc p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p)) rail) = false) :
    segWord (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss
        rd).build.extra (capMidKeys (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf
          rail listOne tsrc p TP ss rd).build.extra.len (((cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos
            transportLabel coreOf rail listOne tsrc p TP ss rd).build.turns.lookup off).getD (.lit []))) =
      portWordAt (eraseDecorated (compactProg (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos
        transportLabel coreOf rail listOne tsrc p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p))) q := by
  simp only [CutReads.extra_build]
  have hcase := capKey_finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p hcoupon hJn
  rcases hcase with ⟨v, r, w, hr, hw, rfl, ⟨hrw, -⟩ | ⟨hrw, k, hk, hpieces, hsegs⟩⟩ | ⟨q', P, rfl, ⟨vk, hq⟩, hk⟩ |
      ⟨q', P₀, P₁, rfl, ⟨vk₀, hq₀⟩, ⟨vk, hq⟩, hk⟩
  · rw [hrw] at hrwq
    exact absurd hrwq (by decide)
  · have hvi := lt_of_vertexAt_inr hr
    have hwa : w ∈ r.addresses := addresses_of_mem_leavesOf hw w (by simp [Expr.addresses])
    rw [hk, Option.map_some, Option.getD_some] at hfree
    have hoff := capOff_of_free X NT carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p hB _
      hr hw hrw hpieces hfree
    rw [portWordAt_owner NT listOne tsrc rail p _ hvi hr hwa]
    exact capMid_owner X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p hB hC hE hF
      hRl hpr hseg TP hss hrd J hJ hbuild hk hr hw hsegs hrw hoff
  · rw [show portAt ((termDeco NT listOne tsrc rail p).addrOf p) q' =
        ((termDeco NT listOne tsrc rail p).addrOf p q'.1, q'.2) from rfl,
      portWordAt_compactProg _ _ (addrOf_lt_prog NT listOne tsrc rail p q'.1)]
    exact capMid_rot X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p hB hC hE hF
      hRl hpr hseg TP hss hrd J hJ hbuild hq hk
  · rw [show portAt ((termDeco NT listOne tsrc rail p).addrOf p) q' =
        ((termDeco NT listOne tsrc rail p).addrOf p q'.1, q'.2) from rfl,
      portWordAt_compactProg _ _ (addrOf_lt_prog NT listOne tsrc rail p q'.1)]
    exact capMid_rib X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p hB hC hE hF
      hRl hpr hseg TP hss hrd J hJ hbuild (q := q') (P₀ := P₀) (P₁ := P₁) hq₀ hq hk

end CapFree

/-! ## The split values at the nodes of an entry -/

section EntryNodes

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} (S : SharedPositions R₀) (Pc : DecoProgram)
  (tab : List (ℕ × ℕ)) (rail : Letter → Bool) (origs : List (ℕ × List (KeyPiece R₀)))
  (hbase : S.words[0]? = some .one)

include hbase

/-- At a key without rails the merged value of an entry is its compact value, its members read. -/
theorem routeMerged_free {off : ℕ}
    (hr : (((moveOrigins tab origs).lookup off).getD []).any (pieceHasRail (compactProg S Pc) rail) = false) :
    ((((routeMerged S Pc tab rail S.turns origs).1).lookup off).getD (.lit [])).map
        (groupWordValue (routeMerged S Pc tab rail S.turns origs).2 fun _ => (1 : Unit)) =
      (((S.turns.lookup off).getD (.lit [])).shiftRefs Pc.length).map
        (groupWordValue S.words fun _ => (1 : Unit)) := by
  rw [map_lookup_routeMerged S Pc tab rail origs hbase off]
  unfold mergedOracle mergeKey
  rw [hr]
  simp only [Bool.false_eq_true, ↓reduceIte, compactTurns, lookup_map_snd]
  cases S.turns.lookup off <;> rfl

/-- **At a key without rails the merged value of an entry is along one path** when its compact value is. -/
theorem pathTerm_routeMerged_free {off : ℕ}
    (hr : (((moveOrigins tab origs).lookup off).getD []).any (pieceHasRail (compactProg S Pc) rail) = false)
    (hp : PathTerm ((S.turns.lookup off).getD (.lit []))) :
    PathTerm ((((routeMerged S Pc tab rail S.turns origs).1).lookup off).getD (.lit [])) := by
  refine pathTerm_of_map (groupWordValue (routeMerged S Pc tab rail S.turns origs).2 fun _ => (1 : Unit)) _ ?_
  rw [routeMerged_free S Pc tab rail origs hbase hr]
  exact CutGraph.pathTerm_map _ _ (pathTerm_shiftRefs _ _ hp)

/-- **At a key with a rail whose pieces are stretches the merged value of an entry is along one path.** -/
theorem pathTerm_routeMerged_rail {off : ℕ}
    (hr : (((moveOrigins tab origs).lookup off).getD []).any (pieceHasRail (compactProg S Pc) rail) = true)
    (hin : ∀ q ∈ ((moveOrigins tab origs).lookup off).getD [], ∃ w b s e p, q = .inr (w, b, s, e, p)) :
    PathTerm ((((routeMerged S Pc tab rail S.turns origs).1).lookup off).getD (.lit [])) := by
  refine pathTerm_of_map (groupWordValue (routeMerged S Pc tab rail S.turns origs).2 fun _ => (1 : Unit)) _ ?_
  rw [map_lookup_routeMerged S Pc tab rail origs hbase off]
  unfold mergedOracle mergeKey
  simp only [hr, ↓reduceIte]
  exact pathTerm_mergeKey_stretches _ _ rail _ _ hin

/-- The keys of the read cup at the midpoint of the merged value of an entry are those of its merged oracle. -/
theorem segWord_cupMidKeys_routeMerged (off : ℕ) :
    segWord (compactProg S Pc) (cupMidKeys (compactProg S Pc).len
        ((((routeMerged S Pc tab rail S.turns origs).1).lookup off).getD (.lit []))) =
      segWord (compactProg S Pc) (cupMidKeys (compactProg S Pc).len (mergedOracle (compactProg S Pc)
        (groupWordValue S.words fun _ => (1 : Unit)) rail (compactTurns S Pc.length)
          (fun o => ((moveOrigins tab origs).lookup o).getD []) off)) := by
  rw [← map_lookup_routeMerged S Pc tab rail origs hbase off, cupMidKeys_map, segWord_map_members]

/-- The keys of the read cap at the midpoint of the merged value of an entry are those of its merged oracle. -/
theorem segWord_capMidKeys_routeMerged (off : ℕ) :
    segWord (compactProg S Pc) (capMidKeys (compactProg S Pc).len
        ((((routeMerged S Pc tab rail S.turns origs).1).lookup off).getD (.lit []))) =
      segWord (compactProg S Pc) (capMidKeys (compactProg S Pc).len (mergedOracle (compactProg S Pc)
        (groupWordValue S.words fun _ => (1 : Unit)) rail (compactTurns S Pc.length)
          (fun o => ((moveOrigins tab origs).lookup o).getD []) off)) := by
  rw [← map_lookup_routeMerged S Pc tab rail origs hbase off, capMidKeys_map, segWord_map_members]

end EntryNodes

/-! ## Facts at the word nodes of an expression by place -/

section AtPlace

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- **A condition at every word node read at a right lift holds at every word node by place.** -/
theorem wordNodeAt_of_wordNodesFit (Q : CExpr R₀.signature → ℕ → Prop) :
    ∀ (c : CExpr R₀.signature) (ρ : H) (off₀ : ℕ), WordNodesFit T X ws (fun _ J off => Q J off) ρ c off₀ →
      ∀ off J, WordNodeAt c off J → Q J (off₀ + off)
  | .comp f g, ρ, off₀, h, off, J, hJ => by
      rcases hJ with hJ | ⟨hle, hJ⟩
      · exact wordNodeAt_of_wordNodesFit Q f ρ off₀ h.1 off J hJ
      · have := wordNodeAt_of_wordNodesFit Q g ρ _ h.2 _ J hJ
        rwa [← nWord_eq_wordCount, show off₀ + nWord f + (off - nWord f) = off₀ + off by
          rw [nWord_eq_wordCount]; omega] at this
  | .tensor f g, ρ, off₀, h, off, J, hJ => by
      rcases hJ with hJ | ⟨hle, hJ⟩
      · exact wordNodeAt_of_wordNodesFit Q f _ off₀ h.1 off J hJ
      · have := wordNodeAt_of_wordNodesFit Q g ρ _ h.2 _ J hJ
        rwa [← nWord_eq_wordCount, show off₀ + nWord f + (off - nWord f) = off₀ + off by
          rw [nWord_eq_wordCount]; omega] at this
  | .table _ _ _, _, off₀, h, off, J, hJ => by
      obtain ⟨rfl, rfl⟩ := hJ
      exact h
  | .identity _, _, off₀, h, off, J, hJ => by
      obtain ⟨rfl, rfl⟩ := hJ
      exact h
  | .cup _, _, off₀, h, off, J, hJ => by
      obtain ⟨rfl, rfl⟩ := hJ
      exact h
  | .cap _, _, off₀, h, off, J, hJ => by
      obtain ⟨rfl, rfl⟩ := hJ
      exact h
  | .occ _, _, _, _, _, _, hJ => hJ.elim
  | .read _, _, _, _, _, _, hJ => hJ.elim
  | .select _, _, _, _, _, _, hJ => hJ.elim

end AtPlace

/-! ## The route -/

section Route

open SymPlGH.Record.Direct.KeyRuns

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false in
local notation "TT" => routeTable X (routeTyping X)

set_option quotPrecheck false in
local notation "LO" => (routeTableSide X).NT.listOne

set_option quotPrecheck false in
local notation "TS" => letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)

set_option quotPrecheck false in
local notation "TLab" => (routeTable X (routeTyping X)).transportLabel

set_option quotPrecheck false in
local notation "CO" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel

set_option quotPrecheck false in
local notation "CRB[" p ", " hpos ", " TP ", " ss ", " rd "]" =>
  (cutReadsOf (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
    (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
    (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
    (respellState p) TP ss rd).build

set_option quotPrecheck false in
local notation "PCW[" p ", " S "]" =>
  compactDecoW (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts

set_option quotPrecheck false in
local notation "PHI[" p ", " S "]" =>
  phiTableW (fun _ => routeRecipeDatum X p) (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts

set_option quotPrecheck false in
local notation "FKT[" p ", " hpos "]" =>
  finalKt (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
    (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
    (respellState p)

set_option quotPrecheck false in
local notation "OPC[" p ", " hpos "]" =>
  originPieces (routeEx X) (routeTableSide X).NT (routeDeco X p) hpos (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
    (respellState p)

set_option maxHeartbeats 500000 in
/-- **The split condition at the merged table of an entry of the route** (Lemma 14.37,
decision of the split at the letter midpoint): at the respelled terminal state, under the hypotheses of
`routeDeco_laws` with pure caps and cups off the rails, at every word node of the expression of an entry whose kind is
split the merged value is a term along one path, and at every read cup and read cap its midpoint lies on a reference
boundary, when the pieces of the moved origins are pure and the turn coordinates carry the readers of the letters of
the merged values (`routeWalk_letterFit_route`). The premise `hsplit` of `routeCoreReadPlaces_routeE`. -/
theorem routeSplit_route {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hcaps : PureCapsAt (routeRail X) p)
    (hcups : CupsOffAt (routeRail X) p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S) (TP : TablePieces LO TS)
    {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList (routeTableSide X).NT (routeDeco X p) (routeRail X) LO TS (respellState p) ss)
    (hrd : ReadsList (routeTableSide X).NT (routeDeco X p) (respellState p) rd)
    {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] (Tl : LiftedLetters RT (routeRd X).letters H) (ρ : H)
    (hpure : ∀ o ∈ moveOrigins PHI[p, S] (routeOriginTable X p hpos), ∀ x ∈ o.2,
      PiecePure (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) (routeRail X) x)
    (hlet : WordNodesFit Tl (routeEx X) (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]))
      (fun _ J off => NodeLetterFit (routeEx X) (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]))
        (turnCoords (routeEx X) (routeLetterCup X) (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S])))
        (routeMerged CRB[p, hpos, TP, ss, rd] PCW[p, S] PHI[p, S] (routeRail X) (CRB[p, hpos, TP, ss, rd]).turns
          (routeOriginTable X p hpos)).1
        (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) J off) ρ
      (routeExpr (decoFinalW (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO
          (routeRail X) (respellState p)).1 PHI[p, S]) 0) :
    WordNodesFit Tl (routeEx X) (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]))
      (fun _ J off =>
        ((wordKinds (routeStripL X) TLab J).getD 0 0 ≠ 0 → PathTerm (((routeMerged CRB[p, hpos, TP, ss, rd]
          PCW[p, S] PHI[p, S] (routeRail X) (CRB[p, hpos, TP, ss, rd]).turns (routeOriginTable X p hpos)).1.lookup
            off).getD (.lit []))) ∧
        ((wordKinds (routeStripL X) TLab J).getD 0 0 = 1 ∨ (wordKinds (routeStripL X) TLab J).getD 0 0 = 2 →
          MidAligned (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) (((routeMerged CRB[p, hpos, TP, ss, rd]
            PCW[p, S] PHI[p, S] (routeRail X) (CRB[p, hpos, TP, ss, rd]).turns (routeOriginTable X p hpos)).1.lookup
              off).getD (.lit [])))) ρ
      (routeExpr (decoFinalW (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO
          (routeRail X) (respellState p)).1 PHI[p, S]) 0 := by
  have hT' := respellState_terminal TT p hT hprobes
  have hB := baseFacts_route X hT hprobes typed hlabels hLC
  have hC := cutGraphCorrect_route X hT hprobes typed hlabels hLC hpos
  have hSF := startsFacts_route X hT hprobes typed hlabels hLC
  have hpr := portsOff_route X hT'
  have hE := partnersClosed_route X hT hprobes typed hlabels hLC
  have hseg : ∀ v < (respellState p).1.2.2.length, ∀ r, (vertexAt (respellState p) v).1 = .inr r →
      ∀ a ∈ r.addresses, ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) a)).length =
        ((respellState p).1.1.word a).length :=
    fun v hv r hr a ha => routeDeco_segs_length X hT hprobes typed hlabels (vertexAt_mem _ hv) hr ha
  have hcoupon : ∀ v ∈ (respellState p).1.2.2, ∀ l, v.1 = .inl l → (routeTableSide X).NT.listOne l = false :=
    fun v hv l hl => (routeDeco_couponNodes X hT hprobes typed v hv l hl).1
  have hbase := build_words_zero (cutReadsOf (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO
    (routeRail X) LO TS (respellState p) TP ss rd)
  have hrailD : ∀ a, routeRail X (dualLetter a) = routeRail X a := hSF.rails.dual
  have hfits : ∀ off, ∀ x ∈ ((routeOriginTable X p hpos).lookup off).getD [],
      PieceFits ((routeDeco X p).prog (respellState p)) x := by
    intro off x hx
    rw [lookup_map_snd] at hx
    cases ho : (FKT[p, hpos].2.2.1.lookup off) with
    | none => rw [ho] at hx; exact absurd hx List.not_mem_nil
    | some o =>
        rw [ho] at hx
        exact originPieces_fits (routeEx X) (routeTableSide X).NT TT _ _ (routeStripL X) hpos TLab CO
          (routeChartL TT) LO TS (routeRail X) (respellState p) hB hSF.rails hpr o x hx
  have hmv := routePhiOfW_origins X hT hprobes typed hlabels hLC hS (routeOriginTable X p hpos)
    fun off w b s e y h => by
    rcases keyPieces_live (routeEx X) (routeTableSide X).NT (routeDeco X p) hpos TLab CO (routeRail X)
      (respellState p) _ off h with ⟨_, _, e', _, rfl⟩ | ⟨_, _, _, t, _, rfl⟩
    · exact Or.inl ⟨e'.1, rfl⟩
    · exact Or.inr ⟨t, rfl⟩
  have hlook : ∀ off, ((moveOrigins PHI[p, S] (routeOriginTable X p hpos)).lookup off).getD [] =
      (((routeOriginTable X p hpos).lookup off).getD []).map (movePiece (phiOf PHI[p, S])) := by
    intro off
    rw [moveOrigins, lookup_map_snd]
    cases (routeOriginTable X p hpos).lookup off <;> rfl
  have hcut : ∀ off, ((routeOriginTable X p hpos).lookup off).getD [] =
      ((FKT[p, hpos].2.2.1.lookup off).map OPC[p, hpos]).getD [] := by
    intro off
    rw [lookup_map_snd]
  have hany : ∀ off, (((moveOrigins PHI[p, S] (routeOriginTable X p hpos)).lookup off).getD []).any
      (pieceHasRail (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) (routeRail X)) =
      (((routeOriginTable X p hpos).lookup off).getD []).any
        (pieceHasRail (compactProg CRB[p, hpos, TP, ss, rd] ((routeDeco X p).prog (respellState p))) (routeRail X)) :=
          by
    intro off
    rw [hlook off]
    have h : ∀ l : List (KeyPiece (routeRd X)), (∀ x ∈ l, x ∈ ((routeOriginTable X p hpos).lookup off).getD []) →
        (l.map (movePiece (phiOf PHI[p, S]))).any
          (pieceHasRail (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) (routeRail X)) =
        l.any (pieceHasRail (compactProg CRB[p, hpos, TP, ss, rd] ((routeDeco X p).prog (respellState p)))
          (routeRail X)) := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons x l ih =>
          intro hl
          have hx := hl x List.mem_cons_self
          simp only [List.map_cons, List.any_cons]
          rw [pieceHasRail_movePiece (routeRail X) (phiOf PHI[p, S]) x (fun w b s e i hxe => by
              subst hxe
              obtain ⟨hlt, hw⟩ := hmv off w b s e i hx
              rw [compactProg, DecoProgram.word_append _ _ hlt]
              exact hw),
            pieceHasRail_compactProg _ _ (routeRail X) (hfits off x hx),
            ih fun y hy => hl y (List.mem_cons_of_mem _ hy)]
    exact h _ fun _ hx => hx
  have hpureE : ∀ off, ∀ x ∈ ((moveOrigins PHI[p, S] (routeOriginTable X p hpos)).lookup off).getD [],
      PiecePure (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) (routeRail X) x := by
    intro off x hx
    cases hl : (moveOrigins PHI[p, S] (routeOriginTable X p hpos)).lookup off with
    | none => rw [hl] at hx; exact absurd hx List.not_mem_nil
    | some v =>
        rw [hl] at hx
        exact hpure (off, v) (mem_of_lookup_key hl) x hx
  have hA := addrsIn_decoFinalW_derived (routeTableSide X).NT (fun _ => routeRecipeDatum X p) (respellState p)
    (routeEx X) TT hpos TLab CO (routeRail X) (routeTableSide_listOneNode X)
  have hPhi := fun a ha => routePhiOfW_ports X hT hprobes typed hlabels hLC hS a ha
  refine wordNodesFit_of_wordNodeAt Tl (routeEx X) _ (fun J off =>
    ((wordKinds (routeStripL X) TLab J).getD 0 0 ≠ 0 → PathTerm (((routeMerged CRB[p, hpos, TP, ss, rd]
      PCW[p, S] PHI[p, S] (routeRail X) (CRB[p, hpos, TP, ss, rd]).turns (routeOriginTable X p hpos)).1.lookup
        off).getD (.lit []))) ∧
    ((wordKinds (routeStripL X) TLab J).getD 0 0 = 1 ∨ (wordKinds (routeStripL X) TLab J).getD 0 0 = 2 →
      MidAligned (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) (((routeMerged CRB[p, hpos, TP, ss, rd]
        PCW[p, S] PHI[p, S] (routeRail X) (CRB[p, hpos, TP, ss, rd]).turns (routeOriginTable X p hpos)).1.lookup
          off).getD (.lit [])))) _ ρ 0 fun off J hJ => ?_
  rw [Nat.zero_add]
  have hletN := wordNodeAt_of_wordNodesFit Tl (routeEx X) _ _ _ ρ 0 hlet off J hJ
  rw [Nat.zero_add] at hletN
  unfold routeExpr at hJ
  obtain ⟨J₀, hJ₀, rfl⟩ := wordNodeAt_mapAddr _ _ off J hJ
  have hJk : WordNodeAt FKT[p, hpos].1 off J₀ := by
    rw [← finalExpr_route X hT hprobes typed hlabels hLC hpos]
    exact hJ₀
  cases J₀ with
  | table l s t =>
      refine ⟨fun hk => ?_, fun hk => ?_⟩
      · have hl : routeStripL X l = true := by
          by_contra hn
          simp [wordKinds, CExpr.mapAddr, Bool.eq_false_iff.mpr hn] at hk
        obtain ⟨n, x, hx⟩ := routeStripKey_shape_one X hT hprobes typed hlabels hLC hcaps hcups hpos hS LO TS TP ss
          rd (routeOriginTable X p hpos) rfl (stripAt_of_wordNodeAt (routeStripL X) hl _ off hJ₀)
        rw [hx]
        exact ⟨trivial, trivial⟩
      · exfalso
        simp only [wordKinds, CExpr.mapAddr] at hk
        split_ifs at hk <;> simp at hk
  | identity w =>
      refine ⟨fun hk => absurd rfl hk, fun hk => ?_⟩
      simp [wordKinds, CExpr.mapAddr] at hk
  | cup qc =>
      have hAq : RoutePortAddr (fun _ => routeRecipeDatum X p) (respellState p) qc.1 :=
        addrsIn_of_wordNodeAt _ off _ hA hJ₀
      obtain ⟨hi, hj, hw⟩ := hPhi qc.1 hAq
      have hpw := portWordAt_compact_moved CRB[p, hpos, TP, ss, rd] hi hj hw qc.2
      have hEx : CExpr.expandVars (routeEx X) (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S])) (.cup
        (phiOf PHI[p, S] qc.1, qc.2)) =
          some (⟨_, _, readCup (routeEx X).letterOf (routeLetterCup X)
            (portWordAt (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S])) (phiOf PHI[p, S] qc.1,
              qc.2))⟩, []) := rfl
      have hwp : turnCoords (routeEx X) (routeLetterCup X) (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd]
        PCW[p, S])) (.cup (phiOf PHI[p, S] qc.1, qc.2)) =
          readSlots (readCup (routeEx X).letterOf (routeLetterCup X)
            (portWordAt (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S])) (phiOf PHI[p, S] qc.1,
              qc.2))) := by
        change _ = (readSlots (wordCup (routeEx X).letterOf (routeLetterCup X) _)).map (· + 1) ++ _
        rw [readSlots_wordCup_of (fun a => readSlots_letterCupOf _ _ a), readSlots_readsOn]
        rfl
      have hl := letters_eq_readLetters hEx hwp hletN
      replace hl := hl.trans (readLetters_readCup _ (fun a => readSlots_letterCupOf _ _ a) _)
      have key : PathTerm (((routeMerged CRB[p, hpos, TP, ss, rd] PCW[p, S] PHI[p, S] (routeRail X) (CRB[p, hpos, TP,
        ss, rd]).turns
          (routeOriginTable X p hpos)).1.lookup off).getD (.lit [])) ∧
          segWord (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) (cupMidKeys (compactProg CRB[p, hpos, TP, ss, rd]
            PCW[p, S]).len (((routeMerged CRB[p, hpos, TP, ss, rd] PCW[p, S] PHI[p, S] (routeRail X) (CRB[p, hpos, TP,
              ss, rd]).turns
          (routeOriginTable X p hpos)).1.lookup off).getD (.lit []))) = portWordAt (eraseDecorated (compactProg CRB[p,
            hpos, TP, ss, rd] PCW[p, S])) (phiOf PHI[p, S] qc.1, qc.2) := by
        by_cases hr : (((moveOrigins PHI[p, S] (routeOriginTable X p hpos)).lookup off).getD []).any (pieceHasRail
          (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) (routeRail X)) = true
        · have hrc := hr
          rw [hany off, hcut off] at hrc
          obtain ⟨p₀, p₁, ho, -⟩ := cupRail_origins (routeEx X) (routeTableSide X).NT TT _ _ (routeStripL X) hpos TLab
            CO
            (routeChartL TT) LO TS (routeRail X) (respellState p) hB hSF.rails hpr TP ss rd hcoupon hJk hrc
          have hoE : (((moveOrigins PHI[p, S] (routeOriginTable X p hpos)).lookup off).getD []) = [.inr (phiOf PHI[p,
            S] qc.1, !qc.2, 0, (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]).len (phiOf PHI[p, S] qc.1), p₀),
              .inr (phiOf PHI[p, S] qc.1, qc.2, 0, (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]).len (phiOf PHI[p,
                S] qc.1), p₁)] := by
            rw [hlook off, hcut off]
            have ho' : ((FKT[p, hpos].2.2.1.lookup off).map OPC[p, hpos]).getD [] =
                [.inr (qc.1, !qc.2, 0, (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]).len (phiOf PHI[p, S] qc.1), p₀),
                  .inr (qc.1, qc.2, 0, (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]).len (phiOf PHI[p, S] qc.1),
                    p₁)] := by
              rw [len_compact_moved CRB[p, hpos, TP, ss, rd] hi hj hw]
              exact ho
            rw [ho']
            rfl
          refine ⟨pathTerm_routeMerged_rail _ _ _ _ _ hbase hr ?_, ?_⟩
          · rw [hoE]
            intro x hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl <;> exact ⟨_, _, _, _, _, rfl⟩
          · refine (segWord_cupMidKeys_routeMerged _ _ _ _ _ hbase off).trans ?_
            exact segWord_cupMidKeys_merged_pair _ _ _ (routeRail X) _ off (phiOf PHI[p, S] qc.1, qc.2) p₀ p₁ hrailD hoE
              (hpureE off) hr
        · have hr' : (((moveOrigins PHI[p, S] (routeOriginTable X p hpos)).lookup off).getD []).any (pieceHasRail
          (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) (routeRail X)) = false := by simpa using hr
          have hfc := hr'
          rw [hany off, hcut off] at hfc
          refine ⟨pathTerm_routeMerged_free _ _ _ _ _ hbase hr' (cupKey_pathTerm (routeEx X) (routeTableSide X).NT TT
            hpos
            TLab CO LO TS (routeRail X) (respellState p) TP ss rd joinSels (fun l h => pathTerm_joinSels l h)
            (CutReads.buildJoins_joinSels _) hcoupon hJk), ?_⟩
          exact (segWord_cupMidKeys_routeMerged _ _ _ _ _ hbase off).trans
            ((segWord_cupMidKeys_merged_free _ _ _ (routeRail X) _ off hr').trans
              ((cupMidSpell (routeEx X) (routeTableSide X).NT TT _ _ (routeStripL X) hpos TLab CO (routeChartL TT) LO TS
                (routeRail X) (respellState p) hB hC hE hSF.ports hSF.rails hpr hseg TP hss hrd joinSels refs_joinSels
                (CutReads.buildJoins_joinSels _) hcoupon hJk hfc).trans hpw.symm))
      obtain ⟨hpath, hsg⟩ := key
      refine ⟨fun _ => hpath, fun _ => midAligned_of_cupSeg (lo := (routeEx X).letterOf) hpath ?_⟩
      rw [hsg, hl]
      simp only [List.length_map, List.length_append, length_dualWord]
      omega
  | cap qc =>
      have hAq : RoutePortAddr (fun _ => routeRecipeDatum X p) (respellState p) qc.1 :=
        addrsIn_of_wordNodeAt _ off _ hA hJ₀
      obtain ⟨hi, hj, hw⟩ := hPhi qc.1 hAq
      have hpw := portWordAt_compact_moved CRB[p, hpos, TP, ss, rd] hi hj hw qc.2
      have hl : decoSelLetters (routeEx X).letterOf (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) (((routeMerged
        CRB[p, hpos, TP, ss, rd] PCW[p, S] PHI[p, S] (routeRail X) (CRB[p, hpos, TP, ss, rd]).turns
          (routeOriginTable X p hpos)).1.lookup off).getD (.lit [])) =
          Expr.readLetters (wordCapAt (routeEx X).letterOf (letterCapOf _ _) (routeRail X)
            (portWordAt (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S])) (phiOf PHI[p, S] qc.1,
              qc.2))) :=
        letters_eq_readLetters (ps := []) rfl (turnCoords_cap_of rfl) hletN
      have hpath : PathTerm (((routeMerged CRB[p, hpos, TP, ss, rd] PCW[p, S] PHI[p, S] (routeRail X) (CRB[p, hpos,
        TP, ss, rd]).turns
          (routeOriginTable X p hpos)).1.lookup off).getD (.lit [])) := by
        by_cases hr : (((moveOrigins PHI[p, S] (routeOriginTable X p hpos)).lookup off).getD []).any (pieceHasRail
          (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) (routeRail X)) = true
        · have hrc := hr
          rw [hany off, hcut off] at hrc
          obtain ⟨p₀, p₁, ho⟩ := capRail_origins (routeEx X) (routeTableSide X).NT TT _ _ (routeStripL X) hpos TLab CO
            (routeChartL TT) LO TS (routeRail X) (respellState p) hB hSF.rails hpr CRB[p, hpos, TP, ss, rd] hcoupon
              hJk hrc
          refine pathTerm_routeMerged_rail _ _ _ _ _ hbase hr ?_
          rw [hlook off, hcut off]
          rw [show ((FKT[p, hpos].2.2.1.lookup off).map OPC[p, hpos]).getD [] = _ from ho]
          intro x hx
          simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> exact ⟨_, _, _, _, _, rfl⟩
        · have hr' : (((moveOrigins PHI[p, S] (routeOriginTable X p hpos)).lookup off).getD []).any (pieceHasRail
          (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) (routeRail X)) = false := by simpa using hr
          exact pathTerm_routeMerged_free _ _ _ _ _ hbase hr' (capKey_pathTerm (routeEx X) (routeTableSide X).NT TT hpos
            TLab CO LO TS (routeRail X) (respellState p) TP ss rd joinSels (fun l h => pathTerm_joinSels l h)
            (CutReads.buildJoins_joinSels _) hcoupon hJk)
      refine ⟨fun _ => hpath, fun _ => ?_⟩
      by_cases hrw : railWord (routeRail X) (portWordAt (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd] PCW[p,
        S])) (phiOf PHI[p, S] qc.1, qc.2)) = true
      · replace hl := hl.trans (readLetters_wordCapAt_rail _ _ _ hrw)
        exact midAligned_of_nil hpath hl
      · replace hl := hl.trans (readLetters_wordCapAt_read _ _ _ (by simpa using hrw))
        have hsg : segWord (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) (capMidKeys (compactProg CRB[p, hpos, TP,
          ss, rd] PCW[p, S]).len (((routeMerged CRB[p, hpos, TP, ss, rd] PCW[p, S] PHI[p, S] (routeRail X) (CRB[p,
            hpos, TP, ss, rd]).turns
          (routeOriginTable X p hpos)).1.lookup off).getD (.lit []))) = portWordAt (eraseDecorated (compactProg CRB[p,
            hpos, TP, ss, rd] PCW[p, S])) (phiOf PHI[p, S] qc.1, qc.2) := by
          by_cases hr : (((moveOrigins PHI[p, S] (routeOriginTable X p hpos)).lookup off).getD []).any (pieceHasRail
            (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) (routeRail X)) = true
          · have hrc := hr
            rw [hany off, hcut off] at hrc
            obtain ⟨p₀, p₁, ho⟩ := capRail_origins (routeEx X) (routeTableSide X).NT TT _ _ (routeStripL X) hpos TLab
              CO (routeChartL TT) LO TS (routeRail X) (respellState p) hB hSF.rails hpr CRB[p, hpos, TP, ss, rd]
                hcoupon hJk hrc
            have hoE : (((moveOrigins PHI[p, S] (routeOriginTable X p hpos)).lookup off).getD []) = [.inr (phiOf
              PHI[p, S] qc.1, qc.2, 0, (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]).len (phiOf PHI[p, S] qc.1), p₀),
                .inr (phiOf PHI[p, S] qc.1, !qc.2, 0, (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]).len (phiOf
                  PHI[p, S] qc.1), p₁)] := by
              rw [hlook off, hcut off]
              have ho' : ((FKT[p, hpos].2.2.1.lookup off).map OPC[p, hpos]).getD [] =
                  [.inr (qc.1, qc.2, 0, (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]).len (phiOf PHI[p, S] qc.1),
                    p₀),
                    .inr (qc.1, !qc.2, 0, (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]).len (phiOf PHI[p, S] qc.1),
                      p₁)] := by
                rw [len_compact_moved CRB[p, hpos, TP, ss, rd] hi hj hw]
                exact ho
              rw [ho']
              rfl
            refine (segWord_capMidKeys_routeMerged _ _ _ _ _ hbase off).trans ?_
            exact segWord_capMidKeys_merged_pair _ _ _ (routeRail X) _ off (phiOf PHI[p, S] qc.1, qc.2) p₀ p₁ hrailD
              hoE (hpureE off) hr
          · have hr' : (((moveOrigins PHI[p, S] (routeOriginTable X p hpos)).lookup off).getD []).any (pieceHasRail
            (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) (routeRail X)) = false := by simpa using hr
            have hfc := hr'
            rw [hany off, hcut off] at hfc
            have hrwq : railWord (routeRail X) (portWordAt ((routeDeco X p).words (respellState p)) qc) = false := by
              have e : portWordAt ((routeDeco X p).words (respellState p)) qc =
                  portWordAt (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S])) (phiOf PHI[p, S] qc.1,
                    qc.2) := by
                show portWordAt (eraseDecorated ((routeDeco X p).prog (respellState p))) (qc.1, qc.2) = _
                exact (portWordAt_compactProg_lt _ hi qc.2).symm.trans hpw.symm
              rw [e]
              simpa using hrw
            exact (segWord_capMidKeys_routeMerged _ _ _ _ _ hbase off).trans
              ((segWord_capMidKeys_merged_free _ _ _ (routeRail X) _ off hr').trans
                ((capMidSpell_free (routeEx X) (routeTableSide X).NT TT _ _ (routeStripL X) hpos TLab CO (routeChartL
                  TT)
                  LO TS (routeRail X) (respellState p) hB hC hE hSF.ports hSF.rails hpr hseg TP hss hrd joinSels
                  refs_joinSels (CutReads.buildJoins_joinSels _) hcoupon hJk hrwq hfc).trans hpw.symm))
        refine midAligned_of_capSeg (lo := (routeEx X).letterOf) hpath ?_
        rw [hsg, hl]
        simp only [List.length_map, List.length_append, length_dualWord]
        omega
  | comp _ _ => exact absurd (isWordNode_of_wordNodeAt _ _ _ hJ₀) id
  | tensor _ _ => exact absurd (isWordNode_of_wordNodeAt _ _ _ hJ₀) id
  | occ _ => exact absurd (isWordNode_of_wordNodeAt _ _ _ hJ₀) id
  | read _ => exact absurd (isWordNode_of_wordNodeAt _ _ _ hJ₀) id
  | select _ => exact absurd (isWordNode_of_wordNodeAt _ _ _ hJ₀) id

end Route


end SymPlGH.Record.Direct
