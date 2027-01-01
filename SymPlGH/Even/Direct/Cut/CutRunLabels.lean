module

public import SymPlGH.Even.Direct.Cut.CutRunLetters
public import SymPlGH.Even.Direct.DerivedExprTables

/-!
# The live nodes of the pieces and the value at the input of a transport

Lemma 14.23 (every stored word has an immutable address; each segment
references a ribbon interval forward or in reversed dual order), Lemma 14.37 (the transport reads its source word).

* Every stretch read at an origin of a key is a stretch of a word of an owner recipe at its address, or of a port of a
  vertex row at the address of its ribbon (`originPieces_live`); at an input a stretch of a word of an owner recipe
  (`inputPieces_live`); so at every key of a table of origins (`keyPieces_live`).
* At the input of a transport whose source word carries no rail, the value of the positions with sharing is a reference
  to the node of the run of the source letters, read forward, and the word of that node is the word of the program at
  the address of the source word (`inputs_build_portWord`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.TwoSorted
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

/-! ## The live nodes of the pieces -/

section Live

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- A stretch of the numbered pieces is a stretch of the pieces before the numbering. -/
theorem exists_raw_of_mem_numberPieces {w : ℕ} {b : Bool} {s e : ℕ} {x : Option ℕ} :
    ∀ (i : ℕ) (ps : List (RawPiece R)), (.inr (w, b, s, e, x) : KeyPiece R) ∈ numberPieces i ps →
      ∃ f, (.inr (w, b, s, e, f) : RawPiece R) ∈ ps
  | _, [], h => absurd h List.not_mem_nil
  | i, .inl y :: ps, h => by
      simp only [numberPieces, List.mem_cons] at h
      rcases h with h | h
      · exact absurd h (by simp)
      · obtain ⟨f, hf⟩ := exists_raw_of_mem_numberPieces i ps h
        exact ⟨f, List.mem_cons_of_mem _ hf⟩
  | i, .inr (w', b', s', e', true) :: ps, h => by
      simp only [numberPieces, List.mem_cons] at h
      rcases h with h | h
      · simp only [Sum.inr.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl, -⟩ := h
        exact ⟨true, List.mem_cons_self⟩
      · obtain ⟨f, hf⟩ := exists_raw_of_mem_numberPieces (i + 1) ps h
        exact ⟨f, List.mem_cons_of_mem _ hf⟩
  | i, .inr (w', b', s', e', false) :: ps, h => by
      simp only [numberPieces, List.mem_cons] at h
      rcases h with h | h
      · simp only [Sum.inr.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl, -⟩ := h
        exact ⟨false, List.mem_cons_self⟩
      · obtain ⟨f, hf⟩ := exists_raw_of_mem_numberPieces i ps h
        exact ⟨f, List.mem_cons_of_mem _ hf⟩

variable (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (Dd : ReplayDeco)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)
  (p : MacroState)

/-- The piece of one letter of a word reads the address of the word. -/
theorem letterPiece_eq_raOf (t j : ℕ) (d : Bool) {w : ℕ} {b : Bool} {s e : ℕ} {f : Bool}
    (h : letterPiece Dd rail p t j d = (.inr (w, b, s, e, f) : RawPiece R)) : w = Dd.raOf p t := by
  cases d <;> simp only [letterPiece, Bool.false_eq_true, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq] at h <;>
    exact h.1.symm

/-- **The stretches read at the word nodes of a subrecipe are stretches of its words at their addresses.** -/
theorem passPieces_raOf : ∀ (r' : Recipe) (offW : ℕ),
    ∀ y ∈ passPieces X NT Dd hpos transportLabel coreOf rail p r' offW,
      ∀ w b s e f, (.inr (w, b, s, e, f) : RawPiece R) ∈ y.2 → ∃ t ∈ r'.addresses, w = Dd.raOf p t := by
  intro r'
  induction r' with
  | coupon l s t =>
      have ht : t ∈ (Expr.coupon l s t).addresses := by simp [Expr.addresses]
      intro offW y hy w b s' e f hq
      simp only [passPieces] at hy
      split_ifs at hy with hl1 htl
      · simp only [List.mem_singleton] at hy
        subst hy
        simp only [List.mem_singleton] at hq
        exact ⟨t, ht, letterPiece_eq_raOf Dd rail p t 0 false hq.symm⟩
      · split at hy
        · simp only [List.mem_singleton] at hy
          subst hy
          simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inr.injEq, Prod.mk.injEq] at hq
          rcases hq with h | h <;> exact ⟨t, ht, h.1⟩
        · simp only [List.mem_singleton] at hy
          subst hy
          obtain ⟨j, -, hqj⟩ := List.mem_flatMap.mp hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hqj
          rcases hqj with h | h | h | h <;> exact ⟨t, ht, letterPiece_eq_raOf Dd rail p t j _ h.symm⟩
        · obtain ⟨e', -, rfl⟩ := Option.mem_toList.mp hy |> fun h => by
            simp only [Option.map_eq_some_iff] at h
            exact h
          simp at hq
      · exact absurd hy List.not_mem_nil
  | identity _ => intro _ y hy; exact absurd hy List.not_mem_nil
  | cup w' =>
      intro offW y hy w b s e f hq
      simp only [passPieces, List.mem_singleton] at hy
      subst hy
      simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inr.injEq, Prod.mk.injEq] at hq
      rcases hq with h | h <;> exact ⟨w', by simp [Expr.addresses], h.1⟩
  | cap w' =>
      intro offW y hy w b s e f hq
      simp only [passPieces] at hy
      split_ifs at hy
      · exact absurd hy List.not_mem_nil
      · simp only [List.mem_singleton] at hy
        subst hy
        simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inr.injEq, Prod.mk.injEq] at hq
        rcases hq with h | h <;> exact ⟨w', by simp [Expr.addresses], h.1⟩
  | comp f g ihf ihg =>
      intro offW y hy w b s e x hq
      simp only [passPieces, List.mem_append] at hy
      rcases hy with hy | hy
      · obtain ⟨t, ht, htw⟩ := ihf offW y hy w b s e x hq
        exact ⟨t, by simp [Expr.addresses, ht], htw⟩
      · obtain ⟨t, ht, htw⟩ := ihg _ y hy w b s e x hq
        exact ⟨t, by simp [Expr.addresses, ht], htw⟩
  | tensor f g ihf ihg =>
      intro offW y hy w b s e x hq
      simp only [passPieces, List.mem_append] at hy
      rcases hy with hy | hy
      · obtain ⟨t, ht, htw⟩ := ihf offW y hy w b s e x hq
        exact ⟨t, by simp [Expr.addresses, ht], htw⟩
      · obtain ⟨t, ht, htw⟩ := ihg _ y hy w b s e x hq
        exact ⟨t, by simp [Expr.addresses, ht], htw⟩

/-- **A stretch of a port reads the address of the ribbon of a port of a vertex row.** -/
theorem portPieces_live (q : ℕ × Bool) {w : ℕ} {b : Bool} {s e : ℕ} {f : Bool}
    (h : (.inr (w, b, s, e, f) : RawPiece R) ∈ portPieces Dd rail p q) :
    ∃ v ∈ p.1.2.2, ∃ q' ∈ v.2, w = Dd.addrOf p q'.1 := by
  unfold portPieces at h
  cases hpv : portVertex p q with
  | none => simp only [hpv, List.not_mem_nil] at h
  | some vk =>
      obtain ⟨u, k⟩ := vk
      simp only [hpv] at h
      obtain ⟨y, -, hy⟩ := List.mem_map.mp h
      simp only [Sum.inr.injEq, Prod.mk.injEq] at hy
      obtain ⟨hu, hk, hq⟩ := portVertex_spec hpv
      refine ⟨vertexAt p u, vertexAt_mem _ hu, q, ?_, hy.1.symm⟩
      rw [← hq, portOf, List.getD_eq_getElem _ _ hk]
      exact List.getElem_mem hk

/-- A mirrored stretch of a port reads the address of the ribbon of a port of a vertex row. -/
theorem mirrorPieces_live (q : ℕ × Bool) (n : ℕ) {w : ℕ} {b : Bool} {s e : ℕ} {f : Bool}
    (h : (.inr (w, b, s, e, f) : RawPiece R) ∈ (portPieces Dd rail p q).map (mirrorPiece n)) :
    ∃ v ∈ p.1.2.2, ∃ q' ∈ v.2, w = Dd.addrOf p q'.1 := by
  obtain ⟨y, hy, hyq⟩ := List.mem_map.mp h
  rcases y with y | ⟨w', b', s', e', f'⟩
  · simp [mirrorPiece] at hyq
  · simp only [mirrorPiece, Sum.inr.injEq, Prod.mk.injEq] at hyq
    rw [← hyq.1]
    exact portPieces_live Dd rail p q hy

/-- **Every stretch read at an origin of a key reads a live node** (Lemma 14.34): the address of a word of an owner
recipe, or the address of the ribbon of a port of a vertex row. -/
theorem originPieces_live (o : KeyOrigin) {w : ℕ} {b : Bool} {s e : ℕ} {x : Option ℕ}
    (h : (.inr (w, b, s, e, x) : KeyPiece R) ∈ originPieces X NT Dd hpos transportLabel coreOf rail p o) :
    (∃ v ∈ p.1.2.2, ∃ q ∈ v.2, w = Dd.addrOf p q.1) ∨
      ∃ vi r, (vertexAt p vi).1 = .inr r ∧ ∃ t ∈ r.addresses, w = Dd.raOf p t := by
  cases o with
  | word vi k =>
      simp only [originPieces] at h
      cases hvt : (vertexAt p vi).1 with
      | inl c => simp only [hvt, List.not_mem_nil] at h
      | inr r =>
          simp only [hvt] at h
          obtain ⟨f, hf⟩ := exists_raw_of_mem_numberPieces 0 _ h
          cases hl : (passPieces X NT Dd hpos transportLabel coreOf rail p r 0).lookup k with
          | none => rw [hl] at hf; exact absurd hf List.not_mem_nil
          | some y =>
              rw [hl, Option.getD_some] at hf
              obtain ⟨t, ht, htw⟩ := passPieces_raOf X NT Dd hpos transportLabel coreOf rail p r 0 (k, y)
                (mem_of_lookup _ k y hl) w b s e f hf
              exact Or.inr ⟨vi, r, hvt, t, ht, htw⟩
  | rotCup q _ =>
      obtain ⟨f, hf⟩ := exists_raw_of_mem_numberPieces 0 _ h
      rcases List.mem_append.mp hf with hf | hf
      · exact Or.inl (mirrorPieces_live Dd rail p q _ (List.mem_reverse.mp hf))
      · exact Or.inl (portPieces_live Dd rail p q hf)
  | rotCap q _ =>
      obtain ⟨f, hf⟩ := exists_raw_of_mem_numberPieces 0 _ h
      rcases List.mem_append.mp hf with hf | hf
      · exact Or.inl (mirrorPieces_live Dd rail p q _ (List.mem_reverse.mp hf))
      · exact Or.inl (portPieces_live Dd rail p q hf)
  | ribCap q₀ _ q₁ _ =>
      obtain ⟨f, hf⟩ := exists_raw_of_mem_numberPieces 0 _ h
      rcases List.mem_append.mp hf with hf | hf
      · exact Or.inl (portPieces_live Dd rail p q₀ hf)
      · exact Or.inl (portPieces_live Dd rail p q₁ hf)

/-- **Every stretch at a key of a table of origins reads a live node**: the pieces of the origin of the key. -/
theorem keyPieces_live (ks : List (ℕ × KeyOrigin)) (off : ℕ) {w : ℕ} {b : Bool} {s e : ℕ} {x : Option ℕ}
    (h : (.inr (w, b, s, e, x) : KeyPiece R) ∈
      ((ks.map fun t => (t.1, originPieces X NT Dd hpos transportLabel coreOf rail p t.2)).lookup off).getD []) :
    (∃ v ∈ p.1.2.2, ∃ q ∈ v.2, w = Dd.addrOf p q.1) ∨
      ∃ vi r, (vertexAt p vi).1 = .inr r ∧ ∃ t ∈ r.addresses, w = Dd.raOf p t := by
  rw [lookup_map_snd (originPieces X NT Dd hpos transportLabel coreOf rail p) off ks] at h
  cases hl : ks.lookup off with
  | none => simp only [hl, Option.map_none, Option.getD_none, List.not_mem_nil] at h
  | some o =>
      simp only [hl, Option.map_some, Option.getD_some] at h
      exact originPieces_live X NT Dd hpos transportLabel coreOf rail p o h

end Live

/-! ## The value at the input of a transport -/

section InputPort

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The nodes of the recipe words lie in the program of a derived decorated replay.** -/
theorem raOf_lt_derivedDeco (NT : NodeTables R.signature) (dd : MacroState → RecipeDatum) (p : MacroState) (a : ℕ) :
    (derivedDeco NT dd).raOf p a < ((derivedDeco NT dd).prog p).length := by
  obtain ⟨extra, he⟩ := (compressDeco_spec (derivedProg dd) wrapperAddr p
    (fun s _ => wrapperAddr_lt_derivedProg dd p s.1)).1
  have h := derivedRa_lt_derivedProg dd p a
  show derivedRa dd p a < (compressDeco (derivedProg dd) wrapperAddr p).length
  rw [he]
  simp only [List.length_append, List.length_singleton]
  omega

/-- The lookup of a list of keys whose values are read off the keys themselves. -/
theorem lookup_map_fst_self {β γ : Type} (f : ℕ → γ) (l : List (ℕ × β)) {off : ℕ} (h : off ∈ l.map Prod.fst) :
    (l.map fun t => (t.1, f t.1)).lookup off = some (f off) := by
  have e : (l.map fun t => (t.1, f t.1)) = (l.map Prod.fst).map fun x => (x, f x) := by
    rw [List.map_map]
    rfl
  rw [e, TrackW.lookup_map_self f off, ite_eq_left h]

/-- The retained letters of a word all off the rails are its letters. -/
theorem retBefore_sub_of_railFree {p : MacroState} {rail : Letter → Bool} (r : Recipe) {w : ℕ}
    (hall : ∀ j < (p.1.1.word w).length, rail (Expr.letterOf p.1.1 (w, j)) = false) :
    ∀ k ≤ (p.1.1.word w).length, Expr.retBefore p.1.1 rail r w k - Expr.retBefore p.1.1 rail r w 0 = k
  | 0, _ => Nat.sub_self _
  | k + 1, hk => by
      have hj : k < (p.1.1.word w).length := by omega
      have ih := retBefore_sub_of_railFree r hall k (by omega)
      have hmono := Expr.retBefore_mono (ws := p.1.1) (rail := rail) r w (Nat.zero_le k)
      rw [Expr.retBefore_succ (ws := p.1.1) (rail := rail) r hj (hall k hj)]
      omega

/-- **The forward word of the node of a forward run** is the slice of the value word, letters only. -/
theorem pw_build_runNode (c : CutReads R) (hroot : c.root < c.wp.length) {st n : ℕ} (hk : (st, n) ∈ c.runKeys) :
    pw (eraseDecorated c.build.extra) (runNode (c.runEntry (st, n)).1 (c.runEntry (st, n)).2.1 false false) false =
      (((c.trans.1.word c.rootNode).drop st).take n).map Prod.fst := by
  have hword := c.decoWordAt_runNode hroot hk false false
  have e1 : pw (eraseDecorated c.build.extra) (runNode (c.runEntry (st, n)).1 (c.runEntry (st, n)).2.1 false false)
      false = (eraseDecorated c.trans.1).word (runNode (c.runEntry (st, n)).1 (c.runEntry (st, n)).2.1 false false) :=
    rfl
  rw [e1, ← word_eraseDecorated]
  have e2 : c.trans.1.word (runNode (c.runEntry (st, n)).1 (c.runEntry (st, n)).2.1 false false) =
      decoWordAt c.trans.1 (runNode (c.runEntry (st, n)).1 (c.runEntry (st, n)).2.1 false false) (!false) := rfl
  rw [e2, hword]
  simp only [CutReads.runDecoWord, Bool.false_eq_true, ↓reduceIte, List.map_map]
  rfl

/-- **The letters of the value word are the letters of the values.** -/
theorem map_fst_word_rootNode (c : CutReads R) (hroot : c.root < c.wp.length) (leaf : ℕ → R.Perms) :
    (c.trans.1.word c.rootNode).map Prod.fst = (c.vals leaf).map Prod.fst := by
  rw [← c.word_rootNode hroot leaf, List.map_map]
  rfl

/-- A slice of a list whose entries at consecutive places are those of a second list is the second list. -/
theorem drop_take_eq_of_getElem? {α : Type} (A B : List α) (st : ℕ)
    (hB : ∀ j < B.length, A[st + j]? = B[j]?) : (A.drop st).take B.length = B := by
  refine List.ext_getElem? fun j => ?_
  by_cases hj : j < B.length
  · rw [List.getElem?_take_of_lt hj, List.getElem?_drop, hB j hj]
  · rw [List.getElem?_take_eq_none (Nat.le_of_not_lt hj), List.getElem?_eq_none (Nat.le_of_not_lt hj)]

variable (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) {K : Type} [Field K] [StarRing K]
  (T : ReplayTable K) (carries : Fin R.signature.coupons → Bool) (tableSrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)
  (stripL : ℕ → Bool) (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind)
  (chartL listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool) (p : MacroState)

include T in
/-- **The value at the input of a transport reads the source word** (Lemmas 14.23 and 14.37): at an input whose origin
is a word node of an owner where the segment of the input is the run of the source letters of a transport, and the
source word carries no rail, the value of the positions with sharing is a reference read forward to the node of the
run, and the word of that node is the word of the program, with the standalone nodes after it, at the address of the
source word. -/
theorem inputs_build_portWord
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hC : CutGraphCorrect X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p)
    (hE : PartnersClosed NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p)
    (hF : PortFacts listOne tsrc p) (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p)
    (hseg : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r → ∀ a ∈ r.addresses,
      ((termDeco NT listOne tsrc rail p).segsAt p ((termDeco NT listOne tsrc rail p).raOf p a)).length =
        (p.1.1.word a).length)
    (TP : TablePieces listOne tsrc) {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p ss)
    (hrd : ReadsList NT (termDeco NT listOne tsrc rail p) p rd)
    {off vi k s' : ℕ} {r : Recipe}
    (hin : off ∈ (inputsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).map Prod.fst)
    (hko : (finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.lookup off =
      some (.word vi k))
    (hr : (vertexAt p vi).1 = .inr r) (hs' : s' ∈ r.addresses)
    (hk : (passInputSegs NT (termDeco NT listOne tsrc rail p) transportLabel rail p vi r r 0).lookup k =
      some (wordRun rail p vi r s' ((termDeco NT listOne tsrc rail p).segsAt p
        ((termDeco NT listOne tsrc rail p).raOf p s')).length false false false))
    (hsrc : ∀ j < (p.1.1.word s').length, rail (Expr.letterOf p.1.1 (s', j)) = false) :
    ∃ j g, (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss
        rd).build.inputs.lookup off = some (.ref j g true) ∧
      pw (eraseDecorated (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne
          tsrc p TP ss rd).build.extra) j false =
        portWordAt (eraseDecorated (compactProg (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos
          transportLabel coreOf rail listOne tsrc p TP ss rd).build ((termDeco NT listOne tsrc rail p).prog p)))
          ((termDeco NT listOne tsrc rail p).raOf p s', false) := by
  set Dd := termDeco NT listOne tsrc rail p with hDd
  set c := cutReadsOf X NT T Dd hpos transportLabel coreOf rail listOne tsrc p TP ss rd with hc
  have hvi := lt_of_vertexAt_inr hr
  set n := (Dd.segsAt p (Dd.raOf p s')).length with hn
  have hnw : n = (p.1.1.word s').length := hseg vi hvi r hr s' hs'
  set st := wordStart rail p vi r s' false with hst
  have hlen : Expr.retBefore p.1.1 rail r s' n - Expr.retBefore p.1.1 rail r s' 0 = n :=
    retBefore_sub_of_railFree r hsrc n hnw.le
  set sg : ReadSeg R := wordRun rail p vi r s' n false false false with hsg
  have hsg' : sg = .run st n false false .one := by
    rw [hsg, wordRun, hlen]
  -- the segment at the input
  have hinp : c.inputs.lookup off = some sg := by
    show ((inputsOf X NT T Dd hpos transportLabel coreOf rail p).map fun t =>
        (t.1, ((((finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.1.lookup t.1).bind
          (inputSegOf NT Dd transportLabel rail p)).getD (.run 0 0 false false .one)))).lookup off = _
    rw [lookup_map_fst_self (fun o => ((((finalKt X NT T Dd hpos transportLabel coreOf rail p).2.2.1.lookup o).bind
      (inputSegOf NT Dd transportLabel rail p)).getD (.run 0 0 false false .one))) _ hin, hko]
    simp only [Option.bind_some, inputSegOf, hr, hk, Option.getD_some]
  have hmem : sg ∈ c.segs :=
    List.mem_append_right _ (List.mem_map.mpr ⟨(off, sg), mem_of_lookup _ off sg hinp, rfl⟩)
  rw [hsg'] at hmem
  have hroot := root_cutReadsOf X NT T Dd hpos transportLabel coreOf rail listOne tsrc p TP (ss := ss) (rd := rd)
  refine ⟨runNode (c.runEntry (st, n)).1 (c.runEntry (st, n)).2.1 false false, c.termAddr .one, ?_, ?_⟩
  · rw [lookup_build_inputs, hinp, Option.map_some, hsg']
    rfl
  -- the word of the node of the run, against the word of the program
  rw [pw_build_runNode c hroot (c.mem_runKeys_of_run hmem)]
  have hQ : (Dd.raOf p s') < (Dd.prog p).length := raOf_lt_derivedDeco NT _ p s'
  have hrhs : portWordAt (eraseDecorated (compactProg c.build (Dd.prog p))) (Dd.raOf p s', false) =
      (decoWordAt (Dd.prog p) (Dd.raOf p s') true).map Prod.fst := by
    show (eraseDecorated (compactProg c.build (Dd.prog p))).word _ = _
    rw [← word_eraseDecorated, compactProg, DecoProgram.word_append _ _ hQ]
    rfl
  rw [hrhs, List.map_take, List.map_drop, map_fst_word_rootNode c hroot (fun _ => 1)]
  -- the values at the coordinates of the run carry the letters of the program
  obtain ⟨v, hv, hvals⟩ := vals_cutReadsOf X NT T Dd hpos transportLabel coreOf rail listOne tsrc p TP hseg hss hrd hC
    hE hF hRl hpr (fun _ => 1)
  have hstarts : ∀ e ∈ endsOf (fun _ => false) p, ∃ s ∈ endsOf (fun _ => false) p,
      CutStart NT Dd rail listOne tsrc p s ∧ Linked NT Dd rail listOne tsrc p e s := fun e he => by
    obtain ⟨s, hs, hstt, hl, -⟩ := hC.starts e he
    exact ⟨s, hs, hstt, hl⟩
  have hlet := letters_pathSol X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p hB
    hstarts hv
  have hlw : (decoWordAt (Dd.prog p) (Dd.raOf p s') true).length = n :=
    length_decoWordAt_owner X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p hB hvi hr hs'
  have hlw' : ((decoWordAt (Dd.prog p) (Dd.raOf p s') true).map Prod.fst).length = n := by
    rw [List.length_map, hlw]
  conv_lhs => rw [← hlw']
  refine drop_take_eq_of_getElem? _ _ st fun j hj => ?_
  rw [hlw'] at hj
  have hj' : j < (p.1.1.word s').length := hnw ▸ hj
  have hin' : CEnd.own (s', j) false ∈ endsOf rail p := (own_mem_endsOf_iff hvi hr hs' hj' false).mpr (hsrc j hj')
  have hc' : cutCoord rail p (.own (s', j) false) false = st + j := by
    rw [cutCoord_own_word hF.addrs hvi hr hs' hj' (hsrc j hj') false, retBefore_sub_of_railFree r hsrc j hj'.le]
  have hl := hlet _ (own_mem_endsOf_all hvi hr hs' hj' false)
  simp only [endLetter] at hl
  rw [List.getD_eq_getElem _ _ (by rw [hlw]; exact hj)] at hl
  rw [List.getElem?_map, ← hc', hvals _ hin', List.getElem?_map, List.getElem?_eq_getElem (by rw [hlw]; exact hj)]
  simp only [Option.map_some, hl]
  rfl

end InputPort

end CutGraph

end SymPlGH.Record.Direct
