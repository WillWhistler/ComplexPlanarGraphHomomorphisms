module

public import SymPlGH.Even.Direct.Core.CoreRayEval

/-!
# The message automaton at one shore

Lemma 14.22: a root tree
has one shore, and its message passes only the wraps of that shore. The family of messages of a shore is closed under
the wraps of its own strand, so its ray table is a table automaton for the trees of that shore only. The statements of
`RayTabs.Simulates` and `RayTabs.TreeRays` are read at one shore (`RayTabs.SimulatesAt`, `RayTabs.TreeRaysAt`), and the
symbol of a tree of that shore stands for the ray of its message (`RayTabs.chain_rayAt`, `RayTabs.grafts_rayAt`), so the
vacuum chosen on the symbols is the vacuum chosen by the range test (`RayTabs.chooseSym_eqAt`,
`RayTabs.chooseSym_eq_chooseVacuumAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CoreProg

open SymPlGH SymPlGH.NativeOwner
open SymPlGH.Record SymPlGH.Record.Direct

namespace RayTabs

variable (A : RayTabs)

section Sem

variable {R : Type} (old : ℕ → Prop) (sem : ℕ → R) (s : Bool)

/-- **The tables follow the steps at the shore `s`**: on the symbols below `n` the tables of the letters of the labels
`old` at the shore, the COPY table and the counit table give the symbols of the steps, and the symbols stay below
`n`. -/
structure SimulatesAt (wrapR : Bool → Letter → R → R) (copyR : R → R → R) (counitR : R → R) : Prop where
  valid : (A.wrap s).Valid
  nWrap : (A.wrap s).n = A.n
  wrap : ∀ a i, old a.1 → i < A.n → sem ((A.wrap s).wrapFun a i) = wrapR s a (sem i)
  copyLt : ∀ i j, i < A.n → j < A.n → A.copy i j < A.n
  copy : ∀ i j, i < A.n → j < A.n → sem (A.copy i j) = copyR (sem i) (sem j)
  counitLt : ∀ i, i < A.n → A.counit i < A.n
  counit : ∀ i, i < A.n → sem (A.counit i) = counitR (sem i)
  emptyLt : A.emptyS < A.n
  leafLt : ∀ dec w, A.leafSym s dec w < A.n

variable {old sem s}
variable {wrapR : Bool → Letter → R → R} {copyR : R → R → R} {counitR : R → R}

/-- A simulating automaton at a shore maps old words to valid states and agrees with the semantic
map. -/
theorem wordMap_semAt (h : A.SimulatesAt old sem s wrapR copyR counitR) :
    ∀ (Y : Word), (∀ a ∈ Y, old a.1) → ∀ (i : ℕ), i < A.n →
      (A.wrap s).wordMap Y i < A.n ∧ sem ((A.wrap s).wordMap Y i) = wordR wrapR s Y (sem i)
  | [], _, i, hi => ⟨hi, rfl⟩
  | a :: Y, hY, i, hi => by
      obtain ⟨h1, h2⟩ := wordMap_semAt h Y (fun b hb => hY b (List.mem_cons_of_mem _ hb)) i hi
      have hn := h.nWrap
      have e : (A.wrap s).wordMap (a :: Y) i = (A.wrap s).wrapFun a ((A.wrap s).wordMap Y i) := rfl
      rw [e]
      refine ⟨?_, ?_⟩
      · have := (A.wrap s).wrapFun_lt h.valid a (j := (A.wrap s).wordMap Y i) (by rw [hn]; exact h1)
        rw [hn] at this
        exact this
      · rw [h.wrap a _ (hY a List.mem_cons_self) h1, h2]
        rfl

/-- The tables of a node of the word program act by its word and by the dual word, at the shore `s`. -/
theorem tabs_semAt (h : A.SimulatesAt old sem s wrapR copyR counitR) (ws : WordProgram) (e : ℕ)
    (hold : ∀ a ∈ ws.word e, old a.1) (i : ℕ) (hi : i < A.n) :
    tabApply (((A.wrap s).wordTabs ws).getD e (A.wrap s).idTabs).1 i < A.n ∧
      sem (tabApply (((A.wrap s).wordTabs ws).getD e (A.wrap s).idTabs).1 i) = wordR wrapR s (ws.word e) (sem i) ∧
      tabApply (((A.wrap s).wordTabs ws).getD e (A.wrap s).idTabs).2 i < A.n ∧
      sem (tabApply (((A.wrap s).wordTabs ws).getD e (A.wrap s).idTabs).2 i) =
        wordR wrapR s (WordNode.dualWord (ws.word e)) (sem i) := by
  have hn := h.nWrap
  have hi' : i < (A.wrap s).n := by rw [hn]; exact hi
  rw [(A.wrap s).wordTabs_eq h.valid, (A.wrap s).getD_tabs]
  simp only [WrapData.tabsOf]
  rw [(A.wrap s).tabOf_apply hi', (A.wrap s).tabOf_apply hi']
  obtain ⟨a1, a2⟩ := A.wordMap_semAt h (ws.word e) hold i hi
  obtain ⟨b1, b2⟩ := A.wordMap_semAt h (WordNode.dualWord (ws.word e)) (old_dualWord hold) i hi
  exact ⟨a1, a2, b1, b2⟩

end Sem

section Tree

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The rays of the messages of the trees of the shore `s` follow the steps** (Lemma 14.22): the statements of
`TreeRays` read at the shore `s`, the leaves on input words of old letters. -/
structure TreeRaysAt (A : RayTabs) (s : Bool) {R : Type} (sem : ℕ → R) (wrapR : Bool → Letter → R → R)
    (copyR : R → R → R) (counitR : R → R)
    (ray : Matrix (Fin T.q × Fin T.q × Fin T.q) (Fin T.q × Fin T.q × Fin T.q) K → R)
    (rangeR : Bool → ℕ → R → Bool) (word : ℕ → Word) (test : RootTree → ℕ → Bool) : Prop where
  strip : ∀ Y G, (∀ a ∈ Y, a.1 ∈ T.oldLetters) → ray (T.stripGram s Y G) = wordR wrapR s Y (ray G)
  copy : ∀ G₁ G₂, ray (gramCopy G₁ G₂) = copyR (ray G₁) (ray G₂)
  leaf : ∀ dec input, dec ∈ T.decoders s → (∀ a ∈ word input, a.1 ∈ T.oldLetters) →
    ray (T.chainGram s word dec input []) = sem (A.leafSym s dec (word input))
  empty : ray (T.graftsGram s word []) = sem A.emptyS
  test : ∀ t, t.shore = s → ∀ ω, test t ω = rangeR s ω (counitR (ray (T.graftsGram s word t.grafts)))
  range : ∀ ω i, ω ∈ T.vacua s → i < A.n → A.range s ω i = rangeR s ω (sem i)

variable {T} {s : Bool} {R : Type} {sem : ℕ → R} {wrapR : Bool → Letter → R → R} {copyR : R → R → R}
  {counitR : R → R} {ray : Matrix (Fin T.q × Fin T.q × Fin T.q) (Fin T.q × Fin T.q × Fin T.q) K → R}
  {rangeR : Bool → ℕ → R → Bool} {ws : WordProgram} {addr : ℕ → ℕ} {test : RootTree → ℕ → Bool}

/-- **The symbol of a chain of the shore `s` stands for the ray of its message.** -/
theorem chain_rayAt (hs : A.SimulatesAt (· ∈ T.oldLetters) sem s wrapR copyR counitR)
    (h : TreeRaysAt T A s sem wrapR copyR counitR ray rangeR (fun e => ws.word (addr e)) test)
    {dec : ℕ} (hdec : dec ∈ T.decoders s) (input : ℕ) (hin : ∀ a ∈ ws.word (addr input), a.1 ∈ T.oldLetters) :
    ∀ links : List StripLink, (∀ l ∈ links, ∀ a ∈ ws.word (addr l.1), a.1 ∈ T.oldLetters) →
      A.chainFrom s ((A.wrap s).wordTabs ws) addr (A.leafSym s dec (ws.word (addr input))) links < A.n ∧
        sem (A.chainFrom s ((A.wrap s).wordTabs ws) addr (A.leafSym s dec (ws.word (addr input))) links) =
          ray (T.chainGram s (fun e => ws.word (addr e)) dec input links)
  | [], _ => ⟨hs.leafLt _ _, (h.leaf dec input hdec hin).symm⟩
  | l :: rest, hold => by
      obtain ⟨ih1, ih2⟩ := chain_rayAt hs h hdec input hin rest fun l' hl' => hold l' (List.mem_cons_of_mem _ hl')
      have hl := hold l List.mem_cons_self
      obtain ⟨a1, a2, b1, b2⟩ := A.tabs_semAt hs ws (addr l.1) hl _ ih1
      have e : T.chainGram s (fun e => ws.word (addr e)) dec input (l :: rest) =
          T.stripGram s (TreeAddrs.stripPart (fun e => ws.word (addr e)) l)
            (T.chainGram s (fun e => ws.word (addr e)) dec input rest) := rfl
      have e' : A.chainFrom s ((A.wrap s).wordTabs ws) addr (A.leafSym s dec (ws.word (addr input))) (l :: rest) =
          tabApply (A.stripTab s ((A.wrap s).wordTabs ws) addr l.1 l.2.2.2)
            (A.chainFrom s ((A.wrap s).wordTabs ws) addr (A.leafSym s dec (ws.word (addr input))) rest) := rfl
      rw [e, e']
      unfold stripTab TreeAddrs.stripPart
      cases l.2.2.2
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨b1, ?_⟩
        rw [h.strip _ _ (old_dualWord hl), ← ih2, b2]
      · simp only [↓reduceIte]
        refine ⟨a1, ?_⟩
        rw [h.strip _ _ hl, ← ih2, a2]

/-- **The symbol of the grafts of the shore `s` stands for the ray of their message.** -/
theorem grafts_rayAt (hs : A.SimulatesAt (· ∈ T.oldLetters) sem s wrapR copyR counitR)
    (h : TreeRaysAt T A s sem wrapR copyR counitR ray rangeR (fun e => ws.word (addr e)) test) :
    ∀ gs : List GraftedDecoder, (∀ g ∈ gs, g.decoder ∈ T.decoders s ∧
        (∀ a ∈ ws.word (addr g.input), a.1 ∈ T.oldLetters) ∧
        ∀ l ∈ g.links, ∀ a ∈ ws.word (addr l.1), a.1 ∈ T.oldLetters) →
      A.graftsSym s ws ((A.wrap s).wordTabs ws) addr gs < A.n ∧
        sem (A.graftsSym s ws ((A.wrap s).wordTabs ws) addr gs) =
          ray (T.graftsGram s (fun e => ws.word (addr e)) gs)
  | [], _ => ⟨hs.emptyLt, h.empty.symm⟩
  | g :: gs, hg => by
      obtain ⟨ih1, ih2⟩ := grafts_rayAt hs h gs fun g' hg' => hg g' (List.mem_cons_of_mem _ hg')
      obtain ⟨hdec, hin, hold⟩ := hg g List.mem_cons_self
      obtain ⟨c1, c2⟩ := A.chain_rayAt hs h hdec g.input hin g.links hold
      have e : T.graftsGram s (fun e => ws.word (addr e)) (g :: gs) =
          gramCopy (T.chainGram s (fun e => ws.word (addr e)) g.decoder g.input g.links)
            (T.graftsGram s (fun e => ws.word (addr e)) gs) := rfl
      have e' : A.graftsSym s ws ((A.wrap s).wordTabs ws) addr (g :: gs) =
          A.copy (A.chainSym s ws ((A.wrap s).wordTabs ws) addr g)
            (A.graftsSym s ws ((A.wrap s).wordTabs ws) addr gs) := rfl
      have e'' : A.chainSym s ws ((A.wrap s).wordTabs ws) addr g =
          A.chainFrom s ((A.wrap s).wordTabs ws) addr (A.leafSym s g.decoder (ws.word (addr g.input))) g.links := rfl
      rw [e', e'', e]
      exact ⟨hs.copyLt _ _ c1 ih1, by rw [hs.copy _ _ c1 ih1, c2, ih2, h.copy]⟩

/-- **The vacuum chosen on the symbols for a tree of the shore `s` is the first vacuum passing the test.** -/
theorem chooseSym_eqAt (hs : A.SimulatesAt (· ∈ T.oldLetters) sem s wrapR copyR counitR)
    (h : TreeRaysAt T A s sem wrapR copyR counitR ray rangeR (fun e => ws.word (addr e)) test) {t : RootTree}
    (ht : t.shore = s) (good : t.Good T (fun e => ws.word (addr e))) :
    A.chooseSym (T.vacua t.shore) ws addr t = (T.vacua t.shore).find? fun ω => test t ω := by
  subst ht
  have hg : ∀ g ∈ t.grafts, g.decoder ∈ T.decoders t.shore ∧
      (∀ a ∈ ws.word (addr g.input), a.1 ∈ T.oldLetters) ∧
      ∀ l ∈ g.links, ∀ a ∈ ws.word (addr l.1), a.1 ∈ T.oldLetters :=
    fun g hg => ⟨good.decoders g hg, good.inputsOld g hg, fun l hl => ((good.chains g hg).2 l hl).2.1⟩
  obtain ⟨g1, g2⟩ := A.grafts_rayAt hs h t.grafts hg
  unfold chooseSym
  apply find?_congr_mem
  intro ω hω
  rw [h.test t rfl ω]
  unfold rootSym
  rw [h.range _ _ hω (hs.counitLt _ g1), hs.counit _ g1, g2]

/-- **The vacuum chosen on the symbols for a tree of the shore `s` is the vacuum chosen by the range test on the Gram
matrix of the tree** (Lemma 14.22). -/
theorem chooseSym_eq_chooseVacuumAt [DecidableEq K] {X : T.FoldedExtraction} (I : ∀ b, T.IslandCompletion X b)
    (hs : A.SimulatesAt (· ∈ T.oldLetters) sem s wrapR copyR counitR)
    (h : TreeRaysAt T A s sem wrapR copyR counitR ray rangeR (fun e => ws.word (addr e))
      (fun t ω => t.rangeTest (I t.shore) (fun e => ws.word (addr e)) ω))
    {t : RootTree} (ht : t.shore = s) (good : t.Good T (fun e => ws.word (addr e))) :
    A.chooseSym (T.vacua t.shore) ws addr t = t.chooseVacuum (I t.shore) (fun e => ws.word (addr e)) :=
  A.chooseSym_eqAt hs h ht good

end Tree

end RayTabs

end SymPlGH.Record.Direct.CoreProg
