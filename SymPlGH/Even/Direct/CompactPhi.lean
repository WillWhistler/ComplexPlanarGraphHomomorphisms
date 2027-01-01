module

public import SymPlGH.Even.Direct.CompactBase
public import SymPlGH.Even.Direct.PieceShape

/-!
# The addresses of the decorated replay in the compressed program

See Lemma 14.23: every stored word keeps a fixed address, and the pieces made at a cut get fresh
addresses.

The compilation over the decorated replay of a state reads its program at the addresses of the ribbons, of the recipe
words, of the pieces of the cuts of the circles, of the empty word and of the pieces at the representative starts.
A program of written recipe words (`CState`: a program and the address of every recipe word in it) is compiled the
same way (`compactProg1`, `compactDeco`), and `phiTable` pairs every such address of the decorated replay with the
address of the compiled program carrying the same decorated word; `phiOf` reads the pair (the identity off the table:
at the ribbons both programs extend the ribbon program). When the written recipe words read the words of the decorated
replay (`ChainsOK`), every pair of the table carries one decorated word (`phiTable_words`), and so `phiOf` keeps the
decorated word of every address read (`word_phiOf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

namespace KeyRuns

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-! ## The compiled program of the written recipe words -/

/-- **The written recipe words cut at the cuts of the circles** (Lemma 14.34). -/
def compactProg1 (C : CState) (cuts : List (ℕ × ℕ)) : DecoProgram :=
  (cutStarts 0 (tableAddr' C.2) C.1 cuts).1

/-- **The compressed decorated program** (Lemma 14.34): the written recipe words cut at the cuts of
the circles, compiled
as the decorated replay (the empty word and the cuts at the representative starts). -/
def compactDeco (p : MacroState) (C : CState) (cuts : List (ℕ × ℕ)) : DecoProgram :=
  compressDeco (fun _ => compactProg1 C cuts) wrapperAddr p

/-! ## The table of the addresses -/

/-- The pairs of the components of two lists of triples of addresses, triple by triple. -/
def triplePairs (ts ts' : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ) :=
  (ts.zip ts').flatMap fun c => [(c.1.1, c.2.1), (c.1.2.1, c.2.2.1), (c.1.2.2, c.2.2.2)]

/-- The pieces of the cuts of the circles in the decorated replay. -/
def derivedCutTriples (dd : MacroState → RecipeDatum) (p : MacroState) : List (ℕ × ℕ × ℕ) :=
  (cutStarts 0 (derivedRa dd p) (derivedChains p (dd p)).1 (dd p).cuts).2

/-- The pieces of the cuts of the circles in the compressed program. -/
def compactCutTriples (C : CState) (cuts : List (ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  (cutStarts 0 (tableAddr' C.2) C.1 cuts).2

/-- The pieces at the representative starts in the compiled decorated replay. -/
def derivedStartTriples (dd : MacroState → RecipeDatum) (p : MacroState) : List (ℕ × ℕ × ℕ) :=
  (cutStarts (derivedProg dd p).length (wrapperAddr p) (derivedProg dd p ++ [DecoNode.empty]) (labelStarts p)).2

/-- The pieces at the representative starts in the compressed program. -/
def compactStartTriples (p : MacroState) (C : CState) (cuts : List (ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  (cutStarts (compactProg1 C cuts).length (wrapperAddr p) (compactProg1 C cuts ++ [DecoNode.empty])
    (labelStarts p)).2

/-- **The table of the addresses** (Lemma 14.34): every recipe word, every piece of a cut of a
circle, the empty word and
every piece at a representative start of the decorated replay, paired with its address in the compressed program. -/
def phiTable (dd : MacroState → RecipeDatum) (p : MacroState) (C : CState) (cuts : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  ((recipeAddrs p).map fun w => (derivedRa dd p w, tableAddr' C.2 w)) ++
    triplePairs (derivedCutTriples dd p) (compactCutTriples C cuts) ++
    [((derivedProg dd p).length, (compactProg1 C cuts).length)] ++
    triplePairs (derivedStartTriples dd p) (compactStartTriples p C cuts)

/-- **The address map**: the paired address on the table, the address itself off the table. -/
def phiOf (T : List (ℕ × ℕ)) (a : ℕ) : ℕ := (T.lookup a).getD a

/-- An entry found by its key lies in the list of pairs (an address on a table is read at a pair of the table). -/
theorem lookup_mem {β : Type} {T : List (ℕ × β)} {a : ℕ} {b : β} (h : T.lookup a = some b) : (a, b) ∈ T := by
  induction T with
  | nil => simp at h
  | cons x T ih =>
      obtain ⟨k, v⟩ := x
      by_cases hk : a = k
      · subst hk
        simp only [List.lookup_cons_self, Option.some.injEq] at h
        subst h
        exact List.mem_cons_self
      · have hb : (a == k) = false := by simpa using hk
        simp only [List.lookup_cons, hb] at h
        exact List.mem_cons_of_mem _ (ih h)

/-- An address with a pair on a table is found on it. -/
theorem lookup_ne_none {T : List (ℕ × ℕ)} {a b : ℕ} (h : (a, b) ∈ T) : T.lookup a ≠ none := by
  induction T with
  | nil => simp at h
  | cons x T ih =>
      obtain ⟨k, v⟩ := x
      by_cases hk : a = k
      · subst hk
        simp
      · have hb : (a == k) = false := by simpa using hk
        simp only [List.lookup_cons, hb]
        rcases List.mem_cons.mp h with e | h
        · exact absurd (Prod.mk.inj e).1 hk
        · exact ih h

/-! ## The pieces of the cuts -/

/-- Two lists of pieces of one list of cuts, triple by triple. -/
theorem forall₂_zip_cuts {α : Type} {R R' : α → ℕ × ℕ × ℕ → Prop} :
    ∀ {cs : List α} {ts ts' : List (ℕ × ℕ × ℕ)}, List.Forall₂ R cs ts → List.Forall₂ R' cs ts' →
      ∀ c ∈ ts.zip ts', ∃ s ∈ cs, R s c.1 ∧ R' s c.2
  | _, _, _, List.Forall₂.nil, List.Forall₂.nil, c, hc => by simp at hc
  | _, _, _, List.Forall₂.cons h t, List.Forall₂.cons h' t', c, hc => by
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ⟨_, List.mem_cons_self, h, h'⟩
      · obtain ⟨s, hs, r, r'⟩ := forall₂_zip_cuts t t' c hc
        exact ⟨s, List.mem_cons_of_mem _ hs, r, r'⟩

/-- **Two cut programs of one word carry one word at their paired pieces**: the pieces of every cut, in programs whose
cut words agree, read the same prefix, letter and suffix. -/
theorem triplePairs_words {ps qs ps' qs' : DecoProgram} {addr addr' : ℕ → ℕ} {cs : List StrandStart}
    {ts ts' : List (ℕ × ℕ × ℕ)} (h : List.Forall₂ (CutPieces ps qs addr) cs ts)
    (h' : List.Forall₂ (CutPieces ps' qs' addr') cs ts') (hw : ∀ s ∈ cs, ps'.word (addr' s.1) = ps.word (addr s.1)) :
    ∀ e ∈ triplePairs ts ts', e.1 < qs.length ∧ e.2 < qs'.length ∧ qs'.word e.2 = qs.word e.1 := by
  intro e he
  obtain ⟨c, hc, he⟩ := List.mem_flatMap.mp he
  obtain ⟨s, hs, ⟨l1, l2, l3, w1, w2, w3⟩, ⟨l1', l2', l3', w1', w2', w3'⟩⟩ := forall₂_zip_cuts h h' c hc
  have e := hw s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact ⟨l1, l1', by rw [w1', w1, e]⟩
  · exact ⟨l2, l2', by rw [w2', w2, e]⟩
  · exact ⟨l3, l3', by rw [w3', w3, e]⟩

/-! ## The words of the table -/

section Words

variable (dd : MacroState → RecipeDatum) (p : MacroState)

/-- The derived program extends the derived chains. -/
theorem ext_derivedProg : Ext (derivedChains p (dd p)).1 (derivedProg dd p) :=
  (DecoProgram.cutStarts_ge 0 (derivedRa dd p) (dd p).cuts (derivedChains p (dd p)).1).1

/-- The first compression step extends the program. -/
theorem ext_compactProg1 (C : CState) (cuts : List (ℕ × ℕ)) : Ext C.1 (compactProg1 C cuts) :=
  (DecoProgram.cutStarts_ge 0 (tableAddr' C.2) cuts C.1).1

/-- The compressed decorated program extends the program followed by an empty node. -/
theorem ext_compressDeco (progOf : MacroState → DecoProgram) (addrOf : MacroState → ℕ → ℕ) :
    Ext (progOf p ++ [DecoNode.empty]) (compressDeco progOf addrOf p) :=
  (DecoProgram.cutStarts_ge (progOf p).length (addrOf p) (labelStarts p) (progOf p ++ [DecoNode.empty])).1

/-- Appending an empty node extends the program. -/
theorem ext_append_empty (ps : DecoProgram) : Ext ps (ps ++ [DecoNode.empty]) := ⟨[DecoNode.empty], rfl⟩

variable {dd p}

/-- **Every pair of the table carries one decorated word** (Lemma 14.34): when the written recipe
words read the words of
the decorated replay, the compressed program reads at the image of every address of the table the decorated word of
the compiled decorated replay there. -/
theorem phiTable_words {C : CState} (cuts : List (ℕ × ℕ)) (hcutsEq : cuts = (dd p).cuts)
    (h : ChainsOK p (derivedWord dd p) (recipeAddrs p) C) (hcuts : ∀ s ∈ cuts, s.1 ∈ recipeAddrs p) :
    ∀ e ∈ phiTable dd p C cuts,
      (compactDeco p C cuts).word e.2 = (compressDeco (derivedProg dd) wrapperAddr p).word e.1 := by
  subst hcutsEq
  obtain ⟨eC, hkeys, hroots⟩ := h
  have inv := chainsInv_derived p (dd p)
  have hR0 := zero_lt_ribbonProgram p
  have hRw := word_ribbonProgram_zero p
  -- the extensions
  have eDP := ext_derivedProg dd p
  have eP1 := ext_compactProg1 C (dd p).cuts
  have eDd := (ext_append_empty (derivedProg dd p)).trans (ext_compressDeco p (derivedProg dd) wrapperAddr)
  have ePc : Ext (compactProg1 C (dd p).cuts ++ [DecoNode.empty]) (compactDeco p C (dd p).cuts) :=
    ext_compressDeco p (fun _ => compactProg1 C (dd p).cuts) wrapperAddr
  have eDd' : Ext (derivedProg dd p ++ [DecoNode.empty]) (compressDeco (derivedProg dd) wrapperAddr p) :=
    ext_compressDeco p (derivedProg dd) wrapperAddr
  have hra : ∀ w, derivedRa dd p w < (derivedChains p (dd p)).1.length := fun w => inv.lt w
  have lDP := eDP.length
  have lP1 := eP1.length
  have lDd := eDd.length
  have lPc := ePc.length
  have lDC := inv.ext.length
  have lC := eC.length
  -- the recipe words
  have hnd : (C.2.map Prod.fst).Nodup := by rw [hkeys]; exact List.nodup_dedup _
  have hroot : ∀ w ∈ recipeAddrs p,
      tableAddr' C.2 w < C.1.length ∧ C.1.word (tableAddr' C.2 w) = derivedWord dd p w := by
    intro w hw
    rw [← hkeys] at hw
    obtain ⟨⟨u, a⟩, hm, rfl⟩ := List.mem_map.mp hw
    have hlook : tableAddr' C.2 u = a := by
      unfold tableAddr' CompileProg.tableAddr
      rw [lookup_of_mem_keys_nodup hm hnd]
      rfl
    rw [hlook]
    exact hroots (u, a) hm
  -- the cut programs
  have hzDC : (derivedChains p (dd p)).1.word 0 = [] := by rw [inv.ext.word hR0, hRw]
  have hzC : C.1.word 0 = [] := by rw [eC.word hR0, hRw]
  obtain ⟨-, fD⟩ := cutStarts_spec 0 (derivedRa dd p) (dd p).cuts (derivedChains p (dd p)).1 (by omega) hzDC
    fun s _ => inv.lt s.1
  obtain ⟨-, fC⟩ := cutStarts_spec 0 (tableAddr' C.2) (dd p).cuts C.1 (by omega) hzC
    fun s hs => (hroot s.1 (hcuts s hs)).1
  -- the start programs
  have hstD : ∀ s ∈ labelStarts p, wrapperAddr p s.1 < (derivedProg dd p).length := fun s _ => by
    have := wrapperAddr_lt p s.1; omega
  have hstC : ∀ s ∈ labelStarts p, wrapperAddr p s.1 < (compactProg1 C (dd p).cuts).length := fun s _ => by
    have := wrapperAddr_lt p s.1; omega
  obtain ⟨-, sD⟩ := compressDeco_spec (derivedProg dd) wrapperAddr p hstD
  obtain ⟨-, sC⟩ := compressDeco_spec (fun _ => compactProg1 C (dd p).cuts) wrapperAddr p hstC
  intro e he
  simp only [phiTable, List.mem_append, List.mem_map, List.mem_singleton] at he
  rcases he with ((⟨w, hw, rfl⟩ | he) | rfl) | he
  · -- a recipe word
    obtain ⟨lw, ww⟩ := hroot w hw
    show (compactDeco p C (dd p).cuts).word (tableAddr' C.2 w) =
      (compressDeco (derivedProg dd) wrapperAddr p).word (derivedRa dd p w)
    have hw' := hra w
    have l1 : tableAddr' C.2 w < (compactProg1 C (dd p).cuts ++ [DecoNode.empty]).length := by
      simp only [List.length_append, List.length_singleton]; omega
    have l2 : derivedRa dd p w < (derivedProg dd p ++ [DecoNode.empty]).length := by
      simp only [List.length_append, List.length_singleton]; omega
    rw [ePc.word l1, eDd'.word l2, (ext_append_empty _).word (by omega), (ext_append_empty _).word (by omega),
      eP1.word lw, eDP.word hw', ww]
    rfl
  · -- a piece of a cut
    obtain ⟨l1, l2, wd⟩ := triplePairs_words fD fC (fun s hs => by rw [(hroot s.1 (hcuts s hs)).2]; rfl) e he
    have l1 : e.1 < (derivedProg dd p).length := l1
    have l2 : e.2 < (compactProg1 C (dd p).cuts).length := l2
    rw [ePc.word (by simp only [List.length_append, List.length_singleton]; omega),
      eDd'.word (by simp only [List.length_append, List.length_singleton]; omega),
      (ext_append_empty _).word l2, (ext_append_empty _).word l1]
    exact wd
  · -- the empty word
    show (compactDeco p C (dd p).cuts).word (compactProg1 C (dd p).cuts).length =
      (compressDeco (derivedProg dd) wrapperAddr p).word (derivedProg dd p).length
    rw [ePc.word (by simp), eDd'.word (by simp)]
    exact (decoEmpty_word (fun _ => compactProg1 C (dd p).cuts) p).trans (decoEmpty_word (derivedProg dd) p).symm
  · -- a piece at a representative start
    have hw : ∀ s ∈ labelStarts p, (compactProg1 C (dd p).cuts ++ [DecoNode.empty]).word (wrapperAddr p s.1) =
        (derivedProg dd p ++ [DecoNode.empty]).word (wrapperAddr p s.1) := by
      intro s _
      have lr := wrapperAddr_lt p s.1
      rw [(ext_append_empty _).word (by omega), (ext_append_empty _).word (by omega), eP1.word (by omega),
        eDP.word (by omega), eC.word lr, inv.ext.word lr]
    obtain ⟨-, -, wd⟩ := triplePairs_words sD sC hw e he
    exact wd

end Words

end KeyRuns

end SymPlGH.Record.Direct
