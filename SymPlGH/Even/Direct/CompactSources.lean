module

public import SymPlGH.Even.Direct.CompactBase

/-!
# The sources of the compressed decorated program

Lemma 14.23 (the strings are stored by reference: an owner recipe has empty source
and target equal to the concatenation of its ordered port words, and the two ends of each ribbon are oppositely
oriented; an order reversal independent of dualization stores four addresses per node, indexed by order and pointwise
duality).

The keys of the recipe words are read off two sources (`KeySLP`): the port places of the nodes and the copies of the
first letters of strands meeting no port, each also pointwise in the other orientation. The compressed program writes
them by sharing:

* the program followed by its pointwise-flipped copy (`withFlip`): every node again, letters in the other orientation,
  so the copy of a node reads its word pointwise dualized (`word_withFlip_copy`);
* the port words of a list of ports (`portCat`): the words of their ribbons, a port at its `true` end in reversed dual
  order (`portCat_spec`); over the flipped copy they read the port words pointwise dualized;
* fresh letters written one by one with a chain of concatenations (`pushLetters`, `pushLetters_spec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

namespace KeyRuns

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-! ## The pointwise-flipped copy -/

/-- A node of the flipped copy after `L` nodes: a letter in the other orientation, every reference shifted by `L`. -/
def flipNode (L : ℕ) : DecoNode → DecoNode
  | .empty => .empty
  | .letter t => .letter (dualLabelled t)
  | .cat l r => .cat (L + l) (L + r)
  | .dual x => .dual (L + x)
  | .deco h x => .deco h (L + x)

/-- **A program followed by its pointwise-flipped copy.** -/
def withFlip (ps : DecoProgram) : DecoProgram := ps ++ ps.map (flipNode ps.length)

/-- Adding flipped nodes doubles the length. -/
theorem length_withFlip (ps : DecoProgram) : (withFlip ps).length = 2 * ps.length := by
  simp [withFlip]; omega

/-- Adding flipped nodes extends the program. -/
theorem ext_withFlip (ps : DecoProgram) : Ext ps (withFlip ps) := ⟨_, rfl⟩

/-- Dualizing a decorated letter twice gives it back. -/
alias dual_dual_letter := SymPlGH.Evaluation.Odd.Record.decoLetter_dual_dual

/-- **The flipped copy of a node reads its word pointwise dualized.** -/
theorem word_withFlip_copy (ps : DecoProgram) :
    ∀ i, i < ps.length → (withFlip ps).word (ps.length + i) = (ps.word i).map DecoLetter.dual := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi
  have hnode : (withFlip ps).node (ps.length + i) = flipNode ps.length (ps.node i) := by
    unfold withFlip DecoProgram.node
    rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left,
      List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getD_eq_getElem _ _ hi]
  rw [DecoProgram.word_eq_node, hnode, DecoProgram.word_eq_node ps i]
  have rd : ∀ j, (if ps.length + j < ps.length + i then (withFlip ps).word (ps.length + j) else []) =
      (if j < i then ps.word j else []).map DecoLetter.dual := by
    intro j
    by_cases hj : j < i
    · simp only [hj, ↓reduceIte, show ps.length + j < ps.length + i by omega]
      exact ih j hj (by omega)
    · simp only [hj, ↓reduceIte, show ¬ ps.length + j < ps.length + i by omega, List.map_nil]
  cases hn : ps.node i with
  | empty => simp [flipNode, DecoNode.read]
  | letter t => simp [flipNode, DecoNode.read, DecoLetter.dual, dualLabelled]
  | cat l r =>
      simp only [flipNode, DecoNode.read]
      rw [rd l, rd r, List.map_append]
  | dual x =>
      simp only [flipNode, DecoNode.read]
      rw [rd x]
      simp [List.map_reverse, Function.comp_def, dual_dual_letter]
  | deco h x =>
      simp only [flipNode, DecoNode.read]
      rw [rd x, List.map_map, List.map_map]
      rfl

/-! ## Port words -/

/-- **The port word of a list of ports**: the words of their ribbons in order, read at the wrappers `wa`, a port at its
`true` end in reversed dual order; `z` is the empty word. -/
def portCat (wa : ℕ → ℕ) (z : ℕ) : DecoProgram → List (ℕ × Bool) → DecoProgram × ℕ
  | ps, [] => (ps, z)
  | ps, q :: qs =>
      let a : DecoProgram × ℕ := if q.2 then DecoProgram.push ps (.dual (wa q.1)) else (ps, wa q.1)
      let b := portCat wa z a.1 qs
      DecoProgram.push b.1 (.cat a.2 b.2)

/-- **The port word of a list of ports** extends the program, lies in it, and reads the words of its ports in order, a
port at its `true` end in reversed dual order. -/
theorem portCat_spec (wa : ℕ → ℕ) (z : ℕ) : ∀ (qs : List (ℕ × Bool)) (ps : DecoProgram),
    z < ps.length → ps.word z = [] → (∀ q ∈ qs, wa q.1 < ps.length) →
    Ext ps (portCat wa z ps qs).1 ∧ (portCat wa z ps qs).2 < (portCat wa z ps qs).1.length ∧
      (portCat wa z ps qs).1.word (portCat wa z ps qs).2 = (qs.map fun q => decoWordAt ps (wa q.1) (!q.2)).flatten
  | [], ps, hz, hzw, _ => ⟨Ext.refl ps, hz, by simpa [portCat] using hzw⟩
  | q :: qs, ps, hz, hzw, hq => by
      set a : DecoProgram × ℕ := if q.2 then DecoProgram.push ps (.dual (wa q.1)) else (ps, wa q.1) with ha
      have hqa := hq q List.mem_cons_self
      have ea : Ext ps a.1 := by
        rw [ha]
        split
        · exact ext_push _ _
        · exact Ext.refl ps
      have la : a.2 < a.1.length := by
        rw [ha]
        split
        · exact lt_push _ _
        · exact hqa
      have wa' : a.1.word a.2 = decoWordAt ps (wa q.1) (!q.2) := by
        rw [ha]
        unfold decoWordAt
        cases q.2 with
        | true => simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]; rw [DecoProgram.word_push_last]; rfl
        | false => simp
      have hl := ea.length
      obtain ⟨eb, lb, wb⟩ := portCat_spec wa z qs a.1 (by omega) (by rw [ea.word hz, hzw])
        fun q' hq' => by have := hq q' (List.mem_cons_of_mem _ hq'); omega
      have hlb := eb.length
      refine ⟨(ea.trans eb).trans (ext_push _ _), lt_push _ _, ?_⟩
      show (DecoProgram.push (portCat wa z a.1 qs).1 (.cat a.2 (portCat wa z a.1 qs).2)).1.word
          (DecoProgram.push (portCat wa z a.1 qs).1 (.cat a.2 (portCat wa z a.1 qs).2)).2 = _
      rw [DecoProgram.word_push_last]
      simp only [DecoNode.read, List.map_cons, List.flatten_cons]
      rw [eb.word la, wa', wb]
      congr 1
      congr 1
      refine List.map_congr_left fun q' hq' => ?_
      have := hq q' (List.mem_cons_of_mem _ hq')
      unfold decoWordAt
      rw [ea.word this]

/-! ## Fresh letters -/

/-- **Letters written one by one**, each appended to the letters before it by a concatenation, from the empty word
`z`. -/
def pushLetters (ps : DecoProgram) (z : ℕ) (ls : List (Letter × StrandStart)) : DecoProgram × ℕ :=
  ls.foldl (fun st t => let x := DecoProgram.push st.1 (.letter t); DecoProgram.push x.1 (.cat st.2 x.2)) (ps, z)

/-- **Letters written one by one** extend the program and read the letters in order. -/
theorem pushLetters_spec : ∀ (ls : List (Letter × StrandStart)) (ps : DecoProgram) (z : ℕ),
    z < ps.length → Ext ps (pushLetters ps z ls).1 ∧ (pushLetters ps z ls).2 < (pushLetters ps z ls).1.length ∧
      (pushLetters ps z ls).1.word (pushLetters ps z ls).2 =
        ps.word z ++ ls.map fun t => ((t.1, t.2, []) : DecoLetter)
  | [], ps, z, hz => ⟨Ext.refl ps, hz, by simp [pushLetters]⟩
  | t :: ls, ps, z, hz => by
      have e1 := ext_push ps (.letter t)
      have e2 := ext_push (DecoProgram.push ps (.letter t)).1 (.cat z (DecoProgram.push ps (.letter t)).2)
      have l1 := e1.length
      have l2 := e2.length
      have hlt : (DecoProgram.push (DecoProgram.push ps (.letter t)).1
          (.cat z (DecoProgram.push ps (.letter t)).2)).2 <
            (DecoProgram.push (DecoProgram.push ps (.letter t)).1
              (.cat z (DecoProgram.push ps (.letter t)).2)).1.length := lt_push _ _
      obtain ⟨e3, l3, w3⟩ := pushLetters_spec ls (DecoProgram.push (DecoProgram.push ps (.letter t)).1
        (.cat z (DecoProgram.push ps (.letter t)).2)).1 (DecoProgram.push (DecoProgram.push ps (.letter t)).1
          (.cat z (DecoProgram.push ps (.letter t)).2)).2 hlt
      have hcons : pushLetters ps z (t :: ls) = pushLetters (DecoProgram.push (DecoProgram.push ps (.letter t)).1
          (.cat z (DecoProgram.push ps (.letter t)).2)).1 (DecoProgram.push (DecoProgram.push ps (.letter t)).1
            (.cat z (DecoProgram.push ps (.letter t)).2)).2 ls := rfl
      rw [hcons]
      refine ⟨(e1.trans e2).trans e3, l3, ?_⟩
      rw [w3, DecoProgram.word_push_last]
      simp only [DecoNode.read, List.map_cons]
      have hz1 : z < (DecoProgram.push ps (.letter t)).1.length := by omega
      rw [e1.word hz, DecoProgram.word_push_last]
      simp [DecoNode.read]

end KeyRuns

end SymPlGH.Record.Direct
