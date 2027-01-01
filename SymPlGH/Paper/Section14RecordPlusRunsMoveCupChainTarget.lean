module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveCupTrace
public import SymPlGH.Paper.Section14RecordPlusRunsEntranceStrands
public import SymPlGH.Paper.Section14RecordPlusRunsCompRight

/-!
# The target of a chain of placed cups, traced (Lemma 14.39(d))

Each cup of a chain is placed just after the first strings placed before it (`cupChain`), so the target of the chain,
traced back to the original expression (`PlusCatalogue.traceR`), is the target of the original expression with, at
the cut, the first letters of the cups in the order of their placing and then their second letters, the same letters,
in the reverse order (`traceR_runTgt_chain`). The first letters of the cups are listed by `PlusCatalogue.cupFwdR`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner

namespace PlusCatalogue

variable {P : PlusData} (Cat : PlusCatalogue P) (ws W : WordProgram)

/-- **The first letters of the cups of a chain** (the chain listed last placed first), in the order of their
placing. -/
def cupFwdR (x : CExpr P.R.signature) : List CupData → List (ℕ × ℕ)
  | [] => []
  | s :: ts => cupFwdR x ts ++ (List.range (portWordAt W s.2.1).length).map
      fun i => (leafCount (Cat.cupChainR ws x ts) + leafCount (Cat.idPorts ws s.1), i)

variable {Cat ws W}

theorem cupLetters_traced (E : CExpr P.R.signature) (s : CupData) :
    (Cat.cupLetters ws W E s).map (fun vb => (Sum.inr vb.1 : (ℕ × ℕ) ⊕ (ℕ × ℕ))) =
      ((List.range (portWordAt W s.2.1).length).map fun i => (leafCount E + leafCount (Cat.idPorts ws s.1), i)).map
          Sum.inr ++
        ((List.range (portWordAt W s.2.1).length).map
          fun i => (leafCount E + leafCount (Cat.idPorts ws s.1), i)).reverse.map Sum.inr := by
  unfold cupLetters lettersAt
  simp [List.map_reverse, Function.comp_def]

/-- **The target of a chain of placed cups, traced**: the target of the original expression, with the first letters
of the cups and then the same letters in the reverse order at the cut `A`. -/
theorem traceR_runTgt_chain (x : CExpr P.R.signature) (A : ℕ) (hA : A ≤ (runTgt W x 0).length) :
    ∀ ts : List CupData,
      (∀ s ts', s :: ts' <:+ ts →
        (runTgt W (Cat.idPorts ws s.1) (leafCount (Cat.cupChainR ws x ts'))).length = A + (Cat.cupFwdR ws W x ts').length ∧
        (runTgt W (Cat.idPorts ws s.1) (leafCount (Cat.cupChainR ws x ts'))).length +
          (runTgt W (Cat.idPorts ws s.2.2)
            (leafCount (Cat.cupChainR ws x ts') + leafCount (Cat.idPorts ws s.1) + 1)).length =
          (runTgt W (Cat.cupChainR ws x ts') 0).length) →
      (runTgt W (Cat.cupChainR ws x ts) 0).map (fun vb => Cat.traceR ws W x ts vb.1) =
        ((runTgt W x 0).take A).map (fun vb => Sum.inl vb.1) ++ (Cat.cupFwdR ws W x ts).map Sum.inr ++
          (Cat.cupFwdR ws W x ts).reverse.map Sum.inr ++ ((runTgt W x 0).drop A).map (fun vb => Sum.inl vb.1)
  | [], _ => by
    simp only [cupFwdR, List.map_nil, List.reverse_nil, List.append_nil]
    rw [← List.map_append, List.take_append_drop]
    rfl
  | s :: ts, h => by
    obtain ⟨hc, hlen⟩ := h s ts (List.suffix_refl _)
    have ih := traceR_runTgt_chain x A hA ts (fun s' ts' hs => h s' ts'
      (hs.trans (List.suffix_cons _ _)))
    rw [traceR_runTgt_cons W x ts s hlen, cupLetters_traced, List.map_take, List.map_drop, ih, hc]
    have hTl : (((runTgt W x 0).take A).map (fun vb : (ℕ × ℕ) × Bool => (Sum.inl vb.1 : (ℕ × ℕ) ⊕ (ℕ × ℕ)))).length = A := by
      simp; omega
    have e1 : (((runTgt W x 0).take A).map (fun vb : (ℕ × ℕ) × Bool => (Sum.inl vb.1 : (ℕ × ℕ) ⊕ (ℕ × ℕ))) ++
        (Cat.cupFwdR ws W x ts).map Sum.inr ++ (Cat.cupFwdR ws W x ts).reverse.map Sum.inr ++
        ((runTgt W x 0).drop A).map (fun vb : (ℕ × ℕ) × Bool => Sum.inl vb.1)) =
        (((runTgt W x 0).take A).map (fun vb : (ℕ × ℕ) × Bool => Sum.inl vb.1) ++ (Cat.cupFwdR ws W x ts).map Sum.inr) ++
        ((Cat.cupFwdR ws W x ts).reverse.map Sum.inr ++ ((runTgt W x 0).drop A).map (fun vb : (ℕ × ℕ) × Bool => Sum.inl vb.1)) := by
      simp only [List.append_assoc]
    have hl2 : (((runTgt W x 0).take A).map (fun vb : (ℕ × ℕ) × Bool => (Sum.inl vb.1 : (ℕ × ℕ) ⊕ (ℕ × ℕ))) ++
        (Cat.cupFwdR ws W x ts).map Sum.inr).length = A + (Cat.cupFwdR ws W x ts).length := by
      rw [List.length_append, hTl]; simp
    rw [e1, ← hl2, List.take_left, List.drop_left]
    simp only [cupFwdR, List.map_append, List.reverse_append, List.append_assoc]

/-! ## The letters of a chain, traced -/

theorem letterAt_idPorts : ∀ (ps : List (ℕ × Bool)) (o : ℕ) (y : ℕ × ℕ), LetterAt W (Cat.idPorts ws ps) o y →
    y ∈ (runTgt W (Cat.idPorts ws ps) o).map Prod.fst
  | [], o, y, h => by
    obtain ⟨e, he, -, hy⟩ := h
    simp only [idPorts, leavesFrom, List.mem_singleton] at he
    subst he
    simp only [runSrc, runTgt] at hy
    simpa [idPorts, runTgt] using hy.elim id id
  | [p], o, y, h => by
    obtain ⟨e, he, -, hy⟩ := h
    simp only [idPorts, leavesFrom, List.mem_singleton] at he
    subst he
    simp only [runSrc, runTgt] at hy
    simpa [idPorts, runTgt] using hy.elim id id
  | p :: q :: ps, o, y, h => by
    have e : Cat.idPorts ws (p :: q :: ps) = .tensor (.identity p) (Cat.idPorts ws (q :: ps)) := rfl
    rw [e, letterAt_tensor] at h
    rw [e, runTgt, List.map_append]
    rcases h with h | h
    · obtain ⟨e', he, -, hy⟩ := h
      simp only [leavesFrom, List.mem_singleton] at he
      subst he
      simp only [runSrc, runTgt] at hy
      exact List.mem_append_left _ (hy.elim id id)
    · exact List.mem_append_right _ (letterAt_idPorts (q :: ps) _ y h)

/-- **A letter of an expression with placed cups traces to a letter of the original expression or to a first
letter of a cup.** -/
theorem traceR_letter (x : CExpr P.R.signature) :
    ∀ ts : List CupData,
      (∀ s ts', s :: ts' <:+ ts →
        (runTgt W (Cat.idPorts ws s.1) (leafCount (Cat.cupChainR ws x ts'))).length +
          (runTgt W (Cat.idPorts ws s.2.2)
            (leafCount (Cat.cupChainR ws x ts') + leafCount (Cat.idPorts ws s.1) + 1)).length =
          (runTgt W (Cat.cupChainR ws x ts') 0).length) →
      ∀ y, RunLetter W (Cat.cupChainR ws x ts) y →
        (∃ z, Cat.traceR ws W x ts y = .inl z ∧ RunLetter W x z) ∨
          (∃ c, Cat.traceR ws W x ts y = .inr c ∧ c ∈ Cat.cupFwdR ws W x ts)
  | [], _, y, hy => Or.inl ⟨y, rfl, hy⟩
  | s :: ts, h, y, hy => by
    have hlen := h s ts (List.suffix_refl _)
    have ih := traceR_letter x ts (fun s' ts' hs => h s' ts' (hs.trans (List.suffix_cons _ _)))
    set n := leafCount (Cat.cupChainR ws x ts) with hn
    have hy' : LetterAt W (.comp (Cat.cupChainR ws x ts) (Cat.cupStepM ws s.1 s.2.1 s.2.2)) 0 y := hy
    rw [letterAt_comp, Nat.zero_add] at hy'
    rcases hy' with hy' | hy'
    · have hlt := (letterAt_range hy').2
      simp only [Nat.zero_add] at hlt
      have e : Cat.traceR ws W x (s :: ts) y = Cat.traceR ws W x ts y := by
        simp only [traceR]; rw [if_pos hlt]
      rw [e]
      rcases ih y hy' with ⟨z, hz, hz'⟩ | ⟨c, hc, hc'⟩
      · exact Or.inl ⟨z, hz, hz'⟩
      · exact Or.inr ⟨c, hc, by simp only [cupFwdR]; exact List.mem_append_left _ hc'⟩
    · have hge := (letterAt_range hy').1
      have hnlt : ¬ y.1 < n := by omega
      have hc : Cat.cupStepM ws s.1 s.2.1 s.2.2 =
          .tensor (Cat.idPorts ws s.1) (.tensor (.cup s.2.1) (Cat.idPorts ws s.2.2)) := rfl
      rw [hc, letterAt_tensor, letterAt_tensor] at hy'
      have hsrc : runSrc W (Cat.cupStepM ws s.1 s.2.1 s.2.2) n = runTgt W (Cat.idPorts ws s.1) n ++
          runTgt W (Cat.idPorts ws s.2.2) (n + leafCount (Cat.idPorts ws s.1) + 1) :=
        runSrc_cupStepM W s.1 s.2.1 s.2.2 n
      -- the identity letters trace to the target of the chain before this cup
      have hid : y ∈ Cat.cupSrcLetters ws W (Cat.cupChainR ws x ts) s →
          (∃ z, Cat.traceR ws W x (s :: ts) y = .inl z ∧ RunLetter W x z) ∨
            (∃ c, Cat.traceR ws W x (s :: ts) y = .inr c ∧ c ∈ Cat.cupFwdR ws W x (s :: ts)) := by
        intro hin
        set k := (Cat.cupSrcLetters ws W (Cat.cupChainR ws x ts) s).idxOf y with hkdef
        have hk : k < (runTgt W (Cat.cupChainR ws x ts) 0).length := by
          have h1 := List.idxOf_lt_length_of_mem hin
          have h2 : (Cat.cupSrcLetters ws W (Cat.cupChainR ws x ts) s).length =
              (runTgt W (Cat.cupChainR ws x ts) 0).length := by
            unfold cupSrcLetters; rw [List.length_map, hsrc, List.length_append, hlen]
          omega
        have e : Cat.traceR ws W x (s :: ts) y =
            Cat.traceR ws W x ts ((runTgt W (Cat.cupChainR ws x ts) 0)[k]'hk).1 := by
          simp only [traceR]
          rw [if_neg hnlt, if_pos hin, ← hkdef, List.getElem?_eq_getElem hk]
        rw [e]
        have hl : RunLetter W (Cat.cupChainR ws x ts) ((runTgt W (Cat.cupChainR ws x ts) 0)[k]'hk).1 :=
          runTgt_letter (ws := W) _ 0 _ (List.getElem_mem hk)
        rcases ih _ hl with ⟨z, hz, hz'⟩ | ⟨c, hc, hc'⟩
        · exact Or.inl ⟨z, hz, hz'⟩
        · exact Or.inr ⟨c, hc, by simp only [cupFwdR]; exact List.mem_append_left _ hc'⟩
      rcases hy' with hy' | hy' | hy'
      · apply hid
        unfold cupSrcLetters
        rw [hsrc, List.map_append]
        exact List.mem_append_left _ (letterAt_idPorts (W := W) s.1 n y hy')
      · obtain ⟨e, he, he1, hy2⟩ := hy'
        simp only [leavesFrom, List.mem_singleton] at he
        subst he
        simp only [runSrc, runTgt, List.map_nil, List.not_mem_nil, false_or, List.map_append,
          List.mem_append, List.map_reverse, List.mem_reverse, lettersAt, List.map_map, List.mem_map,
          List.mem_range, Function.comp_def] at hy2
        obtain ⟨i, hi, rfl⟩ : ∃ i, i < (portWordAt W s.2.1).length ∧ (n + leafCount (Cat.idPorts ws s.1), i) = y := by
          rcases hy2 with ⟨i, hi, e⟩ | ⟨i, hi, e⟩ <;> exact ⟨i, hi, e⟩
        have hnin : (n + leafCount (Cat.idPorts ws s.1), i) ∉ Cat.cupSrcLetters ws W (Cat.cupChainR ws x ts) s := by
          intro hin
          unfold cupSrcLetters at hin
          rw [hsrc, List.map_append] at hin
          rcases List.mem_append.mp hin with hin | hin
          · have := ((idPorts_letters (Cat := Cat) (ws := ws) W s.1 n).2 _ hin).2; simp at this
          · have := ((idPorts_letters (Cat := Cat) (ws := ws) W s.2.2 _).2 _ hin).1; simp at this
        right
        refine ⟨(n + leafCount (Cat.idPorts ws s.1), i), ?_, ?_⟩
        · simp only [traceR]; rw [if_neg (by simp [hn]), if_neg hnin]
        · simp only [cupFwdR]
          exact List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
      · apply hid
        unfold cupSrcLetters
        rw [hsrc, List.map_append]
        refine List.mem_append_right _ ?_
        have := letterAt_idPorts (W := W) s.2.2 _ y hy'
        simpa [leafCount, Nat.add_assoc] using this

/-- **A join of a chain of placed cups** joins two letters that trace to the same letter, or is a join of the
original expression between two of its letters. -/
theorem runJoins_chainE_traced (x : CExpr P.R.signature) (ss : List CupData) {a b : ℕ × ℕ} {φ : Bool}
    (h : RunJoins W (Cat.chainE ws x ss) 0 a b φ) :
    Cat.traceR ws W x ss.reverse a = Cat.traceR ws W x ss.reverse b ∨
      (RunJoins W x 0 a b φ ∧ Cat.traceR ws W x ss.reverse a = .inl a ∧ Cat.traceR ws W x ss.reverse b = .inl b) := by
  rcases (runJoins_chainE (Cat := Cat) (ws := ws) W x ss a b φ).mp h with hx | hc
  · obtain ⟨ha, hb⟩ := runJoins_lt W x 0 a b φ hx
    simp only [Nat.zero_add] at ha hb
    exact Or.inr ⟨hx, traceR_old W x _ a ha, traceR_old W x _ b hb⟩
  · exact Or.inl (traceR_chainJoin W x ss hc).symm

end PlusCatalogue

end SymPlGH.Paper.Section14Record
