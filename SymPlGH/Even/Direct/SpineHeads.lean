module

public import SymPlGH.Even.Direct.Compile.CompileNodeExpr
public import SymPlGH.Even.Direct.IslandWords

/-!
# The first piece of a target and the last piece of a source

Lemma 14.34 (every strand has a start with a variable of the text), Lemma 14.37
(the current arguments of a transport are bounded ends with their own positions), Lemma 14.23 (a writer adds
word nodes by `Cat` and `Dual`, and the word program is persistent).

The new current of a transport starts a strand read by a variable of the text. The compiled target of the transport is
read on the first piece of its spine (`freshReadOf`), which must be a word of one letter (`HeadOne`). The spine at an
address reads only the nodes up to it (`catSpine_agree`), so a longer program keeps the first piece (`HeadOne.append`).
The concatenated word of crossings whose first crossing is unflagged, at an address of one letter, has that letter as
its first piece (`headOne_crossNodes`, `headOne_crossNodesSeq`).

A transport `β_{X,M} : X M → N X` has a position at each of its currents `M` and `N` (Lemma 14.37): the old current `M`
is the last piece of the spine of its source (`LastOne`), and the ends of a transport are both pieces of one letter
(`TransportEnds`). A longer program keeps the last piece (`LastOne.append`), and the concatenated word of crossings
whose last crossing is unflagged, at an address of one letter, the other crossings at earlier addresses, has that
letter as its last piece (`lastOne_crossNodes`, `lastOne_crossNodesSeq`).

* `HeadOne`, `HeadOne.lt`, `HeadOne.word_ne_nil`.
* `catSpine_agree`, `le_of_mem_catSpine`, `HeadOne.of_agree`, `HeadOne.append`.
* `headOne_crossNodes`, `headOne_crossNodesSeq`.
* `LastOne`, `LastOne.lt`, `LastOne.of_agree`, `LastOne.append`, `TransportEnds`, `TransportEnds.append`.
* `spinePieces_snoc_cat`, `LastOne.snoc_cat`, `lastOne_crossNodes`, `lastOne_crossNodesSeq`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- **The first piece of the spine at an address is a word of one letter** (Lemma 14.34). -/
def HeadOne (ws : WordProgram) (a : ℕ) : Prop :=
  ∃ c rest, spinePieces ws a = c :: rest ∧ (ws.word c).length = 1

/-- **The spine at an address reads the nodes up to it**: two programs with the same nodes up to `a` have the same
spine at `a`, for any two fuels above `a`. -/
theorem catSpine_agree {ws ws' : WordProgram} (a : ℕ) :
    ∀ (f f' : ℕ), a < f → a < f' → (∀ i ≤ a, ws'.getD i .empty = ws.getD i .empty) →
      catSpine ws' f' a = catSpine ws f a := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  intro f f' hf hf' hag
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  obtain ⟨g', rfl⟩ : ∃ g', f' = g' + 1 := ⟨f' - 1, by omega⟩
  simp only [catSpine]
  rw [hag a le_rfl]
  cases hn : ws.getD a .empty with
  | cat c r =>
      simp only
      by_cases hcr : c < a ∧ r < a
      · rw [ite_eq_left hcr, ite_eq_left hcr,
          ih r hcr.2 g g' (by omega) (by omega) fun i hi => hag i (by omega)]
      · rw [ite_eq_right hcr, ite_eq_right hcr]
  | _ => rfl

/-- The pieces of the spine at an address lie at or below it. -/
theorem le_of_mem_catSpine (ws : WordProgram) : ∀ (f a x : ℕ), x ∈ catSpine ws f a → x ≤ a
  | 0, a, x, h => by
      simp only [catSpine, List.mem_singleton] at h
      omega
  | f + 1, a, x, h => by
      cases hn : ws.getD a .empty with
      | cat c r =>
          simp only [catSpine, hn] at h
          by_cases hcr : c < a ∧ r < a
          · rw [ite_eq_left hcr] at h
            rcases List.mem_cons.mp h with rfl | h'
            · exact hcr.1.le
            · exact (le_of_mem_catSpine ws f r x h').trans hcr.2.le
          · rw [ite_eq_right hcr, List.mem_singleton] at h
            omega
      | empty =>
          simp only [catSpine, hn, List.not_mem_nil] at h
      | letter y d =>
          simp only [catSpine, hn, List.mem_singleton] at h
          omega
      | dual y =>
          simp only [catSpine, hn, List.mem_singleton] at h
          omega

/-- **An address with a first piece of one letter lies in the program.** -/
theorem HeadOne.lt {ws : WordProgram} {a : ℕ} (h : HeadOne ws a) : a < ws.length := by
  obtain ⟨c, rest, hs, hc⟩ := h
  by_contra ha
  rw [not_lt] at ha
  unfold spinePieces at hs
  cases hlen : ws.length with
  | zero =>
      rw [hlen] at hs
      simp only [catSpine, List.cons.injEq] at hs
      rw [← hs.1, WordProgram.word_of_le ws ha] at hc
      simp at hc
  | succ f =>
      rw [hlen] at hs
      have hg : ws.getD a .empty = .empty := List.getD_eq_default _ _ ha
      simp only [catSpine, hg] at hs
      cases hs

/-- **A target with a first piece of one letter is not empty.** -/
theorem HeadOne.word_ne_nil {ws : WordProgram} {a : ℕ} (h : HeadOne ws a) : ws.word a ≠ [] := by
  obtain ⟨c, rest, hs, hc⟩ := h
  have e := flatMap_spinePieces ws a
  rw [hs, List.flatMap_cons] at e
  rw [← e]
  intro h0
  have hl := congrArg List.length h0
  rw [List.length_append, hc] at hl
  simp at hl

/-- **A program with the same nodes and words up to an address keeps its first piece.** -/
theorem HeadOne.of_agree {ws ws' : WordProgram} {a : ℕ} (h : HeadOne ws a) (ha' : a < ws'.length)
    (hag : ∀ i ≤ a, ws'.getD i .empty = ws.getD i .empty) (hw : ∀ i ≤ a, ws'.word i = ws.word i) :
    HeadOne ws' a := by
  have ha := h.lt
  obtain ⟨c, rest, hs, hc⟩ := h
  have hsp : spinePieces ws' a = spinePieces ws a := catSpine_agree a ws.length ws'.length ha ha' hag
  have hmem : c ∈ catSpine ws ws.length a := by
    show c ∈ spinePieces ws a
    rw [hs]
    exact List.mem_cons_self
  exact ⟨c, rest, hsp.trans hs, by rw [hw c (le_of_mem_catSpine ws _ a c hmem)]; exact hc⟩

/-- **A longer program keeps the first piece** (Lemma 14.23: the word program is persistent). -/
theorem HeadOne.append {ws : WordProgram} {a : ℕ} (h : HeadOne ws a) (more : WordProgram) :
    HeadOne (ws ++ more) a := by
  have ha := h.lt
  exact h.of_agree (by rw [List.length_append]; omega) (fun i hi => List.getD_append _ _ _ _ (by omega))
    fun i hi => WordProgram.word_append _ _ (by omega)

/-- **The concatenated word of crossings starting with an unflagged crossing** has the word of that crossing as its
first piece, when it has one letter: the last node written concatenates its address with the rest. -/
theorem headOne_crossNodes (addr : ℕ → ℕ) (ws : WordProgram) (e : ℕ) (ξ : List (ℕ × Bool))
    (he : addr e < ws.length) (h1 : (ws.word (addr e)).length = 1) :
    HeadOne (ws ++ crossNodes addr ws.length ((e, false) :: ξ)) (crossAddress addr ws.length ((e, false) :: ξ)) := by
  have nz := crossNodes_ne_nil addr ws.length ξ
  set N := crossNodes addr ws.length ξ with hN
  have eq : ws ++ crossNodes addr ws.length ((e, false) :: ξ) =
      (ws ++ N) ++ [.cat (addr e) (ws.length + N.length - 1)] := by
    simp [crossNodes, hN]
  have addrEq : crossAddress addr ws.length ((e, false) :: ξ) = (ws ++ N).length := by
    simp [crossAddress, crossNodes, ← hN]
  rw [eq, addrEq]
  have hlen : ((ws ++ N) ++ [WordNode.cat (addr e) (ws.length + N.length - 1)]).length = (ws ++ N).length + 1 := by
    rw [List.length_append, List.length_singleton]
  have hget : ((ws ++ N) ++ [WordNode.cat (addr e) (ws.length + N.length - 1)]).getD (ws ++ N).length .empty =
      .cat (addr e) (ws.length + N.length - 1) := by
    rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
    rfl
  have hlt : addr e < (ws ++ N).length ∧ ws.length + N.length - 1 < (ws ++ N).length := by
    simp only [List.length_append]
    omega
  refine ⟨addr e, catSpine ((ws ++ N) ++ [WordNode.cat (addr e) (ws.length + N.length - 1)]) (ws ++ N).length
    (ws.length + N.length - 1), ?_, ?_⟩
  · unfold spinePieces
    rw [hlen]
    simp only [catSpine, hget]
    rw [ite_eq_left hlt]
  · rw [WordProgram.word_append _ _ (by simp only [List.length_append]; omega), WordProgram.word_append _ _ he]
    exact h1

/-- **The concatenated words of port lists written one after another**: the word of a list starting with an unflagged
crossing at an address of one letter has that letter as its first piece. -/
theorem headOne_crossNodesSeq (addr : ℕ → ℕ) :
    ∀ (ξs : List (List (ℕ × Bool))) (ws : WordProgram) (k e : ℕ) (ξ : List (ℕ × Bool)),
      ξs[k]? = some ((e, false) :: ξ) → addr e < ws.length → (ws.word (addr e)).length = 1 →
      HeadOne (ws ++ crossNodesSeq addr ws.length ξs) (crossSeqAddress addr ws.length ξs k)
  | [], _, _, _, _, hk, _, _ => by simp at hk
  | ξ' :: ξs, ws, 0, e, ξ, hk, he, h1 => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      simp only [crossNodesSeq, crossSeqAddress]
      rw [← List.append_assoc]
      exact (headOne_crossNodes addr ws e ξ he h1).append _
  | ξ' :: ξs, ws, k + 1, e, ξ, hk, he, h1 => by
      simp only [List.getElem?_cons_succ] at hk
      simp only [crossNodesSeq, crossSeqAddress]
      rw [← List.append_assoc]
      have ih := headOne_crossNodesSeq addr ξs (ws ++ crossNodes addr ws.length ξ') k e ξ hk
        (by rw [List.length_append]; omega) (by rw [WordProgram.word_append _ _ he]; exact h1)
      rwa [List.length_append] at ih

/-! ## The last piece of a source -/

/-- **The last piece of the spine at an address is a word of one letter** (Lemma 14.37: the old current of a transport
is a bounded end with its own position). -/
def LastOne (ws : WordProgram) (a : ℕ) : Prop :=
  ∃ init c, spinePieces ws a = init ++ [c] ∧ (ws.word c).length = 1

/-- **The ends of a transport are pieces of one letter** (Lemmas 14.34 and 14.37): the first piece of the spine of its
target and the last piece of the spine of its source. -/
def TransportEnds (ws : WordProgram) (c : ℕ × ℕ × ℕ) : Prop :=
  HeadOne ws c.2.2 ∧ LastOne ws c.2.1

/-- **An address with a last piece of one letter lies in the program.** -/
theorem LastOne.lt {ws : WordProgram} {a : ℕ} (h : LastOne ws a) : a < ws.length := by
  obtain ⟨init, c, hs, hc⟩ := h
  by_contra ha
  rw [not_lt] at ha
  unfold spinePieces at hs
  cases hlen : ws.length with
  | zero =>
      rw [hlen] at hs
      simp only [catSpine] at hs
      obtain ⟨-, hca⟩ := List.append_eq_singleton_iff.mp hs.symm |>.resolve_right fun h => by simp at h
      simp only [List.cons.injEq, and_true] at hca
      rw [hca, WordProgram.word_of_le ws ha] at hc
      simp at hc
  | succ f =>
      rw [hlen] at hs
      have hg : ws.getD a .empty = .empty := List.getD_eq_default _ _ ha
      simp only [catSpine, hg] at hs
      simp at hs

/-- **A program with the same nodes and words up to an address keeps its last piece.** -/
theorem LastOne.of_agree {ws ws' : WordProgram} {a : ℕ} (h : LastOne ws a) (ha' : a < ws'.length)
    (hag : ∀ i ≤ a, ws'.getD i .empty = ws.getD i .empty) (hw : ∀ i ≤ a, ws'.word i = ws.word i) :
    LastOne ws' a := by
  have ha := h.lt
  obtain ⟨init, c, hs, hc⟩ := h
  have hsp : spinePieces ws' a = spinePieces ws a := catSpine_agree a ws.length ws'.length ha ha' hag
  have hmem : c ∈ catSpine ws ws.length a := by
    show c ∈ spinePieces ws a
    rw [hs]
    exact List.mem_append_right _ (List.mem_singleton_self c)
  exact ⟨init, c, hsp.trans hs, by rw [hw c (le_of_mem_catSpine ws _ a c hmem)]; exact hc⟩

/-- **A longer program keeps the last piece** (Lemma 14.23: the word program is persistent). -/
theorem LastOne.append {ws : WordProgram} {a : ℕ} (h : LastOne ws a) (more : WordProgram) :
    LastOne (ws ++ more) a := by
  have ha := h.lt
  exact h.of_agree (by rw [List.length_append]; omega) (fun i hi => List.getD_append _ _ _ _ (by omega))
    fun i hi => WordProgram.word_append _ _ (by omega)

/-- **A longer program keeps the ends of a transport.** -/
theorem TransportEnds.append {ws : WordProgram} {c : ℕ × ℕ × ℕ} (h : TransportEnds ws c) (more : WordProgram) :
    TransportEnds (ws ++ more) c :=
  ⟨h.1.append more, h.2.append more⟩

/-- **The spine at a concatenation written last**: its left word, then the spine of its right word. -/
theorem spinePieces_snoc_cat (P : WordProgram) {l r : ℕ} (hl : l < P.length) (hr : r < P.length) :
    spinePieces (P ++ [.cat l r]) P.length = l :: spinePieces P r := by
  have hget : (P ++ [WordNode.cat l r]).getD P.length .empty = .cat l r := by
    rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
    rfl
  unfold spinePieces
  rw [List.length_append, List.length_singleton]
  simp only [catSpine, hget]
  rw [ite_eq_left ⟨hl, hr⟩]
  exact congrArg (l :: ·) (catSpine_agree r P.length P.length hr hr fun i hi => List.getD_append _ _ _ _ (by omega))

/-- **A concatenation written last keeps the last piece of its right word.** -/
theorem LastOne.snoc_cat {P : WordProgram} {l r : ℕ} (h : LastOne P r) (hl : l < P.length) :
    LastOne (P ++ [.cat l r]) P.length := by
  have hr := h.lt
  obtain ⟨init, c, hs, hc⟩ := h
  have hmem : c ∈ catSpine P P.length r := by
    show c ∈ spinePieces P r
    rw [hs]
    exact List.mem_append_right _ (List.mem_singleton_self c)
  have hcr := le_of_mem_catSpine P _ r c hmem
  refine ⟨l :: init, c, by rw [spinePieces_snoc_cat P hl hr, hs, List.cons_append], ?_⟩
  rw [WordProgram.word_append _ _ (by omega)]
  exact hc

/-- **The concatenated word of crossings ending with an unflagged crossing** has the word of that crossing as its last
piece, when it has one letter and every crossing reads an earlier address. -/
theorem lastOne_crossNodes (addr : ℕ → ℕ) (e : ℕ) :
    ∀ (ξ : List (ℕ × Bool)) (ws : WordProgram), (∀ x ∈ ξ, addr x.1 < ws.length) → addr e < ws.length →
      (ws.word (addr e)).length = 1 →
      LastOne (ws ++ crossNodes addr ws.length (ξ ++ [(e, false)]))
        (crossAddress addr ws.length (ξ ++ [(e, false)]))
  | [], ws, _, he, h1 => by
      have eq : ws ++ crossNodes addr ws.length [(e, false)] =
          (ws ++ [WordNode.empty]) ++ [.cat (addr e) ws.length] := by
        simp [crossNodes]
      have addrEq : crossAddress addr ws.length [(e, false)] = (ws ++ [WordNode.empty]).length := by
        simp [crossAddress, crossNodes]
      have hlen : (ws ++ [WordNode.empty]).length = ws.length + 1 := by simp
      have hnil : spinePieces (ws ++ [WordNode.empty]) ws.length = [] := by
        have hg : (ws ++ [WordNode.empty]).getD ws.length .empty = .empty := by
          rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
          rfl
        unfold spinePieces
        rw [hlen]
        simp only [catSpine, hg]
      rw [List.nil_append, eq, addrEq]
      refine ⟨[], addr e, ?_, ?_⟩
      · rw [spinePieces_snoc_cat _ (by omega) (by omega), hnil]
        rfl
      · rw [WordProgram.word_append _ _ (by omega), WordProgram.word_append _ _ he]
        exact h1
  | (e', b) :: ξ, ws, lt, he, h1 => by
      have lt' : addr e' < ws.length := lt (e', b) List.mem_cons_self
      have ltξ : ∀ x ∈ ξ, addr x.1 < ws.length := fun x hx => lt x (List.mem_cons_of_mem _ hx)
      rw [List.cons_append]
      cases b with
      | false =>
          have ih := lastOne_crossNodes addr e ξ ws ltξ he h1
          have nz := crossNodes_ne_nil addr ws.length (ξ ++ [(e, false)])
          set N := crossNodes addr ws.length (ξ ++ [(e, false)]) with hN
          have eq : ws ++ crossNodes addr ws.length ((e', false) :: (ξ ++ [(e, false)])) =
              (ws ++ N) ++ [.cat (addr e') (crossAddress addr ws.length (ξ ++ [(e, false)]))] := by
            simp [crossNodes, crossAddress, hN]
          have addrEq : crossAddress addr ws.length ((e', false) :: (ξ ++ [(e, false)])) = (ws ++ N).length := by
            simp [crossAddress, crossNodes, ← hN]
          rw [eq, addrEq]
          exact ih.snoc_cat (by simp only [List.length_append]; omega)
      | true =>
          set ws₁ := ws ++ [WordNode.dual (addr e')] with h₁
          have len₁ : ws₁.length = ws.length + 1 := by simp [h₁]
          have ih := lastOne_crossNodes addr e ξ ws₁ (fun x hx => by rw [len₁]; exact Nat.lt_succ_of_lt (ltξ x hx))
            (by rw [len₁]; omega) (by rw [h₁, WordProgram.word_append _ _ he]; exact h1)
          rw [len₁] at ih
          have nz := crossNodes_ne_nil addr (ws.length + 1) (ξ ++ [(e, false)])
          set N := crossNodes addr (ws.length + 1) (ξ ++ [(e, false)]) with hN
          have eq : ws ++ crossNodes addr ws.length ((e', true) :: (ξ ++ [(e, false)])) =
              (ws₁ ++ N) ++ [.cat ws.length (crossAddress addr (ws.length + 1) (ξ ++ [(e, false)]))] := by
            simp [crossNodes, crossAddress, h₁, hN]
          have addrEq : crossAddress addr ws.length ((e', true) :: (ξ ++ [(e, false)])) = (ws₁ ++ N).length := by
            simp [crossAddress, crossNodes, len₁, ← hN]
            omega
          rw [eq, addrEq]
          exact ih.snoc_cat (by simp only [List.length_append, len₁]; omega)

/-- **The concatenated words of port lists written one after another**: the word of a list ending with an unflagged
crossing at an address of one letter, the other crossings at earlier addresses, has that letter as its last piece. -/
theorem lastOne_crossNodesSeq (addr : ℕ → ℕ) :
    ∀ (ξs : List (List (ℕ × Bool))) (ws : WordProgram) (k e : ℕ) (ξ : List (ℕ × Bool)),
      ξs[k]? = some (ξ ++ [(e, false)]) → (∀ x ∈ ξ, addr x.1 < ws.length) → addr e < ws.length →
      (ws.word (addr e)).length = 1 →
      LastOne (ws ++ crossNodesSeq addr ws.length ξs) (crossSeqAddress addr ws.length ξs k)
  | [], _, _, _, _, hk, _, _, _ => by simp at hk
  | ξ' :: ξs, ws, 0, e, ξ, hk, lt, he, h1 => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      simp only [crossNodesSeq, crossSeqAddress]
      rw [← List.append_assoc]
      exact (lastOne_crossNodes addr e ξ ws lt he h1).append _
  | ξ' :: ξs, ws, k + 1, e, ξ, hk, lt, he, h1 => by
      simp only [List.getElem?_cons_succ] at hk
      simp only [crossNodesSeq, crossSeqAddress]
      rw [← List.append_assoc]
      have ih := lastOne_crossNodesSeq addr ξs (ws ++ crossNodes addr ws.length ξ') k e ξ hk
        (fun x hx => by rw [List.length_append]; have := lt x hx; omega)
        (by rw [List.length_append]; omega) (by rw [WordProgram.word_append _ _ he]; exact h1)
      rwa [List.length_append] at ih

end SymPlGH.Record.Direct
