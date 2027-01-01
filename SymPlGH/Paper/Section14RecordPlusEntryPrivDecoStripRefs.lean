module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoCopies

/-!
# The strip nodes by reference (Section 14.10, Lemma 14.47; Lemma 14.37)

A strip of an island core reads the word of a port `q` of the decorated program by reference: one decoration node over
the node `q.1` (`stripBlock`), over its dual first at a dual port. The node at the top of the block (`stripTop`) reads
the word of the port with every letter under the decoration of that node (`word_stripBlock`, `stripRefWord`). The
strip nodes of a list of strips are written one after the other (`stripsFrom`), the strip at the offset `off` at
`stripAddr` (`word_stripsFrom`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-! ## One strip node -/

/-- **The strip node over the port `q`** at the address `b`: a decoration node over the node `q.1`, over its dual at a
dual port. -/
def stripBlock (b : ℕ) (q : ℕ × Bool) : DecoProgram :=
  if q.2 then [.dual q.1, .deco (b + 1) b] else [.deco b q.1]

/-- The number of nodes of a strip node over the port `q`. -/
def stripLen (q : ℕ × Bool) : ℕ := if q.2 then 2 else 1

theorem length_stripBlock (b : ℕ) (q : ℕ × Bool) : (stripBlock b q).length = stripLen q := by
  unfold stripBlock stripLen; split_ifs <;> rfl

/-- The address of the decoration node of a strip node over the port `q` at `b`. -/
def stripTop (b : ℕ) (q : ℕ × Bool) : ℕ := if q.2 then b + 1 else b

/-- **The word read by a strip node**: the word `w` of the node of the port, dual at a dual port, every letter under
the decoration `top`. -/
def stripRefWord (w : DecoWord) (top : ℕ) (dual : Bool) : DecoWord :=
  (if dual then w.reverse.map DecoLetter.dual else w).map (DecoLetter.decorate top)

/-- **A strip node reads the word of its port under its decoration.** -/
theorem word_stripBlock (P R : DecoProgram) (q : ℕ × Bool) (hq : q.1 < P.length) :
    (P ++ stripBlock P.length q ++ R).word (stripTop P.length q) =
      stripRefWord (P.word q.1) (stripTop P.length q) q.2 := by
  have hpre : ∀ (Q : DecoProgram), (P ++ Q).word q.1 = P.word q.1 := fun Q =>
    DecoProgram.word_append P Q hq
  cases hq2 : q.2
  · simp only [stripTop, hq2, Bool.false_eq_true, ↓reduceIte]
    rw [DecoProgram.word_eq_node]
    have hn : DecoProgram.node (P ++ stripBlock P.length q ++ R) P.length = .deco P.length q.1 := by
      unfold DecoProgram.node stripBlock
      rw [hq2, List.append_assoc, List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self]
      simp
    rw [hn]
    simp only [DecoNode.read, if_pos hq, stripRefWord, hq2, Bool.false_eq_true, ↓reduceIte]
    rw [List.append_assoc, hpre]
  · simp only [stripTop, hq2, ↓reduceIte]
    rw [DecoProgram.word_eq_node]
    have hn : DecoProgram.node (P ++ stripBlock P.length q ++ R) (P.length + 1) = .deco (P.length + 1) P.length := by
      unfold DecoProgram.node stripBlock
      rw [hq2, List.append_assoc, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
      simp
    have hd : (P ++ stripBlock P.length q ++ R).word P.length = (P.word q.1).reverse.map DecoLetter.dual := by
      rw [DecoProgram.word_eq_node]
      have hn' : DecoProgram.node (P ++ stripBlock P.length q ++ R) P.length = .dual q.1 := by
        unfold DecoProgram.node stripBlock
        rw [hq2, List.append_assoc, List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self]
        simp
      rw [hn']
      simp only [DecoNode.read, if_pos hq]
      rw [List.append_assoc, hpre]
    rw [hn]
    simp only [DecoNode.read, if_pos (show P.length < P.length + 1 by omega), hd, stripRefWord, hq2, ↓reduceIte]

/-! ## The strip nodes of a list of strips -/

/-- **The strip nodes of a list of strips** written one after the other from the address `b`, each with its offset and
the port it reads. -/
def stripsFrom : ℕ → List (ℕ × (ℕ × Bool)) → DecoProgram
  | _, [] => []
  | b, (_, q) :: rest => stripBlock b q ++ stripsFrom (b + stripLen q) rest

/-- **The address of the decoration node of the strip at the offset `off`**, the end of the strip nodes off the list. -/
def stripAddr : ℕ → List (ℕ × (ℕ × Bool)) → ℕ → ℕ
  | b, [], _ => b
  | b, (off', q) :: rest, off => if off' = off then stripTop b q else stripAddr (b + stripLen q) rest off

/-- **The base of the strip node at the offset `off`.** -/
def stripBase : ℕ → List (ℕ × (ℕ × Bool)) → ℕ → ℕ
  | b, [], _ => b
  | b, (off', q) :: rest, off => if off' = off then b else stripBase (b + stripLen q) rest off

theorem length_stripsFrom : ∀ (b : ℕ) (ss : List (ℕ × (ℕ × Bool))),
    (stripsFrom b ss).length = (ss.map fun s => stripLen s.2).sum
  | _, [] => rfl
  | b, (o, q) :: rest => by
      simp [stripsFrom, length_stripBlock, length_stripsFrom (b + stripLen q) rest]

theorem le_stripBase : ∀ (b : ℕ) (ss : List (ℕ × (ℕ × Bool))) (off : ℕ), b ≤ stripBase b ss off
  | _, [], _ => le_rfl
  | b, (o, q) :: rest, off => by
      simp only [stripBase]
      split_ifs
      · exact le_rfl
      · have := le_stripBase (b + stripLen q) rest off; omega

theorem strips_split :
    ∀ (b : ℕ) (ss : List (ℕ × (ℕ × Bool))) (off : ℕ) (q : ℕ × Bool), (off, q) ∈ ss → (ss.map Prod.fst).Nodup →
      ∃ A R, stripsFrom b ss = A ++ stripBlock (stripBase b ss off) q ++ R ∧ b + A.length = stripBase b ss off ∧
        stripAddr b ss off = stripTop (stripBase b ss off) q
  | _, [], _, _, h, _ => by simp at h
  | b, (off', q') :: rest, off, q, h, hnd => by
      simp only [List.map_cons, List.nodup_cons] at hnd
      by_cases ho : off' = off
      · subst ho
        have hq : q' = q := by
          rcases List.mem_cons.mp h with h | h
          · simp only [Prod.mk.injEq] at h; exact h.2.symm
          · exact absurd (List.mem_map.mpr ⟨_, h, rfl⟩) hnd.1
        subst hq
        exact ⟨[], stripsFrom (b + stripLen q') rest, by simp [stripsFrom, stripBase], by simp [stripBase],
          by simp [stripAddr, stripBase]⟩
      · have h' : (off, q) ∈ rest := by
          rcases List.mem_cons.mp h with h | h
          · simp only [Prod.mk.injEq] at h; exact absurd h.1.symm ho
          · exact h
        obtain ⟨A, R, hAR, hb, ha⟩ := strips_split (b + stripLen q') rest off q h' hnd.2
        refine ⟨stripBlock b q' ++ A, R, ?_, ?_, ?_⟩
        · simp only [stripsFrom, hAR, stripBase, if_neg ho, List.append_assoc]
        · simp only [stripBase, if_neg ho, List.length_append, length_stripBlock]
          omega
        · simp only [stripAddr, stripBase, if_neg ho, ha]

/-- **The strip at the offset `off` reads the word of its port under its decoration**, at its address. -/
theorem word_stripsFrom (P R : DecoProgram) (ss : List (ℕ × (ℕ × Bool))) (hnd : (ss.map Prod.fst).Nodup)
    {off : ℕ} {q : ℕ × Bool} (h : (off, q) ∈ ss) (hq : q.1 < P.length) :
    (P ++ stripsFrom P.length ss ++ R).word (stripAddr P.length ss off) =
      stripRefWord (P.word q.1) (stripAddr P.length ss off) q.2 := by
  obtain ⟨A, R', hAR, hb, ha⟩ := strips_split P.length ss off q h hnd
  have hP : (P ++ A).length = stripBase P.length ss off := by rw [List.length_append]; exact hb
  rw [hAR, show P ++ (A ++ stripBlock (stripBase P.length ss off) q ++ R') ++ R =
    (P ++ A) ++ stripBlock (P ++ A).length q ++ (R' ++ R) by rw [hP]; simp, ha, ← hP,
    word_stripBlock (P ++ A) (R' ++ R) q (by rw [List.length_append]; omega)]
  rw [DecoProgram.word_append P A hq]

/-- **The decoration nodes of the strips lie at or above the base of the strip nodes.** -/
theorem le_stripAddr : ∀ (b : ℕ) (ss : List (ℕ × (ℕ × Bool))) (off : ℕ), b ≤ stripAddr b ss off
  | _, [], _ => le_rfl
  | b, (o, q) :: rest, off => by
      simp only [stripAddr]
      split_ifs
      · unfold stripTop; split_ifs <;> omega
      · have := le_stripAddr (b + stripLen q) rest off; omega

/-- **Distinct strips have distinct decoration nodes.** -/
theorem stripAddr_inj : ∀ (b : ℕ) (ss : List (ℕ × (ℕ × Bool))), (ss.map Prod.fst).Nodup →
    ∀ {o₁ o₂ : ℕ}, o₁ ∈ ss.map Prod.fst → o₂ ∈ ss.map Prod.fst → stripAddr b ss o₁ = stripAddr b ss o₂ → o₁ = o₂
  | _, [], _, _, _, h, _, _ => by simp at h
  | b, (o, q) :: rest, hnd, o₁, o₂, h₁, h₂, he => by
      simp only [List.map_cons, List.nodup_cons] at hnd
      simp only [List.map_cons, List.mem_cons] at h₁ h₂
      have hT : stripTop b q < b + stripLen q := by unfold stripTop stripLen; split_ifs <;> omega
      simp only [stripAddr] at he
      by_cases e1 : o = o₁ <;> by_cases e2 : o = o₂
      · rw [← e1, ← e2]
      · rw [if_pos e1, if_neg e2] at he
        have := le_stripAddr (b + stripLen q) rest o₂; omega
      · rw [if_neg e1, if_pos e2] at he
        have := le_stripAddr (b + stripLen q) rest o₁; omega
      · rw [if_neg e1, if_neg e2] at he
        exact stripAddr_inj (b + stripLen q) rest hnd.2 (h₁.resolve_left (Ne.symm e1))
          (h₂.resolve_left (Ne.symm e2)) he

end SymPlGH.Paper.Section14Record
