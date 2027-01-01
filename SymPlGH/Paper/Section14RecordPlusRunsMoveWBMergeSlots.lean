module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeCut
public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormMergeRuns
public import SymPlGH.Paper.Section14RecordPlusRunsChainOcc
public import SymPlGH.Paper.Section14RecordPlusRunsChainSpansFacts

/-!
# The occurrences in the ports of a target, at the sides of a reading (Lemma 14.40, the occurrences)

`Record.SlotOcc r W S T`: the list of ports `W` (the ports of the target items of a content), the list of letters
`S` of a reading and the list `T` of letters of the diagram at the target have the same number of letters, and every
occurrence of a node of the program with a nonempty string in one port of `W` stands, letter by letter at the same
places, at an occurrence of the node at one side of the reading (`Record.SideOcc`), or at an occurrence of the node in
the diagram whose letters are the letters of `T` there (a content that already carries the node at its target). It is a relation of lists: it holds for the empty lists, for juxtapositions
(`Record.SlotOcc.append`), for the two parts of a list cut between ports (`Record.SlotOcc.left`,
`Record.SlotOcc.right`), and so for the rotations (`Record.SlotOcc.rotate`).

`Record.SlotLinked r S T`: the letters `T` of the diagram stand on the runs of the letters of the sides `S` at the
same places; it holds for the target of the content of a face against its reading (`slotLinked_face`) and passes
through the same list operations. Together they give, at every occurrence in a port of a target, an occurrence of the
diagram on the run of the letter of the target there (`Record.SlotOcc.wOcc`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)

/-- **The occurrences in the ports `W` stand at sides of the letters `S` of a reading, or at an occurrence of the
diagram at the letters `T`** (see the head of the file). -/
def Record.SlotOcc (r : Record) (W : List (ℕ × Bool)) (S : List (ℕ × ℕ × ℕ)) (T : List WPos) : Prop :=
  S.length = Cat.pLen r.program W ∧ T.length = S.length ∧
  ∀ q < r.program.length, 0 < Record.itemLen Cat r q → ∀ L w R, W = L ++ w :: R →
    ∀ kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) w,
      (∃ κ c sd, Record.SideOcc Cat r q κ c sd ∧ ∀ p < Record.itemLen Cat r q,
        S[Cat.pLen r.program L + occPos (Record.itemLen Cat r q) kd p]? =
          some (κ, c, occPos (Record.itemLen Cat r q) sd p)) ∨
      (∃ f X, Record.WBlockAt Cat K r q (.content f X) ∧ ∀ p < Record.itemLen Cat r q,
        T[Cat.pLen r.program L + occPos (Record.itemLen Cat r q) kd p]? =
          some (Record.wLetter Cat r q (.content f X) p))

/-- **The letters `T` of the diagram stand on the runs of the sides `S`**, place by place. -/
def Record.SlotLinked (r : Record) (S : List (ℕ × ℕ × ℕ)) (T : List WPos) : Prop :=
  S.length = T.length ∧ ∀ (j κ c k : ℕ) (w : WPos), S[j]? = some (κ, c, k) → T[j]? = some w →
    Record.WLinked Cat K r (.side κ c k) w

variable {Cat K} {r : Record}

theorem itemLen_eq_qLen {q : ℕ} (hq : q < r.program.length) :
    Record.itemLen Cat r q = ((Cat.plusProgram r.program).word (Cat.flatAddr r.program q)).length := by
  unfold Record.itemLen PlusCatalogue.flatW
  rw [Cat.word_flatAddr r.program q hq]

/-- The letters of an occurrence in a port lie in the port. -/
theorem occPos_lt_plen {q : ℕ} (hq : q < r.program.length) {w : ℕ × Bool} {kd : ℕ × Bool}
    (hk : kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) w) {p : ℕ}
    (hp : p < Record.itemLen Cat r q) : occPos (Record.itemLen Cat r q) kd p < Cat.plen r.program w := by
  have h := portOccs_inside _ _ _ hk
  rw [← itemLen_eq_qLen hq] at h
  have e : Cat.plen r.program w = ((Cat.plusProgram r.program).word w.1).length := portWordAt_length _ w
  rw [e]
  unfold occPos; split <;> omega

theorem pLen_cons' (w : ℕ × Bool) (R : List (ℕ × Bool)) :
    Cat.pLen r.program (w :: R) = Cat.plen r.program w + Cat.pLen r.program R := by
  simp [PlusCatalogue.pLen]

namespace Record.SlotOcc

theorem nil : Record.SlotOcc Cat K r [] [] [] := by
  refine ⟨by simp [PlusCatalogue.pLen], rfl, fun q _ _ L w R h => ?_⟩
  exact absurd h.symm (by simp)

/-- The clause at one port, moved by an offset of the places. -/
theorem clause_shift {q : ℕ} {S S' : List (ℕ × ℕ × ℕ)} {T T' : List WPos} {j j' : ℕ} {kd : ℕ × Bool}
    (hS : ∀ p < Record.itemLen Cat r q, S'[j' + occPos (Record.itemLen Cat r q) kd p]? =
      S[j + occPos (Record.itemLen Cat r q) kd p]?)
    (hT : ∀ p < Record.itemLen Cat r q, T'[j' + occPos (Record.itemLen Cat r q) kd p]? =
      T[j + occPos (Record.itemLen Cat r q) kd p]?)
    (h : (∃ κ c sd, Record.SideOcc Cat r q κ c sd ∧ ∀ p < Record.itemLen Cat r q,
        S[j + occPos (Record.itemLen Cat r q) kd p]? = some (κ, c, occPos (Record.itemLen Cat r q) sd p)) ∨
      (∃ f X, Record.WBlockAt Cat K r q (.content f X) ∧ ∀ p < Record.itemLen Cat r q,
        T[j + occPos (Record.itemLen Cat r q) kd p]? = some (Record.wLetter Cat r q (.content f X) p))) :
    (∃ κ c sd, Record.SideOcc Cat r q κ c sd ∧ ∀ p < Record.itemLen Cat r q,
        S'[j' + occPos (Record.itemLen Cat r q) kd p]? = some (κ, c, occPos (Record.itemLen Cat r q) sd p)) ∨
      (∃ f X, Record.WBlockAt Cat K r q (.content f X) ∧ ∀ p < Record.itemLen Cat r q,
        T'[j' + occPos (Record.itemLen Cat r q) kd p]? = some (Record.wLetter Cat r q (.content f X) p)) := by
  rcases h with ⟨κ, c, sd, hs, h⟩ | ⟨f, X, hX, h⟩
  · exact .inl ⟨κ, c, sd, hs, fun p hp => by rw [hS p hp]; exact h p hp⟩
  · exact .inr ⟨f, X, hX, fun p hp => by rw [hT p hp]; exact h p hp⟩

theorem append {W₁ W₂ : List (ℕ × Bool)} {S₁ S₂ : List (ℕ × ℕ × ℕ)} {T₁ T₂ : List WPos}
    (h₁ : Record.SlotOcc Cat K r W₁ S₁ T₁) (h₂ : Record.SlotOcc Cat K r W₂ S₂ T₂) :
    Record.SlotOcc Cat K r (W₁ ++ W₂) (S₁ ++ S₂) (T₁ ++ T₂) := by
  refine ⟨by rw [List.length_append, h₁.1, h₂.1, pLen_append],
    by rw [List.length_append, List.length_append, h₁.2.1, h₂.2.1], fun q hq hpos L w R hW kd hk => ?_⟩
  have hT₁ := h₁.2.1
  rcases List.append_eq_append_iff.mp hW.symm with ⟨a', hW₁, hrest⟩ | ⟨c', hL, hW₂⟩
  · cases a' with
    | nil =>
      simp only [List.append_nil] at hW₁
      subst hW₁
      have e0 : Cat.pLen r.program ([] : List (ℕ × Bool)) = 0 := by simp [PlusCatalogue.pLen]
      refine clause_shift (j := Cat.pLen r.program []) (fun p _ => ?_) (fun p _ => ?_)
        (h₂.2.2 q hq hpos [] w R (by simpa using hrest.symm) kd hk)
      · rw [List.getElem?_append_right (by rw [h₁.1]; omega), h₁.1, e0]; congr 1; omega
      · rw [List.getElem?_append_right (by rw [hT₁, h₁.1]; omega), hT₁, h₁.1, e0]; congr 1; omega
    | cons a a'' =>
      simp only [List.cons_append, List.cons.injEq] at hrest
      obtain ⟨rfl, -⟩ := hrest
      have hb : ∀ p < Record.itemLen Cat r q, Cat.pLen r.program L + occPos (Record.itemLen Cat r q) kd p <
          S₁.length := by
        intro p hp
        have hlt := occPos_lt_plen hq hk hp
        rw [h₁.1, hW₁, pLen_append, pLen_cons']
        omega
      refine clause_shift (fun p hp => ?_) (fun p hp => ?_) (h₁.2.2 q hq hpos L w a'' hW₁ kd hk)
      · rw [List.getElem?_append_left (hb p hp)]
      · rw [List.getElem?_append_left (by rw [hT₁]; exact hb p hp)]
  · refine clause_shift (j := Cat.pLen r.program c') (fun p _ => ?_) (fun p _ => ?_)
      (h₂.2.2 q hq hpos c' w R hW₂ kd hk)
    · rw [hL, pLen_append, Nat.add_assoc, List.getElem?_append_right (by rw [h₁.1]; omega), h₁.1,
        Nat.add_sub_cancel_left]
    · rw [hL, pLen_append, Nat.add_assoc, List.getElem?_append_right (by rw [hT₁, h₁.1]; omega), hT₁, h₁.1,
        Nat.add_sub_cancel_left]

theorem left {W₁ W₂ : List (ℕ × Bool)} {S : List (ℕ × ℕ × ℕ)} {T : List WPos}
    (h : Record.SlotOcc Cat K r (W₁ ++ W₂) S T) :
    Record.SlotOcc Cat K r W₁ (S.take (Cat.pLen r.program W₁)) (T.take (Cat.pLen r.program W₁)) := by
  refine ⟨by rw [List.length_take, h.1, pLen_append]; omega,
    by rw [List.length_take, List.length_take, h.2.1], fun q hq hpos L w R hW kd hk => ?_⟩
  have hb : ∀ p < Record.itemLen Cat r q, Cat.pLen r.program L + occPos (Record.itemLen Cat r q) kd p <
      Cat.pLen r.program W₁ := by
    intro p hp
    have hlt := occPos_lt_plen hq hk hp
    rw [hW, pLen_append, pLen_cons']; omega
  exact clause_shift (fun p hp => List.getElem?_take_of_lt (hb p hp)) (fun p hp => List.getElem?_take_of_lt (hb p hp))
    (h.2.2 q hq hpos L w (R ++ W₂) (by rw [hW]; simp) kd hk)

theorem right {W₁ W₂ : List (ℕ × Bool)} {S : List (ℕ × ℕ × ℕ)} {T : List WPos}
    (h : Record.SlotOcc Cat K r (W₁ ++ W₂) S T) :
    Record.SlotOcc Cat K r W₂ (S.drop (Cat.pLen r.program W₁)) (T.drop (Cat.pLen r.program W₁)) := by
  refine ⟨by rw [List.length_drop, h.1, pLen_append]; omega,
    by rw [List.length_drop, List.length_drop, h.2.1], fun q hq hpos L w R hW kd hk => ?_⟩
  refine clause_shift (j := Cat.pLen r.program (W₁ ++ L)) (fun p _ => ?_) (fun p _ => ?_)
    (h.2.2 q hq hpos (W₁ ++ L) w R (by rw [hW]; simp) kd hk)
  · rw [List.getElem?_drop, ← Nat.add_assoc, ← pLen_append]
  · rw [List.getElem?_drop, ← Nat.add_assoc, ← pLen_append]

/-- **A rotation of the ports and of the letters.** -/
theorem rotate {W₁ W₂ : List (ℕ × Bool)} {S : List (ℕ × ℕ × ℕ)} {T : List WPos}
    (h : Record.SlotOcc Cat K r (W₁ ++ W₂) S T) :
    Record.SlotOcc Cat K r (W₂ ++ W₁) (S.rotate (Cat.pLen r.program W₁)) (T.rotate (Cat.pLen r.program W₁)) := by
  have hl : Cat.pLen r.program W₁ ≤ S.length := by rw [h.1, pLen_append]; omega
  have hl' : Cat.pLen r.program W₁ ≤ T.length := by rw [h.2.1]; exact hl
  rw [List.rotate_eq_drop_append_take hl, List.rotate_eq_drop_append_take hl']
  exact h.right.append h.left

end Record.SlotOcc

namespace Record.SlotLinked

theorem append {S₁ S₂ : List (ℕ × ℕ × ℕ)} {T₁ T₂ : List WPos} (h₁ : Record.SlotLinked Cat K r S₁ T₁)
    (h₂ : Record.SlotLinked Cat K r S₂ T₂) : Record.SlotLinked Cat K r (S₁ ++ S₂) (T₁ ++ T₂) := by
  refine ⟨by simp [h₁.1, h₂.1], fun j κ c k w hS hT => ?_⟩
  by_cases hj : j < S₁.length
  · rw [List.getElem?_append_left hj] at hS
    rw [List.getElem?_append_left (by rw [← h₁.1]; exact hj)] at hT
    exact h₁.2 j κ c k w hS hT
  · rw [List.getElem?_append_right (by omega)] at hS
    rw [List.getElem?_append_right (by rw [← h₁.1]; omega), ← h₁.1] at hT
    exact h₂.2 _ κ c k w hS hT

theorem take {S : List (ℕ × ℕ × ℕ)} {T : List WPos} (h : Record.SlotLinked Cat K r S T) (n : ℕ) :
    Record.SlotLinked Cat K r (S.take n) (T.take n) := by
  refine ⟨by simp [h.1], fun j κ c k w hS hT => ?_⟩
  by_cases hj : j < n
  · rw [List.getElem?_take_of_lt hj] at hS hT
    exact h.2 j κ c k w hS hT
  · simp [hj] at hS

theorem drop {S : List (ℕ × ℕ × ℕ)} {T : List WPos} (h : Record.SlotLinked Cat K r S T) (n : ℕ) :
    Record.SlotLinked Cat K r (S.drop n) (T.drop n) := by
  refine ⟨by simp [h.1], fun j κ c k w hS hT => ?_⟩
  rw [List.getElem?_drop] at hS hT
  exact h.2 _ κ c k w hS hT

theorem rotate {S : List (ℕ × ℕ × ℕ)} {T : List WPos} (h : Record.SlotLinked Cat K r S T) (n : ℕ) :
    Record.SlotLinked Cat K r (S.rotate n) (T.rotate n) := by
  rw [List.rotate_eq_drop_append_take_mod, List.rotate_eq_drop_append_take_mod, h.1]
  exact (h.drop _).append (h.take _)

end Record.SlotLinked

/-- **The target of the content of a face against its reading.** -/
theorem slotLinked_face {f : ℕ} (hf : f < r.faces.length)
    (hl : (Record.readingSlots Cat r f).length =
      (tgtL (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r f)) 0).length) :
    Record.SlotLinked Cat K r (Record.readingSlots Cat r f)
      ((tgtL (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r f)) 0).map
        (WPos.content f)) := by
  refine ⟨by rw [hl, List.length_map], fun j κ c k w hS hT => ?_⟩
  rw [List.getElem?_map] at hT
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hT
  simp only [tgtL, List.getElem?_map] at hx
  obtain ⟨⟨x', b⟩, hxb, he⟩ := Option.map_eq_some_iff.mp hx
  simp only at he
  subst he
  exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨hf, j, b, hxb, hS⟩)

/-- **An occurrence in a port of a target** stands on the run of an occurrence of the diagram at the letter of the
target there, at a side of the reading, or it is an occurrence of the diagram at those letters. -/
theorem Record.SlotOcc.wOcc {W : List (ℕ × Bool)} {S : List (ℕ × ℕ × ℕ)} {T : List WPos}
    (h : Record.SlotOcc Cat K r W S T) (hT : Record.SlotLinked Cat K r S T) {q : ℕ} (hq : q < r.program.length)
    (hpos : 0 < Record.itemLen Cat r q)
    {L : List (ℕ × Bool)} {w : ℕ × Bool} {R : List (ℕ × Bool)} (hW : W = L ++ w :: R) {kd : ℕ × Bool}
    (hk : kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) w) :
    (∃ κ c sd, Record.SideOcc Cat r q κ c sd ∧ ∀ p < Record.itemLen Cat r q,
      ∃ t, T[Cat.pLen r.program L + occPos (Record.itemLen Cat r q) kd p]? = some t ∧
        Record.WOcc Cat K r q p (.side κ c (occPos (Record.itemLen Cat r q) sd p)) ∧
        Record.WLinked Cat K r (.side κ c (occPos (Record.itemLen Cat r q) sd p)) t) ∨
    (∃ f X, Record.WBlockAt Cat K r q (.content f X) ∧ ∀ p < Record.itemLen Cat r q,
      T[Cat.pLen r.program L + occPos (Record.itemLen Cat r q) kd p]? =
        some (Record.wLetter Cat r q (.content f X) p)) := by
  rcases h.2.2 q hq hpos L w R hW kd hk with ⟨κ, c, sd, hs, hS⟩ | hc
  · refine .inl ⟨κ, c, sd, hs, fun p hp => ?_⟩
    have hSj := hS p hp
    have hj : Cat.pLen r.program L + occPos (Record.itemLen Cat r q) kd p < T.length := by
      rw [← hT.1]; exact (List.getElem?_eq_some_iff.mp hSj).1
    refine ⟨_, List.getElem?_eq_getElem hj, (wOcc_side_iff Cat K r q p κ c _).mpr ⟨hp, sd, hs, rfl⟩, ?_⟩
    exact hT.2 _ κ c _ _ hSj (List.getElem?_eq_getElem hj)
  · exact .inr hc

end SymPlGH.Paper.Section14Record
