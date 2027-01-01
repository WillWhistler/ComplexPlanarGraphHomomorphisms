module

public import SymPlGH.Paper.Section14RecordWiringSeriesKinds
public import SymPlGH.Paper.Section14RecordPlusRunsEntranceOccTrace
public import SymPlGH.Paper.Section14RecordPlusRunsMoveExtendInv
public import SymPlGH.Paper.Section14RecordPlusRunsChainProj

/-!
# The old occurrences ride on the leaf letters below them (Lemma 14.39 (b), (d))

An occurrence of the letter `p` of a node `q` of the program is an occurrence of the leaf letter below it: the letter
`a` of the leaf `ℓ` that the letter `p` of `q` traces to down the concatenations and duals
(`PlusCatalogue.traceLeaf`). In the word of any node, an occurrence of a node composed with an occurrence of a node
inside it is an occurrence of the inner node (`subOcc_occPos_trans`); a node holds its leaf letters at the places that
they trace to (`traceLeaf_portOccs`); so an occurrence of `(q, p)` in a port, or in the diagram of a record, is one of
`traceLeaf (q, p)` (`portOccs_traceLeaf`, `occLetter_traceLeaf`, `Record.wOcc_traceLeaf`).

The runs of the occurrences of two old letters then meet after an operation exactly when they met before it: both
runs carry the occurrences of their leaf letters, which depend on the program alone, and two leaf letters share a run
exactly when they are equal (`Record.wLinked_old_iff`). So an operation that keeps the runs of the diagram, writes the
program after the old one and has every occurrence of an old letter after it matched by one before it is in series
below `N` (`Record.RunSeriesBelow.of_occ`): a letter after it is placed at a letter before it when both are
occurrences of one old letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-! ## Occurrences inside occurrences -/

section Trans

variable (W : WordProgram) (L : ℕ)

/-- **An occurrence of a node inside an occurrence of a node is an occurrence**: if the node `L` occurs at `k` in the
word of `Q`, and `Q` occurs at `kd` in a port, then `L` occurs in the port at `kd'`, its letter `a` standing where the
letter of `Q` at the place of `a` stands. -/
theorem subOcc_occPos_trans : ∀ (Q : ℕ), ∀ k ∈ subOcc W L (Q + 1) Q, ∀ (A : ℕ × Bool) (kd : ℕ × Bool),
    kd ∈ portOccs W Q A → ∃ kd' ∈ portOccs W L A, ∀ a < (W.word L).length,
      occPos (W.word L).length kd' a = occPos (W.word Q).length kd (occPos (W.word L).length k a) := by
  intro Q
  induction Q using Nat.strong_induction_on with
  | _ Q ih =>
  intro k hk A kd hkd
  by_cases hQL : Q = L
  · subst hQL
    obtain rfl := subOcc_self W Q Q k hk
    exact ⟨kd, hkd, fun a _ => by simp [occPos]⟩
  simp only [subOcc, List.mem_append, hQL, ↓reduceIte, List.not_mem_nil, false_or] at hk
  split at hk
  · rename_i a b hab
    rcases mem_cat_arm.mp hk with ⟨ha, hk'⟩ | ⟨hb, u, hu, rfl⟩
    · rw [subOcc_fuel W L a Q (a + 1) (by omega) (by omega)] at hk'
      have hs : SlotAt W Q a 0 false := Or.inl ⟨a, b, hab, Or.inl ⟨rfl, ha, rfl, rfl⟩⟩
      obtain ⟨kd', hkd', hpos⟩ := ih a ha k hk' A _ (portOccs_comp W hs A hkd)
      refine ⟨kd', hkd', fun a' ha' => ?_⟩
      rw [hpos a' ha']
      have hin := subOcc_inside L (a + 1) a k hk'
      have hsl := (slotAt_len W hs).2
      obtain ⟨k1, k2⟩ := k
      obtain ⟨d1, d2⟩ := kd
      simp only [occPos, compOcc] at hin hsl ⊢
      cases k2 <;> cases d2 <;> simp <;> omega
    · rw [subOcc_fuel W L b Q (b + 1) (by omega) (by omega)] at hu
      have hs : SlotAt W Q b (if a < Q then (W.word a).length else 0) false :=
        Or.inl ⟨a, b, hab, Or.inr ⟨rfl, hb, rfl, rfl⟩⟩
      obtain ⟨kd', hkd', hpos⟩ := ih b hb u hu A _ (portOccs_comp W hs A hkd)
      refine ⟨kd', hkd', fun a' ha' => ?_⟩
      rw [hpos a' ha']
      have hin := subOcc_inside L (b + 1) b u hu
      have hsl := (slotAt_len W hs).2
      generalize (if a < Q then (W.word a).length else 0) = d at hsl ⊢
      obtain ⟨k1, k2⟩ := u
      obtain ⟨d1, d2⟩ := kd
      simp only [occPos, compOcc] at hin hsl ⊢
      cases k2 <;> cases d2 <;> simp <;> omega
  · rename_i a hd
    obtain ⟨ha, u, hu, rfl⟩ := mem_dual_arm.mp hk
    rw [subOcc_fuel W L a Q (a + 1) (by omega) (by omega)] at hu
    have hs : SlotAt W Q a 0 true := Or.inr ⟨hd, ha, rfl, rfl⟩
    obtain ⟨kd', hkd', hpos⟩ := ih a ha u hu A _ (portOccs_comp W hs A hkd)
    refine ⟨kd', hkd', fun a' ha' => ?_⟩
    rw [hpos a' ha']
    have hin := subOcc_inside L (a + 1) a u hu
    have hsl := (slotAt_len W hs).2
    obtain ⟨k1, k2⟩ := u
    obtain ⟨d1, d2⟩ := kd
    simp only [occPos, compOcc] at hin hsl ⊢
    cases k2 <;> cases d2 <;> simp <;> omega
  · simp at hk

end Trans

/-! ## The leaf letters of a node -/

section Leaves

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

/-- **A node holds its leaf letters where they trace to**: the letter `p` of the node `q` traces to the letter `a` of
a leaf `ℓ`, which occurs in the word of `q` with its letter `a` at the place `p`. -/
theorem traceLeaf_portOccs (hB : Backward ws) (hFC : Cat.FlatCat) : ∀ q, q < ws.length → ∀ p < Cat.flatLen ws q,
    ∃ ℓ a, Cat.traceLeaf ws (q + 1) q p = some (ℓ, a) ∧ IsProgLeaf ws ℓ ∧ a < Cat.flatLen ws ℓ ∧
      ∃ k ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws ℓ) (Cat.flatAddr ws q, false),
        occPos (Cat.flatLen ws ℓ) k a = p := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
  intro hq p hp
  cases hc : ws.getD q .empty with
  | letter c o =>
    refine ⟨q, p, by rw [PlusCatalogue.traceLeaf, hc], ⟨hq, c, o, hc⟩, hp, (0, false), ?_, by simp [occPos]⟩
    simp [portOccs, subOcc]
  | cat a b =>
    have hab : a < q ∧ b < q := by
      have := hB q hq; rw [List.getD_eq_getElem _ _ hq] at hc; rw [hc] at this; exact this
    have hal : a < ws.length := by omega
    have hbl : b < ws.length := by omega
    have hlen : Cat.flatLen ws q = Cat.flatLen ws a + Cat.flatLen ws b := by
      simp only [PlusCatalogue.flatLen, PlusCatalogue.flatW, cat_facts hc, hab.1, hab.2, ite_true,
        List.flatMap_append, List.length_append]
    have hla := length_word_flatAddr (Cat := Cat) hal
    by_cases hpa : p < Cat.flatLen ws a
    · obtain ⟨ℓ, a', ht, hℓ, ha', k, hk, hpos⟩ := ih a hab.1 hal p hpa
      have e := (hFC ws hB q hq ℓ hℓ.1).1 a b hc
      refine ⟨ℓ, a', ?_, hℓ, ha', k, ?_, hpos⟩
      · rw [PlusCatalogue.traceLeaf, hc]
        simp only [hpa, ite_true, hab.1]
        rw [traceLeaf_fuel Cat ws a q (by omega)]; exact ht
      · rw [e]; exact List.mem_append_left _ (List.mem_append_right _ hk)
    · obtain ⟨ℓ, a', ht, hℓ, ha', k, hk, hpos⟩ := ih b hab.2 hbl (p - Cat.flatLen ws a) (by omega)
      have e := (hFC ws hB q hq ℓ hℓ.1).1 a b hc
      refine ⟨ℓ, a', ?_, hℓ, ha', (k.1 + Cat.flatLen ws a, k.2), ?_, ?_⟩
      · rw [PlusCatalogue.traceLeaf, hc]
        simp only [hpa, ite_false, hab.2, ite_true]
        rw [traceLeaf_fuel Cat ws b q (by omega)]; exact ht
      · rw [e, hla]; exact List.mem_append_right _ (List.mem_map.mpr ⟨k, hk, rfl⟩)
      · obtain ⟨k1, k2⟩ := k
        simp only [occPos] at hpos ⊢
        cases k2 <;> simp at hpos ⊢ <;> omega
  | dual j =>
    have hj : j < q := by
      have := hB q hq; rw [List.getD_eq_getElem _ _ hq] at hc; rw [hc] at this; exact this
    have hjl : j < ws.length := by omega
    have hlen : Cat.flatLen ws q = Cat.flatLen ws j := by
      simp only [PlusCatalogue.flatLen, dual_facts hc, hj, ite_true]
      exact length_flatW_dualWord (Cat := Cat) _
    have hlj := length_word_flatAddr (Cat := Cat) hjl
    obtain ⟨ℓ, a', ht, hℓ, ha', k, hk, hpos⟩ := ih j hj hjl (Cat.flatLen ws j - 1 - p) (by omega)
    have e := (hFC ws hB q hq ℓ hℓ.1).2.1 j hc
    have hlℓ := length_word_flatAddr (Cat := Cat) hℓ.1
    have hin := portOccs_inside _ _ k hk
    rw [hlℓ, hlj] at hin
    refine ⟨ℓ, a', ?_, hℓ, ha', (Cat.flatLen ws j - k.1 - Cat.flatLen ws ℓ, !k.2), ?_, ?_⟩
    · rw [PlusCatalogue.traceLeaf, hc]
      simp only [hj, ite_true]
      rw [traceLeaf_fuel Cat ws j q (by omega)]; exact ht
    · rw [e, portOccs_true_flip, hlℓ, hlj]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨k, hk, rfl⟩)
    · obtain ⟨k1, k2⟩ := k
      simp only [occPos] at hpos hin ⊢
      cases k2 <;> simp at hpos ⊢ <;> omega
  | empty =>
    exfalso
    have : Cat.flatLen ws q = 0 := by
      unfold PlusCatalogue.flatLen; rw [word_eq_readBefore ws q, hc] <;> rfl
    omega

/-- **An occurrence of a letter of a node in a port is an occurrence of its leaf letter**, at the same place. -/
theorem portOccs_traceLeaf (hB : Backward ws) (hFC : Cat.FlatCat) {q p : ℕ} (hq : q < ws.length)
    (hp : p < Cat.flatLen ws q) {A : ℕ × Bool} {kd : ℕ × Bool}
    (hkd : kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) A) :
    ∃ ℓ a, Cat.traceLeaf ws (q + 1) q p = some (ℓ, a) ∧ IsProgLeaf ws ℓ ∧ a < Cat.flatLen ws ℓ ∧
      ∃ kd' ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws ℓ) A,
        occPos (Cat.flatLen ws ℓ) kd' a = occPos (Cat.flatLen ws q) kd p := by
  obtain ⟨ℓ, a, ht, hℓ, ha, k, hk, hpos⟩ := traceLeaf_portOccs hB hFC q hq p hp
  rw [portOccs_false] at hk
  obtain ⟨kd', hkd', hk'⟩ := subOcc_occPos_trans _ _ _ k hk A kd hkd
  refine ⟨ℓ, a, ht, hℓ, ha, kd', hkd', ?_⟩
  have h := hk' a (by rw [length_word_flatAddr (Cat := Cat) hℓ.1]; exact ha)
  rw [length_word_flatAddr (Cat := Cat) hℓ.1, length_word_flatAddr (Cat := Cat) hq, hpos] at h
  exact h

/-- **An occurrence letter of a letter of a node is one of its leaf letter.** -/
theorem occLetter_traceLeaf (hB : Backward ws) (hFC : Cat.FlatCat) {c : CExpr P.R.signature} {q p : ℕ}
    (hq : q < ws.length) {x : ℕ × ℕ} (hx : OccLetter (Cat.plusProgram ws) c (Cat.flatAddr ws q) p x) :
    ∃ ℓ a, Cat.traceLeaf ws (q + 1) q p = some (ℓ, a) ∧ IsProgLeaf ws ℓ ∧
      OccLetter (Cat.plusProgram ws) c (Cat.flatAddr ws ℓ) a x := by
  obtain ⟨hp, e, he, bp, hbp, kd, hkd, rfl⟩ := hx
  rw [length_word_flatAddr (Cat := Cat) hq] at hp
  obtain ⟨ℓ, a, ht, hℓ, ha, kd', hkd', hpos⟩ := portOccs_traceLeaf hB hFC hq hp hkd
  refine ⟨ℓ, a, ht, hℓ, by rw [length_word_flatAddr (Cat := Cat) hℓ.1]; exact ha, e, he, bp, hbp, kd', hkd', ?_⟩
  have h := hpos
  simp only [occPos] at h
  rw [length_word_flatAddr (Cat := Cat) hℓ.1, length_word_flatAddr (Cat := Cat) hq, h]

end Leaves

section Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **An occurrence of a letter of a node of the program of a record is an occurrence of its leaf letter.** -/
theorem Record.wOcc_traceLeaf {r : Record} (hB : Backward r.program) (hFC : Cat.FlatCat) {q p : ℕ}
    (hq : q < r.program.length) {x : WPos} (hx : Record.WOcc Cat K r q p x) :
    ∃ ℓ a, Cat.traceLeaf r.program (q + 1) q p = some (ℓ, a) ∧ IsProgLeaf r.program ℓ ∧
      Record.WOcc Cat K r ℓ a x := by
  cases x with
  | content f y =>
    obtain ⟨hf, hy⟩ := hx
    obtain ⟨ℓ, a, ht, hℓ, hy'⟩ := occLetter_traceLeaf hB hFC hq hy
    exact ⟨ℓ, a, ht, hℓ, hf, hy'⟩
  | side κ c k =>
    obtain ⟨hp, hit, p', hp', kd, hkd, rfl⟩ := hx
    have hp0 : p < Cat.flatLen r.program q := hp
    obtain ⟨ℓ, a, ht, hℓ, ha, kd', hkd', hpos⟩ := portOccs_traceLeaf hB hFC hq hp0 hkd
    refine ⟨ℓ, a, ht, hℓ, ha, hit, p', hp', kd', hkd', ?_⟩
    have h := hpos
    simp only [occPos] at h
    exact h.symm

/-- **The runs of the occurrences of two old letters meet after an operation exactly when they met before it**: for
programs that refer backwards, the program after written after the one before, and both records keeping the runs of
their diagrams. -/
theorem Record.wLinked_old_iff {r r' : Record} (hFC : Cat.FlatCat) (hB : Backward r.program)
    (hB' : Backward r'.program) (hpre : r.program <+: r'.program) (hr : PlusRunInvW Cat K r)
    (hr' : PlusRunInvW Cat K r') {q q' p p' : ℕ} (hq : q < r.program.length) (hq' : q' < r.program.length)
    {x x' y y' : WPos} (hx : Record.WOcc Cat K r' q p x) (hx' : Record.WOcc Cat K r' q' p' x')
    (hy : Record.WOcc Cat K r q p y) (hy' : Record.WOcc Cat K r q' p' y') :
    Record.WLinked Cat K r' x x' ↔ Record.WLinked Cat K r y y' := by
  obtain ⟨more, hm⟩ := hpre
  have hl : r.program.length ≤ r'.program.length := by rw [← hm, List.length_append]; omega
  have ht : ∀ n, n < r.program.length → ∀ k,
      Cat.traceLeaf r'.program (n + 1) n k = Cat.traceLeaf r.program (n + 1) n k :=
    fun n hn k => by rw [← hm]; exact traceLeaf_prefix Cat hB _ n k hn
  obtain ⟨ℓ₁, a₁, t₁, l₁, o₁⟩ := Record.wOcc_traceLeaf hB' hFC (by omega) hx
  obtain ⟨ℓ₂, a₂, t₂, l₂, o₂⟩ := Record.wOcc_traceLeaf hB' hFC (by omega) hx'
  obtain ⟨ℓ₃, a₃, t₃, l₃, o₃⟩ := Record.wOcc_traceLeaf hB hFC hq hy
  obtain ⟨ℓ₄, a₄, t₄, l₄, o₄⟩ := Record.wOcc_traceLeaf hB hFC hq' hy'
  rw [ht q hq, t₃, Option.some.injEq, Prod.mk.injEq] at t₁
  rw [ht q' hq', t₄, Option.some.injEq, Prod.mk.injEq] at t₂
  obtain ⟨rfl, rfl⟩ := t₁
  obtain ⟨rfl, rfl⟩ := t₂
  have ns : ∀ {s : Record} {n b : ℕ} {z : WPos}, PlusRunInvW Cat K s → n < s.program.length →
      Record.WOcc Cat K s n b z → ¬ Record.SharedLeaf K s n :=
    fun hs hn hz hsh => hs.sharedNoOcc _ hn hsh _ _ hz
  constructor
  · intro hl'
    obtain ⟨rfl, rfl⟩ :=
      hr'.leafWires _ l₁.1 _ l₂.1 l₁.2 l₂.2 (ns hr' l₁.1 o₁) (ns hr' l₂.1 o₂) _ _ x x' o₁ o₂ hl'
    exact hr.ribbons _ l₃.1 (ns hr l₃.1 o₃) _ y y' o₃ o₄
  · intro hl'
    obtain ⟨rfl, rfl⟩ :=
      hr.leafWires _ l₃.1 _ l₄.1 l₃.2 l₄.2 (ns hr l₃.1 o₃) (ns hr l₄.1 o₄) _ _ y y' o₃ o₄ hl'
    exact hr'.ribbons _ l₁.1 (ns hr' l₁.1 o₁) _ x x' o₁ o₂

/-- **An operation in series below `N` from its old occurrences** (Lemma 14.39 (b), (d)): the programs refer
backwards, the program after is written after the one before, both records keep the runs of their diagrams and have
their occurrences on letters, and every occurrence of an old letter after the operation is matched by one before it
(`Record.OldOccs`). A letter after the operation is placed at a letter before it when both are occurrences of one old
letter. -/
theorem Record.RunSeriesBelow.of_occ {N : ℕ} {r r' : Record} (hFC : Cat.FlatCat) (hB : Backward r.program)
    (hB' : Backward r'.program) (hN : N ≤ r.program.length) (hpre : r.program <+: r'.program)
    (hr : PlusRunInvW Cat K r) (hr' : PlusRunInvW Cat K r') (hOL : Record.OccLetters Cat K r)
    (hOL' : Record.OccLetters Cat K r') (h : Record.OldOccs Cat K N r r') :
    Record.RunSeriesBelow Cat K N r r' := by
  have hl : r.program.length ≤ r'.program.length := hpre.length_le
  refine Record.RunSeriesBelow.of_plusRunInvW hr'
    ⟨fun x y => ∃ q < N, ∃ p, Record.WOcc Cat K r' q p x ∧ Record.WOcc Cat K r q p y, ?_, ?_, ?_, ?_, ?_⟩
    (Record.seriesChainsOld_of_chains (le_trans hN hl) hr'.chains h)
    (fun _ hq => Record.progLeaf_of_prefix hpre (by omega))
    (fun q hq hs p x hx => by
      obtain ⟨y, hy⟩ := h q hq p x hx
      exact hr.sharedNoOcc q (by omega) hs p y hy)
  · rintro x y ⟨q, hq, p, -, hy⟩
    exact hOL q (by omega) p y hy
  · rintro x x' y y' ⟨q, hq, p, hx, hy⟩ ⟨q', hq', p', hx', hy'⟩
    exact Record.wLinked_old_iff hFC hB hB' hpre hr hr' (by omega) (by omega) hx hx' hy hy'
  · intro x hx
    by_cases hc : ∃ x' y, (∃ q < N, ∃ p, Record.WOcc Cat K r' q p x' ∧ Record.WOcc Cat K r q p y) ∧
        Record.WLinked Cat K r' x x'
    · exact Or.inl hc
    · exact Or.inr ⟨hr'.arcs x hx, fun x' hxx' y hp => hc ⟨x', y, hp, hxx'⟩⟩
  · rintro x y ⟨q, hq, p, hx, -⟩ -
    exact hr'.arcs x (hOL' q (by omega) p x hx)
  · intro q hq p x hx
    obtain ⟨y, hy⟩ := h q hq p x hx
    exact ⟨x, y, y, Relation.EqvGen.refl _, ⟨q, hq, p, hx, hy⟩, Relation.EqvGen.refl _, hy⟩

end Record

end SymPlGH.Paper.Section14Record
