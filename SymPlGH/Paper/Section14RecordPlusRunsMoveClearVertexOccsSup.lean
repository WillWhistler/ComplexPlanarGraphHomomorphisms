module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexNewOccDefs
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexOccs

/-!
# Every occurrence in the atoms of a token is an occurrence in its item (Theorem 14.10, Lemma 14.23)

For every node `q` of the program after the clearing, new or old, an occurrence of `q` in an atom of a token of the
cleared tree, at the port of the atom and moved past the letters of the atoms before it, is an occurrence of `q` in
the node of the item of the token, read with the flag of its side (`hubTok_occsSup`).

By the occurrences of a node in a concatenation and in a dual of the program of the expansion
(`PlusCatalogue.FlatCat`), the occurrences in the children of a node `i` are occurrences in `i`, moved as there
(`occ_cat_false_sup`, `occ_cat_true_sup`, `occ_dual_false_sup`, `occ_dual_true_sup`): for `i ≠ q` they are all the
occurrences in `i`, and for `i = q` the children precede `q` and have none. Below a stack with the node `P` the
occurrences of the atoms `L` of the near side lie in the dual of `P` and those of the atoms `R` of the far side in `P`
(`OccCtxSup`); the crossings, the readout leaves and the halves of the cups keep this (`occCtxSup_cross`,
`occSup_readout`, `occCtxSup_halfA`, `occCtxSup_halfB`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Laws

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} (hF : Cat.FlatCat) {ws : WordProgram} (hb : Backward ws)
  {i q : ℕ} (hi : i < ws.length) (hq : q < ws.length)
include hF hb hi hq

/-- **The occurrences in the children of a concatenation are occurrences in it, read forwards.** -/
theorem occ_cat_false_sup {a c : ℕ} (ha : a < i) (hc : c < i) (hn : ws.getD i .empty = .cat a c)
    (kd : ℕ × Bool) :
    (kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws a, false) ∨
      (plusLen Cat ws a ≤ kd.1 ∧
        (kd.1 - plusLen Cat ws a, kd.2) ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws c, false))) →
    kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws i, false) := by
  by_cases hiq : i = q
  · subst hiq
    have ea := portOccs_of_lt (Cat.plusProgram ws) (p := (Cat.flatAddr ws a, false))
      ((hF ws hb a (by omega) i hi).2.2 ha)
    have ec := portOccs_of_lt (Cat.plusProgram ws) (p := (Cat.flatAddr ws c, false))
      ((hF ws hb c (by omega) i hi).2.2 hc)
    rintro (h | ⟨-, h⟩)
    · rw [ea] at h; simp at h
    · rw [ec] at h; simp at h
  · exact (occ_cat_false hF hb hi hq hiq hn kd).mpr

/-- **The occurrences in the children of a concatenation are occurrences in it, read as its dual.** -/
theorem occ_cat_true_sup {a c : ℕ} (ha : a < i) (hc : c < i) (hn : ws.getD i .empty = .cat a c)
    (hlen : plusLen Cat ws i = plusLen Cat ws a + plusLen Cat ws c) (kd : ℕ × Bool) :
    (kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws c, true) ∨
      (plusLen Cat ws c ≤ kd.1 ∧
        (kd.1 - plusLen Cat ws c, kd.2) ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws a, true))) →
    kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws i, true) := by
  by_cases hiq : i = q
  · subst hiq
    have ea := portOccs_of_lt (Cat.plusProgram ws) (p := (Cat.flatAddr ws a, true))
      ((hF ws hb a (by omega) i hi).2.2 ha)
    have ec := portOccs_of_lt (Cat.plusProgram ws) (p := (Cat.flatAddr ws c, true))
      ((hF ws hb c (by omega) i hi).2.2 hc)
    rintro (h | ⟨-, h⟩)
    · rw [ec] at h; simp at h
    · rw [ea] at h; simp at h
  · exact (occ_cat_true hF hb hi hq hiq hn hlen kd).mpr

/-- **The occurrences in the dual port of the node of a dual are occurrences in it, read forwards.** -/
theorem occ_dual_false_sup {a : ℕ} (ha : a < i) (hn : ws.getD i .empty = .dual a) (kd : ℕ × Bool) :
    kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws a, true) →
    kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws i, false) := by
  by_cases hiq : i = q
  · subst hiq
    have ea := portOccs_of_lt (Cat.plusProgram ws) (p := (Cat.flatAddr ws a, true))
      ((hF ws hb a (by omega) i hi).2.2 ha)
    intro h; rw [ea] at h; simp at h
  · exact (occ_dual_false hF hb hi hq hiq hn kd).mpr

/-- **The occurrences in the node of a dual are occurrences in it, read as its dual.** -/
theorem occ_dual_true_sup {a : ℕ} (ha : a < i) (hn : ws.getD i .empty = .dual a)
    (hlen : plusLen Cat ws i = plusLen Cat ws a) (kd : ℕ × Bool) :
    kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws a, false) →
    kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws i, true) := by
  by_cases hiq : i = q
  · subst hiq
    have ea := portOccs_of_lt (Cat.plusProgram ws) (p := (Cat.flatAddr ws a, false))
      ((hF ws hb a (by omega) i hi).2.2 ha)
    intro h; rw [ea] at h; simp at h
  · exact (occ_dual_true hF hb hi hq hiq hn hlen kd).mpr

end Laws

section OccsSup

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (W : WordProgram) (q : ℕ)

/-- **The occurrences below a stack lie in its node**: with the stack on the node `P`, the atoms `L` of the near side
have as many letters as `P` and their occurrences lie in the dual of `P`, the atoms `R` of the far side as many
letters as `P` and their occurrences lie in `P`. -/
def OccCtxSup (acc : Option ℕ) (L R : List PAtom) : Prop :=
  ∀ P, acc = some P → patomsFlen Cat W L = plusLen Cat W P ∧ patomsFlen Cat W R = plusLen Cat W P ∧
    (∀ kd, kd ∈ atomOccs Cat W q L 0 →
      kd ∈ portOccs (Cat.plusProgram W) (Cat.flatAddr W q) (Cat.flatAddr W P, true)) ∧
    (∀ kd, kd ∈ atomOccs Cat W q R 0 →
      kd ∈ portOccs (Cat.plusProgram W) (Cat.flatAddr W q) (Cat.flatAddr W P, false))

/-- **The occurrences of the atoms of an item lie in it.** -/
def OccTokSup (tk : CTok × List PAtom) : Prop :=
  ∀ it, tk.1 = .item it → ∀ kd, kd ∈ atomOccs Cat W q tk.2 0 →
    kd ∈ portOccs (Cat.plusProgram W) (Cat.flatAddr W q) (Cat.flatAddr W it.node, itemFlag it false)

variable {Cat W q}

/-- **A crossing below the stack**: its near side joins `L`, its far side `R`. -/
theorem occCtxSup_cross (hF : Cat.FlatCat) (hBW : Backward W) {s₁ : WordProgram} {acc : Option ℕ}
    {L R : List PAtom} (key p : ℕ) (inv : Bool) (hqW : q < W.length) (hp : p < s₁.length)
    (hacc : ∀ P, acc = some P → P < s₁.length) (hW : ∃ more, W = (pushNode s₁ acc p inv).2 ++ more)
    (hLR : acc = none → L = [] ∧ R = []) (h : OccCtxSup Cat W q acc L R) :
    OccCtxSup Cat W q (some (pushNode s₁ acc p inv).1) (L ++ [.old ⟨key, some false, p⟩ inv])
      ([.old ⟨key, some true, p⟩ inv] ++ R) := by
  obtain ⟨more, hWm⟩ := hW
  have hlen : s₁.length ≤ W.length := by
    rw [hWm]; cases acc <;> cases inv <;> simp [pushNode]
  have hpW : p < W.length := by omega
  have fN := flen_old_cross Cat W key p false inv hpW
  have fF := flen_old_cross Cat W key p true inv hpW
  intro P' hP'
  rcases acc with _ | P <;> cases inv
  · obtain ⟨rfl, rfl⟩ := hLR rfl
    simp only [pushNode, Option.some.injEq] at hP' hWm
    subst hP'
    refine ⟨?_, ?_, fun kd hk => ?_, fun kd hk => ?_⟩
    · rw [List.nil_append, patomsFlen_single, fN]
    · rw [List.append_nil, patomsFlen_single, fF]
    · rwa [List.nil_append, mem_atomOccs_single Cat W q p true
        (rfl : (PAtom.old ⟨key, some false, p⟩ false).port = some (p, true))] at hk
    · rwa [List.append_nil, mem_atomOccs_single Cat W q p false
        (rfl : (PAtom.old ⟨key, some true, p⟩ false).port = some (p, false))] at hk
  · obtain ⟨rfl, rfl⟩ := hLR rfl
    simp only [pushNode, Option.some.injEq] at hP' hWm
    subst hP'
    have hi : s₁.length < W.length := by rw [hWm]; simp
    have hn : W.getD s₁.length .empty = .dual p := by
      rw [hWm]; simp
    have hl : plusLen Cat W s₁.length = plusLen Cat W p := plusLen_dual hi hp hn
    refine ⟨?_, ?_, fun kd hk => ?_, fun kd hk => ?_⟩
    · rw [List.nil_append, patomsFlen_single, fN, hl]
    · rw [List.append_nil, patomsFlen_single, fF, hl]
    · rw [List.nil_append, mem_atomOccs_single Cat W q p false
        (rfl : (PAtom.old ⟨key, some false, p⟩ true).port = some (p, false))] at hk
      exact occ_dual_true_sup hF hBW hi hqW hp hn hl kd hk
    · rw [List.append_nil, mem_atomOccs_single Cat W q p true
        (rfl : (PAtom.old ⟨key, some true, p⟩ true).port = some (p, true))] at hk
      exact occ_dual_false_sup hF hBW hi hqW hp hn kd hk
  · obtain ⟨hLl, hRl, hLo, hRo⟩ := h P rfl
    have hP := hacc P rfl
    simp only [pushNode, Option.some.injEq] at hP' hWm
    subst hP'
    have hi : s₁.length < W.length := by rw [hWm]; simp
    have hn : W.getD s₁.length .empty = .cat p P := by
      rw [hWm]; simp
    have hl : plusLen Cat W s₁.length = plusLen Cat W p + plusLen Cat W P := plusLen_cat hi hp hP hn
    refine ⟨?_, ?_, fun kd hk => ?_, fun kd hk => ?_⟩
    · rw [patomsFlen_append, patomsFlen_single, fN, hLl, hl, Nat.add_comm]
    · rw [patomsFlen_append, patomsFlen_single, fF, hRl, hl]
    · rw [mem_atomOccs_append, hLl,
        mem_atomOccs_single Cat W q p true (rfl : (PAtom.old ⟨key, some false, p⟩ false).port = some (p, true))] at hk
      exact occ_cat_true_sup hF hBW hi hqW hp hP hn hl kd (hk.imp (hLo kd) id)
    · rw [mem_atomOccs_append, patomsFlen_single, fF,
        mem_atomOccs_single Cat W q p false (rfl : (PAtom.old ⟨key, some true, p⟩ false).port = some (p, false))] at hk
      exact occ_cat_false_sup hF hBW hi hqW hp hP hn kd (hk.imp id fun h' => ⟨h'.1, hRo _ h'.2⟩)
  · obtain ⟨hLl, hRl, hLo, hRo⟩ := h P rfl
    have hP := hacc P rfl
    simp only [pushNode, Option.some.injEq] at hP' hWm
    subst hP'
    have hi0 : s₁.length < W.length := by rw [hWm]; simp
    have hi1 : s₁.length + 1 < W.length := by rw [hWm]; simp
    have hn0 : W.getD s₁.length .empty = .dual p := by
      rw [hWm]; simp
    have hn1 : W.getD (s₁.length + 1) .empty = .cat s₁.length P := by
      rw [hWm]; simp
    have hl0 : plusLen Cat W s₁.length = plusLen Cat W p := plusLen_dual hi0 hp hn0
    have hl1 : plusLen Cat W (s₁.length + 1) = plusLen Cat W s₁.length + plusLen Cat W P :=
      plusLen_cat hi1 (by omega) (by omega) hn1
    refine ⟨?_, ?_, fun kd hk => ?_, fun kd hk => ?_⟩
    · rw [patomsFlen_append, patomsFlen_single, fN, hLl, hl1, hl0, Nat.add_comm]
    · rw [patomsFlen_append, patomsFlen_single, fF, hRl, hl1, hl0]
    · rw [mem_atomOccs_append, hLl,
        mem_atomOccs_single Cat W q p false (rfl : (PAtom.old ⟨key, some false, p⟩ true).port = some (p, false))] at hk
      exact occ_cat_true_sup hF hBW hi1 hqW (by omega) (by omega) hn1 hl1 kd
        (hk.imp (hLo kd) fun h' => ⟨h'.1, occ_dual_true_sup hF hBW hi0 hqW hp hn0 hl0 _ h'.2⟩)
    · rw [mem_atomOccs_append, patomsFlen_single, fF,
        mem_atomOccs_single Cat W q p true (rfl : (PAtom.old ⟨key, some true, p⟩ true).port = some (p, true))] at hk
      refine occ_cat_false_sup hF hBW hi1 hqW (by omega) (by omega) hn1 kd ?_
      rw [hl0]
      exact hk.imp (occ_dual_false_sup hF hBW hi0 hqW hp hn0 kd) fun h' => ⟨h'.1, hRo _ h'.2⟩

/-- **An absorbed readout leaf**: the occurrences of the near side of the stack, of its own string and of the far side
lie in the node of the leaf. -/
theorem occSup_readout (hF : Cat.FlatCat) (hBW : Backward W) {s₁ : WordProgram} {L R : List PAtom} {P key z : ℕ}
    (hqW : q < W.length) (hP : P < s₁.length) (hz : z < s₁.length)
    (hW : ∃ more, W = s₁ ++ absorbNodes s₁ P z false ++ more) (h : OccCtxSup Cat W q (some P) L R)
    (kd : ℕ × Bool) (hk : kd ∈ atomOccs Cat W q (L ++ [.old ⟨key, none, z⟩ false] ++ R) 0) :
    kd ∈ portOccs (Cat.plusProgram W) (Cat.flatAddr W q) (Cat.flatAddr W (s₁.length + 2), false) := by
  obtain ⟨hLl, -, hLo, hRo⟩ := h P rfl
  obtain ⟨more, hWm⟩ := hW
  have hi0 : s₁.length < W.length := by rw [hWm]; simp [absorbNodes]
  have hi1 : s₁.length + 1 < W.length := by rw [hWm]; simp [absorbNodes]
  have hi2 : s₁.length + 2 < W.length := by rw [hWm]; simp [absorbNodes]
  have hzW : z < W.length := by omega
  have hn0 : W.getD s₁.length .empty = .dual P := by
    rw [hWm]; simp [absorbNodes]
  have hn1 : W.getD (s₁.length + 1) .empty = .cat s₁.length z := by
    rw [hWm]; simp [absorbNodes]
  have hn2 : W.getD (s₁.length + 2) .empty = .cat (s₁.length + 1) P := by
    rw [hWm]; simp [absorbNodes]
  have hl0 : plusLen Cat W s₁.length = plusLen Cat W P := plusLen_dual hi0 hP hn0
  have hl1 : plusLen Cat W (s₁.length + 1) = plusLen Cat W s₁.length + plusLen Cat W z :=
    plusLen_cat hi1 (by omega) (by omega) hn1
  have fo := flen_old_read Cat W key z hzW
  rw [mem_atomOccs_append Cat W q (L ++ [PAtom.old ⟨key, none, z⟩ false]) R,
    mem_atomOccs_append Cat W q L [PAtom.old ⟨key, none, z⟩ false], patomsFlen_append, patomsFlen_single, hLl, fo,
    mem_atomOccs_single Cat W q z false (rfl : (PAtom.old ⟨key, none, z⟩ false).port = some (z, false))] at hk
  refine occ_cat_false_sup hF hBW hi2 hqW (by omega) (by omega) hn2 kd ?_
  rw [hl1, hl0]
  rcases hk with (h' | ⟨h1, h2⟩) | ⟨h1, h2⟩
  · exact .inl (occ_cat_false_sup hF hBW hi1 hqW (by omega) (by omega) hn1 kd
      (.inl (occ_dual_false_sup hF hBW hi0 hqW hP hn0 kd (hLo kd h'))))
  · refine .inl (occ_cat_false_sup hF hBW hi1 hqW (by omega) (by omega) hn1 kd (.inr ?_))
    rw [hl0]; exact ⟨h1, h2⟩
  · exact .inr ⟨h1, hRo _ h2⟩

/-- **The first half of the cup ends the first chain**: its occurrences lie in `P`. -/
theorem occCtxSup_halfA {acc : Option ℕ} {L R : List PAtom} (S : List CAtom)
    (hacc : ∀ P, acc = some P → P < W.length) (h : OccCtxSup Cat W q acc L R) :
    OccCtxSup Cat W q acc L (cupHalfA S acc) := by
  intro P hP
  subst hP
  obtain ⟨hLl, -, hLo, -⟩ := h P rfl
  refine ⟨hLl, ?_, hLo, fun kd hk => ?_⟩
  · rw [cupHalfA, patomsFlen_single, flen_cupA Cat W P S (hacc P rfl)]
  · rwa [cupHalfA, mem_atomOccs_single Cat W q P false (rfl : (PAtom.cupA P S).port = some (P, false))] at hk

/-- **The second half of the cup starts the next chain**: its occurrences lie in the dual of `P`. -/
theorem occCtxSup_halfB {acc : Option ℕ} {L R : List PAtom} (S : List CAtom)
    (hacc : ∀ P, acc = some P → P < W.length) (h : OccCtxSup Cat W q acc L R) :
    OccCtxSup Cat W q acc (cupHalfB S acc) R := by
  intro P hP
  subst hP
  obtain ⟨-, hRl, -, hRo⟩ := h P rfl
  refine ⟨?_, hRl, fun kd hk => ?_, hRo⟩
  · rw [cupHalfB, patomsFlen_single, flen_cupB Cat W P S (hacc P rfl)]
  · rwa [cupHalfB, mem_atomOccs_single Cat W q P true (rfl : (PAtom.cupB P S).port = some (P, true))] at hk

variable (Cat W q)

mutual
/-- **The occurrences of the atoms of every item of the cleared tree lie in the item.** -/
theorem RTree.ptoks_occsSup (hF : Cat.FlatCat) (hBW : Backward W) : ∀ (t : RTree) (acc : Option ℕ) (s : BState)
    (S : List CAtom) (L R : List PAtom),
    Backward s.1 → t.NodesBelow s.1.length → (∀ P, acc = some P → P < s.1.length) →
    (∃ more, W = (t.bare acc s).2.1 ++ more) → q < W.length → (acc = none → L = [] ∧ R = []) →
    OccCtxSup Cat W q acc L R → ∀ tk ∈ t.ptoks S L R acc s, OccTokSup Cat W q tk
  | .equality .nil, none, _, _, _, _, _, _, _, _, _, _, _ => by simp [RTree.ptoks]
  | .equality .nil, some P, s, S, L, R, _, _, _, _, _, _, h => by
    obtain ⟨-, -, hLo, hRo⟩ := h P rfl
    intro tk htk it hit
    simp only [RTree.ptoks, List.mem_cons, List.not_mem_nil, or_false] at htk
    rcases htk with rfl | rfl <;> simp only [CTok.item.injEq] at hit <;> subst hit
    · exact hLo
    · exact hRo
  | .equality (.cons t rest), acc, s, S, L, R, hB, hn, hacc, hW, hq, hLR, h => by
    rw [RTree.bare_equality_cons] at hW
    rw [RTree.ptoks]
    exact RForest.ptoks_occsSup hF hBW (.cons t rest) acc s S L R hB hn hacc hW hq hLR h
  | .crossing key p inv c, acc, s, S, L, R, hB, hn, hacc, hW, hq, hLR, h => by
    obtain ⟨hpe, hB₁, hlt, -, -⟩ := pushNode_spec hB acc inv hn.1 hacc
    have hl : s.1.length ≤ (pushNode s.1 acc p inv).2.length := by obtain ⟨m, hm⟩ := hpe; rw [hm]; simp
    rw [RTree.bare_crossing] at hW
    have hc := RTree.bare_ext c (some (pushNode s.1 acc p inv).1) ((pushNode s.1 acc p inv).2, s.2) hB₁
      (RTree.nodesBelow_mono hl c hn.2) (fun P hP => by cases hP; exact hlt)
    have hW₁ : ∃ more, W = (pushNode s.1 acc p inv).2 ++ more := ext_trans hW hc.2.1
    rw [RTree.ptoks]
    exact RTree.ptoks_occsSup hF hBW c _ _ _ _ _ hB₁ (RTree.nodesBelow_mono hl c hn.2)
      (fun P hP => by cases hP; exact hlt) hW hq (fun h => by cases h)
      (occCtxSup_cross hF hBW key p inv hq hn.1 hacc hW₁ hLR h)
  | .readout key k z d, none, s, S, L, R, _, _, _, _, _, _, _ => by
    intro tk htk it hit
    simp only [RTree.ptoks, List.mem_singleton] at htk
    subst htk; simp only [CTok.item.injEq] at hit; subst hit
    exact fun kd => (mem_atomOccs_single Cat W q z false
      (rfl : (PAtom.old ⟨key, none, z⟩ false).port = some (z, false)) kd).mp
  | .readout key k z d, some P, s, S, L, R, _, hn, hacc, hW, hq, _, h => by
    have hP := hacc P rfl
    have hz : z < s.1.length := hn
    simp only [RTree.bare] at hW
    intro tk htk it hit
    simp only [RTree.ptoks, List.mem_singleton] at htk
    subst htk; simp only [CTok.item.injEq] at hit; subst hit
    exact occSup_readout hF hBW hq hP hz hW h
  | .corner c, none, _, _, _, _, _, _, _, _, _, _, _ => by
    intro tk htk it hit
    simp only [RTree.ptoks, List.mem_singleton] at htk
    subst htk; simp at hit
  | .corner c, some P, s, S, L, R, _, _, _, _, _, _, h => by
    obtain ⟨-, -, hLo, hRo⟩ := h P rfl
    intro tk htk it hit
    simp only [RTree.ptoks, List.mem_cons, List.not_mem_nil, or_false] at htk
    rcases htk with rfl | rfl | rfl <;> simp only [CTok.item.injEq, reduceCtorEq] at hit
    · subst hit; exact hLo
    · subst hit; exact hRo

/-- The occurrences of the atoms of every item of the cleared forest lie in the item. -/
theorem RForest.ptoks_occsSup (hF : Cat.FlatCat) (hBW : Backward W) : ∀ (cs : RForest) (acc : Option ℕ)
    (s : BState) (S : List CAtom) (L R : List PAtom),
    Backward s.1 → cs.NodesBelow s.1.length → (∀ P, acc = some P → P < s.1.length) →
    (∃ more, W = (cs.bare acc s).2.1 ++ more) → q < W.length → (acc = none → L = [] ∧ R = []) →
    OccCtxSup Cat W q acc L R → ∀ tk ∈ cs.ptoks S L R acc s, OccTokSup Cat W q tk
  | .nil, _, _, _, _, _, _, _, _, _, _, _, _ => by simp [RForest.ptoks]
  | .cons t .nil, acc, s, S, L, R, hB, hn, hacc, hW, hq, hLR, h => by
    rw [RForest.bare_cons] at hW
    simp only [RForest.bare] at hW
    rw [RForest.ptoks]
    exact RTree.ptoks_occsSup hF hBW t acc s S L R hB hn.1 hacc hW hq hLR h
  | .cons t (.cons t' rest), acc, s, S, L, R, hB, hn, hacc, hW, hq, hLR, h => by
    rw [RForest.bare_cons] at hW
    obtain ⟨hB₁, hm₁, -⟩ := RTree.bare_ext t acc s hB hn.1 hacc
    have hl₁ : s.1.length ≤ (t.bare acc s).2.1.length := by obtain ⟨m, hm⟩ := hm₁; rw [hm]; simp
    have hrest := RForest.bare_ext (.cons t' rest) acc (t.bare acc s).2 hB₁ (RForest.nodesBelow_mono hl₁ _ hn.2)
      (fun P hP => by have := hacc P hP; omega)
    have hWt : ∃ more, W = (t.bare acc s).2.1 ++ more := ext_trans hW hrest.2.1
    have hW₀ : ∃ more, W = s.1 ++ more := ext_trans hWt hm₁
    have hWl : s.1.length ≤ W.length := by obtain ⟨m, hm⟩ := hW₀; rw [hm]; simp
    have haccW : ∀ P, acc = some P → P < W.length := fun P hP => by have := hacc P hP; omega
    intro tk htk
    rw [RForest.ptoks] at htk
    simp only [List.mem_append, List.mem_cons] at htk
    rcases htk with htk | rfl | htk
    · exact RTree.ptoks_occsSup hF hBW t acc s S L _ hB hn.1 hacc hWt hq (fun e => ⟨(hLR e).1, by subst e; rfl⟩)
        (occCtxSup_halfA S haccW h) tk htk
    · intro it hit; cases hit
    · exact RForest.ptoks_occsSup hF hBW (.cons t' rest) acc (t.bare acc s).2 S _ R hB₁
        (RForest.nodesBelow_mono hl₁ _ hn.2) (fun P hP => by have := hacc P hP; omega) hW hq
        (fun e => ⟨by subst e; rfl, (hLR e).2⟩) (occCtxSup_halfB S haccW h) tk htk
end

end OccsSup

/-- **Every occurrence in the atoms of a token is an occurrence in its item** (Theorem 14.10, Lemma 14.23): for
every node of the program after the clearing, new or old, an occurrence in an atom of a token of the cleared tree, at
its port and moved past the letters of the atoms before it, is an occurrence in the node of the item of the token,
read with the flag of its side. -/
theorem hubTok_occsSup {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) {letters : List ℕ} {r : Record}
    {x ρ : ℕ} {ch : List RTree} {gp : List (Option ℕ)} {ws : WordProgram} (hF : Cat.FlatCat) (hs : ClearSpot r x)
    (hS : StageInv K letters r) (hd : r.clearData x = some (ρ, ch, gp, ws)) : HubOccsSup Cat r x ws := by
  intro itN Ch h q hq kd hk
  obtain ⟨-, -, -, rfl⟩ := Record.clearData_parts hs.hub_lt hd
  obtain ⟨-, hn, -, -, -⟩ := cvTree_facts hs hS
  have hbe := RTree.bare_ext (r.cvTree x) none r.cvState hS.backward hn (fun _ h => by cases h)
  exact RTree.ptoks_occsSup Cat _ q hF hbe.1 (r.cvTree x) none r.cvState [] [] [] hS.backward hn
    (fun _ h => by cases h) ⟨[], by simp⟩ hq (fun _ => ⟨rfl, rfl⟩) (fun _ h => by cases h) _ h itN rfl kd hk

end SymPlGH.Paper.Section14Record
