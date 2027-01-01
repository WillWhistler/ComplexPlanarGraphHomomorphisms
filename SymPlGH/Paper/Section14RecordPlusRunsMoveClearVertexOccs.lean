module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexOccDefs
public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormMergeOcc

/-!
# The occurrences of an old node in an item of the cleared tree (Theorem 14.10, Lemma 14.23)

The occurrences of an old node `q` in the node of an item of the chains of the clearing, read with the flag of its
side (`itemFlag`), are those of the atoms the item spells, each read at its port and moved past the letters of the
atoms before it (`hubTok_occs`).

Below a stack with the node `P`, the near side of a crossing spells the atoms `L` and the far side the atoms `R`; the
occurrences in the dual of `P` are those of `L`, the occurrences in `P` those of `R` (`OccCtx`). A crossing below the
stack writes a concatenation (through a dual for the inverse passage) whose occurrences are, by the occurrences of a
node in a concatenation and in a dual of the program of the expansion (`PlusCatalogue.FlatCat`), those of the
crossing and of the stack (`occCtx_cross`); an absorbed readout leaf reads the near side, its string and the far side
(`occ_readout`); at a gap between two chains the halves of the cup read `P` and its dual (`occCtx_halfA`,
`occCtx_halfB`). The new nodes all lie after the old node `q`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Occs

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (W : WordProgram) (q : ℕ)

theorem atomOccs_off : ∀ (A : List PAtom) (off : ℕ),
    atomOccs Cat W q A off = (atomOccs Cat W q A 0).map fun kd => (off + kd.1, kd.2)
  | [], _ => rfl
  | a :: A, off => by
    rw [atomOccs, atomOccs, atomOccs_off A (off + a.flen Cat W), atomOccs_off A (0 + a.flen Cat W)]
    simp only [List.map_append, List.map_map, Function.comp_def, Nat.zero_add, Nat.add_assoc]
    congr 1
    split <;> simp

theorem mem_atomOccs_off (A : List PAtom) (off : ℕ) (kd : ℕ × Bool) :
    kd ∈ atomOccs Cat W q A off ↔ off ≤ kd.1 ∧ (kd.1 - off, kd.2) ∈ atomOccs Cat W q A 0 := by
  rw [atomOccs_off, List.mem_map]
  constructor
  · rintro ⟨kd', h, rfl⟩
    simpa using h
  · rintro ⟨hle, h⟩
    refine ⟨_, h, ?_⟩
    obtain ⟨k, d⟩ := kd
    simp only [Prod.mk.injEq, and_true] at hle ⊢
    omega

theorem atomOccs_append : ∀ (A B : List PAtom) (off : ℕ),
    atomOccs Cat W q (A ++ B) off = atomOccs Cat W q A off ++ atomOccs Cat W q B (off + patomsFlen Cat W A)
  | [], B, off => by simp [atomOccs, patomsFlen_nil]
  | a :: A, B, off => by
    rw [List.cons_append, atomOccs, atomOccs, atomOccs_append A B, patomsFlen_cons, List.append_assoc,
      Nat.add_assoc]

theorem mem_atomOccs_append (A B : List PAtom) (kd : ℕ × Bool) :
    kd ∈ atomOccs Cat W q (A ++ B) 0 ↔ kd ∈ atomOccs Cat W q A 0 ∨
      (patomsFlen Cat W A ≤ kd.1 ∧ (kd.1 - patomsFlen Cat W A, kd.2) ∈ atomOccs Cat W q B 0) := by
  rw [atomOccs_append, List.mem_append, Nat.zero_add, mem_atomOccs_off Cat W q B]

theorem mem_atomOccs_single {a : PAtom} (P : ℕ) (b : Bool) (h : a.port = some (P, b)) (kd : ℕ × Bool) :
    kd ∈ atomOccs Cat W q [a] 0 ↔ kd ∈ portOccs (Cat.plusProgram W) (Cat.flatAddr W q) (Cat.flatAddr W P, b) := by
  simp [atomOccs, h]

theorem flatW_word_length {p : ℕ} (hp : p < W.length) : (Cat.flatW (W.word p)).length = plusLen Cat W p := by
  unfold plusLen; rw [Cat.word_flatAddr W p hp]; rfl

theorem patomsFlen_single (a : PAtom) : patomsFlen Cat W [a] = a.flen Cat W := by
  rw [patomsFlen_cons, patomsFlen_nil, Nat.add_zero]

theorem flen_old_cross (key p : ℕ) (b inv : Bool) (hp : p < W.length) :
    (PAtom.old ⟨key, some b, p⟩ inv).flen Cat W = plusLen Cat W p :=
  (flen_old_side Cat W key p b inv).trans (flatW_word_length Cat W hp)

theorem flen_old_read (key z : ℕ) (hz : z < W.length) :
    (PAtom.old ⟨key, none, z⟩ false).flen Cat W = plusLen Cat W z :=
  flatW_word_length Cat W hz

theorem flen_cupA (P : ℕ) (S : List CAtom) (hP : P < W.length) : (PAtom.cupA P S).flen Cat W = plusLen Cat W P :=
  flatW_word_length Cat W hP

theorem flen_cupB (P : ℕ) (S : List CAtom) (hP : P < W.length) : (PAtom.cupB P S).flen Cat W = plusLen Cat W P := by
  rw [← flatW_word_length Cat W hP]
  exact flatW_dualWord_length Cat (W.word P)

/-- **The occurrences below a stack**: with the stack on the node `P`, the atoms `L` of the near side have as many
letters as `P` and the occurrences of the dual of `P`, the atoms `R` of the far side as many letters as `P` and the
occurrences of `P`. -/
def OccCtx (acc : Option ℕ) (L R : List PAtom) : Prop :=
  ∀ P, acc = some P → patomsFlen Cat W L = plusLen Cat W P ∧ patomsFlen Cat W R = plusLen Cat W P ∧
    (∀ kd, kd ∈ portOccs (Cat.plusProgram W) (Cat.flatAddr W q) (Cat.flatAddr W P, true) ↔
      kd ∈ atomOccs Cat W q L 0) ∧
    (∀ kd, kd ∈ portOccs (Cat.plusProgram W) (Cat.flatAddr W q) (Cat.flatAddr W P, false) ↔
      kd ∈ atomOccs Cat W q R 0)

/-- **An item reads the occurrences of its atoms.** -/
def OccTok (tk : CTok × List PAtom) : Prop :=
  ∀ it, tk.1 = .item it → ∀ kd,
    kd ∈ portOccs (Cat.plusProgram W) (Cat.flatAddr W q) (Cat.flatAddr W it.node, itemFlag it false) ↔
      kd ∈ atomOccs Cat W q tk.2 0

variable {Cat W q}

/-- **A crossing below the stack**: its near side joins `L`, its far side `R`. -/
theorem occCtx_cross (hF : Cat.FlatCat) (hBW : Backward W) {s₁ : WordProgram} {acc : Option ℕ}
    {L R : List PAtom} (key p : ℕ) (inv : Bool) (hq : q < s₁.length) (hp : p < s₁.length)
    (hacc : ∀ P, acc = some P → P < s₁.length) (hW : ∃ more, W = (pushNode s₁ acc p inv).2 ++ more)
    (hLR : acc = none → L = [] ∧ R = []) (h : OccCtx Cat W q acc L R) :
    OccCtx Cat W q (some (pushNode s₁ acc p inv).1) (L ++ [.old ⟨key, some false, p⟩ inv])
      ([.old ⟨key, some true, p⟩ inv] ++ R) := by
  obtain ⟨more, hWm⟩ := hW
  have hlen : s₁.length ≤ W.length := by
    rw [hWm]; cases acc <;> cases inv <;> simp [pushNode]
  have hpW : p < W.length := by omega
  have hqW : q < W.length := by omega
  have fN := flen_old_cross Cat W key p false inv hpW
  have fF := flen_old_cross Cat W key p true inv hpW
  intro P' hP'
  rcases acc with _ | P <;> cases inv
  · obtain ⟨rfl, rfl⟩ := hLR rfl
    simp only [pushNode, Option.some.injEq] at hP' hWm
    subst hP'
    refine ⟨?_, ?_, fun kd => ?_, fun kd => ?_⟩
    · rw [List.nil_append, patomsFlen_single, fN]
    · rw [List.append_nil, patomsFlen_single, fF]
    · rw [List.nil_append, mem_atomOccs_single Cat W q p true (rfl : (PAtom.old ⟨key, some false, p⟩ false).port = some (p, true))]
    · rw [List.append_nil, mem_atomOccs_single Cat W q p false (rfl : (PAtom.old ⟨key, some true, p⟩ false).port = some (p, false))]
  · obtain ⟨rfl, rfl⟩ := hLR rfl
    simp only [pushNode, Option.some.injEq] at hP' hWm
    subst hP'
    have hi : s₁.length < W.length := by rw [hWm]; simp
    have hiq : s₁.length ≠ q := by omega
    have hn : W.getD s₁.length .empty = .dual p := by
      rw [hWm]; simp
    have hl : plusLen Cat W s₁.length = plusLen Cat W p := plusLen_dual hi hp hn
    refine ⟨?_, ?_, fun kd => ?_, fun kd => ?_⟩
    · rw [List.nil_append, patomsFlen_single, fN, hl]
    · rw [List.append_nil, patomsFlen_single, fF, hl]
    · rw [List.nil_append, mem_atomOccs_single Cat W q p false (rfl : (PAtom.old ⟨key, some false, p⟩ true).port = some (p, false))]
      exact occ_dual_true hF hBW hi hqW hiq hn hl kd
    · rw [List.append_nil, mem_atomOccs_single Cat W q p true (rfl : (PAtom.old ⟨key, some true, p⟩ true).port = some (p, true))]
      exact occ_dual_false hF hBW hi hqW hiq hn kd
  · obtain ⟨hLl, hRl, hLo, hRo⟩ := h P rfl
    have hP := hacc P rfl
    simp only [pushNode, Option.some.injEq] at hP' hWm
    subst hP'
    have hi : s₁.length < W.length := by rw [hWm]; simp
    have hiq : s₁.length ≠ q := by omega
    have hn : W.getD s₁.length .empty = .cat p P := by
      rw [hWm]; simp
    have hl : plusLen Cat W s₁.length = plusLen Cat W p + plusLen Cat W P := plusLen_cat hi hp hP hn
    refine ⟨?_, ?_, fun kd => ?_, fun kd => ?_⟩
    · rw [patomsFlen_append, patomsFlen_single, fN, hLl, hl, Nat.add_comm]
    · rw [patomsFlen_append, patomsFlen_single, fF, hRl, hl]
    · rw [occ_cat_true hF hBW hi hqW hiq hn hl kd, mem_atomOccs_append, hLl,
        mem_atomOccs_single Cat W q p true (rfl : (PAtom.old ⟨key, some false, p⟩ false).port = some (p, true)), ← hLo]
    · rw [occ_cat_false hF hBW hi hqW hiq hn kd, mem_atomOccs_append, patomsFlen_single, fF,
        mem_atomOccs_single Cat W q p false (rfl : (PAtom.old ⟨key, some true, p⟩ false).port = some (p, false)), ← hRo]
  · obtain ⟨hLl, hRl, hLo, hRo⟩ := h P rfl
    have hP := hacc P rfl
    simp only [pushNode, Option.some.injEq] at hP' hWm
    subst hP'
    have hi0 : s₁.length < W.length := by rw [hWm]; simp
    have hi1 : s₁.length + 1 < W.length := by rw [hWm]; simp
    have hiq0 : s₁.length ≠ q := by omega
    have hiq1 : s₁.length + 1 ≠ q := by omega
    have hn0 : W.getD s₁.length .empty = .dual p := by
      rw [hWm]; simp
    have hn1 : W.getD (s₁.length + 1) .empty = .cat s₁.length P := by
      rw [hWm]; simp
    have hl0 : plusLen Cat W s₁.length = plusLen Cat W p := plusLen_dual hi0 hp hn0
    have hl1 : plusLen Cat W (s₁.length + 1) = plusLen Cat W s₁.length + plusLen Cat W P :=
      plusLen_cat hi1 (by omega) (by omega) hn1
    refine ⟨?_, ?_, fun kd => ?_, fun kd => ?_⟩
    · rw [patomsFlen_append, patomsFlen_single, fN, hLl, hl1, hl0, Nat.add_comm]
    · rw [patomsFlen_append, patomsFlen_single, fF, hRl, hl1, hl0]
    · rw [occ_cat_true hF hBW hi1 hqW hiq1 hn1 hl1 kd,
        occ_dual_true hF hBW hi0 hqW hiq0 hn0 hl0 (kd.1 - plusLen Cat W P, kd.2), mem_atomOccs_append, hLl,
        mem_atomOccs_single Cat W q p false (rfl : (PAtom.old ⟨key, some false, p⟩ true).port = some (p, false)), ← hLo]
    · rw [occ_cat_false hF hBW hi1 hqW hiq1 hn1 kd, occ_dual_false hF hBW hi0 hqW hiq0 hn0 kd, hl0,
        mem_atomOccs_append, patomsFlen_single, fF,
        mem_atomOccs_single Cat W q p true (rfl : (PAtom.old ⟨key, some true, p⟩ true).port = some (p, true)), ← hRo]

/-- **An absorbed readout leaf** reads the near side of the stack, its own string and the far side. -/
theorem occ_readout (hF : Cat.FlatCat) (hBW : Backward W) {s₁ : WordProgram} {L R : List PAtom} {P key z : ℕ}
    (hq : q < s₁.length) (hP : P < s₁.length) (hz : z < s₁.length)
    (hW : ∃ more, W = s₁ ++ absorbNodes s₁ P z false ++ more) (h : OccCtx Cat W q (some P) L R)
    (kd : ℕ × Bool) :
    kd ∈ portOccs (Cat.plusProgram W) (Cat.flatAddr W q) (Cat.flatAddr W (s₁.length + 2), false) ↔
      kd ∈ atomOccs Cat W q (L ++ [.old ⟨key, none, z⟩ false] ++ R) 0 := by
  obtain ⟨hLl, -, hLo, hRo⟩ := h P rfl
  obtain ⟨more, hWm⟩ := hW
  have hi0 : s₁.length < W.length := by rw [hWm]; simp [absorbNodes]
  have hi1 : s₁.length + 1 < W.length := by rw [hWm]; simp [absorbNodes]
  have hi2 : s₁.length + 2 < W.length := by rw [hWm]; simp [absorbNodes]
  have hqW : q < W.length := by omega
  have hzW : z < W.length := by omega
  have hiq0 : s₁.length ≠ q := by omega
  have hiq1 : s₁.length + 1 ≠ q := by omega
  have hiq2 : s₁.length + 2 ≠ q := by omega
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
  rw [occ_cat_false hF hBW hi2 hqW hiq2 hn2 kd, occ_cat_false hF hBW hi1 hqW hiq1 hn1 kd,
    occ_dual_false hF hBW hi0 hqW hiq0 hn0 kd, hl1, hl0,
    mem_atomOccs_append Cat W q (L ++ [PAtom.old ⟨key, none, z⟩ false]) R,
    mem_atomOccs_append Cat W q L [PAtom.old ⟨key, none, z⟩ false], patomsFlen_append, patomsFlen_single, hLl, fo,
    mem_atomOccs_single Cat W q z false (rfl : (PAtom.old ⟨key, none, z⟩ false).port = some (z, false)), ← hLo, ← hRo]

/-- **The first half of the cup ends the first chain**: it reads `P`. -/
theorem occCtx_halfA {acc : Option ℕ} {L R : List PAtom} (S : List CAtom) (hacc : ∀ P, acc = some P → P < W.length)
    (h : OccCtx Cat W q acc L R) : OccCtx Cat W q acc L (cupHalfA S acc) := by
  intro P hP
  subst hP
  obtain ⟨hLl, -, hLo, -⟩ := h P rfl
  refine ⟨hLl, ?_, hLo, fun kd => ?_⟩
  · rw [cupHalfA, patomsFlen_single, flen_cupA Cat W P S (hacc P rfl)]
  · rw [cupHalfA, mem_atomOccs_single Cat W q P false (rfl : (PAtom.cupA P S).port = some (P, false))]

/-- **The second half of the cup starts the next chain**: it reads the dual of `P`. -/
theorem occCtx_halfB {acc : Option ℕ} {L R : List PAtom} (S : List CAtom) (hacc : ∀ P, acc = some P → P < W.length)
    (h : OccCtx Cat W q acc L R) : OccCtx Cat W q acc (cupHalfB S acc) R := by
  intro P hP
  subst hP
  obtain ⟨-, hRl, -, hRo⟩ := h P rfl
  refine ⟨?_, hRl, fun kd => ?_, hRo⟩
  · rw [cupHalfB, patomsFlen_single, flen_cupB Cat W P S (hacc P rfl)]
  · rw [cupHalfB, mem_atomOccs_single Cat W q P true (rfl : (PAtom.cupB P S).port = some (P, true))]

variable (Cat W q)

mutual
/-- **Every item of the cleared tree reads the occurrences of its atoms.** -/
theorem RTree.ptoks_occs (hF : Cat.FlatCat) (hBW : Backward W) : ∀ (t : RTree) (acc : Option ℕ) (s : BState)
    (S : List CAtom) (L R : List PAtom),
    Backward s.1 → t.NodesBelow s.1.length → (∀ P, acc = some P → P < s.1.length) →
    (∃ more, W = (t.bare acc s).2.1 ++ more) → q < s.1.length → (acc = none → L = [] ∧ R = []) →
    OccCtx Cat W q acc L R → ∀ tk ∈ t.ptoks S L R acc s, OccTok Cat W q tk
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
    exact RForest.ptoks_occs hF hBW (.cons t rest) acc s S L R hB hn hacc hW hq hLR h
  | .crossing key p inv c, acc, s, S, L, R, hB, hn, hacc, hW, hq, hLR, h => by
    obtain ⟨hpe, hB₁, hlt, -, -⟩ := pushNode_spec hB acc inv hn.1 hacc
    have hl : s.1.length ≤ (pushNode s.1 acc p inv).2.length := by obtain ⟨m, hm⟩ := hpe; rw [hm]; simp
    rw [RTree.bare_crossing] at hW
    have hc := RTree.bare_ext c (some (pushNode s.1 acc p inv).1) ((pushNode s.1 acc p inv).2, s.2) hB₁
      (RTree.nodesBelow_mono hl c hn.2) (fun P hP => by cases hP; exact hlt)
    have hW₁ : ∃ more, W = (pushNode s.1 acc p inv).2 ++ more := ext_trans hW hc.2.1
    rw [RTree.ptoks]
    exact RTree.ptoks_occs hF hBW c _ _ _ _ _ hB₁ (RTree.nodesBelow_mono hl c hn.2)
      (fun P hP => by cases hP; exact hlt) hW (lt_of_lt_of_le hq hl) (fun h => by cases h)
      (occCtx_cross hF hBW key p inv hq hn.1 hacc hW₁ hLR h)
  | .readout key k z d, none, s, S, L, R, _, _, _, _, _, _, _ => by
    intro tk htk it hit
    simp only [RTree.ptoks, List.mem_singleton] at htk
    subst htk; simp only [CTok.item.injEq] at hit; subst hit
    exact fun kd => (mem_atomOccs_single Cat W q z false
      (rfl : (PAtom.old ⟨key, none, z⟩ false).port = some (z, false)) kd).symm
  | .readout key k z d, some P, s, S, L, R, _, hn, hacc, hW, hq, _, h => by
    have hP := hacc P rfl
    have hz : z < s.1.length := hn
    simp only [RTree.bare] at hW
    intro tk htk it hit
    simp only [RTree.ptoks, List.mem_singleton] at htk
    subst htk; simp only [CTok.item.injEq] at hit; subst hit
    exact occ_readout hF hBW hq hP hz hW h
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

/-- Every item of the cleared forest reads the occurrences of its atoms. -/
theorem RForest.ptoks_occs (hF : Cat.FlatCat) (hBW : Backward W) : ∀ (cs : RForest) (acc : Option ℕ) (s : BState)
    (S : List CAtom) (L R : List PAtom),
    Backward s.1 → cs.NodesBelow s.1.length → (∀ P, acc = some P → P < s.1.length) →
    (∃ more, W = (cs.bare acc s).2.1 ++ more) → q < s.1.length → (acc = none → L = [] ∧ R = []) →
    OccCtx Cat W q acc L R → ∀ tk ∈ cs.ptoks S L R acc s, OccTok Cat W q tk
  | .nil, _, _, _, _, _, _, _, _, _, _, _, _ => by simp [RForest.ptoks]
  | .cons t .nil, acc, s, S, L, R, hB, hn, hacc, hW, hq, hLR, h => by
    rw [RForest.bare_cons] at hW
    simp only [RForest.bare] at hW
    rw [RForest.ptoks]
    exact RTree.ptoks_occs hF hBW t acc s S L R hB hn.1 hacc hW hq hLR h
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
    · exact RTree.ptoks_occs hF hBW t acc s S L _ hB hn.1 hacc hWt hq (fun e => ⟨(hLR e).1, by subst e; rfl⟩)
        (occCtx_halfA S haccW h) tk htk
    · intro it hit; cases hit
    · exact RForest.ptoks_occs hF hBW (.cons t' rest) acc (t.bare acc s).2 S _ R hB₁
        (RForest.nodesBelow_mono hl₁ _ hn.2) (fun P hP => by have := hacc P hP; omega) hW (by omega)
        (fun e => ⟨by subst e; rfl, (hLR e).2⟩) (occCtx_halfB S haccW h) tk htk
end

end Occs

/-! ## The occurrences in the stack of a half of a cup -/

section Cups

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (W : WordProgram) (q : ℕ)

theorem catomOccs_off : ∀ (A : List CAtom) (off : ℕ),
    catomOccs Cat W q A off = (catomOccs Cat W q A 0).map fun kd => (off + kd.1, kd.2)
  | [], _ => rfl
  | a :: A, off => by
    rw [catomOccs, catomOccs, catomOccs_off A (off + a.flen Cat W), catomOccs_off A (0 + a.flen Cat W)]
    simp only [List.map_append, List.map_map, Function.comp_def, Nat.zero_add, Nat.add_assoc]
    congr 1
    split <;> simp

theorem mem_catomOccs_off (A : List CAtom) (off : ℕ) (kd : ℕ × Bool) :
    kd ∈ catomOccs Cat W q A off ↔ off ≤ kd.1 ∧ (kd.1 - off, kd.2) ∈ catomOccs Cat W q A 0 := by
  rw [catomOccs_off, List.mem_map]
  constructor
  · rintro ⟨kd', h, rfl⟩
    simpa using h
  · rintro ⟨hle, h⟩
    refine ⟨_, h, ?_⟩
    obtain ⟨k, d⟩ := kd
    simp only [Prod.mk.injEq, and_true] at hle ⊢
    omega

theorem catomOccs_append : ∀ (A B : List CAtom) (off : ℕ),
    catomOccs Cat W q (A ++ B) off = catomOccs Cat W q A off ++ catomOccs Cat W q B (off + atomsFlen Cat W A)
  | [], B, off => by simp [catomOccs, atomsFlen_nil]
  | a :: A, B, off => by
    rw [List.cons_append, catomOccs, catomOccs, catomOccs_append A B, atomsFlen_cons, List.append_assoc,
      Nat.add_assoc]

theorem mem_catomOccs_append (A B : List CAtom) (kd : ℕ × Bool) :
    kd ∈ catomOccs Cat W q (A ++ B) 0 ↔ kd ∈ catomOccs Cat W q A 0 ∨
      (atomsFlen Cat W A ≤ kd.1 ∧ (kd.1 - atomsFlen Cat W A, kd.2) ∈ catomOccs Cat W q B 0) := by
  rw [catomOccs_append, List.mem_append, Nat.zero_add, mem_catomOccs_off Cat W q B]

theorem mem_catomOccs_single {a : CAtom} (P : ℕ) (b : Bool) (h : a.port = some (P, b)) (kd : ℕ × Bool) :
    kd ∈ catomOccs Cat W q [a] 0 ↔ kd ∈ portOccs (Cat.plusProgram W) (Cat.flatAddr W q) (Cat.flatAddr W P, b) := by
  simp [catomOccs, h]

theorem atomsFlen_single (a : CAtom) : atomsFlen Cat W [a] = a.flen Cat W := by
  rw [atomsFlen_cons, atomsFlen_nil, Nat.add_zero]

/-- **The occurrences of the dual of the stack are those of its near sides.** -/
def StackOccs (acc : Option ℕ) (S : List CAtom) : Prop :=
  ∀ P, acc = some P → atomsFlen Cat W S = plusLen Cat W P ∧
    ∀ kd, kd ∈ portOccs (Cat.plusProgram W) (Cat.flatAddr W q) (Cat.flatAddr W P, true) ↔
      kd ∈ catomOccs Cat W q S 0

/-- **A half of a cup reads the occurrences of the near sides of its stack.** -/
def CupOccs (a : PAtom) : Prop :=
  ∀ P S, a.cupOf = some (P, S) → ∀ kd,
    kd ∈ portOccs (Cat.plusProgram W) (Cat.flatAddr W q) (Cat.flatAddr W P, true) ↔ kd ∈ catomOccs Cat W q S 0

variable {Cat W q}

theorem cupOccs_old (it : RItem) (inv : Bool) : CupOccs Cat W q (.old it inv) := by
  intro P S h; cases h

theorem cupOccs_corner (c : ℕ) : CupOccs Cat W q (.corner c) := by
  intro P S h; cases h

/-- **A crossing below the stack adds its near side to the stack.** -/
theorem stackOccs_cross (hF : Cat.FlatCat) (hBW : Backward W) {s₁ : WordProgram} {acc : Option ℕ}
    {S : List CAtom} (key p : ℕ) (inv : Bool) (hq : q < s₁.length) (hp : p < s₁.length)
    (hacc : ∀ P, acc = some P → P < s₁.length) (hW : ∃ more, W = (pushNode s₁ acc p inv).2 ++ more)
    (hS0 : acc = none → S = []) (h : StackOccs Cat W q acc S) :
    StackOccs Cat W q (some (pushNode s₁ acc p inv).1) (S ++ [.old ⟨key, some false, p⟩ inv]) := by
  obtain ⟨more, hWm⟩ := hW
  have hlen : s₁.length ≤ W.length := by
    rw [hWm]; cases acc <;> cases inv <;> simp [pushNode]
  have hpW : p < W.length := by omega
  have hqW : q < W.length := by omega
  have fN : (CAtom.old ⟨key, some false, p⟩ inv).flen Cat W = plusLen Cat W p :=
    (flen_old_side Cat W key p false inv).trans (flatW_word_length Cat W hpW)
  intro P' hP'
  rcases acc with _ | P <;> cases inv
  · obtain rfl := hS0 rfl
    simp only [pushNode, Option.some.injEq] at hP'
    subst hP'
    refine ⟨by rw [List.nil_append, atomsFlen_single, fN], fun kd => ?_⟩
    rw [List.nil_append, mem_catomOccs_single Cat W q p true
      (rfl : (CAtom.old ⟨key, some false, p⟩ false).port = some (p, true))]
  · obtain rfl := hS0 rfl
    simp only [pushNode, Option.some.injEq] at hP' hWm
    subst hP'
    have hi : s₁.length < W.length := by rw [hWm]; simp
    have hiq : s₁.length ≠ q := by omega
    have hn : W.getD s₁.length .empty = .dual p := by rw [hWm]; simp
    have hl : plusLen Cat W s₁.length = plusLen Cat W p := plusLen_dual hi hp hn
    refine ⟨by rw [List.nil_append, atomsFlen_single, fN, hl], fun kd => ?_⟩
    rw [List.nil_append, mem_catomOccs_single Cat W q p false
      (rfl : (CAtom.old ⟨key, some false, p⟩ true).port = some (p, false))]
    exact occ_dual_true hF hBW hi hqW hiq hn hl kd
  · obtain ⟨hSl, hSo⟩ := h P rfl
    have hP := hacc P rfl
    simp only [pushNode, Option.some.injEq] at hP' hWm
    subst hP'
    have hi : s₁.length < W.length := by rw [hWm]; simp
    have hiq : s₁.length ≠ q := by omega
    have hn : W.getD s₁.length .empty = .cat p P := by rw [hWm]; simp
    have hl : plusLen Cat W s₁.length = plusLen Cat W p + plusLen Cat W P := plusLen_cat hi hp hP hn
    refine ⟨by rw [atomsFlen_append, atomsFlen_single, fN, hSl, hl, Nat.add_comm], fun kd => ?_⟩
    rw [occ_cat_true hF hBW hi hqW hiq hn hl kd, mem_catomOccs_append, hSl,
      mem_catomOccs_single Cat W q p true (rfl : (CAtom.old ⟨key, some false, p⟩ false).port = some (p, true)),
      ← hSo]
  · obtain ⟨hSl, hSo⟩ := h P rfl
    have hP := hacc P rfl
    simp only [pushNode, Option.some.injEq] at hP' hWm
    subst hP'
    have hi0 : s₁.length < W.length := by rw [hWm]; simp
    have hi1 : s₁.length + 1 < W.length := by rw [hWm]; simp
    have hiq0 : s₁.length ≠ q := by omega
    have hiq1 : s₁.length + 1 ≠ q := by omega
    have hn0 : W.getD s₁.length .empty = .dual p := by rw [hWm]; simp
    have hn1 : W.getD (s₁.length + 1) .empty = .cat s₁.length P := by rw [hWm]; simp
    have hl0 : plusLen Cat W s₁.length = plusLen Cat W p := plusLen_dual hi0 hp hn0
    have hl1 : plusLen Cat W (s₁.length + 1) = plusLen Cat W s₁.length + plusLen Cat W P :=
      plusLen_cat hi1 (by omega) (by omega) hn1
    refine ⟨by rw [atomsFlen_append, atomsFlen_single, fN, hSl, hl1, hl0, Nat.add_comm], fun kd => ?_⟩
    rw [occ_cat_true hF hBW hi1 hqW hiq1 hn1 hl1 kd,
      occ_dual_true hF hBW hi0 hqW hiq0 hn0 hl0 (kd.1 - plusLen Cat W P, kd.2), mem_catomOccs_append, hSl,
      mem_catomOccs_single Cat W q p false (rfl : (CAtom.old ⟨key, some false, p⟩ true).port = some (p, false)),
      ← hSo]

theorem cupOccs_halfA {acc : Option ℕ} {S : List CAtom} (h : StackOccs Cat W q acc S) :
    ∀ a ∈ cupHalfA S acc, CupOccs Cat W q a := by
  cases acc with
  | none => simp [cupHalfA]
  | some P =>
    intro a ha P' S' hc
    simp only [cupHalfA, List.mem_singleton] at ha
    subst ha
    simp only [PAtom.cupOf, Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    exact (h P rfl).2

theorem cupOccs_halfB {acc : Option ℕ} {S : List CAtom} (h : StackOccs Cat W q acc S) :
    ∀ a ∈ cupHalfB S acc, CupOccs Cat W q a := by
  cases acc with
  | none => simp [cupHalfB]
  | some P =>
    intro a ha P' S' hc
    simp only [cupHalfB, List.mem_singleton] at ha
    subst ha
    simp only [PAtom.cupOf, Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    exact (h P rfl).2

variable (Cat W q)

mutual
/-- **Every half of a cup among the atoms of the cleared tree reads the occurrences of its stack.** -/
theorem RTree.ptoks_cupOccs (hF : Cat.FlatCat) (hBW : Backward W) : ∀ (t : RTree) (acc : Option ℕ) (s : BState)
    (S : List CAtom) (L R : List PAtom),
    Backward s.1 → t.NodesBelow s.1.length → (∀ P, acc = some P → P < s.1.length) →
    (∃ more, W = (t.bare acc s).2.1 ++ more) → q < s.1.length → (acc = none → S = []) →
    StackOccs Cat W q acc S → (∀ a ∈ L, CupOccs Cat W q a) → (∀ a ∈ R, CupOccs Cat W q a) →
    ∀ tk ∈ t.ptoks S L R acc s, ∀ a ∈ tk.2, CupOccs Cat W q a
  | .equality .nil, none, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp [RTree.ptoks]
  | .equality .nil, some P, s, S, L, R, _, _, _, _, _, _, _, hL, hR => by
    intro tk htk
    simp only [RTree.ptoks, List.mem_cons, List.not_mem_nil, or_false] at htk
    rcases htk with rfl | rfl
    · exact hL
    · exact hR
  | .equality (.cons t rest), acc, s, S, L, R, hB, hn, hacc, hW, hq, hS0, h, hL, hR => by
    rw [RTree.bare_equality_cons] at hW
    rw [RTree.ptoks]
    exact RForest.ptoks_cupOccs hF hBW (.cons t rest) acc s S L R hB hn hacc hW hq hS0 h hL hR
  | .crossing key p inv c, acc, s, S, L, R, hB, hn, hacc, hW, hq, hS0, h, hL, hR => by
    obtain ⟨hpe, hB₁, hlt, -, -⟩ := pushNode_spec hB acc inv hn.1 hacc
    have hl : s.1.length ≤ (pushNode s.1 acc p inv).2.length := by obtain ⟨m, hm⟩ := hpe; rw [hm]; simp
    rw [RTree.bare_crossing] at hW
    have hc := RTree.bare_ext c (some (pushNode s.1 acc p inv).1) ((pushNode s.1 acc p inv).2, s.2) hB₁
      (RTree.nodesBelow_mono hl c hn.2) (fun P hP => by cases hP; exact hlt)
    have hW₁ : ∃ more, W = (pushNode s.1 acc p inv).2 ++ more := ext_trans hW hc.2.1
    rw [RTree.ptoks]
    refine RTree.ptoks_cupOccs hF hBW c _ _ _ _ _ hB₁ (RTree.nodesBelow_mono hl c hn.2)
      (fun P hP => by cases hP; exact hlt) hW (lt_of_lt_of_le hq hl) (fun h => by cases h)
      (stackOccs_cross hF hBW key p inv hq hn.1 hacc hW₁ hS0 h) ?_ ?_
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact hL a ha
      · simp only [List.mem_singleton] at ha; subst ha; exact cupOccs_old _ _
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · simp only [List.mem_singleton] at ha; subst ha; exact cupOccs_old _ _
      · exact hR a ha
  | .readout key k z d, none, s, S, L, R, _, _, _, _, _, _, _, _, _ => by
    intro tk htk
    simp only [RTree.ptoks, List.mem_singleton] at htk
    subst htk
    intro a ha
    simp only [List.mem_singleton] at ha
    subst ha; exact cupOccs_old _ _
  | .readout key k z d, some P, s, S, L, R, _, _, _, _, _, _, _, hL, hR => by
    intro tk htk
    simp only [RTree.ptoks, List.mem_singleton] at htk
    subst htk
    intro a ha
    simp only [List.mem_append, List.mem_singleton] at ha
    rcases ha with (ha | rfl) | ha
    · exact hL a ha
    · exact cupOccs_old _ _
    · exact hR a ha
  | .corner c, none, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
    intro tk htk
    simp only [RTree.ptoks, List.mem_singleton] at htk
    subst htk
    intro a ha
    simp only [List.mem_singleton] at ha
    subst ha; exact cupOccs_corner _
  | .corner c, some P, s, S, L, R, _, _, _, _, _, _, _, hL, hR => by
    intro tk htk
    simp only [RTree.ptoks, List.mem_cons, List.not_mem_nil, or_false] at htk
    rcases htk with rfl | rfl | rfl
    · exact hL
    · intro a ha
      simp only [List.mem_singleton] at ha
      subst ha; exact cupOccs_corner _
    · exact hR

/-- Every half of a cup among the atoms of the cleared forest reads the occurrences of its stack. -/
theorem RForest.ptoks_cupOccs (hF : Cat.FlatCat) (hBW : Backward W) : ∀ (cs : RForest) (acc : Option ℕ)
    (s : BState) (S : List CAtom) (L R : List PAtom),
    Backward s.1 → cs.NodesBelow s.1.length → (∀ P, acc = some P → P < s.1.length) →
    (∃ more, W = (cs.bare acc s).2.1 ++ more) → q < s.1.length → (acc = none → S = []) →
    StackOccs Cat W q acc S → (∀ a ∈ L, CupOccs Cat W q a) → (∀ a ∈ R, CupOccs Cat W q a) →
    ∀ tk ∈ cs.ptoks S L R acc s, ∀ a ∈ tk.2, CupOccs Cat W q a
  | .nil, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp [RForest.ptoks]
  | .cons t .nil, acc, s, S, L, R, hB, hn, hacc, hW, hq, hS0, h, hL, hR => by
    rw [RForest.bare_cons] at hW
    simp only [RForest.bare] at hW
    rw [RForest.ptoks]
    exact RTree.ptoks_cupOccs hF hBW t acc s S L R hB hn.1 hacc hW hq hS0 h hL hR
  | .cons t (.cons t' rest), acc, s, S, L, R, hB, hn, hacc, hW, hq, hS0, h, hL, hR => by
    rw [RForest.bare_cons] at hW
    obtain ⟨hB₁, hm₁, -⟩ := RTree.bare_ext t acc s hB hn.1 hacc
    have hl₁ : s.1.length ≤ (t.bare acc s).2.1.length := by obtain ⟨m, hm⟩ := hm₁; rw [hm]; simp
    have hrest := RForest.bare_ext (.cons t' rest) acc (t.bare acc s).2 hB₁ (RForest.nodesBelow_mono hl₁ _ hn.2)
      (fun P hP => by have := hacc P hP; omega)
    have hWt : ∃ more, W = (t.bare acc s).2.1 ++ more := ext_trans hW hrest.2.1
    intro tk htk
    rw [RForest.ptoks] at htk
    simp only [List.mem_append, List.mem_cons] at htk
    rcases htk with htk | rfl | htk
    · exact RTree.ptoks_cupOccs hF hBW t acc s S L _ hB hn.1 hacc hWt hq hS0 h hL (cupOccs_halfA h) tk htk
    · intro a ha
      simp only [List.mem_singleton] at ha
      subst ha
      intro P S' hc; cases hc
    · exact RForest.ptoks_cupOccs hF hBW (.cons t' rest) acc (t.bare acc s).2 S _ R hB₁
        (RForest.nodesBelow_mono hl₁ _ hn.2) (fun P hP => by have := hacc P hP; omega) hW (by omega) hS0 h
        (cupOccs_halfB h) hR tk htk
end

end Cups

/-- **The occurrences of an old node in an item of the chains of the clearing** (Theorem 14.10, Lemma 14.23): read
with the flag of its side, the node of the item has the occurrences of its atoms, each at its port, moved past the
letters of the atoms before it. -/
theorem hubTok_occs {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) {letters : List ℕ} {r : Record} {x ρ : ℕ}
    {ch : List RTree} {gp : List (Option ℕ)} {ws : WordProgram} (hF : Cat.FlatCat)
    (hs : ClearSpot r x) (hS : StageInv K letters r) (hd : r.clearData x = some (ρ, ch, gp, ws))
    {itN : RItem} {Ch : List PAtom} (h : (CTok.item itN, Ch) ∈ r.hubTok x) {q : ℕ} (hq : q < r.program.length)
    (kd : ℕ × Bool) :
    kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws itN.node, itemFlag itN false) ↔
      kd ∈ atomOccs Cat ws q Ch 0 := by
  obtain ⟨-, -, -, rfl⟩ := Record.clearData_parts hs.hub_lt hd
  obtain ⟨-, hn, -, -, -⟩ := cvTree_facts hs hS
  have hbe := RTree.bare_ext (r.cvTree x) none r.cvState hS.backward hn (fun _ h => by cases h)
  exact RTree.ptoks_occs Cat _ q hF hbe.1 (r.cvTree x) none r.cvState [] [] [] hS.backward hn
    (fun _ h => by cases h) ⟨[], by simp⟩ hq (fun _ => ⟨rfl, rfl⟩) (fun _ h => by cases h) _ h itN rfl kd

/-- **The occurrences of an old node in the stack of a half of a cup** (Theorem 14.10, Lemma 14.23): the dual of the
node of the cup has the occurrences of the near sides of its stack, each at its port, moved past the letters of the
atoms before it. -/
theorem hubTok_cup_occs {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) {letters : List ℕ} {r : Record}
    {x ρ : ℕ} {ch : List RTree} {gp : List (Option ℕ)} {ws : WordProgram} (hF : Cat.FlatCat) (hs : ClearSpot r x)
    (hS : StageInv K letters r) (hd : r.clearData x = some (ρ, ch, gp, ws)) {tk : CTok × List PAtom}
    (htk : tk ∈ r.hubTok x) {a : PAtom} (ha : a ∈ tk.2) {P : ℕ} {S : List CAtom} (hc : a.cupOf = some (P, S))
    {q : ℕ} (hq : q < r.program.length) (kd : ℕ × Bool) :
    kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws P, true) ↔ kd ∈ catomOccs Cat ws q S 0 := by
  obtain ⟨-, -, -, rfl⟩ := Record.clearData_parts hs.hub_lt hd
  obtain ⟨-, hn, -, -, -⟩ := cvTree_facts hs hS
  have hbe := RTree.bare_ext (r.cvTree x) none r.cvState hS.backward hn (fun _ h => by cases h)
  exact RTree.ptoks_cupOccs Cat _ q hF hbe.1 (r.cvTree x) none r.cvState [] [] [] hS.backward hn
    (fun _ h => by cases h) ⟨[], by simp⟩ hq (fun _ => rfl) (fun _ h => by cases h) (by simp) (by simp) tk htk a ha
    P S hc kd

end SymPlGH.Paper.Section14Record
