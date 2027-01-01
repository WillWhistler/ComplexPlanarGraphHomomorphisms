module

public import SymPlGH.Paper.Section14RecordPlusTyping

/-!
# The words of the nodes of the program of the expansion

The node at an address after a prefix of a program reads its children in the program before it (`word_at`). On the
program of the expansion (`PlusCatalogue.plusProgram`): a flattened node has the flattened word of the node of the
record (`word0_flatAddr`), the empty node the empty word, the leaf of a letter of the datum that letter, the dual of a
node the dual word, and a concatenation of a node with a colour letter the concatenated word.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner

theorem WordProgram.reads_length (ws : WordProgram) : ws.reads.length = ws.length := by
  simp [WordProgram.reads, WordProgram.length_readsFrom]

/-- The node after a program reads its children in that program. -/
theorem word_snoc (ws : WordProgram) (nd : WordNode ℕ ℕ) : (ws ++ [nd]).word ws.length = nd.read ws.word := by
  unfold WordProgram.word WordProgram.reads
  rw [WordProgram.readsFrom_append]
  simp only [WordProgram.readsFrom]
  have hl : (WordProgram.readsFrom [] ws).length = ws.length := by simp [WordProgram.length_readsFrom]
  rw [List.getD_eq_getElem _ _ (by simp [hl])]
  simp [hl]

/-- **The node at an address after a prefix** reads its children in the program before it. -/
theorem word_at (ws more : WordProgram) (j : ℕ) (hj : j < more.length) :
    (ws ++ more).word (ws.length + j) = (more[j]).read (ws ++ more.take j).word := by
  have split : ws ++ more = (ws ++ more.take j ++ [more[j]]) ++ more.drop (j + 1) := by
    simp only [List.append_assoc, List.singleton_append]
    rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]
  have hlen : (ws ++ more.take j).length = ws.length + j := by
    simp [Nat.min_eq_left hj.le]
  rw [split, WordProgram.word_append _ _ (by simp; omega), ← hlen, word_snoc]

/-- The words of a prefix are the words of the program. -/
theorem word_prefix (ws more : WordProgram) (i : ℕ) (hi : i < ws.length) : (ws ++ more).word i = ws.word i :=
  WordProgram.word_append ws more hi

namespace PlusCatalogue

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

theorem plusProgram0_eq : Cat.plusProgram0 ws = Cat.flat ws ++ ([WordNode.empty] ++ (Cat.letters.map
    (fun a : Letter => WordNode.letter a.1 a.2) ++ ((List.range (Cat.n1 ws)).map WordNode.dual ++
      (List.range (Cat.n1 ws)).flatMap (Cat.catNodes ws)))) := by
  simp [plusProgram0]

theorem n1_eq : Cat.n1 ws = (Cat.flat ws ++ [WordNode.empty] ++ Cat.letters.map
    (fun a : Letter => WordNode.letter a.1 a.2)).length := by
  simp [n1, n0]; omega

theorem length_catNodes (q : ℕ) : (Cat.catNodes ws q).length = 16 := by
  simp [catNodes]

theorem length_plusProgram0 : (Cat.plusProgram0 ws).length = 2 * Cat.n1 ws + 16 * Cat.n1 ws := by
  have h := Cat.n1_eq ws
  simp only [List.length_append, List.length_map, List.length_singleton] at h
  simp only [plusProgram0, List.length_append, List.length_map, List.length_singleton, List.length_range,
    List.length_flatMap, Cat.length_catNodes, List.map_const', List.sum_replicate, smul_eq_mul]
  omega

/-- The words of the nodes before the duals. -/
theorem word0_lt_n1 (i : ℕ) (hi : i < Cat.n1 ws) :
    (Cat.plusProgram0 ws).word i = (Cat.flat ws ++ [WordNode.empty] ++ Cat.letters.map
      (fun a : Letter => WordNode.letter a.1 a.2)).word i := by
  have : Cat.plusProgram0 ws = (Cat.flat ws ++ [WordNode.empty] ++ Cat.letters.map
      (fun a : Letter => WordNode.letter a.1 a.2)) ++ ((List.range (Cat.n1 ws)).map WordNode.dual ++
        (List.range (Cat.n1 ws)).flatMap (Cat.catNodes ws)) := by simp [plusProgram0]
  rw [this, word_prefix _ _ _ (by rw [← Cat.n1_eq]; exact hi)]

/-- The words of the nodes before the concatenations. -/
theorem word0_lt_2n1 (i : ℕ) (hi : i < 2 * Cat.n1 ws) :
    (Cat.plusProgram0 ws).word i = (Cat.flat ws ++ [WordNode.empty] ++ Cat.letters.map
      (fun a : Letter => WordNode.letter a.1 a.2) ++ (List.range (Cat.n1 ws)).map WordNode.dual).word i := by
  have : Cat.plusProgram0 ws = (Cat.flat ws ++ [WordNode.empty] ++ Cat.letters.map
      (fun a : Letter => WordNode.letter a.1 a.2) ++ (List.range (Cat.n1 ws)).map WordNode.dual) ++
        (List.range (Cat.n1 ws)).flatMap (Cat.catNodes ws) := by simp [plusProgram0]
  rw [this, word_prefix _ _ _ (by have := Cat.n1_eq ws; simp only [List.length_append, List.length_map,
    List.length_range] at this ⊢; omega)]

/-- **A flattened node has the flattened word of the node of the record.** -/
theorem word0_flatAddr (i : ℕ) (hi : i < ws.length) :
    (Cat.plusProgram0 ws).word (Cat.flatAddr ws i) = (ws.word i).flatMap Cat.wl := by
  rw [plusProgram0_eq, word_prefix _ _ _ (Cat.flatAddr_lt ws i hi), Cat.flat_word ws i hi]

/-- **The empty node.** -/
theorem word0_emptyAddr : (Cat.plusProgram0 ws).word (Cat.emptyAddr ws) = [] := by
  rw [plusProgram0_eq, emptyAddr, n0, ← Nat.add_zero (Cat.flat ws).length, word_at _ _ 0 (by simp)]
  rfl

/-- **The leaf of a letter of the datum.** -/
theorem word0_leafAddr (a : Letter) (ha : a ∈ Cat.letters) : (Cat.plusProgram0 ws).word (Cat.leafAddr ws a) = [a] := by
  have hidx : Cat.letters.idxOf a < Cat.letters.length := List.idxOf_lt_length_iff.mpr ha
  have hlt : Cat.leafAddr ws a < Cat.n1 ws := by simp [leafAddr, n1]; omega
  rw [Cat.word0_lt_n1 ws _ hlt]
  have : Cat.leafAddr ws a = (Cat.flat ws ++ [WordNode.empty]).length + Cat.letters.idxOf a := by
    simp [leafAddr, n0]
  rw [this, word_at _ _ _ (by simpa using hidx)]
  simp [List.getElem_map, List.getElem_idxOf, WordNode.read]

/-- The words of a prefix of the program of the expansion are its words. -/
theorem word0_of_prefix (L M : WordProgram) (h : Cat.plusProgram0 ws = L ++ M) (i : ℕ) (hi : i < L.length) :
    L.word i = (Cat.plusProgram0 ws).word i := by
  rw [h, word_prefix _ _ _ hi]

/-- **The dual of a node.** -/
theorem word0_dualAddr (q : ℕ) (hq : q < Cat.n1 ws) :
    (Cat.plusProgram0 ws).word (Cat.dualAddr ws q) = WordNode.dualWord ((Cat.plusProgram0 ws).word q) := by
  have h1 := Cat.n1_eq ws
  rw [Cat.word0_lt_2n1 ws _ (by simp [dualAddr]; omega)]
  have : Cat.dualAddr ws q = (Cat.flat ws ++ [WordNode.empty] ++ Cat.letters.map
      (fun a : Letter => WordNode.letter a.1 a.2)).length + q := by
    simp only [dualAddr, n1, n0, List.length_append, List.length_map, List.length_singleton]
  rw [this, word_at _ _ _ (by simpa using hq)]
  simp only [List.getElem_map, List.getElem_range, WordNode.read]
  congr 1
  rw [word_prefix _ _ _ (by rw [← h1]; exact hq), Cat.word0_lt_n1 ws _ hq]

theorem getElem_flatMap_range {f : ℕ → WordProgram} (hf : ∀ q, (f q).length = 16) :
    ∀ (m q r : ℕ) (hq : q < m) (hr : r < 16) (h : 16 * q + r < ((List.range m).flatMap f).length),
      ((List.range m).flatMap f)[16 * q + r] = (f q)[r]'(by rw [hf]; exact hr)
  | 0, _, _, hq, _, _ => absurd hq (Nat.not_lt_zero _)
  | m + 1, q, r, hq, hr, h => by
      have hlen : ((List.range m).flatMap f).length = 16 * m := by
        simp [List.length_flatMap, hf, Nat.mul_comm]
      simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton] at h ⊢
      rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq | rfl
      · rw [List.getElem_append_left (by rw [hlen]; omega)]
        exact getElem_flatMap_range hf m q r hq hr _
      · rw [List.getElem_append_right (by rw [hlen]; omega)]
        simp only [hlen, Nat.add_sub_cancel_left]

theorem colourLetter_mem (s c : Bool) : Cat.colourLetter s c ∈ Cat.letters := by
  unfold colourLetter
  split
  · exact (Cat.colour_mem s).2
  · exact (Cat.colour_mem s).1

/-- **The concatenation of a node with a colour letter.** -/
theorem word0_catAddr (q : ℕ) (hq : q < Cat.n1 ws) (b s c after : Bool) :
    (Cat.plusProgram0 ws).word (Cat.catAddr ws q b s c after) =
      if after then (Cat.plusProgram0 ws).word (Cat.portNode ws q b) ++ [Cat.colourLetter s c]
      else Cat.colourLetter s c :: (Cat.plusProgram0 ws).word (Cat.portNode ws q b) := by
  have h1 := Cat.n1_eq ws
  simp only [List.length_append, List.length_map, List.length_singleton] at h1
  set B := Cat.flat ws ++ [WordNode.empty] ++ Cat.letters.map (fun a : Letter => WordNode.letter a.1 a.2) ++
    (List.range (Cat.n1 ws)).map WordNode.dual with hBdef
  set cats := (List.range (Cat.n1 ws)).flatMap (Cat.catNodes ws) with hcats
  have hB : B.length = 2 * Cat.n1 ws := by
    simp only [hBdef, List.length_append, List.length_map, List.length_singleton, List.length_range]; omega
  have hplus : Cat.plusProgram0 ws = B ++ cats := by simp [plusProgram0, hBdef, hcats]
  have hcl : cats.length = 16 * Cat.n1 ws := by
    simp [hcats, List.length_flatMap, Cat.length_catNodes, Nat.mul_comm]
  set r := 8 * b.toNat + 2 * colourIndex s c + after.toNat with hrdef
  have hr : r < 16 := by
    simp only [hrdef, colourIndex]; cases b <;> cases s <;> cases c <;> cases after <;> decide
  have haddr : Cat.catAddr ws q b s c after = B.length + (16 * q + r) := by
    simp only [catAddr, hB, hrdef]; omega
  have hj : 16 * q + r < cats.length := by rw [hcl]; omega
  rw [haddr, hplus, word_at B cats _ hj, getElem_flatMap_range (Cat.length_catNodes ws) _ q r hq hr hj]
  have hkey : ∀ i, i < 2 * Cat.n1 ws → (B ++ cats.take (16 * q + r)).word i = (Cat.plusProgram0 ws).word i := by
    intro i hi
    refine Cat.word0_of_prefix ws _ (cats.drop (16 * q + r)) (by rw [hplus, List.append_assoc B,
      List.take_append_drop]) i ?_
    simp only [List.length_append]; omega
  have hcol : Cat.leafAddr ws (Cat.colourLetter s c) < 2 * Cat.n1 ws := by
    have := List.idxOf_lt_length_iff.mpr (Cat.colourLetter_mem s c)
    simp only [leafAddr, n1] at this ⊢; omega
  have hport : Cat.portNode ws q b < 2 * Cat.n1 ws := by
    unfold portNode dualAddr; split <;> omega
  have hget : (Cat.catNodes ws q)[r]'(by rw [Cat.length_catNodes]; exact hr) =
      if after then WordNode.cat (Cat.portNode ws q b) (Cat.leafAddr ws (Cat.colourLetter s c))
      else WordNode.cat (Cat.leafAddr ws (Cat.colourLetter s c)) (Cat.portNode ws q b) := by
    simp only [hrdef, colourIndex]
    cases b <;> cases s <;> cases c <;> cases after <;> rfl
  rw [hget]
  cases after
  · simp only [WordNode.read, Bool.false_eq_true, ite_false, hkey _ hcol, hkey _ hport]
    rw [Cat.word0_leafAddr ws _ (Cat.colourLetter_mem s c)]
    rfl
  · simp only [WordNode.read, ite_true, hkey _ hcol, hkey _ hport]
    rw [Cat.word0_leafAddr ws _ (Cat.colourLetter_mem s c), hplus]


/-! ## The program with the concatenations with the letters -/

theorem getElem_flatMap_range_c {f : ℕ → WordProgram} {c : ℕ} (hf : ∀ q, (f q).length = c) :
    ∀ (m q r : ℕ) (hq : q < m) (hr : r < c) (h : c * q + r < ((List.range m).flatMap f).length),
      ((List.range m).flatMap f)[c * q + r] = (f q)[r]'(by rw [hf]; exact hr)
  | 0, _, _, hq, _, _ => absurd hq (Nat.not_lt_zero _)
  | m + 1, q, r, hq, hr, h => by
      have hlen : ((List.range m).flatMap f).length = c * m := by
        simp [List.length_flatMap, hf, Nat.mul_comm]
      simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton] at h ⊢
      rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq | rfl
      · have : c * q + r < c * m := by
          calc c * q + r < c * q + c := by omega
            _ = c * (q + 1) := by ring
            _ ≤ c * m := Nat.mul_le_mul_left _ hq
        rw [List.getElem_append_left (by rw [hlen]; exact this)]
        exact getElem_flatMap_range_c hf m q r hq hr _
      · rw [List.getElem_append_right (by rw [hlen]; omega)]
        simp only [hlen, Nat.add_sub_cancel_left]

theorem getElem?_flatMap_pair {α β : Type} (f g : α → β) :
    ∀ (l : List α) (i r : ℕ), r < 2 →
      (l.flatMap fun a => [f a, g a])[2 * i + r]? = l[i]?.map (fun a => if r = 0 then f a else g a)
  | [], i, r, _ => by simp
  | a :: l, 0, r, hr => by
      rcases r with _ | _ | r
      · simp
      · simp
      · omega
  | a :: l, i + 1, r, hr => by
      rw [show 2 * (i + 1) + r = (2 * i + r) + 1 + 1 by omega]
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.getElem?_cons_succ]
      exact getElem?_flatMap_pair f g l i r hr

theorem length_transNodes (q : ℕ) : (Cat.transNodes ws q).length = 4 * Cat.letters.length := by
  simp [transNodes, List.length_flatMap]; omega

theorem plusProgram_eq0 : Cat.plusProgram ws = Cat.plusProgram0 ws ++
    (List.range (Cat.n1 ws)).flatMap (Cat.transNodes ws) := rfl

theorem le_length_plusProgram : 18 * Cat.n1 ws ≤ (Cat.plusProgram ws).length := by
  rw [plusProgram_eq0, List.length_append, Cat.length_plusProgram0 ws]; omega

theorem word_plus (i : ℕ) (hi : i < 18 * Cat.n1 ws) : (Cat.plusProgram ws).word i = (Cat.plusProgram0 ws).word i := by
  rw [plusProgram_eq0, word_prefix _ _ _ (by rw [Cat.length_plusProgram0 ws]; omega)]

theorem n0_lt_n1' : Cat.n0 ws < Cat.n1 ws := by simp only [n1]; omega

theorem word_flatAddr (i : ℕ) (hi : i < ws.length) :
    (Cat.plusProgram ws).word (Cat.flatAddr ws i) = (ws.word i).flatMap Cat.wl := by
  have := Cat.flatAddr_lt ws i hi
  have := Cat.n0_lt_n1' ws
  rw [Cat.word_plus ws _ (by simp only [n0] at *; omega), Cat.word0_flatAddr ws i hi]

theorem word_emptyAddr : (Cat.plusProgram ws).word (Cat.emptyAddr ws) = [] := by
  have := Cat.n0_lt_n1' ws
  rw [Cat.word_plus ws _ (by simp only [emptyAddr]; omega), Cat.word0_emptyAddr ws]

theorem leafAddr_lt (a : Letter) (ha : a ∈ Cat.letters) : Cat.leafAddr ws a < Cat.n1 ws := by
  have := List.idxOf_lt_length_iff.mpr ha
  simp only [leafAddr, n1]; omega

theorem word_leafAddr (a : Letter) (ha : a ∈ Cat.letters) : (Cat.plusProgram ws).word (Cat.leafAddr ws a) = [a] := by
  have := Cat.leafAddr_lt ws a ha
  rw [Cat.word_plus ws _ (by omega), Cat.word0_leafAddr ws a ha]

theorem word_dualAddr (q : ℕ) (hq : q < Cat.n1 ws) :
    (Cat.plusProgram ws).word (Cat.dualAddr ws q) = WordNode.dualWord ((Cat.plusProgram ws).word q) := by
  rw [Cat.word_plus ws _ (by simp only [dualAddr]; omega), Cat.word0_dualAddr ws q hq, Cat.word_plus ws q (by omega)]

theorem portNode_lt (q : ℕ) (hq : q < Cat.n1 ws) (b : Bool) : Cat.portNode ws q b < 2 * Cat.n1 ws := by
  unfold portNode dualAddr; split <;> omega

theorem word_catAddr (q : ℕ) (hq : q < Cat.n1 ws) (b s c after : Bool) :
    (Cat.plusProgram ws).word (Cat.catAddr ws q b s c after) =
      if after then (Cat.plusProgram ws).word (Cat.portNode ws q b) ++ [Cat.colourLetter s c]
      else Cat.colourLetter s c :: (Cat.plusProgram ws).word (Cat.portNode ws q b) := by
  have hc : Cat.catAddr ws q b s c after < 18 * Cat.n1 ws := by
    simp only [catAddr, colourIndex]
    cases b <;> cases s <;> cases c <;> cases after <;> simp <;> omega
  rw [Cat.word_plus ws _ hc, Cat.word0_catAddr ws q hq, Cat.word_plus ws _ (by have := Cat.portNode_lt ws q hq b; omega)]

/-- **The concatenation of a node with a letter of the datum.** -/
theorem word_transAddr (q : ℕ) (hq : q < Cat.n1 ws) (b : Bool) (a : Letter) (ha : a ∈ Cat.letters) (after : Bool) :
    (Cat.plusProgram ws).word (Cat.transAddr ws q b a after) =
      if after then (Cat.plusProgram ws).word (Cat.portNode ws q b) ++ [a]
      else a :: (Cat.plusProgram ws).word (Cat.portNode ws q b) := by
  set L := Cat.letters.length with hL
  have hidx : Cat.letters.idxOf a < L := List.idxOf_lt_length_iff.mpr ha
  set trans := (List.range (Cat.n1 ws)).flatMap (Cat.transNodes ws) with htrans
  have hlen0 := Cat.length_plusProgram0 ws
  have htl : trans.length = 4 * L * Cat.n1 ws := by
    simp [htrans, List.length_flatMap, Cat.length_transNodes, hL, Nat.mul_comm]
  set r := 2 * L * b.toNat + 2 * Cat.letters.idxOf a + (!after).toNat with hr
  have hr4 : r < 4 * L := by
    simp only [hr]; cases b <;> cases after <;> simp <;> omega
  have hj : 4 * L * q + r < trans.length := by
    rw [htl]
    calc 4 * L * q + r < 4 * L * q + 4 * L := by omega
      _ = 4 * L * (q + 1) := by ring
      _ ≤ 4 * L * Cat.n1 ws := Nat.mul_le_mul_left _ hq
  have haddr : Cat.transAddr ws q b a after = (Cat.plusProgram0 ws).length + (4 * L * q + r) := by
    simp only [transAddr, hlen0, hr, hL]; omega
  rw [haddr, plusProgram_eq0, word_at _ _ _ hj,
    getElem_flatMap_range_c (Cat.length_transNodes ws) _ q r hq hr4 hj]
  have hkey : ∀ i, i < 18 * Cat.n1 ws →
      (Cat.plusProgram0 ws ++ trans.take (4 * L * q + r)).word i = (Cat.plusProgram ws).word i := by
    intro i hi
    rw [word_prefix _ _ _ (by rw [hlen0]; omega), Cat.word_plus ws i hi]
  have hport : Cat.portNode ws q b < 18 * Cat.n1 ws := by have := Cat.portNode_lt ws q hq b; omega
  have hleaf : Cat.leafAddr ws a < 18 * Cat.n1 ws := by have := Cat.leafAddr_lt ws a ha; omega
  have hget : (Cat.transNodes ws q)[r]'(by rw [Cat.length_transNodes]; exact hr4) =
      if after then WordNode.cat (Cat.portNode ws q b) (Cat.leafAddr ws a)
      else WordNode.cat (Cat.leafAddr ws a) (Cat.portNode ws q b) := by
    have hq? : (Cat.transNodes ws q)[r]? = some (if after then WordNode.cat (Cat.portNode ws q b) (Cat.leafAddr ws a)
        else WordNode.cat (Cat.leafAddr ws a) (Cat.portNode ws q b)) := by
      have hlenA : ∀ b', (Cat.letters.flatMap fun a' => [(WordNode.cat (Cat.portNode ws q b') (Cat.leafAddr ws a') :
          WordNode ℕ ℕ), WordNode.cat (Cat.leafAddr ws a') (Cat.portNode ws q b')]).length = 2 * L := by
        intro b'; simp [List.length_flatMap, hL]; omega
      have hpair := fun b' => getElem?_flatMap_pair
        (fun a' => (WordNode.cat (Cat.portNode ws q b') (Cat.leafAddr ws a') : WordNode ℕ ℕ))
        (fun a' => (WordNode.cat (Cat.leafAddr ws a') (Cat.portNode ws q b') : WordNode ℕ ℕ)) Cat.letters
        (Cat.letters.idxOf a)
        (!after).toNat (by cases after <;> simp)
      simp only [transNodes, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      cases b
      · rw [List.getElem?_append_left (by rw [hlenA]; simp only [hr]; cases after <;> simp <;> omega)]
        simp only [hr, Bool.toNat_false, Nat.mul_zero, Nat.zero_add]
        rw [hpair false, List.getElem?_idxOf ha]
        cases after <;> simp
      · rw [List.getElem?_append_right (by rw [hlenA]; simp only [hr]; simp; omega)]
        rw [hlenA]
        have : r - 2 * L = 2 * Cat.letters.idxOf a + (!after).toNat := by simp only [hr]; simp; omega
        rw [this, hpair true, List.getElem?_idxOf ha]
        cases after <;> simp
    rw [List.getElem?_eq_getElem (by rw [Cat.length_transNodes]; exact hr4)] at hq?
    exact Option.some.inj hq?
  rw [hget]
  cases after
  · simp only [WordNode.read, Bool.false_eq_true, ite_false, hkey _ hleaf, hkey _ hport, Cat.word_leafAddr ws a ha]
    rfl
  · simp only [WordNode.read, ite_true, hkey _ hleaf, hkey _ hport, Cat.word_leafAddr ws a ha]
    rfl

end PlusCatalogue
end SymPlGH.Paper.Section14Record
