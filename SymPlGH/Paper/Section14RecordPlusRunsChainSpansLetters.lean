module

public import SymPlGH.Paper.Section14RecordPlusRunsChainSpansFacts
public import SymPlGH.Paper.Section14RecordPlusRunsFlow

/-!
# The letters across a crossing of `D⁺` (Lemma 14.40, (R3))

A crossing of the expansion with markers that carries occurrences of a flattened node is a crossing of the expansion
(`PlusCatalogue.GoodTable`): a colour letter or a transported letter passing the string of a port. Its target reads
the passing letter first and the string of the port after it, and every occurrence of a flattened node in its target
lies in the string of the port; there the crossing continues every letter into the same letter of its source, one
place before (`crossStep_letters`, `crossStep_shift`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

namespace PlusCatalogue

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **The node of a concatenation of a port with a colour letter.** -/
theorem getElem?_catAddr (q : ℕ) (hq : q < Cat.n1 ws) (b s c after : Bool) :
    (Cat.plusProgram ws)[Cat.catAddr ws q b s c after]? = some
      (if after then WordNode.cat (Cat.portNode ws q b) (Cat.leafAddr ws (Cat.colourLetter s c))
        else WordNode.cat (Cat.leafAddr ws (Cat.colourLetter s c)) (Cat.portNode ws q b)) := by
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
  rw [Cat.plusProgram_eq0, List.getElem?_append_left (by rw [Cat.length_plusProgram0 ws, haddr, hB]; omega),
    hplus, haddr, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_eq_getElem hj, getElem_flatMap_range (Cat.length_catNodes ws) _ q r hq hr hj]
  congr 1
  simp only [hrdef, colourIndex]
  cases b <;> cases s <;> cases c <;> cases after <;> rfl

/-- **The node of a concatenation of a port with a letter.** -/
theorem getElem?_transAddr (q : ℕ) (hq : q < Cat.n1 ws) (b : Bool) (a : Letter) (ha : a ∈ Cat.letters)
    (after : Bool) :
    (Cat.plusProgram ws)[Cat.transAddr ws q b a after]? = some
      (if after then WordNode.cat (Cat.portNode ws q b) (Cat.leafAddr ws a)
        else WordNode.cat (Cat.leafAddr ws a) (Cat.portNode ws q b)) := by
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
  rw [haddr, Cat.plusProgram_eq0, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_eq_getElem hj, getElem_flatMap_range_c (Cat.length_transNodes ws) _ q r hq hr4 hj,
    ← List.getElem?_eq_getElem]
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

/-- **The node of the leaf of a letter.** -/
theorem getElem?_leafAddr (a : Letter) (ha : a ∈ Cat.letters) :
    (Cat.plusProgram ws)[Cat.leafAddr ws a]? = some (WordNode.letter a.1 a.2) := by
  have hidx : Cat.letters.idxOf a < Cat.letters.length := List.idxOf_lt_length_iff.mpr ha
  have hlt := Cat.leafAddr_lt ws a ha
  rw [Cat.plusProgram_eq0, List.getElem?_append_left (by rw [Cat.length_plusProgram0 ws]; omega),
    Cat.plusProgram0_eq]
  have : Cat.leafAddr ws a = (Cat.flat ws).length + 1 + Cat.letters.idxOf a := by simp [leafAddr, n0]
  rw [this, List.getElem?_append_right (by omega), List.getElem?_append_right (by simp; omega)]
  rw [show (Cat.flat ws).length + 1 + Cat.letters.idxOf a - (Cat.flat ws).length - [WordNode.empty].length =
    Cat.letters.idxOf a by simp; omega]
  rw [List.getElem?_append_left (by simpa using hidx)]
  simp [List.getElem?_map, List.getElem?_idxOf ha]

end PlusCatalogue

/-! ## The shape of a crossing that carries an occurrence -/

section Shape

variable {n : ℕ} {S : CouponSignature n}

/-- **The shape of a crossing passing one letter**: the source reads the string of a node `pn` and then a letter, the
target a letter and then the string of `pn`; `X` is neither the target nor its letter. -/
def CrossShape (ws : WordProgram) (X : ℕ) (s t : ℕ × Bool) : Prop :=
  s.2 = false ∧ t.2 = false ∧ ∃ pn a a', ws.getD s.1 .empty = .cat pn a ∧ ws.getD t.1 .empty = .cat a' pn ∧
    pn < s.1 ∧ a < s.1 ∧ pn < t.1 ∧ a' < t.1 ∧ (∃ x y, ws.getD a .empty = .letter x y) ∧
    (∃ x y, ws.getD a' .empty = .letter x y) ∧ X ≠ a' ∧ X ≠ t.1

theorem length_word_of_letter {ws : WordProgram} {a : ℕ} (h : ∃ x y, ws.getD a .empty = .letter x y) :
    (ws.word a).length = 1 := by
  obtain ⟨x, y, h⟩ := h
  rw [word_eq_readBefore ws a, h]; rfl

theorem subOcc_of_letter {ws : WordProgram} {X a : ℕ} (h : ∃ x y, ws.getD a .empty = .letter x y) (hX : X ≠ a)
    (fuel : ℕ) : subOcc ws X fuel a = [] := by
  obtain ⟨x, y, h⟩ := h
  cases fuel with
  | zero => rfl
  | succ f => unfold subOcc; rw [h]; simp [Ne.symm hX]

/-- An occurrence in the target of a crossing passing one letter lies after the letter. -/
theorem one_le_of_portOccs {ws : WordProgram} {X : ℕ} {s t : ℕ × Bool} (hsh : CrossShape ws X s t)
    {kd : ℕ × Bool} (h : kd ∈ portOccs ws X t) : 1 ≤ kd.1 := by
  obtain ⟨-, ht2, pn, a, a', -, hT, -, -, -, ha', -, hlet', hXa', hXT⟩ := hsh
  obtain ⟨t1, t2⟩ := t
  simp only at ht2 hT ha' hXT
  subst ht2
  simp only [portOccs, Bool.false_eq_true, ↓reduceIte, List.map_id'] at h
  simp only [subOcc, hT, Ne.symm hXT, ↓reduceIte, List.nil_append, ha', List.mem_append,
    subOcc_of_letter hlet' hXa', List.not_mem_nil, false_or] at h
  split at h
  · obtain ⟨kd', -, rfl⟩ := List.mem_map.mp h
    simp only [ha', ↓reduceIte, length_word_of_letter hlet']; omega
  · simp at h

theorem word_cat_read {ws : WordProgram} {P a b : ℕ} (h : ws.getD P .empty = .cat a b) (ha : a < P) (hb : b < P) :
    ws.word P = ws.word a ++ ws.word b := by
  rw [word_eq_readBefore ws P, h]; simp [WordNode.read, ha, hb]

/-- **Across a crossing passing one letter, the letter `j ≥ 1` of the target continues the letter `j - 1` of the
source, the same letter.** -/
theorem crossShape_letters {ws : WordProgram} {X : ℕ} {s t : ℕ × Bool} (hsh : CrossShape ws X s t) :
    (portWordAt ws t).length = (portWordAt ws s).length ∧ 0 < (portWordAt ws s).length ∧
    ∀ j, 1 ≤ j → j < (portWordAt ws t).length →
      tableCont ws s (portWordAt ws s).length j = j - 1 ∧ (portWordAt ws t)[j]? = (portWordAt ws s)[j - 1]? := by
  obtain ⟨hs2, ht2, pn, a, a', hS, hT, hpnS, haS, hpnT, ha'T, hlet, hlet', -, -⟩ := hsh
  obtain ⟨s1, s2⟩ := s
  obtain ⟨t1, t2⟩ := t
  simp only at hs2 ht2 hS hT hpnS haS hpnT ha'T
  subst hs2 ht2
  have ws1 := word_cat_read hS hpnS haS
  have wt1 := word_cat_read hT ha'T hpnT
  have l1 := length_word_of_letter hlet
  have l1' := length_word_of_letter hlet'
  simp only [portWordAt, Bool.false_eq_true, ↓reduceIte, ws1, wt1, List.length_append, l1, l1']
  refine ⟨by omega, by omega, fun j hj1 hj => ⟨?_, ?_⟩⟩
  · unfold tableCont
    simp only [Bool.false_eq_true, ↓reduceIte, hS, l1, List.length_append]
    rw [show j + ((ws.word pn).length + 1) - 1 = (j - 1) + ((ws.word pn).length + 1) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · rw [List.getElem?_append_right (by omega), l1', List.getElem?_append_left (by omega)]

/-- **A crossing passing one letter moves a whole block one place back**: for an occurrence in the target and one in
the source joined by the crossing, both read the same way, the target block starts after the passing letter, and the
letters of the two blocks agree. -/
theorem crossShape_shift {ws : WordProgram} {c : CExpr S} {X o : ℕ} {B B' : OccBlock}
    (hB' : OccAt ws c X B') {l : ℕ} {s t : ℕ × Bool} (hl : (o, CExpr.table l s t) ∈ leavesFrom c 0)
    (hsh : CrossShape ws X s t) (h2 : B'.leaf = o) (hps : B'.port = (portWordAt ws s).length)
    (hall : ∀ p < (ws.word X).length, ∃ j < (portWordAt ws t).length,
      blockLetter ws X B' p = (o, (portWordAt ws s).length + j) ∧
      blockLetter ws X B p = (o, tableCont ws s (portWordAt ws s).length j)) :
    ∃ (js₀ j₀ : ℕ) (rv : Bool), 0 < j₀ ∧ j₀ + (ws.word X).length ≤ (portWordAt ws t).length ∧
      js₀ + (ws.word X).length ≤ (portWordAt ws s).length ∧
      (∀ q < (ws.word X).length, (portWordAt ws t)[j₀ + q]? = (portWordAt ws s)[js₀ + q]?) ∧
      ∀ p < (ws.word X).length,
        blockLetter ws X B' p = (o, (portWordAt ws s).length + j₀ + (if rv then (ws.word X).length - 1 - p else p)) ∧
        blockLetter ws X B p = (o, js₀ + (if rv then (ws.word X).length - 1 - p else p)) := by
  obtain ⟨hlen, hpos, hlet⟩ := crossShape_letters hsh
  obtain ⟨e, he, he1, bp, hbp, hbp1, hkd⟩ := hB'
  have hee : e = (o, CExpr.table l s t) := leavesFrom_eq_of_fst he hl (by rw [he1, h2])
  subst hee
  simp only [leafPorts, List.mem_cons, List.not_mem_nil, or_false] at hbp
  have hbpt : bp = ((portWordAt ws s).length, t) := by
    rcases hbp with rfl | rfl
    · simp only at hbp1; omega
    · rfl
  subst hbpt
  have h1le := one_le_of_portOccs hsh hkd
  have hbd := portOccs_le_length ws X t _ hkd
  simp only at h1le hbd
  set L := (ws.word X).length
  have hq : ∀ p < L, blockLetter ws X B' p = (o, (portWordAt ws s).length + B'.off + (if B'.rev then L - 1 - p else p)) := by
    intro p hp
    simp only [blockLetter, h2, hps, Prod.mk.injEq, true_and, L]
    split <;> omega
  refine ⟨B'.off - 1, B'.off, B'.rev, by omega, hbd, by omega, fun q hq' => ?_, fun p hp => ⟨hq p hp, ?_⟩⟩
  · rw [(hlet (B'.off + q) (by omega) (by omega)).2]; congr 1; omega
  · obtain ⟨j, hj, e1, e2⟩ := hall p hp
    rw [hq p hp] at e1
    simp only [Prod.mk.injEq, true_and] at e1
    have hjv : j = B'.off + (if B'.rev then L - 1 - p else p) := by omega
    rw [e2, (hlet j (by split at hjv <;> omega) hj).1]
    congr 1; omega

end Shape

/-! ## The crossings of `D⁺` -/

section Plus

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

theorem readsAt_table (i j : ℕ) : ∀ (off : ℕ) (w : Word) (o : ℕ) {o' l : ℕ} {s t : ℕ × Bool},
    (∀ a ∈ w, a ∈ Cat.letters) → (o', CExpr.table l s t) ∈ leavesFrom (Cat.readsAt ws (Cat.legTag ws i j) off w) o →
      ∃ a ∈ Cat.letters, s = (Cat.leafAddr ws a, true) ∧ t = s
  | _, [], o, _, _, _, _, _, h => by simp [PlusCatalogue.readsAt, leavesFrom] at h
  | off, a :: rest, o, _, _, _, _, hw, h => by
      simp only [PlusCatalogue.readsAt, leavesFrom, List.mem_append] at h
      rcases h with h | h
      · simp only [PlusCatalogue.legTag, leavesFrom, List.mem_singleton, Prod.mk.injEq, CExpr.table.injEq] at h
        obtain ⟨-, -, rfl, rfl⟩ := h
        exact ⟨a, hw a (by simp), rfl, rfl⟩
      · exact readsAt_table i j (off + 1) rest _ (fun b hb => hw b (by simp [hb])) h

/-- **The crossings of the pieces**: crossings of the expansion and markers. -/
theorem blk_table {Q : ℕ → ℕ → Word → Word → Prop} {c : CExpr P.R.signature} (h : Blk Cat ws Q c) :
    ∀ (o : ℕ) {o' l : ℕ} {s t : ℕ × Bool}, (o', CExpr.table l s t) ∈ leavesFrom c o →
      Cat.GoodTable ws s t ∨ ∃ a ∈ Cat.letters, s = (Cat.leafAddr ws a, true) ∧ t = s := by
  induction h with
  | plain hf =>
      rename_i c
      intro o o' l s t hm
      cases c <;> simp [leavesFrom] at hm
      all_goals first
        | (obtain ⟨-, rfl, rfl, rfl⟩ := hm; exact Or.inl hf)
        | simp [PlusCatalogue.FlowLeaf] at hf
  | occ hq hu hv =>
      intro o o' l s t hm
      simp only [PlusCatalogue.wrapOcc, leavesFrom, List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | hm | hm
      · exact Or.inr (readsAt_table _ _ _ _ _ hu hm)
      · simp at hm
      · exact Or.inr (readsAt_table _ _ _ _ _ hv hm)
  | comp _ _ ih₁ ih₂ =>
      intro o o' l s t hm
      simp only [leavesFrom, List.mem_append] at hm
      rcases hm with hm | hm
      · exact ih₁ _ hm
      · exact ih₂ _ hm
  | tensor _ _ ih₁ ih₂ =>
      intro o o' l s t hm
      simp only [leavesFrom, List.mem_append] at hm
      rcases hm with hm | hm
      · exact ih₁ _ hm
      · exact ih₂ _ hm

theorem getD_of_getElem? {l : WordProgram} {i : ℕ} {nd : WordNode ℕ ℕ} (h : l[i]? = some nd) :
    l.getD i .empty = nd := by
  rw [List.getD_eq_getElem?_getD, h]; rfl

theorem leaf_gt_n0 (a : Letter) : Cat.n0 ws < Cat.leafAddr ws a := by
  simp only [PlusCatalogue.leafAddr]; omega

/-- **A crossing of the expansion has the shape of a crossing passing one letter.** -/
theorem goodTable_shape {s t : ℕ × Bool} (h : Cat.GoodTable ws s t) {X : ℕ} (hX : X < Cat.n0 ws) :
    CrossShape (Cat.plusProgram ws) X s t := by
  obtain ⟨hs, ht, q, hq, b, ⟨sc, cc, h1, h2⟩ | ⟨M, N, hM, hN, -, -, -, h1, h2⟩⟩ := h
  · have hc := Cat.colourLetter_mem sc cc
    have hpn := Cat.portNode_lt ws q hq b
    have hla := Cat.leafAddr_lt ws _ hc
    have hge : ∀ af, 2 * Cat.n1 ws ≤ Cat.catAddr ws q b sc cc af := fun af => by
      simp only [PlusCatalogue.catAddr]; omega
    have hlg := leaf_gt_n0 (Cat := Cat) (ws := ws) (Cat.colourLetter sc cc)
    have hn01 := Cat.n0_lt_n1' ws
    refine ⟨hs, ht, Cat.portNode ws q b, Cat.leafAddr ws (Cat.colourLetter sc cc),
      Cat.leafAddr ws (Cat.colourLetter sc cc), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h1]; exact getD_of_getElem? (by rw [Cat.getElem?_catAddr ws q hq]; rfl)
    · rw [h2]; exact getD_of_getElem? (by rw [Cat.getElem?_catAddr ws q hq]; rfl)
    · rw [h1]; have := hge true; omega
    · rw [h1]; have := hge true; omega
    · rw [h2]; have := hge false; omega
    · rw [h2]; have := hge false; omega
    · exact ⟨_, _, getD_of_getElem? (Cat.getElem?_leafAddr ws _ hc)⟩
    · exact ⟨_, _, getD_of_getElem? (Cat.getElem?_leafAddr ws _ hc)⟩
    · omega
    · rw [h2]; have := hge false; omega
  · have hpn := Cat.portNode_lt ws q hq b
    have hlM := Cat.leafAddr_lt ws _ hM
    have hlN := Cat.leafAddr_lt ws _ hN
    have hge : ∀ a af, 18 * Cat.n1 ws ≤ Cat.transAddr ws q b a af := fun a af => by
      simp only [PlusCatalogue.transAddr]; omega
    have hlg := leaf_gt_n0 (Cat := Cat) (ws := ws) N
    have hn01 := Cat.n0_lt_n1' ws
    refine ⟨hs, ht, Cat.portNode ws q b, Cat.leafAddr ws M, Cat.leafAddr ws N, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h1]; exact getD_of_getElem? (by rw [Cat.getElem?_transAddr ws q hq b M hM]; rfl)
    · rw [h2]; exact getD_of_getElem? (by rw [Cat.getElem?_transAddr ws q hq b N hN]; rfl)
    · rw [h1]; have := hge M true; omega
    · rw [h1]; have := hge M true; omega
    · rw [h2]; have := hge N false; omega
    · rw [h2]; have := hge N false; omega
    · exact ⟨_, _, getD_of_getElem? (Cat.getElem?_leafAddr ws _ hM)⟩
    · exact ⟨_, _, getD_of_getElem? (Cat.getElem?_leafAddr ws _ hN)⟩
    · omega
    · rw [h2]; have := hge N false; omega

/-- A marker carries no occurrence of a flattened node. -/
theorem portOccs_marker {a : Letter} (ha : a ∈ Cat.letters) {X : ℕ} (hX : X < Cat.n0 ws) :
    portOccs (Cat.plusProgram ws) X (Cat.leafAddr ws a, true) = [] := by
  have hlg := leaf_gt_n0 (Cat := Cat) (ws := ws) a
  simp only [portOccs, List.map_eq_nil_iff]
  exact subOcc_of_letter ⟨_, _, getD_of_getElem? (Cat.getElem?_leafAddr ws _ ha)⟩ (by omega) _

end Plus

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)

/-- **The crossings of `D⁺` move an occurrence of a flattened node as a whole block** (Lemma 14.40, (R3)): a step at a
crossing between two occurrences of a flattened node moves the block of the target, which starts after the passing
letter, one place back to the block of the source, both read the same way, with the same letters. -/
theorem crossStep_shift (htr : Cat.TransColour) (r : Record) (hcov : r.Covered Cat K) {X : ℕ}
    (hX : X < Cat.n0 r.program) {B B' : OccBlock}
    (_hB : OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B)
    (hB' : OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B') {o : ℕ}
    (h : CrossStep (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X o B B') :
    ∃ l s t, (o, CExpr.table l s t) ∈ leavesFrom (Record.plusTagged Cat K r).2 0 ∧
      ∃ (js₀ j₀ : ℕ) (rv : Bool), 0 < j₀ ∧ j₀ + Record.flen Cat K r X ≤ (portWordAt (Record.tws Cat K r) t).length ∧
        js₀ + Record.flen Cat K r X ≤ (portWordAt (Record.tws Cat K r) s).length ∧
        (∀ q < Record.flen Cat K r X,
          (portWordAt (Record.tws Cat K r) t)[j₀ + q]? = (portWordAt (Record.tws Cat K r) s)[js₀ + q]?) ∧
        ∀ p < Record.flen Cat K r X,
          blockLetter (Record.tws Cat K r) X B' p = (o, (portWordAt (Record.tws Cat K r) s).length + j₀ +
            (if rv then Record.flen Cat K r X - 1 - p else p)) ∧
          blockLetter (Record.tws Cat K r) X B p = (o, js₀ + (if rv then Record.flen Cat K r X - 1 - p else p)) := by
  obtain ⟨l, s, t, hl, -, h2, -, h4, h5⟩ := h
  refine ⟨l, s, t, hl, ?_⟩
  rcases blk_table (Record.plusTagged_blk htr r hcov) 0 hl with hg | ⟨a, ha, rfl, rfl⟩
  · exact crossShape_shift hB' hl (goodTable_shape hg hX) h2 h4 h5
  · exfalso
    obtain ⟨e, he, he1, bp, hbp, -, hkd⟩ := hB'
    have hee : e = (o, CExpr.table l (Cat.leafAddr r.program a, true) (Cat.leafAddr r.program a, true)) :=
      leavesFrom_eq_of_fst he hl (by rw [he1, h2])
    subst hee
    simp only [leafPorts, List.mem_cons, List.not_mem_nil, or_false] at hbp
    have hnil := portOccs_marker (Cat := Cat) (ws := r.program) ha hX
    rcases hbp with rfl | rfl <;>
      · change (B'.off, B'.rev) ∈ portOccs (Cat.plusProgram r.program) X _ at hkd
        rw [hnil] at hkd; simp at hkd

/-- **The crossings of `D⁺` continue the letters of an occurrence**, letter by letter: the letter `j ≥ 1` of the
target continues the same letter of the source. -/
theorem crossStep_letters (htr : Cat.TransColour) (r : Record) (hcov : r.Covered Cat K) {X : ℕ}
    (hX : X < Cat.n0 r.program) {B B' : OccBlock}
    (_hB : OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B)
    (hB' : OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B') {o : ℕ}
    (h : CrossStep (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X o B B') :
    ∃ l s t, (o, CExpr.table l s t) ∈ leavesFrom (Record.plusTagged Cat K r).2 0 ∧
      ∀ p < Record.flen Cat K r X, ∃ j, 0 < j ∧ j < (portWordAt (Record.tws Cat K r) t).length ∧
        blockLetter (Record.tws Cat K r) X B' p = (o, (portWordAt (Record.tws Cat K r) s).length + j) ∧
        blockLetter (Record.tws Cat K r) X B p =
          (o, tableCont (Record.tws Cat K r) s (portWordAt (Record.tws Cat K r) s).length j) ∧
        (portWordAt (Record.tws Cat K r) t)[j]? =
          (portWordAt (Record.tws Cat K r) s)[tableCont (Record.tws Cat K r) s
            (portWordAt (Record.tws Cat K r) s).length j]? := by
  obtain ⟨l, s, t, hl, js₀, j₀, rv, hj0, hjt, hjs, hlet, hall⟩ := crossStep_shift Cat K htr r hcov hX _hB hB' h
  obtain ⟨l', s', t', hl', -, -, -, -, h5⟩ := h
  have hlt : (o, CExpr.table l' s' t') = (o, CExpr.table l s t) := leavesFrom_eq_of_fst hl' hl rfl
  simp only [Prod.mk.injEq, CExpr.table.injEq, true_and] at hlt
  obtain ⟨rfl, rfl, rfl⟩ := hlt
  refine ⟨l', s', t', hl, fun p hp => ?_⟩
  obtain ⟨j, hj, e1, e2⟩ := h5 p hp
  obtain ⟨a1, a2⟩ := hall p hp
  have f1 := e1
  have f2 := e2
  rw [a1] at f1
  rw [a2] at f2
  simp only [Prod.mk.injEq, true_and] at f1 f2
  have hq : (if rv then Record.flen Cat K r X - 1 - p else p) < Record.flen Cat K r X := by split <;> omega
  refine ⟨j, by omega, hj, e1, e2, ?_⟩
  rw [← f2, show j = j₀ + (if rv then Record.flen Cat K r X - 1 - p else p) by omega]
  exact hlet _ hq

end SymPlGH.Paper.Section14Record
