module

public import SymPlGH.Paper.Section14RecordPlusRunsChainFlatDSlots
public import SymPlGH.Paper.Section14RecordPlusRunsChainCover
public import SymPlGH.Paper.Section14RecordPlusRunsChainTopsPlus
public import SymPlGH.Paper.Section14RecordPlusEntryDecoRuns
public import SymPlGH.Paper.Section14RecordPlusEntryValuesBlocks

/-!
# The letters of a spelling in `D⁺` (Section 14.10, Lemma 14.47; Lemma 14.37)

In the flattened program `flatD wl` the spelling of a letter node `i` with the string `w` occupies the block from
`b = flatBlockStart i`: the letter `m` at `b + 3m + 1`, its decoration at `b + 3m + 2`, the prefix of `m + 1` letters at
`b + 3m + 3`, read last letter first, up to the address `b + 3|w|` of the node (`flatD_spell`, `flatD_spell_word`).
An occurrence of the letter `m` in `D⁺` lies in an occurrence of the node, at the letter `|w| - 1 - m` of its string
(`Record.spellOcc_top`): its letter is an occurrence letter of the leaf `i`. The decorated program labels that letter
with the start of the run of the letter `|w| - 1 - m` of `i` (`Record.plusDeco_spell_label`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner

section Blocks

variable (wl : ℕ → Word)

theorem spellD_getD_letter (L : ℕ → ℕ × ℕ) (b : ℕ) : ∀ (w : Word) (m : ℕ), m < w.length →
    ∃ x, (spellD L b w).getD (3 * m + 1) .empty = .letter (x, L m)
  | [], m, hm => by simp at hm
  | x :: w, m, hm => by
      simp only [spellD]
      have hl := length_spellD L b w
      rcases Nat.lt_or_ge m w.length with h | h
      · obtain ⟨y, e⟩ := spellD_getD_letter L b w m h
        exact ⟨y, by rw [List.getD_append _ _ _ _ (by omega)]; exact e⟩
      · have hm' : m = w.length := by simp at hm; omega
        subst hm'
        refine ⟨x, ?_⟩
        rw [List.getD_append_right _ _ _ _ (by omega), hl]
        rw [show 3 * w.length + 1 - (3 * w.length + 1) = 0 by omega]; rfl

/-- **The nodes of a spelling block** of the flattened program. -/
theorem flatD_spell (ws : WordProgram) {i : ℕ} (hi : i < ws.length) {c : ℕ} {o : Bool}
    (hl : ws.getD i .empty = .letter c o) {b n : ℕ} (hb : flatBlockStart wl ws i = b)
    (hn : (flatLetter wl (c, o)).length = n) {m : ℕ} (hm : m < n) :
    (∃ a e, (flatD wl ws).getD (b + 3 * m + 1) .empty = .letter a e) ∧
    (flatD wl ws).getD (b + 3 * m + 2) .empty = .cat (b + 3 * m + 1) (b + 3 * m + 2) ∧
    (flatD wl ws).getD (b + 3 * m + 3) .empty = .cat (b + 3 * m + 2) (b + 3 * m) := by
  subst hb hn
  have hbl : blockLen wl (ws.getD i .empty) = 3 * (flatLetter wl (c, o)).length + 1 := by rw [hl]; rfl
  have g : ∀ k, k < 3 * (flatLetter wl (c, o)).length + 1 →
      (flatD wl ws).getD (flatBlockStart wl ws i + k) .empty =
        ((spellD (fun j => ((0 : ℕ), (0 : ℕ))) (flatBlockStart wl ws i) (flatLetter wl (c, o))).getD k
          .empty).eraseAt (flatBlockStart wl ws i + k) := by
    intro k hk
    rw [flatD_getD_block wl ws hi (by rw [hbl]; exact hk), hl]
    rfl
  obtain ⟨e2, e3, p, e1⟩ := spellD_getD (fun j => ((0 : ℕ), (0 : ℕ))) (flatBlockStart wl ws i) _ m hm
  refine ⟨⟨p.1.1, p.1.2, ?_⟩, ?_, ?_⟩
  · rw [show flatBlockStart wl ws i + 3 * m + 1 = flatBlockStart wl ws i + (3 * m + 1) by omega, g _ (by omega), e1]
    rfl
  · rw [show flatBlockStart wl ws i + 3 * m + 2 = flatBlockStart wl ws i + (3 * m + 2) by omega, g _ (by omega), e2]
    simp only [DecoNode.eraseAt]
  · rw [show flatBlockStart wl ws i + 3 * m + 3 = flatBlockStart wl ws i + (3 * m + 3) by omega, g _ (by omega), e3]
    rfl

theorem flatD_spell_zero (ws : WordProgram) {i : ℕ} (hi : i < ws.length) {c : ℕ} {o : Bool}
    (hl : ws.getD i .empty = .letter c o) {b : ℕ} (hb : flatBlockStart wl ws i = b) :
    (flatD wl ws).getD b .empty = .empty := by
  subst hb
  have h := flatD_getD_block wl ws hi (k := 0) (by rw [hl]; simp [blockLen])
  rw [Nat.add_zero] at h
  rw [h, hl]
  simp only [blockD]
  rw [spellD_getD_zero]
  rfl

theorem flatD_word_letter (ws : WordProgram) {X : ℕ} {a : ℕ} {e : Bool} (h : (flatD wl ws).getD X .empty = .letter a e) :
    ((flatD wl ws).word X).length = 1 := by
  rw [word_eq_readBefore, h]; rfl

/-- **The lengths of the words of a spelling block.** -/
theorem flatD_spell_word (ws : WordProgram) {i : ℕ} (hi : i < ws.length) {c : ℕ} {o : Bool}
    (hl : ws.getD i .empty = .letter c o) {b n : ℕ} (hb : flatBlockStart wl ws i = b)
    (hn : (flatLetter wl (c, o)).length = n) :
    (∀ m < n, ((flatD wl ws).word (b + 3 * m + 1)).length = 1 ∧ ((flatD wl ws).word (b + 3 * m + 2)).length = 1) ∧
    ∀ j ≤ n, ((flatD wl ws).word (b + 3 * j)).length = j := by
  have h1 : ∀ m < n, ((flatD wl ws).word (b + 3 * m + 1)).length = 1 ∧
      ((flatD wl ws).word (b + 3 * m + 2)).length = 1 := by
    intro m hm
    obtain ⟨⟨a, e, hle⟩, hde, -⟩ := flatD_spell wl ws hi hl hb hn hm
    have l1 := flatD_word_letter wl ws hle
    refine ⟨l1, ?_⟩
    rw [cat_facts hde, if_pos (by omega), if_neg (lt_irrefl _), List.append_nil, l1]
  refine ⟨h1, ?_⟩
  intro j
  induction j with
  | zero =>
      intro _
      rw [Nat.mul_zero, Nat.add_zero, word_eq_readBefore, flatD_spell_zero wl ws hi hl hb]; rfl
  | succ j ih =>
      intro hj
      obtain ⟨-, -, hc⟩ := flatD_spell wl ws hi hl hb hn (m := j) (by omega)
      rw [show b + 3 * (j + 1) = b + 3 * j + 3 by omega,
        cat_facts hc, if_pos (by omega), if_pos (by omega), List.length_append, (h1 j (by omega)).2,
        ih (by omega)]
      omega

/-- **An address inside a spelling block, before its last node, is no address of a node.** -/
theorem flatD_spell_nonTop (ws : WordProgram) {i : ℕ} (hi : i < ws.length) {k : ℕ}
    (hk : k + 1 < blockLen wl (ws.getD i .empty)) : ∀ l, flatAddrD wl ws l ≠ flatBlockStart wl ws i + k := by
  intro l hl
  rcases Nat.lt_or_ge l ws.length with h | h
  · rw [flatAddrD_eq wl ws h] at hl
    have hp := blockLen_pos wl (ws.getD l .empty)
    obtain ⟨rfl, e⟩ := block_unique wl ws h hi (k := blockLen wl (ws.getD l .empty) - 1) (k' := k) (by omega)
      (by omega) (by omega)
    omega
  · rw [flatAddrD_of_ge wl ws h] at hl
    unfold flatBlockStart at hl
    omega

/-- **The nodes of the block of `i`** in the decorated program of the strings, with their labels. -/
theorem decoFlat_getD_block (lab : ℕ → ℕ → ℕ × ℕ) (ws : WordProgram) {i : ℕ} (hi : i < ws.length) {k : ℕ}
    (hk : k < blockLen wl (ws.getD i .empty)) :
    (decoFlat wl lab ws).getD (flatBlockStart wl ws i + k) .empty =
      (blockD wl lab (addrsFrom wl 1 ws) (flatBlockStart wl ws i) i (ws.getD i .empty)).getD k .empty := by
  have hd : decoFlat wl lab ws = (.empty :: blocksFrom wl lab (addrsFrom wl 1 ws) 1 0
      (ws.take i)) ++ (blockD wl lab (addrsFrom wl 1 ws) (flatBlockStart wl ws i) i (ws.getD i .empty) ++
        blocksFrom wl lab (addrsFrom wl 1 ws) (flatBlockStart wl ws i + blockLen wl (ws.getD i .empty))
          (i + 1) (ws.drop (i + 1))) := by
    unfold decoFlat
    rw [show blocksFrom wl lab (addrsFrom wl 1 ws) 1 0 ws =
      blocksFrom wl lab (addrsFrom wl 1 ws) 1 0 (ws.take i ++ ws.getD i .empty :: ws.drop (i + 1))
      from congrArg _ (split_getD ws hi)]
    rw [blocksFrom_append]
    simp only [blocksFrom, List.length_take, Nat.min_eq_left hi.le, Nat.zero_add, List.cons_append, flatBlockStart]
  rw [hd]
  have l1 : (DecoNode.empty :: blocksFrom wl lab (addrsFrom wl 1 ws) 1 0 (ws.take i)).length =
      flatBlockStart wl ws i := by
    simp only [List.length_cons, length_blocksFrom, flatBlockStart]; omega
  rw [← l1, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left,
    List.getD_append _ _ _ _ (by rw [length_blockD]; exact hk)]

/-- **A letter node of the flattened program is a letter of a spelling.** -/
theorem flatD_letter_spell (ws : WordProgram) {X : ℕ} (hX : X < (flatD wl ws).length) {a : ℕ} {e : Bool}
    (h : (flatD wl ws).getD X .empty = .letter a e) :
    ∃ i < ws.length, ∃ (c : ℕ) (o : Bool), ws.getD i .empty = .letter c o ∧
      ∃ m < (flatLetter wl (c, o)).length, X = flatBlockStart wl ws i + 3 * m + 1 := by
  have hX0 : 0 < X := by
    rcases Nat.eq_zero_or_pos X with rfl | hp
    · rw [flatD_getD_zero] at h; cases h
    · exact hp
  obtain ⟨i, hi, k, hk, rfl⟩ := block_decomp wl ws hX0 hX
  rw [flatD_getD_block wl ws hi hk] at h
  cases hg : ws.getD i .empty with
  | empty =>
      rw [hg] at hk h; simp only [blockLen] at hk
      obtain rfl : k = 0 := by omega
      cases h
  | cat l r' =>
      rw [hg] at hk h; simp only [blockLen] at hk
      interval_cases k <;> cases h
  | dual j =>
      rw [hg] at hk h; simp only [blockLen] at hk
      interval_cases k <;> cases h
  | letter c o =>
      rw [hg] at hk h; simp only [blockLen] at hk
      simp only [blockD] at h
      refine ⟨i, hi, c, o, hg, ?_⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · rw [spellD_getD_zero] at h; cases h
      obtain ⟨m, hm⟩ : ∃ m, k = 3 * m + 1 ∨ k = 3 * m + 2 ∨ k = 3 * m + 3 := ⟨(k - 1) / 3, by omega⟩
      have hmw : m < (flatLetter wl (c, o)).length := by omega
      obtain ⟨e2, e3, -, -⟩ := spellD_getD (fun j => ((0 : ℕ), (0 : ℕ))) (flatBlockStart wl ws i) _ m hmw
      rcases hm with rfl | rfl | rfl
      · exact ⟨m, hmw, by omega⟩
      · rw [e2] at h; cases h
      · rw [e3] at h; cases h

end Blocks

/-! ## Occurrences of the letters of a spelling -/

section Occ

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record} {wl : ℕ → Word}

theorem n0_eq_flatD (hf : ∀ ws, Cat.flat ws = flatD wl ws) : Cat.n0 r.program = (flatD wl r.program).length := by
  unfold PlusCatalogue.n0; rw [hf]

theorem tws_getD_spell (hf : ∀ ws, Cat.flat ws = flatD wl ws) {X : ℕ} (hX : X < (flatD wl r.program).length) :
    (Record.tws Cat K r).getD X .empty = (flatD wl r.program).getD X .empty :=
  tws_getD_flatD hf (by rw [n0_eq_flatD hf]; exact hX)

theorem flen_spell (hf : ∀ ws, Cat.flat ws = flatD wl ws) {X : ℕ} (hX : X < (flatD wl r.program).length) :
    Record.flen Cat K r X = ((flatD wl r.program).word X).length := by
  unfold Record.flen
  rw [tws_word_flat Cat K r (by rw [n0_eq_flatD hf]; exact hX), hf]

/-- One step up a spelling: an occurrence of a node of a spelling block that is no address of a node is the
occurrence at its only slot. -/
theorem occ_up (hf : ∀ ws, Cat.flat ws = flatD wl ws) (ha : ∀ ws, Cat.flatAddr ws = flatAddrD wl ws)
    (hcov : r.Covered Cat K) {X j c : ℕ} (hX : X < j) (hj : j < (flatD wl r.program).length)
    (hch : childAt (flatD wl r.program) j c = some X) (htop : ∀ l, flatAddrD wl r.program l ≠ X) {B : OccBlock}
    (hB : OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B) :
    ∃ s : ℕ × ℕ × Bool, Record.slotOf Cat K r j c = some s ∧ ∃ B', OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 j B' ∧
      B = subBlock (Record.flen Cat K r j) s.2.1 (Record.flen Cat K r X) s.2.2 B' := by
  have hX0 : X < Cat.n0 r.program := by rw [n0_eq_flatD hf]; omega
  have hfa : ∀ q, Cat.flatAddr r.program q < Cat.n0 r.program := by
    intro q; rw [ha, n0_eq_flatD hf]; exact flatAddrD_lt_length wl r.program q
  rcases occAt_cover Cat K r hX0 hB with hr | ⟨ic, hic, s, hs, B', hB', rfl⟩
  · rw [Record.directRoots_nonTop hcov hfa (fun q hq => htop q (by rw [← ha]; exact hq))] at hr
    simp at hr
  · obtain ⟨h1, h2, h3⟩ := childAt_flatD_of_mem hf hic
    obtain ⟨e1, e2⟩ := flatD_ref_unique wl r.program htop h2 hj h3 hch h1 hX
    obtain ⟨i', c'⟩ := ic
    simp only at e1 e2
    subst e1; subst e2
    exact ⟨s, hs, B', hB', rfl⟩

/-- **An occurrence of a letter of a spelling lies in an occurrence of the node**: the letter `0` of an occurrence of
the letter `m` of the spelling of the letter node `i` (string `w`) is an occurrence letter of the node at its letter
`|w| - 1 - m`. -/
theorem Record.spellOcc_top (hf : ∀ ws, Cat.flat ws = flatD wl ws) (ha : ∀ ws, Cat.flatAddr ws = flatAddrD wl ws)
    (hcov : r.Covered Cat K) {i : ℕ} (hi : i < r.program.length) {c : ℕ} {o : Bool}
    (hl : r.program.getD i .empty = .letter c o) {m : ℕ} (hm : m < (flatLetter wl (c, o)).length) {B : OccBlock}
    (hB : OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 (flatBlockStart wl r.program i + 3 * m + 1) B) :
    OccLetter (Record.tws Cat K r) (Record.plusTagged Cat K r).2 (Cat.flatAddr r.program i)
      ((flatLetter wl (c, o)).length - 1 - m)
      (blockLetter (Record.tws Cat K r) (flatBlockStart wl r.program i + 3 * m + 1) B 0) := by
  obtain ⟨b, hb⟩ : ∃ b, flatBlockStart wl r.program i = b := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, (flatLetter wl (c, o)).length = n := ⟨_, rfl⟩
  rw [hb] at hB ⊢
  rw [hn]
  rw [hn] at hm
  have hbl : blockLen wl (r.program.getD i .empty) = 3 * n + 1 := by rw [hl, ← hn]; rfl
  have hend : b + 3 * n + 1 ≤ (flatD wl r.program).length := by
    have := blockStart_succ_le wl r.program hi
    rw [blockStart_succ wl r.program hi, hbl, hb] at this; omega
  have htop : flatAddrD wl r.program i = b + 3 * n := by rw [flatAddrD_eq wl r.program hi, hbl, hb]; omega
  obtain ⟨hw1, hwj⟩ := flatD_spell_word wl r.program hi hl hb hn
  have nonTop : ∀ k, k < 3 * n → ∀ l, flatAddrD wl r.program l ≠ b + k := by
    intro k hk; rw [← hb]; exact flatD_spell_nonTop wl r.program hi (by rw [hbl]; omega)
  have fl : ∀ X, X < (flatD wl r.program).length →
      ((Record.tws Cat K r).word X).length = ((flatD wl r.program).word X).length :=
    fun X hX => flen_spell hf hX
  -- the prefixes of the spelling
  have up : ∀ d, ∀ j, j + d = n → m < j → ∀ B, OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 (b + 3 * j) B →
      ∃ T, OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 (b + 3 * n) T ∧
        ∀ p < j, blockLetter (Record.tws Cat K r) (b + 3 * j) B p = blockLetter (Record.tws Cat K r) (b + 3 * n) T (n - j + p) := by
    intro d
    induction d with
    | zero =>
        intro j hj _ B hB
        obtain rfl : j = n := by omega
        exact ⟨B, hB, fun p _ => by rw [Nat.sub_self, Nat.zero_add]⟩
    | succ d ih =>
        intro j hj hmj B hB
        obtain ⟨-, -, hc⟩ := flatD_spell wl r.program hi hl hb hn (m := j) (by omega)
        have hch : childAt (flatD wl r.program) (b + 3 * j + 3) 1 = some (b + 3 * j) := by
          simp only [childAt, hc]
        obtain ⟨s, hs, B', hB', rfl⟩ := occ_up hf ha hcov (by omega) (by omega) hch (nonTop (3 * j) (by omega)) hB
        have hsl : Record.slotOf Cat K r (b + 3 * j + 3) 1 =
            some (b + 3 * j, Record.flen Cat K r (b + 3 * j + 2), false) := by
          unfold Record.slotOf
          rw [tws_getD_spell hf (by omega), hc]
          simp
        rw [hsl, Option.some.injEq] at hs
        subst hs
        obtain ⟨T, hT, hTl⟩ := ih (j + 1) (by omega) (by omega) B' (by
          rw [show b + 3 * (j + 1) = b + 3 * j + 3 by omega]; exact hB')
        refine ⟨T, hT, fun p hp => ?_⟩
        have l2 : Record.flen Cat K r (b + 3 * j + 2) = 1 := by
          rw [flen_spell hf (by omega)]; exact (hw1 j (by omega)).2
        have lj : ((Record.tws Cat K r).word (b + 3 * j)).length = j := by rw [fl _ (by omega)]; exact hwj j (by omega)
        have lj1 : ((Record.tws Cat K r).word (b + 3 * j + 3)).length = j + 1 := by
          rw [fl _ (by omega), show b + 3 * j + 3 = b + 3 * (j + 1) by omega]; exact hwj (j + 1) (by omega)
        simp only [l2]
        unfold Record.flen
        rw [blockLetter_subBlockV 1 false B' (by omega) (by omega)]
        have := hTl (1 + p) (by omega)
        rw [show b + 3 * (j + 1) = b + 3 * j + 3 by omega] at this
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [this]
        congr 1
        omega
  -- the decoration and the letter
  obtain ⟨⟨a, e, hle⟩, hde, hc⟩ := flatD_spell wl r.program hi hl hb hn hm
  have hchY : childAt (flatD wl r.program) (b + 3 * m + 3) 0 = some (b + 3 * m + 2) := by simp only [childAt, hc]
  have hchL : childAt (flatD wl r.program) (b + 3 * m + 2) 0 = some (b + 3 * m + 1) := by simp only [childAt, hde]
  obtain ⟨s, hs, Y, hY, rfl⟩ := occ_up hf ha hcov (by omega) (by omega) hchL (nonTop (3 * m + 1) (by omega)) hB
  have hsl : Record.slotOf Cat K r (b + 3 * m + 2) 0 = some (b + 3 * m + 1, 0, false) := by
    unfold Record.slotOf; rw [tws_getD_spell hf (by omega), hde]; simp
  rw [hsl, Option.some.injEq] at hs
  subst hs
  obtain ⟨s, hs, Z, hZ, rfl⟩ := occ_up hf ha hcov (by omega) (by omega) hchY (nonTop (3 * m + 2) (by omega)) hY
  have hsl' : Record.slotOf Cat K r (b + 3 * m + 3) 0 = some (b + 3 * m + 2, 0, false) := by
    unfold Record.slotOf; rw [tws_getD_spell hf (by omega), hc]; simp
  rw [hsl', Option.some.injEq] at hs
  subst hs
  obtain ⟨T, hT, hTl⟩ := up (n - (m + 1)) (m + 1) (by omega) (by omega) Z (by
    rw [show b + 3 * (m + 1) = b + 3 * m + 3 by omega]; exact hZ)
  have l1 : ((Record.tws Cat K r).word (b + 3 * m + 1)).length = 1 := by rw [fl _ (by omega)]; exact (hw1 m hm).1
  have l2 : ((Record.tws Cat K r).word (b + 3 * m + 2)).length = 1 := by rw [fl _ (by omega)]; exact (hw1 m hm).2
  have l3 : ((Record.tws Cat K r).word (b + 3 * m + 3)).length = m + 1 := by
    rw [fl _ (by omega), show b + 3 * m + 3 = b + 3 * (m + 1) by omega]; exact hwj (m + 1) (by omega)
  have ln : ((Record.tws Cat K r).word (b + 3 * n)).length = n := by rw [fl _ (by omega)]; exact hwj n le_rfl
  rw [occLetter_iff]
  refine ⟨by rw [ha, htop, ln]; omega, T, by rw [ha, htop]; exact hT, ?_⟩
  unfold Record.flen
  dsimp only
  rw [blockLetter_subBlockV 0 false _ (by omega) (by omega)]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
  rw [blockLetter_subBlockV 0 false Z (by omega) (by omega)]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
  have := hTl 0 (by omega)
  rw [show b + 3 * (m + 1) = b + 3 * m + 3 by omega] at this
  rw [this, ha, htop]
  congr 1
  omega

/-- **The label of a letter of a spelling** in the decorated program of `D⁺`: the letter `m` of the spelling of the
letter node `i` (string `w`) carries the label of the start of the run of the letter `|w| - 1 - m` of `i`. -/
theorem Record.plusDeco_spell_label {i : ℕ} (hi : i < r.program.length)
    {c : ℕ} {o : Bool} (hl : r.program.getD i .empty = .letter c o) {m : ℕ} (hm : m < (flatLetter wl (c, o)).length)
    (dl : DecoLetter) :
    (((Record.plusDecoProgram Cat wl K r).word (flatBlockStart wl r.program i + 3 * m + 1)).getD 0 dl).2.1 =
      Record.plusLab Cat wl K r i ((flatLetter wl (c, o)).length - 1 - m) := by
  have hbl : blockLen wl (r.program.getD i .empty) = 3 * (flatLetter wl (c, o)).length + 1 := by rw [hl]; rfl
  have hend := blockStart_succ_le wl r.program hi
  rw [blockStart_succ wl r.program hi, hbl] at hend
  unfold Record.plusDecoProgram plusDeco
  rw [DecoProgram.word_append _ _ (by rw [length_decoFlat, ← length_flatD]; omega), DecoProgram.word_eq_node]
  unfold DecoProgram.node
  rw [show flatBlockStart wl r.program i + 3 * m + 1 = flatBlockStart wl r.program i + (3 * m + 1) by omega,
    decoFlat_getD_block wl _ r.program hi (by rw [hbl]; omega), hl]
  simp only [blockD]
  obtain ⟨x, hx⟩ := spellD_getD_letter (fun j => Record.plusLab Cat wl K r i ((flatLetter wl (c, o)).length - 1 - j))
    (flatBlockStart wl r.program i) _ m hm
  rw [hx]
  rfl

/-- **A letter node of `D⁺` below the flattened prefix is a letter of a spelling.** -/
theorem Record.letterNode_spell (hf : ∀ ws, Cat.flat ws = flatD wl ws) {X : ℕ} (hX : X < Cat.n0 r.program)
    (hlet : Record.isLetterNode Cat K r X = true) :
    ∃ i < r.program.length, ∃ (c : ℕ) (o : Bool), r.program.getD i .empty = .letter c o ∧
      ∃ m < (flatLetter wl (c, o)).length, X = flatBlockStart wl r.program i + 3 * m + 1 := by
  have hX' : X < (flatD wl r.program).length := by rw [← n0_eq_flatD hf]; exact hX
  unfold Record.isLetterNode at hlet
  rw [tws_getD_spell hf hX'] at hlet
  split at hlet
  · next a e h => exact flatD_letter_spell wl r.program hX' h
  · cases hlet

end Occ

end SymPlGH.Paper.Section14Record
