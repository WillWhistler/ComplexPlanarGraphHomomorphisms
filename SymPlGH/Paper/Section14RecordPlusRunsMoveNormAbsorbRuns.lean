module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormAbsorb
public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormMergeRuns
public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormMergeOcc

/-!
# Absorbing a crossing into a readout leaf keeps the runs of the diagram (Lemma
14.39(d))

`Record.AbsorbItems`: the record `r'` is the record `r` with the crossing `kc` (by `pc`, of `Lc` letters) absorbed into
the readout leaf `kr` (by `z`, of `Lz` letters, `d` absorbed crossings) as the readout leaf `key` by the node `P`
(`dx z x` with `dx`, `x` the string of `kc` and its dual), the nodes `N₀`, `N₁`, `P` written for it: the program, the
expressions and the contents stay; every entry of every reading follows the step; the occurrences of an old node in
the string of `key` are those at the near side of `kc`, at `kr` moved on by `Lc`, and at the far side of `kc` moved
on by `Lc + Lz`; the new nodes occur nowhere in `r` and once in the string of `key`. Then `absorbW` renames the
letters (`runIso_absorb`), and absorbing keeps the runs of the diagram (`plusRunInvW_absorb`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit)

/-- **Absorbing a crossing into a readout leaf on the items of a record**, from `r` to `r'`. -/
structure Record.AbsorbItems (r r' : Record) (key kc kr n m pc z d dx x N₀ N₁ P : ℕ) : Prop where
  program : r'.program = r.program
  exprs : r'.exprs = r.exprs
  forms : r'.forms = r.forms
  backward : Backward r.program
  faces : r'.faces = r.faces.map fun f => (f.1, f.2.1.map (NormStep.absorb key kc kr n m P).applyItems, f.2.2)
  segs : ∀ f ∈ r.faces, ∀ its ∈ f.2.1, AbsorbSegs kc kr pc z its
  ne₁ : key ≠ kc
  ne₂ : key ≠ kr
  itemFresh : ∀ it ∈ r.allItems, it.key ≠ key
  crossFresh : ∀ p, (key, p) ∉ Record.crossingItems r
  readFresh : ∀ p d', (key, p, d') ∉ Record.readoutItems r
  crossC : (kc, pc) ∈ Record.crossingItems r
  uniqC : ∀ p, (kc, p) ∈ Record.crossingItems r → p = pc
  readR : (kr, z, d) ∈ Record.readoutItems r
  uniqR : ∀ p d', (kr, p, d') ∈ Record.readoutItems r → p = z ∧ d' = d
  notReadC : ∀ p d', (kc, p, d') ∉ Record.readoutItems r
  notCrossR : ∀ p, (kr, p) ∉ Record.crossingItems r
  crossings : ∀ y, y ∈ Record.crossingItems r' ↔ y ∈ Record.crossingItems r ∧ y.1 ≠ kc
  readouts : ∀ y, y ∈ Record.readoutItems r' ↔ y = (key, P, d + 1) ∨ (y ∈ Record.readoutItems r ∧ y.1 ≠ kr)
  invs : ∀ κ, κ ≠ kc → (Record.crossingInvs r').lookup κ = (Record.crossingInvs r).lookup κ
  inProg : pc < r.program.length ∧ z < r.program.length ∧ N₀ < r.program.length ∧ N₁ < r.program.length ∧
    P < r.program.length
  nodeP : nodeAt r.program P = .cat N₁ x
  nodeN₁ : nodeAt r.program N₁ = .cat dx z
  nodeN₀ : nodeAt r.program N₀ = .dual pc
  shape : (dx = N₀ ∧ x = pc) ∨ (dx = pc ∧ x = N₀)
  order : N₀ < N₁ ∧ N₁ < P ∧ pc < N₀ ∧ z < N₀
  occRead : ∀ q < r.program.length, q ≠ N₀ → q ≠ N₁ → q ≠ P → ∀ kd : ℕ × Bool,
    kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) (Cat.flatAddr r.program P, false) ↔
    kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
      (Cat.flatAddr r.program pc, Record.sideDual r kc 0) ∨
    (Record.itemLen Cat r pc ≤ kd.1 ∧ (kd.1 - Record.itemLen Cat r pc, kd.2) ∈
      portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) (Cat.flatAddr r.program z, false)) ∨
    (Record.itemLen Cat r pc + Record.itemLen Cat r z ≤ kd.1 ∧
      (kd.1 - Record.itemLen Cat r pc - Record.itemLen Cat r z, kd.2) ∈
      portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
        (Cat.flatAddr r.program pc, Record.sideDual r kc 1))
  newAbsent : ∀ q, (q = N₀ ∨ q = N₁ ∨ q = P) → (∀ p y, ¬ Record.WOcc Cat K r q p y) ∧
    ∀ B, ¬ Record.WBlockAt Cat K r q B
  newKey : ∀ q, (q = N₀ ∨ q = N₁ ∨ q = P) → ∃ kd₀ : ℕ × Bool,
    ∀ kd, kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
      (Cat.flatAddr r.program P, false) ↔ kd = kd₀

/-! ## The readout pairs -/

theorem readoutPairs_shift (r : Record) : ∀ (d p off : ℕ),
    Record.readoutPairs Cat r p d off = (Record.readoutPairs Cat r p d 0).map fun ij => (ij.1 + off, ij.2 + off)
  | 0, _, _ => rfl
  | d + 1, p, off => by
    simp only [Record.readoutPairs]
    split
    · next l y _ =>
      split
      · next dx z' _ =>
        rw [readoutPairs_shift r d z' (off + _), readoutPairs_shift r d z' (0 + _), List.map_append, List.map_map,
          List.map_map]
        congr 1
        · apply List.map_congr_left; intro i hi; rw [List.mem_range] at hi
          simp only [Function.comp, Prod.mk.injEq]; omega
        · apply List.map_congr_left; intro ij _; simp only [Function.comp, Prod.mk.injEq]; omega
      · rfl
    · rfl

theorem itemLen_cat {r : Record} (hb : Backward r.program) {i a c : ℕ} (hi : i < r.program.length)
    (hn : nodeAt r.program i = .cat a c) :
    Record.itemLen Cat r i = Record.itemLen Cat r a + Record.itemLen Cat r c := by
  have hac : a < i ∧ c < i := by
    have := hb i hi
    unfold nodeAt at hn
    rw [List.getD_eq_getElem _ _ hi] at hn
    rw [hn] at this; exact this
  unfold Record.itemLen PlusCatalogue.flatW
  rw [word_eq_readBefore r.program i]
  unfold nodeAt at hn
  rw [hn]
  simp [WordNode.read, hac.1, hac.2]

theorem itemLen_dual {r : Record} (hb : Backward r.program) {i a : ℕ} (hi : i < r.program.length)
    (hn : nodeAt r.program i = .dual a) : Record.itemLen Cat r i = Record.itemLen Cat r a := by
  have ha : a < i := by
    have := hb i hi
    unfold nodeAt at hn
    rw [List.getD_eq_getElem _ _ hi] at hn
    rw [hn] at this; exact this
  unfold Record.itemLen PlusCatalogue.flatW
  rw [word_eq_readBefore r.program i]
  unfold nodeAt at hn
  rw [hn]
  simp only [WordNode.read, ha, if_true, Cat.flatMap_wl_dualWord, length_dualWord]

/-- **The readout pairs of a node lie in its string.** -/
theorem readoutPairs_bound {r : Record} (hb : Backward r.program) : ∀ (d p : ℕ), p < r.program.length →
    ∀ ij ∈ Record.readoutPairs Cat r p d 0, ij.1 < Record.itemLen Cat r p ∧ ij.2 < Record.itemLen Cat r p
  | 0, _, _, ij, h => by simp [Record.readoutPairs] at h
  | d + 1, p, hp, ij, h => by
    simp only [Record.readoutPairs] at h
    split at h
    · next l y hl =>
      split at h
      · next dx z' hd =>
        have hlp : l < p ∧ y < p := by
          have := hb p hp; unfold nodeAt at hl; rw [List.getD_eq_getElem _ _ hp] at hl; rw [hl] at this; exact this
        have hll : l < r.program.length := by omega
        have hdz : dx < l ∧ z' < l := by
          have := hb l hll; unfold nodeAt at hd; rw [List.getD_eq_getElem _ _ hll] at hd; rw [hd] at this; exact this
        have e₁ := itemLen_cat Cat hb hp hl
        have e₂ := itemLen_cat Cat hb hll hd
        rw [readoutPairs_shift] at h
        rcases List.mem_append.mp h with h | h
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
          rw [List.mem_range] at hi
          simp only [Nat.zero_add]; omega
        · obtain ⟨ij', hij', rfl⟩ := List.mem_map.mp h
          have := readoutPairs_bound hb d z' (by omega) ij' hij'
          simp only []; omega
      · simp at h
    · simp at h

/-! ## The parts of the record that an absorption keeps -/

section Parts

variable {Cat K} {r r' : Record} {key kc kr n m pc z d dx x N₀ N₁ P : ℕ}
  (h : Record.AbsorbItems Cat K r r' key kc kr n m pc z d dx x N₀ N₁ P)
include h

theorem Record.AbsorbItems.face_getD (f : ℕ) :
    r'.faces.getD f ([], [], 0) =
      ((r.faces.getD f ([], [], 0)).1,
        (r.faces.getD f ([], [], 0)).2.1.map (NormStep.absorb key kc kr n m P).applyItems,
        (r.faces.getD f ([], [], 0)).2.2) := by
  rw [h.faces, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases r.faces[f]? <;> rfl

theorem Record.AbsorbItems.same : Record.SameContents r r' where
  program := h.program
  exprs := h.exprs
  faces := by rw [h.faces, List.length_map]
  content f := by unfold Record.faceContent; rw [h.face_getD]
  forms := h.forms

theorem Record.AbsorbItems.itemLen (q : ℕ) : Record.itemLen Cat r' q = Record.itemLen Cat r q := by
  unfold Record.itemLen; rw [h.program]

theorem Record.AbsorbItems.readoutPairs : Record.readoutPairs Cat r' = Record.readoutPairs Cat r := by
  funext p d
  induction d generalizing p with
  | zero => funext off; rfl
  | succ d ih =>
    funext off
    simp only [Record.readoutPairs, h.program, h.itemLen, ih]

theorem Record.AbsorbItems.lenX : Record.itemLen Cat r x = Record.itemLen Cat r pc ∧
    Record.itemLen Cat r dx = Record.itemLen Cat r pc := by
  have e := itemLen_dual Cat h.backward h.inProg.2.2.1 h.nodeN₀
  rcases h.shape with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨rfl, e⟩
  · exact ⟨e, rfl⟩

theorem Record.AbsorbItems.lenP : Record.itemLen Cat r P =
    Record.itemLen Cat r pc + Record.itemLen Cat r z + Record.itemLen Cat r pc := by
  rw [itemLen_cat Cat h.backward h.inProg.2.2.2.2 h.nodeP, itemLen_cat Cat h.backward h.inProg.2.2.2.1 h.nodeN₁,
    h.lenX.1, h.lenX.2]

/-- **The readout pairs of the new readout leaf**: the near and the far side of the absorbed crossing, then the pairs
of the old readout leaf moved on by `Lc`. -/
theorem Record.AbsorbItems.pairsP : Record.readoutPairs Cat r P (d + 1) 0 =
    (List.range (Record.itemLen Cat r pc)).map (fun i => (i, Record.itemLen Cat r pc + Record.itemLen Cat r z +
      Record.itemLen Cat r pc - 1 - i)) ++
    (Record.readoutPairs Cat r z d 0).map fun ij => (ij.1 + Record.itemLen Cat r pc, ij.2 + Record.itemLen Cat r pc) := by
  simp only [Record.readoutPairs, h.nodeP, h.nodeN₁]
  rw [readoutPairs_shift Cat r d z, h.lenX.1, h.lenX.2]
  simp only [Nat.zero_add]

/-- **The letters of the readings after absorbing** are the old ones renamed. -/
theorem Record.AbsorbItems.readingSlots (f : ℕ) :
    Record.readingSlots Cat r' f = (Record.readingSlots Cat r f).map
      (absorbT key kc kr (Record.itemLen Cat r pc) (Record.itemLen Cat r z)) := by
  rw [readingSlots_eq, readingSlots_eq, h.face_getD]
  unfold Record.faceReading
  simp only []
  rw [slotsOf_flatten, slotsOf_flatten, List.map_flatMap, ← List.map_reverse, List.flatMap_map]
  apply List.flatMap_congr
  intro its hits
  rw [List.mem_reverse] at hits
  have hmem : r.faces.getD f ([], [], 0) ∈ r.faces := by
    rw [List.getD_eq_getElem?_getD]
    cases hf : r.faces[f]? with
    | none => rw [List.getD_eq_getElem?_getD, hf] at hits; simp at hits
    | some F => exact List.mem_of_getElem? hf
  exact slotsOf_absorb Cat h.program h.ne₁ h.ne₂ h.lenP (h.segs _ hmem its hits)
    (fun it hit => h.itemFresh it (List.mem_flatMap.mpr ⟨_, hmem, List.mem_flatten.mpr ⟨its, hits, hit⟩⟩))

theorem Record.AbsorbItems.cross_other {κ : ℕ} (hκ : κ ≠ kc) (p : ℕ) :
    (κ, p) ∈ Record.crossingItems r' ↔ (κ, p) ∈ Record.crossingItems r := by
  rw [h.crossings]; simp [hκ]

theorem Record.AbsorbItems.read_key (p d' : ℕ) : (key, p, d') ∈ Record.readoutItems r' ↔ p = P ∧ d' = d + 1 := by
  rw [h.readouts]
  constructor
  · rintro (e | ⟨hr, -⟩)
    · simp only [Prod.mk.injEq] at e; exact ⟨e.2.1, e.2.2⟩
    · exact absurd hr (h.readFresh p d')
  · rintro ⟨rfl, rfl⟩; exact .inl rfl

theorem Record.AbsorbItems.read_other {κ : ℕ} (hκ : κ ≠ key) (hκ' : κ ≠ kr) (p d' : ℕ) :
    (κ, p, d') ∈ Record.readoutItems r' ↔ (κ, p, d') ∈ Record.readoutItems r := by
  rw [h.readouts]
  constructor
  · rintro (e | ⟨hr, -⟩)
    · simp only [Prod.mk.injEq] at e; exact absurd e.1 hκ
    · exact hr
  · intro hr; exact .inr ⟨hr, hκ'⟩

theorem Record.AbsorbItems.sideDual {κ : ℕ} (hκ : κ ≠ kc) (c : ℕ) :
    Record.sideDual r' κ c = Record.sideDual r κ c := by
  unfold Record.sideDual; rw [h.invs κ hκ]

theorem Record.AbsorbItems.cross_key (p : ℕ) : (key, p) ∉ Record.crossingItems r' := fun hc =>
  h.crossFresh p ((h.cross_other h.ne₁ p).mp hc)

theorem Record.AbsorbItems.sideOcc_other {q κ c : ℕ} {kd : ℕ × Bool} (h₀ : κ ≠ key) (h₁ : κ ≠ kc) (h₂ : κ ≠ kr) :
    Record.SideOcc Cat r' q κ c kd ↔ Record.SideOcc Cat r q κ c kd := by
  unfold Record.SideOcc
  simp only [h.cross_other h₁, h.read_other h₀ h₂, h.program, h.sideDual h₁]

theorem Record.AbsorbItems.sideOcc_key {q c : ℕ} {kd : ℕ × Bool} :
    Record.SideOcc Cat r' q key c kd ↔ c = 2 ∧ kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
      (Cat.flatAddr r.program P, false) := by
  unfold Record.SideOcc
  have hc : ∀ p, (key, p) ∉ Record.crossingItems r' := h.cross_key
  simp only [hc, h.read_key, h.program, false_and, exists_false, false_or, or_false]
  constructor
  · rintro ⟨⟨p, d', ⟨rfl, rfl⟩, hc2⟩, p', ⟨d'', rfl, rfl⟩, hm⟩
    subst hc2
    exact ⟨rfl, by simpa [Record.sideDual] using hm⟩
  · rintro ⟨rfl, hm⟩
    exact ⟨⟨P, d + 1, ⟨rfl, rfl⟩, rfl⟩, P, ⟨d + 1, rfl, rfl⟩, by simpa [Record.sideDual] using hm⟩

theorem Record.AbsorbItems.sideOcc_kc {q c : ℕ} {kd : ℕ × Bool} :
    Record.SideOcc Cat r q kc c kd ↔ c < 2 ∧ kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
      (Cat.flatAddr r.program pc, Record.sideDual r kc c) := by
  unfold Record.SideOcc
  have hc : ∀ p, (kc, p) ∈ Record.crossingItems r ↔ p = pc := fun p => ⟨h.uniqC p, fun e => e ▸ h.crossC⟩
  simp only [hc, h.notReadC, false_and, exists_false, or_false, exists_eq_left, false_or]

theorem Record.AbsorbItems.sideOcc_kr {q c : ℕ} {kd : ℕ × Bool} :
    Record.SideOcc Cat r q kr c kd ↔ c = 2 ∧ kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
      (Cat.flatAddr r.program z, false) := by
  unfold Record.SideOcc
  have hr : ∀ p d', (kr, p, d') ∈ Record.readoutItems r ↔ p = z ∧ d' = d :=
    fun p d' => ⟨h.uniqR p d', fun ⟨e₁, e₂⟩ => e₁ ▸ e₂ ▸ h.readR⟩
  simp only [h.notCrossR, hr, false_and, exists_false, false_or]
  constructor
  · rintro ⟨⟨p, d', ⟨rfl, rfl⟩, hc2⟩, p', ⟨d'', rfl, rfl⟩, hm⟩
    subst hc2
    exact ⟨rfl, by simpa [Record.sideDual] using hm⟩
  · rintro ⟨rfl, hm⟩
    exact ⟨⟨z, d, ⟨rfl, rfl⟩, rfl⟩, z, ⟨d, rfl, rfl⟩, by simpa [Record.sideDual] using hm⟩

theorem Record.AbsorbItems.not_sideOcc_key {q c : ℕ} {kd : ℕ × Bool} : ¬ Record.SideOcc Cat r q key c kd := by
  rintro ⟨-, p', hp', -⟩
  rcases hp' with hp' | ⟨d', hp'⟩
  · exact h.crossFresh p' hp'
  · exact h.readFresh p' d' hp'

theorem Record.AbsorbItems.not_sideOcc'_old {q c κ : ℕ} {kd : ℕ × Bool} (hκ : κ = kc ∨ κ = kr) :
    ¬ Record.SideOcc Cat r' q κ c kd := by
  rintro ⟨-, p', hp', -⟩
  rcases hp' with hp' | ⟨d', hp'⟩
  · rcases hκ with rfl | rfl
    · exact ((h.crossings _).mp hp').2 rfl
    · exact h.notCrossR p' (((h.crossings _).mp hp').1)
  · rcases (h.readouts _).mp hp' with e | ⟨hr, hne⟩
    · simp only [Prod.mk.injEq] at e
      rcases hκ with rfl | rfl
      · exact h.ne₁ e.1.symm
      · exact h.ne₂ e.1.symm
    · rcases hκ with rfl | rfl
      · exact h.notReadC p' d' hr
      · exact hne rfl

end Parts

/-! ## The letters, the joins and the ends -/

section Letters

variable {Cat K} {r r' : Record} {key kc kr n m pc z d dx x N₀ N₁ P : ℕ}
  (h : Record.AbsorbItems Cat K r r' key kc kr n m pc z d dx x N₀ N₁ P)
include h

theorem Record.AbsorbItems.absorbT_read {κ j : ℕ} (h₀ : κ ≠ key) (h₂ : κ ≠ kr) :
    absorbT key kc kr (Record.itemLen Cat r pc) (Record.itemLen Cat r z) (κ, 2, j) = (κ, 2, j) :=
  absorbT_off (fun hc => by omega) (fun _ => h₂) (fun _ => h₀)

theorem Record.AbsorbItems.absorbT_cross {κ c j : ℕ} (h₀ : κ ≠ key) (h₁ : κ ≠ kc) (h₂ : κ ≠ kr) :
    absorbT key kc kr (Record.itemLen Cat r pc) (Record.itemLen Cat r z) (κ, c, j) = (κ, c, j) :=
  absorbT_off (fun _ => h₁) (fun _ => h₂) (fun _ => h₀)

theorem Record.AbsorbItems.mem_pairsP {k k' : ℕ} :
    (k, k') ∈ Record.readoutPairs Cat r P (d + 1) 0 ↔
      (k < Record.itemLen Cat r pc ∧ k' = Record.itemLen Cat r pc + Record.itemLen Cat r z +
        Record.itemLen Cat r pc - 1 - k) ∨
      (Record.itemLen Cat r pc ≤ k ∧ Record.itemLen Cat r pc ≤ k' ∧
        (k - Record.itemLen Cat r pc, k' - Record.itemLen Cat r pc) ∈ Record.readoutPairs Cat r z d 0) := by
  rw [h.pairsP, List.mem_append, List.mem_map, List.mem_map]
  constructor
  · rintro (⟨i, hi, e⟩ | ⟨ij, hij, e⟩)
    · rw [List.mem_range] at hi
      simp only [Prod.mk.injEq] at e
      exact .inl ⟨by omega, by omega⟩
    · simp only [Prod.mk.injEq] at e
      refine .inr ⟨by omega, by omega, ?_⟩
      rw [← e.1, ← e.2]; simpa using hij
  · rintro (⟨hk, rfl⟩ | ⟨hk, hk', hm⟩)
    · exact .inl ⟨k, List.mem_range.mpr hk, rfl⟩
    · exact .inr ⟨_, hm, by simp only [Prod.mk.injEq]; omega⟩

theorem Record.AbsorbItems.pairsZ_bound {k k' : ℕ} (hm : (k, k') ∈ Record.readoutPairs Cat r z d 0) :
    k < Record.itemLen Cat r z ∧ k' < Record.itemLen Cat r z :=
  readoutPairs_bound Cat h.backward d z h.inProg.2.1 _ hm

/-- **A join of `r` is a join of `r'` between the renamed letters.** -/
theorem Record.AbsorbItems.join_fwd (a b : WPos) (hab : Record.WJoin Cat K r a b) :
    Record.WJoin Cat K r' (absorbW key kc kr (Record.itemLen Cat r pc) (Record.itemLen Cat r z) a)
      (absorbW key kc kr (Record.itemLen Cat r pc) (Record.itemLen Cat r z) b) := by
  have n₁ := h.ne₁; have n₂ := h.ne₂
  cases a with
  | content f y =>
    cases b with
    | content f' y' =>
      simp only [absorbW, Record.WJoin] at hab ⊢
      rw [h.same.faces, contentTagged_of_same h.same, h.program]; exact hab
    | side κ c k =>
      simp only [Record.WJoin] at hab
      obtain ⟨hf, j, b, hj, hs⟩ := hab
      obtain ⟨κ', c', k', e⟩ : ∃ κ' c' k', absorbT key kc kr (Record.itemLen Cat r pc) (Record.itemLen Cat r z)
          (κ, c, k) = (κ', c', k') := ⟨_, _, _, rfl⟩
      rw [absorbW_side_eq e]
      simp only [absorbW, Record.WJoin]
      refine ⟨by rw [h.same.faces]; exact hf, j, b, by rw [contentTagged_of_same h.same, h.program]; exact hj, ?_⟩
      rw [h.readingSlots, List.getElem?_map, hs, Option.map_some, e]
  | side κ c k =>
    cases b with
    | content f' y' => simp [Record.WJoin] at hab
    | side κ' c' k' =>
      simp only [Record.WJoin] at hab
      obtain ⟨rfl, hab⟩ := hab
      rcases hab with ⟨p, hp, rfl, rfl, hk, rfl⟩ | ⟨p, d', hp, rfl, rfl, hkk⟩
      · by_cases e₁ : κ = kc
        · subst e₁
          have ep := (h.uniqC p hp).symm; subst ep
          rw [absorbW_side_eq (absorbT_kc0 n₁ n₂ hk),
            absorbW_side_eq (absorbT_kc1 n₁ n₂ (show Record.itemLen Cat r pc - 1 - k < _ by omega))]
          unfold Record.WJoin
          refine ⟨rfl, .inr ⟨P, d + 1, (h.read_key P (d + 1)).mpr ⟨rfl, rfl⟩, rfl, rfl, ?_⟩⟩
          rw [h.readoutPairs, h.mem_pairsP]
          exact .inl ⟨hk, by omega⟩
        have e₀ : κ ≠ key := fun e => h.crossFresh p (e ▸ hp)
        have e₂ : κ ≠ kr := fun e => h.notCrossR p (e ▸ hp)
        rw [absorbW_side_eq (h.absorbT_cross e₀ e₁ e₂), absorbW_side_eq (h.absorbT_cross e₀ e₁ e₂)]
        unfold Record.WJoin
        exact ⟨rfl, .inl ⟨p, (h.cross_other e₁ p).mpr hp, rfl, rfl, by rw [h.itemLen]; exact hk,
          by rw [h.itemLen]⟩⟩
      · by_cases e₂ : κ = kr
        · subst e₂
          obtain ⟨e₅, e₆⟩ := h.uniqR p d' hp; subst e₅; have e₇ := e₆.symm; subst e₇
          obtain ⟨b₁, b₂⟩ := h.pairsZ_bound hkk
          rw [absorbW_side_eq (absorbT_kr n₁ n₂ b₁), absorbW_side_eq (absorbT_kr n₁ n₂ b₂)]
          unfold Record.WJoin
          refine ⟨rfl, .inr ⟨P, d + 1, (h.read_key P (d + 1)).mpr ⟨rfl, rfl⟩, rfl, rfl, ?_⟩⟩
          rw [h.readoutPairs, h.mem_pairsP]
          exact .inr ⟨by omega, by omega, by simpa using hkk⟩
        have e₀ : κ ≠ key := fun e => h.readFresh p d' (e ▸ hp)
        rw [absorbW_side_eq (h.absorbT_read e₀ e₂), absorbW_side_eq (h.absorbT_read e₀ e₂)]
        unfold Record.WJoin
        exact ⟨rfl, .inr ⟨p, d', (h.read_other e₀ e₂ p d').mpr hp, rfl, rfl, by rw [h.readoutPairs]; exact hkk⟩⟩

/-- **A join of `r'` is a join of `r` between the renamed letters.** -/
theorem Record.AbsorbItems.join_back (a b : WPos) (hab : Record.WJoin Cat K r' a b) :
    Record.WJoin Cat K r (absorbW key kc kr (Record.itemLen Cat r pc) (Record.itemLen Cat r z) a)
      (absorbW key kc kr (Record.itemLen Cat r pc) (Record.itemLen Cat r z) b) := by
  have n₁ := h.ne₁; have n₂ := h.ne₂
  cases a with
  | content f y =>
    cases b with
    | content f' y' =>
      simp only [absorbW, Record.WJoin] at hab ⊢
      rw [h.same.faces, contentTagged_of_same h.same, h.program] at hab; exact hab
    | side κ c k =>
      simp only [Record.WJoin] at hab
      obtain ⟨hf, j, b, hj, hs⟩ := hab
      rw [h.readingSlots, List.getElem?_map] at hs
      cases hs₀ : (Record.readingSlots Cat r f)[j]? with
      | none => rw [hs₀] at hs; cases hs
      | some t =>
        rw [hs₀, Option.map_some, Option.some.injEq] at hs
        obtain ⟨κ₀, c₀, k₀⟩ := t
        rw [absorbW_side_eq (show absorbT key kc kr (Record.itemLen Cat r pc) (Record.itemLen Cat r z) (κ, c, k) =
          (κ₀, c₀, k₀) by rw [← hs, absorbT_inv n₁ n₂])]
        simp only [absorbW, Record.WJoin]
        exact ⟨by rw [← h.same.faces]; exact hf, j, b,
          by rw [← contentTagged_of_same h.same, ← h.program]; exact hj, hs₀⟩
  | side κ c k =>
    cases b with
    | content f' y' => simp [Record.WJoin] at hab
    | side κ' c' k' =>
      simp only [Record.WJoin] at hab
      obtain ⟨rfl, hab⟩ := hab
      rcases hab with ⟨p, hp, rfl, rfl, hk, rfl⟩ | ⟨p, d', hp, rfl, rfl, hkk⟩
      · obtain ⟨hp', e₁⟩ := (h.crossings _).mp hp
        simp only at e₁
        have e₀ : κ ≠ key := fun e => h.crossFresh p (e ▸ hp')
        have e₂ : κ ≠ kr := fun e => h.notCrossR p (e ▸ hp')
        rw [absorbW_side_eq (h.absorbT_cross e₀ e₁ e₂), absorbW_side_eq (h.absorbT_cross e₀ e₁ e₂)]
        unfold Record.WJoin
        exact ⟨rfl, .inl ⟨p, hp', rfl, rfl, by rw [← h.itemLen]; exact hk, by rw [h.itemLen]⟩⟩
      · by_cases e₀ : κ = key
        · subst e₀
          obtain ⟨rfl, rfl⟩ := (h.read_key p d').mp hp
          rw [h.readoutPairs, h.mem_pairsP] at hkk
          rcases hkk with ⟨hk, rfl⟩ | ⟨hk, hk', hm⟩
          · rw [absorbW_side_eq (absorbT_key₀ n₁ n₂ hk),
              show Record.itemLen Cat r pc + Record.itemLen Cat r z + Record.itemLen Cat r pc - 1 - k =
                Record.itemLen Cat r pc + Record.itemLen Cat r z + (Record.itemLen Cat r pc - 1 - k) by omega,
              absorbW_side_eq (absorbT_key₂ n₁ n₂ (show Record.itemLen Cat r pc - 1 - k < _ by omega))]
            unfold Record.WJoin
            exact ⟨rfl, .inl ⟨pc, h.crossC, rfl, rfl, hk, rfl⟩⟩
          · obtain ⟨b₁, b₂⟩ := h.pairsZ_bound hm
            obtain ⟨i, rfl⟩ : ∃ i, k = Record.itemLen Cat r pc + i := ⟨k - Record.itemLen Cat r pc, by omega⟩
            obtain ⟨i', rfl⟩ : ∃ i', k' = Record.itemLen Cat r pc + i' := ⟨k' - Record.itemLen Cat r pc, by omega⟩
            simp only [Nat.add_sub_cancel_left] at hm b₁ b₂
            rw [absorbW_side_eq (absorbT_key₁ n₁ n₂ b₁), absorbW_side_eq (absorbT_key₁ n₁ n₂ b₂)]
            unfold Record.WJoin
            exact ⟨rfl, .inr ⟨z, d, h.readR, rfl, rfl, hm⟩⟩
        · rcases (h.readouts _).mp hp with e | ⟨hp', e₂⟩
          · simp only [Prod.mk.injEq] at e; exact absurd e.1 e₀
          simp only at e₂
          rw [absorbW_side_eq (h.absorbT_read e₀ e₂), absorbW_side_eq (h.absorbT_read e₀ e₂)]
          unfold Record.WJoin
          exact ⟨rfl, .inr ⟨p, d', hp', rfl, rfl, by rw [← h.readoutPairs]; exact hkk⟩⟩

theorem Record.AbsorbItems.end_fwd (y : WPos) (hy : Record.WEnd Cat K r y) :
    Record.WEnd Cat K r' (absorbW key kc kr (Record.itemLen Cat r pc) (Record.itemLen Cat r z) y) := by
  cases y with
  | content f w => simp only [absorbW, Record.WEnd, h.same.faces, contentTagged_of_same h.same] at hy ⊢; exact hy
  | side κ c k =>
    obtain ⟨p, d', hp, rfl, hk, hn⟩ := hy
    by_cases e₂ : κ = kr
    · subst e₂
      obtain ⟨e₅, e₆⟩ := h.uniqR p d' hp; subst e₅; have e₇ := e₆.symm; subst e₇
      rw [absorbW_side_eq (absorbT_kr h.ne₁ h.ne₂ hk)]
      refine ⟨P, d + 1, (h.read_key P (d + 1)).mpr ⟨rfl, rfl⟩, rfl, by rw [h.itemLen, h.lenP]; omega, ?_⟩
      intro ij hij
      rw [h.readoutPairs] at hij
      obtain ⟨i, j⟩ := ij
      rw [h.mem_pairsP] at hij
      rcases hij with ⟨hi, rfl⟩ | ⟨hi, hj, hm⟩
      · exact ⟨by omega, by omega⟩
      · have := hn _ hm
        simp only at this ⊢
        exact ⟨by omega, by omega⟩
    · have e₀ : κ ≠ key := fun e => h.readFresh p d' (e ▸ hp)
      rw [absorbW_side_eq (h.absorbT_read e₀ e₂)]
      exact ⟨p, d', (h.read_other e₀ e₂ p d').mpr hp, rfl, by rw [h.itemLen]; exact hk,
        by rw [h.readoutPairs]; exact hn⟩

/-- A letter of the string of the new readout leaf that no pair reads lies in the old string. -/
theorem Record.AbsorbItems.free_key {k : ℕ} (hk : k < Record.itemLen Cat r P)
    (hn : ∀ ij ∈ Record.readoutPairs Cat r P (d + 1) 0, k ≠ ij.1 ∧ k ≠ ij.2) :
    ∃ j, k = Record.itemLen Cat r pc + j ∧ j < Record.itemLen Cat r z ∧
      ∀ ij ∈ Record.readoutPairs Cat r z d 0, j ≠ ij.1 ∧ j ≠ ij.2 := by
  rw [h.lenP] at hk
  have h1 : Record.itemLen Cat r pc ≤ k := by
    by_contra hlt
    have := hn (k, _) ((h.mem_pairsP).mpr (.inl ⟨by omega, rfl⟩))
    exact this.1 rfl
  have h2 : k < Record.itemLen Cat r pc + Record.itemLen Cat r z := by
    by_contra hge
    have := hn (Record.itemLen Cat r pc + Record.itemLen Cat r z + Record.itemLen Cat r pc - 1 - k, k)
      ((h.mem_pairsP).mpr (.inl ⟨by omega, by omega⟩))
    exact this.2 rfl
  refine ⟨k - Record.itemLen Cat r pc, by omega, by omega, fun ij hij => ?_⟩
  obtain ⟨a, b⟩ := ij
  have hb := h.pairsZ_bound hij
  have := hn (a + Record.itemLen Cat r pc, b + Record.itemLen Cat r pc)
    ((h.mem_pairsP).mpr (.inr ⟨by omega, by omega, by simpa using hij⟩))
  simp only at this hb ⊢
  exact ⟨by omega, by omega⟩

theorem Record.AbsorbItems.end_back (y : WPos) (hy : Record.WEnd Cat K r' y) :
    Record.WEnd Cat K r (absorbW key kc kr (Record.itemLen Cat r pc) (Record.itemLen Cat r z) y) := by
  cases y with
  | content f w => simp only [absorbW, Record.WEnd, h.same.faces, contentTagged_of_same h.same] at hy ⊢; exact hy
  | side κ c k =>
    obtain ⟨p, d', hp, rfl, hk, hn⟩ := hy
    by_cases e₀ : κ = key
    · subst e₀
      obtain ⟨rfl, rfl⟩ := (h.read_key p d').mp hp
      rw [h.itemLen] at hk
      rw [h.readoutPairs] at hn
      obtain ⟨j, rfl, hj, hn'⟩ := h.free_key hk hn
      rw [absorbW_side_eq (absorbT_key₁ h.ne₁ h.ne₂ hj)]
      exact ⟨z, d, h.readR, rfl, hj, hn'⟩
    · rcases (h.readouts _).mp hp with e | ⟨hp', e₂⟩
      · simp only [Prod.mk.injEq] at e; exact absurd e.1 e₀
      simp only at e₂
      rw [absorbW_side_eq (h.absorbT_read e₀ e₂)]
      exact ⟨p, d', hp', rfl, by rw [← h.itemLen]; exact hk, by rw [← h.readoutPairs]; exact hn⟩

theorem Record.AbsorbItems.letter_back (y : WPos) (hy : Record.WLetter Cat K r' y) :
    Record.WLetter Cat K r (absorbW key kc kr (Record.itemLen Cat r pc) (Record.itemLen Cat r z) y) := by
  have n₁ := h.ne₁; have n₂ := h.ne₂
  cases y with
  | content f w =>
    simp only [absorbW, Record.WLetter, h.same.faces, contentTagged_of_same h.same, h.program] at hy ⊢; exact hy
  | side κ c k =>
    rcases hy with ⟨p, hp, hc, hk⟩ | ⟨p, d', hp, rfl, hk⟩
    · obtain ⟨hp', e₁⟩ := (h.crossings _).mp hp
      simp only at e₁
      have e₀ : κ ≠ key := fun e => h.crossFresh p (e ▸ hp')
      have e₂ : κ ≠ kr := fun e => h.notCrossR p (e ▸ hp')
      rw [absorbW_side_eq (h.absorbT_cross e₀ e₁ e₂)]
      exact .inl ⟨p, hp', hc, by rw [← h.itemLen]; exact hk⟩
    · by_cases e₀ : κ = key
      · subst e₀
        obtain ⟨rfl, rfl⟩ := (h.read_key p d').mp hp
        rw [h.itemLen, h.lenP] at hk
        by_cases b1 : k < Record.itemLen Cat r pc
        · rw [absorbW_side_eq (absorbT_key₀ n₁ n₂ b1)]
          exact .inl ⟨pc, h.crossC, by omega, b1⟩
        by_cases b2 : k < Record.itemLen Cat r pc + Record.itemLen Cat r z
        · obtain ⟨i, rfl⟩ : ∃ i, k = Record.itemLen Cat r pc + i := ⟨k - Record.itemLen Cat r pc, by omega⟩
          rw [absorbW_side_eq (absorbT_key₁ n₁ n₂ (show i < Record.itemLen Cat r z by omega))]
          exact .inr ⟨z, d, h.readR, rfl, by omega⟩
        · obtain ⟨i, rfl⟩ : ∃ i, k = Record.itemLen Cat r pc + Record.itemLen Cat r z + i :=
            ⟨k - Record.itemLen Cat r pc - Record.itemLen Cat r z, by omega⟩
          rw [absorbW_side_eq (absorbT_key₂ n₁ n₂ (show i < Record.itemLen Cat r pc by omega))]
          exact .inl ⟨pc, h.crossC, by omega, by omega⟩
      · rcases (h.readouts _).mp hp with e | ⟨hp', e₂⟩
        · simp only [Prod.mk.injEq] at e; exact absurd e.1 e₀
        simp only at e₂
        rw [absorbW_side_eq (h.absorbT_read e₀ e₂)]
        exact .inr ⟨p, d', hp', rfl, by rw [← h.itemLen]; exact hk⟩

end Letters

/-! ## The ends at the readout leaves, the occurrences and the blocks -/

/-- **The occurrences after absorbing**: an occurrence at a side of `kc` or at `kr` moves into the string of `key`. -/
def absorbFwdB (key kc kr Lc Lz : ℕ) : WBlock → WBlock
  | .content f X => .content f X
  | .side κ c off rev =>
      if κ = kc ∧ c = 0 then .side key 2 off rev
      else if κ = kr ∧ c = 2 then .side key 2 (Lc + off) rev
      else if κ = kc ∧ c = 1 then .side key 2 (Lc + Lz + off) rev
      else .side κ c off rev

open Classical in
/-- **The occurrences before absorbing**: an occurrence in the string of `key` comes from the side of `kc` or the
readout leaf `kr` where it lies. -/
def Record.absorbBackB (r : Record) (q key kc kr Lc Lz : ℕ) : WBlock → WBlock
  | .content f X => .content f X
  | .side κ c off rev =>
      if κ = key ∧ c = 2 then
        (if Record.SideOcc Cat r q kc 0 (off, rev) then .side kc 0 off rev
         else if Lc ≤ off ∧ Record.SideOcc Cat r q kr 2 (off - Lc, rev) then .side kr 2 (off - Lc) rev
         else .side kc 1 (off - Lc - Lz) rev)
      else .side κ c off rev

section Occ

variable {Cat K} {r r' : Record} {key kc kr n m pc z d dx x N₀ N₁ P : ℕ}
  (h : Record.AbsorbItems Cat K r r' key kc kr n m pc z d dx x N₀ N₁ P)
include h

theorem Record.AbsorbItems.flatW_P {j : ℕ} (hj : j < Record.itemLen Cat r z) :
    (Cat.flatW (r.program.word P))[Record.itemLen Cat r pc + j]? = (Cat.flatW (r.program.word z))[j]? := by
  have hb := h.backward
  obtain ⟨hpc, hz, hN₀, hN₁, hP⟩ := h.inProg
  have kP : N₁ < P ∧ x < P := by
    have := hb P hP; have e := h.nodeP; unfold nodeAt at e; rw [List.getD_eq_getElem _ _ hP] at e
    rw [e] at this; exact this
  have kN : dx < N₁ ∧ z < N₁ := by
    have := hb N₁ hN₁; have e := h.nodeN₁; unfold nodeAt at e; rw [List.getD_eq_getElem _ _ hN₁] at e
    rw [e] at this; exact this
  have wP : r.program.word P = r.program.word N₁ ++ r.program.word x := by
    rw [word_eq_readBefore r.program P]
    have e := h.nodeP; unfold nodeAt at e; rw [e]
    simp [WordNode.read, kP.1, kP.2]
  have wN : r.program.word N₁ = r.program.word dx ++ r.program.word z := by
    rw [word_eq_readBefore r.program N₁]
    have e := h.nodeN₁; unfold nodeAt at e; rw [e]
    simp [WordNode.read, kN.1, kN.2]
  have hdx : (Cat.flatW (r.program.word dx)).length = Record.itemLen Cat r pc := h.lenX.2
  have hzl : (Cat.flatW (r.program.word z)).length = Record.itemLen Cat r z := rfl
  rw [wP, wN]
  unfold PlusCatalogue.flatW at hdx hzl ⊢
  simp only [List.flatMap_append]
  rw [List.getElem?_append_left (by simp only [List.length_append]; omega),
    List.getElem?_append_right (by omega), show Record.itemLen Cat r pc + j - (List.flatMap Cat.wl
      (r.program.word dx)).length = j by omega]

theorem Record.AbsorbItems.sideAux (κ k : ℕ) (ha : Record.WSideAux Cat r' κ k) :
    ∃ κ' k', absorbW key kc kr (Record.itemLen Cat r pc) (Record.itemLen Cat r z) (.side κ 2 k) = .side κ' 2 k' ∧
      Record.WSideAux Cat r κ' k' := by
  obtain ⟨p, d', hp, hk, hn, a, ha, hcol⟩ := ha
  by_cases e₀ : κ = key
  · subst e₀
    obtain ⟨rfl, rfl⟩ := (h.read_key p d').mp hp
    rw [h.itemLen] at hk
    rw [h.readoutPairs] at hn
    obtain ⟨j, rfl, hj, hn'⟩ := h.free_key hk hn
    refine ⟨kr, j, absorbW_side_eq (absorbT_key₁ h.ne₁ h.ne₂ hj), z, d, h.readR, hj, hn', a, ?_, hcol⟩
    rw [h.program, h.flatW_P hj] at ha; exact ha
  · rcases (h.readouts _).mp hp with e | ⟨hp', e₂⟩
    · simp only [Prod.mk.injEq] at e; exact absurd e.1 e₀
    simp only at e₂
    refine ⟨κ, k, absorbW_side_eq (h.absorbT_read e₀ e₂), p, d', hp', by rw [← h.itemLen]; exact hk,
      by rw [← h.readoutPairs]; exact hn, a, by rw [← h.program]; exact ha, hcol⟩

theorem Record.AbsorbItems.sideStart' (κ k : ℕ) (ha : Record.WSideStart Cat r' κ k) :
    ∃ κ' k', absorbW key kc kr (Record.itemLen Cat r pc) (Record.itemLen Cat r z) (.side κ 2 k) = .side κ' 2 k' ∧
      Record.WSideStart Cat r κ' k' := by
  obtain ⟨p, d', hp, hk, hn, a, ha, hcol, hd⟩ := ha
  by_cases e₀ : κ = key
  · subst e₀
    obtain ⟨rfl, rfl⟩ := (h.read_key p d').mp hp
    rw [h.itemLen] at hk
    rw [h.readoutPairs] at hn
    obtain ⟨j, rfl, hj, hn'⟩ := h.free_key hk hn
    refine ⟨kr, j, absorbW_side_eq (absorbT_key₁ h.ne₁ h.ne₂ hj), z, d, h.readR, hj, hn', a, ?_, hcol, hd⟩
    rw [h.program, h.flatW_P hj] at ha; exact ha
  · rcases (h.readouts _).mp hp with e | ⟨hp', e₂⟩
    · simp only [Prod.mk.injEq] at e; exact absurd e.1 e₀
    simp only at e₂
    refine ⟨κ, k, absorbW_side_eq (h.absorbT_read e₀ e₂), p, d', hp', by rw [← h.itemLen]; exact hk,
      by rw [← h.readoutPairs]; exact hn, a, by rw [← h.program]; exact ha, hcol, hd⟩

theorem Record.AbsorbItems.sideStart (κ k : ℕ) (ha : Record.WSideStart Cat r κ k) :
    ∃ κ' k', absorbW key kc kr (Record.itemLen Cat r pc) (Record.itemLen Cat r z) (.side κ 2 k) = .side κ' 2 k' ∧
      Record.WSideStart Cat r' κ' k' := by
  obtain ⟨p, d', hp, hk, hn, a, ha, hcol, hd⟩ := ha
  by_cases e₂ : κ = kr
  · subst e₂
    obtain ⟨e₅, e₆⟩ := h.uniqR p d' hp; subst e₅; have e₇ := e₆.symm; subst e₇
    refine ⟨key, Record.itemLen Cat r pc + k, absorbW_side_eq (absorbT_kr h.ne₁ h.ne₂ hk), P, d + 1,
      (h.read_key P (d + 1)).mpr ⟨rfl, rfl⟩, by rw [h.itemLen, h.lenP]; omega, ?_, a, ?_, hcol, hd⟩
    · intro ij hij
      rw [h.readoutPairs] at hij
      obtain ⟨i, j⟩ := ij
      rw [h.mem_pairsP] at hij
      rcases hij with ⟨hi, rfl⟩ | ⟨hi, hj, hm⟩
      · exact ⟨by omega, by omega⟩
      · have := hn _ hm
        simp only at this ⊢
        exact ⟨by omega, by omega⟩
    · rw [h.program, h.flatW_P hk]; exact ha
  · have e₀ : κ ≠ key := fun e => h.readFresh p d' (e ▸ hp)
    refine ⟨κ, k, absorbW_side_eq (h.absorbT_read e₀ e₂), p, d', (h.read_other e₀ e₂ p d').mpr hp,
      by rw [h.itemLen]; exact hk, by rw [h.readoutPairs]; exact hn, a, by rw [h.program]; exact ha, hcol, hd⟩

theorem Record.AbsorbItems.content_occ (q p f : ℕ) (y : ℕ × ℕ) :
    Record.WOcc Cat K r' q p (.content f y) ↔ Record.WOcc Cat K r q p (.content f y) := by
  simp only [Record.WOcc, h.same.faces, contentTagged_of_same h.same, h.program]

theorem Record.AbsorbItems.content_block (q f : ℕ) (X : OccBlock) :
    Record.WBlockAt Cat K r' q (.content f X) ↔ Record.WBlockAt Cat K r q (.content f X) := by
  simp only [Record.WBlockAt, h.same.faces, contentTagged_of_same h.same, h.program]

/-- **The occurrences of an old node in the string of `key`**, from those at the sides of `kc` and at `kr`. -/
theorem Record.AbsorbItems.sideOcc_fwd {q : ℕ} (hq : q < r.program.length) (h₀ : q ≠ N₀) (h₁ : q ≠ N₁) (h₂ : q ≠ P)
    {κ c : ℕ} {kd : ℕ × Bool} (hs : Record.SideOcc Cat r q κ c kd) :
    (κ = kc ∧ c = 0 → Record.SideOcc Cat r' q key 2 kd) ∧
    (κ = kr ∧ c = 2 → Record.SideOcc Cat r' q key 2 (Record.itemLen Cat r pc + kd.1, kd.2)) ∧
    (κ = kc ∧ c = 1 → Record.SideOcc Cat r' q key 2 (Record.itemLen Cat r pc + Record.itemLen Cat r z + kd.1, kd.2)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨rfl, rfl⟩
    exact h.sideOcc_key.mpr ⟨rfl, (h.occRead q hq h₀ h₁ h₂ kd).mpr (.inl (h.sideOcc_kc.mp hs).2)⟩
  · rintro ⟨rfl, rfl⟩
    refine h.sideOcc_key.mpr ⟨rfl, (h.occRead q hq h₀ h₁ h₂ _).mpr (.inr (.inl ⟨by simp, ?_⟩))⟩
    rw [show Record.itemLen Cat r pc + kd.1 - Record.itemLen Cat r pc = kd.1 by omega]
    exact (h.sideOcc_kr.mp hs).2
  · rintro ⟨rfl, rfl⟩
    refine h.sideOcc_key.mpr ⟨rfl, (h.occRead q hq h₀ h₁ h₂ _).mpr (.inr (.inr ⟨by simp, ?_⟩))⟩
    rw [show Record.itemLen Cat r pc + Record.itemLen Cat r z + kd.1 - Record.itemLen Cat r pc -
      Record.itemLen Cat r z = kd.1 by omega]
    exact (h.sideOcc_kc.mp hs).2

theorem Record.AbsorbItems.sideOcc_back {q : ℕ} (hq : q < r.program.length) (h₀ : q ≠ N₀) (h₁ : q ≠ N₁)
    (h₂ : q ≠ P) {c : ℕ} {kd : ℕ × Bool} (hs : Record.SideOcc Cat r' q key c kd) :
    c = 2 ∧ (Record.SideOcc Cat r q kc 0 kd ∨
      (Record.itemLen Cat r pc ≤ kd.1 ∧ Record.SideOcc Cat r q kr 2 (kd.1 - Record.itemLen Cat r pc, kd.2)) ∨
      (Record.itemLen Cat r pc + Record.itemLen Cat r z ≤ kd.1 ∧
        Record.SideOcc Cat r q kc 1 (kd.1 - Record.itemLen Cat r pc - Record.itemLen Cat r z, kd.2))) := by
  obtain ⟨rfl, hm⟩ := h.sideOcc_key.mp hs
  refine ⟨rfl, ?_⟩
  rcases (h.occRead q hq h₀ h₁ h₂ kd).mp hm with hm | ⟨hle, hm⟩ | ⟨hle, hm⟩
  · exact .inl (h.sideOcc_kc.mpr ⟨by omega, hm⟩)
  · exact .inr (.inl ⟨hle, h.sideOcc_kr.mpr ⟨rfl, hm⟩⟩)
  · exact .inr (.inr ⟨hle, h.sideOcc_kc.mpr ⟨by omega, hm⟩⟩)

end Occ

/-- **An occurrence ends inside the string it lies in.** -/
theorem occ_bound_gen {r : Record} {q p : ℕ} (hq : q < r.program.length) (hp : p < r.program.length) {b : Bool}
    {kd : ℕ × Bool} (hkd : kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
      (Cat.flatAddr r.program p, b)) : kd.1 + Record.itemLen Cat r q ≤ Record.itemLen Cat r p := by
  have := plusOcc_bound Cat hkd
  rw [itemLen_plus hq, itemLen_plus hp]; exact this

section Occ2

variable {Cat K} {r r' : Record} {key kc kr n m pc z d dx x N₀ N₁ P : ℕ}
  (h : Record.AbsorbItems Cat K r r' key kc kr n m pc z d dx x N₀ N₁ P)
include h

theorem Record.AbsorbItems.occ_fwd {q : ℕ} (hq : q < r.program.length) (h₀ : q ≠ N₀) (h₁ : q ≠ N₁) (h₂ : q ≠ P)
    (p : ℕ) (y : WPos) (hy : Record.WOcc Cat K r q p y) :
    Record.WOcc Cat K r' q p (absorbW key kc kr (Record.itemLen Cat r pc) (Record.itemLen Cat r z) y) := by
  have n₁ := h.ne₁; have n₂ := h.ne₂
  have hpc := h.inProg.1; have hz := h.inProg.2.1
  cases y with
  | content f w => exact (h.content_occ q p f w).mpr hy
  | side κ c k =>
    rw [wOcc_side_iff] at hy
    obtain ⟨hp, kd, hs, rfl⟩ := hy
    have hfw := h.sideOcc_fwd hq h₀ h₁ h₂ hs
    by_cases e₀ : κ = key
    · exact absurd (e₀ ▸ hs) h.not_sideOcc_key
    by_cases e₁ : κ = kc
    · subst e₁
      obtain ⟨hc, hm⟩ := h.sideOcc_kc.mp hs
      have hb := occ_bound_gen Cat hq hpc hm
      have hc' : c = 0 ∨ c = 1 := by omega
      rcases hc' with rfl | rfl
      · rw [absorbW_side_eq (absorbT_kc0 n₁ n₂ (occPos_lt hp hb)), wOcc_side_iff, h.itemLen]
        exact ⟨hp, kd, hfw.1 ⟨rfl, rfl⟩, rfl⟩
      · rw [absorbW_side_eq (absorbT_kc1 n₁ n₂ (occPos_lt hp hb)), wOcc_side_iff, h.itemLen]
        exact ⟨hp, _, hfw.2.2 ⟨rfl, rfl⟩, by rw [occPos_add hp]⟩
    by_cases e₂ : κ = kr
    · subst e₂
      obtain ⟨rfl, hm⟩ := h.sideOcc_kr.mp hs
      have hb := occ_bound_gen Cat hq hz hm
      rw [absorbW_side_eq (absorbT_kr n₁ n₂ (occPos_lt hp hb)), wOcc_side_iff, h.itemLen]
      exact ⟨hp, _, hfw.2.1 ⟨rfl, rfl⟩, by rw [occPos_add hp]⟩
    rw [absorbW_side_eq (h.absorbT_cross e₀ e₁ e₂), wOcc_side_iff, h.itemLen]
    exact ⟨hp, kd, (h.sideOcc_other e₀ e₁ e₂).mpr hs, rfl⟩


theorem Record.AbsorbItems.occ_back {q : ℕ} (hq : q < r.program.length) (h₀ : q ≠ N₀) (h₁ : q ≠ N₁) (h₂ : q ≠ P)
    (p : ℕ) (y : WPos) (hy : Record.WOcc Cat K r' q p y) :
    Record.WOcc Cat K r q p (absorbW key kc kr (Record.itemLen Cat r pc) (Record.itemLen Cat r z) y) := by
  have n₁ := h.ne₁; have n₂ := h.ne₂
  have hpc := h.inProg.1; have hz := h.inProg.2.1
  cases y with
  | content f w => exact (h.content_occ q p f w).mp hy
  | side κ c k =>
    rw [wOcc_side_iff, h.itemLen] at hy
    obtain ⟨hp, kd, hs, rfl⟩ := hy
    by_cases e₀ : κ = key
    · subst e₀
      obtain ⟨rfl, hs₁ | ⟨hle, hs₂⟩ | ⟨hle, hs₃⟩⟩ := h.sideOcc_back hq h₀ h₁ h₂ hs
      · have hb := occ_bound_gen Cat hq hpc (h.sideOcc_kc.mp hs₁).2
        rw [absorbW_side_eq (absorbT_key₀ n₁ n₂ (occPos_lt hp hb)), wOcc_side_iff]
        exact ⟨hp, kd, hs₁, rfl⟩
      · have hb := occ_bound_gen Cat hq hz (h.sideOcc_kr.mp hs₂).2
        have e : occPos (Record.itemLen Cat r q) kd p = Record.itemLen Cat r pc +
            occPos (Record.itemLen Cat r q) (kd.1 - Record.itemLen Cat r pc, kd.2) p := by
          rw [← occPos_add hp, Nat.add_sub_cancel' hle]
        rw [e, absorbW_side_eq (absorbT_key₁ n₁ n₂ (occPos_lt hp hb)), wOcc_side_iff]
        exact ⟨hp, _, hs₂, rfl⟩
      · have hb := occ_bound_gen Cat hq hpc (h.sideOcc_kc.mp hs₃).2
        have e : occPos (Record.itemLen Cat r q) kd p = Record.itemLen Cat r pc + Record.itemLen Cat r z +
            occPos (Record.itemLen Cat r q)
              (kd.1 - Record.itemLen Cat r pc - Record.itemLen Cat r z, kd.2) p := by
          rw [← occPos_add hp, show Record.itemLen Cat r pc + Record.itemLen Cat r z +
            (kd.1 - Record.itemLen Cat r pc - Record.itemLen Cat r z) = kd.1 by omega]
        rw [e, absorbW_side_eq (absorbT_key₂ n₁ n₂ (occPos_lt hp hb)), wOcc_side_iff]
        exact ⟨hp, _, hs₃, rfl⟩
    by_cases e₁ : κ = kc
    · exact absurd hs (h.not_sideOcc'_old (.inl e₁))
    by_cases e₂ : κ = kr
    · exact absurd hs (h.not_sideOcc'_old (.inr e₂))
    rw [absorbW_side_eq (h.absorbT_cross e₀ e₁ e₂), wOcc_side_iff]
    exact ⟨hp, kd, (h.sideOcc_other e₀ e₁ e₂).mp hs, rfl⟩

theorem Record.AbsorbItems.fwd_kc0 (off : ℕ) (rev : Bool) :
    absorbFwdB key kc kr (Record.itemLen Cat r pc) (Record.itemLen Cat r z) (.side kc 0 off rev) =
      .side key 2 off rev := by simp [absorbFwdB]
theorem Record.AbsorbItems.fwd_kr (off : ℕ) (rev : Bool) (hne : kr ≠ kc) :
    absorbFwdB key kc kr (Record.itemLen Cat r pc) (Record.itemLen Cat r z) (.side kr 2 off rev) =
      .side key 2 (Record.itemLen Cat r pc + off) rev := by simp [absorbFwdB, hne]
theorem Record.AbsorbItems.fwd_kc1 (off : ℕ) (rev : Bool) (hne : kc ≠ kr) :
    absorbFwdB key kc kr (Record.itemLen Cat r pc) (Record.itemLen Cat r z) (.side kc 1 off rev) =
      .side key 2 (Record.itemLen Cat r pc + Record.itemLen Cat r z + off) rev := by simp [absorbFwdB, hne]
theorem Record.AbsorbItems.fwd_other {κ c off : ℕ} {rev : Bool} (h₁ : κ ≠ kc) (h₂ : κ ≠ kr) :
    absorbFwdB key kc kr (Record.itemLen Cat r pc) (Record.itemLen Cat r z) (.side κ c off rev) =
      .side κ c off rev := by simp [absorbFwdB, h₁, h₂]

theorem Record.AbsorbItems.kr_ne_kc : kr ≠ kc := fun e => h.notCrossR pc (e ▸ h.crossC)

theorem Record.AbsorbItems.block_fwd {q : ℕ} (hq : q < r.program.length) (h₀ : q ≠ N₀) (h₁ : q ≠ N₁) (h₂ : q ≠ P)
    {B : WBlock} (hB : Record.WBlockAt Cat K r q B) :
    Record.WBlockAt Cat K r' q (absorbFwdB key kc kr (Record.itemLen Cat r pc) (Record.itemLen Cat r z) B) ∧
    ∀ p < Record.itemLen Cat r q,
      Record.wLetter Cat r' q (absorbFwdB key kc kr (Record.itemLen Cat r pc) (Record.itemLen Cat r z) B) p =
        absorbW key kc kr (Record.itemLen Cat r pc) (Record.itemLen Cat r z) (Record.wLetter Cat r q B p) := by
  have n₁ := h.ne₁; have n₂ := h.ne₂; have nrc := h.kr_ne_kc
  have hpc := h.inProg.1; have hz := h.inProg.2.1
  cases B with
  | content f X =>
    refine ⟨(h.content_block q f X).mpr hB, fun p _ => ?_⟩
    simp only [absorbFwdB, Record.wLetter, absorbW, h.program]
  | side κ c off rev =>
    rw [wBlockAt_side_iff] at hB
    have hfw := h.sideOcc_fwd hq h₀ h₁ h₂ hB
    by_cases e₀ : κ = key
    · exact absurd (e₀ ▸ hB) h.not_sideOcc_key
    by_cases e₁ : κ = kc
    · subst e₁
      obtain ⟨hc, hm⟩ := h.sideOcc_kc.mp hB
      have hb := occ_bound_gen Cat hq hpc hm
      have hc' : c = 0 ∨ c = 1 := by omega
      rcases hc' with rfl | rfl
      · rw [h.fwd_kc0]
        refine ⟨hfw.1 ⟨rfl, rfl⟩, fun p hp => ?_⟩
        rw [wLetter_side, wLetter_side, h.itemLen, absorbW_side_eq (absorbT_kc0 n₁ n₂ (occPos_lt hp hb))]
      · rw [h.fwd_kc1 off rev (Ne.symm nrc)]
        refine ⟨hfw.2.2 ⟨rfl, rfl⟩, fun p hp => ?_⟩
        rw [wLetter_side, wLetter_side, h.itemLen, absorbW_side_eq (absorbT_kc1 n₁ n₂ (occPos_lt hp hb)),
          occPos_add hp]
    by_cases e₂ : κ = kr
    · subst e₂
      obtain ⟨rfl, hm⟩ := h.sideOcc_kr.mp hB
      have hb := occ_bound_gen Cat hq hz hm
      rw [h.fwd_kr off rev nrc]
      refine ⟨hfw.2.1 ⟨rfl, rfl⟩, fun p hp => ?_⟩
      rw [wLetter_side, wLetter_side, h.itemLen, absorbW_side_eq (absorbT_kr n₁ n₂ (occPos_lt hp hb)), occPos_add hp]
    rw [h.fwd_other e₁ e₂]
    refine ⟨(h.sideOcc_other e₀ e₁ e₂).mpr hB, fun p hp => ?_⟩
    rw [wLetter_side, wLetter_side, h.itemLen, absorbW_side_eq (h.absorbT_cross e₀ e₁ e₂)]

theorem Record.AbsorbItems.block_back {q : ℕ} (hq : q < r.program.length) (h₀ : q ≠ N₀) (h₁ : q ≠ N₁)
    (h₂ : q ≠ P) {B : WBlock} (hB : Record.WBlockAt Cat K r' q B) :
    Record.WBlockAt Cat K r q (Record.absorbBackB Cat r q key kc kr (Record.itemLen Cat r pc)
      (Record.itemLen Cat r z) B) ∧
    absorbFwdB key kc kr (Record.itemLen Cat r pc) (Record.itemLen Cat r z)
      (Record.absorbBackB Cat r q key kc kr (Record.itemLen Cat r pc) (Record.itemLen Cat r z) B) = B := by
  have nrc := h.kr_ne_kc
  cases B with
  | content f X => exact ⟨(h.content_block q f X).mp hB, rfl⟩
  | side κ c off rev =>
    rw [wBlockAt_side_iff] at hB
    by_cases e₀ : κ = key
    · rw [e₀] at hB ⊢
      obtain ⟨rfl, hcase⟩ := h.sideOcc_back hq h₀ h₁ h₂ hB
      by_cases t₁ : Record.SideOcc Cat r q kc 0 (off, rev)
      · simp only [Record.absorbBackB, and_self, ite_true, t₁]
        exact ⟨t₁, h.fwd_kc0 off rev⟩
      by_cases t₂ : Record.itemLen Cat r pc ≤ off ∧
          Record.SideOcc Cat r q kr 2 (off - Record.itemLen Cat r pc, rev)
      · simp only [Record.absorbBackB, and_self, ite_true, t₁, ite_false, t₂]
        refine ⟨t₂.2, ?_⟩
        rw [h.fwd_kr _ _ nrc, Nat.add_sub_cancel' t₂.1]
      · simp only [Record.absorbBackB, and_self, ite_true, t₁, ite_false, t₂]
        rcases hcase with hc | hc | ⟨hle, hc⟩
        · exact absurd hc t₁
        · exact absurd hc t₂
        refine ⟨hc, ?_⟩
        rw [h.fwd_kc1 _ _ (Ne.symm nrc)]
        congr 1; omega
    have e₁ : κ ≠ kc := fun e => h.not_sideOcc'_old (.inl e) hB
    have e₂ : κ ≠ kr := fun e => h.not_sideOcc'_old (.inr e) hB
    simp only [Record.absorbBackB, e₀, false_and, ite_false]
    exact ⟨(h.sideOcc_other e₀ e₁ e₂).mp hB, h.fwd_other e₁ e₂⟩

theorem Record.AbsorbItems.step {q : ℕ} (hq : q < r.program.length) (h₀ : q ≠ N₀) (h₁ : q ≠ N₁) (h₂ : q ≠ P)
    (B B' : WBlock) (hB : Record.WBlockAt Cat K r q B) (hB' : Record.WBlockAt Cat K r q B')
    (hs : Record.WStep Cat K r q B B') :
    Record.WChainLinked Cat K r' q (absorbFwdB key kc kr (Record.itemLen Cat r pc) (Record.itemLen Cat r z) B)
      (absorbFwdB key kc kr (Record.itemLen Cat r pc) (Record.itemLen Cat r z) B') := by
  obtain ⟨hb, hl⟩ := h.block_fwd hq h₀ h₁ h₂ hB
  obtain ⟨hb', hl'⟩ := h.block_fwd hq h₀ h₁ h₂ hB'
  refine Relation.EqvGen.rel _ _ ⟨hb, hb', ?_⟩
  have hside : ∀ (κ c off : ℕ) (rev : Bool), ∃ κ' c' off' rev',
      absorbFwdB key kc kr (Record.itemLen Cat r pc) (Record.itemLen Cat r z) (.side κ c off rev) =
        .side κ' c' off' rev' := by
    intro κ c off rev
    simp only [absorbFwdB]
    split_ifs <;> exact ⟨_, _, _, _, rfl⟩
  have hjoin : (∀ p < Record.itemLen Cat r q, Record.WJoin Cat K r (Record.wLetter Cat r q B p)
      (Record.wLetter Cat r q B' p)) → ∀ p < Record.itemLen Cat r' q, Record.WJoin Cat K r'
        (Record.wLetter Cat r' q (absorbFwdB key kc kr (Record.itemLen Cat r pc) (Record.itemLen Cat r z) B) p)
        (Record.wLetter Cat r' q (absorbFwdB key kc kr (Record.itemLen Cat r pc) (Record.itemLen Cat r z) B') p) := by
    intro hj p hp
    rw [h.itemLen] at hp
    rw [hl p hp, hl' p hp]
    exact h.join_fwd _ _ (hj p hp)
  cases B with
  | content f X =>
    cases B' with
    | content f' X' =>
      simp only [absorbFwdB, Record.WStep] at hs ⊢
      rw [contentTagged_of_same h.same, h.program]; exact hs
    | side κ c off rev =>
      obtain ⟨κ', c', off', rev', e⟩ := hside κ c off rev
      have hj := hjoin hs
      rw [e] at hj ⊢
      exact hj
  | side κ c off rev =>
    cases B' with
    | content f' X' => simp [Record.WStep] at hs
    | side κ₂ c₂ off₂ rev₂ =>
      obtain ⟨κ', c', off', rev', e⟩ := hside κ c off rev
      obtain ⟨κ₂', c₂', off₂', rev₂', e₂⟩ := hside κ₂ c₂ off₂ rev₂
      have hj := hjoin hs
      rw [e, e₂] at hj ⊢
      exact hj

theorem Record.AbsorbItems.new_sideOcc {q κ c : ℕ} (hnew : q = N₀ ∨ q = N₁ ∨ q = P) {kd : ℕ × Bool}
    (hs : Record.SideOcc Cat r' q κ c kd) : κ = key ∧ c = 2 ∧ kd ∈ portOccs (Cat.plusProgram r.program)
      (Cat.flatAddr r.program q) (Cat.flatAddr r.program P, false) := by
  by_cases e₀ : κ = key
  · rw [e₀] at hs; exact ⟨e₀, h.sideOcc_key.mp hs⟩
  by_cases e₁ : κ = kc
  · exact absurd hs (h.not_sideOcc'_old (.inl e₁))
  by_cases e₂ : κ = kr
  · exact absurd hs (h.not_sideOcc'_old (.inr e₂))
  exfalso
  exact (h.newAbsent q hnew).2 (.side κ c kd.1 kd.2) ((h.sideOcc_other e₀ e₁ e₂).mp hs)

theorem Record.AbsorbItems.new_of {q : ℕ} (hq : q < r'.program.length)
    (ho : ¬ (q < r.program.length ∧ q ≠ N₀ ∧ q ≠ N₁ ∧ q ≠ P)) : q = N₀ ∨ q = N₁ ∨ q = P := by
  rw [h.program] at hq
  by_contra hn
  push Not at hn
  exact ho ⟨hq, hn.1, hn.2.1, hn.2.2⟩

theorem Record.AbsorbItems.newRibbons (q : ℕ) (hq : q < r'.program.length)
    (ho : ¬ (q < r.program.length ∧ q ≠ N₀ ∧ q ≠ N₁ ∧ q ≠ P)) (p : ℕ) (y y' : WPos)
    (hy : Record.WOcc Cat K r' q p y) (hy' : Record.WOcc Cat K r' q p y') : Record.WLinked Cat K r' y y' := by
  have hnew := h.new_of hq ho
  obtain ⟨kd₀, h0⟩ := h.newKey q hnew
  have shape : ∀ w, Record.WOcc Cat K r' q p w → w = .side key 2 (occPos (Record.itemLen Cat r q) kd₀ p) := by
    intro w hw
    cases w with
    | content f u => exact absurd ((h.content_occ q p f u).mp hw) ((h.newAbsent q hnew).1 p _)
    | side κ c k =>
      rw [wOcc_side_iff, h.itemLen] at hw
      obtain ⟨-, kd, hs, rfl⟩ := hw
      obtain ⟨rfl, rfl, hm⟩ := h.new_sideOcc hnew hs
      rw [(h0 kd).mp hm]
  rw [shape y hy, shape y' hy']
  exact Relation.EqvGen.refl _

theorem Record.AbsorbItems.newChains (q : ℕ) (hq : q < r'.program.length)
    (ho : ¬ (q < r.program.length ∧ q ≠ N₀ ∧ q ≠ N₁ ∧ q ≠ P)) (B B' : WBlock)
    (hB : Record.WBlockAt Cat K r' q B) (hB' : Record.WBlockAt Cat K r' q B') :
    Record.WChainLinked Cat K r' q B B' := by
  have hnew := h.new_of hq ho
  obtain ⟨kd₀, h0⟩ := h.newKey q hnew
  have shape : ∀ X, Record.WBlockAt Cat K r' q X → X = .side key 2 kd₀.1 kd₀.2 := by
    intro X hX
    cases X with
    | content f Y => exact absurd ((h.content_block q f Y).mp hX) ((h.newAbsent q hnew).2 _)
    | side κ c off rev =>
      rw [wBlockAt_side_iff] at hX
      obtain ⟨e, e', hm⟩ := h.new_sideOcc hnew hX
      rw [e, e', ← (h0 _).mp hm]
  rw [shape B hB, shape B' hB']
  exact Relation.EqvGen.refl _

theorem Record.AbsorbItems.newLeaf (q : ℕ) (ho : ¬ (q < r.program.length ∧ q ≠ N₀ ∧ q ≠ N₁ ∧ q ≠ P)) :
    ¬ ∃ c o, r'.program.getD q .empty = .letter c o := by
  rintro ⟨c, o, e⟩
  rw [h.program] at e
  by_cases hq : q < r.program.length
  · have hnew : q = N₀ ∨ q = N₁ ∨ q = P := by
      by_contra hn; push Not at hn; exact ho ⟨hq, hn.1, hn.2.1, hn.2.2⟩
    have e₀ := h.nodeN₀; have e₁ := h.nodeN₁; have e₂ := h.nodeP
    unfold nodeAt at e₀ e₁ e₂
    rcases hnew with rfl | rfl | rfl
    · rw [e₀] at e; cases e
    · rw [e₁] at e; cases e
    · rw [e₂] at e; cases e
  · rw [List.getD_eq_default _ _ (by omega)] at e; cases e

end Occ2

theorem nodes_absorb {key kc kr n m pc z P : ℕ} {l : List RItem} (hl : AbsorbSegs kc kr pc z l) {q : ℕ}
    (hq : q ≠ pc ∧ q ≠ z ∧ q ≠ P) :
    q ∈ ((NormStep.absorb key kc kr n m P).applyItems l).map RItem.node ↔ q ∈ l.map RItem.node := by
  obtain ⟨segs, rfl, hsegs⟩ := hl
  have happ : (NormStep.absorb key kc kr n m P).applyItems segs.flatten =
      (segs.map (NormStep.absorb key kc kr n m P).applyItems).flatten := by
    simp only [NormStep.applyItems]; rw [List.filterMap_flatten]; rfl
  rw [happ]
  simp only [List.mem_map, List.mem_flatten]
  constructor
  · rintro ⟨it, ⟨_, ⟨g, hg, rfl⟩, hit⟩, rfl⟩
    rcases hsegs g hg with hfree | rfl
    · rw [applyItems_absorb_free hfree] at hit
      exact ⟨it, ⟨g, hg, hit⟩, rfl⟩
    · have e : (NormStep.absorb key kc kr n m P).applyItems
          [⟨kc, some false, pc⟩, ⟨kr, none, z⟩, ⟨kc, some true, pc⟩] = [⟨key, none, P⟩] := by
        simp [NormStep.applyItems]
      rw [e, List.mem_singleton] at hit
      subst hit; exact absurd rfl hq.2.2
  · rintro ⟨it, ⟨g, hg, hit⟩, rfl⟩
    rcases hsegs g hg with hfree | rfl
    · exact ⟨it, ⟨_, ⟨g, hg, rfl⟩, by rw [applyItems_absorb_free hfree]; exact hit⟩, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl | rfl
      · exact absurd rfl hq.1
      · exact absurd rfl hq.2.1
      · exact absurd rfl hq.1

section Assembly

variable {Cat K} {r r' : Record} {key kc kr n m pc z d dx x N₀ N₁ P : ℕ}
  (h : Record.AbsorbItems Cat K r r' key kc kr n m pc z d dx x N₀ N₁ P)
include h

theorem Record.AbsorbItems.nodes_iff {q : ℕ} (hq₁ : q ≠ pc) (hq₂ : q ≠ z) (hqP : q ≠ P) :
    q ∈ Record.itemNodes r' ↔ q ∈ Record.itemNodes r := by
  have hnodes : q ∈ r'.allItems.map RItem.node ↔ q ∈ r.allItems.map RItem.node := by
    unfold Record.allItems
    rw [h.faces]
    simp only [List.flatMap_map, List.map_flatMap, List.mem_flatMap, List.map_flatten, List.mem_flatten,
      List.mem_map]
    constructor
    · rintro ⟨F, hF, _, ⟨its', ⟨its, hits, rfl⟩, rfl⟩, hq'⟩
      have := (nodes_absorb (h.segs F hF its hits) ⟨hq₁, hq₂, hqP⟩).mp hq'
      exact ⟨F, hF, _, ⟨its, hits, rfl⟩, this⟩
    · rintro ⟨F, hF, _, ⟨its, hits, rfl⟩, hq'⟩
      exact ⟨F, hF, _, ⟨_, ⟨its, hits, rfl⟩, rfl⟩,
        (nodes_absorb (n := n) (m := m) (key := key) (h.segs F hF its hits) ⟨hq₁, hq₂, hqP⟩).mpr hq'⟩
  have hc : (∃ κ, (κ, q) ∈ Record.crossingItems r') ↔ ∃ κ, (κ, q) ∈ Record.crossingItems r := by
    constructor
    · rintro ⟨κ, hκ⟩; exact ⟨κ, ((h.crossings _).mp hκ).1⟩
    · rintro ⟨κ, hκ⟩
      by_cases e₁ : κ = kc
      · rw [e₁] at hκ; exact absurd (h.uniqC q hκ) hq₁
      exact ⟨κ, (h.crossings _).mpr ⟨hκ, e₁⟩⟩
  have hr : (∃ κ d', (κ, q, d') ∈ Record.readoutItems r') ↔ ∃ κ d', (κ, q, d') ∈ Record.readoutItems r := by
    constructor
    · rintro ⟨κ, d', hκ⟩
      rcases (h.readouts _).mp hκ with e | ⟨hκ', -⟩
      · simp only [Prod.mk.injEq] at e; exact absurd e.2.1 hqP
      · exact ⟨κ, d', hκ'⟩
    · rintro ⟨κ, d', hκ⟩
      by_cases e₂ : κ = kr
      · rw [e₂] at hκ; exact absurd (h.uniqR q d' hκ).1 hq₂
      exact ⟨κ, d', (h.readouts _).mpr (.inr ⟨hκ, e₂⟩)⟩
  rw [mem_itemNodes, mem_itemNodes, hnodes, hc, hr]

theorem Record.AbsorbItems.reachP {q : ℕ} (hqP : q ≠ P) (hq₁ : q ≠ N₁) (hq₀ : q ≠ N₀) :
    ProgReach r.program P q ↔ ProgReach r.program pc q ∨ ProgReach r.program z q := by
  have eP : r.program.getD P .empty = .cat N₁ x := h.nodeP
  have e₁ : r.program.getD N₁ .empty = .cat dx z := h.nodeN₁
  have e₀ : r.program.getD N₀ .empty = .dual pc := h.nodeN₀
  rw [progReach_cat_iff eP, progReach_cat_iff e₁]
  have hN₀ : ProgReach r.program N₀ q ↔ ProgReach r.program pc q := by
    rw [progReach_dual_iff e₀]; exact ⟨fun h' => h'.resolve_left hq₀, .inr⟩
  rcases h.shape with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [hN₀]; constructor
    · rintro (e | (e | h' | h') | h')
      · exact absurd e hqP
      · exact absurd e hq₁
      · exact .inl h'
      · exact .inr h'
      · exact .inl h'
    · rintro (h' | h')
      · exact .inr (.inr h')
      · exact .inr (.inl (.inr (.inr h')))
  · rw [hN₀]; constructor
    · rintro (e | (e | h' | h') | h')
      · exact absurd e hqP
      · exact absurd e hq₁
      · exact .inl h'
      · exact .inr h'
      · exact .inl h'
    · rintro (h' | h')
      · exact .inr (.inl (.inr (.inl h')))
      · exact .inr (.inl (.inr (.inr h')))

theorem Record.AbsorbItems.shared (q : ℕ) : Record.SharedLeaf K r' q ↔ Record.SharedLeaf K r q := by
  unfold Record.SharedLeaf
  rw [h.program, portFree_eq h.program h.exprs]
  by_cases hb : ∃ c o, r.program.getD q .empty = .letter c o ∧ (∃ s, K.bank s (c, o)) ∧ Record.PortFree r q
  · obtain ⟨c, o, eq, -⟩ := hb
    have hne : ∀ t, r.program.getD t .empty ≠ .letter c o → q ≠ t := fun t ht e => ht (e ▸ eq)
    have hqP : q ≠ P := hne P (by rw [show r.program.getD P .empty = _ from h.nodeP]; simp)
    have hq₁ : q ≠ N₁ := hne N₁ (by rw [show r.program.getD N₁ .empty = _ from h.nodeN₁]; simp)
    have hq₀ : q ≠ N₀ := hne N₀ (by rw [show r.program.getD N₀ .empty = _ from h.nodeN₀]; simp)
    have hP' : P ∈ Record.itemNodes r' :=
      mem_itemNodes.mpr (.inr (.inr ⟨key, d + 1, (h.readouts _).mpr (.inl rfl)⟩))
    have hc' : pc ∈ Record.itemNodes r := mem_itemNodes.mpr (.inr (.inl ⟨kc, h.crossC⟩))
    have hz' : z ∈ Record.itemNodes r := mem_itemNodes.mpr (.inr (.inr ⟨kr, d, h.readR⟩))
    have hR := h.reachP hqP hq₁ hq₀
    refine and_congr Iff.rfl ⟨fun H p hp hrq => ?_, fun H p hp hrq => ?_⟩
    · by_cases e₁ : p = pc
      · rw [e₁] at hrq; exact H P hP' (hR.mpr (.inl hrq))
      by_cases e₂ : p = z
      · rw [e₂] at hrq; exact H P hP' (hR.mpr (.inr hrq))
      by_cases eP : p = P
      · rw [eP] at hrq; exact H P hP' hrq
      exact H p ((h.nodes_iff e₁ e₂ eP).mpr hp) hrq
    · by_cases eP : p = P
      · rw [eP] at hrq
        rcases hR.mp hrq with h' | h'
        · exact H _ hc' h'
        · exact H _ hz' h'
      by_cases e₁ : p = pc
      · rw [e₁] at hrq; exact H _ hc' hrq
      by_cases e₂ : p = z
      · rw [e₂] at hrq; exact H _ hz' hrq
      exact H p ((h.nodes_iff e₁ e₂ eP).mp hp) hrq
  · constructor
    · rintro ⟨hb', -⟩; exact absurd hb' hb
    · rintro ⟨hb', -⟩; exact absurd hb' hb

/-- **Absorbing a crossing into a readout leaf renames the letters of the items.** -/
theorem runIso_absorb : Record.RunIso Cat K r r'
    (absorbW key kc kr (Record.itemLen Cat r pc) (Record.itemLen Cat r z))
    (fun q => Record.absorbBackB Cat r q key kc kr (Record.itemLen Cat r pc) (Record.itemLen Cat r z))
    (fun _ => absorbFwdB key kc kr (Record.itemLen Cat r pc) (Record.itemLen Cat r z))
    (fun q => q < r.program.length ∧ q ≠ N₀ ∧ q ≠ N₁ ∧ q ≠ P) where
  same := h.same
  inv := absorbW_inv h.ne₁ h.ne₂
  content _ _ := rfl
  letter := h.letter_back
  join a b hab := Relation.EqvGen.rel _ _ (h.join_fwd a b hab)
  join' a b hab := Relation.EqvGen.rel _ _ (h.join_back a b hab)
  wend := h.end_fwd
  wend' := h.end_back
  occ q ho p y hy := h.occ_fwd ho.1 ho.2.1 ho.2.2.1 ho.2.2.2 p y hy
  occ' q ho p y hy := h.occ_back ho.1 ho.2.1 ho.2.2.1 ho.2.2.2 p y hy
  shared := h.shared
  sideAux := h.sideAux
  sideStart := h.sideStart
  sideStart' := h.sideStart'
  block' q ho B hB := (h.block_back ho.1 ho.2.1 ho.2.2.1 ho.2.2.2 hB).1
  step q ho := h.step ho.1 ho.2.1 ho.2.2.1 ho.2.2.2
  backFwd q ho B hB := by
    rw [(h.block_back ho.1 ho.2.1 ho.2.2.1 ho.2.2.2 hB).2]; exact Relation.EqvGen.refl _
  newLeaf := h.newLeaf
  newRibbons := h.newRibbons
  newChains := h.newChains

end Assembly

/-- **Absorbing a crossing into a readout leaf keeps the runs of the diagram.** -/
theorem plusRunInvW_absorb {r r' : Record} {key kc kr n m pc z d dx x N₀ N₁ P : ℕ}
    (h : Record.AbsorbItems Cat K r r' key kc kr n m pc z d dx x N₀ N₁ P) (hr : PlusRunInvW Cat K r) :
    PlusRunInvW Cat K r' :=
  plusRunInvW_of_runIso (runIso_absorb h) hr

/-- **Absorbing a crossing into a readout leaf keeps the invariant of the expansion.** -/
theorem plusInv_absorb {r r' : Record} {key kc kr n m pc z d dx x N₀ N₁ P : ℕ}
    (h : Record.AbsorbItems Cat K r r' key kc kr n m pc z d dx x N₀ N₁ P) (hr : PlusInv Cat K r) :
    PlusInv Cat K r' :=
  plusInv_of_runIso (runIso_absorb h) hr

end SymPlGH.Paper.Section14Record
