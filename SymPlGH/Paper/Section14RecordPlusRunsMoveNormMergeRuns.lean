module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormMerge
public import SymPlGH.Paper.Section14RecordPlusRunsMoveReroot
public import SymPlGH.Paper.Section14RecordPlusDecoRunOccurs
public import SymPlGH.Paper.Section14RecordPlusWords
public import SymPlGH.Paper.Section14RecordPlusRunsSharedLeaf
public import SymPlGH.Paper.Section14RecordPlusRunsOccPos

/-!
# Merging two crossings keeps the runs of the diagram (Lemma 14.39(d))

`Record.MergeItems`: the record `r'` is the record `r` with the crossings `k₁` (by `p₁`) and `k₂` (by `p₂`) merged into
the crossing `key` by the node `P` (and the dual `D` written for it, `D = P` when there is none): the program, the
expressions and the contents stay; every entry of every reading follows the step; the occurrences of an old node at
the near side of `key` are those at the near side of `k₁` and, moved on by the letters of `p₁`, those at the near side
of `k₂`, and so at the far sides, `k₂` first; the new nodes occur nowhere in `r`, and once at each side of `key`, at
letters joined across it. Then `mergeW` renames the letters (`runIso_merge`), and merging keeps the runs of the
diagram (`plusRunInvW_merge`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit)

/-! ## Occurrences at the sides -/

/-- **An occurrence of the node `q` at the side `c` of the key `κ`**, at the offset `kd.1`, reversed when `kd.2`. -/
def Record.SideOcc (r : Record) (q κ c : ℕ) (kd : ℕ × Bool) : Prop :=
  ((∃ p', (κ, p') ∈ Record.crossingItems r ∧ c < 2) ∨ (∃ p' d, (κ, p', d) ∈ Record.readoutItems r ∧ c = 2)) ∧
  ∃ p', ((κ, p') ∈ Record.crossingItems r ∨ ∃ d, (κ, p', d) ∈ Record.readoutItems r) ∧
    kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
      (Cat.flatAddr r.program p', Record.sideDual r κ c)

theorem wOcc_side_iff (r : Record) (q p κ c k : ℕ) :
    Record.WOcc Cat K r q p (.side κ c k) ↔
      p < Record.itemLen Cat r q ∧ ∃ kd, Record.SideOcc Cat r q κ c kd ∧ k = occPos (Record.itemLen Cat r q) kd p := by
  constructor
  · rintro ⟨hp, h1, p', h2, kd, hkd, rfl⟩
    exact ⟨hp, kd, ⟨h1, p', h2, hkd⟩, rfl⟩
  · rintro ⟨hp, kd, ⟨h1, p', h2, hkd⟩, rfl⟩
    exact ⟨hp, h1, p', h2, kd, hkd, rfl⟩

theorem wBlockAt_side_iff (r : Record) (q κ c off : ℕ) (rev : Bool) :
    Record.WBlockAt Cat K r q (.side κ c off rev) ↔ Record.SideOcc Cat r q κ c (off, rev) := Iff.rfl

theorem wLetter_side (r : Record) (q κ c off : ℕ) (rev : Bool) (p : ℕ) :
    Record.wLetter Cat r q (.side κ c off rev) p = .side κ c (occPos (Record.itemLen Cat r q) (off, rev) p) := rfl

/-! ## The operation -/

/-- **Merging two crossings on the items of a record**, from `r` to `r'`. -/
structure Record.MergeItems (r r' : Record) (key k₁ k₂ n₁ n₂ p₁ p₂ P D : ℕ) : Prop where
  program : r'.program = r.program
  exprs : r'.exprs = r.exprs
  forms : r'.forms = r.forms
  faces : r'.faces = r.faces.map fun f => (f.1, f.2.1.map (NormStep.merge key k₁ k₂ n₁ n₂ P).applyItems, f.2.2)
  segs : ∀ f ∈ r.faces, ∀ its ∈ f.2.1, MergeSegs k₁ k₂ p₁ p₂ its
  ne₁ : key ≠ k₁
  ne₂ : key ≠ k₂
  ne₁₂ : k₁ ≠ k₂
  itemFresh : ∀ it ∈ r.allItems, it.key ≠ key
  crossFresh : ∀ p, (key, p) ∉ Record.crossingItems r
  readFresh : ∀ κ p d, (κ, p, d) ∈ Record.readoutItems r → κ ≠ key ∧ κ ≠ k₁ ∧ κ ≠ k₂
  cross₁ : (k₁, p₁) ∈ Record.crossingItems r
  cross₂ : (k₂, p₂) ∈ Record.crossingItems r
  uniq₁ : ∀ p, (k₁, p) ∈ Record.crossingItems r → p = p₁
  uniq₂ : ∀ p, (k₂, p) ∈ Record.crossingItems r → p = p₂
  crossings : ∀ x, x ∈ Record.crossingItems r' ↔ x = (key, P) ∨ (x ∈ Record.crossingItems r ∧ x.1 ≠ k₁ ∧ x.1 ≠ k₂)
  readouts : ∀ x, x ∈ Record.readoutItems r' ↔ x ∈ Record.readoutItems r
  invs : ∀ κ, κ ≠ key → κ ≠ k₁ → κ ≠ k₂ → (Record.crossingInvs r').lookup κ = (Record.crossingInvs r).lookup κ
  inProg : p₁ < r.program.length ∧ p₂ < r.program.length ∧ P < r.program.length ∧ D < r.program.length
  lenP : Record.itemLen Cat r P = Record.itemLen Cat r p₁ + Record.itemLen Cat r p₂
  nodeP : ∃ a b, r.program.getD P .empty = .cat a b
  nodeD : D = P ∨ ∃ a, r.program.getD D .empty = .dual a
  reachP : ∀ q, q ≠ P → q ≠ D → (ProgReach r.program P q ↔ ProgReach r.program p₁ q ∨ ProgReach r.program p₂ q)
  occNear : ∀ q < r.program.length, q ≠ P → q ≠ D → ∀ kd : ℕ × Bool,
    kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
      (Cat.flatAddr r.program P, Record.sideDual r' key 0) ↔
    kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
      (Cat.flatAddr r.program p₁, Record.sideDual r k₁ 0) ∨
    (Record.itemLen Cat r p₁ ≤ kd.1 ∧ (kd.1 - Record.itemLen Cat r p₁, kd.2) ∈
      portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
        (Cat.flatAddr r.program p₂, Record.sideDual r k₂ 0))
  occFar : ∀ q < r.program.length, q ≠ P → q ≠ D → ∀ kd : ℕ × Bool,
    kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
      (Cat.flatAddr r.program P, Record.sideDual r' key 1) ↔
    kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
      (Cat.flatAddr r.program p₂, Record.sideDual r k₂ 1) ∨
    (Record.itemLen Cat r p₂ ≤ kd.1 ∧ (kd.1 - Record.itemLen Cat r p₂, kd.2) ∈
      portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
        (Cat.flatAddr r.program p₁, Record.sideDual r k₁ 1))
  newAbsent : ∀ q, (q = P ∨ q = D) → (∀ p x, ¬ Record.WOcc Cat K r q p x) ∧ ∀ B, ¬ Record.WBlockAt Cat K r q B
  newKey : ∀ q, (q = P ∨ q = D) → ∃ kd₀ kd₁ : ℕ × Bool,
    (∀ kd, kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
      (Cat.flatAddr r.program P, Record.sideDual r' key 0) ↔ kd = kd₀) ∧
    (∀ kd, kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
      (Cat.flatAddr r.program P, Record.sideDual r' key 1) ↔ kd = kd₁) ∧
    ∀ p < Record.itemLen Cat r q, occPos (Record.itemLen Cat r q) kd₀ p + occPos (Record.itemLen Cat r q) kd₁ p + 1 =
      Record.itemLen Cat r p₁ + Record.itemLen Cat r p₂

/-! ## The parts of the record that a merging keeps -/

section Parts

variable {Cat K} {r r' : Record} {key k₁ k₂ n₁ n₂ p₁ p₂ P D : ℕ}
  (h : Record.MergeItems Cat K r r' key k₁ k₂ n₁ n₂ p₁ p₂ P D)
include h

theorem Record.MergeItems.face_getD (f : ℕ) :
    r'.faces.getD f ([], [], 0) =
      ((r.faces.getD f ([], [], 0)).1,
        (r.faces.getD f ([], [], 0)).2.1.map (NormStep.merge key k₁ k₂ n₁ n₂ P).applyItems,
        (r.faces.getD f ([], [], 0)).2.2) := by
  rw [h.faces, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases r.faces[f]? <;> rfl

theorem Record.MergeItems.same : Record.SameContents r r' where
  program := h.program
  exprs := h.exprs
  faces := by rw [h.faces, List.length_map]
  content f := by unfold Record.faceContent; rw [h.face_getD]
  forms := h.forms

theorem Record.MergeItems.itemLen (q : ℕ) : Record.itemLen Cat r' q = Record.itemLen Cat r q := by
  unfold Record.itemLen; rw [h.program]

theorem Record.MergeItems.readoutPairs : Record.readoutPairs Cat r' = Record.readoutPairs Cat r := by
  funext p d
  induction d generalizing p with
  | zero => funext off; rfl
  | succ d ih =>
    funext off
    simp only [Record.readoutPairs, h.program, h.itemLen, ih]

/-- **The letters of the readings after merging** are the old ones renamed. -/
theorem Record.MergeItems.readingSlots (f : ℕ) :
    Record.readingSlots Cat r' f = (Record.readingSlots Cat r f).map
      (mergeT key k₁ k₂ (Record.itemLen Cat r p₁) (Record.itemLen Cat r p₂)) := by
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
  exact slotsOf_merge Cat h.program h.ne₁ h.ne₂ h.ne₁₂ h.lenP (h.segs _ hmem its hits)
    (fun it hit => h.itemFresh it (List.mem_flatMap.mpr ⟨_, hmem, List.mem_flatten.mpr ⟨its, hits, hit⟩⟩))

theorem Record.MergeItems.cross_key (p : ℕ) : (key, p) ∈ Record.crossingItems r' ↔ p = P := by
  rw [h.crossings]
  constructor
  · rintro (e | ⟨hc, -⟩)
    · exact (Prod.mk.inj e).2
    · exact absurd hc (h.crossFresh p)
  · rintro rfl; exact .inl rfl

theorem Record.MergeItems.cross_other {κ : ℕ} (hκ : κ ≠ key) (p : ℕ) :
    (κ, p) ∈ Record.crossingItems r' ↔ (κ, p) ∈ Record.crossingItems r ∧ κ ≠ k₁ ∧ κ ≠ k₂ := by
  rw [h.crossings]
  constructor
  · rintro (e | hc)
    · exact absurd (Prod.mk.inj e).1 hκ
    · exact hc
  · exact .inr

theorem Record.MergeItems.cross_key_r (p : ℕ) {κ : ℕ} (hc : (κ, p) ∈ Record.crossingItems r) : κ ≠ key :=
  fun e => h.crossFresh p (e ▸ hc)

theorem Record.MergeItems.sideDual {κ : ℕ} (h₀ : κ ≠ key) (h₁ : κ ≠ k₁) (h₂ : κ ≠ k₂) (c : ℕ) :
    Record.sideDual r' κ c = Record.sideDual r κ c := by
  unfold Record.sideDual; rw [h.invs κ h₀ h₁ h₂]

theorem Record.MergeItems.sideOcc_other {q κ c : ℕ} {kd : ℕ × Bool} (h₀ : κ ≠ key) (h₁ : κ ≠ k₁) (h₂ : κ ≠ k₂) :
    Record.SideOcc Cat r' q κ c kd ↔ Record.SideOcc Cat r q κ c kd := by
  unfold Record.SideOcc
  simp only [h.cross_other h₀, h.readouts, h.program, h.sideDual h₀ h₁ h₂, h₁, h₂, ne_eq, not_false_eq_true,
    and_true]

theorem Record.MergeItems.sideOcc_key {q c : ℕ} {kd : ℕ × Bool} :
    Record.SideOcc Cat r' q key c kd ↔ c < 2 ∧ kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
      (Cat.flatAddr r.program P, Record.sideDual r' key c) := by
  unfold Record.SideOcc
  have hr : ∀ p d, (key, p, d) ∉ Record.readoutItems r' := fun p d hm =>
    (h.readFresh key p d ((h.readouts _).mp hm)).1 rfl
  simp only [h.cross_key, hr, h.program, false_and, exists_false, or_false, exists_eq_left, false_or]

theorem Record.MergeItems.sideOcc_k₁ {q c : ℕ} {kd : ℕ × Bool} :
    Record.SideOcc Cat r q k₁ c kd ↔ c < 2 ∧ kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
      (Cat.flatAddr r.program p₁, Record.sideDual r k₁ c) := by
  unfold Record.SideOcc
  have hr : ∀ p d, (k₁, p, d) ∉ Record.readoutItems r := fun p d hm => (h.readFresh k₁ p d hm).2.1 rfl
  have hc : ∀ p, (k₁, p) ∈ Record.crossingItems r ↔ p = p₁ := fun p => ⟨h.uniq₁ p, fun e => e ▸ h.cross₁⟩
  simp only [hc, hr, false_and, exists_false, or_false, exists_eq_left, false_or]

theorem Record.MergeItems.sideOcc_k₂ {q c : ℕ} {kd : ℕ × Bool} :
    Record.SideOcc Cat r q k₂ c kd ↔ c < 2 ∧ kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
      (Cat.flatAddr r.program p₂, Record.sideDual r k₂ c) := by
  unfold Record.SideOcc
  have hr : ∀ p d, (k₂, p, d) ∉ Record.readoutItems r := fun p d hm => (h.readFresh k₂ p d hm).2.2 rfl
  have hc : ∀ p, (k₂, p) ∈ Record.crossingItems r ↔ p = p₂ := fun p => ⟨h.uniq₂ p, fun e => e ▸ h.cross₂⟩
  simp only [hc, hr, false_and, exists_false, or_false, exists_eq_left, false_or]

theorem Record.MergeItems.not_sideOcc_key {q c : ℕ} {kd : ℕ × Bool} : ¬ Record.SideOcc Cat r q key c kd := by
  rintro ⟨-, p', hp', -⟩
  rcases hp' with hp' | ⟨d, hp'⟩
  · exact h.crossFresh p' hp'
  · exact (h.readFresh key p' d hp').1 rfl

theorem Record.MergeItems.not_sideOcc'_k {q c κ : ℕ} {kd : ℕ × Bool} (hκ : κ = k₁ ∨ κ = k₂) :
    ¬ Record.SideOcc Cat r' q κ c kd := by
  rintro ⟨-, p', hp', -⟩
  have hk : κ ≠ key := by rcases hκ with rfl | rfl; exacts [Ne.symm h.ne₁, Ne.symm h.ne₂]
  rcases hp' with hp' | ⟨d, hp'⟩
  · obtain ⟨-, n₁', n₂'⟩ := (h.cross_other hk p').mp hp'
    rcases hκ with rfl | rfl; exacts [n₁' rfl, n₂' rfl]
  · have := h.readFresh κ p' d ((h.readouts _).mp hp')
    rcases hκ with rfl | rfl; exacts [this.2.1 rfl, this.2.2 rfl]

/-- **An occurrence ends inside the string it lies in.** -/
theorem Record.MergeItems.occ_bound {q p : ℕ} (hq : q < r.program.length) (hp : p < r.program.length) {b : Bool}
    {kd : ℕ × Bool} (hkd : kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
      (Cat.flatAddr r.program p, b)) : kd.1 + Record.itemLen Cat r q ≤ Record.itemLen Cat r p := by
  have := portOccs_bound (Cat.plusProgram r.program) (Cat.flatAddr r.program q) _ kd hkd
  unfold portWordAt at this
  simp only [] at this
  rw [Cat.word_flatAddr _ _ hq] at this
  unfold Record.itemLen PlusCatalogue.flatW
  split_ifs at this
  · rw [length_dualWord, Cat.word_flatAddr _ _ hp] at this; exact this
  · rw [Cat.word_flatAddr _ _ hp] at this; exact this

end Parts

/-! ## The letters, the joins and the ends -/

theorem mergeW_side_eq {key k₁ k₂ L₁ L₂ κ c j κ' c' j' : ℕ}
    (e : mergeT key k₁ k₂ L₁ L₂ (κ, c, j) = (κ', c', j')) :
    mergeW key k₁ k₂ L₁ L₂ (.side κ c j) = .side κ' c' j' := by
  simp [mergeW, e]

section Letters

variable {Cat K} {r r' : Record} {key k₁ k₂ n₁ n₂ p₁ p₂ P D : ℕ}
  (h : Record.MergeItems Cat K r r' key k₁ k₂ n₁ n₂ p₁ p₂ P D)
include h

theorem Record.MergeItems.mergeT_other {κ c j : ℕ} (h₀ : κ ≠ key) (h₁ : κ ≠ k₁) (h₂ : κ ≠ k₂) :
    mergeT key k₁ k₂ (Record.itemLen Cat r p₁) (Record.itemLen Cat r p₂) (κ, c, j) = (κ, c, j) :=
  mergeT_off _ (.inl ⟨h₁, h₂, h₀⟩)

theorem Record.MergeItems.mergeT_read {κ j : ℕ} :
    mergeT key k₁ k₂ (Record.itemLen Cat r p₁) (Record.itemLen Cat r p₂) (κ, 2, j) = (κ, 2, j) :=
  mergeT_off _ (.inr (le_refl 2))

theorem Record.MergeItems.lenP' : Record.itemLen Cat r' P = Record.itemLen Cat r p₁ + Record.itemLen Cat r p₂ := by
  rw [h.itemLen, h.lenP]

/-- **A join of `r` is a join of `r'` between the renamed letters.** -/
theorem Record.MergeItems.join_fwd (a b : WPos) (hab : Record.WJoin Cat K r a b) :
    Record.WJoin Cat K r' (mergeW key k₁ k₂ (Record.itemLen Cat r p₁) (Record.itemLen Cat r p₂) a)
      (mergeW key k₁ k₂ (Record.itemLen Cat r p₁) (Record.itemLen Cat r p₂) b) := by
  have n₁ := h.ne₁; have n₂ := h.ne₂; have n₁₂ := h.ne₁₂
  cases a with
  | content f x =>
    cases b with
    | content f' y =>
      simp only [mergeW, Record.WJoin] at hab ⊢
      rw [h.same.faces, contentTagged_of_same h.same, h.program]; exact hab
    | side κ c k =>
      simp only [Record.WJoin] at hab
      obtain ⟨hf, j, b, hj, hs⟩ := hab
      obtain ⟨κ', c', k', e⟩ : ∃ κ' c' k', mergeT key k₁ k₂ (Record.itemLen Cat r p₁) (Record.itemLen Cat r p₂)
          (κ, c, k) = (κ', c', k') := ⟨_, _, _, rfl⟩
      rw [mergeW_side_eq e]
      simp only [mergeW, Record.WJoin]
      refine ⟨by rw [h.same.faces]; exact hf, j, b, by rw [contentTagged_of_same h.same, h.program]; exact hj, ?_⟩
      rw [h.readingSlots, List.getElem?_map, hs, Option.map_some, e]
  | side κ c k =>
    cases b with
    | content f' y => simp [Record.WJoin] at hab
    | side κ' c' k' =>
      simp only [Record.WJoin] at hab
      obtain ⟨rfl, hab⟩ := hab
      rcases hab with ⟨p, hp, rfl, rfl, hk, rfl⟩ | ⟨p, d, hp, rfl, rfl, hkk⟩
      · by_cases e₁ : κ = k₁
        · subst e₁
          have ep := (h.uniq₁ p hp).symm; subst ep
          rw [mergeW_side_eq (mergeT_k₁0 n₁ n₂ n₁₂ hk),
            mergeW_side_eq (mergeT_k₁1 n₁ n₂ n₁₂ (show Record.itemLen Cat r p₁ - 1 - k < _ by omega))]
          unfold Record.WJoin
          exact ⟨rfl, .inl ⟨P, (h.cross_key P).mpr rfl, rfl, rfl, by rw [h.lenP']; omega, by rw [h.lenP']; omega⟩⟩
        by_cases e₂ : κ = k₂
        · subst e₂
          have ep := (h.uniq₂ p hp).symm; subst ep
          rw [mergeW_side_eq (mergeT_k₂0 n₁ n₂ n₁₂ hk),
            mergeW_side_eq (mergeT_k₂1 n₁ n₂ n₁₂ (show Record.itemLen Cat r p₂ - 1 - k < _ by omega))]
          unfold Record.WJoin
          exact ⟨rfl, .inl ⟨P, (h.cross_key P).mpr rfl, rfl, rfl, by rw [h.lenP']; omega, by rw [h.lenP']; omega⟩⟩
        have e₀ := h.cross_key_r p hp
        rw [mergeW_side_eq (h.mergeT_other e₀ e₁ e₂), mergeW_side_eq (h.mergeT_other e₀ e₁ e₂)]
        unfold Record.WJoin
        exact ⟨rfl, .inl ⟨p, (h.cross_other e₀ p).mpr ⟨hp, e₁, e₂⟩, rfl, rfl, by rw [h.itemLen]; exact hk,
          by rw [h.itemLen]⟩⟩
      · rw [mergeW_side_eq h.mergeT_read, mergeW_side_eq h.mergeT_read]
        unfold Record.WJoin
        exact ⟨rfl, .inr ⟨p, d, (h.readouts _).mpr hp, rfl, rfl, by rw [h.readoutPairs]; exact hkk⟩⟩

/-- **A join of `r'` is a join of `r` between the renamed letters.** -/
theorem Record.MergeItems.join_back (a b : WPos) (hab : Record.WJoin Cat K r' a b) :
    Record.WJoin Cat K r (mergeW key k₁ k₂ (Record.itemLen Cat r p₁) (Record.itemLen Cat r p₂) a)
      (mergeW key k₁ k₂ (Record.itemLen Cat r p₁) (Record.itemLen Cat r p₂) b) := by
  have n₁ := h.ne₁; have n₂ := h.ne₂; have n₁₂ := h.ne₁₂
  cases a with
  | content f x =>
    cases b with
    | content f' y =>
      simp only [mergeW, Record.WJoin] at hab ⊢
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
        rw [mergeW_side_eq (show mergeT key k₁ k₂ (Record.itemLen Cat r p₁) (Record.itemLen Cat r p₂) (κ, c, k) =
          (κ₀, c₀, k₀) by rw [← hs, mergeT_inv n₁ n₂ n₁₂])]
        simp only [mergeW, Record.WJoin]
        exact ⟨by rw [← h.same.faces]; exact hf, j, b,
          by rw [← contentTagged_of_same h.same, ← h.program]; exact hj, hs₀⟩
  | side κ c k =>
    cases b with
    | content f' y => simp [Record.WJoin] at hab
    | side κ' c' k' =>
      simp only [Record.WJoin] at hab
      obtain ⟨rfl, hab⟩ := hab
      rcases hab with ⟨p, hp, rfl, rfl, hk, rfl⟩ | ⟨p, d, hp, rfl, rfl, hkk⟩
      · by_cases e₀ : κ = key
        · subst e₀
          obtain rfl := (h.cross_key p).mp hp
          rw [h.lenP'] at hk ⊢
          by_cases hk₁ : k < Record.itemLen Cat r p₁
          · rw [mergeW_side_eq (mergeT_key0₁ n₁ n₂ n₁₂ hk₁),
              show Record.itemLen Cat r p₁ + Record.itemLen Cat r p₂ - 1 - k =
                Record.itemLen Cat r p₂ + (Record.itemLen Cat r p₁ - 1 - k) by omega,
              mergeW_side_eq (mergeT_key1₁ n₁ n₂ n₁₂ (show Record.itemLen Cat r p₁ - 1 - k < _ by omega))]
            unfold Record.WJoin
            exact ⟨rfl, .inl ⟨p₁, h.cross₁, rfl, rfl, hk₁, rfl⟩⟩
          · obtain ⟨i, rfl⟩ : ∃ i, k = Record.itemLen Cat r p₁ + i := ⟨k - Record.itemLen Cat r p₁, by omega⟩
            rw [mergeW_side_eq (mergeT_key0₂ n₁ n₂ n₁₂ (show i < Record.itemLen Cat r p₂ by omega)),
              show Record.itemLen Cat r p₁ + Record.itemLen Cat r p₂ - 1 - (Record.itemLen Cat r p₁ + i) =
                Record.itemLen Cat r p₂ - 1 - i by omega,
              mergeW_side_eq (mergeT_key1₂ n₁ n₂ n₁₂ (show Record.itemLen Cat r p₂ - 1 - i < _ by omega))]
            unfold Record.WJoin
            exact ⟨rfl, .inl ⟨p₂, h.cross₂, rfl, rfl, by omega, rfl⟩⟩
        obtain ⟨hp', e₁, e₂⟩ := (h.cross_other e₀ p).mp hp
        rw [mergeW_side_eq (h.mergeT_other e₀ e₁ e₂), mergeW_side_eq (h.mergeT_other e₀ e₁ e₂)]
        unfold Record.WJoin
        exact ⟨rfl, .inl ⟨p, hp', rfl, rfl, by rw [← h.itemLen]; exact hk, by rw [h.itemLen]⟩⟩
      · rw [mergeW_side_eq h.mergeT_read, mergeW_side_eq h.mergeT_read]
        unfold Record.WJoin
        exact ⟨rfl, .inr ⟨p, d, (h.readouts _).mp hp, rfl, rfl, by rw [← h.readoutPairs]; exact hkk⟩⟩

theorem Record.MergeItems.end_iff (x : WPos) :
    Record.WEnd Cat K r' (mergeW key k₁ k₂ (Record.itemLen Cat r p₁) (Record.itemLen Cat r p₂) x) ↔
      Record.WEnd Cat K r x := by
  cases x with
  | content f y => simp only [mergeW, Record.WEnd, h.same.faces, contentTagged_of_same h.same]
  | side κ c k =>
    by_cases hc : c = 2
    · subst hc
      rw [mergeW_side_eq h.mergeT_read]
      simp only [Record.WEnd, h.readouts, h.itemLen, h.readoutPairs]
    · have hn : ∀ (r₀ : Record) (κ₀ c₀ k₀ : ℕ), c₀ ≠ 2 → ¬ Record.WEnd Cat K r₀ (.side κ₀ c₀ k₀) := by
        rintro r₀ κ₀ c₀ k₀ hc₀ ⟨p, d, -, e, -⟩; exact hc₀ e
      obtain ⟨κ', c', k', e⟩ : ∃ κ' c' k', mergeT key k₁ k₂ (Record.itemLen Cat r p₁) (Record.itemLen Cat r p₂)
          (κ, c, k) = (κ', c', k') := ⟨_, _, _, rfl⟩
      have hc' : c' ≠ 2 := by
        intro hc'
        subst hc'
        have := mergeT_inv h.ne₁ h.ne₂ h.ne₁₂ (L₁ := Record.itemLen Cat r p₁) (L₂ := Record.itemLen Cat r p₂) (κ, c, k)
        rw [e, h.mergeT_read] at this
        exact hc (Prod.mk.inj (Prod.mk.inj this).2).1.symm
      rw [mergeW_side_eq e]
      exact ⟨fun h' => absurd h' (hn r' κ' c' k' hc'), fun h' => absurd h' (hn r κ c k hc)⟩

theorem Record.MergeItems.letter_back (x : WPos) (hx : Record.WLetter Cat K r' x) :
    Record.WLetter Cat K r (mergeW key k₁ k₂ (Record.itemLen Cat r p₁) (Record.itemLen Cat r p₂) x) := by
  have n₁ := h.ne₁; have n₂ := h.ne₂; have n₁₂ := h.ne₁₂
  cases x with
  | content f y =>
    simp only [mergeW, Record.WLetter, h.same.faces, contentTagged_of_same h.same, h.program] at hx ⊢; exact hx
  | side κ c k =>
    rcases hx with ⟨p, hp, hc, hk⟩ | ⟨p, d, hp, rfl, hk⟩
    · by_cases e₀ : κ = key
      · subst e₀
        obtain rfl := (h.cross_key p).mp hp
        rw [h.lenP'] at hk
        have hc' : c = 0 ∨ c = 1 := by omega
        rcases hc' with rfl | rfl
        · by_cases hk₁ : k < Record.itemLen Cat r p₁
          · rw [mergeW_side_eq (mergeT_key0₁ n₁ n₂ n₁₂ hk₁)]
            exact .inl ⟨p₁, h.cross₁, by omega, hk₁⟩
          · obtain ⟨i, rfl⟩ : ∃ i, k = Record.itemLen Cat r p₁ + i := ⟨k - Record.itemLen Cat r p₁, by omega⟩
            rw [mergeW_side_eq (mergeT_key0₂ n₁ n₂ n₁₂ (show i < Record.itemLen Cat r p₂ by omega))]
            exact .inl ⟨p₂, h.cross₂, by omega, by omega⟩
        · by_cases hk₂ : k < Record.itemLen Cat r p₂
          · rw [mergeW_side_eq (mergeT_key1₂ n₁ n₂ n₁₂ hk₂)]
            exact .inl ⟨p₂, h.cross₂, by omega, hk₂⟩
          · obtain ⟨i, rfl⟩ : ∃ i, k = Record.itemLen Cat r p₂ + i := ⟨k - Record.itemLen Cat r p₂, by omega⟩
            rw [mergeW_side_eq (mergeT_key1₁ n₁ n₂ n₁₂ (show i < Record.itemLen Cat r p₁ by omega))]
            exact .inl ⟨p₁, h.cross₁, by omega, by omega⟩
      · obtain ⟨hp', e₁, e₂⟩ := (h.cross_other e₀ p).mp hp
        rw [mergeW_side_eq (h.mergeT_other e₀ e₁ e₂)]
        exact .inl ⟨p, hp', hc, by rw [← h.itemLen]; exact hk⟩
    · rw [mergeW_side_eq h.mergeT_read]
      exact .inr ⟨p, d, (h.readouts _).mp hp, rfl, by rw [← h.itemLen]; exact hk⟩

end Letters

/-! ## The occurrences of the old nodes -/

theorem occPos_add {n p : ℕ} (hp : p < n) (a b : ℕ) (rev : Bool) :
    occPos n (a + b, rev) p = a + occPos n (b, rev) p := by
  unfold occPos; cases rev <;> simp <;> omega

theorem occPos_lt {n p L : ℕ} (hp : p < n) {kd : ℕ × Bool} (h : kd.1 + n ≤ L) : occPos n kd p < L := by
  unfold occPos; split <;> omega

section Occ

variable {Cat K} {r r' : Record} {key k₁ k₂ n₁ n₂ p₁ p₂ P D : ℕ}
  (h : Record.MergeItems Cat K r r' key k₁ k₂ n₁ n₂ p₁ p₂ P D)
include h

theorem Record.MergeItems.content_occ (q p f : ℕ) (x : ℕ × ℕ) :
    Record.WOcc Cat K r' q p (.content f x) ↔ Record.WOcc Cat K r q p (.content f x) := by
  simp only [Record.WOcc, h.same.faces, contentTagged_of_same h.same, h.program]

theorem Record.MergeItems.content_block (q f : ℕ) (X : OccBlock) :
    Record.WBlockAt Cat K r' q (.content f X) ↔ Record.WBlockAt Cat K r q (.content f X) := by
  simp only [Record.WBlockAt, h.same.faces, contentTagged_of_same h.same, h.program]

/-- **The occurrences of an old node at the sides of `key`**, from those at the sides of `k₁` and `k₂`. -/
theorem Record.MergeItems.sideOcc_fwd {q : ℕ} (hq : q < r.program.length) (hP : q ≠ P) (hD : q ≠ D) {κ c : ℕ}
    {kd : ℕ × Bool} (hs : Record.SideOcc Cat r q κ c kd) :
    (κ = k₁ ∧ c = 0 → Record.SideOcc Cat r' q key 0 kd) ∧
    (κ = k₂ ∧ c = 0 → Record.SideOcc Cat r' q key 0 (Record.itemLen Cat r p₁ + kd.1, kd.2)) ∧
    (κ = k₂ ∧ c = 1 → Record.SideOcc Cat r' q key 1 kd) ∧
    (κ = k₁ ∧ c = 1 → Record.SideOcc Cat r' q key 1 (Record.itemLen Cat r p₂ + kd.1, kd.2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨rfl, rfl⟩
    exact h.sideOcc_key.mpr ⟨by omega, (h.occNear q hq hP hD kd).mpr (.inl (h.sideOcc_k₁.mp hs).2)⟩
  · rintro ⟨rfl, rfl⟩
    refine h.sideOcc_key.mpr ⟨by omega, (h.occNear q hq hP hD _).mpr (.inr ⟨by simp, ?_⟩)⟩
    simpa using (h.sideOcc_k₂.mp hs).2
  · rintro ⟨rfl, rfl⟩
    exact h.sideOcc_key.mpr ⟨by omega, (h.occFar q hq hP hD kd).mpr (.inl (h.sideOcc_k₂.mp hs).2)⟩
  · rintro ⟨rfl, rfl⟩
    refine h.sideOcc_key.mpr ⟨by omega, (h.occFar q hq hP hD _).mpr (.inr ⟨by simp, ?_⟩)⟩
    simpa using (h.sideOcc_k₁.mp hs).2

/-- **An occurrence of an old node keeps its letters under the renaming.** -/
theorem Record.MergeItems.occ_fwd {q : ℕ} (hq : q < r.program.length) (hP : q ≠ P) (hD : q ≠ D) (p : ℕ) (x : WPos)
    (hx : Record.WOcc Cat K r q p x) :
    Record.WOcc Cat K r' q p (mergeW key k₁ k₂ (Record.itemLen Cat r p₁) (Record.itemLen Cat r p₂) x) := by
  have n₁ := h.ne₁; have n₂ := h.ne₂; have n₁₂ := h.ne₁₂
  have hp₁ := h.inProg.1; have hp₂ := h.inProg.2.1
  cases x with
  | content f y => exact (h.content_occ q p f y).mpr hx
  | side κ c k =>
    rw [wOcc_side_iff] at hx
    obtain ⟨hp, kd, hs, rfl⟩ := hx
    have hfw := h.sideOcc_fwd hq hP hD hs
    by_cases e₀ : κ = key
    · exact absurd (e₀ ▸ hs) h.not_sideOcc_key
    by_cases e₁ : κ = k₁
    · subst e₁
      obtain ⟨hc, hm⟩ := h.sideOcc_k₁.mp hs
      have hb := h.occ_bound hq hp₁ hm
      have hc' : c = 0 ∨ c = 1 := by omega
      rcases hc' with rfl | rfl
      · rw [mergeW_side_eq (mergeT_k₁0 n₁ n₂ n₁₂ (occPos_lt hp hb))]
        rw [wOcc_side_iff, h.itemLen]
        exact ⟨hp, kd, hfw.1 ⟨rfl, rfl⟩, rfl⟩
      · rw [mergeW_side_eq (mergeT_k₁1 n₁ n₂ n₁₂ (occPos_lt hp hb))]
        rw [wOcc_side_iff, h.itemLen]
        exact ⟨hp, _, hfw.2.2.2 ⟨rfl, rfl⟩, by rw [occPos_add hp]⟩
    by_cases e₂ : κ = k₂
    · subst e₂
      obtain ⟨hc, hm⟩ := h.sideOcc_k₂.mp hs
      have hb := h.occ_bound hq hp₂ hm
      have hc' : c = 0 ∨ c = 1 := by omega
      rcases hc' with rfl | rfl
      · rw [mergeW_side_eq (mergeT_k₂0 n₁ n₂ n₁₂ (occPos_lt hp hb))]
        rw [wOcc_side_iff, h.itemLen]
        exact ⟨hp, _, hfw.2.1 ⟨rfl, rfl⟩, by rw [occPos_add hp]⟩
      · rw [mergeW_side_eq (mergeT_k₂1 n₁ n₂ n₁₂ (occPos_lt hp hb))]
        rw [wOcc_side_iff, h.itemLen]
        exact ⟨hp, kd, hfw.2.2.1 ⟨rfl, rfl⟩, rfl⟩
    rw [mergeW_side_eq (h.mergeT_other e₀ e₁ e₂)]
    rw [wOcc_side_iff, h.itemLen]
    exact ⟨hp, kd, (h.sideOcc_other e₀ e₁ e₂).mpr hs, rfl⟩

/-- **The occurrences of an old node at the sides of `key`** come from the sides of `k₁` and `k₂`. -/
theorem Record.MergeItems.sideOcc_back {q : ℕ} (hq : q < r.program.length) (hP : q ≠ P) (hD : q ≠ D) {c : ℕ}
    {kd : ℕ × Bool} (hs : Record.SideOcc Cat r' q key c kd) :
    (c = 0 ∧ (Record.SideOcc Cat r q k₁ 0 kd ∨ (Record.itemLen Cat r p₁ ≤ kd.1 ∧
      Record.SideOcc Cat r q k₂ 0 (kd.1 - Record.itemLen Cat r p₁, kd.2)))) ∨
    (c = 1 ∧ (Record.SideOcc Cat r q k₂ 1 kd ∨ (Record.itemLen Cat r p₂ ≤ kd.1 ∧
      Record.SideOcc Cat r q k₁ 1 (kd.1 - Record.itemLen Cat r p₂, kd.2)))) := by
  obtain ⟨hc, hm⟩ := h.sideOcc_key.mp hs
  have hc' : c = 0 ∨ c = 1 := by omega
  rcases hc' with rfl | rfl
  · left
    refine ⟨rfl, ?_⟩
    rcases (h.occNear q hq hP hD kd).mp hm with hm | ⟨hle, hm⟩
    · exact .inl (h.sideOcc_k₁.mpr ⟨by omega, hm⟩)
    · exact .inr ⟨hle, h.sideOcc_k₂.mpr ⟨by omega, hm⟩⟩
  · right
    refine ⟨rfl, ?_⟩
    rcases (h.occFar q hq hP hD kd).mp hm with hm | ⟨hle, hm⟩
    · exact .inl (h.sideOcc_k₂.mpr ⟨by omega, hm⟩)
    · exact .inr ⟨hle, h.sideOcc_k₁.mpr ⟨by omega, hm⟩⟩

theorem Record.MergeItems.occ_back {q : ℕ} (hq : q < r.program.length) (hP : q ≠ P) (hD : q ≠ D) (p : ℕ) (x : WPos)
    (hx : Record.WOcc Cat K r' q p x) :
    Record.WOcc Cat K r q p (mergeW key k₁ k₂ (Record.itemLen Cat r p₁) (Record.itemLen Cat r p₂) x) := by
  have n₁ := h.ne₁; have n₂ := h.ne₂; have n₁₂ := h.ne₁₂
  have hp₁ := h.inProg.1; have hp₂ := h.inProg.2.1
  cases x with
  | content f y => exact (h.content_occ q p f y).mp hx
  | side κ c k =>
    rw [wOcc_side_iff, h.itemLen] at hx
    obtain ⟨hp, kd, hs, rfl⟩ := hx
    by_cases e₀ : κ = key
    · subst e₀
      rcases h.sideOcc_back hq hP hD hs with ⟨rfl, hs₁ | ⟨hle, hs₂⟩⟩ | ⟨rfl, hs₂ | ⟨hle, hs₁⟩⟩
      · have hb := h.occ_bound hq hp₁ (h.sideOcc_k₁.mp hs₁).2
        rw [mergeW_side_eq (mergeT_key0₁ n₁ n₂ n₁₂ (occPos_lt hp hb))]
        rw [wOcc_side_iff]
        exact ⟨hp, kd, hs₁, rfl⟩
      · have hb := h.occ_bound hq hp₂ (h.sideOcc_k₂.mp hs₂).2
        have e : occPos (Record.itemLen Cat r q) kd p = Record.itemLen Cat r p₁ +
            occPos (Record.itemLen Cat r q) (kd.1 - Record.itemLen Cat r p₁, kd.2) p := by
          rw [← occPos_add hp, Nat.add_sub_cancel' hle]
        rw [e, mergeW_side_eq (mergeT_key0₂ n₁ n₂ n₁₂ (occPos_lt hp hb))]
        rw [wOcc_side_iff]
        exact ⟨hp, _, hs₂, rfl⟩
      · have hb := h.occ_bound hq hp₂ (h.sideOcc_k₂.mp hs₂).2
        rw [mergeW_side_eq (mergeT_key1₂ n₁ n₂ n₁₂ (occPos_lt hp hb))]
        rw [wOcc_side_iff]
        exact ⟨hp, kd, hs₂, rfl⟩
      · have hb := h.occ_bound hq hp₁ (h.sideOcc_k₁.mp hs₁).2
        have e : occPos (Record.itemLen Cat r q) kd p = Record.itemLen Cat r p₂ +
            occPos (Record.itemLen Cat r q) (kd.1 - Record.itemLen Cat r p₂, kd.2) p := by
          rw [← occPos_add hp, Nat.add_sub_cancel' hle]
        rw [e, mergeW_side_eq (mergeT_key1₁ n₁ n₂ n₁₂ (occPos_lt hp hb))]
        rw [wOcc_side_iff]
        exact ⟨hp, _, hs₁, rfl⟩
    by_cases e₁ : κ = k₁
    · exact absurd hs (h.not_sideOcc'_k (.inl e₁))
    by_cases e₂ : κ = k₂
    · exact absurd hs (h.not_sideOcc'_k (.inr e₂))
    rw [mergeW_side_eq (h.mergeT_other e₀ e₁ e₂)]
    rw [wOcc_side_iff]
    exact ⟨hp, kd, (h.sideOcc_other e₀ e₁ e₂).mp hs, rfl⟩

end Occ

/-! ## The occurrences as blocks -/

/-- **The occurrences after merging**: an occurrence at a side of `k₁` or `k₂` moves to the side of `key`, moved on
by the letters of the other crossing where it comes second. -/
def mergeFwdB (key k₁ k₂ L₁ L₂ : ℕ) : WBlock → WBlock
  | .content f X => .content f X
  | .side κ c off rev =>
      if κ = k₁ ∧ c = 0 then .side key 0 off rev
      else if κ = k₂ ∧ c = 0 then .side key 0 (L₁ + off) rev
      else if κ = k₂ ∧ c = 1 then .side key 1 off rev
      else if κ = k₁ ∧ c = 1 then .side key 1 (L₂ + off) rev
      else .side κ c off rev

open Classical in
/-- **The occurrences before merging**: an occurrence at a side of `key` comes from the side of the crossing where it
lies. -/
def Record.mergeBackB (r : Record) (q key k₁ k₂ L₁ L₂ : ℕ) : WBlock → WBlock
  | .content f X => .content f X
  | .side κ c off rev =>
      if κ = key ∧ c = 0 then
        (if Record.SideOcc Cat r q k₁ 0 (off, rev) then .side k₁ 0 off rev else .side k₂ 0 (off - L₁) rev)
      else if κ = key ∧ c = 1 then
        (if Record.SideOcc Cat r q k₂ 1 (off, rev) then .side k₂ 1 off rev else .side k₁ 1 (off - L₂) rev)
      else .side κ c off rev

section Blocks

variable {Cat K} {r r' : Record} {key k₁ k₂ n₁ n₂ p₁ p₂ P D : ℕ}
  (h : Record.MergeItems Cat K r r' key k₁ k₂ n₁ n₂ p₁ p₂ P D)
include h

theorem Record.MergeItems.fwd_k₁0 (off : ℕ) (rev : Bool) :
    mergeFwdB key k₁ k₂ (Record.itemLen Cat r p₁) (Record.itemLen Cat r p₂) (.side k₁ 0 off rev) =
      .side key 0 off rev := by simp [mergeFwdB]
theorem Record.MergeItems.fwd_k₂0 (off : ℕ) (rev : Bool) :
    mergeFwdB key k₁ k₂ (Record.itemLen Cat r p₁) (Record.itemLen Cat r p₂) (.side k₂ 0 off rev) =
      .side key 0 (Record.itemLen Cat r p₁ + off) rev := by simp [mergeFwdB, Ne.symm h.ne₁₂]
theorem Record.MergeItems.fwd_k₂1 (off : ℕ) (rev : Bool) :
    mergeFwdB key k₁ k₂ (Record.itemLen Cat r p₁) (Record.itemLen Cat r p₂) (.side k₂ 1 off rev) =
      .side key 1 off rev := by simp [mergeFwdB, Ne.symm h.ne₁₂]
theorem Record.MergeItems.fwd_k₁1 (off : ℕ) (rev : Bool) :
    mergeFwdB key k₁ k₂ (Record.itemLen Cat r p₁) (Record.itemLen Cat r p₂) (.side k₁ 1 off rev) =
      .side key 1 (Record.itemLen Cat r p₂ + off) rev := by simp [mergeFwdB, h.ne₁₂]
theorem Record.MergeItems.fwd_other {κ c off : ℕ} {rev : Bool} (h₁ : κ ≠ k₁) (h₂ : κ ≠ k₂) :
    mergeFwdB key k₁ k₂ (Record.itemLen Cat r p₁) (Record.itemLen Cat r p₂) (.side κ c off rev) =
      .side κ c off rev := by simp [mergeFwdB, h₁, h₂]

/-- **An occurrence of an old node of `r`, moved, is an occurrence of `r'`, and its letters are the renamed ones.** -/
theorem Record.MergeItems.block_fwd {q : ℕ} (hq : q < r.program.length) (hP : q ≠ P) (hD : q ≠ D) {B : WBlock}
    (hB : Record.WBlockAt Cat K r q B) :
    Record.WBlockAt Cat K r' q (mergeFwdB key k₁ k₂ (Record.itemLen Cat r p₁) (Record.itemLen Cat r p₂) B) ∧
    ∀ p < Record.itemLen Cat r q,
      Record.wLetter Cat r' q (mergeFwdB key k₁ k₂ (Record.itemLen Cat r p₁) (Record.itemLen Cat r p₂) B) p =
        mergeW key k₁ k₂ (Record.itemLen Cat r p₁) (Record.itemLen Cat r p₂) (Record.wLetter Cat r q B p) := by
  have n₁ := h.ne₁; have n₂ := h.ne₂; have n₁₂ := h.ne₁₂
  have hp₁ := h.inProg.1; have hp₂ := h.inProg.2.1
  cases B with
  | content f X =>
    refine ⟨(h.content_block q f X).mpr hB, fun p _ => ?_⟩
    simp only [mergeFwdB, Record.wLetter, mergeW, h.program]
  | side κ c off rev =>
    rw [wBlockAt_side_iff] at hB
    have hfw := h.sideOcc_fwd hq hP hD hB
    by_cases e₀ : κ = key
    · exact absurd (e₀ ▸ hB) h.not_sideOcc_key
    by_cases e₁ : κ = k₁
    · subst e₁
      obtain ⟨hc, hm⟩ := h.sideOcc_k₁.mp hB
      have hb := h.occ_bound hq hp₁ hm
      have hc' : c = 0 ∨ c = 1 := by omega
      rcases hc' with rfl | rfl
      · rw [h.fwd_k₁0]
        refine ⟨hfw.1 ⟨rfl, rfl⟩, fun p hp => ?_⟩
        rw [wLetter_side, wLetter_side, h.itemLen, mergeW_side_eq (mergeT_k₁0 n₁ n₂ n₁₂ (occPos_lt hp hb))]
      · rw [h.fwd_k₁1]
        refine ⟨hfw.2.2.2 ⟨rfl, rfl⟩, fun p hp => ?_⟩
        rw [wLetter_side, wLetter_side, h.itemLen, mergeW_side_eq (mergeT_k₁1 n₁ n₂ n₁₂ (occPos_lt hp hb)),
          occPos_add hp]
    by_cases e₂ : κ = k₂
    · subst e₂
      obtain ⟨hc, hm⟩ := h.sideOcc_k₂.mp hB
      have hb := h.occ_bound hq hp₂ hm
      have hc' : c = 0 ∨ c = 1 := by omega
      rcases hc' with rfl | rfl
      · rw [h.fwd_k₂0]
        refine ⟨hfw.2.1 ⟨rfl, rfl⟩, fun p hp => ?_⟩
        rw [wLetter_side, wLetter_side, h.itemLen, mergeW_side_eq (mergeT_k₂0 n₁ n₂ n₁₂ (occPos_lt hp hb)),
          occPos_add hp]
      · rw [h.fwd_k₂1]
        refine ⟨hfw.2.2.1 ⟨rfl, rfl⟩, fun p hp => ?_⟩
        rw [wLetter_side, wLetter_side, h.itemLen, mergeW_side_eq (mergeT_k₂1 n₁ n₂ n₁₂ (occPos_lt hp hb))]
    rw [h.fwd_other e₁ e₂]
    refine ⟨(h.sideOcc_other e₀ e₁ e₂).mpr hB, fun p hp => ?_⟩
    rw [wLetter_side, wLetter_side, h.itemLen, mergeW_side_eq (h.mergeT_other e₀ e₁ e₂)]

theorem Record.MergeItems.block_back {q : ℕ} (hq : q < r.program.length) (hP : q ≠ P) (hD : q ≠ D) {B : WBlock}
    (hB : Record.WBlockAt Cat K r' q B) :
    Record.WBlockAt Cat K r q (Record.mergeBackB Cat r q key k₁ k₂ (Record.itemLen Cat r p₁)
      (Record.itemLen Cat r p₂) B) ∧
    mergeFwdB key k₁ k₂ (Record.itemLen Cat r p₁) (Record.itemLen Cat r p₂)
      (Record.mergeBackB Cat r q key k₁ k₂ (Record.itemLen Cat r p₁) (Record.itemLen Cat r p₂) B) = B := by
  cases B with
  | content f X => exact ⟨(h.content_block q f X).mp hB, rfl⟩
  | side κ c off rev =>
    rw [wBlockAt_side_iff] at hB
    by_cases e₀ : κ = key
    · rw [e₀] at hB ⊢
      rcases h.sideOcc_back hq hP hD hB with ⟨rfl, hs | ⟨hle, hs⟩⟩ | ⟨rfl, hs | ⟨hle, hs⟩⟩
      · simp only [Record.mergeBackB, and_self, ite_true, hs]
        exact ⟨hs, h.fwd_k₁0 off rev⟩
      · by_cases hs₁ : Record.SideOcc Cat r q k₁ 0 (off, rev)
        · simp only [Record.mergeBackB, and_self, ite_true, hs₁]
          exact ⟨hs₁, h.fwd_k₁0 off rev⟩
        · simp only [Record.mergeBackB, and_self, ite_true, hs₁, ite_false]
          refine ⟨hs, ?_⟩
          rw [h.fwd_k₂0, Nat.add_sub_cancel' hle]
      · simp only [Record.mergeBackB, true_and, Nat.one_ne_zero, and_self, ite_true, ite_false, hs]
        exact ⟨hs, h.fwd_k₂1 off rev⟩
      · by_cases hs₂ : Record.SideOcc Cat r q k₂ 1 (off, rev)
        · simp only [Record.mergeBackB, true_and, Nat.one_ne_zero, and_self, ite_true, ite_false,
            hs₂]
          exact ⟨hs₂, h.fwd_k₂1 off rev⟩
        · simp only [Record.mergeBackB, true_and, Nat.one_ne_zero, and_self, ite_true, ite_false,
            hs₂]
          refine ⟨hs, ?_⟩
          rw [h.fwd_k₁1, Nat.add_sub_cancel' hle]
    have e₁ : κ ≠ k₁ := fun e => h.not_sideOcc'_k (.inl e) hB
    have e₂ : κ ≠ k₂ := fun e => h.not_sideOcc'_k (.inr e) hB
    simp only [Record.mergeBackB, e₀, false_and, ite_false]
    exact ⟨(h.sideOcc_other e₀ e₁ e₂).mp hB, h.fwd_other e₁ e₂⟩

/-- **A step of a chain of `r`, moved, is a step of `r'`.** -/
theorem Record.MergeItems.step {q : ℕ} (hq : q < r.program.length) (hP : q ≠ P) (hD : q ≠ D) (B B' : WBlock)
    (hB : Record.WBlockAt Cat K r q B) (hB' : Record.WBlockAt Cat K r q B') (hs : Record.WStep Cat K r q B B') :
    Record.WChainLinked Cat K r' q (mergeFwdB key k₁ k₂ (Record.itemLen Cat r p₁) (Record.itemLen Cat r p₂) B)
      (mergeFwdB key k₁ k₂ (Record.itemLen Cat r p₁) (Record.itemLen Cat r p₂) B') := by
  obtain ⟨hb, hl⟩ := h.block_fwd hq hP hD hB
  obtain ⟨hb', hl'⟩ := h.block_fwd hq hP hD hB'
  refine Relation.EqvGen.rel _ _ ⟨hb, hb', ?_⟩
  have hside : ∀ (κ c off : ℕ) (rev : Bool), ∃ κ' c' off' rev',
      mergeFwdB key k₁ k₂ (Record.itemLen Cat r p₁) (Record.itemLen Cat r p₂) (.side κ c off rev) =
        .side κ' c' off' rev' := by
    intro κ c off rev
    simp only [mergeFwdB]
    split_ifs <;> exact ⟨_, _, _, _, rfl⟩
  have hjoin : (∀ p < Record.itemLen Cat r q, Record.WJoin Cat K r (Record.wLetter Cat r q B p)
      (Record.wLetter Cat r q B' p)) → ∀ p < Record.itemLen Cat r' q, Record.WJoin Cat K r'
        (Record.wLetter Cat r' q (mergeFwdB key k₁ k₂ (Record.itemLen Cat r p₁) (Record.itemLen Cat r p₂) B) p)
        (Record.wLetter Cat r' q (mergeFwdB key k₁ k₂ (Record.itemLen Cat r p₁) (Record.itemLen Cat r p₂) B') p) := by
    intro hj p hp
    rw [h.itemLen] at hp
    rw [hl p hp, hl' p hp]
    exact h.join_fwd _ _ (hj p hp)
  cases B with
  | content f X =>
    cases B' with
    | content f' X' =>
      simp only [mergeFwdB, Record.WStep] at hs ⊢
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

end Blocks

/-! ## The new nodes, the shared leaves, and the renaming -/

theorem nodes_merge {key k₁ k₂ n₁ n₂ p₁ p₂ P : ℕ} {l : List RItem} (hl : MergeSegs k₁ k₂ p₁ p₂ l) {q : ℕ}
    (hq : q ≠ p₁ ∧ q ≠ p₂ ∧ q ≠ P) :
    q ∈ ((NormStep.merge key k₁ k₂ n₁ n₂ P).applyItems l).map RItem.node ↔ q ∈ l.map RItem.node := by
  obtain ⟨segs, rfl, hsegs⟩ := hl
  have happ : (NormStep.merge key k₁ k₂ n₁ n₂ P).applyItems segs.flatten =
      (segs.map (NormStep.merge key k₁ k₂ n₁ n₂ P).applyItems).flatten := by
    simp only [NormStep.applyItems]; rw [List.filterMap_flatten]; rfl
  rw [happ]
  simp only [List.mem_map, List.mem_flatten]
  constructor
  · rintro ⟨it, ⟨_, ⟨g, hg, rfl⟩, hit⟩, rfl⟩
    rcases hsegs g hg with hfree | rfl | rfl
    · rw [applyItems_merge_free hfree] at hit
      exact ⟨it, ⟨g, hg, hit⟩, rfl⟩
    · simp [NormStep.applyItems] at hit
      have hn : it.node = P := by
        rcases hit with h' | h'
        · first | (rw [h']) | (rw [← h']) | (rw [← h'.2])
        · first | (rw [h']) | (rw [← h']) | (rw [← h'.2])
      exact absurd hn hq.2.2
    · simp [NormStep.applyItems] at hit
      have hn : it.node = P := by
        rcases hit with h' | h'
        · first | (rw [h']) | (rw [← h']) | (rw [← h'.2])
        · first | (rw [h']) | (rw [← h']) | (rw [← h'.2])
      exact absurd hn hq.2.2
  · rintro ⟨it, ⟨g, hg, hit⟩, rfl⟩
    rcases hsegs g hg with hfree | rfl | rfl
    · exact ⟨it, ⟨_, ⟨g, hg, rfl⟩, by rw [applyItems_merge_free hfree]; exact hit⟩, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl
      · exact absurd rfl hq.1
      · exact absurd rfl hq.2.1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl
      · exact absurd rfl hq.2.1
      · exact absurd rfl hq.1

section Assembly

variable {Cat K} {r r' : Record} {key k₁ k₂ n₁ n₂ p₁ p₂ P D : ℕ}
  (h : Record.MergeItems Cat K r r' key k₁ k₂ n₁ n₂ p₁ p₂ P D)
include h

theorem Record.MergeItems.new_of {q : ℕ} (hq : q < r'.program.length)
    (ho : ¬ (q < r.program.length ∧ q ≠ P ∧ q ≠ D)) : q = P ∨ q = D := by
  rw [h.program] at hq
  by_contra hn
  push Not at hn
  exact ho ⟨hq, hn.1, hn.2⟩

/-- The only occurrences of a new node in `r'` are at the two sides of `key`. -/
theorem Record.MergeItems.new_sideOcc {q κ c : ℕ} (hnew : q = P ∨ q = D) {kd : ℕ × Bool}
    (hs : Record.SideOcc Cat r' q κ c kd) : κ = key ∧ c < 2 ∧ kd ∈ portOccs (Cat.plusProgram r.program)
      (Cat.flatAddr r.program q) (Cat.flatAddr r.program P, Record.sideDual r' key c) := by
  by_cases e₀ : κ = key
  · subst e₀; exact ⟨rfl, h.sideOcc_key.mp hs⟩
  by_cases e₁ : κ = k₁
  · exact absurd hs (h.not_sideOcc'_k (.inl e₁))
  by_cases e₂ : κ = k₂
  · exact absurd hs (h.not_sideOcc'_k (.inr e₂))
  exfalso
  have hs' := (h.sideOcc_other e₀ e₁ e₂).mp hs
  exact (h.newAbsent q hnew).2 (.side κ c kd.1 kd.2) hs'

theorem Record.MergeItems.join_key {a b : ℕ}
    (hab : a + b + 1 = Record.itemLen Cat r p₁ + Record.itemLen Cat r p₂) :
    Record.WJoin Cat K r' (.side key 0 a) (.side key 1 b) := by
  unfold Record.WJoin
  exact ⟨rfl, .inl ⟨P, (h.cross_key P).mpr rfl, rfl, rfl, by rw [h.lenP']; omega, by rw [h.lenP']; omega⟩⟩

theorem Record.MergeItems.newRibbons (q : ℕ) (hq : q < r'.program.length)
    (ho : ¬ (q < r.program.length ∧ q ≠ P ∧ q ≠ D)) (p : ℕ) (x y : WPos)
    (hx : Record.WOcc Cat K r' q p x) (hy : Record.WOcc Cat K r' q p y) : Record.WLinked Cat K r' x y := by
  have hnew := h.new_of hq ho
  obtain ⟨kd₀, kd₁, h0, h1, hsum⟩ := h.newKey q hnew
  have shape : ∀ z, Record.WOcc Cat K r' q p z →
      p < Record.itemLen Cat r q ∧ (z = .side key 0 (occPos (Record.itemLen Cat r q) kd₀ p) ∨
        z = .side key 1 (occPos (Record.itemLen Cat r q) kd₁ p)) := by
    intro z hz
    cases z with
    | content f w => exact absurd ((h.content_occ q p f w).mp hz) ((h.newAbsent q hnew).1 p _)
    | side κ c k =>
      rw [wOcc_side_iff, h.itemLen] at hz
      obtain ⟨hp, kd, hs, rfl⟩ := hz
      obtain ⟨rfl, hc, hm⟩ := h.new_sideOcc hnew hs
      refine ⟨hp, ?_⟩
      have hc' : c = 0 ∨ c = 1 := by omega
      rcases hc' with rfl | rfl
      · rw [(h0 kd).mp hm]; exact .inl rfl
      · rw [(h1 kd).mp hm]; exact .inr rfl
  obtain ⟨hp, hx'⟩ := shape x hx
  obtain ⟨-, hy'⟩ := shape y hy
  have hj := h.join_key (hsum p hp)
  rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
  · exact Relation.EqvGen.refl _
  · exact Relation.EqvGen.rel _ _ hj
  · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hj)
  · exact Relation.EqvGen.refl _

theorem Record.MergeItems.newChains (q : ℕ) (hq : q < r'.program.length)
    (ho : ¬ (q < r.program.length ∧ q ≠ P ∧ q ≠ D)) (B B' : WBlock)
    (hB : Record.WBlockAt Cat K r' q B) (hB' : Record.WBlockAt Cat K r' q B') : Record.WChainLinked Cat K r' q B B' := by
  have hnew := h.new_of hq ho
  obtain ⟨kd₀, kd₁, h0, h1, hsum⟩ := h.newKey q hnew
  have shape : ∀ X, Record.WBlockAt Cat K r' q X →
      X = .side key 0 kd₀.1 kd₀.2 ∨ X = .side key 1 kd₁.1 kd₁.2 := by
    intro X hX
    cases X with
    | content f Y => exact absurd ((h.content_block q f Y).mp hX) ((h.newAbsent q hnew).2 _)
    | side κ c off rev =>
      rw [wBlockAt_side_iff] at hX
      obtain ⟨e, hc, hm⟩ := h.new_sideOcc hnew hX
      have hc' : c = 0 ∨ c = 1 := by omega
      rcases hc' with rfl | rfl
      · left; rw [e, ← (h0 _).mp hm]
      · right; rw [e, ← (h1 _).mp hm]
  have hb₀ : Record.WBlockAt Cat K r' q (.side key 0 kd₀.1 kd₀.2) :=
    (wBlockAt_side_iff Cat K r' q key 0 kd₀.1 kd₀.2).mpr (h.sideOcc_key.mpr ⟨by omega, (h0 _).mpr rfl⟩)
  have hb₁ : Record.WBlockAt Cat K r' q (.side key 1 kd₁.1 kd₁.2) :=
    (wBlockAt_side_iff Cat K r' q key 1 kd₁.1 kd₁.2).mpr (h.sideOcc_key.mpr ⟨by omega, (h1 _).mpr rfl⟩)
  have hst : Record.WChainLinked Cat K r' q (.side key 0 kd₀.1 kd₀.2) (.side key 1 kd₁.1 kd₁.2) := by
    refine Relation.EqvGen.rel _ _ ⟨hb₀, hb₁, ?_⟩
    intro p hp
    rw [h.itemLen] at hp
    rw [wLetter_side, wLetter_side, h.itemLen]
    exact h.join_key (hsum p hp)
  rcases shape B hB with rfl | rfl <;> rcases shape B' hB' with rfl | rfl
  · exact Relation.EqvGen.refl _
  · exact hst
  · exact Relation.EqvGen.symm _ _ hst
  · exact Relation.EqvGen.refl _

theorem Record.MergeItems.newLeaf (q : ℕ) (ho : ¬ (q < r.program.length ∧ q ≠ P ∧ q ≠ D)) :
    ¬ ∃ c o, r'.program.getD q .empty = .letter c o := by
  rintro ⟨c, o, e⟩
  rw [h.program] at e
  by_cases hq : q < r.program.length
  · have hnew : q = P ∨ q = D := by
      by_contra hn; push Not at hn; exact ho ⟨hq, hn.1, hn.2⟩
    obtain ⟨a, b, eP⟩ := h.nodeP
    rcases hnew with rfl | rfl
    · rw [eP] at e; cases e
    · rcases h.nodeD with eD | ⟨a', eD⟩
      · rw [eD, eP] at e; cases e
      · rw [eD] at e; cases e
  · rw [List.getD_eq_default _ _ (by omega)] at e; cases e

theorem Record.MergeItems.nodes_iff {q : ℕ} (hq₁ : q ≠ p₁) (hq₂ : q ≠ p₂) (hqP : q ≠ P) :
    q ∈ Record.itemNodes r' ↔ q ∈ Record.itemNodes r := by
  have hnodes : q ∈ r'.allItems.map RItem.node ↔ q ∈ r.allItems.map RItem.node := by
    unfold Record.allItems
    rw [h.faces]
    simp only [List.flatMap_map, List.map_flatMap, List.mem_flatMap, List.map_flatten, List.mem_flatten,
      List.mem_map]
    constructor
    · rintro ⟨F, hF, _, ⟨its', ⟨its, hits, rfl⟩, rfl⟩, hq'⟩
      have := (nodes_merge (h.segs F hF its hits) ⟨hq₁, hq₂, hqP⟩).mp hq'
      exact ⟨F, hF, _, ⟨its, hits, rfl⟩, this⟩
    · rintro ⟨F, hF, _, ⟨its, hits, rfl⟩, hq'⟩
      exact ⟨F, hF, _, ⟨_, ⟨its, hits, rfl⟩, rfl⟩,
        (nodes_merge (n₁ := n₁) (n₂ := n₂) (key := key) (h.segs F hF its hits) ⟨hq₁, hq₂, hqP⟩).mpr hq'⟩
  have hc : (∃ κ, (κ, q) ∈ Record.crossingItems r') ↔ ∃ κ, (κ, q) ∈ Record.crossingItems r := by
    constructor
    · rintro ⟨κ, hκ⟩
      by_cases e₀ : κ = key
      · rw [e₀] at hκ; exact absurd ((h.cross_key q).mp hκ) hqP
      exact ⟨κ, ((h.cross_other e₀ q).mp hκ).1⟩
    · rintro ⟨κ, hκ⟩
      have e₀ := h.cross_key_r q hκ
      by_cases e₁ : κ = k₁
      · rw [e₁] at hκ; exact absurd (h.uniq₁ q hκ) hq₁
      by_cases e₂ : κ = k₂
      · rw [e₂] at hκ; exact absurd (h.uniq₂ q hκ) hq₂
      exact ⟨κ, (h.cross_other e₀ q).mpr ⟨hκ, e₁, e₂⟩⟩
  have hr : (∃ κ d, (κ, q, d) ∈ Record.readoutItems r') ↔ ∃ κ d, (κ, q, d) ∈ Record.readoutItems r := by
    simp only [h.readouts]
  rw [mem_itemNodes, mem_itemNodes, hnodes, hc, hr]

theorem Record.MergeItems.shared (q : ℕ) : Record.SharedLeaf K r' q ↔ Record.SharedLeaf K r q := by
  unfold Record.SharedLeaf
  rw [h.program, portFree_eq h.program h.exprs]
  by_cases hb : ∃ c o, r.program.getD q .empty = .letter c o ∧ (∃ s, K.bank s (c, o)) ∧ Record.PortFree r q
  · have hqP : q ≠ P := by
      rintro rfl
      obtain ⟨c, o, e, -⟩ := hb
      obtain ⟨a, b, eP⟩ := h.nodeP
      rw [eP] at e; cases e
    have hqD : q ≠ D := by
      rintro rfl
      obtain ⟨c, o, e, -⟩ := hb
      rcases h.nodeD with e' | ⟨a, e'⟩
      · exact hqP e'
      · rw [e'] at e; cases e
    have hP' : P ∈ Record.itemNodes r' := mem_itemNodes.mpr (.inr (.inl ⟨key, (h.crossings _).mpr (.inl rfl)⟩))
    have h₁ : p₁ ∈ Record.itemNodes r := mem_itemNodes.mpr (.inr (.inl ⟨k₁, h.cross₁⟩))
    have h₂ : p₂ ∈ Record.itemNodes r := mem_itemNodes.mpr (.inr (.inl ⟨k₂, h.cross₂⟩))
    have hR := h.reachP q hqP hqD
    refine and_congr Iff.rfl ⟨fun H p hp hrq => ?_, fun H p hp hrq => ?_⟩
    · by_cases e₁ : p = p₁
      · rw [e₁] at hrq; exact H P hP' (hR.mpr (.inl hrq))
      by_cases e₂ : p = p₂
      · rw [e₂] at hrq; exact H P hP' (hR.mpr (.inr hrq))
      by_cases eP : p = P
      · rw [eP] at hrq; exact H P hP' hrq
      exact H p ((h.nodes_iff e₁ e₂ eP).mpr hp) hrq
    · by_cases eP : p = P
      · rw [eP] at hrq
        rcases hR.mp hrq with h' | h'
        · exact H _ h₁ h'
        · exact H _ h₂ h'
      by_cases e₁ : p = p₁
      · rw [e₁] at hrq; exact H _ h₁ hrq
      by_cases e₂ : p = p₂
      · rw [e₂] at hrq; exact H _ h₂ hrq
      exact H p ((h.nodes_iff e₁ e₂ eP).mp hp) hrq
  · constructor
    · rintro ⟨hb', -⟩; exact absurd hb' hb
    · rintro ⟨hb', -⟩; exact absurd hb' hb

theorem Record.MergeItems.sideAux (κ k : ℕ) : Record.WSideAux Cat r' κ k ↔ Record.WSideAux Cat r κ k := by
  simp only [Record.WSideAux, h.readouts, h.itemLen, h.readoutPairs, h.program]

theorem Record.MergeItems.sideStart (κ k : ℕ) : Record.WSideStart Cat r' κ k ↔ Record.WSideStart Cat r κ k := by
  simp only [Record.WSideStart, h.readouts, h.itemLen, h.readoutPairs, h.program]

/-- **Merging two crossings renames the letters of the items.** -/
theorem runIso_merge : Record.RunIso Cat K r r'
    (mergeW key k₁ k₂ (Record.itemLen Cat r p₁) (Record.itemLen Cat r p₂))
    (fun q => Record.mergeBackB Cat r q key k₁ k₂ (Record.itemLen Cat r p₁) (Record.itemLen Cat r p₂))
    (fun _ => mergeFwdB key k₁ k₂ (Record.itemLen Cat r p₁) (Record.itemLen Cat r p₂))
    (fun q => q < r.program.length ∧ q ≠ P ∧ q ≠ D) where
  same := h.same
  inv := mergeW_inv h.ne₁ h.ne₂ h.ne₁₂
  content _ _ := rfl
  letter := h.letter_back
  join a b hab := Relation.EqvGen.rel _ _ (h.join_fwd a b hab)
  join' a b hab := Relation.EqvGen.rel _ _ (h.join_back a b hab)
  wend x hx := (h.end_iff x).mpr hx
  wend' x hx := by
    rw [← h.end_iff, mergeW_inv h.ne₁ h.ne₂ h.ne₁₂]; exact hx
  occ q ho p x hx := h.occ_fwd ho.1 ho.2.1 ho.2.2 p x hx
  occ' q ho p x hx := h.occ_back ho.1 ho.2.1 ho.2.2 p x hx
  shared := h.shared
  sideAux κ k ha := ⟨κ, k, mergeW_side_eq h.mergeT_read, (h.sideAux κ k).mp ha⟩
  sideStart κ k ha := ⟨κ, k, mergeW_side_eq h.mergeT_read, (h.sideStart κ k).mpr ha⟩
  sideStart' κ k ha := ⟨κ, k, mergeW_side_eq h.mergeT_read, (h.sideStart κ k).mp ha⟩
  block' q ho B hB := (h.block_back ho.1 ho.2.1 ho.2.2 hB).1
  step q ho := h.step ho.1 ho.2.1 ho.2.2
  backFwd q ho B hB := by
    rw [(h.block_back ho.1 ho.2.1 ho.2.2 hB).2]; exact Relation.EqvGen.refl _
  newLeaf := h.newLeaf
  newRibbons := h.newRibbons
  newChains := h.newChains

end Assembly

/-- **Merging two crossings keeps the runs of the diagram.** -/
theorem plusRunInvW_merge {r r' : Record} {key k₁ k₂ n₁ n₂ p₁ p₂ P D : ℕ}
    (h : Record.MergeItems Cat K r r' key k₁ k₂ n₁ n₂ p₁ p₂ P D) (hr : PlusRunInvW Cat K r) : PlusRunInvW Cat K r' :=
  plusRunInvW_of_runIso (runIso_merge h) hr

/-- **Merging two crossings keeps the invariant of the expansion.** -/
theorem plusInv_merge {r r' : Record} {key k₁ k₂ n₁ n₂ p₁ p₂ P D : ℕ}
    (h : Record.MergeItems Cat K r r' key k₁ k₂ n₁ n₂ p₁ p₂ P D) (hr : PlusInv Cat K r) : PlusInv Cat K r' :=
  plusInv_of_runIso (runIso_merge h) hr

end SymPlGH.Paper.Section14Record
