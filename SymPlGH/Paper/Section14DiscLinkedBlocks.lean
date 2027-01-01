module

public import SymPlGH.Paper.Section14DiscLinkedRot
public import SymPlGH.Paper.Section14DiscLinkedBalance

/-!
# The blocks of the discs and their balance (Section 14.10, Lemma 14.55)

An expression of identities, cups, caps, crossings of colour letters and blocks with their starts (`StartBlocks`) is an
expression of blocks (`BlocksOf`) whose crossings are crossings of colour letters (`startBlocks_blocksOf`,
`startBlocks_colTablesAt`). For the bit of a letter `x₀` linked to no letter of a reader of a variable, a block
`Cat.wrapOcc` with its starts has imbalance minus the number of its marked legs: a marked source leg is read forwards
and a marked target leg as its dual, both of weight `-1` in the imbalance. So its imbalance is at most `0`, and when it
is `0` no leg of the block is marked (`wrapOcc_bound`). The blocks have their colour facts (`wrapOcc_slotsOK`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **A block with its starts**: a local tensor with its legs, the legs having their starts. -/
def StartBlock (c : CExpr P.R.signature) : Prop :=
  ∃ (lg : ℕ → Letter → CExpr P.R.signature) (k : Fin P.R.signature.coupons) (u v : Word),
    BlockLegsOK Cat ws lg u v ∧ c = Cat.wrapOcc ws lg k u v

theorem startBlocks_blocksOf {c : CExpr P.R.signature} (h : StartBlocks Cat ws c) :
    BlocksOf (StartBlock Cat ws) c := by
  induction h with
  | identity p => exact .identity p
  | cup p => exact .cup p
  | cap p => exact .cap p
  | cross s c p _ => exact .table _ _ _
  | block lg k u v h => exact .block ⟨lg, k, u, v, h, rfl⟩
  | comp _ _ ihf ihg => exact .comp ihf ihg
  | tensor _ _ ihf ihg => exact .tensor ihf ihg

theorem wrapOcc_colTablesAt {lg : ℕ → Letter → CExpr P.R.signature} (hl : LegForm Cat ws lg)
    (k : Fin P.R.signature.coupons) (u v : Word) (o : ℕ) : ColTablesAt Cat ws (Cat.wrapOcc ws lg k u v) o := by
  have hleg : ∀ (w : Word) (off o : ℕ), ColTablesAt Cat ws (Cat.readsAt ws lg off w) o := by
    intro w
    induction w with
    | nil =>
        intro off o
        exact colTablesAt_leaf (fun _ _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h) o
    | cons a w ih =>
        intro off o
        refine colTablesAt_tensor ?_ (ih _ _)
        rcases hl off a with h | h | h <;> rw [h] <;>
          exact colTablesAt_leaf (fun _ _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h) _
  exact colTablesAt_comp (hleg _ _ _) (colTablesAt_comp
    (colTablesAt_leaf (fun _ _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h) _) (hleg _ _ _))

theorem startBlocks_colTablesAt {c : CExpr P.R.signature} (h : StartBlocks Cat ws c) :
    ∀ o, ColTablesAt Cat ws c o := by
  induction h with
  | identity p => exact colTablesAt_leaf (fun _ _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
  | cup p => exact colTablesAt_leaf (fun _ _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
  | cap p => exact colTablesAt_leaf (fun _ _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
  | cross s c p hp => exact colTablesAt_crossProgram s c hp
  | block lg k u v h => exact wrapOcc_colTablesAt Cat ws h.2.1 k u v
  | comp _ _ ihf ihg => exact fun o => colTablesAt_comp (ihf o) (ihg _)
  | tensor _ _ ihf ihg => exact fun o => colTablesAt_tensor (ihf o) (ihg _)

/-! ## The legs of a block -/

section Legs

variable {Cat ws} {lg : ℕ → Letter → CExpr P.R.signature}

/-- **The letters of a leg** are at its leaf, with the letter of the datum of the letter of the leg. -/
theorem LegForm.letter (hl : LegForm Cat ws lg) {a : Letter} (ha : a ∈ Cat.letters) (p o' : ℕ) {y : (ℕ × ℕ) × Bool}
    (hy : y ∈ runSrc (Cat.plusProgram ws) (lg p a) o' ∨ y ∈ runTgt (Cat.plusProgram ws) (lg p a) o') :
    y.1.1 = o' ∧ leafLetterF Cat ws (lg p a) y.1.2 = some (P.X.letterOf a) := by
  rcases hl p a with h | h | h <;> rw [h] at hy ⊢
  · rcases hy with hy | hy <;> simp [runSrc, runTgt, lettersAt] at hy <;> subst hy <;> simp [leafLetterF]
  · rcases hy with hy | hy <;> simp [runSrc, runTgt, lettersAt] at hy <;> subst hy <;> simp [leafLetterF]
  · rcases hy with hy | hy <;>
      simp [runSrc, runTgt, lettersAt, portWordAt, Cat.word_leafAddr ws a ha] at hy <;> subst hy <;>
      simp [leafLetterF, portWordAt, Cat.word_leafAddr ws a ha]

/-- **The typing of the legs of a word** reads the letters of the word. -/
theorem typed_readsAt_inv (hl : LegForm Cat ws lg) : ∀ (w : Word), (∀ a ∈ w, a ∈ Cat.letters) → ∀ (off : ℕ)
    {U V : List (Fin P.R.letters)}, CExpr.Typed P.X (Cat.plusProgram ws) (Cat.readsAt ws lg off w) U V →
    U = w.map P.X.letterOf ∧ V = w.map P.X.letterOf
  | [], _, off, U, V, h => by
      obtain ⟨rfl, rfl⟩ := typed_identity_inv h
      simp [portW, portWordAt, PlusCatalogue.word_emptyAddr]
  | a :: w, hw, off, U, V, h => by
      have ha := hw a (by simp)
      obtain ⟨U₁, U₂, V₁, V₂, rfl, rfl, h1, h2⟩ := typed_tensor_inv h
      obtain ⟨rfl, rfl⟩ := typed_readsAt_inv hl w (fun b hb => hw b (by simp [hb])) (off + 1) h2
      have : U₁ = [P.X.letterOf a] ∧ V₁ = [P.X.letterOf a] := by
        rcases hl off a with e | e | e <;> rw [e] at h1
        · exact typed_read_inv h1
        · exact typed_select_inv h1
        · obtain ⟨rfl, rfl⟩ := typed_identity_inv h1
          simp [portW, portWordAt, Cat.word_leafAddr ws a ha]
      obtain ⟨rfl, rfl⟩ := this
      simp

/-- **The typing of a block** reads the letters of its words. -/
theorem typed_wrapOcc_inv {k : Fin P.R.signature.coupons} {u v : Word} (h : BlockLegsOK Cat ws lg u v)
    {U V : List (Fin P.R.letters)} (ht : CExpr.Typed P.X (Cat.plusProgram ws) (Cat.wrapOcc ws lg k u v) U V) :
    U = u.map P.X.letterOf ∧ V = v.map P.X.letterOf := by
  obtain ⟨M, h1, h2⟩ := typed_comp_inv ht
  obtain ⟨M', -, h3⟩ := typed_comp_inv h2
  exact ⟨(typed_readsAt_inv h.2.1 u h.2.2.1 0 h1).1, (typed_readsAt_inv h.2.1 v h.2.2.2 _ h3).2⟩

/-- A source letter of a block is the letter of a leg of the source. -/
theorem wrapOcc_src_leaf {k : Fin P.R.signature.coupons} {u v : Word} (h : BlockLegsOK Cat ws lg u v) (o : ℕ) {p : ℕ}
    {y : (ℕ × ℕ) × Bool} (hy : (runSrc (Cat.plusProgram ws) (Cat.wrapOcc ws lg k u v) o)[p]? = some y) :
    ∃ a, u[p]? = some a ∧ (y.1.1, lg p a) ∈ leavesFrom (Cat.wrapOcc ws lg k u v) o ∧
      leafLetterF Cat ws (lg p a) y.1.2 = some (P.X.letterOf a) := by
  obtain ⟨a, ha, hleaf, hya⟩ := readsAt_src Cat ws lg (h.2.1.leafCount) u
    (fun b hb o o' => LegForm.src_length Cat ws h.2.1 (h.2.2.1 b hb) o o') 0 o p (by simpa [PlusCatalogue.wrapOcc, runSrc] using hy)
  have hal := h.2.2.1 a (List.mem_of_getElem? ha)
  obtain ⟨e1, e2⟩ := h.2.1.letter hal (0 + p) (o + p) (Or.inl hya)
  refine ⟨a, ha, ?_, by simpa using e2⟩
  rw [e1]; simp only [Nat.zero_add] at hleaf
  simp [PlusCatalogue.wrapOcc, leavesFrom, hleaf]

/-- A target letter of a block is the letter of a leg of the target. -/
theorem wrapOcc_tgt_leaf {k : Fin P.R.signature.coupons} {u v : Word} (h : BlockLegsOK Cat ws lg u v) (o : ℕ) {p : ℕ}
    {y : (ℕ × ℕ) × Bool} (hy : (runTgt (Cat.plusProgram ws) (Cat.wrapOcc ws lg k u v) o)[p]? = some y) :
    ∃ a, v[p]? = some a ∧ (y.1.1, lg (u.length + p) a) ∈ leavesFrom (Cat.wrapOcc ws lg k u v) o ∧
      leafLetterF Cat ws (lg (u.length + p) a) y.1.2 = some (P.X.letterOf a) := by
  obtain ⟨a, ha, hleaf, hya⟩ := readsAt_tgt Cat ws lg (h.2.1.leafCount) v
    (fun b hb o o' => LegForm.tgt_length Cat ws h.2.1 (h.2.2.2 b hb) o o') u.length _ p
    (by simpa [PlusCatalogue.wrapOcc, runTgt] using hy)
  have hal := h.2.2.2 a (List.mem_of_getElem? ha)
  obtain ⟨e1, e2⟩ := h.2.1.letter hal _ _ (Or.inr hya)
  refine ⟨a, ha, ?_, e2⟩
  rw [e1]
  simp only [PlusCatalogue.wrapOcc, leavesFrom, List.mem_append]
  exact Or.inr (Or.inr hleaf)

end Legs

/-! ## The sums of the marked letters of one sign -/

section Signs

variable {n : ℕ} (C : ℕ × ℕ → Prop) (wt : Fin n → ℤ)

theorem slotSum_nonpos : ∀ (L : List ((ℕ × ℕ) × Bool)) (W : List (Fin n)),
    (∀ (k : ℕ) (y : (ℕ × ℕ) × Bool) (w : Fin n), L[k]? = some y → W[k]? = some w → C y.1 → wt w = -1) →
    slotSum C wt L W ≤ 0 ∧ (slotSum C wt L W = 0 → ∀ (k : ℕ) (y : (ℕ × ℕ) × Bool), L[k]? = some y → k < W.length → ¬ C y.1)
  | [], W, _ => by simp
  | x :: L, [], _ => by simp
  | x :: L, w :: W, h => by
      obtain ⟨h1, h2⟩ := slotSum_nonpos L W (fun k y w' hy hw hc => h (k + 1) y w' (by simpa using hy) (by simpa using hw) hc)
      rw [slotSum_cons]
      by_cases hc : C x.1
      · have := h 0 x w rfl rfl hc
        rw [if_pos hc, this]
        refine ⟨by omega, fun h0 => by omega⟩
      · rw [if_neg hc]
        refine ⟨by omega, fun h0 k y hy hk => ?_⟩
        rcases k with _ | k
        · simp at hy; subst hy; exact hc
        · exact h2 (by omega) k y (by simpa using hy) (by simpa using hk)

theorem slotSum_nonneg : ∀ (L : List ((ℕ × ℕ) × Bool)) (W : List (Fin n)),
    (∀ (k : ℕ) (y : (ℕ × ℕ) × Bool) (w : Fin n), L[k]? = some y → W[k]? = some w → C y.1 → wt w = 1) →
    0 ≤ slotSum C wt L W ∧ (slotSum C wt L W = 0 → ∀ (k : ℕ) (y : (ℕ × ℕ) × Bool), L[k]? = some y → k < W.length → ¬ C y.1)
  | [], W, _ => by simp
  | x :: L, [], _ => by simp
  | x :: L, w :: W, h => by
      obtain ⟨h1, h2⟩ := slotSum_nonneg L W (fun k y w' hy hw hc => h (k + 1) y w' (by simpa using hy) (by simpa using hw) hc)
      rw [slotSum_cons]
      by_cases hc : C x.1
      · have := h 0 x w rfl rfl hc
        rw [if_pos hc, this]
        refine ⟨by omega, fun h0 => by omega⟩
      · rw [if_neg hc]
        refine ⟨by omega, fun h0 k y hy hk => ?_⟩
        rcases k with _ | k
        · simp at hy; subst hy; exact hc
        · exact h2 (by omega) k y (by simpa using hy) (by simpa using hk)

end Signs

/-! ## The balance of a block -/

section Bound

variable {Cat} {r : Record}

/-- **No leg of a block is marked**: no letter read at its source or at its target has the bit of `x₀`. -/
def BlockClear (D : CExpr P.R.signature) (x₀ : ℕ × ℕ) (c : CExpr P.R.signature) (o : ℕ) : Prop :=
  (∀ y ∈ runSrc (Cat.plusProgram r.program) c o, ¬ Bit Cat r.program D x₀ y.1) ∧
    ∀ y ∈ runTgt (Cat.plusProgram r.program) c o, ¬ Bit Cat r.program D x₀ y.1

/-- A letter with the bit is off the colour wires: the letter of its leaf is no colour letter. -/
theorem bit_not_colour (hinj : Cat.LettersApart) {D : CExpr P.R.signature} {x₀ : ℕ × ℕ} {y : ℕ × ℕ}
    {e : CExpr P.R.signature} {a : Letter} (ha : a ∈ Cat.letters) (he : (y.1, e) ∈ leavesFrom D 0)
    (hl : leafLetterF Cat r.program e y.2 = some (P.X.letterOf a)) (hb : Bit Cat r.program D x₀ y) :
    Cat.isColour a = false := by
  by_contra hc
  simp only [Bool.not_eq_false] at hc
  apply hb.2
  unfold ColourTurnC
  have := colAt_of_mem (Cat := Cat) (ws := r.program) (leavesFrom_nodup D 0) he y.2
  simp only at this
  rw [this, hl]
  simp [colF, colourW_letter hinj ha, hc]

/-- The bit passes from the source of a reader to its target. -/
theorem bit_read {D : CExpr P.R.signature} {x₀ : ℕ × ℕ} {o' : ℕ} {a : Fin P.R.letters}
    (hl : (o', CExpr.read a) ∈ leavesFrom D 0) (hb : Bit Cat r.program D x₀ (o', 0)) :
    Bit Cat r.program D x₀ (o', 1) := by
  have hj : StepJoins (Cat.plusProgram r.program) (plusPasses (Cat.plusProgram r.program)) D (.read o') (o', 1) (o', 0) :=
    ⟨⟨a, Or.inl hl⟩, rfl, rfl⟩
  refine ⟨.trans _ _ _ hb.1 (.symm _ _ (.rel _ _ ⟨_, hj⟩)), fun hc => hb.2 ?_⟩
  unfold ColourTurnC at hc ⊢
  have h0 := colAt_of_mem (Cat := Cat) (ws := r.program) (leavesFrom_nodup D 0) hl 0
  have h1 := colAt_of_mem (Cat := Cat) (ws := r.program) (leavesFrom_nodup D 0) hl 1
  simp only at h0 h1
  rw [h0]; rw [h1] at hc
  simpa [leafLetterF] using hc

/-- **The balance of a block with its starts** (Lemma 14.55): for the bit of a letter `x₀` linked to no letter
of a reader of a variable, the imbalance of a block is at most `0`, and when it is `0` no leg of the block is marked. -/
theorem wrapOcc_bound (hinj : Cat.LettersApart) {D : CExpr P.R.signature} (x₀ : ℕ × ℕ)
    (hx₀ : ∀ y v, (y, v) ∈ varLetters D 0 0 → ¬ StepLinked (Cat.plusProgram r.program) D x₀ y)
    (c : CExpr P.R.signature) (o : ℕ) (U V : List (Fin P.R.letters)) (hB : StartBlock Cat r.program c)
    (hs : SitsAt Cat r.program D c o) (ht : CExpr.Typed P.X (Cat.plusProgram r.program) c U V) :
    imb (Bit Cat r.program D x₀) (orientW Cat) (Cat.plusProgram r.program) c o U V ≤ 0 ∧
      (imb (Bit Cat r.program D x₀) (orientW Cat) (Cat.plusProgram r.program) c o U V = 0 →
        BlockClear (Cat := Cat) (r := r) D x₀ c o) := by
  obtain ⟨lg, k, u, v, h, rfl⟩ := hB
  have hlen := typed_lengths _ o ht
  obtain ⟨rfl, rfl⟩ := typed_wrapOcc_inv h ht
  have hsub := hs.2.1
  have hR : ∀ o' a, (o', CExpr.read a) ∈ leavesFrom D 0 → Bit Cat r.program D x₀ (o', 0) →
      Bit Cat r.program D x₀ (o', 1) := fun o' a hl hb => bit_read hl hb
  have hvar : ∀ y v, (y, v) ∈ varLetters D 0 0 → ¬ Bit Cat r.program D x₀ y := fun y v hy hb => hx₀ y v hy hb.1
  have hT := slotSum_nonpos (Bit Cat r.program D x₀) (orientW Cat) (runTgt (Cat.plusProgram r.program)
      (Cat.wrapOcc r.program lg k u v) o) (v.map P.X.letterOf) (fun p y w hy hw hb => by
    obtain ⟨a, ha, hleaf, hlet⟩ := wrapOcc_tgt_leaf h o hy
    have hal := h.2.2.2 a (List.mem_of_getElem? ha)
    rw [List.getElem?_map, ha] at hw
    cases hw
    have hc := bit_not_colour hinj hal (hsub _ hleaf) hlet hb
    have hd := wrapOcc_exterior_tgt Cat r.program D (Bit Cat r.program D x₀) hvar lg h.2.1.leafCount k u v o hsub
      (fun b hb o o' => LegForm.tgt_length Cat r.program h.2.1 (h.2.2.2 b hb) o o') h.1.2 ha hy hb
    rw [orientW_letter hinj hal]
    simp [hc] at hd; simp [hd])
  have hS := slotSum_nonneg (Bit Cat r.program D x₀) (orientW Cat) (runSrc (Cat.plusProgram r.program)
      (Cat.wrapOcc r.program lg k u v) o) (u.map P.X.letterOf) (fun p y w hy hw hb => by
    obtain ⟨a, ha, hleaf, hlet⟩ := wrapOcc_src_leaf h o hy
    have hal := h.2.2.1 a (List.mem_of_getElem? ha)
    rw [List.getElem?_map, ha] at hw
    cases hw
    have hc := bit_not_colour hinj hal (hsub _ hleaf) hlet hb
    have hd := wrapOcc_exterior_src Cat r.program D (Bit Cat r.program D x₀) hR hvar lg h.2.1.leafCount k u v o hsub
      (fun b hb o o' => LegForm.src_length Cat r.program h.2.1 (h.2.2.1 b hb) o o') h.1.1 ha hy hb
    rw [orientW_letter hinj hal]
    simp [hc] at hd; simp [hd])
  unfold imb
  refine ⟨by omega, fun h0 => ⟨fun y hy => ?_, fun y hy => ?_⟩⟩
  · obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hy
    exact hS.2 (by omega) p _ (List.getElem?_eq_getElem hp) (by omega)
  · obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hy
    exact hT.2 (by omega) p _ (List.getElem?_eq_getElem hp) (by omega)

end Bound

/-! ## The colour facts of a block -/

section Slots

variable {Cat} {r : Record} (hinj : Cat.LettersApart) (hl : Cat.WordsListed r.program)
  {L : List (ℕ × CExpr P.R.signature)} (hnd : (L.map Prod.fst).Nodup)

include hnd in
/-- **The colour facts of a selection of one letter.** -/
theorem slots_select1 (a : Fin P.R.letters) (o : ℕ) (hc : (o, CExpr.select [a]) ∈ L) :
    SlotsOK Cat r.program L (.select [a]) o [a] [a] := by
  have hcol : ∀ j, j < 2 → colAt Cat r.program L (o, j) = colF Cat a := fun j hj => by
    rw [colAt_of_mem hnd hc j]
    rcases j with _ | _ | j
    · simp [leafLetterF]
    · simp [leafLetterF]
    · omega
  refine ⟨by simp [runSrc, lettersAt], by simp [runTgt], ?_, ?_, ?_⟩
  · intro k x b h
    rcases k with _ | k
    · simp only [runSrc, lettersAt, List.length_singleton, List.range_one, List.map_cons, List.map_nil,
        List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact ⟨a, rfl, (hcol 0 (by omega)).symm⟩
    · simp [runSrc, lettersAt] at h
  · intro k x b h
    rcases k with _ | k
    · simp only [runTgt, List.length_singleton, List.range_one, List.map_cons, List.map_nil,
        List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact ⟨a, rfl, (hcol 1 (by omega)).symm⟩
    · simp [runTgt] at h
  · intro x y φ h
    obtain ⟨j, hj, rfl, rfl, -⟩ := h
    simp only [List.length_singleton] at hj
    obtain rfl : j = 0 := by omega
    rw [hcol _ (by simp), hcol _ (by simp)]

include hinj hl hnd in
/-- **The colour facts of the legs of a word.** -/
theorem slots_readsAt {lg : ℕ → Letter → CExpr P.R.signature} (hf : LegForm Cat r.program lg) :
    ∀ (w : Word) (off o : ℕ) {U V : List (Fin P.R.letters)}, (∀ a ∈ w, a ∈ Cat.letters) →
    (∀ e ∈ leavesFrom (Cat.readsAt r.program lg off w) o, e ∈ L) →
    CExpr.Typed P.X (Cat.plusProgram r.program) (Cat.readsAt r.program lg off w) U V →
    SlotsOK Cat r.program L (Cat.readsAt r.program lg off w) o U V
  | [], off, o, U, V, _, hsub, hT => by
      simp only [PlusCatalogue.readsAt] at hT hsub ⊢
      obtain ⟨rfl, rfl⟩ := typed_identity_inv hT
      exact slots_identity hinj hl hnd _ o (hsub _ (by simp [leavesFrom]))
  | a :: w, off, o, U, V, hw, hsub, hT => by
      have ha := hw a (List.mem_cons_self ..)
      simp only [PlusCatalogue.readsAt] at hT hsub ⊢
      obtain ⟨U₁, U₂, V₁, V₂, rfl, rfl, T1, T2⟩ := typed_tensor_inv hT
      have hm : (o, lg off a) ∈ L := hsub _ (by
        simp [leavesFrom, leavesFrom_of_leafCount_one (LegForm.leafCount Cat r.program hf off a)])
      have h1 : SlotsOK Cat r.program L (lg off a) o U₁ V₁ := by
        rcases hf off a with e | e | e <;> rw [e] at T1 hm ⊢
        · obtain ⟨rfl, rfl⟩ := typed_read_inv T1; exact slots_read hinj hl hnd _ o hm
        · obtain ⟨rfl, rfl⟩ := typed_select_inv T1; exact slots_select1 hnd _ o hm
        · obtain ⟨rfl, rfl⟩ := typed_identity_inv T1; exact slots_identity hinj hl hnd _ o hm
      exact slotsOK_tensor h1 (slots_readsAt hf w (off + 1) _ (fun b hb => hw b (List.mem_cons_of_mem _ hb))
        (fun e he => hsub e (by simp only [leavesFrom, List.mem_append]; exact Or.inr he)) T2)

include hinj hl hnd in
/-- **The colour facts of a block** with its starts. -/
theorem wrapOcc_slotsOK (c : CExpr P.R.signature) (o : ℕ) (U V : List (Fin P.R.letters)) (hB : StartBlock Cat r.program c)
    (hsub : ∀ e ∈ leavesFrom c o, e ∈ L) (ht : CExpr.Typed P.X (Cat.plusProgram r.program) c U V) :
    SlotsOK Cat r.program L c o U V := by
  obtain ⟨lg, k, u, v, h, rfl⟩ := hB
  obtain ⟨M, h1, h2⟩ := typed_comp_inv ht
  obtain ⟨M', h3, h4⟩ := typed_comp_inv h2
  obtain ⟨rfl, rfl⟩ := typed_occ_inv h3
  simp only [PlusCatalogue.wrapOcc, leavesFrom, List.mem_append] at hsub
  exact slotsOK_comp (slots_readsAt hinj hl hnd h.2.1 u 0 o h.2.2.1 (fun e he => hsub e (Or.inl he)) h1)
    (slotsOK_comp (slots_occ hinj hl hnd k _ (hsub _ (Or.inr (Or.inl (by simp [leavesFrom])))))
      (slots_readsAt hinj hl hnd h.2.1 v _ _ h.2.2.2 (fun e he => hsub e (Or.inr (Or.inr he))) h4))

end Slots

/-! ## No block of a closed expression of blocks is marked -/

/-- **No leg of a block of a closed expression of blocks with their starts is marked** (Lemma 14.55): for a
letter `x₀` linked to no letter of a reader of a variable, every block of the expression has no leg with the bit of
`x₀`. -/
theorem startBlocks_clear {r : Record} (hinj : Cat.LettersApart) (hl : Cat.WordsListed r.program)
    {D : CExpr P.R.signature} (hD : StartBlocks Cat r.program D)
    (hT : CExpr.Typed P.X (Cat.plusProgram r.program) D [] []) (x₀ : ℕ × ℕ)
    (hx₀ : ∀ y v, (y, v) ∈ varLetters D 0 0 → ¬ StepLinked (Cat.plusProgram r.program) D x₀ y) :
    BlocksGoodAt (StartBlock Cat r.program) (BlockClear (Cat := Cat) (r := r) D x₀) D 0 := by
  have hb := startBlocks_blocksOf Cat r.program hD
  have hx := startBlocks_colTablesAt Cat r.program hD
  have hs : SlotsOK Cat r.program (leavesFrom D 0) D 0 [] [] :=
    blocks_slotsOK hinj hl (leavesFrom_nodup D 0)
      (fun c o U V hB hsub ht => wrapOcc_slotsOK hinj hl (leavesFrom_nodup D 0) c o U V hB hsub ht) hb 0
      (fun e he => he) (hx 0) hT
  exact bit_blocks_closed hinj hl _ x₀ hb hT (hx 0) (colour_runJoins hs)
    (fun c o U V hB hsub ht => wrapOcc_bound hinj x₀ hx₀ c o U V hB hsub ht)

end SymPlGH.Paper.Section14Composite
