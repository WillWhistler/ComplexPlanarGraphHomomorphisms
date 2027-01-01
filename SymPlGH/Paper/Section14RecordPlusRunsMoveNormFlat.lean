module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveRenameFlatD

/-!
# The occurrences of a node in a concatenation and in a dual of the program of the expansion

A step of the normal form writes a concatenation of two nodes of the program, or a dual and a concatenation. The
occurrences of a node `q` in the string of a concatenation `l r` are `l r` itself when `q` is that node, those in `l`,
and those in `r` moved on by the letters of `l`; in a dual `j^∨`, the node itself, and those in `j` read reversed.
For the program of the expansion this is a property of the flattening of the catalogue (`PlusCatalogue.FlatCat`): at
the datum the flattened block of a concatenation reads its children under decorations of their own, which add no
occurrence (`flatD_cat`, `flatD_dual`), and the property holds (`plusCatalogue_flatCat`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner

namespace PlusCatalogue

variable {P : PlusData} (Cat : PlusCatalogue P)

/-- **The occurrences of a node in a concatenation and in a dual of the program of the expansion**: for a program
that refers backwards and nodes `i`, `q` of it, the occurrences of `q` in a concatenation `i = l r` are `i` itself
when `q = i`, those in `l`, and those in `r` moved on by the letters of `l`; in a dual `i = j^∨`, `i` itself when
`q = i`, and those in the dual port of `j`; and the flattened nodes keep the order of the nodes. -/
def FlatCat : Prop :=
  ∀ ws : WordProgram, Backward ws → ∀ i < ws.length, ∀ q < ws.length,
    (∀ l r, ws.getD i .empty = .cat l r →
      portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws i, false) =
        (if i = q then [(0, false)] else []) ++
          portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws l, false) ++
          (portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws r, false)).map fun kd =>
            (kd.1 + ((Cat.plusProgram ws).word (Cat.flatAddr ws l)).length, kd.2)) ∧
    (∀ j, ws.getD i .empty = .dual j →
      portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws i, false) =
        (if i = q then [(0, false)] else []) ++
          portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws j, true)) ∧
    (i < q → Cat.flatAddr ws i < Cat.flatAddr ws q)

end PlusCatalogue

/-- **A node has no occurrence in an earlier node.** -/
theorem subOcc_of_lt (ws : WordProgram) {Q : ℕ} : ∀ (f P : ℕ), P < Q → subOcc ws Q f P = []
  | 0, _, _ => rfl
  | f + 1, P, h => by
    simp only [subOcc, show P ≠ Q by omega, if_false, List.nil_append]
    cases hn : ws.getD P .empty with
    | cat a b =>
      simp only []
      by_cases ha : a < P
      · by_cases hb : b < P
        · have e₁ := subOcc_of_lt ws (Q := Q) f a (by omega)
          have e₂ := subOcc_of_lt ws (Q := Q) f b (by omega)
          simp [ha, hb, e₁, e₂]
        · have e₁ := subOcc_of_lt ws (Q := Q) f a (by omega)
          simp [ha, hb, e₁]
      · by_cases hb : b < P
        · have e₂ := subOcc_of_lt ws (Q := Q) f b (by omega)
          simp [ha, hb, e₂]
        · simp [ha, hb]
    | dual a =>
      simp only []
      by_cases ha : a < P
      · have e₁ := subOcc_of_lt ws (Q := Q) f a (by omega)
        simp [ha, e₁]
      · simp [ha]
    | empty => rfl
    | letter c o => rfl

theorem portOccs_of_lt (ws : WordProgram) {Q : ℕ} {p : ℕ × Bool} (h : p.1 < Q) : portOccs ws Q p = [] := by
  unfold portOccs; rw [subOcc_of_lt ws _ _ h]; rfl

/-! ## The blocks of the flattened program -/

section Blocks

variable (wl : ℕ → Word)

theorem blocksLen_append : ∀ xs ys : WordProgram, blocksLen wl (xs ++ ys) = blocksLen wl xs + blocksLen wl ys
  | [], ys => by simp [blocksLen]
  | n :: xs, ys => by simp only [List.cons_append, blocksLen, blocksLen_append xs ys]; omega

theorem split_getD (ws : WordProgram) {i : ℕ} (hi : i < ws.length) :
    ws = ws.take i ++ ws.getD i .empty :: ws.drop (i + 1) := by
  rw [List.getD_eq_getElem _ _ hi, ← List.drop_eq_getElem_cons hi, List.take_append_drop]

/-- The first address of the block of the node `i`. -/
def flatBlockStart (ws : WordProgram) (i : ℕ) : ℕ := 1 + blocksLen wl (ws.take i)

theorem blockStart_mono (ws : WordProgram) {a b : ℕ} (h : a ≤ b) : flatBlockStart wl ws a ≤ flatBlockStart wl ws b := by
  unfold flatBlockStart
  have e : ws.take b = ws.take a ++ (ws.take b).drop a := by
    conv_lhs => rw [← List.take_append_drop a (ws.take b)]
    rw [List.take_take, Nat.min_eq_left h]
  have := congrArg (blocksLen wl) e
  rw [blocksLen_append] at this; omega

theorem blockStart_succ (ws : WordProgram) {i : ℕ} (hi : i < ws.length) :
    flatBlockStart wl ws (i + 1) = flatBlockStart wl ws i + blockLen wl (ws.getD i .empty) := by
  unfold flatBlockStart
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, blocksLen_append,
    List.getD_eq_getElem _ _ hi]
  simp [blocksLen]; omega

theorem flatAddrD_eq (ws : WordProgram) {i : ℕ} (hi : i < ws.length) :
    flatAddrD wl ws i = flatBlockStart wl ws i + blockLen wl (ws.getD i .empty) - 1 := by
  unfold flatAddrD flatBlockStart
  conv_lhs => rw [split_getD ws hi]
  rw [addrsFrom_append, List.getD_append_right _ _ _ _ (by simp [length_addrsFrom])]
  rw [length_addrsFrom, List.length_take, Nat.min_eq_left hi.le, Nat.sub_self]
  simp [addrsFrom]

theorem blockStart_le_addr (ws : WordProgram) {i : ℕ} (hi : i < ws.length) :
    flatBlockStart wl ws i ≤ flatAddrD wl ws i ∧ flatAddrD wl ws i < flatBlockStart wl ws (i + 1) := by
  rw [flatAddrD_eq wl ws hi, blockStart_succ wl ws hi]
  have := blockLen_pos wl (ws.getD i .empty)
  omega

theorem flatAddrD_lt_of_lt (ws : WordProgram) {a b : ℕ} (ha : a < ws.length) (hb : b < ws.length) (h : a < b) :
    flatAddrD wl ws a < flatAddrD wl ws b := by
  have h1 := (blockStart_le_addr wl ws ha).2
  have h2 := (blockStart_le_addr wl ws hb).1
  have h3 := blockStart_mono wl ws (show a + 1 ≤ b by omega)
  omega

theorem flatAddrD_inj (ws : WordProgram) {a b : ℕ} (ha : a < ws.length) (hb : b < ws.length)
    (h : flatAddrD wl ws a = flatAddrD wl ws b) : a = b := by
  rcases Nat.lt_trichotomy a b with hab | hab | hab
  · exact absurd h (Nat.ne_of_lt (flatAddrD_lt_of_lt wl ws ha hb hab))
  · exact hab
  · exact absurd h (Nat.ne_of_gt (flatAddrD_lt_of_lt wl ws hb ha hab))

/-- An address inside the block of `i` before its last one is the address of no node. -/
theorem flatAddrD_ne_inner (ws : WordProgram) {i : ℕ} (hi : i < ws.length) {x : ℕ}
    (hx₁ : flatBlockStart wl ws i ≤ x) (hx₂ : x < flatAddrD wl ws i) {q : ℕ} (hq : q < ws.length) :
    flatAddrD wl ws q ≠ x := by
  intro e
  rcases Nat.lt_trichotomy q i with h | rfl | h
  · have h1 := (blockStart_le_addr wl ws hq).2
    have h3 := blockStart_mono wl ws (show q + 1 ≤ i by omega)
    omega
  · omega
  · have h1 := (blockStart_le_addr wl ws hq).1
    have h2 := (blockStart_le_addr wl ws hi).2
    have h3 := blockStart_mono wl ws (show i + 1 ≤ q by omega)
    omega

theorem length_flatD (ws : WordProgram) : (flatD wl ws).length = 1 + blocksLen wl ws := by
  unfold flatD eraseDecorated; rw [List.length_mapIdx, length_decoFlat]

theorem blockStart_succ_le (ws : WordProgram) {i : ℕ} (hi : i < ws.length) :
    flatBlockStart wl ws (i + 1) ≤ (flatD wl ws).length := by
  rw [length_flatD]
  unfold flatBlockStart
  have e : ws = ws.take (i + 1) ++ ws.drop (i + 1) := (List.take_append_drop _ _).symm
  conv_rhs => rw [e]
  rw [blocksLen_append]; omega

/-- **The nodes of the block of `i`** in the flattened program, without their decorations. -/
theorem flatD_getD_block (ws : WordProgram) {i : ℕ} (hi : i < ws.length) {k : ℕ}
    (hk : k < blockLen wl (ws.getD i .empty)) :
    (flatD wl ws).getD (flatBlockStart wl ws i + k) .empty =
      ((blockD wl (fun _ _ => (0, 0)) (addrsFrom wl 1 ws) (flatBlockStart wl ws i) i (ws.getD i .empty)).getD k
        .empty).eraseAt (flatBlockStart wl ws i + k) := by
  have hlen := blockStart_succ_le wl ws hi
  rw [blockStart_succ wl ws hi] at hlen
  unfold flatD eraseDecorated
  rw [List.getD_eq_getElem?_getD, List.getElem?_mapIdx]
  have hd : decoFlat wl (fun _ _ => (0, 0)) ws = (.empty :: blocksFrom wl (fun _ _ => (0, 0)) (addrsFrom wl 1 ws) 1 0
      (ws.take i)) ++ (blockD wl (fun _ _ => (0, 0)) (addrsFrom wl 1 ws) (flatBlockStart wl ws i) i (ws.getD i .empty) ++
        blocksFrom wl (fun _ _ => (0, 0)) (addrsFrom wl 1 ws) (flatBlockStart wl ws i + blockLen wl (ws.getD i .empty))
          (i + 1) (ws.drop (i + 1))) := by
    unfold decoFlat
    rw [show blocksFrom wl (fun _ _ => (0, 0)) (addrsFrom wl 1 ws) 1 0 ws =
      blocksFrom wl (fun _ _ => (0, 0)) (addrsFrom wl 1 ws) 1 0 (ws.take i ++ ws.getD i .empty :: ws.drop (i + 1))
      from congrArg _ (split_getD ws hi)]
    rw [blocksFrom_append]
    simp only [blocksFrom, List.length_take, Nat.min_eq_left hi.le, Nat.zero_add, List.cons_append, flatBlockStart]
  rw [hd]
  generalize ws.getD i .empty = n at hk ⊢
  have l1 : (DecoNode.empty :: blocksFrom wl (fun _ _ => (0, 0)) (addrsFrom wl 1 ws) 1 0 (ws.take i)).length =
      flatBlockStart wl ws i := by
    simp only [List.length_cons, length_blocksFrom, flatBlockStart]; omega
  rw [List.getElem?_append_right (by rw [l1]; omega), l1, Nat.add_sub_cancel_left,
    List.getElem?_append_left (by rw [length_blockD]; exact hk),
    List.getElem?_eq_getElem (by rw [length_blockD]; exact hk), Option.map_some, Option.getD_some,
    List.getD_eq_getElem _ _ (by rw [length_blockD]; exact hk)]

/-- **The flattened block of a concatenation**: its children under their decorations, each a concatenation of the
child with itself, and their concatenation; no node has an address inside it. -/
theorem flatD_cat (ws : WordProgram) (hb : Backward ws) {i : ℕ} (hi : i < ws.length) {l r : ℕ}
    (hn : ws.getD i .empty = .cat l r) :
    ∃ s, flatAddrD wl ws i = s + 2 ∧ s + 2 < (flatD wl ws).length ∧
      (flatD wl ws).getD (s + 2) .empty = .cat s (s + 1) ∧
      (flatD wl ws).getD s .empty = .cat (flatAddrD wl ws l) s ∧
      (flatD wl ws).getD (s + 1) .empty = .cat (flatAddrD wl ws r) (s + 1) ∧
      flatAddrD wl ws l < s ∧ flatAddrD wl ws r < s ∧
      ∀ q < ws.length, flatAddrD wl ws q ≠ s ∧ flatAddrD wl ws q ≠ s + 1 := by
  have hbl : blockLen wl (ws.getD i .empty) = 3 := by rw [hn]; rfl
  have haddr := flatAddrD_eq wl ws hi
  rw [hbl] at haddr
  have hlen := blockStart_succ_le wl ws hi
  rw [blockStart_succ wl ws hi, hbl] at hlen
  have hlr : l < i ∧ r < i := by
    have := hb i hi
    rw [List.getD_eq_getElem _ _ hi] at hn
    rw [hn] at this
    exact this
  set s := flatBlockStart wl ws i with hs
  have g : ∀ k (hk : k < 3), (flatD wl ws).getD (s + k) .empty =
      ((blockD wl (fun _ _ => (0, 0)) (addrsFrom wl 1 ws) s i (ws.getD i .empty)).getD k .empty).eraseAt (s + k) :=
    fun k hk => flatD_getD_block wl ws hi (by rw [hbl]; exact hk)
  have hl : flatAddrD wl ws l < s := by
    have h1 := (blockStart_le_addr wl ws (show l < ws.length by omega)).2
    have h3 := blockStart_mono wl ws (show l + 1 ≤ i by omega)
    omega
  have hr : flatAddrD wl ws r < s := by
    have h1 := (blockStart_le_addr wl ws (show r < ws.length by omega)).2
    have h3 := blockStart_mono wl ws (show r + 1 ≤ i by omega)
    omega
  refine ⟨s, by omega, by omega, ?_, ?_, ?_, hl, hr, fun q hq => ⟨?_, ?_⟩⟩
  · have := g 2 (by omega); rw [hn] at this; exact this
  · have := g 0 (by omega); rw [hn, Nat.add_zero] at this; exact this
  · have := g 1 (by omega); rw [hn] at this; exact this
  · exact flatAddrD_ne_inner wl ws hi (le_refl _) (by omega) hq
  · exact flatAddrD_ne_inner wl ws hi (by omega) (by omega) hq

/-- **The flattened block of a dual**: its child under its decoration, a concatenation of the child with itself, and
its dual; no node has an address inside it. -/
theorem flatD_dual (ws : WordProgram) (hb : Backward ws) {i : ℕ} (hi : i < ws.length) {j : ℕ}
    (hn : ws.getD i .empty = .dual j) :
    ∃ s, flatAddrD wl ws i = s + 1 ∧ s + 1 < (flatD wl ws).length ∧
      (flatD wl ws).getD (s + 1) .empty = .dual s ∧
      (flatD wl ws).getD s .empty = .cat (flatAddrD wl ws j) s ∧
      flatAddrD wl ws j < s ∧ ∀ q < ws.length, flatAddrD wl ws q ≠ s := by
  have hbl : blockLen wl (ws.getD i .empty) = 2 := by rw [hn]; rfl
  have haddr := flatAddrD_eq wl ws hi
  rw [hbl] at haddr
  have hlen := blockStart_succ_le wl ws hi
  rw [blockStart_succ wl ws hi, hbl] at hlen
  have hj : j < i := by
    have := hb i hi
    rw [List.getD_eq_getElem _ _ hi] at hn
    rw [hn] at this
    exact this
  set s := flatBlockStart wl ws i with hs
  have g : ∀ k (hk : k < 2), (flatD wl ws).getD (s + k) .empty =
      ((blockD wl (fun _ _ => (0, 0)) (addrsFrom wl 1 ws) s i (ws.getD i .empty)).getD k .empty).eraseAt (s + k) :=
    fun k hk => flatD_getD_block wl ws hi (by rw [hbl]; exact hk)
  have hjs : flatAddrD wl ws j < s := by
    have h1 := (blockStart_le_addr wl ws (show j < ws.length by omega)).2
    have h3 := blockStart_mono wl ws (show j + 1 ≤ i by omega)
    omega
  refine ⟨s, by omega, by omega, ?_, ?_, hjs, fun q hq => ?_⟩
  · have := g 1 (by omega); rw [hn] at this; exact this
  · have := g 0 (by omega); rw [hn, Nat.add_zero] at this; exact this
  · exact flatAddrD_ne_inner wl ws hi (le_refl _) (by omega) hq

end Blocks

/-! ## The occurrences -/

section Occ

variable {P : PlusData} (Cat : PlusCatalogue P) (wl : ℕ → Word)

theorem portOccs_false (ws : WordProgram) (Q a : ℕ) : portOccs ws Q (a, false) = subOcc ws Q (a + 1) a := by
  unfold portOccs; simp

/-- **A flattening by blocks has the occurrences of concatenations and duals.** -/
theorem flatCat_of_flatD (hf : ∀ ws, Cat.flat ws = flatD wl ws) (ha : ∀ ws, Cat.flatAddr ws = flatAddrD wl ws) :
    Cat.FlatCat := by
  intro ws hb i hi q hq
  have hget : ∀ a, a < (flatD wl ws).length → (Cat.plusProgram ws).getD a .empty = (flatD wl ws).getD a .empty := by
    intro a h
    unfold PlusCatalogue.plusProgram PlusCatalogue.plusProgram0
    rw [hf]
    simp only [List.append_assoc]
    exact List.getD_append _ _ _ _ h
  have hself : ∀ x y, (Cat.plusProgram ws).getD x .empty = .cat y x → y < x →
      ((Cat.plusProgram ws).word x).length = ((Cat.plusProgram ws).word y).length := by
    intro x y h hy
    rw [word_eq_readBefore _ x, h]
    simp [WordNode.read, hy]
  have hsub : ∀ x y f, (Cat.plusProgram ws).getD x .empty = .cat y x → y < x → x + 1 ≤ f →
      x ≠ flatAddrD wl ws q → subOcc (Cat.plusProgram ws) (flatAddrD wl ws q) f x =
        subOcc (Cat.plusProgram ws) (flatAddrD wl ws q) (y + 1) y := by
    intro x y f h hy hf' hx
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [subOcc, hx, if_false, List.nil_append, h, hy, if_true, lt_irrefl, List.append_nil]
    exact subOcc_fuel _ _ _ _ _ (by omega) (le_refl _)
  have uc : ∀ F x y, x < F → y < F → (Cat.plusProgram ws).getD F .empty = .cat x y →
      subOcc (Cat.plusProgram ws) (flatAddrD wl ws q) (F + 1) F =
        (if F = flatAddrD wl ws q then [(0, false)] else []) ++
          (subOcc (Cat.plusProgram ws) (flatAddrD wl ws q) F x ++
            (subOcc (Cat.plusProgram ws) (flatAddrD wl ws q) F y).map
              fun kd => (kd.1 + ((Cat.plusProgram ws).word x).length, kd.2)) := by
    intro F x y hx hy h
    simp only [subOcc, h, hx, hy, ite_true]
  have ud : ∀ F x, x < F → (Cat.plusProgram ws).getD F .empty = .dual x →
      subOcc (Cat.plusProgram ws) (flatAddrD wl ws q) (F + 1) F =
        (if F = flatAddrD wl ws q then [(0, false)] else []) ++
          (subOcc (Cat.plusProgram ws) (flatAddrD wl ws q) F x).map
            fun kd => (((Cat.plusProgram ws).word x).length - kd.1 -
              ((Cat.plusProgram ws).word (flatAddrD wl ws q)).length, !kd.2) := by
    intro F x hx h
    simp only [subOcc, h, hx, ite_true]
  rw [ha]
  refine ⟨fun l r hn => ?_, fun j hn => ?_, fun hiq => flatAddrD_lt_of_lt wl ws hi hq hiq⟩
  · obtain ⟨s, hs, hlen, h2, h0, h1, hl, hr, hne⟩ := flatD_cat wl ws hb hi hn
    have hlr : l < ws.length ∧ r < ws.length := by
      have := hb i hi
      rw [List.getD_eq_getElem _ _ hi] at hn
      rw [hn] at this
      omega
    rw [portOccs_false, portOccs_false, portOccs_false, hs]
    have e2 := hget (s + 2) hlen
    rw [h2] at e2
    have e0 := hget s (by omega)
    rw [h0] at e0
    have e1 := hget (s + 1) (by omega)
    rw [h1] at e1
    have hiq : (s + 2 = flatAddrD wl ws q) ↔ i = q := by
      rw [← hs]; exact ⟨fun e => flatAddrD_inj wl ws hi hq e, fun e => by rw [e]⟩
    rw [uc (s + 2) s (s + 1) (by omega) (by omega) e2, hsub s _ (s + 2) e0 hl (by omega) (hne q hq).1.symm,
      hsub (s + 1) _ (s + 2) e1 (by omega) (by omega) (hne q hq).2.symm, hself s _ e0 hl]
    by_cases h : i = q
    · rw [if_pos (hiq.mpr h), if_pos h, List.append_assoc]
    · rw [if_neg (fun e => h (hiq.mp e)), if_neg h, List.nil_append, List.nil_append]
  · obtain ⟨s, hs, hlen, h1, h0, hj, hne⟩ := flatD_dual wl ws hb hi hn
    have e1 := hget (s + 1) hlen
    rw [h1] at e1
    have e0 := hget s (by omega)
    rw [h0] at e0
    have hiq : (s + 1 = flatAddrD wl ws q) ↔ i = q := by
      rw [← hs]; exact ⟨fun e => flatAddrD_inj wl ws hi hq e, fun e => by rw [e]⟩
    rw [portOccs_false, hs]
    unfold portOccs
    rw [ud (s + 1) s (by omega) e1, hsub s _ (s + 1) e0 hj (le_refl _) (hne q hq).symm, hself s _ e0 hj]
    by_cases h : i = q
    · rw [if_pos (hiq.mpr h), if_pos h]; rfl
    · rw [if_neg (fun e => h (hiq.mp e)), if_neg h]; rfl

end Occ

/-! ## At the catalogue of the kit -/

section Kit

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.TwoSorted
open SymPlGH.Paper.Section14RecordKit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The catalogue of the expansion at the kit has the occurrences of concatenations and duals.** -/
theorem plusCatalogue_flatCat (B : KitBlocks X) (V : KitBanks B) : (plusCatalogue X B V).FlatCat :=
  flatCat_of_flatD _ B.wl (fun _ => rfl) (fun _ => rfl)

end Kit

end SymPlGH.Paper.Section14Record
