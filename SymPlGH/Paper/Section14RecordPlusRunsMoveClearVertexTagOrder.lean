module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexOldItems
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexCupGaps

/-!
# The old tags in order, the old letters, and the two places of a cup letter (Theorem 14.10, Lemma 14.23)

The old letters of a list of atoms are tagged once each, in order (`tagsOf_old_range`, `tagsOf_old_mono`,
`tagsOf_old_cover`). The old letter of an old atom of a face is read in its old reading at the place of its tag
(`oldSlots_at`). The two halves of a cup at a gap carry the same letters of the cup at the places of the same letter of
the strings of the two items (`pair_place`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (ws : WordProgram)

theorem getElem?_append_cases {α : Type} (B R : List α) (p : ℕ) {v : α} (h : (B ++ R)[p]? = some v) :
    (p < B.length ∧ B[p]? = some v) ∨ (B.length ≤ p ∧ R[p - B.length]? = some v) := by
  by_cases hp : p < B.length
  · exact Or.inl ⟨hp, by rwa [List.getElem?_append_left hp] at h⟩
  · exact Or.inr ⟨by omega, by rwa [List.getElem?_append_right (by omega)] at h⟩

theorem getElem?_range_map {β : Type} (g : ℕ → β) (n p : ℕ) {v : β} (h : ((List.range n).map g)[p]? = some v) :
    p < n ∧ v = g p := by
  obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp h
  simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range] at hlt he
  exact ⟨hlt, he.symm⟩

theorem not_old_cups (k n a : ℕ) : CTag.old a ∉ (List.range n).map (CTag.cup k) := by simp

theorem not_old_cups_rev (k n a : ℕ) : CTag.old a ∉ ((List.range n).map (CTag.cup k)).reverse := by simp

/-- **The old tags lie in the range of the old letters.** -/
theorem tagsOf_old_range : ∀ (A : List CAtom) (j k p a : ℕ), (tagsOf Cat ws A j k)[p]? = some (CTag.old a) →
    j ≤ a ∧ a < j + oldFlen Cat ws A
  | [], _, _, p, a, h => by simp [tagsOf] at h
  | .old it inv :: A, j, k, p, a, h => by
    simp only [tagsOf] at h
    rw [oldFlen_cons_old]
    rcases getElem?_append_cases _ _ _ h with ⟨-, h⟩ | ⟨-, h⟩
    · obtain ⟨hp, e⟩ := getElem?_range_map _ _ _ h
      cases e; omega
    · have := tagsOf_old_range A _ k _ a h; omega
  | .cupA P :: A, j, k, p, a, h => by
    simp only [tagsOf] at h
    rw [oldFlen_cons_other Cat ws (show (CAtom.cupA P).kept = false from rfl)]
    rcases getElem?_append_cases _ _ _ h with ⟨-, h⟩ | ⟨-, h⟩
    · exact absurd (List.mem_of_getElem? h) (not_old_cups _ _ _)
    · exact tagsOf_old_range A _ k _ a h
  | .cupB P :: A, j, k, p, a, h => by
    simp only [tagsOf] at h
    rw [oldFlen_cons_other Cat ws (show (CAtom.cupB P).kept = false from rfl)]
    rcases getElem?_append_cases _ _ _ h with ⟨-, h⟩ | ⟨-, h⟩
    · exact absurd (List.mem_of_getElem? h) (not_old_cups_rev _ _ _)
    · exact tagsOf_old_range A _ _ _ a h
  | .gapM g :: A, j, k, p, a, h => by
    simp only [tagsOf] at h
    rw [oldFlen_cons_other Cat ws (show (CAtom.gapM g).kept = false from rfl)]
    exact tagsOf_old_range A _ k _ a h
  | .corner c :: A, j, k, p, a, h => by
    simp only [tagsOf] at h
    have e : oldFlen Cat ws (.corner c :: A) = oldFlen Cat ws A := by
      simp [oldFlen, cleanA, List.filter_cons, CAtom.kept, atomsWord, CAtom.word]
    rw [e]
    exact tagsOf_old_range A _ k _ a h

/-- **The old tags stand in the order of the old letters.** -/
theorem tagsOf_old_mono : ∀ (A : List CAtom) (j k p q a b : ℕ), p < q →
    (tagsOf Cat ws A j k)[p]? = some (CTag.old a) → (tagsOf Cat ws A j k)[q]? = some (CTag.old b) → a < b
  | [], _, _, p, q, a, b, _, h, _ => by simp [tagsOf] at h
  | .old it inv :: A, j, k, p, q, a, b, hpq, hp, hq => by
    simp only [tagsOf] at hp hq
    rcases getElem?_append_cases _ _ _ hp with ⟨hp₁, hp⟩ | ⟨hp₁, hp⟩ <;>
      rcases getElem?_append_cases _ _ _ hq with ⟨hq₁, hq⟩ | ⟨hq₁, hq⟩
    · obtain ⟨-, e₁⟩ := getElem?_range_map _ _ _ hp
      obtain ⟨-, e₂⟩ := getElem?_range_map _ _ _ hq
      cases e₁; cases e₂; omega
    · obtain ⟨-, e₁⟩ := getElem?_range_map _ _ _ hp
      cases e₁
      have := tagsOf_old_range Cat ws A _ k _ b hq
      simp at hp₁; omega
    · omega
    · exact tagsOf_old_mono A _ k _ _ a b (by omega) hp hq
  | .cupA P :: A, j, k, p, q, a, b, hpq, hp, hq => by
    simp only [tagsOf] at hp hq
    rcases getElem?_append_cases _ _ _ hp with ⟨-, hp⟩ | ⟨hp₁, hp⟩
    · exact absurd (List.mem_of_getElem? hp) (not_old_cups _ _ _)
    rcases getElem?_append_cases _ _ _ hq with ⟨-, hq⟩ | ⟨hq₁, hq⟩
    · exact absurd (List.mem_of_getElem? hq) (not_old_cups _ _ _)
    exact tagsOf_old_mono A _ k _ _ a b (by omega) hp hq
  | .cupB P :: A, j, k, p, q, a, b, hpq, hp, hq => by
    simp only [tagsOf] at hp hq
    rcases getElem?_append_cases _ _ _ hp with ⟨-, hp⟩ | ⟨hp₁, hp⟩
    · exact absurd (List.mem_of_getElem? hp) (not_old_cups_rev _ _ _)
    rcases getElem?_append_cases _ _ _ hq with ⟨-, hq⟩ | ⟨hq₁, hq⟩
    · exact absurd (List.mem_of_getElem? hq) (not_old_cups_rev _ _ _)
    exact tagsOf_old_mono A _ _ _ _ a b (by omega) hp hq
  | .gapM g :: A, j, k, p, q, a, b, hpq, hp, hq => by
    simp only [tagsOf] at hp hq
    exact tagsOf_old_mono A _ k _ _ a b hpq hp hq
  | .corner c :: A, j, k, p, q, a, b, hpq, hp, hq => by
    simp only [tagsOf] at hp hq
    exact tagsOf_old_mono A _ k _ _ a b hpq hp hq

/-- **Every old letter is tagged.** -/
theorem tagsOf_old_cover : ∀ (A : List CAtom) (j k a : ℕ), a < oldFlen Cat ws A →
    ∃ p : ℕ, (tagsOf Cat ws A j k)[p]? = some (CTag.old (j + a))
  | [], _, _, a, h => by simp [oldFlen, cleanA, atomsWord, PlusCatalogue.flatW] at h
  | .old it inv :: A, j, k, a, h => by
    rw [oldFlen_cons_old] at h
    simp only [tagsOf]
    by_cases ha : a < (CAtom.old it inv).flen Cat ws
    · exact ⟨a, by rw [List.getElem?_append_left (by simpa using ha)]; simp [ha]⟩
    · obtain ⟨p, hp⟩ := tagsOf_old_cover A _ k (a - (CAtom.old it inv).flen Cat ws) (by omega)
      refine ⟨(CAtom.old it inv).flen Cat ws + p, ?_⟩
      rw [List.getElem?_append_right (by simp), List.length_map, List.length_range, Nat.add_sub_cancel_left, hp]
      congr 2; omega
  | .cupA P :: A, j, k, a, h => by
    rw [oldFlen_cons_other Cat ws (show (CAtom.cupA P).kept = false from rfl)] at h
    obtain ⟨p, hp⟩ := tagsOf_old_cover A j k a h
    refine ⟨(Cat.flatW (ws.word P)).length + p, ?_⟩
    simp only [tagsOf]
    rw [List.getElem?_append_right (by simp), List.length_map, List.length_range, Nat.add_sub_cancel_left, hp]
  | .cupB P :: A, j, k, a, h => by
    rw [oldFlen_cons_other Cat ws (show (CAtom.cupB P).kept = false from rfl)] at h
    obtain ⟨p, hp⟩ := tagsOf_old_cover A j (k + 1) a h
    refine ⟨(Cat.flatW (ws.word P)).length + p, ?_⟩
    simp only [tagsOf]
    rw [List.getElem?_append_right (by simp), List.length_reverse, List.length_map, List.length_range,
      Nat.add_sub_cancel_left, hp]
  | .gapM g :: A, j, k, a, h => by
    rw [oldFlen_cons_other Cat ws (show (CAtom.gapM g).kept = false from rfl)] at h
    simpa [tagsOf] using tagsOf_old_cover A j k a h
  | .corner c :: A, j, k, a, h => by
    have e : oldFlen Cat ws (.corner c :: A) = oldFlen Cat ws A := by
      simp [oldFlen, cleanA, List.filter_cons, CAtom.kept, atomsWord, CAtom.word]
    rw [e] at h
    simpa [tagsOf] using tagsOf_old_cover A j k a h

theorem getElem?_app {α : Type} (X Y : List α) (i : ℕ) : (X ++ Y)[X.length + i]? = Y[i]? := by
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

/-- The letters read at an item of an old reading. -/
def oldSlotsOf (L : RItem → ℕ) (it : RItem) : List (ℕ × ℕ × ℕ) := (List.range (L it)).map fun k => (it.key, it.sideCode, k)

theorem oldSlots_len (b : ℕ) (L : RItem → ℕ) (hL : ∀ it inv, L (it.unren b) = (CAtom.old it inv).flen Cat ws) :
    ∀ (X : List CAtom) (R : List RItem), List.Forall₂ (OldAtomOf b) X R →
      (R.flatMap (oldSlotsOf L)).length = (Cat.flatW (atomsWord ws X)).length
  | _, _, .nil => by simp [atomsWord, PlusCatalogue.flatW]
  | _, _, .cons (a := a) (b := it₀) h₁ h₂ => by
    obtain ⟨it, inv, rfl, rfl⟩ := h₁
    rw [List.flatMap_cons, List.length_append, oldSlots_len b L hL _ _ h₂]
    simp only [oldSlotsOf, List.length_map, List.length_range, hL it inv, CAtom.flen, atomsWord, List.flatMap_cons,
      Cat.flatW_append, List.length_append]

/-- **The old letter of an old atom of a face is read in the old reading at the place of its tag.** -/
theorem oldSlots_at (b : ℕ) (L : RItem → ℕ) (hL : ∀ it inv, L (it.unren b) = (CAtom.old it inv).flen Cat ws)
    (Ap As : List CAtom) (it : RItem) (inv : Bool) (R₀ : List RItem)
    (hrel : List.Forall₂ (OldAtomOf b) (cleanA (Ap ++ CAtom.old it inv :: As)) R₀) {o : ℕ}
    (ho : o < (CAtom.old it inv).flen Cat ws) :
    (R₀.flatMap (oldSlotsOf L))[oldFlen Cat ws Ap + o]? = some ((it.unren b).key, (it.unren b).sideCode, o) := by
  rw [cleanA_append, show cleanA (CAtom.old it inv :: As) = CAtom.old it inv :: cleanA As by
    simp [cleanA, List.filter_cons, CAtom.kept]] at hrel
  obtain ⟨m₁, m₂, rfl, h₁, h₂⟩ := cvForall₂_split hrel
  cases h₂ with
  | cons h₃ h₄ =>
    rename_i it₀ m₃
    obtain ⟨it', inv', e, rfl⟩ := h₃
    simp only [CAtom.old.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    rw [List.flatMap_append, List.flatMap_cons, List.getElem?_append_right]
    · rw [oldSlots_len Cat ws b L hL _ _ h₁, show oldFlen Cat ws Ap = (Cat.flatW (atomsWord ws (cleanA Ap))).length
        from rfl, Nat.add_sub_cancel_left, List.getElem?_append_left (by
          simp only [oldSlotsOf, List.length_map, List.length_range, hL it inv]; exact ho)]
      have ho' : o < L (it.unren b) := by rw [hL it inv]; exact ho
      simp [oldSlotsOf, ho']
    · rw [oldSlots_len Cat ws b L hL _ _ h₁]; simp [oldFlen]

/-- **The two halves of a cup at a gap of a face** carry, at the places of the letter `o` of the first half and the
letter `n - 1 - o` of the second, the letters of the two items and the same tag of the cup. -/
theorem pair_place (preF postF : List (CTok × List PAtom)) (itA itB : RItem) (A' B : List PAtom) (P : ℕ)
    (S : List CAtom) {o : ℕ} (ho : o < (Cat.flatW (ws.word P)).length)
    (hok : ∀ tk ∈ preF ++ (CTok.item itA, A' ++ [PAtom.cupA P S]) :: (CTok.gap (some P), [PAtom.gapM (some P)]) ::
      (CTok.item itB, PAtom.cupB P S :: B) :: postF, FaceTokOK tk) :
    ((preF ++ (CTok.item itA, A' ++ [PAtom.cupA P S]) :: (CTok.gap (some P), [PAtom.gapM (some P)]) ::
        (CTok.item itB, PAtom.cupB P S :: B) :: postF).flatMap (tokSlots Cat ws))[
        (preF.flatMap (tokSlots Cat ws)).length + patomsFlen Cat ws A' + o]? =
        some (itA.key, itA.sideCode, patomsFlen Cat ws A' + o) ∧
      ((preF ++ (CTok.item itA, A' ++ [PAtom.cupA P S]) :: (CTok.gap (some P), [PAtom.gapM (some P)]) ::
        (CTok.item itB, PAtom.cupB P S :: B) :: postF).flatMap (tokSlots Cat ws))[
        (preF.flatMap (tokSlots Cat ws)).length + (patomsFlen Cat ws A' + (Cat.flatW (ws.word P)).length) +
          ((Cat.flatW (ws.word P)).length - 1 - o)]? =
        some (itB.key, itB.sideCode, (Cat.flatW (ws.word P)).length - 1 - o) ∧
      (tagsOf Cat ws (tokAtoms (preF ++ (CTok.item itA, A' ++ [PAtom.cupA P S]) ::
        (CTok.gap (some P), [PAtom.gapM (some P)]) :: (CTok.item itB, PAtom.cupB P S :: B) :: postF)) 0 0)[
        (preF.flatMap (tokSlots Cat ws)).length + patomsFlen Cat ws A' + o]? =
        some (CTag.cup (cupBCount (tokAtoms preF) + cupBCount (A'.map PAtom.erase)) o) ∧
      (tagsOf Cat ws (tokAtoms (preF ++ (CTok.item itA, A' ++ [PAtom.cupA P S]) ::
        (CTok.gap (some P), [PAtom.gapM (some P)]) :: (CTok.item itB, PAtom.cupB P S :: B) :: postF)) 0 0)[
        (preF.flatMap (tokSlots Cat ws)).length + (patomsFlen Cat ws A' + (Cat.flatW (ws.word P)).length) +
          ((Cat.flatW (ws.word P)).length - 1 - o)]? =
        some (CTag.cup (cupBCount (tokAtoms preF) + cupBCount (A'.map PAtom.erase)) o) := by
  set n := (Cat.flatW (ws.word P)).length
  have hpre : ∀ t ∈ preF, FaceTokOK t := fun t ht => hok t (List.mem_append_left _ ht)
  have hA : ∀ t ∈ A'.map PAtom.erase, t.isCorner = false := by
    have := (hok (CTok.item itA, A' ++ [PAtom.cupA P S]) (by simp)).noCorner
    intro t ht; exact this t (by simp at ht ⊢; obtain ⟨a, ha, rfl⟩ := ht; exact Or.inl ⟨a, ha, rfl⟩)
  have hfA : patomsFlen Cat ws (A' ++ [PAtom.cupA P S]) = patomsFlen Cat ws A' + n := by
    rw [patomsFlen_append, patomsFlen_cons, patomsFlen_nil]
    simp [PAtom.flen, CAtom.flen, PAtom.erase, CAtom.word, n]
  have hfB : n ≤ patomsFlen Cat ws (PAtom.cupB P S :: B) := by
    rw [patomsFlen_cons]
    simp [PAtom.flen, CAtom.flen, PAtom.erase, CAtom.word, n, flatW_dualWord_length]
  have hbase := length_tokSlots_flatMap Cat ws preF hpre 0 0
  have hlA : (tagsOf Cat ws (A'.map PAtom.erase) (0 + oldFlen Cat ws (tokAtoms preF))
      (0 + cupBCount (tokAtoms preF))).length = patomsFlen Cat ws A' := by
    rw [length_tagsOf Cat ws _ _ _ hA]; rfl
  have htok : tokAtoms (preF ++ (CTok.item itA, A' ++ [PAtom.cupA P S]) ::
      (CTok.gap (some P), [PAtom.gapM (some P)]) :: (CTok.item itB, PAtom.cupB P S :: B) :: postF) =
      tokAtoms preF ++ (A'.map PAtom.erase ++ (CAtom.cupA P :: CAtom.gapM (some P) :: CAtom.cupB P ::
        (B.map PAtom.erase ++ tokAtoms postF))) := by
    simp [tokAtoms, PAtom.erase]
  have hT : tagsOf Cat ws (tokAtoms (preF ++ (CTok.item itA, A' ++ [PAtom.cupA P S]) ::
      (CTok.gap (some P), [PAtom.gapM (some P)]) :: (CTok.item itB, PAtom.cupB P S :: B) :: postF)) 0 0 =
      tagsOf Cat ws (tokAtoms preF) 0 0 ++ (tagsOf Cat ws (A'.map PAtom.erase) (0 + oldFlen Cat ws (tokAtoms preF))
        (0 + cupBCount (tokAtoms preF)) ++
        ((List.range n).map (CTag.cup (cupBCount (tokAtoms preF) + cupBCount (A'.map PAtom.erase))) ++
          (((List.range n).map (CTag.cup (cupBCount (tokAtoms preF) + cupBCount (A'.map PAtom.erase)))).reverse ++
            tagsOf Cat ws (B.map PAtom.erase ++ tokAtoms postF)
              (0 + oldFlen Cat ws (tokAtoms preF) + oldFlen Cat ws (A'.map PAtom.erase))
              (0 + cupBCount (tokAtoms preF) + cupBCount (A'.map PAtom.erase) + 1)))) := by
    rw [htok, tagsOf_append Cat ws _ _ 0 0 (tokAtoms_noCorner preF hpre), tagsOf_append Cat ws _ _ _ _ hA]
    simp only [tagsOf, Nat.zero_add, n]
  have hsA : tokSlots Cat ws (CTok.item itA, A' ++ [PAtom.cupA P S]) =
      (List.range (patomsFlen Cat ws A' + n)).map fun k => (itA.key, itA.sideCode, k) := by
    simp only [tokSlots]; rw [hfA]
  have hsG : tokSlots Cat ws (CTok.gap (some P), [PAtom.gapM (some P)]) = [] := rfl
  have hsB : tokSlots Cat ws (CTok.item itB, PAtom.cupB P S :: B) =
      (List.range (patomsFlen Cat ws (PAtom.cupB P S :: B))).map fun k => (itB.key, itB.sideCode, k) := rfl
  have hslots : (preF ++ (CTok.item itA, A' ++ [PAtom.cupA P S]) :: (CTok.gap (some P), [PAtom.gapM (some P)]) ::
      (CTok.item itB, PAtom.cupB P S :: B) :: postF).flatMap (tokSlots Cat ws) =
      preF.flatMap (tokSlots Cat ws) ++ ((List.range (patomsFlen Cat ws A' + n)).map
        (fun k => (itA.key, itA.sideCode, k)) ++
        ((List.range (patomsFlen Cat ws (PAtom.cupB P S :: B))).map (fun k => (itB.key, itB.sideCode, k)) ++
          postF.flatMap (tokSlots Cat ws))) := by
    rw [List.flatMap_append, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, hsA, hsG, hsB,
      List.nil_append]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hslots, Nat.add_assoc, getElem?_app, List.getElem?_append_left (by simp; omega), List.getElem?_map,
      List.getElem?_range (by omega)]
    rfl
  · rw [hslots, Nat.add_assoc, getElem?_app,
      show patomsFlen Cat ws A' + n + (n - 1 - o) = ((List.range (patomsFlen Cat ws A' + n)).map
        (fun k => (itA.key, itA.sideCode, k))).length + (n - 1 - o) by simp,
      getElem?_app, List.getElem?_append_left (by simp; omega), List.getElem?_map, List.getElem?_range (by omega)]
    rfl
  · rw [hT]
    have hidx : (preF.flatMap (tokSlots Cat ws)).length + patomsFlen Cat ws A' + o =
        (tagsOf Cat ws (tokAtoms preF) 0 0).length + ((tagsOf Cat ws (A'.map PAtom.erase)
          (0 + oldFlen Cat ws (tokAtoms preF)) (0 + cupBCount (tokAtoms preF))).length + o) := by
      rw [hbase, hlA]; omega
    rw [hidx, getElem?_app, getElem?_app, List.getElem?_append_left (by simpa using ho)]
    simp [ho]
  · rw [hT]
    have hidx : (preF.flatMap (tokSlots Cat ws)).length + (patomsFlen Cat ws A' + n) + (n - 1 - o) =
        (tagsOf Cat ws (tokAtoms preF) 0 0).length + ((tagsOf Cat ws (A'.map PAtom.erase)
          (0 + oldFlen Cat ws (tokAtoms preF)) (0 + cupBCount (tokAtoms preF))).length +
          (((List.range n).map (CTag.cup (cupBCount (tokAtoms preF) + cupBCount (A'.map PAtom.erase)))).length +
            (n - 1 - o))) := by
      rw [hbase, hlA]; simp; omega
    rw [hidx, getElem?_app, getElem?_app, getElem?_app, List.getElem?_append_left (by simp; omega),
      List.getElem?_reverse (by simp; omega)]
    simp only [List.length_map, List.length_range, List.getElem?_map]
    rw [show n - 1 - (n - 1 - o) = o by omega, List.getElem?_range ho]
    rfl

/-- The cups of the tags counted from `k` are at least `k`. -/
theorem tagsOf_cup_ge : ∀ (A : List CAtom) (j k k' i : ℕ), CTag.cup k' i ∈ tagsOf Cat ws A j k → k ≤ k'
  | [], _, _, _, _, h => by simp [tagsOf] at h
  | .old it inv :: A, j, k, k', i, h => by
    simp only [tagsOf, List.mem_append, List.mem_map] at h
    rcases h with ⟨_, -, h⟩ | h
    · cases h
    · exact tagsOf_cup_ge A _ k k' i h
  | .cupA P :: A, j, k, k', i, h => by
    simp only [tagsOf, List.mem_append, List.mem_map] at h
    rcases h with ⟨_, -, h⟩ | h
    · cases h; exact le_refl _
    · exact tagsOf_cup_ge A _ k k' i h
  | .cupB P :: A, j, k, k', i, h => by
    simp only [tagsOf, List.mem_append, List.mem_reverse, List.mem_map] at h
    rcases h with ⟨_, -, h⟩ | h
    · cases h; exact le_refl _
    · have := tagsOf_cup_ge A _ (k + 1) k' i h; omega
  | .gapM g :: A, j, k, k', i, h => by simp only [tagsOf] at h; exact tagsOf_cup_ge A _ k k' i h
  | .corner c :: A, j, k, k', i, h => by simp only [tagsOf] at h; exact tagsOf_cup_ge A _ k k' i h

theorem count_cups_le_one (k n : ℕ) (t : CTag) : ((List.range n).map (CTag.cup k)).count t ≤ 1 :=
  List.nodup_iff_count_le_one.mp ((List.nodup_range).map fun a b h => by cases h; rfl) t

/-- **A letter of a cup is tagged at most twice.** -/
theorem tagsOf_cup_count : ∀ {A : List CAtom}, Cupped A → ∀ (j k k' i : ℕ),
    (tagsOf Cat ws A j k).count (CTag.cup k' i) ≤ 2
  | _, .nil, _, _, _, _ => by simp [tagsOf]
  | _, .old it inv A h, j, k, k', i => by
    simp only [tagsOf, List.count_append]
    have : ((List.range ((CAtom.old it inv).flen Cat ws)).map fun i => CTag.old (j + i)).count (CTag.cup k' i) = 0 :=
      List.count_eq_zero.mpr (by simp)
    have := tagsOf_cup_count h (j + (CAtom.old it inv).flen Cat ws) k k' i; omega
  | _, .corner c A h, j, k, k', i => by simp only [tagsOf]; exact tagsOf_cup_count h j k k' i
  | _, .gapNone A h, j, k, k', i => by simp only [tagsOf]; exact tagsOf_cup_count h j k k' i
  | _, .cup P A h, j, k, k', i => by
    simp only [tagsOf, List.count_append, List.count_reverse]
    have h₁ := count_cups_le_one k (Cat.flatW (ws.word P)).length (CTag.cup k' i)
    by_cases hk : k' = k
    · subst hk
      have : (tagsOf Cat ws A j (k' + 1)).count (CTag.cup k' i) = 0 :=
        List.count_eq_zero.mpr fun hm => by have := tagsOf_cup_ge Cat ws A j _ _ _ hm; omega
      omega
    · have e : ((List.range (Cat.flatW (ws.word P)).length).map (CTag.cup k)).count (CTag.cup k' i) = 0 :=
        List.count_eq_zero.mpr (by simp; omega)
      have := tagsOf_cup_count h j (k + 1) k' i; omega

theorem count_pos_of_getElem? {α : Type} [BEq α] [LawfulBEq α] {l : List α} {p : ℕ} {v : α}
    (h : l[p]? = some v) : 0 < l.count v := List.count_pos_iff.mpr (List.mem_of_getElem? h)

theorem count_two_of_getElem? {α : Type} [BEq α] [LawfulBEq α] : ∀ {l : List α} {p q : ℕ} {v : α}, p < q →
    l[p]? = some v → l[q]? = some v → 2 ≤ l.count v
  | [], _, _, _, _, h, _ => by simp at h
  | a :: l, 0, q, v, hpq, hp, hq => by
    simp at hp; subst hp
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    simp only [List.getElem?_cons_succ] at hq
    have := count_pos_of_getElem? hq
    rw [List.count_cons_self]; omega
  | a :: l, p + 1, q, v, hpq, hp, hq => by
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    simp only [List.getElem?_cons_succ] at hp hq
    have := count_two_of_getElem? (by omega) hp hq
    have : l.count v ≤ (a :: l).count v := List.count_le_count_cons
    omega

theorem count_three_of_getElem? {α : Type} [BEq α] [LawfulBEq α] : ∀ {l : List α} {p q s : ℕ} {v : α}, p < q → q < s →
    l[p]? = some v → l[q]? = some v → l[s]? = some v → 3 ≤ l.count v
  | [], _, _, _, _, _, _, h, _, _ => by simp at h
  | a :: l, 0, q, s, v, hpq, hqs, hp, hq, hs => by
    simp at hp; subst hp
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    simp only [List.getElem?_cons_succ] at hq hs
    have := count_two_of_getElem? (by omega) hq hs
    rw [List.count_cons_self]; omega
  | a :: l, p + 1, q, s, v, hpq, hqs, hp, hq, hs => by
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    simp only [List.getElem?_cons_succ] at hp hq hs
    have := count_three_of_getElem? (by omega) (by omega) hp hq hs
    have : l.count v ≤ (a :: l).count v := List.count_le_count_cons
    omega

/-- **An entry counted at most twice, at two places, is at no third place.** -/
theorem at_two_places {α : Type} [BEq α] [LawfulBEq α] {l : List α} {v : α} (hc : l.count v ≤ 2) {a b c : ℕ}
    (hab : a ≠ b) (ha : l[a]? = some v) (hb : l[b]? = some v) (hcv : l[c]? = some v) : c = a ∨ c = b := by
  by_contra hne
  have h₁ : c ≠ a := fun e => hne (Or.inl e)
  have h₂ : c ≠ b := fun e => hne (Or.inr e)
  rcases Nat.lt_or_gt_of_ne hab with h | h <;> rcases Nat.lt_or_gt_of_ne h₁ with h' | h' <;>
    rcases Nat.lt_or_gt_of_ne h₂ with h'' | h''
  all_goals first
    | (have := count_three_of_getElem? (by omega) (by omega) ha hb hcv; omega)
    | (have := count_three_of_getElem? (by omega) (by omega) ha hcv hb; omega)
    | (have := count_three_of_getElem? (by omega) (by omega) hb ha hcv; omega)
    | (have := count_three_of_getElem? (by omega) (by omega) hb hcv ha; omega)
    | (have := count_three_of_getElem? (by omega) (by omega) hcv ha hb; omega)
    | (have := count_three_of_getElem? (by omega) (by omega) hcv hb ha; omega)

end SymPlGH.Paper.Section14Record
