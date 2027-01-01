module

public import SymPlGH.Paper.Section14CompositeDetachedTree
public import SymPlGH.Paper.Section14RecordPlusReadoutsSplit
public import SymPlGH.Paper.Section14RecordPlusCloseNodes

/-!
# Cups at letter boundaries in the disc of a detached tree (Section 14.10, Lemma 14.43, 'A cup in a front')

A position of a string of letters of the datum is at a letter boundary of a word of the program when it is the
length, in letters of the datum, of a prefix of that word. The blocks into which the string of a node is cut at the
requested positions have every requested letter boundary as the end of a block (`refsCut_cut`). The wraps by blocks
admit a cup at the end of every block, on either side of the disc inside (`placeable_crossWraps_take`,
`placeable_crossWraps_drop`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Decision.Even.Exist

section Letters

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

theorem flatW_take_len_le (w : Word) (k : ℕ) : (Cat.flatW (w.take k)).length ≤ (Cat.flatW w).length := by
  conv_rhs => rw [← List.take_append_drop k w]
  rw [flatW_append, List.length_append]; omega

theorem flatW_dualWord_len (w : Word) : (Cat.flatW (WordNode.dualWord w)).length = (Cat.flatW w).length := by
  rw [PlusCatalogue.flatW, Cat.flatMap_wl_dualWord]
  simp [PlusCatalogue.flatW, WordNode.dualWord]

/-- A prefix of the dual of a word, and the complementary prefix of the word, make up the word. -/
theorem flatW_take_dual_len (w : Word) {k : ℕ} (hk : k ≤ w.length) :
    (Cat.flatW ((WordNode.dualWord w).take k)).length + (Cat.flatW (w.take (w.length - k))).length =
      (Cat.flatW w).length := by
  have e : (WordNode.dualWord w).take k = WordNode.dualWord (w.drop (w.length - k)) := by
    simp only [WordNode.dualWord, ← List.map_take, List.take_reverse]
  rw [e, flatW_dualWord_len]
  conv_rhs => rw [← List.take_append_drop (w.length - k) w]
  rw [flatW_append, List.length_append]; omega

/-- **A letter boundary of a concatenation** is one of the first word, or one of the second shifted by the first. -/
theorem cut_append (u v : Word) {c k : ℕ} (hc : c = (Cat.flatW ((u ++ v).take k)).length) :
    (c ≤ (Cat.flatW u).length ∧ ∃ k', c = (Cat.flatW (u.take k')).length) ∨
      ((Cat.flatW u).length ≤ c ∧ ∃ k', c - (Cat.flatW u).length = (Cat.flatW (v.take k')).length) := by
  rw [List.take_append, flatW_append, List.length_append] at hc
  by_cases hk : k ≤ u.length
  · left
    rw [show k - u.length = 0 by omega, List.take_zero, show Cat.flatW ([] : Word) = [] from rfl] at hc
    refine ⟨?_, k, by simpa using hc⟩
    rw [hc]; simpa using flatW_take_len_le u k
  · right
    rw [List.take_of_length_le (by omega)] at hc
    exact ⟨by omega, k - u.length, by omega⟩

theorem item_word_node_dual (q : ℕ) (b : Bool) :
    Item.word ws (.node q (!b)) = WordNode.dualWord (Item.word ws (.node q b)) := by
  cases b <;> simp [Item.word, dualWord_dualWord_v]

theorem oflat_len (q : ℕ) (b : Bool) :
    (oflat Cat ws q b).length = (Cat.flatW (Item.word ws (.node q b))).length := by
  cases b
  · simp [oflat, Item.word]
  · simp only [oflat, Item.word, ↓reduceIte]
    rw [flatW_dualWord_len]; simp [WordNode.dualWord]

end Letters

/-! ## The blocks end at every requested letter boundary -/

section Refs

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

theorem word_empty_of_node {q : ℕ} (hq : q < ws.length) (h : ws.getD q .empty = .empty) : ws.word q = [] := by
  have hn : ws[q]? = some .empty := by
    rw [List.getD_eq_getElem _ _ hq] at h; rw [List.getElem?_eq_getElem hq, h]
  rw [WordProgram.word_of_getElem? ws hn]; rfl

theorem word_letter_of_node {q : ℕ} {a : ℕ} {o : Bool} (hq : q < ws.length) (h : ws.getD q .empty = .letter a o) :
    ws.word q = [(a, o)] := by
  have hn : ws[q]? = some (.letter a o) := by
    rw [List.getD_eq_getElem _ _ hq] at h; rw [List.getElem?_eq_getElem hq, h]
  rw [WordProgram.word_of_getElem? ws hn]; rfl

/-- The blocks of a concatenation of two references: a boundary of the first part, the junction, or a boundary of
the second part, is the end of a block. -/
theorem cut_blocks_append (A B : List (ℕ × Bool)) (Lx c : ℕ)
    (hA : (A.flatMap fun r => oflat Cat ws r.1 r.2).length = Lx)
    (h : (c < Lx ∧ ∃ n, c = ((A.take n).flatMap fun r => oflat Cat ws r.1 r.2).length) ∨ c = Lx ∨
      (Lx < c ∧ ∃ n, c - Lx = ((B.take n).flatMap fun r => oflat Cat ws r.1 r.2).length)) :
    ∃ n, c = (((A ++ B).take n).flatMap fun r => oflat Cat ws r.1 r.2).length := by
  rcases h with ⟨hc, n, hn⟩ | hc | ⟨hc, n, hn⟩
  · by_cases hn' : n ≤ A.length
    · exact ⟨n, by rw [List.take_append_of_le_length hn']; exact hn⟩
    · rw [List.take_of_length_le (by omega), hA] at hn; omega
  · exact ⟨A.length, by rw [List.take_left', hA, hc]; rfl⟩
  · refine ⟨A.length + n, ?_⟩
    rw [List.take_append, List.take_of_length_le (by omega), show A.length + n - A.length = n by omega,
      List.flatMap_append, List.length_append, hA]
    omega

/-- **Every requested letter boundary of the string of a node is the end of a block** of its cut. -/
theorem refsCut_cut {wk : ℕ → Word} (hwl : ∀ a, Cat.wl a = wholeWord wk a) (hB : Backward ws) :
    ∀ (f q : ℕ) (b : Bool) (cuts : List ℕ) (c : ℕ), q < ws.length → q < f → c ∈ cuts →
      (∃ k, c = (Cat.flatW ((Item.word ws (.node q b)).take k)).length) →
      ∃ n, c = (((refsCut Cat ws f q b cuts).take n).flatMap fun r => oflat Cat ws r.1 r.2).length
  | 0, q, b, cuts, c, _, hf, _, _ => absurd hf (Nat.not_lt_zero _)
  | f + 1, q, b, cuts, c, hq, hf, hcm, ⟨k, hk⟩ => by
      have hsp := (refsCut_spell hwl hB (f + 1) q b cuts hq).1
      have hle : c ≤ (oflat Cat ws q b).length := by rw [oflat_len, hk]; exact flatW_take_len_le _ _
      by_cases c0 : c = 0
      · exact ⟨0, by simp [c0]⟩
      by_cases cL : c = (oflat Cat ws q b).length
      · exact ⟨(refsCut Cat ws (f + 1) q b cuts).length, by rw [List.take_length, hsp, cL]⟩
      have hany : (cuts.any fun c => decide (0 < c ∧ c < (oflat Cat ws q b).length)) = true :=
        List.any_eq_true.mpr ⟨c, hcm, by simp; omega⟩
      rw [refsCut, if_pos hany]
      rcases hnode : ws.getD q .empty with _ | ⟨a, o⟩ | ⟨x, y⟩ | x
      · exfalso
        have hw := word_empty_of_node hq hnode
        have : (oflat Cat ws q b).length = 0 := by
          rw [oflat_len]; cases b <;> simp [Item.word, hw, WordNode.dualWord, PlusCatalogue.flatW]
        omega
      · exfalso
        have hw := word_letter_of_node hq hnode
        have e : ∀ k, (Item.word ws (.node q b)).take k = [] ∨
            (Item.word ws (.node q b)).take k = Item.word ws (.node q b) := by
          intro k
          cases b <;> (simp only [Item.word, hw, WordNode.dualWord, List.reverse_singleton, List.map_singleton]; rcases k with _ | k <;> simp)
        rcases e k with e | e
        · rw [e] at hk; simp [PlusCatalogue.flatW] at hk; omega
        · rw [e, ← oflat_len] at hk; omega
      · obtain ⟨hw, hx, hy⟩ := word_cat_of_split hB hq hnode
        have gen : ∀ (u v : ℕ) (bu bv : Bool), u < q → v < q →
            Item.word ws (.node q b) = Item.word ws (.node u bu) ++ Item.word ws (.node v bv) →
            ∃ n, c = (((refsCut Cat ws f u bu (cuts.filter fun c => decide (c < (oflat Cat ws u bu).length)) ++
              refsCut Cat ws f v bv ((cuts.filter fun c => decide ((oflat Cat ws u bu).length < c)).map
                (· - (oflat Cat ws u bu).length))).take n).flatMap fun r => oflat Cat ws r.1 r.2).length := by
          intro u v bu bv hu hv hwq
          have hA := (refsCut_spell hwl hB f u bu (cuts.filter fun c => decide (c < (oflat Cat ws u bu).length))
            (by omega)).1
          refine cut_blocks_append _ _ (oflat Cat ws u bu).length c (by rw [hA]) ?_
          rw [hwq] at hk
          rcases cut_append _ _ hk with ⟨h1, k', hk'⟩ | ⟨h1, k', hk'⟩
          · rw [← oflat_len] at h1
            rcases Nat.lt_or_ge c (oflat Cat ws u bu).length with h2 | h2
            · exact Or.inl ⟨h2, refsCut_cut hwl hB f u bu _ c (by omega) (by omega)
                (List.mem_filter.mpr ⟨hcm, by simpa using h2⟩) ⟨k', hk'⟩⟩
            · exact Or.inr (Or.inl (by omega))
          · rw [← oflat_len] at h1 hk'
            rcases Nat.lt_or_ge (oflat Cat ws u bu).length c with h2 | h2
            · refine Or.inr (Or.inr ⟨h2, refsCut_cut hwl hB f v bv _ _ (by omega) (by omega) ?_ ⟨k', hk'⟩⟩)
              exact List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hcm, by simpa using h2⟩, rfl⟩
            · exact Or.inr (Or.inl (by omega))
        cases b
        · simpa using gen x y false false hx hy (by simp [Item.word, hw])
        · simpa using gen y x true true hy hx (by simp [Item.word, hw, WordNode.dualWord_append])
      · obtain ⟨hw, hx⟩ := word_dual_of_split hB hq hnode
        refine refsCut_cut hwl hB f x (!b) cuts c (by omega) (by omega) hcm ⟨k, ?_⟩
        rw [hk]
        cases b <;> simp [Item.word, hw, dualWord_dualWord_v]

end Refs

/-! ## Cups at the ends of the blocks of nested wraps -/

section Wraps

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

theorem flatMap_take_len_le (rs : List (ℕ × Bool)) (n : ℕ) :
    ((rs.take n).flatMap fun r => oflat Cat ws r.1 r.2).length ≤ (rs.flatMap fun r => oflat Cat ws r.1 r.2).length := by
  conv_rhs => rw [← List.take_append_drop n rs]
  rw [List.flatMap_append, List.length_append]; omega

theorem pws_flat_single {r : ℕ × Bool} (hr : r.1 < ws.length) :
    Cat.pws ws [(Cat.flatAddr ws r.1, r.2)] = oflat Cat ws r.1 r.2 := by
  rw [pws_single, port_flat hr]; cases r.2 <;> rfl

/-- **A cup can be placed at the end of every block on the left of the wraps by blocks.** -/
theorem placeable_crossWraps_take (s : Bool) (hB : Backward ws) :
    ∀ (rs : List (ℕ × Bool)) (D : Disc Letter (Piece P)) (n : ℕ), (∀ r ∈ rs, r.1 < ws.length) →
      Disc.Placeable (plusKinds Cat ws) (crossWraps Cat ws s rs D)
        ((rs.take n).flatMap fun r => oflat Cat ws r.1 r.2).length
  | [], D, n, _ => by simpa [crossWraps] using placeable_zero'' (Cat := Cat) (ws := ws) D
  | r :: rs, D, 0, _ => by simpa using placeable_zero'' (Cat := Cat) (ws := ws) _
  | r :: rs, D, n + 1, hr => by
      have hr' : ∀ r' ∈ rs, r'.1 < ws.length := fun r' h' => hr r' (List.mem_cons_of_mem _ h')
      have ih := placeable_crossWraps_take s hB rs D n hr'
      have hX := pws_flat_single (Cat := Cat) (hr r List.mem_cons_self)
      have hf := front_crossWraps (Cat := Cat) s hB rs D hr'
      have hle := flatMap_take_len_le (Cat := Cat) (ws := ws) rs n
      have e : crossWraps Cat ws s (r :: rs) D =
          crossWrap Cat ws s [(Cat.flatAddr ws r.1, r.2)] (crossWraps Cat ws s rs D) := rfl
      rw [e]
      right; right
      simp only [hX, List.take_succ_cons, List.flatMap_cons, List.length_append]
      refine ⟨by omega, ?_, ?_⟩
      · rw [hf]; simp only [List.length_append]; omega
      · rw [Nat.add_sub_cancel_left]; exact ih

/-- **A cup can be placed at the end of every block on the right of the wraps by blocks**, after the front inside. -/
theorem placeable_crossWraps_drop (s : Bool) (hB : Backward ws) :
    ∀ (rs : List (ℕ × Bool)) (D : Disc Letter (Piece P)) (n : ℕ), (∀ r ∈ rs, r.1 < ws.length) →
      Disc.Placeable (plusKinds Cat ws) (crossWraps Cat ws s rs D)
        ((rs.flatMap fun r => oflat Cat ws r.1 r.2).length + (Disc.front (plusKinds Cat ws) D).length +
          ((rs.drop n).flatMap fun r => oflat Cat ws r.1 r.2).length)
  | [], D, n, _ => by
      simpa [crossWraps] using placeable_end'' (Cat := Cat) (ws := ws) D (le_refl _)
  | r :: rs, D, 0, hr => by
      refine placeable_end'' _ ?_
      rw [front_crossWraps s hB _ D hr]
      simp [WordNode.dualWord]; omega
  | r :: rs, D, n + 1, hr => by
      have hr' : ∀ r' ∈ rs, r'.1 < ws.length := fun r' h' => hr r' (List.mem_cons_of_mem _ h')
      have ih := placeable_crossWraps_drop s hB rs D n hr'
      have hX := pws_flat_single (Cat := Cat) (hr r List.mem_cons_self)
      have hf := front_crossWraps (Cat := Cat) s hB rs D hr'
      have hle : ((rs.drop n).flatMap fun r => oflat Cat ws r.1 r.2).length ≤
          (rs.flatMap fun r => oflat Cat ws r.1 r.2).length := by
        conv_rhs => rw [← List.take_append_drop n rs]
        rw [List.flatMap_append, List.length_append]; omega
      have e : crossWraps Cat ws s (r :: rs) D =
          crossWrap Cat ws s [(Cat.flatAddr ws r.1, r.2)] (crossWraps Cat ws s rs D) := rfl
      rw [e]
      right; right
      simp only [hX, List.drop_succ_cons, List.flatMap_cons, List.length_append]
      refine ⟨by omega, ?_, ?_⟩
      · rw [hf]; simp only [List.length_append, WordNode.dualWord, List.length_map, List.length_reverse]; omega
      · rw [show (oflat Cat ws r.1 r.2).length + (rs.flatMap fun r => oflat Cat ws r.1 r.2).length +
            (Disc.front (plusKinds Cat ws) D).length + ((rs.drop n).flatMap fun r => oflat Cat ws r.1 r.2).length -
            (oflat Cat ws r.1 r.2).length = (rs.flatMap fun r => oflat Cat ws r.1 r.2).length +
            (Disc.front (plusKinds Cat ws) D).length + ((rs.drop n).flatMap fun r => oflat Cat ws r.1 r.2).length
            by omega]
        exact ih

end Wraps

end SymPlGH.Paper.Section14Composite
