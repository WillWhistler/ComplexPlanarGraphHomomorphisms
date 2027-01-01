module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBoxRetire
public import SymPlGH.Paper.Section14RecordPlusRunsEntranceNodes

/-!
# The places of the map of a tree are the letters of its items (Lemma 14.40, Lemma 14.22)

The places of the map of a tree are the letters of the datum of the strings of its items, read round the tree
backwards (`treeSlots`). The map pairs two places exactly when their letters are joined in the tree: the near letter
`k` and the far letter `|W| - 1 - k` of a crossing, or a letter of the dual `X^∨` of an absorbed string and the letter
of `X` it is bent to in a readout leaf (`Record.readoutPairs`); a place goes to a marker exactly when its letter is a
letter of the string of a listed readout (`readoutPart_pairs`, `mapTreePart_slots`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P}

theorem word_cat_backward {ws : WordProgram} (hB : Backward ws) {p a b : ℕ} (hp : p < ws.length)
    (h : ws.getD p .empty = .cat a b) : ws.word p = ws.word a ++ ws.word b ∧ a < p ∧ b < p := by
  have hb := hB p hp
  rw [← List.getD_eq_getElem ws .empty hp, h] at hb
  refine ⟨?_, hb⟩
  rw [word_eq_readBefore, h]
  simp only [WordNode.read, hb.1, hb.2, ↓reduceIte]

/-- The letters of the datum of the string of a node are its places in the maps. -/
theorem itemLen_eq_bLam {r : Record} {q : ℕ} (hq : q < r.program.length) :
    Record.itemLen Cat r q = Cat.bLam r.program q := by
  rw [PlusCatalogue.bLam, length_portWordAt_flatAddr (Cat := Cat) (ws := r.program) hq false]; rfl

theorem readoutPairs_off_add (r : Record) : ∀ (d p off : ℕ),
    Record.readoutPairs Cat r p d off = (Record.readoutPairs Cat r p d 0).map fun ij => (ij.1 + off, ij.2 + off)
  | 0, _, _ => rfl
  | d + 1, p, off => by
    simp only [Record.readoutPairs]
    split
    · next l x _ =>
      split
      · next dx z _ =>
        rw [readoutPairs_off_add r d z (off + Record.itemLen Cat r dx),
          readoutPairs_off_add r d z (0 + Record.itemLen Cat r dx)]
        simp only [List.map_append, List.map_map, Nat.zero_add]
        congr 1
        · refine List.map_congr_left fun i hi => ?_
          have := List.mem_range.mp hi
          simp only [Function.comp_apply, Prod.mk.injEq]; omega
        · refine List.map_congr_left fun i _ => ?_
          simp only [Function.comp_apply, Prod.mk.injEq]; omega
      · rfl
    · rfl

/-- **The places of a listed readout with absorbed crossings are its letters, backwards**: two places are partners
exactly when their letters are bent to each other, and a place goes to a marker exactly when its letter is bent to
none. -/
theorem readoutPart_pairs {r : Record} (hB : Backward r.program) : ∀ (d p : ℕ), p < r.program.length →
    ReadoutShape r.program d p →
    (∀ j, j < Record.itemLen Cat r p → ∀ j', readoutPart Cat r.program d p j = some j' →
      j' < Record.itemLen Cat r p ∧
      ((Record.itemLen Cat r p - 1 - j, Record.itemLen Cat r p - 1 - j') ∈ Record.readoutPairs Cat r p d 0 ∨
       (Record.itemLen Cat r p - 1 - j', Record.itemLen Cat r p - 1 - j) ∈ Record.readoutPairs Cat r p d 0)) ∧
    (∀ j, j < Record.itemLen Cat r p → readoutPart Cat r.program d p j = none →
      ∀ ij ∈ Record.readoutPairs Cat r p d 0, Record.itemLen Cat r p - 1 - j ≠ ij.1 ∧
        Record.itemLen Cat r p - 1 - j ≠ ij.2) ∧
    (∀ i i', (i, i') ∈ Record.readoutPairs Cat r p d 0 → i < Record.itemLen Cat r p ∧ i' < Record.itemLen Cat r p ∧
      readoutPart Cat r.program d p (Record.itemLen Cat r p - 1 - i) = some (Record.itemLen Cat r p - 1 - i'))
  | 0, p, _, _ => ⟨fun j _ j' h => by simp [readoutPart] at h, fun _ _ _ ij h => by simp [Record.readoutPairs] at h,
      fun _ _ h => by simp [Record.readoutPairs] at h⟩
  | d + 1, p, hp, hsh => by
    obtain ⟨x0, z0, hs, hx, hz, hw, hr⟩ := (readoutShape_succ r.program d p).mp hsh
    -- the nodes of the split
    have hs' := hs
    unfold readoutSplit at hs'
    split at hs'
    · next l x hpl =>
      split at hs'
      · next dx z hl =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hs'
        obtain ⟨rfl, rfl⟩ := hs'
        obtain ⟨hwp, hlp, hxp⟩ := word_cat_backward hB hp hpl
        obtain ⟨hwl, hdl, hzl⟩ := word_cat_backward hB (by omega) hl
        obtain ⟨ih₁, ih₂, ih₃⟩ := readoutPart_pairs hB d z hz hr
        set Lx := Record.itemLen Cat r x with hLx
        set Lz := Record.itemLen Cat r z with hLz
        set Ldx := Record.itemLen Cat r dx with hLdx
        set N := Record.itemLen Cat r p with hN
        have hlen : ∀ w : Word, (Cat.flatW w).length = (w.flatMap Cat.wl).length := fun _ => rfl
        have hNx : N = Lx + Lz + Lx := by
          simp only [hN, hLx, hLz, Record.itemLen, hlen, hw, List.flatMap_append, List.length_append]
          have := lamW_dual (Cat := Cat) (r.program.word x)
          simp only [lamW] at this
          rw [this]
        have hNd : N = Ldx + Lz + Lx := by
          simp only [hN, hLx, hLz, hLdx, Record.itemLen, hlen, hwp, hwl, List.flatMap_append, List.length_append]
        have hbx : Cat.bLam r.program x = Lx := (itemLen_eq_bLam hx).symm
        have hbz : readoutLen Cat r.program d z = Lz := by
          rw [readoutLen_of_shape d z hz hr]; exact (itemLen_eq_bLam hz).symm
        have hpairs : Record.readoutPairs Cat r p (d + 1) 0 =
            ((List.range Lx).map fun i => (i, N - 1 - i)) ++
              (Record.readoutPairs Cat r z d 0).map fun ij => (ij.1 + Lx, ij.2 + Lx) := by
          simp only [Record.readoutPairs, nodeAt, hpl, hl]
          rw [readoutPairs_off_add r d z]
          congr 1
          · refine List.map_congr_left fun i _ => ?_
            simp only [Prod.mk.injEq, Nat.zero_add, true_and]; omega
          · refine List.map_congr_left fun ij _ => ?_
            simp only [Nat.zero_add, Prod.mk.injEq]; omega
        have hpart : ∀ j, readoutPart Cat r.program (d + 1) p j =
            if j < Lx then some (2 * Lx + Lz - 1 - j)
            else if j < Lx + Lz then (readoutPart Cat r.program d z (j - Lx)).map (· + Lx)
            else some (2 * Lx + Lz - 1 - j) := by
          intro j
          simp only [readoutPart, hs, hbx, hbz]
        rw [hpairs]
        clear_value Lx Lz Ldx N
        have hzlt : ∀ ij ∈ Record.readoutPairs Cat r z d 0, ij.1 < Lz ∧ ij.2 < Lz := fun ij h =>
          ⟨(ih₃ ij.1 ij.2 h).1, (ih₃ ij.1 ij.2 h).2.1⟩
        refine ⟨fun j hj j' h => ?_, fun j hj h => ?_, fun i i' h => ?_⟩
        · rw [hpart] at h
          by_cases h1 : j < Lx
          · simp only [h1, ↓reduceIte, Option.some.injEq] at h
            subst h
            refine ⟨by omega, Or.inr (List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_range.mpr h1, ?_⟩))⟩
            simp only [Prod.mk.injEq, and_true]
            omega
          · by_cases h2 : j < Lx + Lz
            · simp only [h1, h2, ↓reduceIte] at h
              obtain ⟨j'', hj'', rfl⟩ := Option.map_eq_some_iff.mp h
              obtain ⟨hlt, hor⟩ := ih₁ (j - Lx) (by omega) j'' hj''
              refine ⟨by omega, ?_⟩
              rcases hor with hm | hm
              · refine Or.inl (List.mem_append_right _ (List.mem_map.mpr ⟨_, hm, ?_⟩))
                simp only [Prod.mk.injEq, and_true, true_and]; omega
              · refine Or.inr (List.mem_append_right _ (List.mem_map.mpr ⟨_, hm, ?_⟩))
                simp only [Prod.mk.injEq, and_true, true_and]; omega
            · simp only [h1, h2, ↓reduceIte, Option.some.injEq] at h
              subst h
              refine ⟨by omega, Or.inl (List.mem_append_left _ (List.mem_map.mpr ⟨N - 1 - j, List.mem_range.mpr (by omega), ?_⟩))⟩
              simp only [Prod.mk.injEq, and_true, true_and]; omega
        · rw [hpart] at h
          by_cases h1 : j < Lx
          · simp [h1] at h
          · by_cases h2 : j < Lx + Lz
            · simp only [h1, h2, ↓reduceIte, Option.map_eq_none_iff] at h
              have ih := ih₂ (j - Lx) (by omega) h
              intro ij hij
              rcases List.mem_append.mp hij with hm | hm
              · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
                have := List.mem_range.mp hi
                simp only; omega
              · obtain ⟨ij', hij', rfl⟩ := List.mem_map.mp hm
                have := ih ij' hij'
                simp only; omega
            · simp [h1, h2] at h
        · rcases List.mem_append.mp h with hm | hm
          · obtain ⟨i₀, hi₀, he⟩ := List.mem_map.mp hm
            simp only [Prod.mk.injEq] at he
            obtain ⟨rfl, rfl⟩ := he
            have := List.mem_range.mp hi₀
            refine ⟨by omega, by omega, ?_⟩
            rw [hpart, if_neg (by omega), if_neg (by omega)]
            congr 1; omega
          · obtain ⟨ij', hij', he⟩ := List.mem_map.mp hm
            simp only [Prod.mk.injEq] at he
            obtain ⟨rfl, rfl⟩ := he
            obtain ⟨a1, a2, a3⟩ := ih₃ ij'.1 ij'.2 hij'
            refine ⟨by omega, by omega, ?_⟩
            rw [hpart, if_neg (by omega), if_pos (by omega)]
            rw [show N - 1 - (ij'.1 + Lx) - Lx = Lz - 1 - ij'.1 by omega, a3]
            simp only [Option.map_some, Option.some.injEq]; omega
      · simp at hs'
    · simp at hs'

/-! ## The places of the map of a tree -/

section Slots

variable (Cat)

/-- **The letters of the items of a tree**, in contour order: the key, the side code and the letter of each letter
of the datum of the string of each item. -/
def treeSlots (r : Record) (t : RTree) : List (ℕ × ℕ × ℕ) :=
  t.ritems.flatMap fun it => (List.range (Record.itemLen Cat r it.node)).map fun k => (it.key, it.sideCode, k)

/-- **Two letters of the items of a tree joined in the tree**: the near letter `k` and the far letter `|W| - 1 - k` of
a crossing, or two letters of a readout leaf bent to each other. -/
def TJoin (r : Record) (t : RTree) (a b : ℕ × ℕ × ℕ) : Prop :=
  (∃ κ p, (κ, p) ∈ t.crossingsKN ∧ ∃ k, k < Record.itemLen Cat r p ∧
    ((a = (κ, 0, k) ∧ b = (κ, 1, Record.itemLen Cat r p - 1 - k)) ∨
     (a = (κ, 1, Record.itemLen Cat r p - 1 - k) ∧ b = (κ, 0, k)))) ∨
  (∃ κ p d, (κ, p, d) ∈ t.readoutsKND ∧ ∃ i i', a = (κ, 2, i) ∧ b = (κ, 2, i') ∧
    ((i, i') ∈ Record.readoutPairs Cat r p d 0 ∨ (i', i) ∈ Record.readoutPairs Cat r p d 0))

/-- **A letter of the items of a tree at an end**: a letter of the string of a listed readout, bent to none. -/
def TEnd (r : Record) (t : RTree) (a : ℕ × ℕ × ℕ) : Prop :=
  ∃ κ p d, (κ, p, d) ∈ t.readoutsKND ∧ ∃ k, a = (κ, 2, k) ∧ k < Record.itemLen Cat r p ∧
    ∀ ij ∈ Record.readoutPairs Cat r p d 0, k ≠ ij.1 ∧ k ≠ ij.2

mutual
/-- The nodes of a tree lie on the program and its readout leaves are split. -/
def SlotOK (r : Record) : RTree → Prop
  | .equality cs => SlotOKF r cs
  | .crossing _ p _ c => p < r.program.length ∧ SlotOK r c
  | .readout _ _ p d => p < r.program.length ∧ ReadoutShape r.program d p
  | .corner _ => True

/-- The nodes of a forest lie on the program and its readout leaves are split. -/
def SlotOKF (r : Record) : RForest → Prop
  | .nil => True
  | .cons t rest => SlotOK r t ∧ SlotOKF r rest
end

variable {Cat}

theorem getD_rev_append {α : Type} (A B : List α) (j : ℕ) (x : α) :
    (A ++ B).reverse.getD j x = if j < B.length then B.reverse.getD j x else A.reverse.getD (j - B.length) x := by
  rw [List.reverse_append]
  simp only [List.getD_eq_getElem?_getD]
  split
  · next h => rw [List.getElem?_append_left (by simpa using h)]
  · next h => rw [List.getElem?_append_right (by simp; omega)]; simp

theorem getD_rev_range {α : Type} (N j : ℕ) (f : ℕ → α) (x : α) (hj : j < N) :
    ((List.range N).map f).reverse.getD j x = f (N - 1 - j) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_reverse (by simpa using hj)]
  simp [List.getElem?_range (show N - 1 - j < N by omega)]

theorem length_rev_range {α : Type} (N : ℕ) (f : ℕ → α) : ((List.range N).map f).reverse.length = N := by simp

end Slots


section SlotsMap

variable {r : Record}

theorem treeSlots_crossing (κ p : ℕ) (inv : Bool) (c : RTree) :
    treeSlots Cat r (.crossing κ p inv c) = (List.range (Record.itemLen Cat r p)).map (fun k => (κ, 0, k)) ++
      (treeSlots Cat r c ++ (List.range (Record.itemLen Cat r p)).map (fun k => (κ, 1, k))) := by
  simp [treeSlots, RTree.ritems, List.flatMap_append, RItem.sideCode, nearSide, farSide]

theorem treeSlots_readout (κ k p d : ℕ) :
    treeSlots Cat r (.readout κ k p d) = (List.range (Record.itemLen Cat r p)).map (fun k => (κ, 2, k)) := by
  simp [treeSlots, RTree.ritems, RItem.sideCode, readSide]

theorem treeSlots_cons (t : RTree) (rest : RForest) :
    treeSlots Cat r (.equality (.cons t rest)) = treeSlots Cat r t ++ treeSlots Cat r (.equality rest) := by
  simp [treeSlots, RTree.ritems, RForest.ritems, List.flatMap_append]

theorem TJoin.mono {t t' : RTree} (hc : ∀ x ∈ t.crossingsKN, x ∈ t'.crossingsKN)
    (hr : ∀ x ∈ t.readoutsKND, x ∈ t'.readoutsKND) {a b : ℕ × ℕ × ℕ} (h : TJoin Cat r t a b) :
    TJoin Cat r t' a b := by
  rcases h with ⟨κ, p, hm, rest⟩ | ⟨κ, p, d, hm, rest⟩
  · exact Or.inl ⟨κ, p, hc _ hm, rest⟩
  · exact Or.inr ⟨κ, p, d, hr _ hm, rest⟩

theorem TEnd.mono {t t' : RTree} (hr : ∀ x ∈ t.readoutsKND, x ∈ t'.readoutsKND) {a : ℕ × ℕ × ℕ}
    (h : TEnd Cat r t a) : TEnd Cat r t' a := by
  obtain ⟨κ, p, d, hm, rest⟩ := h
  exact ⟨κ, p, d, hr _ hm, rest⟩

/-- The pairing of the places of a tree map, against the letters of its items read backwards. -/
def SlotsSpec (r : Record) (t : RTree) : Prop :=
  (treeSlots Cat r t).length = mapTreeLen Cat r.program t ∧
  ∀ j, j < mapTreeLen Cat r.program t →
    (∀ j', mapTreePart Cat r.program t j = some j' → j' < mapTreeLen Cat r.program t ∧
      TJoin Cat r t ((treeSlots Cat r t).reverse.getD j (0, 0, 0)) ((treeSlots Cat r t).reverse.getD j' (0, 0, 0))) ∧
    (mapTreePart Cat r.program t j = none → TEnd Cat r t ((treeSlots Cat r t).reverse.getD j (0, 0, 0)))

mutual
/-- **The map of a tree pairs its places as the tree joins the letters of its items**, read backwards; a place
goes to a marker exactly at a letter of a listed readout. -/
theorem mapTreePart_slots (hB : Backward r.program) : ∀ t : RTree, SlotOK r t → SlotsSpec (Cat := Cat) r t
  | .equality cs, h => mapForestPart_slots hB cs h
  | .crossing κ p inv c, h => by
    obtain ⟨hp, hc⟩ := h
    obtain ⟨ihl, ihp⟩ := mapTreePart_slots hB c hc
    have hL := itemLen_eq_bLam (Cat := Cat) hp
    have hpart : ∀ j, mapTreePart Cat r.program (.crossing κ p inv c) j =
        crossPart (Cat.bLam r.program p) (mapTreeLen Cat r.program c) (mapTreePart Cat r.program c) j := fun j => rfl
    have hlen : mapTreeLen Cat r.program (.crossing κ p inv c) =
        Cat.bLam r.program p + mapTreeLen Cat r.program c + Cat.bLam r.program p := rfl
    have hsl : (treeSlots Cat r (.crossing κ p inv c)).length =
        Cat.bLam r.program p + mapTreeLen Cat r.program c + Cat.bLam r.program p := by
      rw [treeSlots_crossing]; simp only [List.length_append, List.length_map, List.length_range, ihl]; omega
    have hget : ∀ j, j < Cat.bLam r.program p + mapTreeLen Cat r.program c + Cat.bLam r.program p →
        (treeSlots Cat r (.crossing κ p inv c)).reverse.getD j (0, 0, 0) =
        if j < Cat.bLam r.program p then (κ, 1, Record.itemLen Cat r p - 1 - j)
        else if j < Cat.bLam r.program p + mapTreeLen Cat r.program c then
          (treeSlots Cat r c).reverse.getD (j - Cat.bLam r.program p) (0, 0, 0)
        else (κ, 0, Record.itemLen Cat r p - 1 - (j - Cat.bLam r.program p - mapTreeLen Cat r.program c)) := by
      intro j hj
      rw [treeSlots_crossing, getD_rev_append, getD_rev_append]
      simp only [List.length_append, List.length_map, List.length_range, ihl]
      by_cases h1 : j < Cat.bLam r.program p
      · rw [if_pos (by omega), if_pos (by omega), if_pos h1, getD_rev_range _ _ _ _ (by omega)]
      · rw [if_neg h1]
        by_cases h2 : j < Cat.bLam r.program p + mapTreeLen Cat r.program c
        · rw [if_pos (by omega), if_neg (by omega), if_pos h2]
          congr 1; omega
        · rw [if_neg (by omega), if_neg h2, getD_rev_range _ _ _ _ (by omega)]
          congr 2; omega
    have hsub : ∀ x ∈ c.crossingsKN, x ∈ (RTree.crossing κ p inv c).crossingsKN := fun x hx => by
      simp [RTree.crossingsKN, hx]
    have hsubr : ∀ x ∈ c.readoutsKND, x ∈ (RTree.crossing κ p inv c).readoutsKND := fun x hx => by
      simpa [RTree.readoutsKND] using hx
    have hmem : (κ, p) ∈ (RTree.crossing κ p inv c).crossingsKN := by simp [RTree.crossingsKN]
    refine ⟨by rw [hsl, hlen], fun j hj => ?_⟩
    rw [hlen] at hj ⊢
    rw [hpart]
    refine ⟨fun j' hj' => ?_, fun hj' => ?_⟩
    · unfold crossPart at hj'
      by_cases h1 : j < Cat.bLam r.program p
      · rw [if_pos h1, Option.some.injEq] at hj'
        subst hj'
        refine ⟨by omega, ?_⟩
        rw [hget j hj, hget _ (by omega), if_pos h1, if_neg (by omega), if_neg (by omega)]
        exact Or.inl ⟨κ, p, hmem, j, by omega, Or.inr ⟨rfl, by congr 2; omega⟩⟩
      · by_cases h2 : j < Cat.bLam r.program p + mapTreeLen Cat r.program c
        · rw [if_neg h1, if_pos h2] at hj'
          obtain ⟨j'', hj'', rfl⟩ := Option.map_eq_some_iff.mp hj'
          obtain ⟨hlt, hjn⟩ := (ihp (j - Cat.bLam r.program p) (by omega)).1 j'' hj''
          refine ⟨by omega, ?_⟩
          rw [hget j hj, hget _ (by omega), if_neg h1, if_pos h2, if_neg (by omega), if_pos (by omega),
            show j'' + Cat.bLam r.program p - Cat.bLam r.program p = j'' by omega]
          exact hjn.mono hsub hsubr
        · rw [if_neg h1, if_neg h2, Option.some.injEq] at hj'
          subst hj'
          refine ⟨by omega, ?_⟩
          rw [hget j hj, hget _ (by omega), if_neg h1, if_neg h2, if_pos (by omega)]
          refine Or.inl ⟨κ, p, hmem, Record.itemLen Cat r p - 1 - (j - Cat.bLam r.program p - mapTreeLen Cat r.program c),
            by omega, Or.inl ⟨rfl, ?_⟩⟩
          congr 2; omega
    · unfold crossPart at hj'
      by_cases h1 : j < Cat.bLam r.program p
      · rw [if_pos h1] at hj'; cases hj'
      · by_cases h2 : j < Cat.bLam r.program p + mapTreeLen Cat r.program c
        · rw [if_neg h1, if_pos h2, Option.map_eq_none_iff] at hj'
          rw [hget j hj, if_neg h1, if_pos h2]
          exact ((ihp (j - Cat.bLam r.program p) (by omega)).2 hj').mono hsubr
        · rw [if_neg h1, if_neg h2] at hj'; cases hj'
  | .readout κ k p d, h => by
    obtain ⟨hp, hsh⟩ := h
    obtain ⟨r₁, r₂, -⟩ := readoutPart_pairs (Cat := Cat) hB d p hp hsh
    have hN : readoutLen Cat r.program d p = Record.itemLen Cat r p := by
      rw [readoutLen_of_shape d p hp hsh, itemLen_eq_bLam hp]
    have hmem : (κ, p, d) ∈ (RTree.readout κ k p d).readoutsKND := by simp [RTree.readoutsKND]
    refine ⟨by rw [treeSlots_readout]; simp [mapTreeLen, hN], fun j hj => ?_⟩
    simp only [mapTreeLen, hN] at hj
    simp only [mapTreeLen, mapTreePart, hN]
    rw [treeSlots_readout, getD_rev_range _ _ _ _ hj]
    refine ⟨fun j' hj' => ?_, fun hj' => ?_⟩
    · obtain ⟨hlt, hor⟩ := r₁ j hj j' hj'
      refine ⟨hlt, ?_⟩
      rw [getD_rev_range _ _ _ _ hlt]
      exact Or.inr ⟨κ, p, d, hmem, _, _, rfl, rfl, hor⟩
    · exact ⟨κ, p, d, hmem, _, rfl, by omega, r₂ j hj hj'⟩
  | .corner _, _ => ⟨by simp [treeSlots, RTree.ritems, mapTreeLen], fun j hj => by simp [mapTreeLen] at hj⟩

/-- **The map of a forest pairs its places as the forest joins the letters of its items.** -/
theorem mapForestPart_slots (hB : Backward r.program) : ∀ cs : RForest, SlotOKF r cs →
    SlotsSpec (Cat := Cat) r (.equality cs)
  | .nil, _ => ⟨by simp [treeSlots, RTree.ritems, RForest.ritems, mapTreeLen, mapForestLen],
      fun j hj => by simp [mapTreeLen, mapForestLen] at hj⟩
  | .cons t rest, h => by
    obtain ⟨ht, hr⟩ := h
    obtain ⟨tl, tp⟩ := mapTreePart_slots hB t ht
    obtain ⟨rl, rp⟩ := mapForestPart_slots hB rest hr
    set nt := mapTreeLen Cat r.program t
    set nr := mapTreeLen Cat r.program (.equality rest)
    have hlen : mapTreeLen Cat r.program (.equality (.cons t rest)) = nr + nt := rfl
    have hget : ∀ j, (treeSlots Cat r (.equality (.cons t rest))).reverse.getD j (0, 0, 0) =
        if j < nr then (treeSlots Cat r (.equality rest)).reverse.getD j (0, 0, 0)
        else (treeSlots Cat r t).reverse.getD (j - nr) (0, 0, 0) := by
      intro j; rw [treeSlots_cons, getD_rev_append, rl]
    have hpart : ∀ j, mapTreePart Cat r.program (.equality (.cons t rest)) j =
        if j < nr then mapTreePart Cat r.program (.equality rest) j
        else (mapTreePart Cat r.program t (j - nr)).map (· + nr) := fun j => rfl
    have hcT : ∀ x ∈ t.crossingsKN, x ∈ (RTree.equality (.cons t rest)).crossingsKN := fun x hx => by
      simp [RTree.crossingsKN, RForest.crossingsKN, hx]
    have hrT : ∀ x ∈ t.readoutsKND, x ∈ (RTree.equality (.cons t rest)).readoutsKND := fun x hx => by
      simp [RTree.readoutsKND, RForest.readoutsKND, hx]
    have hcR : ∀ x ∈ (RTree.equality rest).crossingsKN, x ∈ (RTree.equality (.cons t rest)).crossingsKN :=
      fun x hx => by simp only [RTree.crossingsKN] at hx; simp [RTree.crossingsKN, RForest.crossingsKN, hx]
    have hrR : ∀ x ∈ (RTree.equality rest).readoutsKND, x ∈ (RTree.equality (.cons t rest)).readoutsKND :=
      fun x hx => by simp only [RTree.readoutsKND] at hx; simp [RTree.readoutsKND, RForest.readoutsKND, hx]
    refine ⟨by rw [treeSlots_cons, List.length_append, tl, rl, hlen]; omega, fun j hj => ?_⟩
    rw [hlen] at hj ⊢
    rw [hpart, hget]
    by_cases h1 : j < nr
    · simp only [h1, ↓reduceIte]
      obtain ⟨a, b⟩ := rp j h1
      refine ⟨fun j' hj' => ?_, fun hj' => (b hj').mono hrR⟩
      obtain ⟨hlt, hjn⟩ := a j' hj'
      refine ⟨by omega, ?_⟩
      rw [hget, if_pos hlt]
      exact hjn.mono hcR hrR
    · simp only [h1, ↓reduceIte]
      obtain ⟨a, b⟩ := tp (j - nr) (by omega)
      refine ⟨fun j' hj' => ?_, fun hj' => (b (Option.map_eq_none_iff.mp hj')).mono hrT⟩
      obtain ⟨j'', hj'', rfl⟩ := Option.map_eq_some_iff.mp hj'
      obtain ⟨hlt, hjn⟩ := a j'' hj''
      refine ⟨by omega, ?_⟩
      rw [hget, if_neg (by omega), show j'' + nr - nr = j'' by omega]
      exact hjn.mono hcT hrT
end

end SlotsMap

/-! ## The joins of a tree among the letters of a record -/

section Record

variable {K : RecordKit} {r : Record}

theorem tJoin_wLinked {t : RTree} (ht : t ∈ r.trees) {a b : ℕ × ℕ × ℕ} (h : TJoin Cat r t a b) :
    Record.WLinked Cat K r (.side a.1 a.2.1 a.2.2) (.side b.1 b.2.1 b.2.2) := by
  rcases h with ⟨κ, p, hm, k, hk, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ | ⟨κ, p, d, hm, i, i', rfl, rfl, hor⟩
  · have hc : (κ, p) ∈ Record.crossingItems r := List.mem_flatMap.mpr ⟨t, ht, hm⟩
    exact Relation.EqvGen.rel _ _ ⟨rfl, Or.inl ⟨p, hc, rfl, rfl, hk, rfl⟩⟩
  · have hc : (κ, p) ∈ Record.crossingItems r := List.mem_flatMap.mpr ⟨t, ht, hm⟩
    exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨rfl, Or.inl ⟨p, hc, rfl, rfl, hk, rfl⟩⟩)
  · have hc : (κ, p, d) ∈ Record.readoutItems r := List.mem_flatMap.mpr ⟨t, ht, hm⟩
    rcases hor with h1 | h1
    · exact Relation.EqvGen.rel _ _ ⟨rfl, Or.inr ⟨p, d, hc, rfl, rfl, h1⟩⟩
    · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨rfl, Or.inr ⟨p, d, hc, rfl, rfl, h1⟩⟩)

theorem tEnd_wEnd {t : RTree} (ht : t ∈ r.trees) {a : ℕ × ℕ × ℕ} (h : TEnd Cat r t a) :
    Record.WEnd Cat K r (.side a.1 a.2.1 a.2.2) := by
  obtain ⟨κ, p, d, hm, k, rfl, hk, hn⟩ := h
  exact ⟨p, d, List.mem_flatMap.mpr ⟨t, ht, hm⟩, rfl, hk, hn⟩

end Record

end SymPlGH.Paper.Section14Record
