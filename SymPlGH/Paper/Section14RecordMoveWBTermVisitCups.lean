module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitContent
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitInvSpot

/-!
# The unshaded bigon on records: the cups placed in a content, read by names (Theorem 14.10, `The diagram`)

When the new reading of a face is made of single items and of the two sides of cups side by side (`CupBlocks`), the
cups of `T` placed at the letter positions of their first sides (`WBVisitKeys.cupPositions`) give the content that
reads, at the legs of the new reading, the old content at the legs of the single items, times one join of the two
sides of each cup (`insertCups_blocks`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- The cups of a reading made of single items and cups, in order. -/
def cupsOfBlocks (C : List (RItem × RItem)) : List RItem → List (RItem × RItem)
  | [] => []
  | [_] => []
  | a :: b :: rest =>
    if WBVisitKeys.inCups C a then (a, b) :: cupsOfBlocks C rest else cupsOfBlocks C (b :: rest)

/-- The letter positions of the first sides of the cups in a reading, shifted by `m`. -/
def blockPos (ws : WordProgram) (C : List (RItem × RItem)) : List RItem → ℕ → List ℕ
  | [], _ => []
  | [_], _ => []
  | a :: b :: rest, m =>
    if WBVisitKeys.inCups C a then m :: blockPos ws C rest (m + itemsLen ws [a, b])
    else blockPos ws C (b :: rest) (m + itemsLen ws [a])

theorem itemsLen_cons (ws : WordProgram) (a : RItem) (l : List RItem) :
    itemsLen ws (a :: l) = (ws.word a.node).length + itemsLen ws l := by simp [itemsLen]

theorem visit_readingLegs_length (ws : WordProgram) (nm : Naming) (l : List RItem) :
    (readingLegs ws nm l).length = itemsLen ws l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [readingLegs, List.flatMap_cons, List.length_append, RItem.legs, length_names] at ih ⊢
    rw [ih, itemsLen_cons]

/-- **The cups placed in a content read by names**: at the legs of a reading made of single items and cups (each cup
side of `|W|` letters), the cups of `W` placed at the positions of the first sides read the content at the legs of the
single items times the join of the sides of each cup. -/
theorem insertCups_blocks (ws : WordProgram) (nm : Naming) (W : Word) (C : List (RItem × RItem)) :
    ∀ (L : List RItem), CupBlocks C L → (∀ a ∈ L, WBVisitKeys.inCups C a = true → (ws.word a.node).length = W.length) →
    (∀ c ∈ C, ∀ c' ∈ C, c.2.ks ≠ c'.1.ks) →
    ∀ (pre : List ℕ) (x : NVal) (ℓ : ℕ → ℕ) (i : List ℕ),
      (NVal.insertCups W (blockPos ws C L pre.length) x).f (pre ++ (readingLegs ws nm L).map ℓ) i =
        x.f (pre ++ (readingLegs ws nm (L.filter fun it => !WBVisitKeys.inCups C it)).map ℓ) i *
          ((cupsOfBlocks C L).map fun c => joinVal (c.1.legs ws nm) (c.2.legs ws nm).reverse ℓ).prod := by
  intro L hL
  induction hL with
  | nil => intro _ _ pre x ℓ i; simp [blockPos, NVal.insertCups, cupsOfBlocks, readingLegs]
  | one a rest ha hrest ih =>
    intro hw hd pre x ℓ i
    have hfl : (a :: rest).filter (fun it => !WBVisitKeys.inCups C it) =
        a :: rest.filter (fun it => !WBVisitKeys.inCups C it) := by simp [List.filter_cons, ha]
    cases rest with
    | nil =>
      simp [blockPos, NVal.insertCups, cupsOfBlocks, readingLegs, ha]
    | cons b rest' =>
      have ih' := ih (fun a' ha' => hw a' (List.mem_cons_of_mem _ ha')) hd (pre ++ (a.legs ws nm).map ℓ) x ℓ i
      have hpos : blockPos ws C (a :: b :: rest') pre.length =
          blockPos ws C (b :: rest') (pre ++ (a.legs ws nm).map ℓ).length := by
        simp only [blockPos, ha, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_map, RItem.legs,
          length_names, itemsLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      have hcups : cupsOfBlocks C (a :: b :: rest') = cupsOfBlocks C (b :: rest') := by
        simp [cupsOfBlocks, ha]
      rw [hpos, hcups, hfl]
      have e₁ : pre ++ (readingLegs ws nm (a :: b :: rest')).map ℓ =
          pre ++ (a.legs ws nm).map ℓ ++ (readingLegs ws nm (b :: rest')).map ℓ := by
        simp [readingLegs, List.append_assoc]
      have e₂ : pre ++ (readingLegs ws nm (a :: (b :: rest').filter fun it => !WBVisitKeys.inCups C it)).map ℓ =
          pre ++ (a.legs ws nm).map ℓ ++
            (readingLegs ws nm ((b :: rest').filter fun it => !WBVisitKeys.inCups C it)).map ℓ := by
        simp [readingLegs, List.append_assoc]
      rw [e₁, e₂]
      exact ih'
  | cup a b rest c hc hac hbc hrest ih =>
    intro hw hd pre x ℓ i
    have haC : WBVisitKeys.inCups C a = true :=
      List.any_eq_true.mpr ⟨c, hc, by simp [hac]⟩
    have hbC : WBVisitKeys.inCups C b = true :=
      List.any_eq_true.mpr ⟨c, hc, by simp [hbc]⟩
    have hwa : (ws.word a.node).length = W.length := hw a List.mem_cons_self haC
    have hwb : (ws.word b.node).length = W.length := hw b (List.mem_cons_of_mem _ List.mem_cons_self) hbC
    set A := (a.legs ws nm).map ℓ with hA
    set B := (b.legs ws nm).map ℓ with hB
    have hla : A.length = W.length := by rw [hA, List.length_map, RItem.legs, length_names, hwa]
    have hlb : B.length = W.length := by rw [hB, List.length_map, RItem.legs, length_names, hwb]
    have ih' := ih (fun a' ha' => hw a' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha'))) hd
      (pre ++ A ++ B) (NVal.insertOut pre.length (NVal.cupOf W) x) ℓ i
    have hpos : blockPos ws C (a :: b :: rest) pre.length =
        pre.length :: blockPos ws C rest (pre ++ A ++ B).length := by
      simp only [blockPos, haC, ↓reduceIte, List.length_append, hla, hlb, itemsLen, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, Nat.add_zero, hwa, hwb]
      congr 2
      omega
    have hcups : cupsOfBlocks C (a :: b :: rest) = (a, b) :: cupsOfBlocks C rest := by
      simp [cupsOfBlocks, haC]
    have hfl : (a :: b :: rest).filter (fun it => !WBVisitKeys.inCups C it) =
        rest.filter (fun it => !WBVisitKeys.inCups C it) := by simp [List.filter_cons, haC, hbC]
    have e₁ : pre ++ (readingLegs ws nm (a :: b :: rest)).map ℓ = pre ++ A ++ B ++ (readingLegs ws nm rest).map ℓ := by
      simp [readingLegs, hA, hB, List.append_assoc]
    rw [hpos, hcups, hfl, e₁]
    simp only [NVal.insertCups]
    rw [ih']
    set Fr := (readingLegs ws nm (rest.filter fun it => !WBVisitKeys.inCups C it)).map ℓ
    have hcl : (NVal.cupOf W).tgt.length = A.length + B.length := by
      simp [NVal.cupOf, length_dualWord', hla, hlb]
    have d₁ : ((pre ++ A ++ B ++ Fr).drop pre.length).take (NVal.cupOf W).tgt.length = A ++ B := by
      rw [hcl, List.append_assoc, List.append_assoc, List.drop_left, ← List.append_assoc, List.take_left' (by simp)]
    have d₂ : (pre ++ A ++ B ++ Fr).take pre.length = pre := by
      rw [List.append_assoc, List.append_assoc, List.take_left]
    have d₃ : (pre ++ A ++ B ++ Fr).drop (pre.length + (NVal.cupOf W).tgt.length) = Fr := by
      rw [hcl, show pre.length + (A.length + B.length) = (pre ++ A ++ B).length by simp [Nat.add_assoc],
        List.drop_left]
    simp only [NVal.insertOut]
    rw [d₁, d₂, d₃]
    simp only [NVal.cupOf, List.map_cons, List.prod_cons, joinVal]
    rw [List.drop_left' hla, List.take_left' hla]
    have hj : (b.legs ws nm).reverse.map ℓ = B.reverse := by rw [hB, List.map_reverse]
    rw [hj]
    by_cases h : B = A.reverse
    · have h' : (a.legs ws nm).map ℓ = B.reverse := by rw [h, List.reverse_reverse]
      rw [if_pos ⟨trivial, h⟩, if_pos h']; ring
    · have h' : ¬ (a.legs ws nm).map ℓ = B.reverse := fun e' => h (by rw [← hA] at e'; rw [e', List.reverse_reverse])
      rw [if_neg (fun hh => h hh.2), if_neg h']; ring

/-- The positions of the first sides of the cups, from the indices of the reading, shifted by `m`. -/
def firstPos (ws : WordProgram) (C : List (RItem × RItem)) (L : List RItem) (m : ℕ) : List ℕ :=
  ((List.range L.length).filter fun j => C.any fun c => some c.1.ks == (L[j]?).map RItem.ks).map
    fun j => m + itemsLen ws (L.take j)

theorem firstPos_cons (ws : WordProgram) (C : List (RItem × RItem)) (a : RItem) (L : List RItem) (m : ℕ) :
    firstPos ws C (a :: L) m = (if C.any (fun c => c.1.ks == a.ks) then [m] else []) ++
      firstPos ws C L (m + (ws.word a.node).length) := by
  unfold firstPos
  rw [List.length_cons, List.range_succ_eq_map, List.filter_cons]
  have hf : (fun j => C.any fun c => some c.1.ks == ((a :: L)[j]?).map RItem.ks) ∘ Nat.succ =
      fun j => C.any fun c => some c.1.ks == (L[j]?).map RItem.ks := by
    funext j; simp
  rw [List.filter_map, hf]
  have h0 : (C.any fun c => some c.1.ks == ((a :: L)[0]?).map RItem.ks) = C.any (fun c => c.1.ks == a.ks) := by
    simp
  rw [h0]
  have hm : ((fun j => m + itemsLen ws ((a :: L).take j)) ∘ Nat.succ) =
      fun j => m + (ws.word a.node).length + itemsLen ws (L.take j) := by
    funext j; simp [itemsLen_cons, Nat.add_assoc]
  split
  · rw [List.map_cons, List.map_map, hm]; simp [itemsLen]
  · rw [List.map_map, hm]; simp

/-- **The positions of the cups placed in a reading made of single items and cups** are those of their first sides. -/
theorem firstPos_eq_blockPos (ws : WordProgram) (C : List (RItem × RItem))
    (hd : ∀ c ∈ C, ∀ c' ∈ C, c.2.ks ≠ c'.1.ks) :
    ∀ (L : List RItem), CupBlocks C L → ∀ m, firstPos ws C L m = blockPos ws C L m := by
  intro L hL
  induction hL with
  | nil => intro m; rfl
  | one a rest ha hrest ih =>
    intro m
    have hna : C.any (fun c => c.1.ks == a.ks) = false := by
      unfold WBVisitKeys.inCups at ha
      rw [List.any_eq_false] at ha ⊢
      intro c hc h'
      exact ha c hc (by simp_all)
    rw [firstPos_cons, hna, ih]
    cases rest with
    | nil => simp [blockPos, firstPos]
    | cons b rest' =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, blockPos, ha, itemsLen, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  | cup a b rest c hc hac hbc hrest ih =>
    intro m
    have hya : C.any (fun c => c.1.ks == a.ks) = true := List.any_eq_true.mpr ⟨c, hc, by simp [hac]⟩
    have hnb : C.any (fun c => c.1.ks == b.ks) = false := by
      rw [List.any_eq_false]
      intro c' hc' h'
      exact hd c hc c' hc' (by rw [← hbc]; exact (by simpa using h' : c'.1.ks = b.ks).symm)
    have haC : WBVisitKeys.inCups C a = true := List.any_eq_true.mpr ⟨c, hc, by simp [hac]⟩
    rw [firstPos_cons, firstPos_cons, hya, hnb, ih]
    simp only [↓reduceIte, Bool.false_eq_true, List.nil_append, List.singleton_append, blockPos, haC, itemsLen,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.add_assoc]

theorem cupPositions_eq_firstPos (r : Record) (C : List (RItem × RItem)) (L : List RItem) :
    WBVisitKeys.cupPositions r C L = firstPos r.program C L 0 := by
  simp [WBVisitKeys.cupPositions, firstPos]

/-! ## The value of a content after the visit, read by names -/

theorem cupsWord_length (W : Word) : ∀ (ps : List ℕ) (Y : Word),
    (cupsWord W ps Y).length = Y.length + 2 * W.length * ps.length
  | [], Y => by simp [cupsWord]
  | p :: ps, Y => by
    rw [cupsWord, cupsWord_length W ps]
    simp only [List.length_append, List.length_take, List.length_drop, length_dualWord', List.length_cons]
    rcases Nat.le_total p Y.length with h | h
    · rw [Nat.min_eq_left h]; ring_nf; omega
    · rw [Nat.min_eq_right h]; ring_nf; omega

theorem readingLegs_append' (ws : WordProgram) (nm : Naming) (a b : List RItem) :
    readingLegs ws nm (a ++ b) = readingLegs ws nm a ++ readingLegs ws nm b := by
  simp [readingLegs]

theorem readingLegs_rotate (ws : WordProgram) (nm : Naming) (O : List RItem) {k : ℕ} (hk : k ≤ O.length) :
    readingLegs ws nm (O.rotate k) = (readingLegs ws nm O).rotate (itemsLen ws (O.take k)) := by
  have e : readingLegs ws nm O = readingLegs ws nm (O.take k) ++ readingLegs ws nm (O.drop k) := by
    rw [← readingLegs_append', List.take_append_drop]
  rw [List.rotate_eq_drop_append_take hk, readingLegs_append', e, ← visit_readingLegs_length ws nm (O.take k),
    List.rotate_append_length_eq]

theorem blockPos_length (ws : WordProgram) (C : List (RItem × RItem)) :
    ∀ (L : List RItem), CupBlocks C L → ∀ m, (blockPos ws C L m).length = (cupsOfBlocks C L).length := by
  intro L hL
  induction hL with
  | nil => intro m; rfl
  | one a rest ha _ ih =>
    intro m
    cases rest with
    | nil => rfl
    | cons b rest' => simp only [blockPos, cupsOfBlocks, ha, Bool.false_eq_true, ↓reduceIte]; exact ih _
  | cup a b rest c hc hac _ _ ih =>
    intro m
    have haC : WBVisitKeys.inCups C a = true := List.any_eq_true.mpr ⟨c, hc, by simp [hac]⟩
    simp only [blockPos, cupsOfBlocks, haC, ↓reduceIte, List.length_cons]
    rw [ih]

theorem itemsLen_blocks (ws : WordProgram) (W : Word) (C : List (RItem × RItem)) :
    ∀ (L : List RItem), CupBlocks C L →
      (∀ a ∈ L, WBVisitKeys.inCups C a = true → (ws.word a.node).length = W.length) →
      itemsLen ws L = itemsLen ws (L.filter fun it => !WBVisitKeys.inCups C it) +
        2 * W.length * (cupsOfBlocks C L).length := by
  intro L hL
  induction hL with
  | nil => intro _; rfl
  | one a rest ha _ ih =>
    intro hw
    have ih' := ih fun a' ha' => hw a' (List.mem_cons_of_mem _ ha')
    have hc : cupsOfBlocks C (a :: rest) = cupsOfBlocks C rest := by
      cases rest with
      | nil => rfl
      | cons b rest' => simp [cupsOfBlocks, ha]
    simp only [List.filter_cons, ha, Bool.not_false, ↓reduceIte, itemsLen_cons, hc]
    omega
  | cup a b rest c hc hac hbc _ ih =>
    intro hw
    have haC : WBVisitKeys.inCups C a = true := List.any_eq_true.mpr ⟨c, hc, by simp [hac]⟩
    have hbC : WBVisitKeys.inCups C b = true := List.any_eq_true.mpr ⟨c, hc, by simp [hbc]⟩
    have ih' := ih fun a' ha' => hw a' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha'))
    have hwa := hw a List.mem_cons_self haC
    have hwb := hw b (List.mem_cons_of_mem _ List.mem_cons_self) hbC
    simp only [List.filter_cons, haC, hbC, Bool.not_true, Bool.false_eq_true, ↓reduceIte, itemsLen_cons,
      cupsOfBlocks, List.length_cons]
    rw [hwa, hwb, ih']
    ring

/-- **The content after the visit read by names** (proof of Theorem 14.10, `The diagram`): for a new reading `N`
whose start (read from the last item when a cup wraps) is made of single items and cups, whose single items, named
back by `unr`, are the old reading `O` rotated by `k` items, whose single items read the legs of their names back
renamed by `ren`, and whose cup sides have `|W|` letters, the value `NVal.visitVal` of the old content `v` (on the
letters of `O`) reads at the legs of `N` the old content at the renamed legs of `O`, times one join for each cup. -/
theorem visitVal_names (ws : WordProgram) (nm nm' : Naming) (W : Word) (C : List (RItem × RItem))
    (O N : List RItem) (unr : RItem → RItem) (ren : ℕ → ℕ) {k : ℕ} (hk : k ≤ O.length)
    (hA : ((WBVisitKeys.startReading C N).filter (fun it => !WBVisitKeys.inCups C it)).map unr = O.rotate k)
    (hB : CupBlocks C (WBVisitKeys.startReading C N))
    (hd : ∀ c ∈ C, ∀ c' ∈ C, c.2.ks ≠ c'.1.ks)
    (hw : ∀ a ∈ N, WBVisitKeys.inCups C a = true → (ws.word a.node).length = W.length)
    (hlegs : ∀ a ∈ N, WBVisitKeys.inCups C a = false → a.legs ws nm' = ((unr a).legs ws nm).map ren)
    (hwrap : WBVisitKeys.wraps C N = true → ∃ a ∈ N, N.getLast? = some a ∧ WBVisitKeys.inCups C a = true)
    (v : NVal) (hv : v.tgt.length = itemsLen ws O) (ℓ : ℕ → ℕ) :
    (NVal.visitVal W (itemsLen ws (O.take k)) (firstPos ws C (WBVisitKeys.startReading C N) 0)
        (WBVisitKeys.wraps C N) v).f ((readingLegs ws nm' N).map ℓ) [] =
      v.f (((readingLegs ws nm O).map ren).map ℓ) [] *
        ((cupsOfBlocks C (WBVisitKeys.startReading C N)).map
          fun c => joinVal (c.1.legs ws nm') (c.2.legs ws nm').reverse ℓ).prod := by
  set N'' := WBVisitKeys.startReading C N with hN''
  have hmemN : ∀ a ∈ N'', a ∈ N := by
    intro a ha
    rw [hN'', WBVisitKeys.startReading] at ha
    split at ha
    · exact (List.rotate_perm _ _).subset ha
    · exact ha
  have hw'' : ∀ a ∈ N'', WBVisitKeys.inCups C a = true → (ws.word a.node).length = W.length :=
    fun a ha h => hw a (hmemN a ha) h
  have hpos := firstPos_eq_blockPos ws C hd N'' hB 0
  rw [hpos]
  -- the single items read the renamed legs of the old reading
  have hsingle : (readingLegs ws nm' (N''.filter fun it => !WBVisitKeys.inCups C it)).map ℓ =
      ((((readingLegs ws nm O).rotate (itemsLen ws (O.take k))).map ren).map ℓ) := by
    have e₁ : readingLegs ws nm' (N''.filter fun it => !WBVisitKeys.inCups C it) =
        (readingLegs ws nm ((N''.filter fun it => !WBVisitKeys.inCups C it).map unr)).map ren := by
      unfold readingLegs
      rw [List.flatMap_map, List.map_flatMap]
      refine List.flatMap_congr fun a ha => ?_
      have ha' := List.mem_filter.mp ha
      exact hlegs a (hmemN a ha'.1) (by simpa using ha'.2)
    rw [e₁, hA, readingLegs_rotate ws nm O hk]
  -- the value before the cups at the single items
  set n := itemsLen ws (O.take k) with hn
  set M := ((readingLegs ws nm O).map ren).map ℓ with hMdef
  have hML : M.length = v.tgt.length := by rw [hMdef, List.length_map, List.length_map, hv, visit_readingLegs_length]
  have hle : n ≤ M.length := by
    rw [hML, hv, hn]
    have e : itemsLen ws O = itemsLen ws (O.take k) + itemsLen ws (O.drop k) := by
      conv_lhs => rw [← List.take_append_drop k O]
      simp [itemsLen]
    omega
  have hX : (NVal.rotateOut n v).f
      ((readingLegs ws nm' (N''.filter fun it => !WBVisitKeys.inCups C it)).map ℓ) [] = v.f M [] := by
    rw [hsingle]
    have e : (((readingLegs ws nm O).rotate n).map ren).map ℓ = M.rotate n := by
      simp only [hMdef, List.map_rotate]
    rw [e]
    simp only [NVal.rotateOut]
    rw [← hML, List.rotate_eq_drop_append_take hle]
    have hd₁ : (M.drop n).length = M.length - n := List.length_drop
    rw [← hd₁, List.drop_left, List.take_left, List.take_append_drop]
  -- the cups at the reading read from the start
  have hcups := insertCups_blocks ws nm' W C N'' hB hw'' hd [] (NVal.rotateOut n v) ℓ []
  simp only [List.nil_append, List.length_nil] at hcups
  rw [hX] at hcups
  unfold NVal.visitVal
  cases hwr : WBVisitKeys.wraps C N with
  | false =>
    have hN : N'' = N := by rw [hN'', WBVisitKeys.startReading, hwr]; rfl
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← hN]
    exact hcups
  | true =>
    simp only [↓reduceIte]
    obtain ⟨a, haN, hlast, haC⟩ := hwrap hwr
    have hN₀ : N.dropLast ++ [a] = N := List.dropLast_append_getLast? a (by rw [hlast]; rfl)
    set N₀ := N.dropLast
    have hN : N'' = a :: N₀ := by
      rw [hN'', WBVisitKeys.startReading, hwr, if_pos rfl]
      conv_lhs => rw [← hN₀]
      rw [show (N₀ ++ [a]).length - 1 = N₀.length by simp, List.rotate_append_length_eq]; rfl
    have hla : (a.legs ws nm').length = W.length := by rw [RItem.legs, length_names]; exact hw a haN haC
    -- the length of the value after the cups
    have hfl : itemsLen ws (N''.filter fun it => !WBVisitKeys.inCups C it) = itemsLen ws O := by
      rw [← visit_readingLegs_length ws nm', ← visit_readingLegs_length ws nm O]
      have := congrArg List.length hsingle
      simp only [List.length_map, List.length_rotate] at this
      exact this
    have hYl : (NVal.insertCups W (blockPos ws C N'' 0) (NVal.rotateOut n v)).tgt.length =
        (readingLegs ws nm' N'').length := by
      rw [NVal.insertCups_tgt, cupsWord_length, blockPos_length ws C N'' hB 0, visit_readingLegs_length,
        itemsLen_blocks ws W C N'' hB hw'', hfl]
      simp only [NVal.rotateOut, List.length_append, List.length_drop, List.length_take, hv]
      have : n ≤ itemsLen ws O := by rw [← hv, ← hML]; exact hle
      rw [Nat.min_eq_left this]; omega
    have hro : ∀ (y : NVal) (m : ℕ) (o : List ℕ), (NVal.rotateOut m y).f o [] =
        y.f (o.drop (y.tgt.length - m) ++ o.take (y.tgt.length - m)) [] := fun _ _ _ => rfl
    rw [hro, hYl]
    have eN : (readingLegs ws nm' N).map ℓ = (readingLegs ws nm' N₀).map ℓ ++ (a.legs ws nm').map ℓ := by
      conv_lhs => rw [← hN₀]
      simp [readingLegs]
    have eN'' : (readingLegs ws nm' N'').map ℓ = (a.legs ws nm').map ℓ ++ (readingLegs ws nm' N₀).map ℓ := by
      rw [hN]; simp [readingLegs]
    have hlen₀ : (readingLegs ws nm' N'').length - W.length = ((readingLegs ws nm' N₀).map ℓ).length := by
      rw [hN]; simp [readingLegs, hla]
    rw [eN, hlen₀, List.drop_left, List.take_left, ← eN'']
    exact hcups

end SymPlGH.Paper.Section14Record
