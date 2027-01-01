module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveCupSub
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivReadings

/-!
# The letters of the readings after the subdivision of the contraction (Lemma 14.8)

The readings after the subdivision are the old readings with the moved interval taken out of the white face around
`z`, the far side of `K₀` in its place, and the moved interval with the near side of `K₀` put in the face of `ra`
after the stretch of `a`. This file turns such statements on the items of the readings into the statements on their
letters that `Record.CupSub` asks for (`slots_repl`, `slots_ins`, `slots_ins_repl`), and gives the items of the
white face (`W_items`) and of the face of `ra` (`ra_items`) from the darts of those faces.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-! ## From items to letters -/

section Slots

variable (g g' : RItem → List (ℕ × ℕ × ℕ))

theorem slots_repl {U M V : List RItem} {far : RItem} {Fr : List (ℕ × ℕ × ℕ)}
    (hU : U.flatMap g' = U.flatMap g) (hV : V.flatMap g' = V.flatMap g) (hF : g' far = Fr)
    (hM : (M.flatMap g).length = Fr.length) :
    (U ++ [far] ++ V).flatMap g' = replL (U.flatMap g).length Fr ((U ++ M ++ V).flatMap g) ∧
      (((U ++ M ++ V).flatMap g).drop (U.flatMap g).length).take Fr.length = M.flatMap g := by
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, hU, hV, hF]
  unfold replL
  refine ⟨?_, ?_⟩
  · have e : (U.flatMap g).length + Fr.length = (U.flatMap g ++ M.flatMap g).length := by simp [hM]
    rw [e, List.drop_left]
    simp only [List.append_assoc, List.take_left]
  · rw [List.append_assoc, List.drop_left, List.take_left' hM]

theorem slots_ins {P S M : List RItem} {near : RItem} {Nr : List (ℕ × ℕ × ℕ)}
    (hP : P.flatMap g' = P.flatMap g) (hS : S.flatMap g' = S.flatMap g) (hM : M.flatMap g' = M.flatMap g)
    (hN : g' near = Nr) :
    (P ++ M ++ [near] ++ S).flatMap g' = insL (P.flatMap g).length (M.flatMap g ++ Nr) ((P ++ S).flatMap g) := by
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, hP, hS, hM, hN]
  unfold insL
  rw [List.take_left, List.drop_left]
  simp only [List.append_assoc]

theorem replL_eq {α : Type} (X Y Z B : List α) (h : Y.length = B.length) :
    replL X.length B (X ++ Y ++ Z) = X ++ B ++ Z := by
  unfold replL
  have e : X.length + B.length = (X ++ Y).length := by simp [h]
  rw [e, List.drop_left]
  simp only [List.append_assoc, List.take_left]

theorem insL_eq {α : Type} (X Y B : List α) : insL X.length B (X ++ Y) = X ++ B ++ Y := by
  unfold insL; rw [List.take_left, List.drop_left]

/-- The cups before the moved interval in one face. -/
theorem slots_ins_repl_before {P S₁ M V : List RItem} {near far : RItem} {Nr Fr : List (ℕ × ℕ × ℕ)}
    (hP : P.flatMap g' = P.flatMap g) (hS : S₁.flatMap g' = S₁.flatMap g) (hV : V.flatMap g' = V.flatMap g)
    (hM : M.flatMap g' = M.flatMap g) (hN : g' near = Nr) (hF : g' far = Fr)
    (hML : (M.flatMap g).length = Fr.length) :
    (P ++ M ++ [near] ++ S₁ ++ [far] ++ V).flatMap g' =
      insL (P.flatMap g).length (M.flatMap g ++ Nr)
        (replL ((P ++ S₁).flatMap g).length Fr ((P ++ S₁ ++ M ++ V).flatMap g)) := by
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, hP, hS, hV, hM, hN, hF]
  rw [replL_eq _ _ _ _ hML, show P.flatMap g ++ S₁.flatMap g ++ Fr ++ V.flatMap g =
    P.flatMap g ++ (S₁.flatMap g ++ Fr ++ V.flatMap g) by simp only [List.append_assoc], insL_eq]
  simp only [List.append_assoc]

/-- The cups after the moved interval in one face. -/
theorem slots_ins_repl_after {U M V₁ V₂ : List RItem} {near far : RItem} {Nr Fr : List (ℕ × ℕ × ℕ)}
    (hU : U.flatMap g' = U.flatMap g) (hV₁ : V₁.flatMap g' = V₁.flatMap g) (hV₂ : V₂.flatMap g' = V₂.flatMap g)
    (hM : M.flatMap g' = M.flatMap g) (hN : g' near = Nr) (hF : g' far = Fr)
    (hML : (M.flatMap g).length = Fr.length) :
    (U ++ [far] ++ V₁ ++ M ++ [near] ++ V₂).flatMap g' =
      insL ((U.flatMap g).length + Fr.length + (V₁.flatMap g).length) (M.flatMap g ++ Nr)
        (replL (U.flatMap g).length Fr ((U ++ M ++ (V₁ ++ V₂)).flatMap g)) := by
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, hU, hV₁, hV₂, hM, hN, hF]
  rw [replL_eq _ _ _ _ hML]
  have e : (U.flatMap g).length + Fr.length + (V₁.flatMap g).length = (U.flatMap g ++ Fr ++ V₁.flatMap g).length := by
    simp only [List.length_append]
  rw [e, show U.flatMap g ++ Fr ++ (V₁.flatMap g ++ V₂.flatMap g) = (U.flatMap g ++ Fr ++ V₁.flatMap g) ++ V₂.flatMap g
    by simp only [List.append_assoc], insL_eq]
  simp only [List.append_assoc]

end Slots

/-! ## The items of the white face and of the face of `ra` -/

section Items

variable (F : ℕ → List RItem) (relab : RItem → RItem) (Lb rc ra z na nc : ℕ) (moved : List RItem) (K₀ Y : ℕ)

/-- The entries after the subdivision. -/
abbrev subEntry : ℕ → List RItem := m2Entry (fun i => (F i).map relab) Lb rc ra na nc moved K₀ Y

theorem flatMap_subE_old {l : List ℕ} (h : ∀ i ∈ l, i ≠ ra ∧ i ≠ Lb) :
    l.flatMap (subEntry F relab Lb rc ra na nc moved K₀ Y) = l.flatMap fun i => (F i).map relab :=
  List.flatMap_congr fun i hi => m2Entry_other _ _ _ _ _ _ _ _ _ (h i hi).2 (h i hi).1

variable {F relab Lb rc ra z na nc moved K₀ Y}

/-- **The old reading of the white face, re-labelled**: the moved interval between the items of `L b` and the items
of `R (L z)` after the stretch of `c`. -/
theorem W_rel {A B : List ℕ} (hmov : F z ++ (F rc).take nc = moved) (hid : moved.map relab = moved) :
    ((A ++ rc :: z :: Lb :: B).reverse.flatMap F).map relab =
      ((B.reverse.flatMap fun i => (F i).map relab) ++ (F Lb).map relab) ++ moved ++
        (((F rc).map relab).drop nc ++ (A.reverse.flatMap fun i => (F i).map relab)) := by
  have e : (F z).map relab ++ (F rc).map relab = moved ++ ((F rc).map relab).drop nc := by
    rw [← hid, ← hmov, List.map_append, List.map_take]
    conv_lhs => rw [← List.take_append_drop nc ((F rc).map relab)]
    simp only [List.append_assoc]
  simp only [List.reverse_append, List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.map_append, List.map_flatMap, List.singleton_append, List.append_assoc, List.nil_append]
  rw [← List.append_assoc ((F z).map relab), e]
  simp only [List.append_assoc]

/-- The darts of a nodup list apart from one of its darts. -/
theorem nodup_ne_of {l₁ l₂ : List ℕ} {a : ℕ} (h : (l₁ ++ a :: l₂).Nodup) :
    (∀ i ∈ l₁, i ≠ a) ∧ ∀ i ∈ l₂, i ≠ a := by
  refine ⟨fun i hi e => ?_, fun i hi e => ?_⟩
  · subst e; exact (List.nodup_append.mp h).2.2 i hi i List.mem_cons_self rfl
  · subst e; exact (List.nodup_cons.mp (List.nodup_append.mp h).2.1).1 hi

/-- **The reading of the white face after the subdivision**, when `ra` is not on it. -/
theorem W_rs_out {A B : List ℕ} (hnd : (A ++ Lb :: B).Nodup) (hra : ra ∉ A ++ Lb :: B) :
    (A ++ Lb :: B).reverse.flatMap (subEntry F relab Lb rc ra na nc moved K₀ Y) =
      ((B.reverse.flatMap fun i => (F i).map relab) ++ (F Lb).map relab) ++ [⟨K₀, some true, Y⟩] ++
        (((F rc).map relab).drop nc ++ (A.reverse.flatMap fun i => (F i).map relab)) := by
  obtain ⟨hA, hB⟩ := nodup_ne_of hnd
  have hraA : ∀ i ∈ A, i ≠ ra := fun i hi e => hra (e ▸ List.mem_append_left _ hi)
  have hraB : ∀ i ∈ B, i ≠ ra := fun i hi e => hra (e ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hi))
  have hLb : Lb ≠ ra := fun e => hra (e ▸ List.mem_append_right _ List.mem_cons_self)
  simp only [List.reverse_append, List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]
  rw [flatMap_subE_old F relab Lb rc ra na nc moved K₀ Y (fun i hi => ⟨hraB i (List.mem_reverse.mp hi), hB i
      (List.mem_reverse.mp hi)⟩),
    flatMap_subE_old F relab Lb rc ra na nc moved K₀ Y (fun i hi => ⟨hraA i (List.mem_reverse.mp hi), hA i
      (List.mem_reverse.mp hi)⟩)]
  simp only [subEntry, m2Entry_Lb _ _ _ _ _ _ _ _ _ hLb, List.map_drop, List.append_assoc]

/-- **The reading of the white face after the subdivision**, when `ra` comes before `L b` on it, read after. -/
theorem W_rs_B {A B₁ B₂ : List ℕ} (hnd : (A ++ Lb :: (B₁ ++ ra :: B₂)).Nodup) :
    (A ++ Lb :: (B₁ ++ ra :: B₂)).reverse.flatMap (subEntry F relab Lb rc ra na nc moved K₀ Y) =
      ((B₂.reverse.flatMap fun i => (F i).map relab) ++ ((F ra).map relab).take na) ++ moved ++
        [⟨K₀, some false, Y⟩] ++
        (((F ra).map relab).drop na ++ (B₁.reverse.flatMap fun i => (F i).map relab) ++ (F Lb).map relab) ++
        [⟨K₀, some true, Y⟩] ++
        (((F rc).map relab).drop nc ++ (A.reverse.flatMap fun i => (F i).map relab)) := by
  obtain ⟨hA, hB⟩ := nodup_ne_of hnd
  have hnd2 := List.nodup_cons.mp (List.nodup_append.mp hnd).2.1
  obtain ⟨hB₁, hB₂⟩ := nodup_ne_of hnd2.2
  have hLb : Lb ≠ ra := fun e => hnd2.1 (e ▸ List.mem_append_right _ List.mem_cons_self)
  have hAra : ∀ i ∈ A, i ≠ ra := fun i hi e => (List.nodup_append.mp hnd).2.2 i hi ra
    (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)) e
  have hB₁Lb : ∀ i ∈ B₁, i ≠ Lb := fun i hi e => hnd2.1 (e ▸ List.mem_append_left _ hi)
  have hB₂Lb : ∀ i ∈ B₂, i ≠ Lb := fun i hi e => hnd2.1 (e ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hi))
  simp only [List.reverse_append, List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]
  rw [flatMap_subE_old F relab Lb rc ra na nc moved K₀ Y (fun i hi => ⟨hB₂ i (List.mem_reverse.mp hi),
      hB₂Lb i (List.mem_reverse.mp hi)⟩),
    flatMap_subE_old F relab Lb rc ra na nc moved K₀ Y (fun i hi => ⟨hB₁ i (List.mem_reverse.mp hi),
      hB₁Lb i (List.mem_reverse.mp hi)⟩),
    flatMap_subE_old F relab Lb rc ra na nc moved K₀ Y (fun i hi => ⟨hAra i (List.mem_reverse.mp hi),
      hA i (List.mem_reverse.mp hi)⟩)]
  simp only [subEntry, m2Entry_Lb _ _ _ _ _ _ _ _ _ hLb, m2Entry_ra _ _ _ _ _ _ _ _ _ (Ne.symm hLb), List.map_drop,
    List.map_take, List.append_assoc]

/-- **The reading of the white face after the subdivision**, when `ra` comes after `R (L z)` on it, read before. -/
theorem W_rs_A {A₁ A₂ B : List ℕ} (hnd : ((A₁ ++ ra :: A₂) ++ Lb :: B).Nodup) :
    ((A₁ ++ ra :: A₂) ++ Lb :: B).reverse.flatMap (subEntry F relab Lb rc ra na nc moved K₀ Y) =
      ((B.reverse.flatMap fun i => (F i).map relab) ++ (F Lb).map relab) ++ [⟨K₀, some true, Y⟩] ++
        (((F rc).map relab).drop nc ++ (A₂.reverse.flatMap fun i => (F i).map relab) ++
          ((F ra).map relab).take na) ++ moved ++ [⟨K₀, some false, Y⟩] ++
        (((F ra).map relab).drop na ++ (A₁.reverse.flatMap fun i => (F i).map relab)) := by
  obtain ⟨hA, hB⟩ := nodup_ne_of hnd
  have hnd1 := (List.nodup_append.mp hnd).1
  obtain ⟨hA₁, hA₂⟩ := nodup_ne_of hnd1
  have hLb : Lb ≠ ra := fun e => hA ra (List.mem_append_right _ List.mem_cons_self) e.symm
  have hBra : ∀ i ∈ B, i ≠ ra := fun i hi e => (List.nodup_append.mp hnd).2.2 ra
    (List.mem_append_right _ List.mem_cons_self) i (List.mem_cons_of_mem _ hi) e.symm
  have hA₁Lb : ∀ i ∈ A₁, i ≠ Lb := fun i hi => hA i (List.mem_append_left _ hi)
  have hA₂Lb : ∀ i ∈ A₂, i ≠ Lb := fun i hi => hA i (List.mem_append_right _ (List.mem_cons_of_mem _ hi))
  simp only [List.reverse_append, List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]
  rw [flatMap_subE_old F relab Lb rc ra na nc moved K₀ Y (fun i hi => ⟨hBra i (List.mem_reverse.mp hi),
      hB i (List.mem_reverse.mp hi)⟩),
    flatMap_subE_old F relab Lb rc ra na nc moved K₀ Y (fun i hi => ⟨hA₂ i (List.mem_reverse.mp hi),
      hA₂Lb i (List.mem_reverse.mp hi)⟩),
    flatMap_subE_old F relab Lb rc ra na nc moved K₀ Y (fun i hi => ⟨hA₁ i (List.mem_reverse.mp hi),
      hA₁Lb i (List.mem_reverse.mp hi)⟩)]
  simp only [subEntry, m2Entry_Lb _ _ _ _ _ _ _ _ _ hLb, m2Entry_ra _ _ _ _ _ _ _ _ _ (Ne.symm hLb), List.map_drop,
    List.map_take, List.append_assoc]

/-- **The reading of the white face after the subdivision**, when `ra = L b` reads only the stretch of `a`. -/
theorem W_rs_Lb {A B : List ℕ} (hnd : (A ++ Lb :: B).Nodup) (hra : ra = Lb) (hna : na ≤ (F Lb).length) :
    (A ++ Lb :: B).reverse.flatMap (subEntry F relab Lb rc ra na nc moved K₀ Y) =
      ((B.reverse.flatMap fun i => (F i).map relab) ++ ((F Lb).map relab).take na) ++ moved ++
        [⟨K₀, some false, Y⟩] ++ ((F Lb).map relab).drop na ++
        [⟨K₀, some true, Y⟩] ++ (((F rc).map relab).drop nc ++ (A.reverse.flatMap fun i => (F i).map relab)) := by
  obtain ⟨hA, hB⟩ := nodup_ne_of hnd
  subst hra
  simp only [List.reverse_append, List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]
  rw [flatMap_subE_old F relab ra rc ra na nc moved K₀ Y (fun i hi => ⟨hB i (List.mem_reverse.mp hi),
      hB i (List.mem_reverse.mp hi)⟩),
    flatMap_subE_old F relab ra rc ra na nc moved K₀ Y (fun i hi => ⟨hA i (List.mem_reverse.mp hi),
      hA i (List.mem_reverse.mp hi)⟩)]
  simp only [subEntry]
  rw [m2Entry_raLb (fun i => (F i).map relab) ra rc ra na nc moved K₀ Y rfl (by simpa using hna)]
  simp only [List.map_drop, List.map_take, List.append_assoc]

/-- **The reading of the face of `ra` after the subdivision**, when `L b` is not on it and all its darts survive:
the moved interval and the near side of `K₀` after the items of the darts after `ra` and of the stretch of `a`. -/
theorem ra_rs {G : List ℕ} (hnd : G.Nodup) (hra : ra ∈ G) (hLb : Lb ∉ G) :
    G.reverse.flatMap (subEntry F relab Lb rc ra na nc moved K₀ Y) =
      (((G.drop (G.idxOf ra + 1)).reverse.flatMap fun i => (F i).map relab) ++ ((F ra).map relab).take na) ++
        moved ++ [⟨K₀, some false, Y⟩] ++
        (((F ra).map relab).drop na ++ ((G.take (G.idxOf ra)).reverse.flatMap fun i => (F i).map relab)) ∧
    G.reverse.flatMap (fun i => (F i).map relab) =
      (((G.drop (G.idxOf ra + 1)).reverse.flatMap fun i => (F i).map relab) ++ ((F ra).map relab).take na) ++
        (((F ra).map relab).drop na ++ ((G.take (G.idxOf ra)).reverse.flatMap fun i => (F i).map relab)) := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hra
  have hidx : (A ++ ra :: B).idxOf ra = A.length := by
    have hraA : ra ∉ A := fun h => (List.nodup_append.mp hnd).2.2 _ h _ List.mem_cons_self rfl
    rw [List.idxOf_append, if_neg hraA, List.idxOf_cons_self]; simp
  obtain ⟨hA, hB⟩ := nodup_ne_of hnd
  have hLA : ∀ i ∈ A, i ≠ Lb := fun i hi e => hLb (e ▸ List.mem_append_left _ hi)
  have hLB : ∀ i ∈ B, i ≠ Lb := fun i hi e => hLb (e ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hi))
  have hraLb : ra ≠ Lb := fun e => hLb (e ▸ List.mem_append_right _ List.mem_cons_self)
  have hdrop : (A ++ ra :: B).drop (A.length + 1) = B := by
    rw [show A.length + 1 = (A ++ [ra]).length by simp, show A ++ ra :: B = (A ++ [ra]) ++ B by simp,
      List.drop_left]
  rw [hidx, hdrop, List.take_left]
  refine ⟨?_, ?_⟩
  · simp only [List.reverse_append, List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    rw [flatMap_subE_old F relab Lb rc ra na nc moved K₀ Y (fun i hi => ⟨hB i (List.mem_reverse.mp hi),
        hLB i (List.mem_reverse.mp hi)⟩),
      flatMap_subE_old F relab Lb rc ra na nc moved K₀ Y (fun i hi => ⟨hA i (List.mem_reverse.mp hi),
        hLA i (List.mem_reverse.mp hi)⟩)]
    simp only [subEntry, m2Entry_ra _ _ _ _ _ _ _ _ _ hraLb, List.map_drop, List.map_take, List.append_assoc]
  · simp only [List.reverse_append, List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.append_assoc]
    rw [← List.append_assoc (((F ra).map relab).take na), List.take_append_drop]

end Items

end SymPlGH.Paper.Section14Record
