module

public import SymPlGH.Paper.Section14OpenUnmarkedVisitFacts
public import SymPlGH.Paper.Section14OpenUnmarkedGhostVisit

/-!
# Visits of ghosts dropped from a chain of visits (proof of Theorem 14.10, `The diagram`)

A chain of tagged visits (each visit with its edge and its two sides) is joined by the cups between consecutive visits
(`visitGapCups`). When some visits are visits of ghosts (each a single strip over an empty COPY vertex, whose cup joins
its second side to its first side reversed), summing over the sides of those visits with their cups and the cups of
the chain read in a face gives the cups of the chain without them, read in the face; a function of the names that
reads the entering side of the first visit or the leaving side of the last one reads instead the outer sides of the
chain without the ghosts (`renameLegs`). A ghost in the middle joins the cups on its two sides
(`sumVars_merge_cups`); a ghost at an end passes its outer side on to its neighbour.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-! ## Renaming and assignments -/

/-- The renaming of distinct legs `x` to `b`, read on the first leg. -/
theorem renameLegs_cons_self (a : ℕ) (x b : List ℕ) (c : ℕ) : renameLegs (a :: x) (c :: b) a = c := by
  simp [renameLegs]

theorem renameLegs_cons_of_ne {a n : ℕ} (x b : List ℕ) (c : ℕ) (h : n ≠ a) :
    renameLegs (a :: x) (c :: b) n = renameLegs x b n := by
  unfold renameLegs
  by_cases hx : n ∈ x
  · rw [ite_eq_left (List.mem_cons_of_mem _ hx), ite_eq_left hx, List.idxOf_cons_ne _ (Ne.symm h)]
    rfl
  · rw [ite_eq_right (by simp [h, hx]), ite_eq_right hx]

theorem renameLegs_of_not_mem {A : List ℕ} (B : List ℕ) {n : ℕ} (h : n ∉ A) : renameLegs A B n = n := by
  simp [renameLegs, h]

/-- **An assignment of the names `x` by the values of `b`** reads the names renamed from `x` to `b`. -/
theorem assign_map_eq_renameLegs (ℓ : ℕ → ℕ) :
    ∀ (x b : List ℕ) (base : ℕ → ℕ), x.Nodup → b.length = x.length → ∀ n,
      assign base x (b.map ℓ) n = if n ∈ x then ℓ (renameLegs x b n) else base n
  | [], [], base, _, _, n => by simp [assign]
  | a :: x, c :: b, base, hnd, hl, n => by
      have ha : a ∉ x := (List.nodup_cons.mp hnd).1
      simp only [List.map_cons, assign]
      rw [assign_map_eq_renameLegs ℓ x b _ (List.nodup_cons.mp hnd).2 (by simpa using hl) n]
      by_cases hn : n = a
      · subst hn
        rw [ite_eq_right ha, ite_eq_left List.mem_cons_self, renameLegs_cons_self, Function.update_self]
      · rw [renameLegs_cons_of_ne x b c hn, Function.update_of_ne hn]
        by_cases hx : n ∈ x
        · rw [ite_eq_left hx, ite_eq_left (List.mem_cons_of_mem _ hx)]
        · rw [ite_eq_right hx, ite_eq_right (by simp [hn, hx])]
  | [], _ :: _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, hl, _ => by simp at hl

/-- An assignment of the names `x` by the values of `b` is the renaming from `x` to `b`. -/
theorem assign_map_renameLegs (ℓ : ℕ → ℕ) {x b : List ℕ} (hnd : x.Nodup) (hl : b.length = x.length) :
    assign ℓ x (b.map ℓ) = ℓ ∘ renameLegs x b := by
  funext n
  rw [assign_map_eq_renameLegs ℓ x b ℓ hnd hl n]
  split
  · rfl
  · rename_i h; simp [Function.comp, renameLegs_of_not_mem b h]

/-! ## Indicators of joined names -/

theorem joinVal_swap (u v : List ℕ) (ℓ : ℕ → ℕ) : joinVal u v ℓ = joinVal v u ℓ := by
  unfold joinVal
  by_cases h : u.map ℓ = v.map ℓ
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

theorem joinVal_reverse_reverse (u v : List ℕ) (ℓ : ℕ → ℕ) : joinVal u.reverse v.reverse ℓ = joinVal u v ℓ := by
  unfold joinVal
  simp only [List.map_reverse, List.reverse_inj]

theorem joinVal_reverse_right (u v : List ℕ) (ℓ : ℕ → ℕ) : joinVal u v.reverse ℓ = joinVal u.reverse v ℓ := by
  rw [← joinVal_reverse_reverse u.reverse v, List.reverse_reverse]

/-- An indicator reads only its names. -/
theorem joinVal_congr_names {u v : List ℕ} {ℓ₁ ℓ₂ : ℕ → ℕ} (h : ∀ n ∈ u ++ v, ℓ₁ n = ℓ₂ n) :
    joinVal u v ℓ₁ = joinVal u v ℓ₂ := by
  unfold joinVal
  rw [List.map_congr_left fun n hn => h n (List.mem_append_left _ hn),
    List.map_congr_left fun n hn => h n (List.mem_append_right _ hn)]

/-! ## A ghost at the start of a chain -/

/-- **A ghost at the start passes its entering side on**: summing over the sides `x`, `y` of a ghost visit, its cup
joining `y` to `x` reversed and the cup joining `y` to the entering side `b` of the next visit reversed, a function
that reads `x` but not `y` reads `b` instead. -/
theorem sumVars_ghost_first (rng : ℕ → ℕ) {x y b : List ℕ} (F : (ℕ → ℕ) → ℂ) (ℓ : ℕ → ℕ)
    (hnd : (x ++ y).Nodup) (hb : ∀ n ∈ b, n ∉ x ++ y) (hx : x.length = b.length) (hy : y.length = b.length)
    (hrb : ∀ j (h : j < x.length), ℓ (b[j]'(by omega)) < rng x[j])
    (hry : x.reverse.map rng = y.map rng)
    (hF : ∀ ℓ₁ ℓ₂ : ℕ → ℕ, (∀ n, n ∉ y → ℓ₁ n = ℓ₂ n) → F ℓ₁ = F ℓ₂) :
    sumVars rng (x ++ y) (fun ℓ₁ => joinVal y x.reverse ℓ₁ * joinVal y b.reverse ℓ₁ * F ℓ₁) ℓ =
      F (ℓ ∘ renameLegs x b) := by
  have hxn : x.Nodup := (List.nodup_append.mp hnd).1
  have hyn : y.Nodup := (List.nodup_append.mp hnd).2.1
  have hxy : ∀ n ∈ x, n ∉ y := fun n hn hn' => (List.nodup_append.mp hnd).2.2 n hn n hn' rfl
  rw [sumVars_append]
  have inner : ∀ ℓ₁, Visits rng x ℓ ℓ₁ →
      sumVars rng y (fun ℓ₂ => joinVal y x.reverse ℓ₂ * joinVal y b.reverse ℓ₂ * F ℓ₂) ℓ₁ =
        joinVal b x ℓ₁ * F ℓ₁ := by
    intro ℓ₁ hv
    have e : ∀ ℓ₂, joinVal y x.reverse ℓ₂ * joinVal y b.reverse ℓ₂ * F ℓ₂ =
        joinVal x.reverse y ℓ₂ * (joinVal y b.reverse ℓ₂ * F ℓ₂) := fun ℓ₂ => by
      rw [joinVal_swap y x.reverse]; ring
    rw [sumVars_congr rng y _ _ ℓ₁ e, sumVars_joinVal rng y x.reverse _ ℓ₁ hyn
      (fun n hn hny => hxy n (List.mem_reverse.mp hn) hny) (by rw [List.length_reverse, hx, hy]) (fun j h => by
        have hj : j < x.reverse.length := by rw [List.length_reverse, hx, ← hy]; exact h
        have h₁ := hv.1 _ (List.mem_reverse.mp (List.getElem_mem hj))
        have h₂ : (x.reverse.map rng)[j]'(by simpa using hj) = (y.map rng)[j]'(by simpa using h) := by
          simp only [hry]
        simp only [List.getElem_map] at h₂
        rw [← h₂]; exact h₁)]
    have m₁ : y.map (assign ℓ₁ y (x.reverse.map ℓ₁)) = x.reverse.map ℓ₁ :=
      map_assign_self _ _ _ hyn (by rw [List.length_map, List.length_reverse, hx, hy])
    have kb : b.reverse.map (assign ℓ₁ y (x.reverse.map ℓ₁)) = b.reverse.map ℓ₁ :=
      List.map_congr_left fun n hn => assign_of_not_mem' _ _ _
        (fun h => hb n (List.mem_reverse.mp hn) (List.mem_append_right _ h))
    have hFa : F (assign ℓ₁ y (x.reverse.map ℓ₁)) = F ℓ₁ :=
      hF _ _ fun n hn => assign_of_not_mem' _ _ _ hn
    rw [hFa]
    congr 1
    unfold joinVal
    rw [m₁, kb]
    simp only [List.map_reverse, List.reverse_inj]
    by_cases h : x.map ℓ₁ = b.map ℓ₁
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  rw [sumVars_congr_on rng x _ _ ℓ inner, sumVars_joinVal rng x b _ ℓ hxn
    (fun n hn hnx => hb n hn (List.mem_append_left _ hnx)) hx.symm (fun j h => hrb j h)]
  rw [assign_map_renameLegs ℓ hxn hx.symm]

/-! ## A ghost at the end of a chain -/

/-- **A ghost at the end passes its leaving side on**: summing over the sides `x`, `y` of a ghost visit, the cup
joining the leaving side `a` of the visit before to `x` reversed and its cup joining `y` to `x` reversed, a function
that reads `y` but not `x` reads `a` instead. -/
theorem sumVars_ghost_last (rng : ℕ → ℕ) {a x y : List ℕ} (F : (ℕ → ℕ) → ℂ) (ℓ : ℕ → ℕ)
    (hnd : (x ++ y).Nodup) (ha : ∀ n ∈ a, n ∉ x ++ y) (hx : x.length = a.length) (hy : y.length = a.length)
    (hra : ∀ j (h : j < x.length), ℓ (a.reverse[j]'(by simp; omega)) < rng x[j])
    (hry : x.reverse.map rng = y.map rng)
    (hF : ∀ ℓ₁ ℓ₂ : ℕ → ℕ, (∀ n, n ∉ x → ℓ₁ n = ℓ₂ n) → F ℓ₁ = F ℓ₂) :
    sumVars rng (x ++ y) (fun ℓ₁ => joinVal a x.reverse ℓ₁ * joinVal y x.reverse ℓ₁ * F ℓ₁) ℓ =
      F (ℓ ∘ renameLegs y a) := by
  have hxn : x.Nodup := (List.nodup_append.mp hnd).1
  have hyn : y.Nodup := (List.nodup_append.mp hnd).2.1
  have hxy : ∀ n ∈ x, n ∉ y := fun n hn hn' => (List.nodup_append.mp hnd).2.2 n hn n hn' rfl
  rw [sumVars_append]
  -- the inner sum over `y` sets `y` to `x` reversed
  have inner : ∀ ℓ₁, Visits rng x ℓ ℓ₁ →
      sumVars rng y (fun ℓ₂ => joinVal a x.reverse ℓ₂ * joinVal y x.reverse ℓ₂ * F ℓ₂) ℓ₁ =
        joinVal a.reverse x ℓ₁ * F (assign ℓ₁ y (x.reverse.map ℓ₁)) := by
    intro ℓ₁ hv
    have e : ∀ ℓ₂, joinVal a x.reverse ℓ₂ * joinVal y x.reverse ℓ₂ * F ℓ₂ =
        joinVal x.reverse y ℓ₂ * (joinVal a x.reverse ℓ₂ * F ℓ₂) := fun ℓ₂ => by
      rw [joinVal_swap y x.reverse]; ring
    rw [sumVars_congr rng y _ _ ℓ₁ e, sumVars_joinVal rng y x.reverse _ ℓ₁ hyn
      (fun n hn hny => hxy n (List.mem_reverse.mp hn) hny) (by rw [List.length_reverse, hx, hy]) (fun j h => by
        have hj : j < x.reverse.length := by rw [List.length_reverse, hx, ← hy]; exact h
        have h₁ := hv.1 _ (List.mem_reverse.mp (List.getElem_mem hj))
        have h₂ : (x.reverse.map rng)[j]'(by simpa using hj) = (y.map rng)[j]'(by simpa using h) := by
          simp only [hry]
        simp only [List.getElem_map] at h₂
        rw [← h₂]; exact h₁)]
    congr 1
    rw [joinVal_reverse_right]
    exact joinVal_congr_names fun n hn => assign_of_not_mem' _ _ _ fun hy' => by
      rcases List.mem_append.mp hn with h | h
      · exact ha n (List.mem_reverse.mp h) (List.mem_append_right _ hy')
      · exact hxy n h hy'
  rw [sumVars_congr_on rng x _ _ ℓ inner, sumVars_joinVal rng x a.reverse _ ℓ hxn
    (fun n hn hnx => ha n (List.mem_reverse.mp hn) (List.mem_append_left _ hnx)) (by rw [List.length_reverse, hx])
    (fun j h => hra j h)]
  -- the leaving side `y` reads `a`
  set ℓ' := assign ℓ x (a.reverse.map ℓ) with hℓ'
  have m₁ : x.reverse.map ℓ' = a.map ℓ := by
    rw [List.map_reverse, map_assign_self _ _ _ hxn (by rw [List.length_map, List.length_reverse, hx]),
      List.map_reverse, List.reverse_reverse]
  rw [m₁]
  refine hF _ _ fun n hn => ?_
  have hyl : a.length = y.length := hy.symm
  rw [assign_map_eq_renameLegs ℓ y a ℓ' hyn hyl n]
  by_cases h : n ∈ y
  · rw [ite_eq_left h]; rfl
  · rw [ite_eq_right h, hℓ', assign_of_not_mem' _ _ _ hn]
    simp [Function.comp, renameLegs_of_not_mem a h]

/-! ## Renamings of lists of legs -/

/-- A list of legs renamed to itself is kept. -/
theorem renameLegs_self (A : List ℕ) (n : ℕ) : renameLegs A A n = n := by
  unfold renameLegs
  split
  · rename_i h
    rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem h), List.getElem_idxOf]
  · rfl

/-- The renaming at a member of distinct legs reads the leg at its position. -/
theorem renameLegs_getElem {A : List ℕ} (B : List ℕ) (hA : A.Nodup) (i : ℕ) (hi : i < A.length)
    (hB : i < B.length) : renameLegs A B A[i] = B[i] := by
  unfold renameLegs
  rw [ite_eq_left (List.getElem_mem hi), hA.idxOf_getElem i hi, List.getD_eq_getElem _ _ hB]

/-- **Two renamings in a row**: from `A` to `B`, then from `B` to `C`, is the renaming from `A` to `C`, at every leg
off `A` that is off `B`. -/
theorem renameLegs_comp {A B C : List ℕ} (hA : A.Nodup) (hB : B.Nodup) (hAB : A.length = B.length)
    (hBC : B.length = C.length) {n : ℕ} (hn : n ∉ A → n ∉ B) :
    renameLegs B C (renameLegs A B n) = renameLegs A C n := by
  by_cases h : n ∈ A
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
    rw [renameLegs_getElem B hA i hi (by omega), renameLegs_getElem C hA i hi (by omega),
      renameLegs_getElem C hB i (by omega) (by omega)]
  · rw [renameLegs_of_not_mem B h, renameLegs_of_not_mem C (hn h), renameLegs_of_not_mem C h]

/-- A renaming of `A ++ Y` to `B ++ Y` is the renaming of `A` to `B`, when `Y` is apart from `A`. -/
theorem renameLegs_append_same {A B Y : List ℕ} (hAB : A.length = B.length) (_hY : ∀ n ∈ Y, n ∉ A) (n : ℕ) :
    renameLegs (A ++ Y) (B ++ Y) n = renameLegs A B n := by
  unfold renameLegs
  by_cases hA : n ∈ A
  · rw [ite_eq_left (List.mem_append_left _ hA), ite_eq_left hA, List.idxOf_append, ite_eq_left hA,
      List.getD_eq_getElem _ _ (by rw [List.length_append, ← hAB]; have := List.idxOf_lt_length_of_mem hA; omega),
      List.getD_eq_getElem _ _ (by rw [← hAB]; exact List.idxOf_lt_length_of_mem hA),
      List.getElem_append_left (by rw [← hAB]; exact List.idxOf_lt_length_of_mem hA)]
  · rw [ite_eq_right hA]
    by_cases hYn : n ∈ Y
    · rw [ite_eq_left (List.mem_append_right _ hYn), List.idxOf_append, ite_eq_right hA,
        List.getD_eq_getElem _ _ (by rw [List.length_append, ← hAB]; have := List.idxOf_lt_length_of_mem hYn; omega),
        List.getElem_append_right (by rw [← hAB]; omega)]
      simp only [← hAB, Nat.add_sub_cancel]
      exact List.getElem_idxOf _
    · rw [ite_eq_right (by simp [hA, hYn])]

theorem renameLegs_same_append {A B Y : List ℕ} (hAB : A.length = B.length) (hY : ∀ n ∈ Y, n ∉ A) (_hYn : Y.Nodup)
    (n : ℕ) : renameLegs (Y ++ A) (Y ++ B) n = renameLegs A B n := by
  unfold renameLegs
  by_cases hYm : n ∈ Y
  · have hA : n ∉ A := hY n hYm
    rw [ite_eq_left (List.mem_append_left _ hYm), ite_eq_right hA, List.idxOf_append, ite_eq_left hYm,
      List.getD_eq_getElem _ _ (by rw [List.length_append]; have := List.idxOf_lt_length_of_mem hYm; omega),
      List.getElem_append_left (List.idxOf_lt_length_of_mem hYm), List.getElem_idxOf]
  · by_cases hA : n ∈ A
    · rw [ite_eq_left (List.mem_append_right _ hA), ite_eq_left hA, List.idxOf_append, ite_eq_right hYm,
        List.getD_eq_getElem _ _ (by rw [List.length_append, ← hAB]; have := List.idxOf_lt_length_of_mem hA; omega),
        List.getD_eq_getElem _ _ (by rw [← hAB]; exact List.idxOf_lt_length_of_mem hA),
        List.getElem_append_right (by omega)]
      simp only [Nat.add_sub_cancel]
    · rw [ite_eq_right (by simp [hA, hYm]), ite_eq_right hA]

/-! ## Chains of tagged visits -/

section Chain

variable {α : Type}

/-- The two sides of a tagged visit. -/
def visitSides (a : α × (List ℕ × List ℕ)) : List ℕ := a.2.1 ++ a.2.2

/-- **The cups of a chain read in a face**: the cups between consecutive visits whose later visit has its edge in
the face. -/
def faceCupsOf (P : α → Bool) (tg : List (α × (List ℕ × List ℕ))) : List (List ℕ × List ℕ) :=
  ((visitGapCups tg).filter fun c => P c.1).map Prod.snd

/-- The inner sides of a chain: all but the entering side of the first visit and the leaving side of the last. -/
def innerLegs (tg : List (α × (List ℕ × List ℕ))) : List ℕ := visitLegs (tg.map Prod.snd)

/-- The outer sides of a chain: the entering side of the first visit and the leaving side of the last. -/
def outerLegs (tg : List (α × (List ℕ × List ℕ))) : List ℕ := firstSide tg ++ lastSide tg

theorem visitGapCups_append_cons : ∀ (l₁ : List (α × (List ℕ × List ℕ))) (a : α × (List ℕ × List ℕ))
    (l₂ : List (α × (List ℕ × List ℕ))), visitGapCups (l₁ ++ a :: l₂) = visitGapCups (l₁ ++ [a]) ++ visitGapCups (a :: l₂)
  | [], a, l₂ => by simp [visitGapCups]
  | [b], a, l₂ => by simp [visitGapCups]
  | b :: c :: l₁, a, l₂ => by
      have ih := visitGapCups_append_cons (c :: l₁) a l₂
      simp only [List.cons_append] at ih ⊢
      simp only [visitGapCups, ih, List.cons_append]

theorem visitLegs_append_cons : ∀ (l₁ : List (List ℕ × List ℕ)) (a : List ℕ × List ℕ) (l₂ : List (List ℕ × List ℕ)),
    visitLegs (l₁ ++ a :: l₂) = visitLegs (l₁ ++ [a]) ++ visitLegs (a :: l₂)
  | [], a, l₂ => by simp [visitLegs]
  | [b], a, l₂ => by simp [visitLegs]
  | b :: c :: l₁, a, l₂ => by
      have ih := visitLegs_append_cons (c :: l₁) a l₂
      simp only [List.cons_append] at ih ⊢
      simp only [visitLegs, ih, List.append_assoc]

theorem faceCupsOf_append_cons (P : α → Bool) (l₁ : List (α × (List ℕ × List ℕ))) (a : α × (List ℕ × List ℕ))
    (l₂ : List (α × (List ℕ × List ℕ))) :
    faceCupsOf P (l₁ ++ a :: l₂) = faceCupsOf P (l₁ ++ [a]) ++ faceCupsOf P (a :: l₂) := by
  unfold faceCupsOf
  rw [visitGapCups_append_cons, List.filter_append, List.map_append]

theorem faceCupsOf_cons_cons (P : α → Bool) (a b : α × (List ℕ × List ℕ)) (l : List (α × (List ℕ × List ℕ))) :
    faceCupsOf P (a :: b :: l) = (if P b.1 then [(a.2.2, b.2.1.reverse)] else []) ++ faceCupsOf P (b :: l) := by
  simp only [faceCupsOf, visitGapCups, List.filter_cons]
  split <;> simp

theorem faceCupsOf_single (P : α → Bool) (a : α × (List ℕ × List ℕ)) : faceCupsOf P [a] = [] := rfl

theorem joinsVal_append (A B : List (List ℕ × List ℕ)) (ℓ : ℕ → ℕ) :
    joinsVal (A ++ B) ℓ = joinsVal A ℓ * joinsVal B ℓ := by
  simp [joinsVal, List.map_append, List.prod_append]

theorem joinsVal_cons (p : List ℕ × List ℕ) (A : List (List ℕ × List ℕ)) (ℓ : ℕ → ℕ) :
    joinsVal (p :: A) ℓ = joinVal p.1 p.2 ℓ * joinsVal A ℓ := by
  simp [joinsVal]

theorem joinsVal_nil (ℓ : ℕ → ℕ) : joinsVal [] ℓ = 1 := rfl

/-- The names of the cups of a chain read in a face are sides of the chain. -/
theorem mem_faceCupsOf_names (P : α → Bool) : ∀ (tg : List (α × (List ℕ × List ℕ))) {p : List ℕ × List ℕ},
    p ∈ faceCupsOf P tg → ∀ n ∈ p.1 ++ p.2, n ∈ tg.flatMap visitSides
  | [], p, hp, _, _ => by simp [faceCupsOf, visitGapCups] at hp
  | [_], p, hp, _, _ => by simp [faceCupsOf, visitGapCups] at hp
  | a :: b :: l, p, hp, n, hn => by
      rw [faceCupsOf_cons_cons] at hp
      rcases List.mem_append.mp hp with h | h
      · split at h
        · simp only [List.mem_singleton] at h
          subst h
          simp only [List.mem_append, List.mem_reverse] at hn
          simp only [List.flatMap_cons, List.mem_append, visitSides]
          tauto
        · simp at h
      · have := mem_faceCupsOf_names P (b :: l) h n hn
        rw [List.flatMap_cons] at this ⊢
        exact List.mem_append_right _ this

/-- The cups of a chain read in a face read only the sides of the chain. -/
theorem joinsVal_faceCupsOf_congr (P : α → Bool) (tg : List (α × (List ℕ × List ℕ))) {ℓ₁ ℓ₂ : ℕ → ℕ}
    (h : ∀ n ∈ tg.flatMap visitSides, ℓ₁ n = ℓ₂ n) :
    joinsVal (faceCupsOf P tg) ℓ₁ = joinsVal (faceCupsOf P tg) ℓ₂ := by
  unfold joinsVal
  congr 1
  refine List.map_congr_left fun p hp => joinVal_congr_names fun n hn => h n (mem_faceCupsOf_names P tg hp n hn)

theorem firstSide_cons (a : α × (List ℕ × List ℕ)) (l : List (α × (List ℕ × List ℕ))) :
    firstSide (a :: l) = a.2.1 := rfl

theorem lastSide_concat (l : List (α × (List ℕ × List ℕ))) (a : α × (List ℕ × List ℕ)) :
    lastSide (l ++ [a]) = a.2.2 := by
  simp [lastSide]

theorem firstSide_append_of_ne {l₁ : List (α × (List ℕ × List ℕ))} (h : l₁ ≠ []) (l₂ : List (α × (List ℕ × List ℕ))) :
    firstSide (l₁ ++ l₂) = firstSide l₁ := by
  cases l₁ with
  | nil => exact absurd rfl h
  | cons a l => rfl

theorem lastSide_append_cons (l₁ : List (α × (List ℕ × List ℕ))) (b : α × (List ℕ × List ℕ))
    (l₂ : List (α × (List ℕ × List ℕ))) : lastSide (l₁ ++ b :: l₂) = lastSide (b :: l₂) := by
  simp only [lastSide, List.getLast?_append, List.getLast?_cons]
  simp

/-- A member of a list whose images are distinct names has distinct names, apart from the names of the others. -/
theorem nodup_flatMap_mid {β : Type} (f : β → List ℕ) (l₁ : List β) (x : β) (l₂ : List β)
    (h : ((l₁ ++ x :: l₂).flatMap f).Nodup) :
    (f x).Nodup ∧ ∀ n ∈ f x, n ∉ (l₁ ++ l₂).flatMap f := by
  rw [List.flatMap_append, List.flatMap_cons] at h
  have h₁ := List.nodup_append.mp h
  have h₂ := List.nodup_append.mp h₁.2.1
  refine ⟨h₂.1, fun n hn hn' => ?_⟩
  rw [List.flatMap_append] at hn'
  rcases List.mem_append.mp hn' with h' | h'
  · exact h₁.2.2 n h' n (List.mem_append_left _ hn) rfl
  · exact h₂.2.2 n hn n h' rfl

/-- The sides of a member read in range when their range profile is that of a list read in range. -/
theorem lt_rng_of_map {rng : ℕ → ℕ} {u v : List ℕ} {ℓ : ℕ → ℕ} (huv : u.map rng = v.map rng)
    (hu : ∀ m ∈ u, ℓ m < rng m) (j : ℕ) (hj : j < v.length) (hj' : j < u.length) : ℓ u[j] < rng v[j] := by
  have h := congrArg (fun l => l[j]?) huv
  simp only [List.getElem?_map, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj', Option.map_some,
    Option.some.injEq] at h
  rw [← h]
  exact hu _ (List.getElem_mem hj')

theorem firstSide_sub : ∀ (l : List (α × (List ℕ × List ℕ))), ∀ n ∈ firstSide l, n ∈ l.flatMap visitSides
  | [], n, h => by simp [firstSide] at h
  | a :: l, n, h => by
      simp only [firstSide_cons] at h
      simp [visitSides, h]

theorem lastSide_sub (l : List (α × (List ℕ × List ℕ))) : ∀ n ∈ lastSide l, n ∈ l.flatMap visitSides := by
  intro n h
  rcases List.eq_nil_or_concat l with rfl | ⟨l', a, rfl⟩
  · simp [lastSide] at h
  · rw [List.concat_eq_append, lastSide_concat] at h
    simp [visitSides, h]

theorem firstSide_nodup : ∀ (l : List (α × (List ℕ × List ℕ))), (l.flatMap visitSides).Nodup → (firstSide l).Nodup
  | [], _ => by simp [firstSide]
  | a :: l, h => by
      rw [List.flatMap_cons] at h
      exact (List.nodup_append.mp (List.nodup_append.mp h).1).1

theorem visitLegs_mid (l₁ : List (List ℕ × List ℕ)) (a g b : List ℕ × List ℕ) (l₂ : List (List ℕ × List ℕ)) :
    ∀ n ∈ g.1 ++ g.2, n ∈ visitLegs (l₁ ++ a :: g :: b :: l₂) := by
  intro n hn
  rw [visitLegs_append_cons]
  refine List.mem_append_right _ ?_
  simp only [visitLegs, List.mem_append] at hn ⊢
  tauto

/-- The names of the cups of a chain without a visit read in a face are names of the cups of the chain, when the
visit and the next have their edges in the face. -/
theorem faceCupsOf_names_drop (P : α → Bool) (C₁ : List (α × (List ℕ × List ℕ))) (g : α × (List ℕ × List ℕ))
    (C₂ : List (α × (List ℕ × List ℕ))) (hPg : P g.1 = true) (hnext : ∀ b ∈ C₂.head?, P b.1 = true) :
    ∀ m ∈ (faceCupsOf P (C₁ ++ C₂)).flatMap (fun p => p.1 ++ p.2),
      m ∈ (faceCupsOf P (C₁ ++ g :: C₂)).flatMap (fun p => p.1 ++ p.2) := by
  intro m hm
  rcases List.eq_nil_or_concat C₁ with rfl | ⟨C₁', a, rfl⟩
  · cases C₂ with
    | nil => simp [faceCupsOf, visitGapCups] at hm
    | cons b R =>
      simp only [List.nil_append] at hm ⊢
      rw [faceCupsOf_cons_cons, List.flatMap_append]
      exact List.mem_append_right _ hm
  · rw [List.concat_eq_append] at hm ⊢
    cases C₂ with
    | nil =>
      rw [List.append_nil] at hm
      rw [show C₁' ++ [a] ++ [g] = C₁' ++ a :: [g] by simp, faceCupsOf_append_cons, List.flatMap_append]
      exact List.mem_append_left _ hm
    | cons b R =>
      have hPb : P b.1 = true := hnext b rfl
      rw [show C₁' ++ [a] ++ b :: R = C₁' ++ a :: b :: R by simp, faceCupsOf_append_cons, faceCupsOf_cons_cons,
        ite_eq_left hPb] at hm
      rw [show C₁' ++ [a] ++ g :: b :: R = C₁' ++ a :: g :: b :: R by simp, faceCupsOf_append_cons,
        faceCupsOf_cons_cons, ite_eq_left hPg, faceCupsOf_cons_cons, ite_eq_left hPb]
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append,
        List.mem_reverse] at hm ⊢
      tauto

/-- **One ghost visit dropped from a chain**: summing over the sides of a ghost visit `g` (its edge in the face, as
is the edge of the next visit) with its cup and the cups of the chain read in the face gives the cups of the chain
without `g` read in the face, and a function that reads no inner side of the chain reads the outer sides of the chain
renamed to those of the chain without `g`. -/
theorem sumVars_drop_one (rng : ℕ → ℕ) (P : α → Bool) (ws : List ℕ) (C₁ : List (α × (List ℕ × List ℕ)))
    (g : α × (List ℕ × List ℕ)) (C₂ : List (α × (List ℕ × List ℕ))) (Fx : (ℕ → ℕ) → ℂ) (ℓ : ℕ → ℕ)
    (hPg : P g.1 = true) (hnext : ∀ b ∈ C₂.head?, P b.1 = true) (hne : C₁ ++ C₂ ≠ [])
    (hnd : ((C₁ ++ g :: C₂).flatMap visitSides).Nodup)
    (hws : ∀ a ∈ C₁ ++ g :: C₂, a.2.1.map rng = ws.reverse ∧ a.2.2.map rng = ws)
    (hbase : ∀ m ∈ (faceCupsOf P (C₁ ++ g :: C₂)).flatMap (fun p => p.1 ++ p.2), m ∉ visitSides g → ℓ m < rng m)
    (hF : ∀ ℓ₁ ℓ₂ : ℕ → ℕ, (∀ m, m ∉ innerLegs (C₁ ++ g :: C₂) → ℓ₁ m = ℓ₂ m) → Fx ℓ₁ = Fx ℓ₂) :
    sumVars rng (visitSides g) (fun ℓ' => joinVal g.2.2 g.2.1.reverse ℓ' *
        joinsVal (faceCupsOf P (C₁ ++ g :: C₂)) ℓ' * Fx ℓ') ℓ =
      joinsVal (faceCupsOf P (C₁ ++ C₂)) ℓ *
        Fx (ℓ ∘ renameLegs (outerLegs (C₁ ++ g :: C₂)) (outerLegs (C₁ ++ C₂))) := by
  obtain ⟨hgnd, hgap⟩ := nodup_flatMap_mid visitSides C₁ g C₂ hnd
  have hgmem : g ∈ C₁ ++ g :: C₂ := by simp
  have hgx : g.2.1.length = ws.length := by
    have := congrArg List.length (hws g hgmem).1; simpa using this
  have hgy : g.2.2.length = ws.length := by
    have := congrArg List.length (hws g hgmem).2; simpa using this
  have hoff : ∀ a ∈ C₁ ++ C₂, ∀ n ∈ visitSides a, n ∉ visitSides g := fun a ha n hn hng =>
    hgap n hng (List.mem_flatMap.mpr ⟨a, ha, hn⟩)
  have hoffL : ∀ (C : List (α × (List ℕ × List ℕ))), (∀ a ∈ C, a ∈ C₁ ++ C₂) →
      ∀ n ∈ C.flatMap visitSides, n ∉ visitSides g := fun C hC n hn => by
    obtain ⟨a, ha, hna⟩ := List.mem_flatMap.mp hn
    exact hoff a (hC a ha) n hna
  have hws' : ∀ a ∈ C₁ ++ C₂, a.2.1.map rng = ws.reverse ∧ a.2.2.map rng = ws := fun a ha =>
    hws a (by
      rcases List.mem_append.mp ha with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have hlen1 : ∀ a ∈ C₁ ++ C₂, a.2.1.length = ws.length := fun a ha => by
    have := congrArg List.length (hws' a ha).1; simpa using this
  have hlen2 : ∀ a ∈ C₁ ++ C₂, a.2.2.length = ws.length := fun a ha => by
    have := congrArg List.length (hws' a ha).2; simpa using this
  have hJ : ∀ (C : List (α × (List ℕ × List ℕ))), (∀ a ∈ C, a ∈ C₁ ++ C₂) → ∀ ℓ₁ ℓ₂ : ℕ → ℕ,
      (∀ n, n ∉ visitSides g → ℓ₁ n = ℓ₂ n) → joinsVal (faceCupsOf P C) ℓ₁ = joinsVal (faceCupsOf P C) ℓ₂ :=
    fun C hC ℓ₁ ℓ₂ h => joinsVal_faceCupsOf_congr P C fun n hn => h n (hoffL C hC n hn)
  have hsx : ∀ n ∈ g.2.1, n ∈ visitSides g := fun n hn => List.mem_append_left _ hn
  have hsy : ∀ n ∈ g.2.2, n ∈ visitSides g := fun n hn => List.mem_append_right _ hn
  have hry : g.2.1.reverse.map rng = g.2.2.map rng := by
    rw [List.map_reverse, (hws g hgmem).1, (hws g hgmem).2, List.reverse_reverse]
  rcases List.eq_nil_or_concat C₁ with rfl | ⟨C₁', a, rfl⟩
  · cases C₂ with
    | nil => simp at hne
    | cons b R =>
      -- the ghost is the first visit
      have hbm : b ∈ ([] : List (α × (List ℕ × List ℕ))) ++ b :: R := by simp
      have hbR : ∀ x ∈ b :: R, x ∈ ([] : List (α × (List ℕ × List ℕ))) ++ b :: R := fun x hx => by simpa using hx
      have hPb : P b.1 = true := hnext b rfl
      have hb : ∀ n ∈ b.2.1, n ∉ g.2.1 ++ g.2.2 := fun n hn => hoff b hbm n (List.mem_append_left _ hn)
      have hyin : ∀ n ∈ g.2.2, n ∈ innerLegs ([] ++ g :: b :: R) := fun n hn => by
        simp only [List.nil_append, innerLegs, List.map_cons, visitLegs, List.mem_append]; exact Or.inl (Or.inl hn)
      simp only [List.nil_append] at hF hyin hbase ⊢
      have hgb : (g.2.2, b.2.1.reverse) ∈ faceCupsOf P (g :: b :: R) := by
        rw [faceCupsOf_cons_cons, ite_eq_left hPb]; simp
      rw [faceCupsOf_cons_cons, ite_eq_left hPb, List.singleton_append]
      have e : ∀ ℓ', joinVal g.2.2 g.2.1.reverse ℓ' * joinsVal ((g.2.2, b.2.1.reverse) :: faceCupsOf P (b :: R)) ℓ' *
          Fx ℓ' = joinVal g.2.2 g.2.1.reverse ℓ' * joinVal g.2.2 b.2.1.reverse ℓ' *
            (joinsVal (faceCupsOf P (b :: R)) ℓ' * Fx ℓ') := fun ℓ' => by rw [joinsVal_cons]; ring
      rw [sumVars_congr rng _ _ _ ℓ e]
      unfold visitSides
      rw [sumVars_ghost_first rng _ ℓ hgnd hb (by rw [hlen1 b hbm, hgx]) (by rw [hlen1 b hbm, hgy])
        (fun j h => lt_rng_of_map (by rw [(hws' b hbm).1, (hws g hgmem).1])
          (fun m hm => hbase m (List.mem_flatMap.mpr ⟨_, hgb, List.mem_append_right _ (List.mem_reverse.mpr hm)⟩)
            (hoff b hbm m (List.mem_append_left _ hm))) j h (by rw [hlen1 b hbm]; omega))
        hry
        (fun ℓ₁ ℓ₂ h => by
          rw [hJ (b :: R) hbR ℓ₁ ℓ₂ fun n hn => h n fun h' => hn (hsy n h'),
            hF ℓ₁ ℓ₂ fun m hm => h m fun h' => hm (hyin m h')])]
      rw [hJ (b :: R) hbR _ ℓ fun n hn => by
        simp only [Function.comp]
        exact congrArg ℓ (renameLegs_of_not_mem _ fun h' => hn (hsx n h'))]
      congr 2
      funext n
      simp only [Function.comp, outerLegs, firstSide_cons]
      rw [show lastSide (g :: b :: R) = lastSide (b :: R) from lastSide_append_cons [g] b R]
      rw [renameLegs_append_same (by rw [hlen1 b hbm, hgx]) fun m hm hm' =>
        hoffL (b :: R) hbR m (lastSide_sub _ m hm) (hsx m hm')]
  · rw [List.concat_eq_append] at *
    have ham : a ∈ C₁' ++ [a] ++ C₂ := by simp
    have hag : (a.2.2, g.2.1.reverse) ∈ faceCupsOf P (C₁' ++ [a] ++ g :: C₂) := by
      rw [show C₁' ++ [a] ++ g :: C₂ = C₁' ++ a :: g :: C₂ by simp, faceCupsOf_append_cons, faceCupsOf_cons_cons,
        ite_eq_left hPg]
      simp
    have hra : ∀ j (h : j < g.2.1.length), ℓ (a.2.2.reverse[j]'(by simp; rw [hlen2 a ham]; omega)) <
        rng (g.2.1[j]'h) := fun j h => lt_rng_of_map
      (by rw [List.map_reverse, (hws' a ham).2, (hws g hgmem).1])
      (fun m hm => hbase m (List.mem_flatMap.mpr ⟨_, hag, List.mem_append_left _ (List.mem_reverse.mp hm)⟩)
        (hoff a ham m (List.mem_append_right _ (List.mem_reverse.mp hm)))) j h
      (by simp; rw [hlen2 a ham]; omega)
    have ha : ∀ n ∈ a.2.2, n ∉ g.2.1 ++ g.2.2 := fun n hn => hoff a ham n (List.mem_append_right _ hn)
    have hC₁ : ∀ x ∈ C₁' ++ [a], x ∈ C₁' ++ [a] ++ C₂ := fun x hx => List.mem_append_left _ hx
    have hne₁ : C₁' ++ [a] ≠ [] := by simp
    cases C₂ with
    | nil =>
      -- the ghost is the last visit
      have hxin : ∀ n ∈ g.2.1, n ∈ innerLegs (C₁' ++ [a] ++ [g]) := fun n hn => by
        simp only [innerLegs, List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.singleton_append]
        rw [visitLegs_append_cons]
        simp [visitLegs, hn]
      have e₀ : C₁' ++ [a] ++ [g] = C₁' ++ a :: [g] := by simp
      have hc : faceCupsOf P (C₁' ++ [a] ++ [g]) = faceCupsOf P (C₁' ++ [a]) ++ [(a.2.2, g.2.1.reverse)] := by
        rw [e₀, faceCupsOf_append_cons P C₁' a [g], faceCupsOf_cons_cons P a g, ite_eq_left hPg, faceCupsOf_single,
          List.append_nil]
      rw [hc]
      have e : ∀ ℓ', joinVal g.2.2 g.2.1.reverse ℓ' * joinsVal (faceCupsOf P (C₁' ++ [a]) ++ [(a.2.2, g.2.1.reverse)]) ℓ' *
          Fx ℓ' = joinVal a.2.2 g.2.1.reverse ℓ' * joinVal g.2.2 g.2.1.reverse ℓ' *
            (joinsVal (faceCupsOf P (C₁' ++ [a])) ℓ' * Fx ℓ') := fun ℓ' => by
        rw [joinsVal_append, joinsVal_cons, joinsVal_nil]; ring
      rw [sumVars_congr rng _ _ _ ℓ e]
      unfold visitSides
      rw [sumVars_ghost_last rng _ ℓ hgnd ha (by rw [hlen2 a ham, hgx]) (by rw [hlen2 a ham, hgy]) hra hry
        (fun ℓ₁ ℓ₂ h => by
          rw [hJ _ hC₁ ℓ₁ ℓ₂ fun n hn => h n fun h' => hn (hsx n h'),
            hF ℓ₁ ℓ₂ fun m hm => h m fun h' => hm (hxin m h')])]
      rw [List.append_nil, hJ _ hC₁ _ ℓ fun n hn => by
        simp only [Function.comp]
        exact congrArg ℓ (renameLegs_of_not_mem _ fun h' => hn (hsy n h'))]
      congr 2
      funext n
      simp only [Function.comp, outerLegs]
      rw [firstSide_append_of_ne hne₁, lastSide_concat]
      rw [lastSide_concat]
      rw [renameLegs_same_append (by rw [hlen2 a ham, hgy])
        (fun m hm hm' => hoffL (C₁' ++ [a]) hC₁ m (firstSide_sub _ m hm) (hsy m hm'))
        (firstSide_nodup _ (by
          have := hnd
          rw [List.flatMap_append] at this
          exact (List.nodup_append.mp this).1))]
    | cons b R =>
      -- the ghost is in the middle
      have hbm : b ∈ C₁' ++ [a] ++ b :: R := by simp
      have hPb : P b.1 = true := hnext b rfl
      have hb : ∀ n ∈ b.2.1.reverse, n ∉ g.2.1 ++ g.2.2 := fun n hn =>
        hoff b hbm n (List.mem_append_left _ (List.mem_reverse.mp hn))
      have hbR : ∀ x ∈ b :: R, x ∈ C₁' ++ [a] ++ b :: R := fun x hx => List.mem_append_right _ hx
      have e₀ : C₁' ++ [a] ++ g :: b :: R = C₁' ++ a :: g :: b :: R := by simp
      have e₁ : C₁' ++ [a] ++ b :: R = C₁' ++ a :: b :: R := by simp
      have hin : ∀ n ∈ visitSides g, n ∈ innerLegs (C₁' ++ [a] ++ g :: b :: R) := fun n hn => by
        rw [e₀]
        simp only [innerLegs, List.map_append, List.map_cons]
        exact visitLegs_mid _ _ _ _ _ n hn
      have hc1 : faceCupsOf P (C₁' ++ a :: g :: b :: R) = faceCupsOf P (C₁' ++ [a]) ++
          ([(a.2.2, g.2.1.reverse)] ++ ([(g.2.2, b.2.1.reverse)] ++ faceCupsOf P (b :: R))) := by
        rw [faceCupsOf_append_cons P C₁' a, faceCupsOf_cons_cons P a g, ite_eq_left hPg, faceCupsOf_cons_cons P g b,
          ite_eq_left hPb]
      have hc2 : faceCupsOf P (C₁' ++ a :: b :: R) = faceCupsOf P (C₁' ++ [a]) ++
          ([(a.2.2, b.2.1.reverse)] ++ faceCupsOf P (b :: R)) := by
        rw [faceCupsOf_append_cons P C₁' a, faceCupsOf_cons_cons P a b, ite_eq_left hPb]
      rw [e₀, e₁, hc1, hc2]
      have e : ∀ ℓ', joinVal g.2.2 g.2.1.reverse ℓ' * joinsVal (faceCupsOf P (C₁' ++ [a]) ++
          ([(a.2.2, g.2.1.reverse)] ++ ([(g.2.2, b.2.1.reverse)] ++ faceCupsOf P (b :: R)))) ℓ' * Fx ℓ' =
          joinVal a.2.2 g.2.1.reverse ℓ' * joinVal g.2.2 g.2.1.reverse ℓ' * joinVal g.2.2 b.2.1.reverse ℓ' *
            (joinsVal (faceCupsOf P (C₁' ++ [a])) ℓ' * joinsVal (faceCupsOf P (b :: R)) ℓ' * Fx ℓ') := fun ℓ' => by
        simp only [joinsVal_append, List.singleton_append, joinsVal_cons]; ring
      rw [sumVars_congr rng _ _ _ ℓ e]
      unfold visitSides
      rw [sumVars_merge_cups rng _ ℓ hgnd ha hb (by rw [hlen2 a ham, hgx]) (by rw [hlen2 a ham, hgy]) hra hry
        (fun ℓ₁ h => by
          rw [hJ _ hC₁ ℓ₁ ℓ fun n hn => h n fun h' => hn h', hJ _ hbR ℓ₁ ℓ fun n hn => h n fun h' => hn h',
            hF ℓ₁ ℓ fun m hm => h m fun h' => hm (hin m h')])]
      simp only [joinsVal_append, List.singleton_append, joinsVal_cons]
      have hid : ℓ ∘ renameLegs (outerLegs (C₁' ++ a :: g :: b :: R)) (outerLegs (C₁' ++ a :: b :: R)) = ℓ := by
        have ho : outerLegs (C₁' ++ a :: g :: b :: R) = outerLegs (C₁' ++ a :: b :: R) := by
          unfold outerLegs
          rw [← e₀, ← e₁, firstSide_append_of_ne hne₁, firstSide_append_of_ne hne₁, lastSide_append_cons,
            lastSide_append_cons, show lastSide (g :: b :: R) = lastSide (b :: R) from lastSide_append_cons [g] b R]
        funext n
        simp only [Function.comp]
        rw [ho, renameLegs_self]
      rw [hid]
      ring

end Chain

/-! ## Inner and outer sides of a chain -/

theorem visitLegs_sub_insert (x : List ℕ × List ℕ) : ∀ (l₁ l₂ : List (List ℕ × List ℕ)),
    ∀ m ∈ visitLegs (l₁ ++ l₂), m ∈ visitLegs (l₁ ++ x :: l₂) := by
  intro l₁ l₂ m hm
  rcases List.eq_nil_or_concat l₁ with rfl | ⟨l₁', a, rfl⟩
  · cases l₂ with
    | nil => simp [visitLegs] at hm
    | cons b R => simp only [List.nil_append, visitLegs, List.mem_append] at hm ⊢; tauto
  · rw [List.concat_eq_append] at *
    cases l₂ with
    | nil =>
      rw [List.append_nil] at hm
      rw [List.append_assoc, List.singleton_append, visitLegs_append_cons]
      exact List.mem_append_left _ hm
    | cons b R =>
      rw [List.append_assoc, List.singleton_append, visitLegs_append_cons] at hm ⊢
      simp only [visitLegs, List.mem_append] at hm ⊢
      tauto

theorem visitLegs_sub_cons : ∀ (a : List ℕ × List ℕ) (l : List (List ℕ × List ℕ)),
    ∀ m ∈ visitLegs (a :: l), m ∈ a.2 ∨ m ∈ l.flatMap fun v => v.1 ++ v.2
  | a, [], m, hm => by simp [visitLegs] at hm
  | a, b :: l, m, hm => by
      simp only [visitLegs, List.mem_append] at hm
      rcases hm with (h | h) | h
      · exact Or.inl h
      · right; simp [h]
      · rcases visitLegs_sub_cons b l m h with h' | h'
        · right; simp [h']
        · right; simp only [List.flatMap_cons, List.mem_append]; exact Or.inr h'

theorem visitLegs_sub_concat : ∀ (l : List (List ℕ × List ℕ)) (z : List ℕ × List ℕ),
    ∀ m ∈ visitLegs (l ++ [z]), m ∈ (l.flatMap fun v => v.1 ++ v.2) ∨ m ∈ z.1
  | [], z, m, hm => by simp [visitLegs] at hm
  | [a], z, m, hm => by
      simp only [List.cons_append, List.nil_append, visitLegs, List.mem_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil] at hm ⊢
      tauto
  | a :: b :: l, z, m, hm => by
      simp only [List.cons_append, visitLegs, List.mem_append] at hm
      rcases hm with (h | h) | h
      · left; simp [h]
      · left; simp [h]
      · have := visitLegs_sub_concat (b :: l) z m (by simpa using h)
        rcases this with h' | h'
        · left; simp only [List.flatMap_cons, List.mem_append] at h' ⊢; tauto
        · right; exact h'

section ChainSides

variable {α : Type}

theorem flatMap_snd_sides (l : List (α × (List ℕ × List ℕ))) :
    ((l.map Prod.snd).flatMap fun v => v.1 ++ v.2) = l.flatMap visitSides := by
  simp only [List.flatMap_map]; rfl

theorem innerLegs_sub_insert (l₁ : List (α × (List ℕ × List ℕ))) (g : α × (List ℕ × List ℕ))
    (l₂ : List (α × (List ℕ × List ℕ))) : ∀ m ∈ innerLegs (l₁ ++ l₂), m ∈ innerLegs (l₁ ++ g :: l₂) := by
  intro m hm
  simp only [innerLegs, List.map_append, List.map_cons] at hm ⊢
  exact visitLegs_sub_insert g.2 _ _ m hm

/-- The outer sides of a chain are no inner sides. -/
theorem outer_not_inner (c : List (α × (List ℕ × List ℕ))) (hnd : (c.flatMap visitSides).Nodup) :
    ∀ m ∈ outerLegs c, m ∉ innerLegs c := by
  intro m hm hi
  rcases List.mem_append.mp hm with h | h
  · cases c with
    | nil => simp [firstSide] at h
    | cons a rest =>
      rw [firstSide_cons] at h
      simp only [innerLegs, List.map_cons] at hi
      rw [List.flatMap_cons] at hnd
      rcases visitLegs_sub_cons a.2 _ m hi with h' | h'
      · exact (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.2 m h m h' rfl
      · rw [flatMap_snd_sides] at h'
        exact (List.nodup_append.mp hnd).2.2 m (List.mem_append_left _ h) m h' rfl
  · rcases List.eq_nil_or_concat c with rfl | ⟨l, z, rfl⟩
    · simp [lastSide] at h
    · rw [List.concat_eq_append, lastSide_concat] at h
      rw [List.concat_eq_append] at hnd hi
      simp only [innerLegs, List.map_append, List.map_cons, List.map_nil] at hi
      rw [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hnd
      rcases visitLegs_sub_concat _ z.2 m hi with h' | h'
      · rw [flatMap_snd_sides] at h'
        exact (List.nodup_append.mp hnd).2.2 m h' m (List.mem_append_right _ h) rfl
      · exact (List.nodup_append.mp (List.nodup_append.mp hnd).2.1).2.2 m h' m h rfl

theorem lastSide_nodup (l : List (α × (List ℕ × List ℕ))) (h : (l.flatMap visitSides).Nodup) : (lastSide l).Nodup := by
  rcases List.eq_nil_or_concat l with rfl | ⟨l', z, rfl⟩
  · simp [lastSide]
  · rw [List.concat_eq_append, lastSide_concat]
    rw [List.concat_eq_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at h
    exact (List.nodup_append.mp (List.nodup_append.mp h).2.1).2.1

theorem outerLegs_nodup (c : List (α × (List ℕ × List ℕ))) (hnd : (c.flatMap visitSides).Nodup) :
    (outerLegs c).Nodup := by
  cases c with
  | nil => simp [outerLegs, firstSide, lastSide]
  | cons a rest =>
    unfold outerLegs
    rw [firstSide_cons]
    have hnd' := hnd
    rw [List.flatMap_cons] at hnd'
    rcases List.eq_nil_or_concat rest with rfl | ⟨r, z, rfl⟩
    · rw [show lastSide [a] = a.2.2 from lastSide_concat [] a]
      exact (List.nodup_append.mp hnd').1
    · rw [List.concat_eq_append] at hnd' ⊢
      rw [show a :: (r ++ [z]) = (a :: r) ++ [z] by simp, lastSide_concat]
      refine List.nodup_append.mpr ⟨(List.nodup_append.mp (List.nodup_append.mp hnd').1).1,
        (List.nodup_append.mp (by
          have := (List.nodup_append.mp hnd').2.1
          rw [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at this
          exact (List.nodup_append.mp this).2.1)).2.1, fun m hm m' hm' e => ?_⟩
      subst e
      exact (List.nodup_append.mp hnd').2.2 m (List.mem_append_left _ hm) m
        (by simp [visitSides, hm']) rfl

theorem firstSide_length {ws : List ℕ} {rng : ℕ → ℕ} {c : List (α × (List ℕ × List ℕ))} (hc : c ≠ [])
    (hws : ∀ a ∈ c, a.2.1.map rng = ws.reverse ∧ a.2.2.map rng = ws) : (firstSide c).length = ws.length := by
  cases c with
  | nil => exact absurd rfl hc
  | cons a l =>
    rw [firstSide_cons]
    have := congrArg List.length (hws a List.mem_cons_self).1
    simpa using this

theorem lastSide_length {ws : List ℕ} {rng : ℕ → ℕ} {c : List (α × (List ℕ × List ℕ))} (hc : c ≠ [])
    (hws : ∀ a ∈ c, a.2.1.map rng = ws.reverse ∧ a.2.2.map rng = ws) : (lastSide c).length = ws.length := by
  rcases List.eq_nil_or_concat c with rfl | ⟨l, z, rfl⟩
  · exact absurd rfl hc
  · rw [List.concat_eq_append, lastSide_concat]
    have := congrArg List.length (hws z (by simp)).2
    simpa using this

theorem renameLegs_mem {A B : List ℕ} (hAB : A.length ≤ B.length) {n : ℕ} (h : n ∈ A) : renameLegs A B n ∈ B := by
  unfold renameLegs
  rw [ite_eq_left h, List.getD_eq_getElem _ _ (by have := List.idxOf_lt_length_of_mem h; omega)]
  exact List.getElem_mem _

/-- The outer sides of a chain without one visit are outer or inner sides of the chain. -/
theorem outer_erase_sub (C₁ : List (α × (List ℕ × List ℕ))) (g : α × (List ℕ × List ℕ))
    (C₂ : List (α × (List ℕ × List ℕ))) :
    ∀ m ∈ outerLegs (C₁ ++ C₂), m ∈ outerLegs (C₁ ++ g :: C₂) ∨ m ∈ innerLegs (C₁ ++ g :: C₂) := by
  intro m hm
  unfold outerLegs at hm ⊢
  rcases List.mem_append.mp hm with h | h
  · rcases List.eq_nil_or_concat C₁ with rfl | ⟨C₁', a, rfl⟩
    · cases C₂ with
      | nil => simp [firstSide] at h
      | cons b R =>
        right
        simp only [List.nil_append, firstSide_cons] at h
        simp only [List.nil_append, innerLegs, List.map_cons, visitLegs, List.mem_append]
        exact Or.inl (Or.inr h)
    · left
      rw [List.concat_eq_append, firstSide_append_of_ne (l₁ := C₁' ++ [a]) (by simp)] at h
      rw [List.concat_eq_append, firstSide_append_of_ne (l₁ := C₁' ++ [a]) (by simp)]
      exact List.mem_append_left _ h
  · cases C₂ with
    | cons b R =>
      left
      rw [lastSide_append_cons] at h
      rw [lastSide_append_cons, show lastSide (g :: b :: R) = lastSide (b :: R) from lastSide_append_cons [g] b R]
      exact List.mem_append_right _ h
    | nil =>
      rcases List.eq_nil_or_concat C₁ with rfl | ⟨C₁', a, rfl⟩
      · simp [lastSide] at h
      · right
        rw [List.concat_eq_append, List.append_nil, lastSide_concat] at h
        simp only [List.concat_eq_append, innerLegs, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
          List.singleton_append]
        rw [visitLegs_append_cons]
        simp [visitLegs, h]

end ChainSides

/-! ## Every ghost visit dropped -/

section Flags

variable {α : Type}

theorem exists_last_flag {β : Type} : ∀ (fl : List (Bool × β)), (∃ f ∈ fl, f.1 = true) →
    ∃ f₁ g f₂, fl = f₁ ++ (true, g) :: f₂ ∧ ∀ f ∈ f₂, f.1 = false
  | [], h => by simp at h
  | f :: fl, h => by
      by_cases ht : ∃ f' ∈ fl, f'.1 = true
      · obtain ⟨f₁, g, f₂, e, hf₂⟩ := exists_last_flag fl ht
        exact ⟨f :: f₁, g, f₂, by rw [e]; rfl, hf₂⟩
      · simp only [not_exists, not_and] at ht
        obtain ⟨f', hf', hf't⟩ := h
        rcases List.mem_cons.mp hf' with rfl | hm
        · refine ⟨[], f'.2, fl, by rw [← hf't]; rfl, fun x hx => ?_⟩
          have := ht x hx
          cases hx' : x.1
          · rfl
          · exact absurd hx' this
        · exact absurd hf't (ht f' hm)

/-- **Every ghost visit of a chain dropped** (proof of Theorem 14.10): a chain of tagged visits, each flagged as a
ghost visit or not, the ghost visits all with their edges in the face and each followed by a visit with its edge in
the face. Summing over the sides of the ghost visits, their cups, the cups of the chain read in the face, and a
function that reads no inner side of the chain, gives the cups of the chain without the ghost visits read in the
face, and the function reading the outer sides of the chain renamed to those of the chain without the ghosts. -/
theorem sumVars_drop_ghosts (rng : ℕ → ℕ) (P : α → Bool) (ws : List ℕ) :
    ∀ (n : ℕ) (fl : List (Bool × (α × (List ℕ × List ℕ)))) (F : (ℕ → ℕ) → ℂ) (ℓ : ℕ → ℕ),
      (fl.filter (·.1)).length = n →
      (∀ f ∈ fl, f.1 = true → P f.2.1 = true) →
      (∀ l₁ f l₂, fl = l₁ ++ f :: l₂ → f.1 = true → ∀ f' ∈ l₂.head?, P f'.2.1 = true) →
      ((fl.filter fun f => !f.1).map Prod.snd) ≠ [] →
      ((fl.map Prod.snd).flatMap visitSides).Nodup →
      (∀ a ∈ fl.map Prod.snd, a.2.1.map rng = ws.reverse ∧ a.2.2.map rng = ws) →
      (∀ m ∈ (faceCupsOf P (fl.map Prod.snd)).flatMap (fun p => p.1 ++ p.2),
        m ∉ ((fl.filter (·.1)).map Prod.snd).flatMap visitSides → ℓ m < rng m) →
      (∀ ℓ₁ ℓ₂ : ℕ → ℕ, (∀ m, m ∉ innerLegs (fl.map Prod.snd) → ℓ₁ m = ℓ₂ m) → F ℓ₁ = F ℓ₂) →
      sumVars rng (((fl.filter (·.1)).map Prod.snd).flatMap visitSides)
        (fun ℓ' => (((fl.filter (·.1)).map Prod.snd).map fun a => joinVal a.2.2 a.2.1.reverse ℓ').prod *
          joinsVal (faceCupsOf P (fl.map Prod.snd)) ℓ' * F ℓ') ℓ =
      joinsVal (faceCupsOf P ((fl.filter fun f => !f.1).map Prod.snd)) ℓ *
        F (ℓ ∘ renameLegs (outerLegs (fl.map Prod.snd)) (outerLegs ((fl.filter fun f => !f.1).map Prod.snd))) := by
  intro n
  induction n with
  | zero =>
    intro fl F ℓ hn _ _ _ _ _ _ _
    have h0 : fl.filter (·.1) = [] := List.eq_nil_of_length_eq_zero hn
    have hk : fl.filter (fun f => !f.1) = fl := List.filter_eq_self.mpr fun f hf => by
      have : f.1 ≠ true := fun ht => by
        have := List.mem_filter.mpr ⟨hf, ht⟩
        rw [h0] at this; simp at this
      simpa using this
    rw [h0, hk]
    simp only [List.map_nil, List.flatMap_nil, List.prod_nil, one_mul, sumVars]
    congr 2
    funext m
    simp [renameLegs_self]
  | succ n ih =>
    intro fl F ℓ hn hP hnext hne hnd hws hbase hF
    obtain ⟨f₁, g, f₂, rfl, hf₂⟩ := exists_last_flag fl (by
      have : (fl.filter (·.1)) ≠ [] := fun h => by rw [h] at hn; simp at hn
      obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ this
      exact ⟨f, List.mem_of_mem_filter hf, by simpa using (List.mem_filter.mp hf).2⟩)
    have hf₂f : f₂.filter (·.1) = [] := List.filter_eq_nil_iff.mpr fun f hf => by simp [hf₂ f hf]
    have hgh : (f₁ ++ (true, g) :: f₂).filter (·.1) = f₁.filter (·.1) ++ [(true, g)] := by
      rw [List.filter_append, List.filter_cons, ite_eq_left rfl, hf₂f]
    have hgh' : (f₁ ++ f₂).filter (·.1) = f₁.filter (·.1) := by rw [List.filter_append, hf₂f, List.append_nil]
    have hkp : (f₁ ++ (true, g) :: f₂).filter (fun f => !f.1) = (f₁ ++ f₂).filter (fun f => !f.1) := by
      rw [List.filter_append, List.filter_cons, ite_eq_right (by simp), List.filter_append]
    have hch : (f₁ ++ (true, g) :: f₂).map Prod.snd = f₁.map Prod.snd ++ g :: f₂.map Prod.snd := by simp
    have hch' : (f₁ ++ f₂).map Prod.snd = f₁.map Prod.snd ++ f₂.map Prod.snd := by simp
    set C₁ := f₁.map Prod.snd with hC₁
    set C₂ := f₂.map Prod.snd with hC₂
    set Gs := (f₁.filter (·.1)).map Prod.snd with hGs
    set K := ((f₁ ++ f₂).filter fun f => !f.1).map Prod.snd with hK
    rw [hch] at hnd hws hF hbase ⊢
    rw [hkp] at hne ⊢
    rw [hgh] at hbase ⊢
    simp only [List.map_append, List.map_cons, List.map_nil, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.prod_append, List.prod_cons, List.prod_nil, mul_one]
    rw [← hGs]
    have hKsub : ∀ a ∈ K, a ∈ C₁ ++ C₂ := fun a ha => by
      rw [hK, ← hch'] at *
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ha
      exact List.mem_map_of_mem (List.mem_of_mem_filter hf)
    have hne' : C₁ ++ C₂ ≠ [] := fun h => by
      obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hne
      have := hKsub a ha
      rw [h] at this; simp at this
    have hwsK : ∀ a ∈ C₁ ++ C₂, a.2.1.map rng = ws.reverse ∧ a.2.2.map rng = ws := fun a ha => hws a (by
      rcases List.mem_append.mp ha with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h))
    have hgap := (nodup_flatMap_mid visitSides C₁ g C₂ hnd).2
    have hGsub : ∀ a ∈ Gs, a ∈ C₁ := fun a ha => by
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ha
      exact List.mem_map_of_mem (List.mem_of_mem_filter hf)
    have hnextC : ∀ b ∈ C₂.head?, P b.1 = true := fun b hb => by
      have h := hnext f₁ (true, g) f₂ rfl rfl
      rw [hC₂] at hb
      cases hf : f₂ with
      | nil => rw [hf] at hb; simp at hb
      | cons f' f₂' =>
        rw [hf] at hb h
        simp only [List.map_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at hb
        rw [← hb]
        exact h f' rfl
    -- the inner sum over the sides of `g`
    set ρ := renameLegs (outerLegs (C₁ ++ g :: C₂)) (outerLegs (C₁ ++ C₂)) with hρ
    have inner : ∀ ℓ₁, Visits rng (Gs.flatMap visitSides) ℓ ℓ₁ →
        sumVars rng (visitSides g) (fun ℓ' => (Gs.map fun a => joinVal a.2.2 a.2.1.reverse ℓ').prod *
          joinVal g.2.2 g.2.1.reverse ℓ' * joinsVal (faceCupsOf P (C₁ ++ g :: C₂)) ℓ' * F ℓ') ℓ₁ =
        (Gs.map fun a => joinVal a.2.2 a.2.1.reverse ℓ₁).prod * joinsVal (faceCupsOf P (C₁ ++ C₂)) ℓ₁ *
          (fun ℓ'' => F (ℓ'' ∘ ρ)) ℓ₁ := by
      intro ℓ₁ hv
      have e : ∀ ℓ', Visits rng (visitSides g) ℓ₁ ℓ' →
          (Gs.map fun a => joinVal a.2.2 a.2.1.reverse ℓ').prod * joinVal g.2.2 g.2.1.reverse ℓ' *
            joinsVal (faceCupsOf P (C₁ ++ g :: C₂)) ℓ' * F ℓ' =
          (Gs.map fun a => joinVal a.2.2 a.2.1.reverse ℓ₁).prod * (joinVal g.2.2 g.2.1.reverse ℓ' *
            joinsVal (faceCupsOf P (C₁ ++ g :: C₂)) ℓ' * F ℓ') := fun ℓ' hv' => by
        have hp : (Gs.map fun a => joinVal a.2.2 a.2.1.reverse ℓ').prod =
            (Gs.map fun a => joinVal a.2.2 a.2.1.reverse ℓ₁).prod := by
          congr 1
          refine List.map_congr_left fun a ha => joinVal_congr_names fun m hm => hv'.2 m fun hmg => ?_
          exact hgap m hmg (List.mem_flatMap.mpr ⟨a, List.mem_append_left _ (hGsub a ha), by
            simp only [visitSides, List.mem_append, List.mem_reverse] at hm ⊢; tauto⟩)
        rw [hp]; ring
      rw [sumVars_congr_on rng _ _ _ ℓ₁ e, sumVars_mul_left, mul_assoc]
      congr 1
      exact sumVars_drop_one rng P ws C₁ g C₂ F ℓ₁ (hP (true, g) (by simp) rfl) hnextC hne' hnd hws
        (fun m hm hmg => by
          by_cases hmG : m ∈ Gs.flatMap visitSides
          · exact hv.1 m hmG
          · rw [hv.2 m hmG]
            refine hbase m hm ?_
            simp only [List.map_append, List.map_cons, List.map_nil, List.flatMap_append, List.flatMap_cons,
              List.flatMap_nil, List.append_nil, List.mem_append]
            rw [← hGs]
            exact fun h => h.elim hmG hmg)
        hF
    rw [sumVars_append, sumVars_congr_on rng _ _ _ ℓ inner]
    -- the induction hypothesis on the chain without `g`
    have hnd' : ((C₁ ++ C₂).flatMap visitSides).Nodup :=
      hnd.sublist ((List.Sublist.append_left (List.sublist_cons_self g C₂) C₁).flatMap _)
    have ih' := ih (f₁ ++ f₂) (fun ℓ'' => F (ℓ'' ∘ ρ)) ℓ
      (by rw [hgh']; rw [hgh] at hn; simpa using hn)
      (fun f hf ht => hP f (by
        rcases List.mem_append.mp hf with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)) ht)
      (fun l₁ f l₂ e hft f' hf' => by
        rcases List.append_eq_append_iff.mp e with ⟨a', rfl, e₂⟩ | ⟨c', e₁, e₂⟩
        · have : f ∈ f₂ := by rw [e₂]; simp
          rw [hf₂ f this] at hft; exact absurd hft (by decide)
        · cases c' with
          | nil =>
            have : f ∈ f₂ := by rw [List.nil_append] at e₂; rw [← e₂]; exact List.mem_cons_self
            rw [hf₂ f this] at hft; exact absurd hft (by decide)
          | cons x m =>
            simp only [List.cons_append, List.cons.injEq] at e₂
            obtain ⟨rfl, rfl⟩ := e₂
            cases m with
            | nil =>
              exact hnext f₁ (true, g) f₂ rfl rfl f' (by simpa using hf')
            | cons y m' =>
              exact hnext l₁ f (y :: m' ++ (true, g) :: f₂) (by rw [e₁]; simp) hft f' (by simpa using hf'))
      (by rw [← hK]; exact hne)
      (by rw [hch']; exact hnd')
      (by rw [hch']; exact hwsK)
      (by
        rw [hch', hgh']
        intro m hm hmG
        refine hbase m (faceCupsOf_names_drop P C₁ g C₂ (hP (true, g) (by simp) rfl) hnextC m hm) ?_
        simp only [List.map_append, List.map_cons, List.map_nil, List.flatMap_append, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, List.mem_append]
        rw [← hGs]
        refine fun h => h.elim hmG fun hg => ?_
        obtain ⟨p, hp, hmp⟩ := List.mem_flatMap.mp hm
        exact hgap m hg (mem_faceCupsOf_names P _ hp m hmp))
      (fun ℓ₁ ℓ₂ h => hF _ _ fun m hm => by
        simp only [Function.comp]
        apply h
        rw [hch']
        by_cases hA : m ∈ outerLegs (C₁ ++ g :: C₂)
        · refine outer_not_inner _ hnd' _ (renameLegs_mem ?_ hA)
          simp only [outerLegs, List.length_append]
          rw [firstSide_length (by simp) hws, lastSide_length (by simp) hws, firstSide_length hne' hwsK,
            lastSide_length hne' hwsK]
        · rw [hρ, renameLegs_of_not_mem _ hA]
          exact fun hi => hm (innerLegs_sub_insert C₁ g C₂ m hi))
    rw [hgh', hch'] at ih'
    simp only at ih' ⊢
    rw [← hGs] at ih'
    rw [ih']
    congr 1
    refine hF _ _ fun m hm => ?_
    simp only [Function.comp]
    have hKne : K ≠ [] := hne
    have hwsK' : ∀ a ∈ K, a.2.1.map rng = ws.reverse ∧ a.2.2.map rng = ws := fun a ha => hwsK a (hKsub a ha)
    rw [hρ, renameLegs_comp (outerLegs_nodup _ hnd) (outerLegs_nodup _ hnd')
      (by simp only [outerLegs, List.length_append]
          rw [firstSide_length (by simp) hws, lastSide_length (by simp) hws, firstSide_length hne' hwsK,
            lastSide_length hne' hwsK])
      (by simp only [outerLegs, List.length_append]
          rw [firstSide_length hne' hwsK, lastSide_length hne' hwsK, firstSide_length hKne hwsK',
            lastSide_length hKne hwsK'])
      (fun hA hB => (outer_erase_sub C₁ g C₂ m hB).elim hA hm)]

end Flags


/-! ## Ghost visits off the face -/

section OffFace

variable {α : Type}

/-- **A ghost visit off the face leaves the cups read in the face**, when the next visit is also off the face. -/
theorem faceCupsOf_drop_off (P : α → Bool) (C₁ : List (α × (List ℕ × List ℕ))) (g : α × (List ℕ × List ℕ))
    (C₂ : List (α × (List ℕ × List ℕ))) (hPg : P g.1 = false) (hnext : ∀ b ∈ C₂.head?, P b.1 = false) :
    faceCupsOf P (C₁ ++ g :: C₂) = faceCupsOf P (C₁ ++ C₂) := by
  rcases List.eq_nil_or_concat C₁ with rfl | ⟨C₁', a, rfl⟩
  · cases C₂ with
    | nil => rfl
    | cons b R =>
      simp only [List.nil_append]
      rw [faceCupsOf_cons_cons, ite_eq_right (by rw [hnext b rfl]; decide), List.nil_append]
  · rw [List.concat_eq_append]
    cases C₂ with
    | nil =>
      rw [show C₁' ++ [a] ++ [g] = C₁' ++ a :: [g] by simp, faceCupsOf_append_cons, faceCupsOf_cons_cons,
        ite_eq_right (by rw [hPg]; decide), faceCupsOf_single, List.append_nil, List.append_nil, List.append_nil]
    | cons b R =>
      have hPb : P b.1 = false := hnext b rfl
      have h1 : faceCupsOf P (C₁' ++ [a] ++ g :: b :: R) = faceCupsOf P (C₁' ++ [a]) ++ faceCupsOf P (b :: R) := by
        rw [show C₁' ++ [a] ++ g :: b :: R = C₁' ++ a :: g :: b :: R by simp, faceCupsOf_append_cons P C₁' a,
          faceCupsOf_cons_cons P a g, ite_eq_right (by rw [hPg]; decide), faceCupsOf_cons_cons P g b,
          ite_eq_right (by rw [hPb]; decide)]
        simp
      have h2 : faceCupsOf P (C₁' ++ [a] ++ b :: R) = faceCupsOf P (C₁' ++ [a]) ++ faceCupsOf P (b :: R) := by
        rw [show C₁' ++ [a] ++ b :: R = C₁' ++ a :: b :: R by simp, faceCupsOf_append_cons P C₁' a,
          faceCupsOf_cons_cons P a b, ite_eq_right (by rw [hPb]; decide)]
        simp
      rw [h1, h2]

/-- **Every flagged visit off the face dropped**: when the flagged visits and the visits after them are off the face,
the cups read in the face are those of the chain without the flagged visits. -/
theorem faceCupsOf_drop_offs (P : α → Bool) : ∀ (n : ℕ) (fl : List (Bool × (α × (List ℕ × List ℕ)))),
    (fl.filter (·.1)).length = n → (∀ f ∈ fl, f.1 = true → P f.2.1 = false) →
    (∀ l₁ f l₂, fl = l₁ ++ f :: l₂ → f.1 = true → ∀ f' ∈ l₂.head?, P f'.2.1 = false) →
    faceCupsOf P (fl.map Prod.snd) = faceCupsOf P ((fl.filter fun f => !f.1).map Prod.snd) := by
  intro n
  induction n with
  | zero =>
    intro fl hn _ _
    have h0 : fl.filter (·.1) = [] := List.eq_nil_of_length_eq_zero hn
    have hk : fl.filter (fun f => !f.1) = fl := List.filter_eq_self.mpr fun f hf => by
      have : f.1 ≠ true := fun ht => by
        have := List.mem_filter.mpr ⟨hf, ht⟩
        rw [h0] at this; simp at this
      simpa using this
    rw [hk]
  | succ n ih =>
    intro fl hn hP hnext
    obtain ⟨f₁, g, f₂, rfl, hf₂⟩ := exists_last_flag fl (by
      have : (fl.filter (·.1)) ≠ [] := fun h => by rw [h] at hn; simp at hn
      obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ this
      exact ⟨f, List.mem_of_mem_filter hf, by simpa using (List.mem_filter.mp hf).2⟩)
    have hf₂f : f₂.filter (·.1) = [] := List.filter_eq_nil_iff.mpr fun f hf => by simp [hf₂ f hf]
    have hkp : (f₁ ++ (true, g) :: f₂).filter (fun f => !f.1) = (f₁ ++ f₂).filter (fun f => !f.1) := by
      rw [List.filter_append, List.filter_cons, ite_eq_right (by simp), List.filter_append]
    have hnextC : ∀ b ∈ (f₂.map Prod.snd).head?, P b.1 = false := fun b hb => by
      have h := hnext f₁ (true, g) f₂ rfl rfl
      cases hf : f₂ with
      | nil => rw [hf] at hb; simp at hb
      | cons f' f₂' =>
        rw [hf] at hb h
        simp only [List.map_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at hb
        rw [← hb]
        exact h f' rfl
    rw [hkp, List.map_append, List.map_cons, faceCupsOf_drop_off P _ g _ (hP (true, g) (by simp) rfl) hnextC,
      ← List.map_append]
    refine ih (f₁ ++ f₂) (by
        rw [List.filter_append, List.filter_cons, ite_eq_left rfl, hf₂f] at hn
        rw [List.filter_append, hf₂f]
        simpa using hn)
      (fun f hf ht => hP f (by
        rcases List.mem_append.mp hf with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)) ht)
      (fun l₁ f l₂ e hft f' hf' => ?_)
    rcases List.append_eq_append_iff.mp e with ⟨a', rfl, e₂⟩ | ⟨c', e₁, e₂⟩
    · have : f ∈ f₂ := by rw [e₂]; simp
      rw [hf₂ f this] at hft; exact absurd hft (by decide)
    · cases c' with
      | nil =>
        have : f ∈ f₂ := by rw [List.nil_append] at e₂; rw [← e₂]; exact List.mem_cons_self
        rw [hf₂ f this] at hft; exact absurd hft (by decide)
      | cons x m =>
        simp only [List.cons_append, List.cons.injEq] at e₂
        obtain ⟨rfl, rfl⟩ := e₂
        cases m with
        | nil => exact hnext f₁ (true, g) f₂ rfl rfl f' (by simpa using hf')
        | cons y m' => exact hnext l₁ f (y :: m' ++ (true, g) :: f₂) (by rw [e₁]; simp) hft f' (by simpa using hf')

end OffFace


/-! ## The ghost visits of a chain read in one face -/

section Face

variable {α : Type}

/-- The renaming of `X ++ Y` read at a leg depends on the target of `X` only at the legs of `X`, and on the target
of `Y` only at the other legs of `Y`. -/
theorem renameLegs_congr_target {X Y A A' B B' : List ℕ} (hA : A.length = X.length) (hA' : A'.length = X.length)
    (m : ℕ) (h₁ : m ∈ X → A = A') (h₂ : m ∉ X → m ∈ Y → B = B') :
    renameLegs (X ++ Y) (A ++ B) m = renameLegs (X ++ Y) (A' ++ B') m := by
  unfold renameLegs
  by_cases hm : m ∈ X ++ Y
  · rw [ite_eq_left hm, ite_eq_left hm, List.idxOf_append]
    by_cases hX : m ∈ X
    · rw [ite_eq_left hX, h₁ hX]
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by rw [hA']; exact List.idxOf_lt_length_of_mem hX),
        List.getElem?_append_left (by rw [hA']; exact List.idxOf_lt_length_of_mem hX)]
    · rw [ite_eq_right hX]
      have hY : m ∈ Y := (List.mem_append.mp hm).resolve_left hX
      rw [h₂ hX hY]
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hA, hA']
  · rw [ite_eq_right hm, ite_eq_right hm]

/-- The chain of an entry list without the ghost visits of the face. -/
abbrev keepOff (P : α → Bool) (ent : List (Bool × (α × (List ℕ × List ℕ)))) : List (α × (List ℕ × List ℕ)) :=
  (ent.filter fun f => !(f.1 && P f.2.1)).map Prod.snd

/-- The chain of an entry list without its ghost visits. -/
abbrev keptVisits (ent : List (Bool × (α × (List ℕ × List ℕ)))) : List (α × (List ℕ × List ℕ)) :=
  (ent.filter fun f => !f.1).map Prod.snd

/-- The ghost visits of an entry list in the face. -/
abbrev ghostsIn (P : α → Bool) (ent : List (Bool × (α × (List ℕ × List ℕ)))) : List (α × (List ℕ × List ℕ)) :=
  (ent.filter fun f => f.1 && P f.2.1).map Prod.snd

/-- A ghost visit is followed by a visit with its edge in the same faces. -/
def NextSame (P : α → Bool) (ent : List (Bool × (α × (List ℕ × List ℕ)))) : Prop :=
  ∀ l₁ f f' l₂, ent = l₁ ++ f :: f' :: l₂ → f.1 = true → P f'.2.1 = P f.2.1

theorem NextSame.tail {P : α → Bool} {f : Bool × (α × (List ℕ × List ℕ))} {ent : List (Bool × (α × (List ℕ × List ℕ)))}
    (h : NextSame P (f :: ent)) : NextSame P ent := fun l₁ x x' l₂ e hx => h (f :: l₁) x x' l₂ (by rw [e]; rfl) hx

theorem NextSame.init {P : α → Bool} {f : Bool × (α × (List ℕ × List ℕ))} {ent : List (Bool × (α × (List ℕ × List ℕ)))}
    (h : NextSame P (ent ++ [f])) : NextSame P ent := fun l₁ x x' l₂ e hx =>
  h l₁ x x' (l₂ ++ [f]) (by rw [e]; simp) hx

theorem firstSide_keepOff (P : α → Bool) : ∀ (ent : List (Bool × (α × (List ℕ × List ℕ)))), NextSame P ent →
    (¬ ∃ f ∈ ent.head?, f.1 = true ∧ P f.2.1 = false) → firstSide (keepOff P ent) = firstSide (keptVisits ent)
  | [], _, _ => rfl
  | f :: rest, hn, hh => by
      cases hf : f.1 with
      | false =>
        simp only [keepOff, keptVisits, List.filter_cons, hf, Bool.false_and, Bool.not_false, ite_eq_left, List.map_cons,
          firstSide_cons]
      | true =>
        cases hP : P f.2.1 with
        | false => exact absurd ⟨f, rfl, hf, hP⟩ hh
        | true =>
          simp only [keepOff, keptVisits, List.filter_cons, hf, hP, Bool.and_self, Bool.not_true,
            Bool.false_eq_true, ite_false]
          refine firstSide_keepOff P rest hn.tail ?_
          rintro ⟨f', hf', hf't, hf'P⟩
          cases rest with
          | nil => simp at hf'
          | cons x rest' =>
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hf'
            rw [← hf'] at hf'P
            have := hn [] f x rest' rfl hf
            rw [hP, hf'P] at this
            exact absurd this (by decide)

theorem lastSide_keepOff (P : α → Bool) (ent : List (Bool × (α × (List ℕ × List ℕ)))) : NextSame P ent →
    (¬ ∃ f ∈ ent.getLast?, f.1 = true ∧ P f.2.1 = false) → lastSide (keepOff P ent) = lastSide (keptVisits ent) := by
  induction ent using List.reverseRecOn with
  | nil => intro _ _; rfl
  | append_singleton rest f ih =>
    intro hn hh
    cases hf : f.1 with
    | false =>
      simp only [keepOff, keptVisits, List.filter_append, List.filter_cons, List.filter_nil, hf, Bool.false_and,
        Bool.not_false, ite_eq_left, List.map_append, List.map_cons, List.map_nil, lastSide_concat]
    | true =>
      cases hP : P f.2.1 with
      | false => exact absurd ⟨f, by simp, hf, hP⟩ hh
      | true =>
        simp only [keepOff, keptVisits, List.filter_append, List.filter_cons, List.filter_nil, hf, hP, Bool.and_self,
          Bool.not_true, Bool.false_eq_true, ite_false, List.append_nil]
        refine ih hn.init ?_
        rintro ⟨f', hf', hf't, hf'P⟩
        rcases List.eq_nil_or_concat rest with rfl | ⟨r, z, rfl⟩
        · simp at hf'
        · rw [List.concat_eq_append, List.getLast?_concat, Option.mem_def, Option.some.injEq] at hf'
          rw [← hf'] at hf't hf'P
          have := hn r z f [] (by simp) hf't
          rw [hP, hf'P] at this
          exact absurd this (by decide)

/-- **The ghost visits of a chain read in a face, dropped** (proof of Theorem 14.10): a chain of visits, each flagged as
a ghost visit or not, each ghost visit followed by a visit with its edge in the same faces. Summing over the sides of
the ghost visits with their edges in the face, their cups, the cups of the chain read in the face and a function
reading no inner side of the chain (nor the outer side of a ghost visit off the face at an end) gives the cups of the
chain without its ghost visits read in the face, and the function reading the outer sides of the chain renamed to
those of the chain without its ghost visits. -/
theorem sumVars_face_ghosts (rng : ℕ → ℕ) (P : α → Bool) (ws : List ℕ) (ent : List (Bool × (α × (List ℕ × List ℕ))))
    (F : (ℕ → ℕ) → ℂ) (ℓ : ℕ → ℕ) (hgP : NextSame P ent) (hne : keptVisits ent ≠ [])
    (hnd : ((ent.map Prod.snd).flatMap visitSides).Nodup)
    (hws : ∀ a ∈ ent.map Prod.snd, a.2.1.map rng = ws.reverse ∧ a.2.2.map rng = ws)
    (hbase : ∀ m ∈ (faceCupsOf P (ent.map Prod.snd)).flatMap (fun p => p.1 ++ p.2),
      m ∉ (ghostsIn P ent).flatMap visitSides → ℓ m < rng m)
    (hF : ∀ ℓ₁ ℓ₂ : ℕ → ℕ, (∀ m, m ∉ innerLegs (ent.map Prod.snd) →
      (m ∈ firstSide (ent.map Prod.snd) → ¬ ∃ f ∈ ent.head?, f.1 = true ∧ P f.2.1 = false) →
      (m ∈ lastSide (ent.map Prod.snd) → ¬ ∃ f ∈ ent.getLast?, f.1 = true ∧ P f.2.1 = false) →
      ℓ₁ m = ℓ₂ m) → F ℓ₁ = F ℓ₂) :
    sumVars rng ((ghostsIn P ent).flatMap visitSides)
      (fun ℓ' => ((ghostsIn P ent).map fun a => joinVal a.2.2 a.2.1.reverse ℓ').prod *
        joinsVal (faceCupsOf P (ent.map Prod.snd)) ℓ' * F ℓ') ℓ =
    joinsVal (faceCupsOf P (keptVisits ent)) ℓ *
      F (ℓ ∘ renameLegs (outerLegs (ent.map Prod.snd)) (outerLegs (keptVisits ent))) := by
  set φ : Bool × (α × (List ℕ × List ℕ)) → Bool × (α × (List ℕ × List ℕ)) := fun f => (f.1 && P f.2.1, f.2) with hφ
  have hsnd : (ent.map φ).map Prod.snd = ent.map Prod.snd := by simp [hφ]
  have hgh : ((ent.map φ).filter (·.1)).map Prod.snd = ghostsIn P ent := by
    simp only [List.filter_map, List.map_map]
    rfl
  have hkp : ((ent.map φ).filter fun f => !f.1).map Prod.snd = keepOff P ent := by
    simp only [List.filter_map, List.map_map]
    rfl
  have hKsub : ∀ a ∈ keptVisits ent, a ∈ keepOff P ent := fun a ha => by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ha
    have := List.mem_filter.mp hf
    refine List.mem_map_of_mem (List.mem_filter.mpr ⟨this.1, ?_⟩)
    have h2 := this.2
    cases hf1 : f.1 <;> simp_all
  have hneP : keepOff P ent ≠ [] := fun h => by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hne
    have := hKsub a ha
    rw [h] at this; simp at this
  have hA := sumVars_drop_ghosts rng P ws _ (ent.map φ) F ℓ rfl
    (fun f hf ht => by
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp hf
      simp only [hφ, Bool.and_eq_true] at ht
      exact ht.2)
    (fun l₁ f l₂ e hft f' hf' => by
      obtain ⟨L₁, L₂', rfl, -, e₂⟩ := List.map_eq_append_iff.mp e
      obtain ⟨x, L₂, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp e₂
      cases L₂ with
      | nil => simp at hf'
      | cons y L₃ =>
        simp only [List.map_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at hf'
        rw [← hf']
        simp only [hφ, Bool.and_eq_true] at hft ⊢
        rw [hgP L₁ x y L₃ rfl hft.1]
        exact hft.2)
    (by rw [hkp]; exact hneP)
    (by rw [hsnd]; exact hnd)
    (by rw [hsnd]; exact hws)
    (by rw [hsnd, hgh]; exact hbase)
    (fun ℓ₁ ℓ₂ h => hF ℓ₁ ℓ₂ fun m hm _ _ => h m (by rw [hsnd]; exact hm))
  rw [hsnd, hgh, hkp] at hA
  rw [hA]
  -- the ghost visits off the face leave the cups read in the face
  have hB : faceCupsOf P (keepOff P ent) = faceCupsOf P (keptVisits ent) := by
    have h := faceCupsOf_drop_offs P _ (ent.filter fun f => !(f.1 && P f.2.1)) rfl
      (fun f hf ht => by
        have := (List.mem_filter.mp hf).2
        simp only [ht, Bool.true_and, Bool.not_eq_true'] at this
        exact this)
      (fun l₁ f l₂ e hft f' hf' => by
        cases l₂ with
        | nil => simp at hf'
        | cons y l₃ =>
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hf'
          rw [← hf']
          obtain ⟨A, B, rfl, -, hB⟩ := List.filter_eq_append_iff.mp e
          obtain ⟨B₁, B₂, rfl, -, hpf, hB₂⟩ := List.filter_eq_cons_iff.mp hB
          obtain ⟨B₃, B₄, rfl, hB₃, -, -⟩ := List.filter_eq_cons_iff.mp hB₂
          have hPf : P f.2.1 = false := by simpa [hft] using hpf
          cases B₃ with
          | nil =>
            have := hgP (A ++ B₁) f y B₄ (by simp) hft
            rw [this, hPf]
          | cons x B₅ =>
            exfalso
            have hx := hB₃ x List.mem_cons_self
            simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hx
            have := hgP (A ++ B₁) f x (B₅ ++ y :: B₄) (by simp) hft
            rw [hPf, hx.2] at this
            exact absurd this (by decide))
    have hk : ((ent.filter fun f => !(f.1 && P f.2.1)).filter fun f => !f.1) = ent.filter fun f => !f.1 := by
      rw [List.filter_filter]
      congr 1
      funext f
      cases f.1 <;> simp
    rw [hk] at h
    exact h
  rw [hB]
  congr 1
  refine hF _ _ fun m hm h₁ h₂ => ?_
  simp only [Function.comp]
  congr 1
  unfold outerLegs
  have hws' : ∀ a ∈ keepOff P ent, a.2.1.map rng = ws.reverse ∧ a.2.2.map rng = ws := fun a ha => by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ha
    exact hws f.2 (List.mem_map_of_mem (List.mem_of_mem_filter hf))
  have hwsK : ∀ a ∈ keptVisits ent, a.2.1.map rng = ws.reverse ∧ a.2.2.map rng = ws := fun a ha => hws' a (hKsub a ha)
  have hent : ent.map Prod.snd ≠ [] := fun h => by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ha
    have := List.mem_map_of_mem (f := Prod.snd) (List.mem_of_mem_filter hf)
    rw [h] at this; simp at this
  refine renameLegs_congr_target (by rw [firstSide_length hneP hws', firstSide_length hent hws])
    (by rw [firstSide_length hne hwsK, firstSide_length hent hws]) m
    (fun hX => firstSide_keepOff P ent hgP (h₁ hX)) (fun _ hY => lastSide_keepOff P ent hgP (h₂ hY))

end Face


/-! ## The sides of a chain -/

section Sides

variable {α : Type}

/-- **The sides of a chain**: the entering side of the first visit, the inner sides, the leaving side of the last. -/
theorem flatMap_visitSides_eq : ∀ (c : List (α × (List ℕ × List ℕ))), c ≠ [] →
    c.flatMap visitSides = firstSide c ++ innerLegs c ++ lastSide c
  | [], h => absurd rfl h
  | [a], _ => by simp [visitSides, firstSide, lastSide, innerLegs, visitLegs]
  | a :: b :: r, _ => by
      have ih := flatMap_visitSides_eq (b :: r) (by simp)
      rw [List.flatMap_cons, ih]
      simp only [firstSide_cons, innerLegs, List.map_cons, visitLegs, visitSides, List.append_assoc,
        show lastSide (a :: b :: r) = lastSide (b :: r) from lastSide_append_cons [a] b r]

theorem visitLegs_reverse_perm : ∀ (l : List (List ℕ × List ℕ)),
    (visitLegs (l.map fun p => (p.1.reverse, p.2))).Perm (visitLegs l)
  | [] => List.Perm.refl _
  | [_] => List.Perm.refl _
  | v :: v' :: vs => by
      have ih := visitLegs_reverse_perm (v' :: vs)
      simp only [List.map_cons] at ih ⊢
      simp only [visitLegs]
      exact ((List.Perm.refl _).append (List.reverse_perm _)).append ih

theorem flatMap_filter_perm {β : Type} (p : β → Bool) (f : β → List ℕ) (l : List β) :
    (l.flatMap f).Perm ((l.filter p).flatMap f ++ (l.filter fun x => !p x).flatMap f) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.flatMap_cons, List.filter_cons]
    cases hp : p x
    · simp only [Bool.false_eq_true, ite_false, Bool.not_false, ite_true, List.flatMap_cons]
      refine ((List.Perm.refl _).append ih).trans ?_
      rw [List.perm_iff_count]
      intro a
      simp only [List.count_append]
      omega
    · simp only [ite_true, Bool.not_true, Bool.false_eq_true, ite_false, List.flatMap_cons, List.append_assoc]
      exact (List.Perm.refl _).append ih

end Sides

end SymPlGH.Decision.Even.Open
