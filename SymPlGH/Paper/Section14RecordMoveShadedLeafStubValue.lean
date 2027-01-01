module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafPipeValue
public import SymPlGH.Paper.Section14RecordMoveShadedFacesClose

/-!
# The closings of the removed crossings of the hub in the content of `W` (proof of Lemma 14.23)

The closings of the removed crossings (`slStubVal`) read, at the legs left, the sum over the names of the sides of
the closed crossings of the product of their cups and the content before them (`slStubVal_value`), as the closings of
the shaded bigon do (`stubCloses_value`), when each crossing finds its two sides next to each other in the reading left
by the crossings before it (`CloseOK`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- The letters of a list of items through flags that keep their nodes are the letters of their nodes. -/
theorem itemsString_map_length (ws : WordProgram) (fl : RItem → ℕ × Bool) (hfl : ∀ it, (fl it).1 = it.node) :
    ∀ L : List RItem, (itemsString ws (L.map fl)).length = sbItemsLen ws L
  | [] => rfl
  | it :: L => by
    have ih := itemsString_map_length ws fl hfl L
    simp only [itemsString, List.map_cons, List.flatMap_cons, List.length_append, sbItemsLen, List.sum_cons] at ih ⊢
    rw [length_crossWord_sl, hfl, ← ih]

theorem Record.slItemFlag_node (r : Record) (it : RItem) : (r.slItemFlag it).1 = it.node := by
  unfold Record.slItemFlag; split <;> rfl

/-- The names of the sides of the closed crossings are legs of the reading. -/
theorem closeNames_sub (ws : WordProgram) (nm : Naming) (ltr : ℕ → Letter) :
    ∀ (l : List (ℕ × ℕ × Bool)) (its : List RItem), CloseOK ws nm ltr l its →
      ∀ m ∈ closeNames ws nm l, m ∈ readingLegs ws nm its
  | [], _, _ => by simp [closeNames]
  | x :: rest, its, ⟨P, S, hL, _, hL', _, hrest⟩ => by
    intro m hm
    simp only [closeNames, List.mem_append] at hm
    rcases hm with hm | hm
    · have := closeNames_sub ws nm ltr rest _ hrest m hm
      rw [hL'] at this; rw [hL]; simp only [List.mem_append] at this ⊢; tauto
    · rw [hL]; simp only [List.mem_append] at hm ⊢; tauto

/-- **The value after the closings of the removed crossings** (the order-free form): at the legs left, the sum over
the names of the sides of the closed crossings of the product of their cups and the content before them. -/
theorem slStubVal_value (dim : ℕ → ℕ) (ws : WordProgram) (nm : Naming) (ltr : ℕ → Letter)
    (fl : RItem → ℕ × Bool) (hfl : ∀ it, (fl it).1 = it.node) :
    ∀ (l : List (ℕ × ℕ × Bool)) (its : List RItem) (V : NVal), (readingLegs ws nm its).Nodup →
      V.tgt.map (fun c => dim c.1) = legDims dim ltr (readingLegs ws nm its) → CloseOK ws nm ltr l its →
      ∀ ℓ : ℕ → ℕ, (slStubVal dim ws fl l its V).f
          ((readingLegs ws nm (its.filter fun it => decide (it.key ∉ l.map Prod.fst))).map ℓ) [] =
        sumVars (fun m => dim (ltr m).1) (closeNames ws nm l)
          (fun ℓ' => closeCups ws nm l ℓ' * V.f ((readingLegs ws nm its).map ℓ') []) ℓ
  | [], its, V, _, _, _, ℓ => by
    simp only [slStubVal, closeNames, closeCups, sumVars, one_mul, List.map_nil, List.not_mem_nil, not_false_eq_true,
      decide_true, List.filter_true]
  | x :: rest, its, V, hnd, hdims, ⟨P, S, hL, hi, hL', hY, hrest⟩, ℓ => by
    set its' := its.filter fun it => decide (it.key ≠ x.1) with hits'
    set A := stubNear ws nm x
    set B := stubFar ws nm x
    have hlA : A.length = (ws.word x.2.1).length := length_stubNear _ _ _
    have hlB : B.length = (ws.word x.2.1).length := length_stubFar _ _ _
    set V₁ := NVal.closeOut dim (itemsString ws (slBefore fl x.1 its)).length (crossWord ws x.2.1 x.2.2).length V
    have hpos : (itemsString ws (slBefore fl x.1 its)).length = P.length := by
      unfold slBefore; rw [itemsString_map_length ws fl hfl, hi]
    have v₁ : V₁ = NVal.closeOut dim P.length A.length V := by
      simp only [V₁, hpos, length_crossWord_sl, hlA]
    have hnd₀ : (P ++ A ++ B ++ S).Nodup := hL ▸ hnd
    have hdims₀ : V.tgt.map (fun c => dim c.1) = legDims dim ltr (P ++ A ++ B ++ S) := hL ▸ hdims
    have hdims₁ : V₁.tgt.map (fun c => dim c.1) = legDims dim ltr (readingLegs ws nm its') := by
      rw [v₁, hL']
      simp only [NVal.closeOut, List.map_append, List.map_take, List.map_drop, hdims₀, legDims]
      exact take_drop_block _ _ _ _ _ _ (by simp) (by simp [hlA, hlB]; omega)
    have hnd₁ : (readingLegs ws nm its').Nodup := by
      rw [hL']
      have := hnd₀
      simp only [List.nodup_append, List.append_assoc, List.mem_append] at this ⊢
      exact ⟨this.1, this.2.1.2.1.2.1, fun a ha b hb => this.2.2 a ha b (.inr (.inr hb))⟩
    have ih := slStubVal_value dim ws nm ltr fl hfl rest its' V₁ hnd₁ hdims₁ hrest
    have hfilt : (its'.filter fun it => decide (it.key ∉ rest.map Prod.fst)) =
        its.filter fun it => decide (it.key ∉ (x :: rest).map Prod.fst) := by
      rw [hits', List.filter_filter]
      congr 1
      funext it
      by_cases h1 : it.key = x.1 <;> simp [h1]
    simp only [slStubVal]
    rw [← hfilt, ih ℓ]
    have hstep : ∀ ℓ' : ℕ → ℕ, V₁.f ((readingLegs ws nm its').map ℓ') [] =
        sumVars (fun m => dim (ltr m).1) (A ++ B)
          (fun ℓ'' => sideCup A B ℓ'' * V.f ((readingLegs ws nm its).map ℓ'') []) ℓ' := by
      intro ℓ'
      rw [v₁, hL', hL]
      exact closeOut_sumVars dim ltr _ P A B S hnd₀ hdims₀ hY ℓ'
    have hsubL : ∀ m ∈ readingLegs ws nm its', m ∈ readingLegs ws nm its := by
      intro m hm; rw [hL', List.mem_append] at hm; rw [hL]; simp only [List.mem_append]; tauto
    have hdis : ∀ m ∈ closeNames ws nm rest, m ∉ A ++ B := by
      intro m hm hAB
      have hm' := closeNames_sub ws nm ltr rest its' hrest m hm
      rw [hL'] at hm'
      have := hnd₀
      simp only [List.nodup_append, List.append_assoc, List.mem_append] at this hAB hm'
      rcases hm' with hm' | hm'
      · rcases hAB with h | h
        · exact this.2.2 m hm' m (.inl h) rfl
        · exact this.2.2 m hm' m (.inr (.inl h)) rfl
      · rcases hAB with h | h
        · exact this.2.1.2.2 m h m (.inr hm') rfl
        · exact this.2.1.2.1.2.2 m h m hm' rfl
    have e : ∀ ℓ', closeCups ws nm rest ℓ' * V₁.f ((readingLegs ws nm its').map ℓ') [] =
        sumVars (fun m => dim (ltr m).1) (A ++ B) (fun ℓ'' => closeCups ws nm rest ℓ'' *
          (sideCup A B ℓ'' * V.f ((readingLegs ws nm its).map ℓ'') [])) ℓ' := by
      intro ℓ'
      rw [hstep]
      exact (sumVars_factor _ _ (fun ℓ'' => closeCups ws nm rest ℓ'') _ ℓ'
        (fun ℓ'' hℓ'' => closeCups_congr _ _ rest fun m hm => hℓ'' m (hdis m hm))).symm
    rw [sumVars_congr _ _ _ _ _ e, closeNames, sumVars_append]
    refine sumVars_congr _ _ _ _ _ fun ℓ' => sumVars_congr _ _ _ _ _ fun ℓ'' => ?_
    simp only [closeCups]
    ring

end SymPlGH.Paper.Section14Record
