module

public import SymPlGH.Paper.Section14RecordPlusDatumRealMembers

/-!
# Bent realisable states

A realisable state on a word `W Z` of old letters and strands bends along `Z`: the map from `Z^∨` to `W` reading the
state at `o z^r` is realisable (`IsRealisableMap.bendTail`, the last letters bent one after the other). A realisable
state rotates: the state on `Z W` reading the state at the rotated index lists is realisable
(`IsRealisableMap.rotateAll`, Lemma 14.13: the boxes are closed under rotation). So the two bends of a realisable state
at a split of its word, the leading letters or the last letters bent to the input, are realisable
(`isRealisableMap_bendLeft`, `isRealisableMap_bendRight`).
-/

@[expose] public section


noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Paper.WireSystemRoute
open scoped BigOperators Matrix

/-! ## Lists of indices -/

theorem bendTail_drop (i : List ℕ) (n : ℕ) :
    (i.drop (n + 1)).reverse ++ (i.take (n + 1)).drop n = (i.drop n).reverse := by
  rw [List.drop_take, show n + 1 - n = 1 by omega, show i.drop (n + 1) = (i.drop n).drop 1 by
    rw [List.drop_drop]]
  rcases i.drop n with _ | ⟨a, t⟩ <;> simp

theorem bendTail_take (i : List ℕ) (n : ℕ) : (i.take (n + 1)).take n = i.take n := by
  rw [List.take_take]
  congr 1
  omega

theorem rotate_step (o : List ℕ) (n : ℕ) (h : n < o.length) :
    (o.drop n ++ o.take n).tail ++ [(o.drop n ++ o.take n).headD 0] = o.drop (n + 1) ++ o.take (n + 1) := by
  have ht : o.take (n + 1) = o.take n ++ [o[n]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem h]
    rfl
  rw [List.drop_eq_getElem_cons h, ht, List.cons_append, List.tail_cons, List.headD_cons, List.append_assoc]

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false

/-- The replay table of the route at its typing. -/
local notation "𝕋" => routeTable X (routeTyping X)

/-- The maps placed on the ranges in the coordinates of the table with its strands. -/
local notation "𝐑𝐌" => RangeMap D.residuePalette (routeLetters X).ι (tableRailFine (𝕋).L (routeLetters X).fine)
  (tableRailEmbed (𝕋).L (routeLetters X).embed) (tableRailCurrent D.residuePalette (𝕋).L (routeLetters X).current)
  (𝕋).alphabet.dim

theorem mem_railLetters_dual {x : Letter} (hx : x.1 ∈ railLetters X) : (x.1, !x.2).1 ∈ railLetters X := hx

theorem dualWord_railLetters {Z : Word} (hZ : ∀ a ∈ Z, a.1 ∈ railLetters X) :
    ∀ a ∈ WordNode.dualWord Z, a.1 ∈ railLetters X := fun a ha => by
  obtain ⟨b, hb, e⟩ := mem_dualWord_fst ha
  exact e ▸ hZ b hb

/-- **The last letters of a map placed on the ranges bend to the end of its input.** -/
theorem rangeMap_bendTail : ∀ (Z : Word) {V W : Word} {S : List ℕ → List ℕ → (routeLetters X).K.K},
    (∀ a ∈ V, a.1 ∈ railLetters X) → (∀ a ∈ W, a.1 ∈ railLetters X) → (∀ a ∈ Z, a.1 ∈ railLetters X) →
    𝐑𝐌 V (W ++ Z) S →
    𝐑𝐌 (V ++ WordNode.dualWord Z) W (fun o i => S (o ++ (i.drop V.length).reverse) (i.take V.length)) := by
  intro Z
  induction Z using List.reverseRecOn with
  | nil =>
    intro V W S _ _ _ h
    rw [List.append_nil] at h
    have hd : V ++ WordNode.dualWord ([] : Word) = V := by simp [WordNode.dualWord]
    rw [hd]
    refine h.congr_valid fun o i _ vi => ?_
    have hl : i.length = V.length := vi.length_eq.symm
    rw [List.drop_of_length_le (le_of_eq hl), List.take_of_length_le (le_of_eq hl)]
    simp
  | append_singleton Z x ih =>
    intro V W S hV hW hZx h
    have hZ : ∀ a ∈ Z, a.1 ∈ railLetters X := fun a ha => hZx a (List.mem_append_left _ ha)
    have hx : x.1 ∈ railLetters X := hZx x (List.mem_append_right _ (List.mem_singleton_self x))
    have hWZ : ∀ a ∈ W ++ Z, a.1 ∈ railLetters X := fun a ha => by
      rcases List.mem_append.mp ha with h' | h'
      exacts [hW a h', hZ a h']
    rw [← List.append_assoc] at h
    have h1 := RangeMap.bendLast (routeRailCoords X).empty (routeRailCoords X).currentLength
      (routeRailCoords X).projection (routeRailCoords X).iso hV hWZ hx h
    have hVx : ∀ a ∈ V ++ [(x.1, !x.2)], a.1 ∈ railLetters X := fun a ha => by
      rcases List.mem_append.mp ha with h' | h'
      · exact hV a h'
      · rw [List.mem_singleton.mp h']; exact hx
    have h2 := ih hVx hW hZ h1
    have hdw : WordNode.dualWord (Z ++ [x]) = [(x.1, !x.2)] ++ WordNode.dualWord Z := by
      simp [WordNode.dualWord]
    rw [hdw, ← List.append_assoc]
    refine h2.congr_valid fun o i _ _ => ?_
    simp only [List.length_append, List.length_singleton]
    rw [bendTail_take, List.append_assoc, bendTail_drop]

/-- **A map placed on the ranges from the empty word rotates**: the state on `Z W` reading the state at the rotated
index lists. -/
theorem rangeMap_rotateAll : ∀ (Z : Word) {W : Word} {S : List ℕ → List ℕ → (routeLetters X).K.K},
    (∀ a ∈ W, a.1 ∈ railLetters X) → (∀ a ∈ Z, a.1 ∈ railLetters X) → 𝐑𝐌 [] (W ++ Z) S →
    𝐑𝐌 [] (Z ++ W) (fun o i => S (o.drop Z.length ++ o.take Z.length) i) := by
  intro Z
  induction Z using List.reverseRecOn with
  | nil =>
    intro W S _ _ h
    rw [List.append_nil] at h
    exact h.congr_valid fun o i _ _ => by simp
  | append_singleton Z x ih =>
    intro W S hW hZx h
    have hZ : ∀ a ∈ Z, a.1 ∈ railLetters X := fun a ha => hZx a (List.mem_append_left _ ha)
    have hx : x.1 ∈ railLetters X := hZx x (List.mem_append_right _ (List.mem_singleton_self x))
    have hWZ : ∀ a ∈ W ++ Z, a.1 ∈ railLetters X := fun a ha => by
      rcases List.mem_append.mp ha with h' | h'
      exacts [hW a h', hZ a h']
    rw [← List.append_assoc] at h
    have h1 := RangeMap.rotate (routeRailCoords X).empty (routeRailCoords X).currentLength
      (routeRailCoords X).projection (routeRailCoords X).iso hWZ hx h
    have hxW : ∀ a ∈ x :: W, a.1 ∈ railLetters X := fun a ha => by
      rcases List.mem_cons.mp ha with rfl | h'
      exacts [hx, hW a h']
    have h2 := ih (W := x :: W) hxW hZ h1
    rw [List.append_assoc, List.singleton_append]
    refine h2.congr_valid fun o i vo _ => ?_
    have hl : Z.length < o.length := by
      have := vo.length_eq
      simp only [List.length_append, List.length_cons] at this
      omega
    simp only [List.length_append, List.length_singleton]
    rw [rotate_step o Z.length hl]

/-- **The last letters of a realisable state bend to the input** (Lemma 14.13, Step 7): for a realisable state on
`W Z`, the map from `Z^∨` to `W` reading the state at `o z^r` is realisable. -/
theorem isRealisableMap_bendRight {W Z : Word} (hW : ∀ a ∈ W, a.1 ∈ railLetters X)
    (hZ : ∀ a ∈ Z, a.1 ∈ railLetters X) {S : List ℕ → List ℕ → (routeLetters X).K.K}
    (h : IsRealisableMap X [] (W ++ Z) S) :
    IsRealisableMap X (WordNode.dualWord Z) W (fun o i => S (o ++ i.reverse) []) := by
  rcases h with h | h
  · exact Or.inl ((rangeMap_bendTail Z (V := []) (by simp) hW hZ h).congr_valid fun o i _ _ => by simp)
  · refine Or.inr fun o i vo vi => h _ _ (List.rel_append vo ?_) List.Forall₂.nil
    have v := valid_dualWord_reverse vi
    rwa [SymPlGH.Record.Direct.dualWord_dualWord] at v

/-- **The leading letters of a realisable state bend to the input** (Lemma 14.13, Step 7): for a realisable state on
`U W`, the map from `U^∨` to `W` reading the state at `u^r o` is realisable. -/
theorem isRealisableMap_bendLeft {U W : Word} (hU : ∀ a ∈ U, a.1 ∈ railLetters X)
    (hW : ∀ a ∈ W, a.1 ∈ railLetters X) {S : List ℕ → List ℕ → (routeLetters X).K.K}
    (h : IsRealisableMap X [] (U ++ W) S) :
    IsRealisableMap X (WordNode.dualWord U) W (fun o i => S (i.reverse ++ o) []) := by
  rcases h with h | h
  · have h1 := rangeMap_rotateAll W hU hW h
    have h2 : IsRealisableMap X [] (W ++ U) (fun o i => S (o.drop W.length ++ o.take W.length) i) := Or.inl h1
    refine (isRealisableMap_bendRight hW hU h2).congr_valid fun o i vo _ => ?_
    have hl : o.length = W.length := vo.length_eq.symm
    simp only [List.drop_left' hl, List.take_left' hl]
  · refine Or.inr fun o i vo vi => h _ _ (List.rel_append ?_ vo) List.Forall₂.nil
    have v := valid_dualWord_reverse vi
    rwa [SymPlGH.Record.Direct.dualWord_dualWord] at v

end Route

end SymPlGH.Paper.Section14Record
