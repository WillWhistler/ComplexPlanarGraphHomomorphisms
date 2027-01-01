module

public import SymPlGH.Paper.Section14RecordMoveWLPClearShapeTrees

/-!
# The sectors of the cleared tree of the hub (proof of Lemma 14.11)

The contour of the chains of the clearing (`chainToks`) splits at its corner leaves into sectors (`splitCorners`). When
the leading chains carry no corner leaf (the grafts) and the next chain is the leg of `P_z` (a corner leaf crossed by
`U`, or not), the first sector reads the items of the grafts and the near side of `U`, and the second sector starts
with the far side of `U` (`chain_sectors`). The items of a tree read in its contour are its items
(`RTree.secItems_toks`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

theorem secItems_append (A B : List CTok) : secItems (A ++ B) = secItems A ++ secItems B := by
  simp [secItems, List.filterMap_append]

mutual
/-- **The items of a tree in its contour** are its items. -/
theorem RTree.secItems_toks : ∀ t : RTree, secItems t.toks = t.ritems
  | .equality cs => RForest.secItems_toks cs
  | .crossing key p inv c => by
    simp only [RTree.toks, RTree.ritems]
    rw [show (CTok.item ⟨key, some false, p⟩ :: (c.toks ++ [CTok.item ⟨key, some true, p⟩])) =
      [CTok.item ⟨key, some false, p⟩] ++ c.toks ++ [CTok.item ⟨key, some true, p⟩] by simp,
      secItems_append, secItems_append, RTree.secItems_toks c]
    simp [secItems]
  | .readout key k p dd => by simp [RTree.toks, RTree.ritems, secItems]
  | .corner c => by simp [RTree.toks, RTree.ritems, secItems]

theorem RForest.secItems_toks : ∀ cs : RForest, secItems cs.toks = cs.ritems
  | .nil => by simp [RForest.toks, RForest.ritems, secItems]
  | .cons t rest => by
    simp only [RForest.toks, RForest.ritems]
    rw [secItems_append, RTree.secItems_toks t, RForest.secItems_toks rest]
end

/-- A token that is no corner leaf. -/
def CTok.NoCorner (t : CTok) : Prop := ∀ c, t ≠ .corner c

mutual
/-- **A tree without corner leaves has no corner token.** -/
theorem RTree.toks_noCorner : ∀ t : RTree, t.cornerNames = [] → ∀ x ∈ t.toks, x.NoCorner
  | .equality cs, h => RForest.toks_noCorner cs h
  | .crossing key p inv c, h => by
    intro x hx
    simp only [RTree.toks, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | hx | rfl
    · intro c' e; cases e
    · exact RTree.toks_noCorner c h x hx
    · intro c' e; cases e
  | .readout key k p dd, _ => by
    intro x hx
    simp only [RTree.toks, List.mem_singleton] at hx
    subst hx; intro c' e; cases e
  | .corner c, h => by simp [RTree.cornerNames] at h

theorem RForest.toks_noCorner : ∀ cs : RForest, cs.cornerNames = [] → ∀ x ∈ cs.toks, x.NoCorner
  | .nil, _ => by simp [RForest.toks]
  | .cons t rest, h => by
    simp only [RForest.cornerNames, List.append_eq_nil_iff] at h
    intro x hx
    simp only [RForest.toks, List.mem_append] at hx
    rcases hx with hx | hx
    · exact RTree.toks_noCorner t h.1 x hx
    · exact RForest.toks_noCorner rest h.2 x hx
end

theorem splitCorners_at : ∀ (s : List CTok) (k : ℕ) (X : List CTok), (∀ t ∈ s, t.NoCorner) →
    splitCorners (s ++ CTok.corner k :: X) = s :: splitCorners X
  | [], k, X, _ => rfl
  | t :: s, k, X, h => by
    have ih := splitCorners_at s k X fun u hu => h u (List.mem_cons_of_mem _ hu)
    cases t with
    | corner c => exact absurd rfl (h (.corner c) List.mem_cons_self c)
    | item it => simp only [List.cons_append, splitCorners, ih]
    | gap p => simp only [List.cons_append, splitCorners, ih]

theorem splitCorners_ne_nil : ∀ X : List CTok, splitCorners X ≠ []
  | [] => by simp [splitCorners]
  | t :: X => by
    cases t with
    | corner c => simp [splitCorners]
    | item it =>
      simp only [splitCorners]
      cases h : splitCorners X <;> simp
    | gap p =>
      simp only [splitCorners]
      cases h : splitCorners X <;> simp

/-- **The contour of the chains** with the grafts `G` (no corner leaves) before the chain `X`: the corner-free contour
of the grafts with their gaps, then that of `X`, then the rest. -/
theorem chainToks_grafts (X : RTree) (R : List RTree) :
    ∀ (G : List RTree) (gs : List (Option ℕ)), (∀ g ∈ G, g.cornerNames = []) →
      ∃ A B, chainToks (G ++ X :: R) gs = A ++ X.toks ++ B ∧ (∀ t ∈ A, t.NoCorner) ∧
        secItems A = G.flatMap RTree.ritems
  | [], gs, _ => by
    cases R with
    | nil => exact ⟨[], [], by simp [chainToks], by simp, by simp [secItems]⟩
    | cons c cs =>
      cases gs with
      | nil => exact ⟨[], chainToks (c :: cs) [], by simp [chainToks], by simp, by simp [secItems]⟩
      | cons g gs => exact ⟨[], CTok.gap g :: chainToks (c :: cs) gs, by simp [chainToks], by simp,
          by simp [secItems]⟩
  | g₀ :: G, gs, hG => by
    have hg₀ := hG g₀ List.mem_cons_self
    have hG' : ∀ g ∈ G, g.cornerNames = [] := fun g hg => hG g (List.mem_cons_of_mem _ hg)
    obtain ⟨c, cs, hc⟩ : ∃ c cs, G ++ X :: R = c :: cs := by
      cases G with
      | nil => exact ⟨X, R, rfl⟩
      | cons a G => exact ⟨a, G ++ X :: R, rfl⟩
    cases gs with
    | nil =>
      obtain ⟨A, B, e, hA, hs⟩ := chainToks_grafts X R G [] hG'
      refine ⟨g₀.toks ++ A, B, ?_, ?_, ?_⟩
      · rw [List.cons_append, hc, chainToks.eq_4, ← hc, e]; simp
      · intro t ht
        rcases List.mem_append.mp ht with ht | ht
        · exact RTree.toks_noCorner g₀ hg₀ t ht
        · exact hA t ht
      · rw [secItems_append, RTree.secItems_toks, hs, List.flatMap_cons]
    | cons g gs =>
      obtain ⟨A, B, e, hA, hs⟩ := chainToks_grafts X R G gs hG'
      refine ⟨g₀.toks ++ CTok.gap g :: A, B, ?_, ?_, ?_⟩
      · rw [List.cons_append, hc, chainToks.eq_3, ← hc, e]; simp
      · intro t ht
        rcases List.mem_append.mp ht with ht | ht
        · exact RTree.toks_noCorner g₀ hg₀ t ht
        · rcases List.mem_cons.mp ht with rfl | ht
          · intro c' e'; cases e'
          · exact hA t ht
      · rw [secItems_append, RTree.secItems_toks, show CTok.gap g :: A = [CTok.gap g] ++ A from rfl,
          secItems_append, hs, List.flatMap_cons]
        simp [secItems]

/-- **The first two sectors of the cleared tree of the hub**: the items of the grafts and the near side of `U`, then
the far side of `U` and the rest of the second sector. -/
theorem chain_sectors {G R : List RTree} {gs : List (Option ℕ)} (hG : ∀ g ∈ G, g.cornerNames = [])
    {X : RTree} {U : Option (ℕ × ℕ × Bool)} {cz : ℕ}
    (hX : (∃ k p inv, U = some (k, p, inv) ∧ X = .crossing k p inv (.corner cz)) ∨ (U = none ∧ X = .corner cz)) :
    ∃ rest, 2 ≤ (splitCorners (chainToks (G ++ X :: R) gs)).length ∧
      secItems ((splitCorners (chainToks (G ++ X :: R) gs)).getD 0 []) = G.flatMap RTree.ritems ++ leafNear U ∧
      secItems ((splitCorners (chainToks (G ++ X :: R) gs)).getD 1 []) = leafFar U ++ rest := by
  obtain ⟨A, B, e, hA, hs⟩ := chainToks_grafts X R G gs hG
  rw [e]
  rcases hX with ⟨k, p, inv, rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have e₁ : A ++ (RTree.crossing k p inv (.corner cz)).toks ++ B =
        (A ++ [CTok.item ⟨k, some false, p⟩]) ++ CTok.corner cz :: (CTok.item ⟨k, some true, p⟩ :: B) := by
      simp [RTree.toks]
    rw [e₁, splitCorners_at _ _ _ (by
      intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · exact hA t ht
      · simp only [List.mem_singleton] at ht; subst ht; intro c' e'; cases e')]
    obtain ⟨s₁, ss, hss⟩ : ∃ s₁ ss, splitCorners (CTok.item ⟨k, some true, p⟩ :: B) =
        (CTok.item ⟨k, some true, p⟩ :: s₁) :: ss := by
      simp only [splitCorners]
      cases h : splitCorners B with
      | nil => exact absurd h (splitCorners_ne_nil B)
      | cons s ss => exact ⟨s, ss, rfl⟩
    refine ⟨secItems s₁, ?_, ?_, ?_⟩
    · rw [hss]; simp
    · rw [List.getD_cons_zero, secItems_append, hs]; simp [secItems, leafNear]
    · rw [hss]; simp [leafFar, secItems]
  · have e₁ : A ++ (RTree.corner cz).toks ++ B = A ++ CTok.corner cz :: B := by simp [RTree.toks]
    rw [e₁, splitCorners_at _ _ _ hA]
    obtain ⟨s₁, ss, hss⟩ : ∃ s₁ ss, splitCorners B = s₁ :: ss := by
      cases h : splitCorners B with
      | nil => exact absurd h (splitCorners_ne_nil B)
      | cons s ss => exact ⟨s, ss, rfl⟩
    refine ⟨secItems s₁, ?_, ?_, ?_⟩
    · rw [hss]; simp
    · rw [List.getD_cons_zero, hs]; simp [leafNear]
    · rw [hss]; simp [leafFar]

end SymPlGH.Paper.Section14Record
