module

public import SymPlGH.Paper.Section14PlusDiscFrontVarsKeys
public import SymPlGH.Paper.Section14PlusC3Family

/-!
# The coordinates of the front of the disc paired by a pairing (proof of Lemma 14.36, Rule 3 of the fold)

The discs of the pruned family inside a disc of the pruned family of `Δ` carry, in the list `frontVarsOf` of `Δ`, the
coordinates that the disc gives them (`frontVarsOf_inner_mem`). So the coordinates of the front of the disc paired by a
pairing that is not capped, looked up at its position, are those of the pairing with the coordinates of the readers of
the pairing inserted after the letters of `L` (`frontVarsAt_pairing_inner`), up to the length of its front.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Section14Composite

variable {W A : Type} (wl : List W → ℕ) (leaf : Disc W A → Bool) (capV : List Step → Disc W A → List ℕ)

theorem mem_tail_of_ne_head {α : Type} {l : List (List Step × α)} {x : List Step × α} (hx : x ∈ l)
    (hne : ∀ y ∈ l.head?, x.1 ≠ y.1) : x ∈ l.tail := by
  cases l with
  | nil => simp at hx
  | cons y l =>
      rcases List.mem_cons.mp hx with rfl | h
      · exact absurd rfl (hne x (by simp))
      · exact h

mutual
/-- **The discs inside a disc of the pruned family carry the coordinates that the disc gives them.** -/
theorem frontVarsOf_inner_mem : ∀ (Δ : Disc W A) (p : List Step) (fr : List ℕ) {δ : Disc W A} {q : List Step},
    (δ, q) ∈ discPrunedFamily leaf Δ →
      ∃ c, ∀ e ∈ frontVarsOf wl leaf capV (p ++ q) c δ, e ∈ frontVarsOf wl leaf capV p fr Δ
  | .local p₀ none b, p, fr, δ, q, h => by
      simp only [discPrunedFamily, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | h
      · exact ⟨fr, fun x hx => by simpa using hx⟩
      · obtain ⟨c, hc⟩ := bodyFrontVarsOf_inner_mem b p (fr.take (bFrontLen wl b)) h
        exact ⟨c, fun x hx => List.mem_cons_of_mem _ (hc x hx)⟩
  | .local p₀ (some l) b, p, fr, δ, q, h => by
      simp only [discPrunedFamily, List.mem_cons, Prod.mk.injEq, List.mem_map] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨e, he, rfl, rfl⟩
      · exact ⟨fr, fun x hx => by simpa using hx⟩
      · obtain ⟨c, hc⟩ := bodyFrontVarsOf_inner_mem b (p ++ [Step.compR]) (fr.take (bFrontLen wl b)) he
        exact ⟨c, fun x hx => List.mem_cons_of_mem _ (hc x (by simpa using hx))⟩
  | .wrap p₀ X chi d, p, fr, δ, q, h => by
      simp only [discPrunedFamily, List.mem_cons, Prod.mk.injEq, List.mem_map] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨e, he, rfl, rfl⟩
      · exact ⟨fr, fun x hx => by simpa using hx⟩
      · obtain ⟨c, hc⟩ := frontVarsOf_inner_mem d (p ++ wrapSteps)
          ((fr.take (dFrontLen wl (.wrap p₀ X chi d))).drop (wl X)) he
        exact ⟨c, fun x hx => List.mem_cons_of_mem _ (hc x (by simpa [wrapSteps] using hx))⟩
  | .bend x, p, fr, δ, q, h => by
      simp only [discPrunedFamily, List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨fr, fun x hx => by simpa using hx⟩
  | .pairing d L Y R pp, p, fr, δ, q, h => by
      simp only [discPrunedFamily, List.mem_cons, Prod.mk.injEq, List.mem_map] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨e, he, rfl, rfl⟩
      · exact ⟨fr, fun x hx => by simpa using hx⟩
      · by_cases hl : leaf (.pairing d L Y R pp) = true
        · simp only [hl, ↓reduceIte] at he
          obtain ⟨c, hc⟩ := frontVarsOf_inner_mem d (p ++ [Step.compL])
            (pairFront (wl L) (fr.take (dFrontLen wl (.pairing d L Y R pp))) (capV p (.pairing d L Y R pp)))
            (List.mem_of_mem_tail he)
          have hne : e.2 ≠ [] := discPrunedFamily_tail_pos_ne_nil leaf d e he
          refine ⟨c, fun x hx => ?_⟩
          have hx' := hc x (by simpa using hx)
          simp only [frontVarsOf, hl, ↓reduceIte]
          refine List.mem_cons_of_mem _ (mem_tail_of_ne_head hx' fun y hy => ?_)
          obtain ⟨rest, hr⟩ := frontVarsOf_head wl leaf capV (p ++ [Step.compL])
            (pairFront (wl L) (fr.take (dFrontLen wl (.pairing d L Y R pp))) (capV p (.pairing d L Y R pp))) d
          rw [hr] at hy
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
          subst hy
          have hpos : x.1 ∈ (frontVarsOf wl leaf capV (p ++ Step.compL :: e.2) c e.1).map Prod.fst :=
            List.mem_map_of_mem hx
          rw [map_fst_frontVarsOf] at hpos
          obtain ⟨f, -, hf⟩ := List.mem_map.mp hpos
          intro heq
          rw [← hf] at heq
          have := congrArg List.length heq
          simp only [List.length_append, List.length_cons, List.length_nil] at this
          have : e.2.length ≠ 0 := fun h0 => hne (List.length_eq_zero_iff.mp h0)
          omega
        · simp only [hl] at he
          obtain ⟨c, hc⟩ := frontVarsOf_inner_mem d (p ++ [Step.compL])
            (pairFront (wl L) (fr.take (dFrontLen wl (.pairing d L Y R pp))) (capV p (.pairing d L Y R pp))) he
          refine ⟨c, fun x hx => ?_⟩
          simp only [frontVarsOf, hl]
          exact List.mem_cons_of_mem _ (hc x (by simpa using hx))
  | .bendFront q₀ d x, p, fr, δ, q, h => by
      simp only [discPrunedFamily, List.mem_cons, Prod.mk.injEq, List.mem_map] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨e, he, rfl, rfl⟩
      · exact ⟨fr, fun x hx => by simpa using hx⟩
      · obtain ⟨c, hc⟩ := frontVarsOf_inner_mem d (p ++ bendFrontSteps)
          (fr.take (dFrontLen wl (.bendFront q₀ d x))) he
        exact ⟨c, fun x hx => List.mem_cons_of_mem _ (hc x (by simpa [bendFrontSteps] using hx))⟩

theorem bodyFrontVarsOf_inner_mem : ∀ (b : Body W A) (p : List Step) (fr : List ℕ) {δ : Disc W A} {q : List Step},
    (δ, q) ∈ bodyPrunedFamily leaf b →
      ∃ c, ∀ e ∈ frontVarsOf wl leaf capV (p ++ q) c δ, e ∈ bodyFrontVarsOf wl leaf capV p fr b
  | .nil, _, _, _, _, h => by simp [bodyPrunedFamily] at h
  | .disc d r, p, fr, δ, q, h => by
      simp only [bodyPrunedFamily, List.mem_append, List.mem_map, Prod.mk.injEq] at h
      rcases h with ⟨e, he, rfl, rfl⟩ | ⟨e, he, rfl, rfl⟩
      · obtain ⟨c, hc⟩ := frontVarsOf_inner_mem d (p ++ [Step.tens_l]) fr he
        exact ⟨c, fun x hx => List.mem_append_left _ (hc x (by simpa using hx))⟩
      · obtain ⟨c, hc⟩ := bodyFrontVarsOf_inner_mem r (p ++ [Step.tens_r]) (fr.drop (dFrontLen wl d)) he
        exact ⟨c, fun x hx => List.mem_append_right _ (hc x (by simpa using hx))⟩
  | .leg w r, p, fr, δ, q, h => by
      simp only [bodyPrunedFamily, List.mem_map, Prod.mk.injEq] at h
      obtain ⟨e, he, rfl, rfl⟩ := h
      obtain ⟨c, hc⟩ := bodyFrontVarsOf_inner_mem r (p ++ [Step.tens_r]) (fr.drop (wl w)) he
      exact ⟨c, fun x hx => hc x (by simpa using hx)⟩
end

theorem frontLookup_of_mem {α : Type} : ∀ {l : List (List Step × α)}, (l.map Prod.fst).Nodup →
    ∀ {x : List Step × α}, x ∈ l → l.lookup x.1 = some x.2
  | [], _, _, hx => by simp at hx
  | y :: l, hnd, x, hx => by
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hx with rfl | h
      · simp [List.lookup]
      · have hne : x.1 ≠ y.1 := fun he => hnd.1 (he ▸ List.mem_map_of_mem h)
        have : (x.1 == y.1) = false := by simpa [beq_iff_eq] using hne
        simp [List.lookup, this, frontLookup_of_mem hnd.2 h]

/-- **The coordinates of the front of the disc paired by a pairing that is not capped**: those of the pairing with the
coordinates of its readers inserted after the letters of `L`, up to the length of the front of the paired disc. -/
theorem frontVarsAt_pairing_inner (Δ : Disc W A) {d : Disc W A} {L Y R : List W} {pp : A} {q : List Step}
    (h : (.pairing d L Y R pp, q) ∈ discPrunedFamily leaf Δ) (hl : leaf (.pairing d L Y R pp) = false) :
    frontVarsAt leaf capV Δ (q ++ [Step.compL]) =
      (pairFront L.length (frontVarsAt leaf capV Δ q) (capV q (.pairing d L Y R pp))).take
        (dFrontLen List.length d) := by
  obtain ⟨c, hc⟩ := frontVarsOf_inner_mem List.length leaf capV Δ [] [] h
  have hnd : ((frontVarsOf List.length leaf capV [] [] Δ).map Prod.fst).Nodup := by
    rw [map_fst_frontVarsOf_nil]; exact nodup_discPrunedFamily leaf Δ
  obtain ⟨rest, hr⟩ := frontVarsOf_head List.length leaf capV (q ++ [Step.compL])
    (pairFront L.length (c.take (dFrontLen List.length (.pairing d L Y R pp))) (capV q (.pairing d L Y R pp))) d
  have hm1 : (q, c.take (dFrontLen List.length (.pairing d L Y R pp))) ∈
      frontVarsOf List.length leaf capV [] [] Δ := hc _ (by simp [frontVarsOf])
  have hm2 : (q ++ [Step.compL], (pairFront L.length (c.take (dFrontLen List.length (.pairing d L Y R pp)))
      (capV q (.pairing d L Y R pp))).take (dFrontLen List.length d)) ∈
      frontVarsOf List.length leaf capV [] [] Δ := by
    refine hc _ ?_
    simp only [List.nil_append, frontVarsOf, hl, Bool.false_eq_true, ite_false]
    exact List.mem_cons_of_mem _ (by rw [hr]; exact List.mem_cons_self)
  unfold frontVarsAt
  rw [frontLookup_of_mem hnd hm1, frontLookup_of_mem hnd hm2]
  rfl

end SymPlGH.Paper.Section14Record
