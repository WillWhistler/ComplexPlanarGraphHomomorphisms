module

public import SymPlGH.Paper.Section14PlusCapSafePairs
public import SymPlGH.Paper.Section14PlusDiscList

/-!
# Front letters of the pruned family of Lemma 14.36

The readout marker contracts the pairing and its immediate local child into one
disc. It keeps the inserted discs in the body, with their original positions.
The safe-pairing invariant identifies the two legs consumed by the cap. All
letters of the remaining body occur in the front of the pairing.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Section14Composite

variable {W A Ω : Type} (K : Kinds W A) (Q : W → Prop)

section Pruned

/-- The part of the first leg following the two capped letters and the remaining
body form precisely the right context of this pairing. -/
theorem readCap_front_eq {p : List W} {t : Term W A} {a b : W} {w : List W} {r : Body W A}
    {Y R : List W} {pp : A} (hy : Y.length = 1)
    (hv : (Disc.pairing (.local p (some t) (.leg (a :: b :: w) r)) [] Y R pp).Valid K) :
    w ++ r.front K = R := by
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hy
  have h := hv.2.1
  simp only [Disc.front, Body.front, dualStr, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil, List.reverse_singleton, List.cons.injEq] at h
  exact h.2.2

mutual
/-- Purity of all fronts in the pruned family. The marker must absorb the child
of each pairing which removes a letter outside the class. -/
theorem front_of_mem_discPruned (hdual : ∀ a, Q a → Q (K.dual a)) (leaf : Disc W A → Bool)
  (hleaf : ∀ d L Y R pp, leaf (.pairing d L Y R pp) ≠ true → ∀ a ∈ Y, Q a) :
    ∀ (Δ : Disc W A), Δ.Valid K → Δ.SafePairs K Q → (∀ a ∈ Δ.front K, Q a) →
      ∀ e ∈ discPrunedFamily leaf Δ, ∀ a ∈ e.1.front K, Q a
  | .local p none b, hv, hs, hf, e, he => by
      simp only [discPrunedFamily, List.mem_cons] at he
      rcases he with rfl | he
      · exact hf
      · exact front_of_mem_bodyPruned hdual leaf hleaf b hv.1 hs hf e he
  | .local p (some l) b, hv, hs, hf, e, he => by
      simp only [discPrunedFamily, List.mem_cons, List.mem_map] at he
      rcases he with rfl | ⟨e', he', rfl⟩
      · exact hf
      · exact front_of_mem_bodyPruned hdual leaf hleaf b hv.1 hs hf e' he'
  | .wrap p X chi d, hv, hs, hf, e, he => by
      simp only [discPrunedFamily, List.mem_cons, List.mem_map] at he
      rcases he with rfl | ⟨e', he', rfl⟩
      · exact hf
      · simp only [Disc.front, List.mem_append] at hf
        exact front_of_mem_discPruned hdual leaf hleaf d hv.1 hs (fun a ha => hf a (.inr (.inl ha))) e' he'
  | .bend x, _, _, hf, e, he => by
      simp only [discPrunedFamily, List.mem_singleton] at he
      subst he
      exact hf
  | .pairing d L Y R pp, hv, hs, hf, e, he => by
      simp only [discPrunedFamily, List.mem_cons] at he
      rcases he with rfl | he
      · exact hf
      · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
        by_cases hy : ∀ a ∈ Y, Q a
        · have he'' : e' ∈ discPrunedFamily leaf d := by
            split_ifs at he'
            · exact List.mem_of_mem_tail he'
            · exact he'
          apply front_of_mem_discPruned hdual leaf hleaf d hv.1 hs.1 _ e' he''
          simp only [Disc.front, List.mem_append] at hf
          rw [hv.2.1]
          intro a ha
          simp only [List.mem_append, dualStr, List.mem_reverse, List.mem_map] at ha
          rcases ha with ((ha | ha) | ⟨x, hx, rfl⟩) | ha
          · exact hf a (.inl ha)
          · exact hy a ha
          · exact hdual x (hy x hx)
          · exact hf a (.inr ha)
        · have hm : leaf (.pairing d L Y R pp) = true := by
            by_contra h
            exact hy (hleaf d L Y R pp h)
          rw [ite_eq_left hm] at he'
          obtain ⟨rfl, hY, -, p, t, a, b, w, r, rfl⟩ := hs.2.resolve_left hy
          have hR := readCap_front_eq K hY hv
          simp only [discPrunedFamily, List.tail_cons, bodyPrunedFamily, List.mem_map] at he'
          obtain ⟨_, ⟨f, hfr, rfl⟩, rfl⟩ := he'
          have hr : ∀ x ∈ r.front K, Q x := by
            simp only [Disc.front, List.nil_append, ← hR, List.mem_append] at hf
            exact fun x hx => hf x (.inr hx)
          exact front_of_mem_bodyPruned hdual leaf hleaf r hv.1.1 hs.1 hr f hfr
  | .bendFront q d x, hv, hs, hf, e, he => by
      simp only [discPrunedFamily, List.mem_cons, List.mem_map] at he
      rcases he with rfl | ⟨e', he', rfl⟩
      · exact hf
      · simp only [Disc.front, List.mem_append] at hf
        exact front_of_mem_discPruned hdual leaf hleaf d hv.1 hs (fun a ha => hf a (.inl ha)) e' he'

/-- The corresponding property for the juxtaposition of a local tensor. -/
theorem front_of_mem_bodyPruned (hdual : ∀ a, Q a → Q (K.dual a)) (leaf : Disc W A → Bool)
  (hleaf : ∀ d L Y R pp, leaf (.pairing d L Y R pp) ≠ true → ∀ a ∈ Y, Q a) :
    ∀ (b : Body W A), b.Valid K → b.SafePairs K Q → (∀ a ∈ b.front K, Q a) →
      ∀ e ∈ bodyPrunedFamily leaf b, ∀ a ∈ e.1.front K, Q a
  | .nil, _, _, _, e, he => by simp [bodyPrunedFamily] at he
  | .disc d r, hv, hs, hf, e, he => by
      simp only [bodyPrunedFamily, List.mem_append, List.mem_map] at he
      simp only [Body.front, List.mem_append] at hf
      rcases he with ⟨e', he', rfl⟩ | ⟨e', he', rfl⟩
      · exact front_of_mem_discPruned hdual leaf hleaf d hv.1 hs.1 (fun a ha => hf a (.inl ha)) e' he'
      · exact front_of_mem_bodyPruned hdual leaf hleaf r hv.2 hs.2 (fun a ha => hf a (.inr ha)) e' he'
  | .leg w r, hv, hs, hf, e, he => by
      simp only [bodyPrunedFamily, List.mem_map] at he
      simp only [Body.front, List.mem_append] at hf
      obtain ⟨e', he', rfl⟩ := he
      exact front_of_mem_bodyPruned hdual leaf hleaf r hv hs (fun a ha => hf a (.inr ha)) e' he'
end

variable (hdual : ∀ a, Q a → Q (K.dual a)) (leaf : Disc W A → Bool)
  (hleaf : ∀ d L Y R pp, leaf (.pairing d L Y R pp) ≠ true → ∀ a ∈ Y, Q a)

include hdual hleaf in
/-- Backward closure of the fronts at every station in the actual fold list. -/
theorem front_of_mem_plusDiscList {Δ : Disc W A} {stations : Disc W A → List Step → List Ω}
    (hv : Δ.Valid K) (hs : Δ.SafePairs K Q) (hf : ∀ a ∈ Δ.front K, Q a)
    {e : Disc W A × List Step × Ω} (he : e ∈ plusDiscList Δ leaf stations) :
    ∀ a ∈ e.1.front K, Q a :=
  front_of_mem_discPruned K Q hdual leaf hleaf Δ hv hs hf (e.1, e.2.1) (mem_plusDiscList.mp he).1

end Pruned

section Leaf

variable [DecidablePred Q]

/-- Mark exactly those pairings which remove a letter outside the class. -/
def readCapLeaf : Disc W A → Bool
  | .pairing _ _ Y _ _ => !Y.all (fun a => decide (Q a))
  | _ => false

theorem readCapLeaf_pairing {d : Disc W A} {L Y R : List W} {pp : A} :
    readCapLeaf Q (.pairing d L Y R pp) ≠ true ↔ ∀ a ∈ Y, Q a := by
  simp [readCapLeaf]

variable {Δ : Disc W A} {stations : Disc W A → List Step → List Ω}

/-- All fronts of the pruned family with the concrete readout test. -/
theorem front_of_mem_readCapPruned (hdual : ∀ a, Q a → Q (K.dual a)) (hv : Δ.Valid K)
    (hs : Δ.SafePairs K Q)
    (hf : ∀ a ∈ Δ.front K, Q a) {e : Disc W A × List Step}
    (he : e ∈ discPrunedFamily (readCapLeaf Q) Δ) : ∀ a ∈ e.1.front K, Q a :=
  front_of_mem_discPruned K Q hdual (readCapLeaf Q) (fun _ _ _ _ _ => (readCapLeaf_pairing Q).mp)
    Δ hv hs hf e he

/-- All fronts of the fold list with the concrete readout test. -/
theorem front_of_mem_readCapPlus (hdual : ∀ a, Q a → Q (K.dual a)) (hv : Δ.Valid K)
    (hs : Δ.SafePairs K Q)
    (hf : ∀ a ∈ Δ.front K, Q a) {e : Disc W A × List Step × Ω}
    (he : e ∈ plusDiscList Δ (readCapLeaf Q) stations) : ∀ a ∈ e.1.front K, Q a :=
  front_of_mem_readCapPruned K Q hdual hv hs hf (e := (e.1, e.2.1)) (mem_plusDiscList.mp he).1

end Leaf

section Shape

mutual
/-- Safety of pairings holds throughout the family, including absorbed discs. -/
theorem safePairs_of_mem_family :
    ∀ (Δ : Disc W A), Δ.SafePairs K Q → ∀ e ∈ Δ.family, e.1.SafePairs K Q
  | .local p none b, h, e, he => by
      simp only [Disc.family, List.mem_cons] at he
      rcases he with rfl | he
      · exact h
      · exact safePairs_of_mem_bodyFamily b h e he
  | .local p (some l) b, h, e, he => by
      simp only [Disc.family, List.mem_cons, List.mem_map] at he
      rcases he with rfl | ⟨e', he', rfl⟩
      · exact h
      · exact safePairs_of_mem_bodyFamily b h e' he'
  | .wrap p X chi d, h, e, he => by
      simp only [Disc.family, List.mem_cons, List.mem_map] at he
      rcases he with rfl | ⟨e', he', rfl⟩
      · exact h
      · exact safePairs_of_mem_family d h e' he'
  | .bend x, h, e, he => by
      simp only [Disc.family, List.mem_singleton] at he
      subst he
      exact h
  | .pairing d L Y R pp, h, e, he => by
      simp only [Disc.family, List.mem_cons, List.mem_map] at he
      rcases he with rfl | ⟨e', he', rfl⟩
      · exact h
      · exact safePairs_of_mem_family d h.1 e' he'
  | .bendFront q d x, h, e, he => by
      simp only [Disc.family, List.mem_cons, List.mem_map] at he
      rcases he with rfl | ⟨e', he', rfl⟩
      · exact h
      · exact safePairs_of_mem_family d h e' he'

/-- Pairing safety of a body passes to each disc of the juxtaposition. -/
theorem safePairs_of_mem_bodyFamily :
    ∀ (b : Body W A), b.SafePairs K Q → ∀ e ∈ b.family, e.1.SafePairs K Q
  | .nil, _, e, he => by simp [Body.family] at he
  | .disc d r, h, e, he => by
      simp only [Body.family, List.mem_append, List.mem_map] at he
      rcases he with ⟨e', he', rfl⟩ | ⟨e', he', rfl⟩
      · exact safePairs_of_mem_family d h.1 e' he'
      · exact safePairs_of_mem_bodyFamily r h.2 e' he'
  | .leg w r, h, e, he => by
      simp only [Body.family, List.mem_map] at he
      obtain ⟨e', he', rfl⟩ := he
      exact safePairs_of_mem_bodyFamily r h e' he'
end

variable [DecidablePred Q] {Δ : Disc W A} {stations : Disc W A → List Step → List Ω}

/-- A safe pairing detected by the readout test is a cap over a local tensor. -/
theorem shape_of_readCapLeaf (hs : Δ.SafePairs K Q) (hm : readCapLeaf Q Δ = true) :
    ∃ d L Y R pp, Δ = .pairing d L Y R pp ∧ ReadCapShape K d L Y R := by
  cases Δ with
  | pairing d L Y R pp =>
      refine ⟨d, L, Y, R, pp, rfl, hs.2.resolve_left ?_⟩
      exact fun hy => (readCapLeaf_pairing Q).mpr hy hm
  | _ => simp [readCapLeaf] at hm

/-- Every marked member of the family is a genuine readout cap. -/
theorem shape_of_readCapLeaf_family (hs : Δ.SafePairs K Q) {e : Disc W A × List Step}
    (he : e ∈ Δ.family) (hm : readCapLeaf Q e.1 = true) :
    ∃ d L Y R pp, e.1 = .pairing d L Y R pp ∧ ReadCapShape K d L Y R :=
  shape_of_readCapLeaf K Q (safePairs_of_mem_family K Q Δ hs e he) hm

/-- The same shape for a marked member of the pruned family. -/
theorem shape_of_readCapLeaf_pruned (hs : Δ.SafePairs K Q) {e : Disc W A × List Step}
    (he : e ∈ discPrunedFamily (readCapLeaf Q) Δ) (hm : readCapLeaf Q e.1 = true) :
    ∃ d L Y R pp, e.1 = .pairing d L Y R pp ∧ ReadCapShape K d L Y R :=
  shape_of_readCapLeaf_family K Q hs (mem_family_of_mem_discPruned (readCapLeaf Q) Δ e he) hm

/-- The same shape for every marked disc at a station in the actual list. -/
theorem shape_of_readCapLeaf_plus (hs : Δ.SafePairs K Q) {e : Disc W A × List Step × Ω}
    (he : e ∈ plusDiscList Δ (readCapLeaf Q) stations) (hm : readCapLeaf Q e.1 = true) :
    ∃ d L Y R pp, e.1 = .pairing d L Y R pp ∧ ReadCapShape K d L Y R :=
  shape_of_readCapLeaf_pruned K Q hs (e := (e.1, e.2.1)) (mem_plusDiscList.mp he).1 hm

end Shape

end SymPlGH.Paper.Section14Record
