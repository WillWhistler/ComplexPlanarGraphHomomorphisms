module

public import SymPlGH.Paper.Section14PlusCapSafeRecord
public import SymPlGH.Paper.Section14PlusDiscList

/-! The exact shape and paths of a capped readout, including subsequent cup insertions. -/

@[expose] public section

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Section14Composite

variable {W A : Type} (K : Kinds W A) (Q : W → Prop)

/-- A local tensor with a cap on the first two legs. The other legs and all
later inserted subdiscs are retained. -/
def cappedLocalDisc (p : List W) (t : Term W A) (a : W) (w : List W) (r : Body W A) (pp : A) : Disc W A :=
  .pairing (.local p (some t) (.leg (a :: K.dual a :: w) r)) [] [a] (w ++ r.front K) pp

theorem cappedLocalDisc_term (p : List W) (t : Term W A) (a : W) (w : List W) (r : Body W A) (pp : A) :
    (cappedLocalDisc K p t a w r pp).term K =
      .comp (.comp t (.tensor (.ident (a :: K.dual a :: w)) (r.term K)))
        (.tensor (.ident []) (.tensor (.atom pp) (.ident (w ++ r.front K)))) := by
  simp only [cappedLocalDisc, Disc.term, Body.term]

/-- These are exactly the remaining positions, before reversal of the family.
Only the child displaying the colour legs is omitted. -/
theorem cappedLocalDisc_family (leaf : Disc W A → Bool) (p : List W) (t : Term W A) (a : W)
    (w : List W) (r : Body W A) (pp : A) (h : leaf (cappedLocalDisc K p t a w r pp) = true) :
    discPrunedFamily leaf (cappedLocalDisc K p t a w r pp) =
      (cappedLocalDisc K p t a w r pp, []) ::
        (bodyPrunedFamily leaf r).map fun e => (e.1, Step.compL :: Step.compR :: Step.tens_r :: e.2) := by
  unfold cappedLocalDisc at h ⊢
  rw [discPrunedFamily_capped _ _ _ _ _ _ h]
  simp [discPrunedFamily, bodyPrunedFamily, List.map_map, Function.comp_def]

/-- Safety and validity identify the two leading legs and the whole remaining front. -/
theorem cappedLocalDisc_of_pair {d : Disc W A} {L Y R : List W} {pp : A}
    (hs : Disc.SafePairs K Q (.pairing d L Y R pp)) (hv : Disc.Valid K (.pairing d L Y R pp))
    (hm : ¬ ∀ a ∈ Y, Q a) :
    ∃ p t a w r, ¬ Q a ∧
      Disc.pairing d L Y R pp = cappedLocalDisc K p t a w r pp ∧
      Body.Valid K r ∧ Body.SafePairs K Q r ∧ K.src pp = [a, K.dual a] ∧ K.tgt pp = [] := by
  obtain ⟨hchild, h⟩ := hs
  obtain ⟨hL, hY, _, p, t, a, b, w, r, rfl⟩ := h.resolve_left hm
  subst L
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hY
  obtain ⟨hd, hf, _, hp, ht⟩ := hv
  simp only [Disc.front, Body.front, dualStr, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append, List.cons.injEq] at hf
  obtain ⟨rfl, rfl, rfl⟩ := hf
  simp only [Disc.SafePairs, Body.SafePairs] at hchild
  exact ⟨p, t, a, w, r, fun ha => hm (by simpa using ha), rfl, hd.1, hchild, by simpa [dualStr] using hp, ht⟩

end SymPlGH.Paper.Section14Record
