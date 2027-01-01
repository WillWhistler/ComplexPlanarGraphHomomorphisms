module

public import SymPlGH.Algorithm.Bands.FirstOccSum

/-!
# Many subwords of one node

See Section 43. Subwords of one node at a list of keys (first value, length) are written one after the
other (`WProg.sliceAll`), each with its node (`WProg.sliceAll_spec`); a subword is a node of the extended program
(`WProg.slice_lt`), so later nodes keep their words.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

namespace WProg

/-- **The subwords of a node at a list of keys** (first value, length), written one after the other, with their
nodes. -/
def sliceAll (root : ℕ) : WProg → List (ℕ × ℕ) → WProg × List ℕ
  | ps, [] => (ps, [])
  | ps, k :: ks => ((sliceAll root (slice ps root k.1 k.2).1 ks).1,
      (slice ps root k.1 k.2).2 :: (sliceAll root (slice ps root k.1 k.2).1 ks).2)

/-- **The subwords at a list of keys**: the program is extended, one node per key, the node of a key has its subword. -/
theorem sliceAll_spec (root : ℕ) : ∀ (ks : List (ℕ × ℕ)) (ps : WProg), root < ps.length →
    (∃ extra, (sliceAll root ps ks).1 = ps ++ extra) ∧ (sliceAll root ps ks).2.length = ks.length ∧
      ∀ t < ks.length, (sliceAll root ps ks).2.getD t 0 < (sliceAll root ps ks).1.length ∧
        ∀ {V : Type} (val : ℕ → V) (act : ℕ → V → V),
          word val act (sliceAll root ps ks).1 ((sliceAll root ps ks).2.getD t 0) =
            ((word val act ps root).drop (ks.getD t (0, 0)).1).take (ks.getD t (0, 0)).2 := by
  intro ks
  induction ks with
  | nil => intro ps _; exact ⟨⟨[], by simp [sliceAll]⟩, rfl, fun t ht => absurd ht (by simp)⟩
  | cons k ks ih =>
      intro ps hroot
      obtain ⟨⟨e1, h1⟩, w1⟩ := slice_spec ps root k.1 k.2
      have hlt1 := slice_lt ps hroot k.1 k.2
      have hroot' : root < (slice ps root k.1 k.2).1.length := by rw [h1, List.length_append]; omega
      obtain ⟨⟨e2, h2⟩, hlen, hw⟩ := ih _ hroot'
      refine ⟨⟨e1 ++ e2, by simp only [sliceAll]; rw [h2, h1, List.append_assoc]⟩,
        by simp only [sliceAll, List.length_cons, hlen], fun t ht => ?_⟩
      cases t with
      | zero =>
          simp only [sliceAll, List.getD_cons_zero]
          refine ⟨by rw [h2, List.length_append]; omega, fun val act => ?_⟩
          rw [h2, word_append val act _ _ hlt1, w1]
      | succ t =>
          simp only [sliceAll, List.getD_cons_succ]
          obtain ⟨hlt, hwt⟩ := hw t (by simp only [List.length_cons] at ht; omega)
          refine ⟨hlt, fun val act => ?_⟩
          rw [hwt val act, h1, word_append val act _ _ hroot]

end WProg

end SymPlGH.Algorithm.Bands
