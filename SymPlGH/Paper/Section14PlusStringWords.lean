module

public import SymPlGH.Paper.Section14StepsRouteNumbered
public import SymPlGH.Evaluation.Odd.Record.MoritaAppend
public import SymPlGH.Evaluation.Odd.Record.ReadCupRows

/-!
# The matching of a selected word is the composite of the matchings of its letters (Lemma 14.48(b),(c))

When every letter of a selected word is matched by a bijection of the blocks (`M.leftOf [s] c = some (E s c)`), the
composite partial bijection of the word is the composite of these bijections, the first letter outermost
(`leftOf_eq_wordPerm`): a concatenation composes its parts (`leftOf_append_of_perms`, `MoritaLines.leftOf_append`),
and the reversed word of the duals of the letters, each at the slot of its letter, has the inverse composite
(`leftOf_reverse_dual`) when the dual of every letter is matched by the inverse bijection, as it is at Morita lines
with the transposed lines of the duals (`dual_matching_of_dualLines`, Lemma 14.33).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsRouteNumbered
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (M : MoritaLines R laws)
  (E : (Σ a : Fin R.letters, Fin (R.readerCount a)) → Equiv.Perm (Fin M.blocks))

/-- **The matching of a selected word is the composite of the matchings of its letters**, the first letter outermost,
when every letter is matched by a bijection. -/
theorem leftOf_eq_wordPerm : ∀ sw : SelWord R, (∀ s ∈ sw, ∀ c, M.leftOf [s] c = some (E s c)) →
    ∀ c, M.leftOf sw c = some (wordPerm M E sw c)
  | [], _, c => rfl
  | s :: rest, h, c => by
      have ih := leftOf_eq_wordPerm rest (fun s' hs' => h s' (List.mem_cons_of_mem _ hs'))
      rw [show s :: rest = [s] ++ rest from rfl, MoritaLines.leftOf_append, ih c, Option.bind_some,
        h s List.mem_cons_self]
      rfl

/-- **The matching of a concatenation is the matching of its second part followed by that of its first.** -/
theorem leftOf_append_of_perms (sw sw' : SelWord R) (hs : ∀ s ∈ sw, ∀ c, M.leftOf [s] c = some (E s c))
    (hs' : ∀ s ∈ sw', ∀ c, M.leftOf [s] c = some (E s c)) (c : Fin M.blocks) :
    M.leftOf (sw ++ sw') c = some (wordPerm M E sw (wordPerm M E sw' c)) := by
  rw [MoritaLines.leftOf_append, leftOf_eq_wordPerm M E sw' hs' c, Option.bind_some, leftOf_eq_wordPerm M E sw hs]

/-- **The reversed word of the duals has the inverse matching** (Lemma 14.48(c)), when the dual of every letter is
matched by the inverse bijection. -/
theorem leftOf_reverse_dual
    (d : (Σ a : Fin R.letters, Fin (R.readerCount a)) → (Σ a : Fin R.letters, Fin (R.readerCount a)))
    (sw : SelWord R) (hs : ∀ s ∈ sw, ∀ c, M.leftOf [d s] c = some (E (d s) c)) (hinv : ∀ s ∈ sw, E (d s) = (E s)⁻¹)
    (c : Fin M.blocks) : M.leftOf (sw.reverse.map d) c = some ((wordPerm M E sw)⁻¹ c) := by
  rw [leftOf_eq_wordPerm M E _ (fun s hs' => by
    obtain ⟨s', hs'', rfl⟩ := List.mem_map.mp hs'
    exact hs s' (List.mem_reverse.mp hs'')), wordPerm_reverse M E d sw hinv]

/-- **At Morita lines with the transposed lines of the duals the dual of a line letter, at the slot of the same number,
is matched by the inverse bijection** (Lemma 14.33). -/
theorem dual_matching_of_dualLines (hDL : M.DualLines) (a : Fin R.letters) (i : Fin (R.readerCount a))
    (i' : Fin (R.readerCount (R.dual a))) (hii : i.val = i'.val) (hl : M.isLine a) (hld : M.isLine (R.dual a))
    (e : Equiv.Perm (Fin M.blocks)) (he : ∀ c, M.leftOf [⟨a, i⟩] c = some (e c)) :
    ∀ c, M.leftOf [⟨R.dual a, i'⟩] c = some (e⁻¹ c) := by
  have hm : ∀ b c, M.mult a i b c = if b = e c then 1 else 0 := by
    intro b c
    by_cases hb : b = e c
    · subst hb
      have h1 := M.line_rankOne a hl i (e c) c
      have h2 : 0 < M.mult a i (e c) c := M.mult_of_leftOf_single (he c)
      simp only [↓reduceIte]
      omega
    · simp only [hb, ↓reduceIte]
      by_contra h0
      have hpos : 0 < M.mult a i b c := Nat.pos_of_ne_zero h0
      have h3 := M.leftOf_single hl i hpos
      rw [he c] at h3
      exact hb (Option.some.inj h3).symm
  have hd := lines_dual_matching M hDL a i i' hii hl hld e hm
  intro c
  exact M.leftOf_single hld i' (by rw [hd (e⁻¹ c) c]; simp)

end SymPlGH.Paper.Section14Record
