module

public import SymPlGH.Evaluation.Odd.Record.TypedMemoHandle

/-!
# The turn slot of a transport node at the typed datum

Lemma 14.37, at the typed datum (Lemma 14.24).

At a transport node of the typed datum (`TransportNodeT`), the port word of the key is a travelling word `Y` followed
by the current `N` and the expression of the node is the transport read of `N` through `Y`; its one reader slot is that
of its bounded read. So the selected word of the turn slot of the new current, read on a tuple of turn values of the
reader slots of a labelling of the node, is the one letter of the new current at the slot of the reader
(`slotSel_transportNodeT`), and its letters are the new current (`letters_slotSel_transportNodeT`), whatever the
labelling.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Slot

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (lo' : Letter → Fin R.letters)
  (hd' : ∀ a, lo' (dualLetter a) = R.dual (lo' a)) (P' : DecoProgram) (lo : ℕ → Letter → Fin R.letters)
  (cl : ℕ → Fin R.letters) (tr : Letter → ℕ → ℕ) (tp : Letter → ℕ → Fin R.signature.coupons)
  (tin : ∀ x M, R.signature.input (tp x M) = [lo M x, cl M])
  (tout : ∀ x M, R.signature.output (tp x M) = [cl (tr x M), lo M x])
  (capG : ∀ (N : ℕ) (y : Letter), OExpr R.signature [lo N y, lo (tr y N) (dualLetter y)] [])
  {Q : Letter → Prop} (natural : ∀ x, Q x → ∀ N, R.NaturalCoupon laws (tp x N))

include natural in
/-- **The selected word of the turn slot of the new current at a transport node** (Lemma 14.37): on the turn values of
the reader slots of any labelling of the node, the one letter of the new current, the current after the travelling
word of the port word of the key, at the slot of the reader. -/
theorem slotSel_transportNodeT {i : ℕ} {b : Bool} {E : Σ u v, OExpr R.signature u v}
    (hT : TransportNodeT lo' hd' P' lo cl tr tp tin tout capG Q i b E) {d : ℕ}
    (ℓ : Expr.Labels R.Perms R.readerCount E.2.2) (τ : List (Fin d)) (hτ : readVals E.2.2 ℓ = τ.map Fin.val) :
    ∃ x, slotSel (cl (trW tr (pw (eraseDecorated P') i b).dropLast (lastCur (pw (eraseDecorated P') i b)))) τ =
      [⟨cl (trW tr (pw (eraseDecorated P') i b).dropLast (lastCur (pw (eraseDecorated P') i b))), x⟩] := by
  obtain ⟨Y, N, hpwY, hYQ, hsig, -⟩ := hT
  subst hsig
  have hY : (pw (eraseDecorated P') i b).dropLast = Y := by rw [hpwY, List.dropLast_concat]
  have hN : lastCur (pw (eraseDecorated P') i b) = N := by rw [hpwY, lastCur_snoc]
  rw [hY, hN]
  exact ⟨_, slotSel_transportReadS_of natural Y N hYQ ℓ τ hτ⟩

include natural in
/-- **The letters of the turn slot of the new current at a transport node** are the new current. -/
theorem letters_slotSel_transportNodeT {i : ℕ} {b : Bool} {E : Σ u v, OExpr R.signature u v}
    (hT : TransportNodeT lo' hd' P' lo cl tr tp tin tout capG Q i b E) {d : ℕ}
    (ℓ : Expr.Labels R.Perms R.readerCount E.2.2) (τ : List (Fin d)) (hτ : readVals E.2.2 ℓ = τ.map Fin.val) :
    SelWord.letters (slotSel (cl (trW tr (pw (eraseDecorated P') i b).dropLast (lastCur (pw (eraseDecorated P') i b))))
      τ) = [cl (trW tr (pw (eraseDecorated P') i b).dropLast (lastCur (pw (eraseDecorated P') i b)))] := by
  obtain ⟨x, hx⟩ := slotSel_transportNodeT lo' hd' P' lo cl tr tp tin tout capG natural hT ℓ τ hτ
  rw [hx]
  rfl

end Slot

end SymPlGH.Record.Direct
