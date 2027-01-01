module

public import SymPlGH.Even.Direct.Route.RouteLeafWalk

/-!
# The entry and the turn slots of a table node under the condition of the walk

Lemma 14.37, read in the labelled frame of Section 13.

Under the condition of the walk at the typed datum (`routeQt`) a table node expands, so its label has an entry of the
table on the words of its ports, and the oracle value at its offset has as many letters as the node has word
coordinates: the labelling agrees with the turns read from the oracle at the word coordinates (`routeQt_table`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Table


variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {laws : RT.Laws} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  (un : Fin RT.letters → Fin R₀.letters) (hun : ∀ x, RT.readerCount x = readers (un x))
  (act : H → RT.Perms → RT.Perms) (PT : DecoProgram) (DT : DecoReading RT) (hunlo : ∀ l a, un (T.lo l a) = a)
  (hS : T.ActsOnSorts readers hreaders act)
  (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den PT DT (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den PT DT (.ref a m b))).map un) (refLift T un PT DT a b))
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (lo₀ : Letter → Fin R₀.letters) (hd₀ : ∀ a, lo₀ (dualLetter a) = R₀.dual (lo₀ a))
  (rail : Letter → Bool) (table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀)))
  (ws : WordProgram) (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT)
  (cl : ℕ → Fin RT.letters) (tr : Letter → ℕ → ℕ) (trLabel : ℕ) {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d)
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel readers → TSel readers) (code : RT.Perms ↪ Fin d)
  (A : H → Matrix RT.Reg RT.Reg L.K) (lo' : Letter → Fin RT.letters) (tl : Letter → H → Letter)
  (hrL : ∀ a, readers a ≤ d) (wp : CExpr R₀.signature → List ℕ)


omit [Fintype H] in
/-- **A table node under the condition of the walk has an entry, and its oracle value one letter per word
coordinate** (Sections 13 and 14). -/
theorem routeQt_table (Or Ir : ℕ → DecoSel RT RT.Perms) {l : ℕ} {a b : ℕ × Bool} {y : List (Fin d)} {off : ℕ}
    {ρ : H} (h : routeQt T readers act PT DT lo₀ hd₀ rail table₀ ws trLabel hr code A lo' tl hrL wp (laws := laws)
      (mat := mat) Or Ir (.table l a b) y off ρ) :
    ∃ e₀, table₀ l (portWordAt ws a) (portWordAt ws b) = some e₀ ∧
      (DecoSel.den PT DT (Or off)).length = (wp (.table l a b)).length := by
  obtain ⟨⟨E, ps, hE, ℓ, -, -, hag⟩, -⟩ := h
  have hlen := hag.length_eq
  simp only [wordCoords, oracleTurns, length_selTurns] at hlen
  simp only [CExpr.expandVars] at hE
  cases he : table₀ l (portWordAt ws a) (portWordAt ws b) with
  | none =>
      have : (datumExpansionAt lo₀ hd₀ rail table₀).table l (portWordAt ws a) (portWordAt ws b) = none := he
      rw [this] at hE
      cases hE
  | some e₀ => exact ⟨e₀, rfl, hlen.symm⟩

end Table

end SymPlGH.Record.Direct
