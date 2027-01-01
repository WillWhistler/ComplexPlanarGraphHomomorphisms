module

public import SymPlGH.Paper.Section14CompositePairsIn
public import SymPlGH.Paper.Section14PlusDiscFrontVarsPlus
public import SymPlGH.Paper.Section14PlusExpandAt

/-!
# The disc of the root of a closed record: its front and its pairings (proof of Lemma 14.36)

The disc `D⁺` of the root of a closed record (Lemma 14.43) is valid (`discAt_valid`) and has the empty front, as its
term reads the value of the root, whose target is empty (`discAt_front_nil`). Every pairing of its family has listed
outer strings and is a closing, the cap of a port, or a rotation, the cap of the leaves of the listed string `Y^∨`
(`discAt_plusPairings`): the outer strings are identities of the term of the pairing, `Y Y^∨` is the source of its part,
and the part is that of a closing or of a rotation (`Record.familyPairs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite
open SymPlGH.Record.Direct (Letter Word dualLetter CExpr WordProgram)
open SymPlGH.Decision.Even.Exist

variable {P : PlusData} {Cat : PlusCatalogue P} {dimE : ℕ → ℕ} {K : RecordKit} {wk : ℕ → Word} {m : ℕ}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {r : Record}

/-- **The disc of a node of a record is valid** (C1)–(C3), under the hypotheses of the value of the discs. -/
theorem discAt_valid (H : ValueHyps Cat dimE K wk m leg r) (hnc : NoColourLegs Cat K r) {i : ℕ}
    (hi : i < r.exprs.length) {Δ : Disc Letter (Section14Composite.Piece P)} (hΔ : Record.discAt Cat leg K r i = some Δ) :
    Δ.Valid (plusKinds Cat r.program) := by
  obtain ⟨S, T, hL, -, -, -⟩ := H.typed i hi
  exact ((parts_ok H hnc i hi S T hL).1 Δ (by rw [← Record.discAt_eq]; exact hΔ)).1

/-- **The disc of the root of a closed record has the empty front**: its term reads the value of the root, whose
target is empty. -/
theorem discAt_front_nil (H : ValueHyps Cat dimE K wk m leg r) (hnc : NoColourLegs Cat K r)
    (hrot : RotLaws Cat dimE K) {root : ℕ} (hroot : root < r.exprs.length) (htgt : (nodeValue K r root).tgt = [])
    {Δ : Disc Letter (Section14Composite.Piece P)} (hΔ : Record.discAt Cat leg K r root = some Δ) :
    Δ.front (plusKinds Cat r.program) = [] := by
  obtain ⟨-, -, rd⟩ := (nodes_val H hnc hrot root hroot).1 Δ (by rw [← Record.discAt_eq]; exact hΔ)
  have hv := discAt_valid H hnc hroot hΔ
  have hK := kindsVal_pieceVal (pw := Cat.plusProgram r.program) Cat r.program
  have h1 := rd.2.1
  rw [Term.val_tgt hK, htgt, (Disc.term_typed (plusKinds Cat r.program) Δ hv).2.2] at h1
  rw [h1]
  rfl

/-- **The pairings of the disc of a node of a record** (Lemma 14.43): every pairing of its family has listed outer
strings and is the cap of a port (a closing) or the cap of the leaves of the listed string `Y^∨` (a rotation). -/
theorem discAt_plusPairings (H : ValueHyps Cat dimE K wk m leg r) (hnc : NoColourLegs Cat K r)
    (hrot : RotLaws Cat dimE K) {i : ℕ} (hi : i < r.exprs.length) {Δ : Disc Letter (Section14Composite.Piece P)}
    (hΔ : Record.discAt Cat leg K r i = some Δ) : PlusPairings Cat r.program Δ := by
  intro e he d Lw Y Rw a hx
  have hv := discAt_valid H hnc hi hΔ
  have hve := (Disc.family_sub (plusKinds Cat r.program) Δ hv e he).2
  have hpd := partsDen_at_disc H hnc hrot hi hΔ hv he
  have hG := ((Record.familyPairs Cat leg K r i hi).1 Δ (by rw [← Record.discAt_eq]; exact hΔ)).pairing he hx
  rw [hx] at hve hpd
  obtain ⟨-, -, -, hsrc, -⟩ := hve
  have hL : Cat.Listed Lw := hpd.2 Lw (by simp [Disc.term, Term.idents])
  have hR : Cat.Listed Rw := hpd.2 Rw (by simp [Disc.term, Term.idents])
  have ha : Cat.Listed a.src := (hpd.1 a (by simp [Disc.term, Term.parts])).2.1
  have hY : Cat.Listed (WordNode.dualWord Y) := by
    intro x hx'
    refine ha x ?_
    have e1 : a.src = Y ++ dualStr (plusKinds Cat r.program) Y := hsrc
    rw [e1, dualStr_eq]
    exact List.mem_append_right _ hx'
  refine ⟨hL, hR, ?_⟩
  by_cases hc : ∃ q, a.expr = CExpr.cap q
  · exact Or.inl hc
  · exact Or.inr ⟨fun q h => hc ⟨q, h⟩, hG.resolve_left hc, hY⟩

end SymPlGH.Paper.Section14Record
