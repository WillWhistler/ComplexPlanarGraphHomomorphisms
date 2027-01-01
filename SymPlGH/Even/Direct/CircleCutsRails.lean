module

public import SymPlGH.Even.Direct.Even.EvenRouteCircleCuts
public import SymPlGH.Even.Direct.CircleCutsWriters

/-!
# No circle is cut on a word of rails

Lemma 14.34 (a circle inside an owner is cut at its first read cap letter, off
the rails) and Lemma 14.22 (the enlarged leaf of a decoder closes the dual strand between the two rails).

A cut of a circle is a read cap letter, and the read cap letters are off the rails, so no cut lies on a cap word of
rail letters (`not_mem_circleCuts_of_rails`), and the compiled cap of such a word has no read layer
(`capPiecesAt_circleCuts_eq_nil`). The caps of the enlarged recipe of an island owner close only the dual strand
(`TreeAddrs.capAddrs_islandJE`), a word of rails when the word of the dual strand is (`capWords_rails_islandJE`), and a
respelling keeps the words of the caps (`capWords_rails_respell`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

variable (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool)

/-- **No circle is cut on a cap word of rail letters** (Lemma 14.34): a cut is a read cap letter, off the rails. -/
theorem not_mem_circleCuts_of_rails {p : MacroState} {x : ℕ × ℕ} (hw : ∀ a ∈ p.1.1.word x.1, rail a = true) :
    x ∉ circleCuts listOne tsrc rail p := by
  intro hx
  obtain ⟨v, -, hxv⟩ := List.mem_flatMap.mp hx
  unfold nodeCircleCuts at hxv
  split at hxv
  · exact absurd hxv List.not_mem_nil
  · obtain ⟨hcap, -, -⟩ := (Expr.mem_circleCutsOf _ listOne tsrc rail).mp hxv
    obtain ⟨-, hlt, hr⟩ := (Expr.mem_capLetters _ rail).mp hcap
    have hmem : Expr.letterOf p.1.1 x ∈ p.1.1.word x.1 := by
      unfold Expr.letterOf
      rw [List.getD_eq_getElem _ _ hlt]
      exact List.getElem_mem hlt
    rw [hw _ hmem] at hr
    exact Bool.noConfusion hr

variable {listOne tsrc}

/-- **A respelling keeps the cap words of rails.** -/
theorem capWords_rails_respell {ws ws' : WordProgram} {r r' : SymPlGH.Record.Direct.Expr}
    (hR : Expr.RespellRel ws ws' r r') (hcap : ∀ w ∈ Expr.capAddrs r, ∀ a ∈ ws.word w, rail a = true) :
    ∀ w ∈ Expr.capAddrs r', ∀ a ∈ ws'.word w, rail a = true := by
  intro w hw a ha
  obtain ⟨b, hb, e⟩ := Expr.RespellRel.capAddrs hR w hw
  rw [e] at ha
  exact hcap b hb a ha

end SymPlGH.Record.Direct
