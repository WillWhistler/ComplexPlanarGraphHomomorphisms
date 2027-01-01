module

public import SymPlGH.Even.Direct.Replay.ReplayRespell
public import SymPlGH.Even.Direct.Compile.CompileShapes

/-!
# The owners of the respelled state are typed

Lemmas 14.20 and 14.23 (an owner recipe is a state of the word of its ports, every composition
joining equal words) and Lemma 14.34. A recipe of the shape of a typed recipe, its word occurrences of one shape, is
typed: the middle word of every composite is read at words of one shape (`Expr.RespellRel.typed`). So the owners of
the respelled state are typed on the words of their ports when those of the state are (`respellState_ownersTyped`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- **A recipe of the shape of a typed recipe is typed.** -/
theorem Expr.RespellRel.typed {ws ws' : WordProgram} : ∀ {r r' : SymPlGH.Record.Direct.Expr},
    Expr.RespellRel ws ws' r r' → r.Typed ws → r'.Typed ws'
  | .coupon _ _ _, .coupon _ _ _, _, _ => trivial
  | .identity _, .identity _, _, _ => trivial
  | .cup _, .cup _, _, _ => trivial
  | .cap _, .cap _, _, _ => trivial
  | .comp _ _, .comp _ _, h, ht => ⟨Expr.RespellRel.typed h.1 ht.1, Expr.RespellRel.typed h.2 ht.2.1, by
      rw [(Expr.RespellRel.src_tgt h.1).2, (Expr.RespellRel.src_tgt h.2).1]
      exact ht.2.2⟩
  | .tensor _ _, .tensor _ _, h, ht => ⟨Expr.RespellRel.typed h.1 ht.1, Expr.RespellRel.typed h.2 ht.2⟩

/-- **The owners of the respelled state are typed** on the words of their ports when those of the state are, the owner
recipes and the ribbons reading words of the program. -/
theorem respellState_ownersTyped (p : MacroState)
    (hwf : ∀ v ∈ p.1.2.2, ∀ recipe, v.1 = .inr recipe → recipe.Within p.1.1.length)
    (haddr : ∀ r ∈ p.1.2.1, r.2 < p.1.1.length) (h : p.1.OwnersTyped) : (respellState p).1.OwnersTyped := by
  have hmw : macroWord (respellState p).1 = macroWord p.1 := funext (respellState_macroWord p haddr)
  intro v' hv' r' hr'
  obtain ⟨v, hv, h2, ⟨l, hl, hvv⟩ | ⟨recipe, r'', hr, hr'', hrel, -⟩⟩ :=
    exists_rel_of_mem_right (respellState_nodes p hwf) v' hv'
  · rw [hvv, hl] at hr'
    exact absurd hr' Sum.inl_ne_inr
  · rw [hr''] at hr'
    rw [← Sum.inr.inj hr']
    obtain ⟨ht, hs, hg⟩ := h v hv recipe hr
    refine ⟨hrel.typed ht, (Expr.RespellRel.src_tgt hrel).1.trans hs, ?_⟩
    rw [(Expr.RespellRel.src_tgt hrel).2, hg, h2, hmw]

end SymPlGH.Record.Direct
