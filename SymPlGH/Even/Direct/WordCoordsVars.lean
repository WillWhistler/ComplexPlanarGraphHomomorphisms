module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalCompressed

/-!
# The coordinates of the variables and of the turn slots are apart

See Section 12. In the expansion of a compressed expression, the labels of its variables
sit at the occurrences, the readers and the reader layers of the selections (`CExpr.expandVars`), and the labels fixed
at its word nodes sit inside the expansions of its tables, identities, read cups and read caps (`wordCoords`). The two
lists of coordinates have no common element (`disjoint_vars_wordCoords`), so a labelling can read a tuple of the
variables and a turn tuple at once.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr)

section Apart

variable {n : ℕ} {S : CouponSignature n} (ws : SymPlGH.Record.Direct.WordProgram) {X : CompressedExpansion S}
  {wp : CExpr S → List ℕ}

/-- **The coordinates of the variables are not coordinates of the turn slots**: every variable of a compressed
expression sits outside the expansions of its word nodes, when the coordinates fixed at a word node are labels of its
expansion. -/
theorem disjoint_vars_wordCoords
    (hwb : ∀ c : CExpr S, IsWordNode c → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ p ∈ wp c, p < Expr.arity E.2.2) :
    ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ p ∈ ps, p ∉ wordCoords ws X wp c
  | .occ _, _, _, _ => fun _ _ h => absurd h List.not_mem_nil
  | .read _, _, _, _ => fun _ _ h => absurd h List.not_mem_nil
  | .select _, _, _, _ => fun _ _ h => absurd h List.not_mem_nil
  | .table l s t, E, ps, hE => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hE
      obtain ⟨_, _, _, rfl⟩ := hE
      exact fun _ hp => absurd hp List.not_mem_nil
  | .identity q, E, ps, hE => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨_, rfl⟩ := hE
      exact fun _ hp => absurd hp List.not_mem_nil
  | .cup q, E, ps, hE => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hE
      obtain ⟨_, _, _, rfl⟩ := hE
      exact fun _ hp => absurd hp List.not_mem_nil
  | .cap q, E, ps, hE => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hE
      obtain ⟨_, _, _, rfl⟩ := hE
      exact fun _ hp => absurd hp List.not_mem_nil
  | .comp f g, E, ps, hE => by
      have hE' := hE
      simp only [CExpr.expandVars] at hE
      split at hE
      · rename_i u v0 e pf v w e' pg hf hg
        split_ifs at hE with hv
        simp only [Option.some.injEq, Prod.mk.injEq] at hE
        obtain ⟨rfl, rfl⟩ := hE
        intro p hp hw
        have bf := (SymPlGH.Record.Direct.CExpr.expandVars_spec X ws f hf).2
        have wf := wordCoords_lt ws hwb f hf
        simp only [List.mem_append, List.mem_map] at hp
        simp only [wordCoords, List.mem_append, List.mem_map] at hw
        rw [arityC_eq ws hf] at hw
        dsimp only at hw
        rcases hp with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;> rcases hw with ⟨y, hy, hxy⟩ | ⟨y, hy, hxy⟩
        · exact disjoint_vars_wordCoords hwb f hf x hx (by rw [show x = y by omega]; exact hy)
        · have := bf x hx; dsimp only at this; omega
        · have := wf y hy; dsimp only at this; omega
        · exact disjoint_vars_wordCoords hwb g hg x hx (by rw [show x = y by omega]; exact hy)
      · exact absurd hE (by simp)
  | .tensor f g, E, ps, hE => by
      simp only [CExpr.expandVars] at hE
      split at hE
      · rename_i u v e pf u' v' e' pg hf hg
        simp only [Option.some.injEq, Prod.mk.injEq] at hE
        obtain ⟨rfl, rfl⟩ := hE
        intro p hp hw
        have bf := (SymPlGH.Record.Direct.CExpr.expandVars_spec X ws f hf).2
        have wf := wordCoords_lt ws hwb f hf
        simp only [List.mem_append, List.mem_map] at hp
        simp only [wordCoords, List.mem_append, List.mem_map] at hw
        rw [arityC_eq ws hf] at hw
        dsimp only at hw
        rcases hp with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;> rcases hw with ⟨y, hy, hxy⟩ | ⟨y, hy, hxy⟩
        · exact disjoint_vars_wordCoords hwb f hf x hx (by rw [show x = y by omega]; exact hy)
        · have := bf x hx; dsimp only at this; omega
        · have := wf y hy; dsimp only at this; omega
        · exact disjoint_vars_wordCoords hwb g hg x hx (by rw [show x = y by omega]; exact hy)
      · exact absurd hE (by simp)

end Apart

end SymPlGH.Evaluation.Odd.Record
