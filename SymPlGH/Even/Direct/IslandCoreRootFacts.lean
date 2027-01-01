module

public import SymPlGH.Even.Direct.Route.RouteIslandCores
public import SymPlGH.Even.Direct.Route.RouteIslandCore
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripHandle

/-!
# The facts of the enlarged root of an island core

Lemma 14.37 (the enlarged recursion form of the tree of an island core, its closure coupon read as
a local coupon), Lemma 14.37 (the outer words of the word subdivisions).

An island core with independent leg addresses is the closure coupon followed by its enlarged root `U`. When the core
expands, has its leaves at words of a list and has the outer words of its word subdivisions, so does its enlarged root,
the closure coupon being local (`islandCore_rootFacts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record

section Root

variable {n : ℕ} {S : CouponSignature n} {closeL localL stripL leafL : ℕ → Bool}

/-- **The facts of the enlarged root of an island core** (Lemma 14.37): when the core expands, has its leaves
at words of `Zs` and has the outer words of its word subdivisions, its enlarged root `U` expands, has its leaves at
words of `Zs` and has the outer words of its word subdivisions, with the closure labels among the local labels. -/
theorem islandCore_rootFacts {X : CompressedExpansion S} {ws : WordProgram} {Zs : List Word} {l : ℕ}
    {s t : ℕ × Bool} {U : CExpr S} (hK : IslandCoreCK closeL localL stripL leafL (.comp (.table l s t) U))
    (hpw : ProbeWords ws (isLocalC closeL localL) (isStripC stripL) (.comp (.table l s t) U))
    (hE : ∃ E ps, CExpr.expandVars X ws (.comp (.table l s t) U) = some (E, ps))
    (hL : LeafNodesAt leafL Zs ws (.comp (.table l s t) U)) :
    (∃ E ps, CExpr.expandVars X ws U = some (E, ps)) ∧
      LeafNodesAt leafL Zs ws U ∧
      ProbeWords ws (isLocalC closeL (fun l' => closeL l' || localL l')) (isStripC stripL) U := by
  have hcl : closeL l = true := hK.1
  refine ⟨?_, hL.2, ?_⟩
  · obtain ⟨E, ps, h⟩ := hE
    obtain ⟨_, v, w, _, e', _, pg, -, hg, -⟩ := expandVars_comp_inv h
    exact ⟨⟨v, w, e'⟩, pg, hg⟩
  · have e : isLocalC (S := S) closeL (fun l' => closeL l' || localL l') = isLocalC closeL localL := by
      funext c
      cases c with
      | table l' _ _ =>
          simp only [isLocalC]
          cases closeL l' <;> rfl
      | _ => rfl
    rw [e]
    rw [ProbeWords.eq_def] at hpw
    simpa [isLocalC, hcl] using hpw

end Root

end SymPlGH.Record.Direct
