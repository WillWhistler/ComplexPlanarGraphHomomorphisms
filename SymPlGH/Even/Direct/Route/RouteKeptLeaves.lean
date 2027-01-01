module

public import SymPlGH.Even.Direct.Route.RouteKeptCoords
public import SymPlGH.Evaluation.Odd.Record.Even.EvenIslandForm

/-!
# The leaves of an expression expanding at the kept table

Lemma 14.37.

The kept table of the data of the island cores has its leaf entries on the words `Zs` of the leaves, so an expression
expanding at the kept table has its leaves on these words (`RouteIslandC.leafNodesAt_of_kept`). The enlarged form of an
island core passes to a larger local test (`EnlargedC.mono`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record.Direct (CExpr WordProgram)

section Tests

variable {n : ℕ} {S : CouponSignature n}

/-- **The enlarged form passes to a larger local test.** -/
theorem EnlargedC.mono {localL localL' stripL leafL : ℕ → Bool} (hl : ∀ l, localL l = true → localL' l = true)
    {U : CExpr S} (h : EnlargedC localL stripL leafL U) : EnlargedC localL' stripL leafL U := by
  induction h with
  | node hl' _ ih => exact .node (hl _ hl') ih
  | tensor _ _ ihf ihg => exact .tensor ihf ihg
  | strip hs _ ih => exact .strip hs ih
  | leaf hf => exact .leaf hf
  | decLeaf hf => exact .decLeaf hf

end Tests

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Kept

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ} {V : Type} [Fintype V]
  [DecidableEq V] {L : ExactFieldPresentation} [StarRing L.K]
  {C : EvenDatumCore K' e names dimOf} {TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)}
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
  {M : MoritaLines (TD.datum f conj) laws} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
  {T : ReplayTable L.K} {NT : NodeTables (C.datum f conj).signature} {states : Set MacroState}

namespace RouteIslandC

variable (D : RouteIslandC C TD f conj s laws B M rail table T NT states) (railT : Letter → Bool) (ws : WordProgram)

/-- **An expression expanding at the kept table has its leaves on the words of the leaves.** -/
theorem leafNodesAt_of_kept (c : CExpr (C.datum f conj).signature)
    {E : Σ u v, OExpr (C.datum f conj).signature u v} {ps : List ℕ}
    (h : CExpr.expandVars (C.routeExpansion f conj railT D.keptTable) ws c = some (E, ps)) :
    LeafNodesAt D.leafL D.Zs ws c :=
  (leafNodesAt_iff_tablesAll D.leafL D.Zs ws c).2
    (tablesAll_imp (fun l s t hs hl => by
        obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp hs
        exact (D.keptTable_some he').2 hl) c
      (tablesAll_of_expandVars (C.routeExpansion f conj railT D.keptTable) ws c h))

end RouteIslandC

end Kept

end SymPlGH.Record.Direct
