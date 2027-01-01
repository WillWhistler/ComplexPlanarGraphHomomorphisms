module

public import SymPlGH.Even.Direct.Route.RouteIslandCore

/-!
# The finitely many entries of the island cores read by the table of the outputs

Lemmas 14.22 and 14.37 (fixed tables): the closure and local entries and the
leaf entries on the words of the leaves of the island data are finitely many (`RouteIslandC.locals`,
`RouteIslandC.leafEntries`). Every closure or local entry, and every leaf entry on a word of the leaves, is one of them
(`RouteIslandC.mem_kfEntries`). Over a finite list of entries the longest port word bounds the port words of every
listed entry (`le_kfWordBound`), and the largest number of reader slots bounds those of every listed entry
(`readSlots_le_kfTurnBound`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Bounds

variable {n : ℕ} {S : CouponSignature n} {lo : Letter → Fin n}
  (tab : ℕ → (u v : Word) → Option (OExpr S (u.map lo) (v.map lo)))

/-- **The largest number of reader slots of a list of entries bounds the reader slots of every listed entry.** -/
theorem readSlots_le_kfTurnBound : ∀ (K : List (ℕ × Word × Word)) {l : ℕ} {u v : Word}
    {e' : OExpr S (u.map lo) (v.map lo)}, (l, u, v) ∈ K → tab l u v = some e' →
    (readSlots e').length ≤
      K.foldr (fun y m => max m (((tab y.1 y.2.1 y.2.2).map fun e => (readSlots e).length).getD 0)) 0
  | [], _, _, _, _, h, _ => absurd h List.not_mem_nil
  | z :: K, l, u, v, e', h, he => by
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp h with h | h
      · subst h
        simp only [he, Option.map_some, Option.getD_some]
        omega
      · have := readSlots_le_kfTurnBound K h he
        omega

end Bounds

section Entries

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ} {V : Type} [Fintype V]
  [DecidableEq V] {L : ExactFieldPresentation} [StarRing L.K]
  {C : EvenDatumCore K' e names dimOf} {TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)}
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
  {M : MoritaLines (TD.datum f conj) laws} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
  {TR : ReplayTable L.K} {NT : NodeTables (C.datum f conj).signature} {states : Set MacroState}

namespace RouteIslandC

variable (D : RouteIslandC C TD f conj s laws B M rail table TR NT states)

/-- **A closure or local entry, or a leaf entry on a word of the leaves, is a listed entry of the island data.** -/
theorem mem_kfEntries {l : ℕ} {us vs : Word} {e' : OExpr (C.datum f conj).signature (us.map C.lo) (vs.map C.lo)}
    (h : (D.closeL l || D.localL l) = true ∨ (D.leafL l = true ∧ vs ∈ D.Zs)) (he : table l us vs = some e') :
    (l, us, vs) ∈ D.locals ++ D.leafEntries := by
  rcases h with h | ⟨h₁, h₂⟩
  · exact List.mem_append_left _ (D.locals_mem l us vs e' h he)
  · exact List.mem_append_right _ (D.leafEntries_mem l us vs e' h₁ he h₂)

end RouteIslandC

end Entries

end SymPlGH.Record.Direct
