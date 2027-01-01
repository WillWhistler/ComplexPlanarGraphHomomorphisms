module

public import SymPlGH.Even.Direct.Even.EvenRouteForced
public import SymPlGH.Even.Direct.Even.EvenRouteNames
public import SymPlGH.Even.Direct.Even.EvenRouteCompile

/-!
# The table coupons read in the datum

Lemma 14.23 (the old coupons are natural for the passages of every code), Lemma 14.34
(Lemma 14.34: the list-`1` expressions are forced).

The expansion over the datum has forced lists when the expressions of its list-`1` table are forced up to reader layers
(`forcedLists_routeExpansion`); a datum letter of a name reads its name at the index of the name (`names_nameOf_lo`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Matrix

namespace EvenDatumCore

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e names dimOf)

/-- **The expansion over the datum has forced lists** (Lemma 14.34) when the expressions of its list-`1`
table are forced up to reader layers, for instance built from coupons of the table natural for every code
(`naturalCoupon_tableCoupon`); its caps are forced up to their reader layers, unread at the rail words or read. -/
theorem forcedLists_routeExpansion {L : ExactFieldPresentation} {f : ℂ → L.K} {conj : L.K →+* L.K}
    (laws : (C.datum f conj).Laws) (rail : Letter → Bool)
    (table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))
    (tableForced : ∀ l u v e, table l u v = some e → ForcedR (C.datum f conj) laws e) :
    (C.routeExpansion f conj rail table).ForcedLists (C.datum f conj) laws :=
  forcedLists_datumExpansionAt (R := C.datum f conj) C.lo _ rail table laws tableForced (naturalCoupon_datumCup laws)
    (naturalCoupon_datumCap laws)

/-- The name of the letter of a named letter is its name. -/
theorem names_nameOf_lo {a : Letter} (ha : a.1 ∈ names) : names[nameOf (C.lo a)] = a.1 := by
  have h : names.idxOf a.1 < names.length := List.idxOf_lt_length_iff.mpr ha
  have hi : C.nameIdx a.1 = ⟨_, h⟩ := by simp [nameIdx, h]
  simp only [lo, nameOf_nameLetter, hi]
  exact List.getElem_idxOf h

end EvenDatumCore

end SymPlGH.Record.Direct
