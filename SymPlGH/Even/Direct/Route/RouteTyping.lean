module

public import SymPlGH.Even.Direct.Program

/-!
# The typing data of the route

Section 14 and Lemmas 14.34 and 14.37: the value of a replay state is read from a table fixed with the datum, at
finitely many types. `RouteTyping` lists the list-`1` labels, the listed types of the other labels,
the labels beyond the old
ones, the currents transported by the transport label, the rail letters, the shape of the strips, the types of the
coupons of the island cores, and the class of the currents a transport starts from, closed under the letter transports
and off the rails. The replay table carries one (`ReplayTable.typing`).

The types of the island core coupons and the class of the currents default to the empty predicates: a typing that
sets neither types no coupon of an island core and no transport.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

/-- The typing data of the route (Section 14 and Lemmas 14.34 and 14.37): the list-`1` labels, the listed
types of the other labels, the labels beyond the old ones, the currents transported through a letter by the transport
label of the table, the rail letters, the shape of the strips, the types of the coupons of the island cores, and the
class of the currents a transport starts from. -/
structure RouteTyping where
  listOne : ℕ → Bool
  types : ℕ → List (Word × Word)
  extraLabels : List ℕ
  tr : Letter → ℕ → ℕ
  rail : Letter → Bool
  stripShape : Bool → Word → Word → Prop
  /-- The types of the coupons of the island cores at their labels (Lemma 14.37): the words of their shapes, a family
  read as a predicate, the words of the strips and the leaves ranging over words of letters. -/
  coreShape : ℕ → Word × Word → Prop := fun _ _ => False
  /-- The currents a transport starts from (Section 14): at the route, the bank letters. -/
  cur : ℕ → Prop := fun _ => False
  /-- The class of the currents is closed under the letter transports (Section 14). -/
  cur_closed : ∀ M, cur M → ∀ x : Letter, cur (tr x M) := by intro _ h; exact False.elim h
  /-- The currents a transport starts from are off the rails (Lemma 14.34: the physical rails are auxiliary letters). -/
  cur_offRail : ∀ M, cur M → rail (M, false) = false := by intro _ h; exact False.elim h

end SymPlGH.Record.Direct
