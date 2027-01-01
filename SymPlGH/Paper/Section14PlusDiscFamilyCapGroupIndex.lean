module

public import SymPlGH.Paper.Section14PlusDiscLetterMap
public import SymPlGH.Paper.Section14PlusDiscFamilyGroupIdent
public import SymPlGH.Paper.Section14PlusDiscFamilyGroupWidths

/-!
# The port-letter index at a grouped cap (Lemma 14.47)

The identities on the left carry the reversed word of the remaining
ports. Those on the right carry the word itself. Both feed the next cap.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record
open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite

def capGroupIndex : List ℕ → ℕ → ℕ × ℕ → Option ℕ
  | [], _, _ => none
  | [n], o, x => if x.1 = o ∧ x.2 < n then some x.2 else none
  | n :: m :: ns, o, x =>
    let ls := m :: ns
    let b := o + ls.length
    let e := b + 1 + ls.length
    if x.1 < o then none
    else if x.1 < b then
      (identsLetter ls.reverse (x.1 - o) x.2).map fun j => n + (ls.sum - 1 - j)
    else if x.1 = b then
      if x.2 < n then some x.2 else none
    else if x.1 < e then
      (identsLetter ls (x.1 - (b + 1)) x.2).map (n + ·)
    else (capGroupIndex (m :: ns) e x).map (n + ·)

theorem capGroup_inner (n m : ℕ) (ns : List ℕ) (o : ℕ) (x : ℕ × ℕ)
    (h : o + (m :: ns).length + 1 + (m :: ns).length ≤ x.1) :
    capGroupIndex (n::m::ns) o x =
      (capGroupIndex (m::ns) (o + (m :: ns).length + 1 + (m :: ns).length) x).map (n + ·) := by
  simp only [capGroupIndex]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

end SymPlGH.Paper.Section14Record
