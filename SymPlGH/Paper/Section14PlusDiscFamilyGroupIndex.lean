module

public import SymPlGH.Paper.Section14RecordPlusExpand
public import SymPlGH.Paper.Section14RecordPlusRunsGraph

/-!
# Letter index on every leaf of a nested cup of ports (Lemma 14.47)

The two identities outside the next cup carry the same letters as the
current cup, in opposite orders. The single innermost cup has no identities.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record
open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

def cupGroupLens (W : WordProgram) (ps : List (ℕ × Bool)) : List ℕ :=
  ps.map fun p => (portWordAt W p).length

def cupGroupIndex : List ℕ → ℕ → ℕ × ℕ → Option ℕ
  | [], _, _ => none
  | [n], o, x => if x.1 = o ∧ x.2 < n then some x.2 else none
  | n :: m :: ns, o, x =>
    if x.1 = o ∨ x.1 = o + 1 then
      if x.2 < n then some x.2 else none
    else if x.1 = o + 3 * (m :: ns).length then
      if x.2 < n then some (n - 1 - x.2) else none
    else (cupGroupIndex (m :: ns) (o + 2) x).map (n + ·)

variable {P : PlusData} (Cat : PlusCatalogue P) (ws W : WordProgram)

theorem cupGroup_count : ∀ (p : ℕ × Bool) (ps : List (ℕ × Bool)),
    leafCount (Cat.cupPorts ws (p :: ps)) = 3 * ps.length + 1
  | _, [] => rfl
  | p, q::qs => by
    simp only [PlusCatalogue.cupPorts, leafCount, List.length_cons]
    have he := cupGroup_count q qs
    omega

theorem cupGroup_inner (p q : ℕ × Bool) (qs : List (ℕ × Bool)) (o : ℕ) (x : ℕ × ℕ)
    (hlo : o + 2 ≤ x.1) (hhi : x.1 < o + 2 + leafCount (Cat.cupPorts ws (q::qs))) :
    cupGroupIndex (cupGroupLens W (p::q::qs)) o x =
      (cupGroupIndex (cupGroupLens W (q::qs)) (o+2) x).map ((portWordAt W p).length + ·) := by
  rw [cupGroup_count] at hhi
  simp only [cupGroupLens, List.map_cons, cupGroupIndex, List.length_cons, List.length_map]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

end SymPlGH.Paper.Section14Record
