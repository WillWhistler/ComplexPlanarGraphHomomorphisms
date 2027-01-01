module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeDarts

/-!
# The unshaded bigon on records: the hanging trees after the merge (Theorem 14.10)

The stretches of the record after the merge are those of the surviving darts, renumbered by rank
(`lookup_rank`), so the hanging trees on the edge of a surviving dart match as before (`merge_fringes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack

/-- **The stretch of a surviving dart after renumbering by rank** is its stretch before. -/
theorem lookup_rank {β : Type} (keep : ℕ → Bool) {j : ℕ} (hj : keep j = true) :
    ∀ L : List (ℕ × β), ((L.filter fun s => keep s.1).map fun s => (rankBelow keep s.1, s.2)).lookup
      (rankBelow keep j) = L.lookup j
  | [] => rfl
  | (a, b) :: L => by
      by_cases hs : keep a = true
      · simp only [List.filter_cons, hs, if_true, List.map_cons]
        have e₁ : (rankBelow keep j == rankBelow keep a) = (j == a) := by
          by_cases h : j = a
          · simp [h]
          · have : rankBelow keep j ≠ rankBelow keep a := fun e => h (rankBelow_injective keep hj hs e)
            simp [h, this]
        simp only [List.lookup, e₁]
        cases (j == a)
        · exact lookup_rank keep hj L
        · rfl
      · have hs' : keep a = false := by simpa using hs
        simp only [List.filter_cons, hs', Bool.false_eq_true, ite_false]
        have e₁ : (j == a) = false := by
          simp only [beq_eq_false_iff_ne]
          rintro rfl
          rw [hj] at hs'
          exact absurd hs' (by decide)
        simp only [List.lookup, e₁]
        exact lookup_rank keep hj L

/-- **The hanging trees after the merge** match the stretches of the record after the merge, on the surviving
darts, when they are those of the original addresses. -/
theorem merge_fringes {Kt : OpenKit} {r : Record} {nm : Naming} {i : ℕ} {ρ : Option (ℕ × ℕ × Bool)}
    {D E : Type} {m : ℕ} (e : D ≃ Fin r.graph.count) (e' : E ≃ Fin m) (flag : E → D)
    (he' : ∀ y, (e' y).val = rankBelow (ubKeep r.graph i) (e (flag y)))
    (hkeep : ∀ y, ubKeep r.graph i (e (flag y)) = true)
    {Fo : D → List (Bool × CTree)} {Fn : E → List (Bool × CTree)} (hF : ∀ y, Fn y = Fo (flag y))
    (hfr : ∀ x, List.Forall₂ (fun (f : Bool × CTree) (g : Bool × RTree) => f.1 = g.1 ∧
      CTree.Matches Kt f.1 f.2 (g.2.toCTree r.program nm)) (Fo x) ((r.stretches.lookup (e x).val).getD [])) :
    ∀ y, List.Forall₂ (fun (f : Bool × CTree) (g : Bool × RTree) => f.1 = g.1 ∧
      CTree.Matches Kt f.1 f.2 (g.2.toCTree (r.mgBase i ρ).program nm)) (Fn y)
        (((r.mgBase i ρ).stretches.lookup (e' y).val).getD []) := by
  intro y
  rw [hF, he']
  show List.Forall₂ _ _ ((((r.stretches.filter fun s => ubKeep r.graph i s.1).map
    fun s => (rankBelow (ubKeep r.graph i) s.1, s.2)).lookup _).getD [])
  rw [lookup_rank _ (hkeep y)]
  exact hfr (flag y)

end SymPlGH.Paper.Section14Record
