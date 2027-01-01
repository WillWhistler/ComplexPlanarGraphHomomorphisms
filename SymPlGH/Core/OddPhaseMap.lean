module

public import SymPlGH.Core.AppendDartPhase

/-!
The odd-inversion phase of a word is invariant under mapping its letters, since the map pulls back
the parity and rank functions.
-/

@[expose] public section

namespace SymPlGH.Statement.OddInversions

variable {α β : Type}

/-- Mapping the letters pulls back the parity and rank functions. -/
theorem listOddPhase_map
    (f : α → β) (odd : β → Bool) (rank : β → ℕ)
    (letters : List α) :
    listOddPhase odd rank (letters.map f) =
      listOddPhase (odd ∘ f) (rank ∘ f) letters := by
  let hlen : (letters.map f).length = letters.length :=
    List.length_map f
  let e : Fin (letters.map f).length ≃ Fin letters.length :=
    finCongr hlen
  unfold listOddPhase
  calc
    (∑ i : Fin (letters.map f).length,
      ∑ j : Fin (letters.map f).length,
        if i < j ∧ odd ((letters.map f).get i) ∧
            odd ((letters.map f).get j) ∧
            rank ((letters.map f).get i) >
              rank ((letters.map f).get j)
        then (1 : ZMod 2) else 0) =
      ∑ i : Fin letters.length,
        ∑ j : Fin letters.length,
          if e.symm i < e.symm j ∧
              odd ((letters.map f).get (e.symm i)) ∧
              odd ((letters.map f).get (e.symm j)) ∧
              rank ((letters.map f).get (e.symm i)) >
                rank ((letters.map f).get (e.symm j))
          then (1 : ZMod 2) else 0 := by
      apply Fintype.sum_equiv e
      intro i
      apply Fintype.sum_equiv e
      intro j
      rfl
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp [e, List.get_eq_getElem,
        List.getElem_map, Function.comp_apply]

end SymPlGH.Statement.OddInversions
