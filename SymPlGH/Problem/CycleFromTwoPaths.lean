module

public import SymPlGH.Problem.Numbered.NumberedCycleArcs

/-!
# Make a directed cycle from two paths with common endpoints

Traverse the first path and then the second. Both shared ends
are represented once, at the first vertex of their outgoing path.
-/

@[expose] public section

namespace PlanarHom.MultiGraph.DirectedSimpleCycle

open Kasteleyn

variable {V E : Type} {G : MultiGraph V E} {m n : ℕ}

/-- The two displayed directed paths form one literal simple
cycle, with both path words retained in their original order. -/
def ofOppositePaths (P : NumberedOccurrencePath G m) (Q : NumberedOccurrencePath G n)
    (positiveP : 0 < m) (positiveQ : 0 < n)
    (endP : P.vertex (Fin.last m) = Q.vertex 0) (endQ : Q.vertex (Fin.last n) = P.vertex 0)
    (apart : ∀ i : Fin m, ∀ j : Fin n, P.vertex i.castSucc ≠ Q.vertex j.castSucc)
    (edgeApart : ∀ i j, (P.step i).1 ≠ (Q.step j).1) : DirectedSimpleCycle G where
  length := m+n
  length_ge_two := by omega
  vertex := Fin.addCases (P.vertex ∘ Fin.castSucc) (Q.vertex ∘ Fin.castSucc)
  dart := Fin.addCases P.step Q.step
  vertex_injective := by
    intro i j
    refine Fin.addCases ?_ ?_ i <;> intro a <;> refine Fin.addCases ?_ ?_ j <;> intro b same
    · simp only [Fin.addCases_left,Function.comp_apply] at same
      exact congrArg (Fin.castAdd n) (Fin.castSucc_injective _ (P.simple same))
    · simp only [Fin.addCases_left,Fin.addCases_right,Function.comp_apply] at same
      exact (apart _ _ same).elim
    · simp only [Fin.addCases_left,Fin.addCases_right,Function.comp_apply] at same
      exact (apart _ _ same.symm).elim
    · simp only [Fin.addCases_right,Function.comp_apply] at same
      exact congrArg (Fin.natAdd m) (Fin.castSucc_injective _ (Q.simple same))
  edge_injective := by
    intro i j
    refine Fin.addCases ?_ ?_ i <;> intro a <;> refine Fin.addCases ?_ ?_ j <;> intro b same
    · simp only [Fin.addCases_left] at same
      exact congrArg (Fin.castAdd n) (P.step_injective same)
    · simp only [Fin.addCases_left,Fin.addCases_right] at same
      exact (edgeApart _ _ same).elim
    · simp only [Fin.addCases_left,Fin.addCases_right] at same
      exact (edgeApart _ _ same.symm).elim
    · simp only [Fin.addCases_right] at same
      exact congrArg (Fin.natAdd m) (Q.step_injective same)
  tail_eq i := by
    refine Fin.addCases ?_ ?_ i
    · intro j
      rw [Fin.addCases_left,Fin.addCases_left]
      exact congrArg Prod.fst (P.endpoints j)
    · intro j
      rw [Fin.addCases_right,Fin.addCases_right]
      exact congrArg Prod.fst (Q.endpoints j)
  head_eq i := by
    refine Fin.addCases ?_ ?_ i
    · intro j
      rw [Fin.addCases_left,show (G.dartPair (P.step j)).2 = P.vertex j.succ from congrArg Prod.snd (P.endpoints j)]
      by_cases interior : j.val+1 < m
      · let k : Fin m := ⟨j.val+1,interior⟩
        have next : cycleNext (m+n) (by omega) (Fin.castAdd n j) = Fin.castAdd n k := by
          apply Fin.ext
          change (j.val+1) % (m+n) = j.val+1
          rw [Nat.mod_eq_of_lt (by omega)]
        rw [next,Fin.addCases_left]
        rfl
      · have atEnd : j.val+1 = m := by have := j.isLt; omega
        have next : cycleNext (m+n) (by omega) (Fin.castAdd n j) = Fin.natAdd m ⟨0,positiveQ⟩ := by
          apply Fin.ext
          change (j.val+1) % (m+n) = m+0
          rw [atEnd,Nat.add_zero,Nat.mod_eq_of_lt (by omega)]
        rw [next,Fin.addCases_right,show j.succ = Fin.last m from Fin.ext atEnd,endP]
        rfl
    · intro j
      rw [Fin.addCases_right,show (G.dartPair (Q.step j)).2 = Q.vertex j.succ from congrArg Prod.snd (Q.endpoints j)]
      by_cases interior : j.val+1 < n
      · let k : Fin n := ⟨j.val+1,interior⟩
        have next : cycleNext (m+n) (by omega) (Fin.natAdd m j) = Fin.natAdd m k := by
          apply Fin.ext
          change (m+j.val+1) % (m+n) = m+(j.val+1)
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
        rw [next,Fin.addCases_right]
        rfl
      · have atEnd : j.val+1 = n := by have := j.isLt; omega
        have next : cycleNext (m+n) (by omega) (Fin.natAdd m j) = Fin.castAdd n ⟨0,positiveP⟩ := by
          apply Fin.ext
          change (m+j.val+1) % (m+n) = 0
          rw [show m+j.val+1 = m+n by omega,Nat.mod_self]
        rw [next,Fin.addCases_left,show j.succ = Fin.last n from Fin.ext atEnd,endQ]
        rfl

end PlanarHom.MultiGraph.DirectedSimpleCycle
