module

public import SymPlGH.Problem.CycleFromTwoPaths
public import PlanarHom.OccurrenceMatchingPorts

/-!
# Opposite paths with disjoint interior positions use different edges

The only possible common edge could run between both shared ends.
A path of at least two steps has a separate internal site.
-/

@[expose] public section

namespace PlanarHom.MultiGraph.NumberedOccurrencePath

open Kasteleyn

variable {V E : Type} {G : MultiGraph V E} {m n : ℕ}

/-- Two opposite paths that meet only at their designated ends
have disjoint edges when the first path has an internal site. -/
theorem edgeApart_of_oppositePaths (P : NumberedOccurrencePath G m) (Q : NumberedOccurrencePath G n)
    (wide : 2 ≤ m) (returns : Q.vertex (Fin.last n) = P.vertex 0)
    (apart : ∀ i : Fin m, ∀ j : Fin n, P.vertex i.castSucc ≠ Q.vertex j.castSucc)
    (i : Fin m) (j : Fin n) : (P.step i).1 ≠ (Q.step j).1 := by
  intro same
  rcases dart_eq_or_reverse_of_fst (P.step i) (Q.step j) same with exact | inverse
  · have first := congrArg (fun d => (G.dartPair d).1) exact
    rw [show (G.dartPair (P.step i)).1 = P.vertex i.castSucc from congrArg Prod.fst (P.endpoints i),
      show (G.dartPair (Q.step j)).1 = Q.vertex j.castSucc from congrArg Prod.fst (Q.endpoints j)] at first
    exact apart i j first
  · have first := congrArg (fun d => (G.dartPair d).1) inverse
    have second := congrArg (fun d => (G.dartPair d).2) inverse
    rw [dartPair_reverse_fst,show (G.dartPair (P.step i)).1 = P.vertex i.castSucc from congrArg Prod.fst (P.endpoints i),
      show (G.dartPair (Q.step j)).2 = Q.vertex j.succ from congrArg Prod.snd (Q.endpoints j)] at first
    rw [dartPair_reverse_snd,show (G.dartPair (P.step i)).2 = P.vertex i.succ from congrArg Prod.snd (P.endpoints i),
      show (G.dartPair (Q.step j)).1 = Q.vertex j.castSucc from congrArg Prod.fst (Q.endpoints j)] at second
    have final : j.val+1 = n := by
      by_contra unequal
      have inside : j.val+1 < n := by have := j.isLt; omega
      let later : Fin n := ⟨j.val+1,inside⟩
      exact apart i later first
    rw [show j.succ = Fin.last n from Fin.ext final,returns] at first
    have atStart : i.castSucc = 0 := P.simple first
    have within : i.val+1 < m := by
      have value : i.val = 0 := congrArg Fin.val atStart
      omega
    let later : Fin m := ⟨i.val+1,within⟩
    exact apart later j second

end PlanarHom.MultiGraph.NumberedOccurrencePath
