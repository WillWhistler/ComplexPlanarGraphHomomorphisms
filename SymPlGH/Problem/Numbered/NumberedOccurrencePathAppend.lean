module

public import SymPlGH.Problem.Numbered.NumberedOccurrencePath
public import PlanarHom.IncidenceEmbedding

/-!
# Concatenate two literal directed occurrence paths

The shared end is represented once. All earlier and later
occurrences retain their directed edge number.
-/

@[expose] public section

namespace PlanarHom.MultiGraph.NumberedOccurrencePath

open Kasteleyn

variable {V E W F : Type} {G : MultiGraph V E} {H : MultiGraph W F} {m n : ℕ}

/-- Transport a numbered path along an incidence embedding. -/
def along (P : NumberedOccurrencePath G m) (I : IncidenceEmbedding G H) : NumberedOccurrencePath H m where
  vertex := I.vertex ∘ P.vertex
  step i := (I.edge (P.step i).1,(P.step i).2)
  simple := I.vertex.injective.comp P.simple
  endpoints i := by
    have read := congrArg (Prod.map I.vertex I.vertex) (P.endpoints i)
    cases side : (P.step i).2 <;> simpa [dartPair,side,I.src_eq,I.dst_eq,Function.comp_apply] using read

def appendVertex (P : NumberedOccurrencePath G m) (Q : NumberedOccurrencePath G n) : Fin (m+n+1) → V :=
  Fin.addCases (m := m) (n := n+1) (P.vertex ∘ Fin.castSucc) Q.vertex

/-- Join two paths whose only common vertex is the final vertex
of the first and the initial vertex of the second. -/
def append (P : NumberedOccurrencePath G m) (Q : NumberedOccurrencePath G n)
    (seam : P.vertex (Fin.last m) = Q.vertex 0)
    (apart : ∀ i : Fin m, ∀ j : Fin (n+1), P.vertex i.castSucc ≠ Q.vertex j) :
    NumberedOccurrencePath G (m+n) where
  vertex := appendVertex P Q
  step := Fin.addCases (m := m) (n := n) P.step Q.step
  simple := by
    intro i j
    refine Fin.addCases (m := m) (n := n+1) ?_ ?_ i <;> intro a <;>
      refine Fin.addCases (m := m) (n := n+1) ?_ ?_ j <;> intro b same
    · simp only [appendVertex,Fin.addCases_left,Function.comp_apply] at same
      exact congrArg (Fin.castAdd (n+1)) (Fin.castSucc_injective _ (P.simple same))
    · simp only [appendVertex,Fin.addCases_left,Fin.addCases_right,Function.comp_apply] at same
      exact (apart a b same).elim
    · simp only [appendVertex,Fin.addCases_left,Fin.addCases_right,Function.comp_apply] at same
      exact (apart b a same.symm).elim
    · simp only [appendVertex,Fin.addCases_right] at same
      exact congrArg (Fin.natAdd m) (Q.simple same)
  endpoints i := by
    refine Fin.addCases (m := m) (n := n) ?_ ?_ i
    · intro j
      have start : (Fin.castAdd n j).castSucc = Fin.castAdd (n+1) j := Fin.ext rfl
      rw [Fin.addCases_left,P.endpoints,appendVertex,start,Fin.addCases_left]
      by_cases short : j.val+1 < m
      · let k : Fin m := ⟨j.val+1,short⟩
        have finish : (Fin.castAdd n j).succ = Fin.castAdd (n+1) k := Fin.ext rfl
        rw [finish,appendVertex,Fin.addCases_left]
        exact congrArg (fun v => (P.vertex j.castSucc,P.vertex v)) (Fin.ext rfl)
      · have last : j.val+1 = m := by omega
        have finish : (Fin.castAdd n j).succ = Fin.natAdd m (0 : Fin (n+1)) := Fin.ext (last.trans (Nat.add_zero _).symm)
        rw [finish,appendVertex,Fin.addCases_right,show j.succ = Fin.last m from Fin.ext last,seam]
        rfl
    · intro j
      have start : (Fin.natAdd m j).castSucc = Fin.natAdd m j.castSucc := Fin.ext rfl
      have finish : (Fin.natAdd m j).succ = Fin.natAdd m j.succ := Fin.ext (Nat.add_assoc _ _ _)
      rw [Fin.addCases_right,Q.endpoints,appendVertex,start,finish,Fin.addCases_right,appendVertex,Fin.addCases_right]

/-- The first steps of an appended path are the steps of the first path. -/
@[simp] theorem append_step_first (P : NumberedOccurrencePath G m) (Q : NumberedOccurrencePath G n)
    (seam : P.vertex (Fin.last m) = Q.vertex 0)
    (apart : ∀ i : Fin m, ∀ j : Fin (n+1), P.vertex i.castSucc ≠ Q.vertex j) (i : Fin m) :
    (P.append Q seam apart).step (Fin.castAdd n i) = P.step i := by
  simp only [append,Fin.addCases_left]

/-- The last steps of an appended path are the steps of the second path. -/
@[simp] theorem append_step_second (P : NumberedOccurrencePath G m) (Q : NumberedOccurrencePath G n)
    (seam : P.vertex (Fin.last m) = Q.vertex 0)
    (apart : ∀ i : Fin m, ∀ j : Fin (n+1), P.vertex i.castSucc ≠ Q.vertex j) (j : Fin n) :
    (P.append Q seam apart).step (Fin.natAdd m j) = Q.step j := by
  simp only [append,Fin.addCases_right]

end PlanarHom.MultiGraph.NumberedOccurrencePath
