module

public import SymPlGH.Problem.Numbered.NumberedForestCommonPrefix
public import PlanarHom.OccurrenceMatchingCycleIncidence
public import PlanarHom.OccurrenceMatchingPorts

/-!
# Reverse a numbered path without changing any original selection

The occurrence and site rosters are the same. Each dart is
read in the opposite direction and in reverse order.
-/

@[expose] public section

namespace PlanarHom.MultiGraph.NumberedOccurrencePath

open Kasteleyn Set

variable {V E : Type} {G : MultiGraph V E} {n : ℕ}

/-- Reverse the literal original path. -/
def reverse (P : NumberedOccurrencePath G n) : NumberedOccurrencePath G n where
  vertex i := P.vertex i.rev
  step i := ((P.step i.rev).1,!(P.step i.rev).2)
  simple := P.simple.comp Fin.rev_involutive.injective
  endpoints i := by
    have first : i.rev.succ = i.castSucc.rev := Fin.ext (by
      simp only [Fin.val_rev,Fin.val_succ,Fin.val_castSucc]
      have := i.isLt
      omega)
    have last : i.rev.castSucc = i.succ.rev := Fin.ext (by
      simp only [Fin.val_rev,Fin.val_succ,Fin.val_castSucc]
      have := i.isLt
      omega)
    apply Prod.ext
    · rw [dartPair_reverse_fst,P.endpoints]
      exact congrArg P.vertex first
    · rw [dartPair_reverse_snd,P.endpoints]
      exact congrArg P.vertex last

end PlanarHom.MultiGraph.NumberedOccurrencePath
