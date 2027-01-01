module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuWeightedGramTransfer
public import SymPlGH.Bridge.Palette.PaletteProjectiveFrame

/-!
# Physical cyclic turns of an actual Cai–Fu ternary

The algebraic Lemma 7.7 classification uses zero, one, or two
cyclic turns. On an all-right boundary these are literal outer
face rotations of the same planar gadget, and they preserve
actual membership with the same negative port word.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical

/-- The ordered last-first ternary permutation is exactly one
physical boundary rotation. -/
theorem caiFuTernaryLastFirst_eq_rotate
    {K : Type} [Field K]
    (table : (Fin 3 → Fin 2) → K) :
    caiFuTernaryPermute caiFuTernaryLastFirst table =
      rotateBoundaryTensorLinear (F := K) (d := 2) 3 table := by
  funext bits
  rw [caiFuTernaryLastFirst_table]
  change table ![bits 1, bits 2, bits 0] =
    table (bits ∘ finRotate 3)
  congr 1
  funext port
  fin_cases port <;> rfl

/-- Every selected cyclic turn in the nine-probe classification
is an actual all-right three-port boundary whenever its source
table is actual. -/
theorem caiFuTernaryCyclicTurns_actual
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (hactual : table ∈ actualBoundaryValues P.palette 3
      (fun _ : Fin 3 => false))
    (turns : Fin 3) :
    caiFuTernaryCyclicTurns turns table ∈
      actualBoundaryValues P.palette 3
        (fun _ : Fin 3 => false) := by
  have hword :
      rotateBoundaryColour (fun _ : Fin 3 => false) =
        (fun _ : Fin 3 => false) := by
    funext port
    rfl
  have hone :
      rotateBoundaryTensorLinear (F := P.K) (d := 2) 3 table ∈
        actualBoundaryValues P.palette 3
          (fun _ : Fin 3 => false) := by
    simpa only [hword] using
      actualBoundaryValues_rotate_mem
        P.palette 3 (fun _ : Fin 3 => false) hactual
  have htwo :
      rotateBoundaryTensorLinear (F := P.K) (d := 2) 3
          (rotateBoundaryTensorLinear (F := P.K)
            (d := 2) 3 table) ∈
        actualBoundaryValues P.palette 3
          (fun _ : Fin 3 => false) := by
    simpa only [hword] using
      actualBoundaryValues_rotate_mem
        P.palette 3 (fun _ : Fin 3 => false) hone
  fin_cases turns
  · simpa [caiFuTernaryCyclicTurns] using hactual
  · simpa [caiFuTernaryCyclicTurns,
      caiFuTernaryLastFirst_eq_rotate] using hone
  · simpa [caiFuTernaryCyclicTurns,
      caiFuTernaryLastFirst_eq_rotate] using htwo

end SymPlGH.Bridge
