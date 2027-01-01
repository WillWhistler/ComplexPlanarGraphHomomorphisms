module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTheorem57SparseCrossAlternatives
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma47AdjacentMergeGeometry
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTheorem57ThreePointTernary

/-!
# Zero-top sparse crossing produces a non-fourth-root diagonal

The actual left ternary parity gate merges the first two ports of the
zero-top crossing. An actual unit right equality returns its free leg
to the right shore. The resulting even ternary has precisely three
unit support words, up to the already charged sign scale. Two copies
with the named left binary equality give the diagonal ratio two.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.Diagram.OrderedGadget

variable {K : Type} [Field K] {palette : Palette K 2}

/-- The three even words surviving the zero-top parity merge. -/
def caiFuSparseZeroThreePointTable (bits : Fin 3 → Fin 2) : K :=
  if bits = ![0,0,0] ∨ bits = ![1,0,1] ∨ bits = ![1,1,0]
  then 1 else 0

/-- Return the parity merge's free leg with an actual right EQ₂.
The wire may be an actual diagram; it need not be a named palette row. -/
def caiFuSparseZeroMergedRight
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (parityThree : CaiFuEvenParityGateResource palette 2)
    (rightWire : PaletteFormalBoundary palette (fun _ : Fin 2 => false)) :
    PaletteFormalBoundary palette (fun _ : Fin 3 => false) :=
  ((caiFuActualAdjacentParityMergeAtCut 2 (by decide) 0 source parityThree).attachTwoPortAtFirst
      rightWire (by simp)).relabelColour (by
        funext i
        cases i using Fin.cases <;> rfl)

/-- Two copies of a scaled three-point even ternary give an actual
binary diagonal with scale squared and ratio two. -/
theorem caiFuSparseZeroThreePoint_scaledDiagonal
    (row : PaletteFormalBoundary palette (fun _ : Fin 3 => false))
    (leftWire : PaletteFormalBoundary palette (fun _ : Fin 2 => true))
    (leftWireValue : ∀ u v : Fin 2,
      leftWire.sourceValue ![u,v] = if u = v then 1 else 0)
    (scale : K)
    (rowValue : row.sourceValue =
      fun bits => scale * caiFuSparseZeroThreePointTable bits)
    (u v : Fin 2) :
    (caiFuTwoCopyPhysical palette row row leftWire leftWire).sourceValue
        ![u,v] =
      if u = v then (if u = 0 then scale ^ 2 else scale ^ 2 * 2)
      else 0 := by
  rw [caiFuTwoCopyPhysical_copyValue palette row row leftWire
    leftWire leftWireValue leftWireValue]
  simp_rw [rowValue]
  fin_cases u <;> fin_cases v <;>
    simp [Fin.sum_univ_two, caiFuSparseZeroThreePointTable] <;> ring

end SymPlGH.Bridge
