module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMatchgateActualPairReadout
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMarkedRightDiagonalSource
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBinaryCoreSubstitution
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLeftParityDiagonal
public import SymPlGH.Bridge.Palette.PaletteLabelledOpenBoundary
/-!
# Square-minus-one resources from an actual four-port pair

The two ordered zero caps read any selected pair of a four-port even
boundary as a right binary diagonal. The named left `EQᶜ₂` and
`EQᶜ₃` gates then give the sign and paired-one right boundaries of
Cai–Fu Lemma 4.1. The source vacuum and pair coefficient determine
both nonzero physical scalars exactly.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Core.CaiFu
open SymPlGH.Reduction.Exact

variable {K : Type} [Field K] {palette : Palette K 2}

/-- The named left ternary parity gate is the unit even-parity table
in its physical cyclic port order. -/
theorem CaiFuEvenParityGateResource.actual_ternary_table
    (gate : CaiFuEvenParityGateResource palette 2) :
    gate.boundary.sourceValue =
      (caiFuEvenParitySignature (F := K) 3).table := by
  funext bits
  let middle : Fin 2 → Fin 2 := Fin.tail bits ∘ Fin.revPerm
  have hword : Fin.append ![bits 0] (middle ∘ Fin.revPerm) = bits := by
    funext i
    fin_cases i <;> rfl
  calc
    gate.boundary.sourceValue bits =
        if (booleanHammingWeight middle + (bits 0).val) % 2 = 0 then 1 else 0 := by
          rw [← hword]
          exact gate.boundary_table (bits 0) middle
    _ = (caiFuEvenParitySignature (F := K) 3).table bits := by
          rw [← hword]
          exact (caiFuEvenParitySignature_readout 2 (bits 0) middle).symm

/-- The pair readout is a right diagonal with the unnormalized source
vacuum as scale. Every ordered pair has such a physical readout. -/
theorem caiFuActualFourPairReadout_projectiveCap
    (pin : CaiFuZeroPinResource palette)
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (even : CaiFuCoefficientEvenParity
      (caiFuActualMatchgateCoefficients source))
    (i j : Fin 4) (hij : i < j)
    (scale x : K)
    (hzero : caiFuActualMatchgateCoefficients source ∅ = scale)
    (hpair : caiFuActualMatchgateCoefficients source {i,j} = scale * x) :
    ∃ cap : PaletteFormalBoundary palette (fun _ : Fin 2 => false),
      ∀ u v : Fin 2, cap.sourceValue ![u,v] =
        if u = v then (if u = 0 then scale else scale * x) else 0 := by
  obtain ⟨first, second, hfirst, hsecond⟩ :=
    caiFuActualFourPairReadout_exists_schedule i j hij
  refine ⟨caiFuActualFourPairReadout pin source first second, ?_⟩
  intro u v
  rw [caiFuActualFourPairReadout_even_table pin source even first second]
  fin_cases u <;> fin_cases v <;>
    simp [hfirst, hsecond, hzero, hpair]

variable [CharZero K]

end SymPlGH.Bridge
