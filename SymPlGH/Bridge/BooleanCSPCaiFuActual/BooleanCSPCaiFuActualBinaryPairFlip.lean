module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualPureTensorParityResources
public import SymPlGH.Bridge.Palette.PaletteFormalBoundaryPairAction

/-!
# Physical two-variable flip at a binary right boundary

The planar four-port double-disequality block is turned once so that
the two physical contraction ports pair separately with the two
output ports. The ordered two-port contraction attaches it
to an actual right binary boundary. The result has left shore; a
same-shore substitution needs a separate source-level construction.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {K : Type} [Field K] {palette : Palette K 2}

/-- Boolean complement used by the exact binary readout. -/
def caiFuPairFlipBit (bit : Fin 2) : Fin 2 :=
  if bit = 0 then 1 else 0

theorem allLeft_rotateWord :
    rotateBoundaryColour (fun _ : Fin 4 => true) =
      (fun _ : Fin 4 => true) := by
  funext i
  rfl

theorem allLeft_pairActionWord :
    (fun _ : Fin 4 => true) =
      ![true,true,!false,!false] := by
  funext i
  fin_cases i <;> rfl

/-- Physical planar D² attachment to both ordered ports of an
actual right binary source. The exposed ports are left shore. -/
def caiFuActualBinaryPairFlip
    (source : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false))
    (pure : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false))
    (gate : CaiFuEvenParityGateResource palette 2) :
    PaletteFormalBoundary palette (fun _ : Fin 2 => true) :=
  let block := caiFuActualTwoPinDoubleDisequality pure gate
  let turned := block.rotate.relabelColour allLeft_rotateWord
  (turned.relabelColour allLeft_pairActionWord).applyLastPair source

/-- The physical pair action sums against the once-rotated
four-port block in exact port order. -/
theorem caiFuActualBinaryPairFlip_value
    (source : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false))
    (pure : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false))
    (gate : CaiFuEvenParityGateResource palette 2)
    (x y : Fin 2) :
    (caiFuActualBinaryPairFlip source pure gate).sourceValue ![x,y] =
      ∑ u : Fin 2, ∑ v : Fin 2,
        source.sourceValue ![u,v] *
          (caiFuActualTwoPinDoubleDisequality pure gate).sourceValue
            ![y,v,u,x] := by
  unfold caiFuActualBinaryPairFlip
  rw [PaletteFormalBoundary.sourceValue_applyLastPair]
  simp only [PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_rotate]
  have hrot (u v : Fin 2) :
      ![x,y,v,u] ∘ finRotate 4 = ![y,v,u,x] := by
    funext i
    fin_cases i <;> rfl
  change (∑ u : Fin 2, ∑ v : Fin 2,
      source.sourceValue ![u,v] *
        (caiFuActualTwoPinDoubleDisequality pure gate).sourceValue
          (![x,y,v,u] ∘ finRotate 4)) = _
  simp_rw [hrot]

/-- A unit double-disequality flips the two input bits exactly. The
original pure tensor coefficient is retained as a scalar. -/
theorem caiFuActualBinaryPairFlip_table
    (source : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false))
    (pure : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false))
    (gate : CaiFuEvenParityGateResource palette 2)
    (scalar : K)
    (hvalue : pure.sourceValue (fun _ => 1) = scalar)
    (honly : ∀ bits, pure.sourceValue bits ≠ 0 →
      bits = fun _ => 1)
    (x y : Fin 2) :
    (caiFuActualBinaryPairFlip source pure gate).sourceValue ![x,y] =
      scalar * source.sourceValue
        ![caiFuPairFlipBit x, caiFuPairFlipBit y] := by
  rw [caiFuActualBinaryPairFlip_value]
  simp_rw [caiFuActualTwoPinDoubleDisequality_table pure gate
    scalar hvalue honly]
  fin_cases x <;> fin_cases y <;>
    simp [Fin.sum_univ_two, caiFuPairFlipBit, mul_comm]

end SymPlGH.Bridge
