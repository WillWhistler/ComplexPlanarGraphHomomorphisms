module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTheorem57SparseCrossDirect
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTheorem57SparseCrossZeroTop

/-!
# Zero-top closure without a supplied right equality

Two copies of the actual right sign joined through the named left
EQᶜ₂ form a scaled right equality. Its nonzero scale is tracked
through the parity merge and the final two-copy diagonal.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu

variable {K : Type} [Field K] {palette : Palette K 2}

/-- Two actual signs with the left equality between them give a
right EQ₂, scaled by the square of the sign scalar. -/
def caiFuSparseCrossSignSquaredWire
    (eqTwo : CaiFuEvenParityGateResource palette 1)
    (sign : PaletteFormalBoundary palette (fun _ : Fin 2 => false)) :
    PaletteFormalBoundary palette (fun _ : Fin 2 => false) :=
  caiFuActualRightDirectFirstSign 1 sign eqTwo.boundary sign

/-- With a sign wire `diag(scale, -scale)`, the sparse cross wire is the scalar diagonal `scale ^
    2` on both states. -/
theorem caiFuSparseCrossSignSquaredWire_value
    (eqTwo : CaiFuEvenParityGateResource palette 1)
    (sign : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (scale : K)
    (signValue : ∀ u v : Fin 2, sign.sourceValue ![u,v] =
      if u = v then (if u = 0 then scale else -scale) else 0)
    (u v : Fin 2) :
    (caiFuSparseCrossSignSquaredWire eqTwo sign).sourceValue ![u,v] =
      if u = v then scale ^ 2 else 0 := by
  have hcopy (a b : Fin 2) :
      eqTwo.boundary.sourceValue ![a,b] = if a = b then (1 : K) else 0 := by
    have h := congrFun (eqTwo.binary_cap_table palette) ![a,b]
    simpa using h
  rw [caiFuSparseCrossSignSquaredWire,
    caiFuActualRightDirectFirstSign_value 1 sign eqTwo.boundary sign
      hcopy scale signValue]
  rw [signValue]
  fin_cases u <;> fin_cases v <;>
    simp [caiFuRightPortSign] <;> ring

/-- A scaled right equality returns the parity merge's left leg to
the right shore, multiplying both XOR lifts by the same scalar. -/
theorem caiFuSparseZeroMergedRight_xor_scaled
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (parityThree : CaiFuEvenParityGateResource palette 2)
    (rightWire : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (wireScale : K)
    (rightWireValue : ∀ u v : Fin 2,
      rightWire.sourceValue ![u,v] = if u = v then wireScale else 0)
    (tail : Fin 2 → Fin 2) (output : Fin 2) :
    (caiFuSparseZeroMergedRight source parityThree rightWire).sourceValue
        (Fin.cons output tail) =
      wireScale *
        (source.sourceValue (Fin.cons 0 (Fin.cons output tail)) +
          source.sourceValue (Fin.cons 1 (Fin.cons (1+output) tail))) := by
  unfold caiFuSparseZeroMergedRight
  rw [PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_attachTwoPortAtFirst]
  simp only [Fin.tail_cons, Fin.cons_zero]
  have hbox (x : Fin 2) :
      Fin.cons x (fun _ : Fin 1 => output) = ![x, output] := by
    funext i
    fin_cases i <;> rfl
  simp_rw [hbox, rightWireValue]
  fin_cases output <;>
    simp [caiFuActualAdjacentParityMergeAtCut_xor] <;> ring

private theorem sparseZeroThreePoint_xor_scaled (a b c : Fin 2) :
    caiFuSparseCrossTopTable (0 : K) ![0,a,b,c] +
      caiFuSparseCrossTopTable (0 : K) ![1,1+a,b,c] =
        caiFuSparseZeroThreePointTable ![a,b,c] := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [caiFuSparseCrossTopTable, caiFuSparseZeroThreePointTable]

/-- With a scalar right wire and a source that is a multiple of the sparse cross top table, the
    zero-merged right boundary is `wireScale * sourceScale` times the zero three-point table. -/
theorem caiFuSparseZeroMergedRight_table_scaled
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (parityThree : CaiFuEvenParityGateResource palette 2)
    (rightWire : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (wireScale sourceScale : K)
    (rightWireValue : ∀ u v : Fin 2,
      rightWire.sourceValue ![u,v] = if u = v then wireScale else 0)
    (sourceValue : ∀ bits : Fin 4 → Fin 2,
      source.sourceValue bits = sourceScale * caiFuSparseCrossTopTable 0 bits) :
    (caiFuSparseZeroMergedRight source parityThree rightWire).sourceValue =
      fun bits => (wireScale * sourceScale) *
        caiFuSparseZeroThreePointTable bits := by
  funext bits
  have hbits : bits = Fin.cons (bits 0) ![bits 1,bits 2] := by
    funext i
    fin_cases i <;> rfl
  rw [hbits, caiFuSparseZeroMergedRight_xor_scaled source parityThree
    rightWire wireScale rightWireValue]
  rw [sourceValue, sourceValue]
  have hword0 : Fin.cons 0 (Fin.cons (bits 0) ![bits 1,bits 2]) =
      ![0,bits 0,bits 1,bits 2] := rfl
  have hword1 : Fin.cons 1 (Fin.cons (1+bits 0) ![bits 1,bits 2]) =
      ![1,1+bits 0,bits 1,bits 2] := rfl
  rw [hword0, hword1, ← mul_add, sparseZeroThreePoint_xor_scaled]
  have hword : Fin.cons (bits 0) ![bits 1,bits 2] =
      ![bits 0,bits 1,bits 2] := by
    funext i
    fin_cases i <;> rfl
  rw [hword]
  ring

end SymPlGH.Bridge
