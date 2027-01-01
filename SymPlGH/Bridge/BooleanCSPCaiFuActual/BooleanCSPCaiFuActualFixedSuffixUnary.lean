module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualFreePinCap
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualParityReadout

/-!
# A literal unary from a fixed ordered suffix

Cap the fixed suffix in reverse port order. Each actual pin
contributes its own nonzero scalar. The remaining first port reads
the two original fibre values.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram.OrderedGadget SymPlGH.Core.CaiFu

variable {K : Type} [Field K] {palette : Palette K 2}

/-- Two actual pin colours fix an arbitrary suffix of a right row while
retaining its first port and one common nonzero scale. -/
theorem caiFuActualFixedSuffix_unary
    (zero_pin onePin : PaletteFormalBoundary palette (fun _ : Fin 1 => true))
    (zeroScale oneScale : K) (zeroNe : zeroScale ≠ 0) (oneNe : oneScale ≠ 0)
    (readZero : ∀ bit : Fin 2, zero_pin.sourceValue ![bit] = if bit = 0 then zeroScale else 0)
    (readOne : ∀ bit : Fin 2, onePin.sourceValue ![bit] = if bit = 1 then oneScale else 0) :
    ∀ (n : ℕ) (source : PaletteFormalBoundary palette (fun _ : Fin (n + 1) => false))
      (suffix : Fin n → Fin 2),
      ∃ (unary : PaletteFormalBoundary palette (fun _ : Fin 1 => false)) (scalar : K),
        scalar ≠ 0 ∧ ∀ bit : Fin 2, unary.sourceValue ![bit] =
          scalar * source.sourceValue (Fin.cons bit suffix) := by
  intro n
  induction n with
  | zero =>
    intro source suffix
    refine ⟨source, 1, one_ne_zero, fun bit => ?_⟩
    have word : (Fin.cons bit suffix : Fin 1 → Fin 2) = ![bit] := by
      funext i
      fin_cases i
      rfl
    simp only [word, one_mul]
  | succ n smaller =>
    intro source suffix
    let colour := suffix (Fin.last n)
    let last := caiFuActualFreeFixedCapAfterRotation palette n 0 source zero_pin onePin colour
    let scale := if colour = 0 then zeroScale else oneScale
    have scaleNe : scale ≠ 0 := by
      dsimp [scale]
      split_ifs
      · exact zeroNe
      · exact oneNe
    obtain ⟨unary, scalar, scalarNe, read⟩ := smaller last (Fin.init suffix)
    refine ⟨unary, scalar * scale, mul_ne_zero scalarNe scaleNe, fun bit => ?_⟩
    have joined :
        (Fin.append (m := n + 1) (n := 1) (Fin.cons bit (Fin.init suffix)) ![colour] :
          Fin (n + 2) → Fin 2) = Fin.cons bit suffix := by
      have tailRead : (Fin.snoc (Fin.init suffix) colour : Fin (n + 1) → Fin 2) = suffix :=
        Fin.snoc_init_self suffix
      rw [Fin.append_right_eq_snoc, Matrix.cons_val_zero, ← Fin.cons_snoc_eq_snoc_cons, tailRead]
    have lastRead : last.sourceValue (Fin.cons bit (Fin.init suffix)) =
        source.sourceValue (Fin.cons bit suffix) * scale := by
      dsimp only [last, scale]
      rw [caiFuActualFreeFixedCapAfterRotation_value palette n 0 source zero_pin onePin
        zeroScale oneScale readZero readOne, rotateAssignmentN_zero, joined]
    rw [read, lastRead]
    ring

/-- The arbitrary actual left binary tensor applies its ordered
two-port table to the actual right unary at the second port. -/
theorem caiFuActualBinaryUnaryReadout_value
    (binary : PaletteFormalBoundary palette (fun _ : Fin 2 => true))
    (right : PaletteFormalBoundary palette (fun _ : Fin 1 => false))
    (output : Fin 2) :
    (caiFuActualParityReadoutBoundary palette 1 binary right).sourceValue ![output] =
      ∑ input : Fin 2, binary.sourceValue ![output,input] * right.sourceValue ![input] := by
  let e : (Fin 1 → Fin 2) ≃ Fin 2 := {
    toFun := fun word => word 0
    invFun := fun bit => ![bit]
    left_inv := by intro word; funext i; fin_cases i; rfl
    right_inv := fun _ => rfl }
  rw [caiFuActualParityReadoutBoundary_sum]
  apply Fintype.sum_equiv e
  intro word
  have eq : word = ![e word] := (e.left_inv word).symm
  have ordered : Fin.append ![output] (![e word] ∘ Fin.revPerm) = ![output, e word] := by
    funext i
    fin_cases i <;> rfl
  rw [show Fin.append ![output] (word ∘ Fin.revPerm) = ![output,e word] by
        calc
          _ = Fin.append ![output] (![e word] ∘ Fin.revPerm) :=
            congrArg (fun row => Fin.append ![output] (row ∘ Fin.revPerm)) eq
          _ = _ := ordered,
      show right.sourceValue word = right.sourceValue ![e word] from congrArg right.sourceValue eq]

/-- A left binary whose rows each select one bit applies that selector
to an actual right unary with the same common scalar. -/
theorem caiFuActualBinaryUnaryReadout_selector
    (binary : PaletteFormalBoundary palette (fun _ : Fin 2 => true))
    (right : PaletteFormalBoundary palette (fun _ : Fin 1 => false))
    (pick : Fin 2 → Fin 2) (scale : K)
    (read : ∀ output input : Fin 2, binary.sourceValue ![output,input] =
      if input = pick output then scale else 0) (output : Fin 2) :
    (caiFuActualParityReadoutBoundary palette 1 binary right).sourceValue ![output] =
      scale * right.sourceValue ![pick output] := by
  rw [caiFuActualBinaryUnaryReadout_value]
  simp_rw [read, ite_mul, zero_mul]
  simp

end SymPlGH.Bridge
