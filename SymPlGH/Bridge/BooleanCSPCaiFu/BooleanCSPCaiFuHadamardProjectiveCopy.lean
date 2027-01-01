module

public import SymPlGH.Bridge.PaletteActual.PaletteActualBoundaryMirrorTurnCycle
public import SymPlGH.Bridge.PaletteActual.PaletteActualCorollaAtArity
public import SymPlGH.Bridge.Group.GroupCopyCableTensorPower
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuHadamardCopyParity

/-!
# Projective one-strand copy in the Hadamard palette

A transformed ternary parity row is a scalar multiple of ternary
equality. The right equality collar may also carry a nonzero scalar.
Both factors are retained in the actual one-to-two copy, so no
unavailable physical nullary inverse is assumed.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Problem SymPlGH.Core.CaiFu

variable {F : Type} [Field F] {d : ℕ}

/-- Bend one port of a scaled left ternary equality corolla through an
actual scaled right equality. The resulting ordered rectangular
operator is the one-to-two copy with exact scalar product. -/
noncomputable def ActualOneStrandCopy.ofScaledLeftTernaryCorolla
    (palette : Palette F d)
    (rightCap : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (capScale : Fˣ)
    (hcap : rightCap.sourceValue =
      fun assignment : Fin 2 → Domain d =>
        if assignment 0 = assignment 1 then (capScale : F) else 0)
    (index : Fin palette.left.length)
    (harity : (palette.left.get index).arity = 3)
    (rowScale : Fˣ)
    (htable : ∀ assignment : Fin 3 → Domain d,
      (palette.left.get index).table
          (assignment ∘ Fin.cast harity) =
        if assignment 0 = assignment 1 ∧
            assignment 1 = assignment 2 then (rowScale : F) else 0) :
    ActualOneStrandCopy palette := by
  let host := PaletteFormalBoundary.paletteCorollaBoundaryAtArity
    palette false index 3 harity
  let bent := host.turnLastByCap rightCap
  let rotated := bent.rotate
  have hword :
      rotateBoundaryColour
        (Fin.snoc (Fin.init (fun _ : Fin 3 => true)) false) =
        PaletteFlagGadget.standardColour 1 2 := by
    funext port
    fin_cases port <;> decide
  let actual := rotated.relabelColour hword
  refine ⟨actual.gadget, ?_, capScale * rowScale, ?_⟩
  · exact ⟨actual.planar, ⟨actual.cert, actual.word⟩⟩
  · intro row column
    change actual.sourceValue
        (rectangularOperatorAssignment 1 2 row column) = _
    rw [PaletteFormalBoundary.sourceValue_relabelColour]
    rw [PaletteFormalBoundary.sourceValue_rotate]
    change bent.sourceValue
      ((rectangularOperatorAssignment 1 2 row column) ∘ finRotate 3) = _
    rw [PaletteFormalBoundary.sourceValue_turnLastByScaledEqualityCap
      host rightCap (capScale : F) hcap]
    let assignment :=
      (rectangularOperatorAssignment 1 2 row column) ∘ finRotate 3
    have hhost : host.sourceValue assignment =
        if assignment 0 = assignment 1 ∧
            assignment 1 = assignment 2 then (rowScale : F) else 0 := by
      calc
        host.sourceValue assignment =
            (palette.left.get index).table
              (assignment ∘ Fin.cast harity) :=
          congrFun (PaletteFormalBoundary.paletteCorollaBoundaryAtArity_sourceValue
            palette false index 3 harity) assignment
        _ = _ := htable assignment
    change (capScale : F) * host.sourceValue assignment = _
    rw [hhost]
    have h0 : assignment 0 = row 1 := by rfl
    have h1 : assignment 1 = row 0 := by rfl
    have h2 : assignment 2 = column 0 := by rfl
    rw [h0, h1, h2]
    have hiff : (row 1 = row 0 ∧ row 0 = column 0) ↔
        row = fun _ => column 0 := by
      constructor
      · rintro ⟨h10, h0c⟩
        funext port
        fin_cases port
        · exact h0c
        · exact h10.trans h0c
      · intro h
        constructor
        · rw [h]
        · rw [h]
    simp only [hiff]
    by_cases h : row = fun _ => column 0 <;>
      simp [h]

private def caiFuThreeBooleanWordEquiv :
    (Fin 3 → Fin 2) ≃ Fin 2 × Fin 2 × Fin 2 where
  toFun a := (a 0, a 1, a 2)
  invFun t := ![t.1, t.2.1, t.2.2]
  left_inv a := by funext i; fin_cases i <;> rfl
  right_inv t := by rcases t with ⟨x,y,z⟩; rfl

/-- The unnormalized Hadamard image of the three-port even parity
table is four times ternary all-equal. The factor four is retained
rather than silently normalizing a physical corolla. -/
theorem caiFuHadamard_evenParityThree_eq_fourCopy
    (bits : Fin 3 → Fin 2) :
    (Holographic.leftSignature (caiFuHadamardMatrix (F := F))
      (caiFuEvenParitySignature (F := F) 3)).table bits =
      4 * (caiFuCopySignature (F := F) 3).table bits := by
  have hbits : bits = ![bits 0, bits 1, bits 2] := by
    funext i
    fin_cases i <;> rfl
  rw [hbits]
  calc
    (Holographic.leftSignature (caiFuHadamardMatrix (F := F))
      (caiFuEvenParitySignature (F := F) 3)).table
        ![bits 0, bits 1, bits 2] =
      ∑ t : Fin 2 × Fin 2 × Fin 2,
        (caiFuEvenParitySignature (F := F) 3).table
          ![t.1, t.2.1, t.2.2] *
          ∏ i : Fin 3,
            caiFuHadamardMatrix (F := F)
              (![t.1,t.2.1,t.2.2] i)
              (![bits 0,bits 1,bits 2] i) := by
      change (∑ input : Fin 3 → Fin 2,
        (caiFuEvenParitySignature (F := F) 3).table input *
          ∏ i : Fin 3,
            caiFuHadamardMatrix (F := F)
              (input i) (![bits 0,bits 1,bits 2] i)) = _
      apply Fintype.sum_equiv caiFuThreeBooleanWordEquiv
      intro input
      have hi : input = ![input 0, input 1, input 2] := by
        funext i
        fin_cases i <;> rfl
      change _ = _
      conv_lhs => rw [hi]
      rfl
    _ = _ := by
      have hweight (x y z : Fin 2) :
          booleanHammingWeight ![x,y,z] =
            x.val + y.val + z.val := by
        fin_cases x <;> fin_cases y <;> fin_cases z <;> decide
      have hcopy (x y z : Fin 2) :
          (caiFuCopySignature (F := F) 3).table ![x,y,z] =
            if x = y ∧ y = z then 1 else 0 := by
        fin_cases x <;> fin_cases y <;> fin_cases z <;>
          simp [caiFuCopySignature, funext_iff, Fin.forall_fin_succ]
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
      simp only [Fin.prod_univ_three]
      rw [hcopy]
      generalize h0 : bits 0 = b0
      generalize h1 : bits 1 = b1
      generalize h2 : bits 2 = b2
      fin_cases b0 <;> fin_cases b1 <;> fin_cases b2 <;>
        simp only [caiFuEvenParitySignature, hweight]
      all_goals norm_num [caiFuHadamardMatrix, booleanHadamardEntry]

end SymPlGH.Bridge
