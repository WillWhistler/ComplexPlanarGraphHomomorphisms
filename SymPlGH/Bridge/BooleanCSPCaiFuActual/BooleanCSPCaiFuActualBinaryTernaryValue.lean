module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualBinaryTernary

/-!
# Stagewise value of the actual Cai–Fu three-copy gadget

The values of the adjacent joins are simplified one stage at a time,
keeping the cyclic port assignments explicit.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical BigOperators

variable {F : Type} [Field F]

/-- The value of the first binary-ternary gadget is the copy contracted with the binary signature
    on the middle edge. -/
theorem caiFuActualBinaryTernaryFirst_value
    (palette : Palette F 2)
    (copy : PaletteFormalBoundary palette
      (fun _ : Fin 3 => true))
    (binary : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false))
    (first second output : Fin 2) :
    (caiFuActualBinaryTernaryFirst palette copy binary).sourceValue
        ![first, second, output] =
      ∑ middle : Fin 2,
        copy.sourceValue ![first, second, middle] *
          binary.sourceValue ![middle, output] := by
  let direct := lastFirstPositiveNegativeJoin_value
    (a := 2) (b := 1) (by omega) palette
    (fun _ : Fin 2 => true) (fun _ : Fin 1 => false)
    (copy.relabelColour cai_fu_binary_ternary_copy_word.symm)
    (binary.relabelColour cai_fu_binary_ternary_right_word.symm)
    ![first, second] ![output]
  have hvec : Fin.append ![first, second] ![output] =
      ![first, second, output] := by
    funext i
    fin_cases i <;> rfl
  calc
    (caiFuActualBinaryTernaryFirst palette copy binary).sourceValue
        ![first, second, output] =
      (caiFuActualBinaryTernaryFirst palette copy binary).sourceValue
        (Fin.append ![first, second] ![output]) := by rw [hvec]
    _ = ∑ middle : Fin 2,
          (copy.relabelColour cai_fu_binary_ternary_copy_word.symm).sourceValue
            (Fin.snoc ![first, second] middle) *
          (binary.relabelColour cai_fu_binary_ternary_right_word.symm).sourceValue
            (Fin.cons middle ![output]) := direct
    _ = _ := by
      apply Finset.sum_congr rfl
      intro middle _
      rw [PaletteFormalBoundary.sourceValue_relabelColour,
        PaletteFormalBoundary.sourceValue_relabelColour]
      have hcopyVec : Fin.snoc ![first, second] middle =
          ![first, second, middle] := by
        funext i
        fin_cases i <;> rfl
      have hbinaryVec : Fin.cons middle ![output] =
          ![middle, output] := by
        funext i
        fin_cases i <;> rfl
      rw [hcopyVec, hbinaryVec]

/-- The value of the second binary-ternary gadget is the first gadget contracted with the binary
    signature on the middle edge. -/
theorem caiFuActualBinaryTernarySecond_value
    (palette : Palette F 2)
    (copy : PaletteFormalBoundary palette
      (fun _ : Fin 3 => true))
    (binary : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false))
    (first second output : Fin 2) :
    (caiFuActualBinaryTernarySecond palette copy binary).sourceValue
        ![first, second, output] =
      ∑ middle : Fin 2,
        (caiFuActualBinaryTernaryFirst palette copy binary).sourceValue
          ![second, middle, first] *
          binary.sourceValue ![middle, output] := by
  let direct := lastFirstPositiveNegativeJoin_value
    (a := 2) (b := 1) (by omega) palette
    (fun i : Fin 2 => i.val == 1) (fun _ : Fin 1 => false)
    (((caiFuActualBinaryTernaryFirst palette copy binary).rotateN 1).relabelColour
      cai_fu_binary_ternary_rotate₁)
    (binary.relabelColour cai_fu_binary_ternary_right_word.symm)
    ![first, second] ![output]
  have hvec : Fin.append ![first, second] ![output] =
      ![first, second, output] := by
    funext i
    fin_cases i <;> rfl
  calc
    (caiFuActualBinaryTernarySecond palette copy binary).sourceValue
        ![first, second, output] =
      (caiFuActualBinaryTernarySecond palette copy binary).sourceValue
        (Fin.append ![first, second] ![output]) := by rw [hvec]
    _ = ∑ middle : Fin 2,
          (((caiFuActualBinaryTernaryFirst palette copy binary).rotateN 1).relabelColour
            cai_fu_binary_ternary_rotate₁).sourceValue
            (Fin.snoc ![first, second] middle) *
          (binary.relabelColour cai_fu_binary_ternary_right_word.symm).sourceValue
            (Fin.cons middle ![output]) := direct
    _ = _ := by
      apply Finset.sum_congr rfl
      intro middle _
      rw [PaletteFormalBoundary.sourceValue_relabelColour,
        PaletteFormalBoundary.sourceValue_rotateN,
        PaletteFormalBoundary.sourceValue_relabelColour]
      have hrotateVec :
          SymPlGH.Diagram.OrderedGadget.rotateAssignmentN 1
              (Fin.snoc ![first, second] middle) =
            ![second, middle, first] := by
        funext i
        fin_cases i <;>
          simp [SymPlGH.Diagram.OrderedGadget.rotateAssignmentN,
            finRotate_apply]
      have hbinaryVec : Fin.cons middle ![output] =
          ![middle, output] := by
        funext i
        fin_cases i <;> rfl
      rw [hrotateVec, hbinaryVec]

/-- The value of the binary-ternary boundary is the second gadget contracted with the binary
    signature on the middle edge. -/
theorem caiFuActualBinaryTernaryBoundary_value
    (palette : Palette F 2)
    (copy : PaletteFormalBoundary palette
      (fun _ : Fin 3 => true))
    (binary : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false))
    (first second third : Fin 2) :
    (caiFuActualBinaryTernaryBoundary palette copy binary).sourceValue
        ![first, second, third] =
      ∑ middle : Fin 2,
        (caiFuActualBinaryTernarySecond palette copy binary).sourceValue
          ![second, middle, first] *
          binary.sourceValue ![middle, third] := by
  let direct := lastFirstPositiveNegativeJoin_value
    (a := 2) (b := 1) (by omega) palette
    (fun _ : Fin 2 => false) (fun _ : Fin 1 => false)
    (((caiFuActualBinaryTernarySecond palette copy binary).rotateN 1).relabelColour
      cai_fu_binary_ternary_rotate₂)
    (binary.relabelColour cai_fu_binary_ternary_right_word.symm)
    ![first, second] ![third]
  have hvec : Fin.append ![first, second] ![third] =
      ![first, second, third] := by
    funext i
    fin_cases i <;> rfl
  calc
    (caiFuActualBinaryTernaryBoundary palette copy binary).sourceValue
        ![first, second, third] =
      (lastFirstPositiveNegativeJoin
        (a := 2) (b := 1) (by omega) palette
        (fun _ : Fin 2 => false) (fun _ : Fin 1 => false)
        (((caiFuActualBinaryTernarySecond palette copy binary).rotateN 1).relabelColour
          cai_fu_binary_ternary_rotate₂)
        (binary.relabelColour cai_fu_binary_ternary_right_word.symm)).sourceValue
          ![first, second, third] := by
            change ((lastFirstPositiveNegativeJoin ..).relabelColour
              cai_fu_binary_ternary_output_word).sourceValue _ = _
            rw [PaletteFormalBoundary.sourceValue_relabelColour]
    _ = ∑ middle : Fin 2,
          (((caiFuActualBinaryTernarySecond palette copy binary).rotateN 1).relabelColour
            cai_fu_binary_ternary_rotate₂).sourceValue
            (Fin.snoc ![first, second] middle) *
          (binary.relabelColour cai_fu_binary_ternary_right_word.symm).sourceValue
            (Fin.cons middle ![third]) := by
              rw [← hvec]
              exact direct
    _ = _ := by
      apply Finset.sum_congr rfl
      intro middle _
      rw [PaletteFormalBoundary.sourceValue_relabelColour,
        PaletteFormalBoundary.sourceValue_rotateN,
        PaletteFormalBoundary.sourceValue_relabelColour]
      have hrotateVec :
          SymPlGH.Diagram.OrderedGadget.rotateAssignmentN 1
              (Fin.snoc ![first, second] middle) =
            ![second, middle, first] := by
        funext i
        fin_cases i <;>
          simp [SymPlGH.Diagram.OrderedGadget.rotateAssignmentN,
            finRotate_apply]
      have hbinaryVec : Fin.cons middle ![third] =
          ![middle, third] := by
        funext i
        fin_cases i <;> rfl
      rw [hrotateVec, hbinaryVec]

/-- The actual planar three-copy gadget has precisely the symmetric
ternary tensor used in Cai–Fu Lemma 3.3. The ordered boundary exits
are permitted to rotate, and the symmetric table removes that cyclic
choice. -/
theorem caiFuActualBinaryTernaryBoundary_table
    (palette : Palette F 2)
    (copy : PaletteFormalBoundary palette
      (fun _ : Fin 3 => true))
    (binary : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false))
    (matrix : Fin 2 → Fin 2 → F)
    (hcopy : ∀ x y z : Fin 2,
      copy.sourceValue ![x, y, z] =
        if x = y ∧ y = z then 1 else 0)
    (hbinary : ∀ x y : Fin 2,
      binary.sourceValue ![x, y] = matrix x y)
    (first second third : Fin 2) :
    (caiFuActualBinaryTernaryBoundary palette copy binary).sourceValue
        ![first, second, third] =
      (caiFuBinaryTernarySignature matrix).table
        ![first, second, third] := by
  rw [caiFuActualBinaryTernaryBoundary_value]
  simp_rw [caiFuActualBinaryTernarySecond_value,
    caiFuActualBinaryTernaryFirst_value,
    hcopy, hbinary]
  rw [caiFuBinaryTernarySignature_table]
  simp [Fin.sum_univ_two]
  ring

end SymPlGH.Bridge
