module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBinaryTernaryProduct
public import SymPlGH.Bridge.Palette.PaletteLastFirstPositiveNegativeJoin
public import SymPlGH.Bridge.Palette.PaletteBlockRotation
public import SymPlGH.Bridge.PaletteActual.PaletteActualCorollaAtArity

/-!
# Physical three-copy binary-to-ternary gadget

The central degree-three copy node and three right binary nodes are
joined by adjacent outer-face closures. Cyclic rotation exposes the
next positive copy port before each join. The final boundary has
three negative ports and a certified planar drawing.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical

variable {F : Type} [Field F]

def caiFuBinaryTernaryWord₁ : Fin 3 → Bool :=
  Fin.append (fun _ : Fin 2 => true) (fun _ : Fin 1 => false)

def caiFuBinaryTernaryWord₃ : Fin 3 → Bool :=
  Fin.append (fun i : Fin 2 => i.val == 1) (fun _ : Fin 1 => false)

/-- Appending `true` to the all-`true` word of length two gives the all-`true` word of length
    three. -/
theorem cai_fu_binary_ternary_copy_word :
    Fin.snoc (fun _ : Fin 2 => true) true =
      (fun _ : Fin 3 => true) := by
  funext i
  fin_cases i <;> rfl

/-- Prepending `false` to the all-`false` word of length one gives the all-`false` word of length
    two. -/
theorem cai_fu_binary_ternary_right_word :
    Fin.cons false (fun _ : Fin 1 => false) =
      (fun _ : Fin 2 => false) := by
  funext i
  fin_cases i <;> rfl

/-- Rotating the first binary-ternary boundary word by one step gives the word `false, true, true`. -/
theorem cai_fu_binary_ternary_rotate₁ :
    rotateBoundaryWordN 1 caiFuBinaryTernaryWord₁ =
      Fin.snoc (fun i : Fin 2 => i.val == 1) true := by
  funext i
  fin_cases i <;> norm_num [rotateBoundaryWordN,
    rotateBoundaryColour, caiFuBinaryTernaryWord₁,
    finRotate_symm_apply] <;> decide

/-- Rotating the third binary-ternary boundary word by one step gives the word `false, false,
    true`. -/
theorem cai_fu_binary_ternary_rotate₂ :
    rotateBoundaryWordN 1 caiFuBinaryTernaryWord₃ =
      Fin.snoc (fun _ : Fin 2 => false) true := by
  funext i
  fin_cases i <;> norm_num [rotateBoundaryWordN,
    rotateBoundaryColour, caiFuBinaryTernaryWord₃,
    finRotate_symm_apply] <;> decide

/-- Concatenating all-`false` words of lengths two and one gives the all-`false` word of length
    three. -/
theorem cai_fu_binary_ternary_output_word :
    Fin.append (fun _ : Fin 2 => false)
      (fun _ : Fin 1 => false) =
      (fun _ : Fin 3 => false) := by
  funext i
  fin_cases i <;> rfl

/-- First adjacent join: two copy ports and one binary output remain. -/
def caiFuActualBinaryTernaryFirst
    (palette : Palette F 2)
    (copy : PaletteFormalBoundary palette
      (fun _ : Fin 3 => true))
    (binary : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false)) :
    PaletteFormalBoundary palette caiFuBinaryTernaryWord₁ :=
  lastFirstPositiveNegativeJoin
    (a := 2) (b := 1) (by omega) palette
    (fun _ : Fin 2 => true) (fun _ : Fin 1 => false)
    (copy.relabelColour cai_fu_binary_ternary_copy_word.symm)
    (binary.relabelColour cai_fu_binary_ternary_right_word.symm)

/-- Rotate the first result and join the second binary copy. -/
def caiFuActualBinaryTernarySecond
    (palette : Palette F 2)
    (copy : PaletteFormalBoundary palette
      (fun _ : Fin 3 => true))
    (binary : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false)) :
    PaletteFormalBoundary palette caiFuBinaryTernaryWord₃ :=
  lastFirstPositiveNegativeJoin
    (a := 2) (b := 1) (by omega) palette
    (fun i : Fin 2 => i.val == 1) (fun _ : Fin 1 => false)
    (((caiFuActualBinaryTernaryFirst palette copy binary).rotateN 1).relabelColour
      cai_fu_binary_ternary_rotate₁)
    (binary.relabelColour cai_fu_binary_ternary_right_word.symm)

/-- One physical planar boundary for the three-copy symmetric
ternary signature, with all three outputs on the right shore. -/
def caiFuActualBinaryTernaryBoundary
    (palette : Palette F 2)
    (copy : PaletteFormalBoundary palette
      (fun _ : Fin 3 => true))
    (binary : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false)) :
    PaletteFormalBoundary palette
      (fun _ : Fin 3 => false) :=
  (lastFirstPositiveNegativeJoin
    (a := 2) (b := 1) (by omega) palette
    (fun _ : Fin 2 => false) (fun _ : Fin 1 => false)
    (((caiFuActualBinaryTernarySecond palette copy binary).rotateN 1).relabelColour
      cai_fu_binary_ternary_rotate₂)
    (binary.relabelColour cai_fu_binary_ternary_right_word.symm)).relabelColour
      cai_fu_binary_ternary_output_word

end SymPlGH.Bridge
