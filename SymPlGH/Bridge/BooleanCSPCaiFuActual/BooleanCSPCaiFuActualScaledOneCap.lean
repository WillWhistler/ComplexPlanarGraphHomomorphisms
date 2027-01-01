module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualScatteredZeroCaps

/-!
# Physical capping by Cai–Fu's scaled one pin

The zero-even-output branch of Lemma 3.1 produces a planar unary
with table `scalar · [0,1]`, where `scalar` is nonzero. Attaching that
actual boundary to a right source port substitutes one and multiplies
the source table by the scalar. Keeping this factor is essential for
the later adaptive reduction; it is not discarded by a formal
normalization step.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.Diagram.OrderedGadget
open scoped Classical BigOperators

variable {F : Type} [Field F]

/-- A literal final-port cap by a scaled one pin. -/
def caiFuActualScaledOneCapLast
    (palette : Palette F 2) (k : ℕ)
    (right : PaletteFormalBoundary palette
      (fun _ : Fin (k + 2) => false))
    (onePin : PaletteFormalBoundary palette
      (fun _ : Fin 1 => true)) :
    PaletteFormalBoundary palette
      (fun _ : Fin (k + 1) => false) :=
  rightFanPinLast palette k right onePin

/-- Exact value after one physical cap by `scalar · [0,1]`. -/
theorem caiFuActualScaledOneCapLast_value
    (palette : Palette F 2) (k : ℕ)
    (right : PaletteFormalBoundary palette
      (fun _ : Fin (k + 2) => false))
    (onePin : PaletteFormalBoundary palette
      (fun _ : Fin 1 => true))
    (scalar : F)
    (hpin : ∀ state : Fin 2,
      onePin.sourceValue ![state] =
        if state = 1 then scalar else 0)
    (bits : Fin (k + 1) → Fin 2) :
    (caiFuActualScaledOneCapLast palette k right onePin).sourceValue
        bits =
      right.sourceValue
        (Fin.append (m := k + 1) (n := 1)
          bits ![(1 : Fin 2)]) * scalar := by
  rw [caiFuActualScaledOneCapLast,
    rightFanPinLast_sourceValue]
  unfold diagonalFinalPair
  have hsplit (state : Fin 2) :
      (right.juxtapose onePin).sourceValue
          (Fin.append (m := k + 1) (n := 2)
            bits ![state, state]) =
        right.sourceValue
            (Fin.append (m := k + 1) (n := 1)
              bits ![state]) *
          onePin.sourceValue ![state] := by
    rw [PaletteFormalBoundary.sourceValue_juxtapose]
    change right.sourceValue
        ((Fin.append (m := k + 1) (n := 2)
          bits ![state, state]) ∘ Fin.castAdd 1) *
        onePin.sourceValue
          ((Fin.append (m := k + 1) (n := 2)
            bits ![state, state]) ∘ Fin.natAdd (k + 2)) = _
    have hprefix :
        (Fin.append (m := k + 1) (n := 2)
          bits ![state, state]) ∘ Fin.castAdd 1 =
          Fin.append (m := k + 1) (n := 1)
            bits ![state] := by
      have hdouble : (![state, state] : Fin 2 → Fin 2) =
          Fin.snoc ![state] state := by
        funext index
        fin_cases index <;> simp
      rw [hdouble, Fin.append_snoc]
      exact Fin.snoc_comp_castSucc
    have hsuffix :
        (Fin.append (m := k + 1) (n := 2)
          bits ![state, state]) ∘ Fin.natAdd (k + 2) =
          ![state] := by
      have hdouble : (![state, state] : Fin 2 → Fin 2) =
          Fin.snoc ![state] state := by
        funext index
        fin_cases index <;> simp
      rw [hdouble, Fin.append_snoc]
      funext index
      have hlast : Fin.natAdd (k + 2) index =
          Fin.last (k + 2) := by
        apply Fin.ext
        have hindex := index.isLt
        simp only [Fin.natAdd, Fin.last]
        omega
      simp only [Function.comp_apply]
      rw [hlast, Fin.snoc_last]
      fin_cases index
      rfl
    rw [hprefix, hsuffix]
  simp only [hsplit, hpin]
  simp

/-- The same cap after a physical cyclic rotation can target a
specified original right-shore port. -/
def caiFuActualScaledOneCapAfterRotation
    (palette : Palette F 2) (k steps : ℕ)
    (right : PaletteFormalBoundary palette
      (fun _ : Fin (k + 2) => false))
    (onePin : PaletteFormalBoundary palette
      (fun _ : Fin 1 => true)) :
    PaletteFormalBoundary palette
      (fun _ : Fin (k + 1) => false) :=
  caiFuActualScaledOneCapLast palette k
    ((right.rotateN steps).relabelColour
      (caiFuAllNegative_rotateWord steps (k + 2))) onePin

/-- With a pin of value `scalar` at state `1` and `0` at state `0`, capping after rotation gives
    the rotated right boundary value with the capped port in state `1`, times `scalar`. -/
theorem caiFuActualScaledOneCapAfterRotation_value
    (palette : Palette F 2) (k steps : ℕ)
    (right : PaletteFormalBoundary palette
      (fun _ : Fin (k + 2) => false))
    (onePin : PaletteFormalBoundary palette
      (fun _ : Fin 1 => true))
    (scalar : F)
    (hpin : ∀ state : Fin 2,
      onePin.sourceValue ![state] =
        if state = 1 then scalar else 0)
    (bits : Fin (k + 1) → Fin 2) :
    (caiFuActualScaledOneCapAfterRotation palette k steps
        right onePin).sourceValue bits =
      right.sourceValue
        (rotateAssignmentN steps
          (Fin.append (m := k + 1) (n := 1)
            bits ![(1 : Fin 2)])) * scalar := by
  rw [caiFuActualScaledOneCapAfterRotation,
    caiFuActualScaledOneCapLast_value
      palette k _ onePin scalar hpin,
    PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_rotateN]

end SymPlGH.Bridge
