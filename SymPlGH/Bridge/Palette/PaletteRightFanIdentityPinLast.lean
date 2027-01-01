module

public import SymPlGH.Bridge.Palette.PaletteAdjacentContextOpeningLastVisible
public import SymPlGH.Bridge.Palette.PaletteBoundaryJuxtaposition

/-!
# Capping the last port of a right-shore fan by a left unary pin

The fan and pin are separately actual palette boundaries. Their
juxtaposition has one adjacent opposite-shore final pair, so closing
that pair gives an actual planar boundary with the preceding ports in
their original clockwise order. This is the physical one-step operation
used to reduce a charged product fan's arity by one.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH SymPlGH.Statement SymPlGH.Diagram

variable {F : Type} [Field F] {d : ℕ}

theorem rightFanPinLast_third_ne_first (k : ℕ) :
    lastPairThird k ≠ lastPairFirst (k + 1) := by
  intro h
  have hv := congrArg Fin.val h
  simp [lastPairThird, lastPairFirst] at hv

theorem rightFanPinLast_third_ne_second (k : ℕ) :
    lastPairThird k ≠ lastPairSecond (k + 1) := by
  intro h
  have hv := congrArg Fin.val h
  simp [lastPairThird, lastPairSecond] at hv
  omega

theorem rightFanPinLast_first_pred (k : ℕ) :
    (finRotate ((k + 1) + 2)).symm (lastPairFirst (k + 1)) =
      lastPairThird k := by
  have hne : lastPairFirst (k + 1) ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp [lastPairFirst] at hv
  apply Fin.ext
  rw [coe_finRotate_symm_of_ne_zero hne]
  rfl

theorem rightFanPinLast_second_pred (k : ℕ) :
    (finRotate ((k + 1) + 2)).symm (lastPairSecond (k + 1)) =
      lastPairFirst (k + 1) := by
  have hne : lastPairSecond (k + 1) ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp [lastPairSecond] at hv
  apply Fin.ext
  rw [coe_finRotate_symm_of_ne_zero hne]
  rfl

theorem rightFanPinLast_colour (k : ℕ) :
    (Fin.append (fun _ : Fin (k + 2) => false)
      (fun _ : Fin 1 => true)) (lastPairFirst (k + 1)) ≠
    (Fin.append (fun _ : Fin (k + 2) => false)
      (fun _ : Fin 1 => true)) (lastPairSecond (k + 1)) := by
  have hfirst : lastPairFirst (k + 1) =
      Fin.castAdd 1 (Fin.last (k + 1)) := Fin.ext rfl
  have hsecond : lastPairSecond (k + 1) =
      Fin.natAdd (k + 2) (0 : Fin 1) := Fin.ext rfl
  rw [hfirst, hsecond]
  simp

theorem rightFanPinLast_remainingWord (k : ℕ) :
    PaletteFormalBoundary.deleteBoundaryWord
      (Fin.append (fun _ : Fin (k + 2) => false)
        (fun _ : Fin 1 => true))
      (lastPairFirst (k + 1)) (lastPairSecond (k + 1))
      (lastPair_distinct (k + 1)) =
        (fun _ : Fin (k + 1) => false) := by
  funext port
  rw [deleteBoundaryWord_lastPair]
  have hcast : Fin.castAdd 2 port =
      Fin.castAdd 1 (Fin.castAdd 1 port) := Fin.ext rfl
  rw [hcast]
  simp

/-- One literal pin cap on the last right-fan port. Its remaining
`k + 1` ports stay on the left shore and in the same order. -/
def rightFanPinLast
    (palette : Palette F d) (k : ℕ)
    (fan : PaletteFormalBoundary palette
      (fun _ : Fin (k + 2) => false))
    (pin : PaletteFormalBoundary palette
      (fun _ : Fin 1 => true)) :
    PaletteFormalBoundary palette
      (fun _ : Fin (k + 1) => false) :=
  ((fan.juxtapose pin).closeAdjacentCanonical
    (lastPairFirst (k + 1)) (lastPairSecond (k + 1))
    (lastPairThird k) (lastPair_distinct (k + 1))
    (rightFanPinLast_third_ne_first k)
    (rightFanPinLast_third_ne_second k)
    (rightFanPinLast_first_pred k)
    (rightFanPinLast_second_pred k)
    (rightFanPinLast_colour k)).relabelColour
      (rightFanPinLast_remainingWord k)

/-- The physical cap is exactly the diagonal final-pair contraction
of the two actual source tensors. -/
theorem rightFanPinLast_sourceValue
    (palette : Palette F d) (k : ℕ)
    (fan : PaletteFormalBoundary palette
      (fun _ : Fin (k + 2) => false))
    (pin : PaletteFormalBoundary palette
      (fun _ : Fin 1 => true)) :
    (rightFanPinLast palette k fan pin).sourceValue =
      diagonalFinalPair (k + 1)
        (fan.juxtapose pin).sourceValue := by
  funext assignment
  unfold rightFanPinLast
  rw [PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_closeAdjacentCanonical]
  exact congrFun (contractBoundaryPairTensorLinear_lastPair
    (k + 1) (fan.juxtapose pin).sourceValue) assignment

/-- If the unary source is a unit-weight delta pin, physical capping
substitutes its pinned state into the fan's last clockwise slot. -/
theorem rightFanPinLast_sourceValue_of_delta
    (palette : Palette F d) (k : ℕ)
    (fan : PaletteFormalBoundary palette
      (fun _ : Fin (k + 2) => false))
    (pin : PaletteFormalBoundary palette
      (fun _ : Fin 1 => true))
    (colour : Domain d)
    (hpin : ∀ state : Domain d,
      pin.sourceValue (fun _ : Fin 1 => state) =
        if state = colour then 1 else 0)
    (assignment : Fin (k + 1) → Domain d) :
    (rightFanPinLast palette k fan pin).sourceValue assignment =
      fan.sourceValue
        (Fin.append (m := k + 1) (n := 1) assignment ![colour]) := by
  rw [rightFanPinLast_sourceValue]
  unfold diagonalFinalPair
  have hsplit (state : Domain d) :
      (fan.juxtapose pin).sourceValue
          (Fin.append (m := k + 1) (n := 2)
            assignment ![state, state]) =
        fan.sourceValue
            (Fin.append (m := k + 1) (n := 1) assignment ![state]) *
          pin.sourceValue (fun _ : Fin 1 => state) := by
    rw [PaletteFormalBoundary.sourceValue_juxtapose]
    change fan.sourceValue
        ((Fin.append (m := k + 1) (n := 2)
          assignment ![state, state]) ∘ Fin.castAdd 1) *
        pin.sourceValue
          ((Fin.append (m := k + 1) (n := 2)
            assignment ![state, state]) ∘
            Fin.natAdd (k + 2)) = _
    have hprefix :
        (Fin.append (m := k + 1) (n := 2)
          assignment ![state, state]) ∘ Fin.castAdd 1 =
          Fin.append (m := k + 1) (n := 1) assignment ![state] := by
      have hdouble : (![state, state] : Fin 2 → Domain d) =
          Fin.snoc ![state] state := by
        funext index
        fin_cases index <;> simp
      rw [hdouble, Fin.append_snoc]
      exact Fin.snoc_comp_castSucc
    have hsuffix :
        (Fin.append (m := k + 1) (n := 2)
          assignment ![state, state]) ∘
            Fin.natAdd (k + 2) = (fun _ : Fin 1 => state) := by
      have hdouble : (![state, state] : Fin 2 → Domain d) =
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
    rw [hprefix, hsuffix]
  simp only [hsplit, hpin]
  simp

end SymPlGH.Bridge
